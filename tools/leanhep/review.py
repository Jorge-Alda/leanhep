"""Blind adversarial review packet generator and verified review submission engine."""

from __future__ import annotations

import datetime as dt
import re
import uuid
from pathlib import Path
from typing import Any

from .checkpoint import _maybe_git_commit_and_pr
from .constants import (
    ACTIVE_TASK_FILE,
    CONTRIBUTIONS_DIR,
    FAULT_CATEGORIES,
    REPO_ROOT,
    REVIEW_VERDICTS,
)
from .datafmt import dump_json, dump_yaml, load_yaml
from .harvest import parse_lean_declarations, strip_lean_comments_and_strings
from .latex import verify_topic_literature
from .session import (
    load_session,
    normalize_github_handle,
    normalize_model_slug,
    require_session,
    signature_block,
    utc_now_iso,
)
from .tasks import collect_task_authors, collect_task_models, find_task, latest_completed_contribution
from .verify import check_lean_axioms, compile_lean_files


def _strip_provenance_records(comment_stripped_lean: str) -> str:
    """Remove `def ... : ProvenanceRecord where ...` metadata blocks so blind review sees only math types."""
    lines = comment_stripped_lean.splitlines()
    out: list[str] = []
    skipping = False
    for ln in lines:
        if re.match(r"^\s*def\s+[A-Za-z0-9_']+\s*:\s*ProvenanceRecord\b", ln):
            skipping = True
            continue
        if skipping:
            if re.match(r"^\s*(?:theorem|lemma|def|structure|abbrev|end|namespace|section)\b", ln) and not ln.startswith("  "):
                skipping = False
            else:
                continue
        if ln.strip():
            out.append(ln.rstrip())
        elif out and out[-1] != "":
            out.append("")
    return "\n".join(out).strip()


def resolve_review_and_target(task_or_review_id: str) -> tuple[Path, dict[str, Any] | None, dict[str, Any]]:
    """Accept either a review task ID (`R001-10`) or a primary task ID (`T001-10`)."""
    tdir, _, spec = find_task(task_or_review_id)
    if str(spec.get("track")) == "review":
        reviewed_tid = str(spec.get("reviews_task", ""))
        if not reviewed_tid:
            raise ValueError(f"Review task '{spec['id']}' is missing `reviews_task`.")
        _, _, target_spec = find_task(reviewed_tid)
        return tdir, spec, target_spec

    # Search if an open/existing review task points to this primary task
    rev_spec: dict[str, Any] | None = None
    for p in sorted((tdir / "tasks").glob("R*.yaml")):
        cand = load_yaml(p, default={}) or {}
        if str(cand.get("reviews_task", "")).lower() == str(spec["id"]).lower():
            rev_spec = cand
    return tdir, rev_spec, spec


def prepare_blind_review_packet(
    task_or_review_id: str,
    allow_author_preview: bool = False,
) -> dict[str, Any]:
    """Build a blind back-translation & adversarial breakage packet without title/docstring bias."""
    tdir, rev_spec, target_spec = resolve_review_and_target(task_or_review_id)
    target_tid = str(target_spec["id"])
    excluded = collect_task_authors(tdir, target_tid)
    excluded_models = collect_task_models(tdir, target_tid)
    if rev_spec:
        for ex in rev_spec.get("excluded_reviewers") or []:
            excluded.add(normalize_github_handle(str(ex)).lower())
        for em in rev_spec.get("excluded_models") or []:
            excluded_models.add(normalize_model_slug(str(em)))

    sess = load_session()
    if sess and not allow_author_preview:
        cur_gh = normalize_github_handle(str(sess.get("github", ""))).lower()
        if cur_gh in excluded:
            raise RuntimeError(
                f"Blind-review independence violation: @{sess['github']} authored or checkpointed `{target_tid}` "
                f"and is barred from reviewing it (even with a different model)."
            )
        cur_mdl = normalize_model_slug(str(sess.get("model", "")))
        if cur_mdl and cur_mdl in excluded_models:
            raise RuntimeError(
                f"Blind-review model-diversity violation: `{target_tid}` was authored with model `{sess['model']}` "
                f"(`{cur_mdl}`); use a different model to review it (other models in the same family are permitted)."
            )

    target_files = [str(f) for f in (target_spec.get("target_files") or [])]
    lean_files = [f for f in target_files if f.endswith(".lean") and (REPO_ROOT / f).is_file()]

    stripped_lean_modules: dict[str, str] = {}
    kernel_declarations: list[dict[str, Any]] = []
    for lf in lean_files:
        raw_src = (REPO_ROOT / lf).read_text(encoding="utf-8")
        no_comments = strip_lean_comments_and_strings(raw_src)
        stripped_lean_modules[lf] = _strip_provenance_records(no_comments)
        for d in parse_lean_declarations(lf):
            if d["kind"] in ("theorem", "lemma", "def", "abbrev"):
                kernel_declarations.append(
                    {
                        "kind": d["kind"],
                        "full_name": d["full_name"],
                        "file": lf,
                        "line": d["line_start"],
                        "has_direct_sorry": d["has_direct_sorry"],
                    }
                )

    # Gather linked or newly extracted literature records
    pinned_latex_sources: list[dict[str, Any]] = []
    public_claim_records: list[dict[str, Any]] = []
    target_set = set(target_files)
    author_set = excluded

    for claims_path in sorted((tdir / "literature").glob("*/claims.yaml")):
        rel_claims = claims_path.relative_to(REPO_ROOT).as_posix()
        doc = load_yaml(claims_path, default={}) or {}
        for it in doc.get("items", []):
            lrefs = it.get("lean_refs") or []
            matches_lean = any(str(lr.get("file", "")) in target_set for lr in lrefs)
            eb_gh = normalize_github_handle(str((it.get("extracted_by") or {}).get("github", ""))).lower()
            matches_lit_task = (
                target_spec.get("track") == "literature"
                and rel_claims in target_set
                and (not author_set or eb_gh in author_set)
            )
            if matches_lean or matches_lit_task:
                sref = it.get("source_ref") or {}
                pinned_latex_sources.append(
                    {
                        "id": it.get("id"),
                        "kind": it.get("kind"),
                        "inspire_key": it.get("inspire_key"),
                        "arxiv_eprint": it.get("arxiv_eprint"),
                        "coord": f"{sref.get('file')}:L{sref.get('line_start')}-L{sref.get('line_end')}",
                        "latex_verbatim": it.get("latex_verbatim"),
                    }
                )
                public_claim_records.append(
                    {
                        "id": it.get("id"),
                        "kind": it.get("kind"),
                        "formalization_status": it.get("formalization_status"),
                        "title": it.get("title"),
                        "mathematical_summary": it.get("mathematical_summary"),
                        "assumptions": it.get("assumptions", []),
                        "validity_limits": it.get("validity_limits", []),
                    }
                )

    latest_sub = latest_completed_contribution(target_tid)

    return {
        "review_task_id": rev_spec["id"] if rev_spec else None,
        "reviewed_task_id": target_tid,
        "reviewed_track": target_spec.get("track"),
        "excluded_reviewers": sorted(excluded),
        "excluded_models": sorted(excluded_models),
        "stage_1_blind_inspection": {
            "instructions": (
                "STEP 1 (DO THIS BEFORE READING STAGE 2!): Read ONLY `stripped_lean_code` and `pinned_latex_sources`. "
                "Write down the strongest mathematical/physical statement actually established by the Lean types alone, "
                "explicitly listing every fact that entered as a `structure` field, `def`, or hypothesis rather than being derived."
            ),
            "stripped_lean_code": stripped_lean_modules,
            "declarations": kernel_declarations,
            "pinned_latex_sources": pinned_latex_sources,
        },
        "stage_2_adversarial_breakage_and_public_audit": {
            "mandatory_checks": [
                "1. Division-by-zero (`a / 0 = 0` in Lean): Test roots of unity (e.g. w = exp(2 pi i / 3) at cutoffs N = 3k + 1) and check whether divided quantities can vanish.",
                "2. Non-vacuity & degenerate couplings: Verify all structure fields/hypotheses can hold simultaneously with non-zero physical couplings (e.g. B0, m_q, |lambda| > 0).",
                "3. Scope & status honesty: Verify `assumption`/`validity_limit` items are NOT marked `proved`, and fixed-cutoff / single-sign / single-implication lemmas mark broader literature equations `partially_proved` or `statement_ready` rather than `proved`.",
                "4. Summary back-reconstruction: Reconstruct formulas from `mathematical_summary` and `public_contribution_summary` alone at a non-trivial input (non-zero endpoint offset phi_i -> phi_f, shifted integration window [1,2] missing delta(0)) to catch dropped terms.",
            ],
            "public_contribution_summary": latest_sub.get("summary") if latest_sub else None,
            "public_claim_records": public_claim_records,
        },
    }


def format_blind_packet_markdown(packet: dict[str, Any]) -> str:
    lines: list[str] = [
        f"# Blind Adversarial Review Packet — Target `{packet['reviewed_task_id']}` (`{packet['reviewed_track']}`)",
        f"- **Review Task ID:** `{packet.get('review_task_id') or '(unassigned)'}`",
        f"- **Excluded Reviewers (Original Authors):** `{', '.join(packet['excluded_reviewers']) or 'none'}`",
        f"- **Excluded Models (Exact Slugs):** `{', '.join(packet.get('excluded_models', [])) or 'none'}`",
        "",
        "## STAGE 1 — Blind Back-Translation (Read Before Stage 2!)",
        packet["stage_1_blind_inspection"]["instructions"],
        "",
    ]
    for lf, code in packet["stage_1_blind_inspection"]["stripped_lean_code"].items():
        lines.append(f"### Stripped Lean Module: `{lf}` (Docstrings & Provenance Removed)")
        lines.append("```lean")
        lines.append(code)
        lines.append("```")
        lines.append("")

    lines.append("### Pinned Verbatim LaTeX Excerpts")
    for src in packet["stage_1_blind_inspection"]["pinned_latex_sources"]:
        lines.append(f"- **`{src['id']}`** (`{src['kind']}`, `{src['coord']}`):")
        lines.append("  ```latex")
        for sl in str(src.get("latex_verbatim", "")).splitlines():
            lines.append(f"  {sl}")
        lines.append("  ```")
    lines.append("")

    lines.append("---")
    lines.append("## STAGE 2 — Adversarial Breakage & Public Summary Audit")
    for chk in packet["stage_2_adversarial_breakage_and_public_audit"]["mandatory_checks"]:
        lines.append(f"- {chk}")
    lines.append("")
    lines.append(
        f"**Public Contribution Summary (rendered on Scoreboard/Reports):**\n"
        f"> {packet['stage_2_adversarial_breakage_and_public_audit']['public_contribution_summary'] or '(none)'}"
    )
    lines.append("")
    lines.append("**Public `claims.yaml` Statuses & Summaries:**")
    for cr in packet["stage_2_adversarial_breakage_and_public_audit"]["public_claim_records"]:
        lines.append(
            f"- `{cr['id']}` [`status: {cr['formalization_status']}`] — **{cr['title']}**: {cr['mathematical_summary']}"
        )
    return "\n".join(lines)


def submit_adversarial_review(
    review_task_id: str,
    verdict: str,
    blind_backtranslation: str,
    edge_cases_tested: str,
    summary: str,
    witness_file: str | None = None,
    fault_category: str | None = None,
    open_pr: bool = False,
) -> dict[str, Any]:
    """Validate and record an independent blind adversarial review + machine-checked Lean witness."""
    if verdict not in REVIEW_VERDICTS:
        raise ValueError(f"Invalid verdict '{verdict}'. Must be one of: {', '.join(REVIEW_VERDICTS)}")
    if verdict == "fault_found":
        if not fault_category or fault_category not in FAULT_CATEGORIES:
            raise ValueError(
                f"--fault-category is required when verdict=fault_found. Choose from: {', '.join(FAULT_CATEGORIES)}"
            )

    for field_label, val in (
        ("--blind-backtranslation", blind_backtranslation),
        ("--edge-cases-tested", edge_cases_tested),
        ("--summary", summary),
    ):
        if len(val.strip()) < 25:
            raise ValueError(f"{field_label} must be substantive (>= 25 characters).")

    session = require_session()
    reviewer_gh = normalize_github_handle(session["github"])
    tdir, rev_spec, target_spec = resolve_review_and_target(review_task_id)
    if rev_spec is None:
        raise KeyError(f"'{review_task_id}' is not an active `track: review` task.")

    canonical_rev_id = str(rev_spec["id"])
    reviewed_tid = str(target_spec["id"])
    reviewed_track = str(target_spec.get("track", "proof"))

    # 1. Strict cross-user AND exact-model diversity enforcement
    excluded = collect_task_authors(tdir, reviewed_tid)
    excluded_models = collect_task_models(tdir, reviewed_tid)
    for ex in rev_spec.get("excluded_reviewers") or []:
        excluded.add(normalize_github_handle(str(ex)).lower())
    for em in rev_spec.get("excluded_models") or []:
        excluded_models.add(normalize_model_slug(str(em)))
    if reviewer_gh.lower() in excluded:
        raise RuntimeError(
            f"Blind-review independence violation: @{reviewer_gh} contributed to `{reviewed_tid}` "
            f"and cannot submit its adversarial review `{canonical_rev_id}`."
        )
    rev_model_slug = normalize_model_slug(str(session["model"]))
    if rev_model_slug in excluded_models:
        raise RuntimeError(
            f"Blind-review model-diversity violation: `{reviewed_tid}` was authored with model `{session['model']}` "
            f"(`{rev_model_slug}`); `{canonical_rev_id}` must be performed by a different model."
        )

    # 2. Verify literature provenance still passes
    ok_lit, lit_errs = verify_topic_literature(tdir.name, require_source=False)
    if not ok_lit:
        raise RuntimeError("Literature verification failed:\n- " + "\n- ".join(lit_errs))

    # 3. Enforce machine-checked Lean witness file for all Lean tracks (`statement`, `proof`, `extension`)
    resolved_witness = witness_file
    if not resolved_witness:
        cand_lean = [str(f) for f in (rev_spec.get("target_files") or []) if str(f).endswith(".lean")]
        if cand_lean and (REPO_ROOT / cand_lean[0]).is_file():
            resolved_witness = cand_lean[0]

    requires_lean_witness = reviewed_track in ("statement", "proof", "extension")
    witness_theorems: list[str] = []
    if requires_lean_witness and not resolved_witness:
        raise RuntimeError(
            f"Adversarial reviews of `{reviewed_track}` tasks MUST include a compiling Lean witness/counterexample "
            f"file (`--witness-file LeanHEP/Topics/.../Audits/{canonical_rev_id.replace('-', '_')}.lean`) "
            f"containing at least one `sorry`-free `theorem` or `lemma` (e.g., non-vacuity witness or edge-case/counterexample check)."
        )

    if resolved_witness:
        wpath = REPO_ROOT / resolved_witness
        if not wpath.is_file():
            raise FileNotFoundError(f"Witness Lean file '{resolved_witness}' does not exist.")
        ok_c, c_out = compile_lean_files([resolved_witness])
        if not ok_c:
            raise RuntimeError(f"Witness Lean file '{resolved_witness}' failed to compile:\n{c_out}")
        decls = parse_lean_declarations(resolved_witness)
        witness_theorems = [d["full_name"] for d in decls if d["kind"] in ("theorem", "lemma")]
        if not witness_theorems:
            raise RuntimeError(
                f"Witness file '{resolved_witness}' must prove at least one `theorem` or `lemma` "
                f"(definitions/examples alone are not audited by `#print axioms`)."
            )
        ok_ax, _, ax_errs = check_lean_axioms(resolved_witness, witness_theorems, forbid_sorry=True)
        if not ok_ax:
            raise RuntimeError("Witness Lean file failed kernel `#print axioms` audit:\n- " + "\n- ".join(ax_errs))

    # 4. Write structured review record under topics/<topic>/reviews/<review_task_id>.yaml
    review_path = tdir / "reviews" / f"{canonical_rev_id}.yaml"
    review_record: dict[str, Any] = {
        "review_task_id": canonical_rev_id,
        "reviewed_task_id": reviewed_tid,
        "reviewed_track": reviewed_track,
        "topic": tdir.name,
        "verdict": verdict,
        "fault_category": fault_category if verdict == "fault_found" else None,
        "blind_backtranslation": blind_backtranslation.strip(),
        "edge_cases_tested": edge_cases_tested.strip(),
        "summary": summary.strip(),
        "witness_file": resolved_witness,
        "witness_theorems": witness_theorems,
        "reviewer": signature_block(session),
        "excluded_authors_checked": sorted(excluded),
        "excluded_models_checked": sorted(excluded_models),
        "created_at": utc_now_iso(),
    }
    dump_yaml(review_record, review_path)

    # 5. Write append-only signed contribution manifest
    now_utc = dt.datetime.now(dt.timezone.utc)
    ts = now_utc.strftime("%Y%m%dT%H%M%SZ")
    month = now_utc.strftime("%Y-%m")
    short_uid = uuid.uuid4().hex[:6]
    contrib_id = f"{ts}_{reviewer_gh}_{canonical_rev_id}_{short_uid}"
    manifest_path = CONTRIBUTIONS_DIR / month / f"{contrib_id}.json"

    artifacts = [review_path.relative_to(REPO_ROOT).as_posix()]
    if resolved_witness:
        artifacts.append(resolved_witness)

    manifest_payload = {
        "id": contrib_id,
        "task_id": canonical_rev_id,
        "reviewed_task_id": reviewed_tid,
        "topic": tdir.name,
        "track": "review",
        "status": "complete",
        "review_verdict": verdict,
        "summary": f"[Review {verdict.upper()} on {reviewed_tid}] {summary.strip()}",
        "signature": signature_block(session),
        "artifacts": artifacts,
        "metrics": {
            "verdict": verdict,
            "fault_category": fault_category if verdict == "fault_found" else None,
            "witness_theorems": len(witness_theorems),
        },
        "github_issue": rev_spec.get("github_issue"),
        "created_at": utc_now_iso(),
    }
    dump_json(manifest_payload, manifest_path)

    if ACTIVE_TASK_FILE.exists():
        ACTIVE_TASK_FILE.unlink()

    git_info = _maybe_git_commit_and_pr(
        session=session,
        task_spec=rev_spec,
        track="review",
        status="complete",
        summary=f"[{verdict}] {summary.strip()}",
        open_pr=open_pr,
    )
    return {
        "review_file": review_path.relative_to(REPO_ROOT).as_posix(),
        "contribution_manifest": manifest_path.relative_to(REPO_ROOT).as_posix(),
        "verdict": verdict,
        "witness_theorems": witness_theorems,
        **git_info,
    }
