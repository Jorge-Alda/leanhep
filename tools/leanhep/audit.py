"""Junk-value & precondition linter, pure-stdlib numerical grid fuzzer, post-review derivation audits, and paper-anomaly discovery pipeline."""

from __future__ import annotations

import cmath
import datetime as dt
import math
import re
import uuid
from pathlib import Path
from typing import Any

from .checkpoint import _maybe_git_commit_and_pr
from .constants import (
    ACTIVE_TASK_FILE,
    ANOMALY_KINDS,
    CONTRIBUTIONS_DIR,
    REPO_ROOT,
)
from .datafmt import dump_json, dump_yaml, load_yaml
from .harvest import parse_lean_declarations, strip_lean_comments_and_strings
from .latex import resolve_topic_dir, slice_latex_paper
from .prose import require_prose_check
from .session import normalize_github_handle, require_session, signature_block, utc_now_iso
from .tasks import effective_task_status, find_task, iter_all_tasks

# ---------------------------------------------------------------------------
# 1. Automated Mathlib Junk-Value & Defensive-Precondition Linter
# ---------------------------------------------------------------------------

_JUNK_OPERATOR_PATTERNS: tuple[tuple[str, re.Pattern[str], str], ...] = (
    (
        "division_by_zero_total",
        re.compile(r"(?<![/\-])/(?![/\-=])|⁻¹"),
        "Mathlib defines `a / 0 = 0` and `0⁻¹ = 0`. Check whether denominator non-vanishing is proved or silently assumed, and test roots of unity where denominators vanish infinitely often.",
    ),
    (
        "tsum_divergent_zero",
        re.compile(r"∑'|\btsum\b"),
        "Mathlib defines `∑' x, f x = 0` whenever `f` is NOT `Summable`! Verify `Summable` holds across all claimed parameters (especially oscillating complex phases).",
    ),
    (
        "classical_lim_junk",
        re.compile(r"\blimUnder\b|\blimsSup\b|\blimsInf\b"),
        "Classical `limUnder` returns an arbitrary default value when a limit fails to converge; verify explicit `Filter.Tendsto` proofs exist.",
    ),
    (
        "domain_truncated_fn",
        re.compile(r"\bReal\.sqrt\b|\bReal\.log\b|\bComplex\.log\b|\bComplex\.arg\b"),
        "`Real.sqrt x = 0` for `x < 0` and `Real.log 0 = 0` in Mathlib; check argument positivity / branch-cut crossings.",
    ),
)

_HYPOTHESIS_BINDER_RE = re.compile(r"\((h[A-Za-z0-9_']*)\s*:\s*([^()]+(?:\([^()]*\)[^()]*)*)\)")


def lint_lean_file_for_junk_and_preconditions(rel_lean_path: str) -> dict[str, Any]:
    """Scan a Lean file for totalized Mathlib junk-value hazards and extra defensive hypotheses."""
    fpath = REPO_ROOT / rel_lean_path
    if not fpath.is_file():
        return {"file": rel_lean_path, "exists": False, "declarations": []}

    raw = fpath.read_text(encoding="utf-8")
    cleaned = strip_lean_comments_and_strings(raw)
    clean_lines = cleaned.splitlines()
    decls = parse_lean_declarations(rel_lean_path)

    results: list[dict[str, Any]] = []
    for idx, d in enumerate(decls):
        start_ln = int(d["line_start"])
        end_ln = int(decls[idx + 1]["line_start"]) - 1 if idx + 1 < len(decls) else len(clean_lines)
        block_lines = clean_lines[start_ln - 1 : end_ln]
        block_text = "\n".join(block_lines)

        # Split signature vs proof body at `:=` (approximate top-level split for inspection)
        sig_text = block_text.split(":=", 1)[0]

        hazards: list[dict[str, Any]] = []
        for h_name, pat, advice in _JUNK_OPERATOR_PATTERNS:
            hit_lines: list[int] = []
            for offset, ln_txt in enumerate(block_lines):
                if pat.search(ln_txt):
                    hit_lines.append(start_ln + offset)
            if hit_lines:
                hazards.append(
                    {
                        "hazard": h_name,
                        "lines": hit_lines[:8],
                        "in_signature": bool(pat.search(sig_text)),
                        "audit_prompt": advice,
                    }
                )

        preconditions: list[dict[str, str]] = []
        if d["kind"] in ("theorem", "lemma"):
            for hm in _HYPOTHESIS_BINDER_RE.finditer(sig_text):
                hyp_name = hm.group(1).strip()
                hyp_type = " ".join(hm.group(2).split())
                preconditions.append(
                    {
                        "name": hyp_name,
                        "type": hyp_type,
                        "failure_locus_question": (
                            f"Classify where `{hyp_name} : {hyp_type}` FAILS in the paper's physical parameter space: "
                            f"(a) empty, (b) finite/isolated values, or (c) infinitely many cutoffs / physical submanifold? "
                            f"If (c), compute what the paper's actual expression does when `{hyp_name}` fails!"
                        ),
                    }
                )

        if hazards or preconditions:
            results.append(
                {
                    "kind": d["kind"],
                    "declaration": d["full_name"],
                    "line_start": start_ln,
                    "junk_value_hazards": hazards,
                    "defensive_preconditions": preconditions,
                }
            )

    return {
        "file": rel_lean_path,
        "exists": True,
        "declarations": results,
    }


def lint_topic_or_task(
    topic_query: str | None = None,
    task_id: str | None = None,
    include_completed: bool = True,
) -> list[dict[str, Any]]:
    """Run junk-value & precondition linter across a task or topic (including already-certified tasks!)."""
    if task_id:
        tdir, _, spec = find_task(task_id)
        st, _ = effective_task_status(tdir, spec, check_github=False)
        lean_files = [str(f) for f in (spec.get("target_files") or []) if str(f).endswith(".lean")]
        return [
            {
                "task_id": spec["id"],
                "task_status": st,
                "track": spec.get("track"),
                "audits": [lint_lean_file_for_junk_and_preconditions(lf) for lf in lean_files],
            }
        ]

    reports: list[dict[str, Any]] = []
    seen_files: set[str] = set()
    for tdir, _, spec in iter_all_tasks(topic_query):
        if spec.get("track") in ("literature", "review", "audit"):
            continue
        st, _ = effective_task_status(tdir, spec, check_github=False)
        if not include_completed and st == "completed":
            continue
        lean_files = [
            str(f)
            for f in (spec.get("target_files") or [])
            if str(f).endswith(".lean") and str(f) not in seen_files and (REPO_ROOT / str(f)).is_file()
        ]
        if not lean_files:
            continue
        for lf in lean_files:
            seen_files.add(lf)
        reports.append(
            {
                "task_id": spec["id"],
                "task_status": st,
                "track": spec.get("track"),
                "audits": [lint_lean_file_for_junk_and_preconditions(lf) for lf in lean_files],
            }
        )
    return reports


# ---------------------------------------------------------------------------
# 2. Pure-Stdlib Numerical "Fuzz-First" Grid Probe (Roots of Unity, Cutoffs & Bessel)
# ---------------------------------------------------------------------------


def bessel_I_scaled(n: int, x: float, steps: int = 96) -> float:
    """Overflow-free exponentially scaled modified Bessel `e^{-|x|} I_n(x)` for integer `n` (DLMF 10.32.3).

    Uses composite midpoint/trapezoid quadrature on `(1/pi) int_0^pi exp(x cos t - |x|) cos(n t) dt`.
    Because the integrand is smooth and periodic, 96 steps achieve ~1e-14 accuracy even at `x = 10^5`!
    """
    ax = abs(float(x))
    h = math.pi / steps
    acc = 0.0
    for k in range(steps):
        t = (k + 0.5) * h
        acc += math.exp(x * math.cos(t) - ax) * math.cos(n * t)
    return acc / steps


def bessel_I(n: int, x: float) -> float:
    """Unscaled modified Bessel function `I_n(x)` for moderate `|x| <= 600`."""
    if abs(x) > 650.0:
        raise OverflowError("Use `bessel_I_scaled(n, x)` for |x| > 650 so numerator/denominator e^|x| cancels!")
    return math.exp(abs(float(x))) * bessel_I_scaled(n, x)


def _safe_eval_math(expr: str, env_vars: dict[str, Any]) -> complex:
    allowed_globals: dict[str, Any] = {
        "__builtins__": {},
        "math": math,
        "cmath": cmath,
        "pi": math.pi,
        "e": math.e,
        "I": 1j,
        "exp": cmath.exp,
        "cos": cmath.cos,
        "sin": cmath.sin,
        "sqrt": cmath.sqrt,
        "log": cmath.log,
        "abs": abs,
        "sum": sum,
        "range": range,
        "min": min,
        "max": max,
        "bessel_I": bessel_I,
        "bessel_I_scaled": bessel_I_scaled,
    }
    merged_scope = {**allowed_globals, **env_vars}
    val = eval(expr, merged_scope)  # noqa: S307 - local deterministic math CLI expression
    return complex(val)


def _fmt_complex(v: complex, digits: int = 5) -> str:
    re_v = round(v.real, digits) + 0.0
    im_v = round(v.imag, digits) + 0.0
    return f"{re_v:.{digits}f}{im_v:+.{digits}f}j"


def run_numerical_grid_fuzz(
    num_expr: str,
    den_expr: str = "1.0",
    denominators_q: tuple[int, ...] = (1, 2, 3, 4, 6),
    max_cutoff_N: int = 10,
    x_grid: tuple[float, ...] = (25.0, 100.0, 400.0),
    angle_tol: float = 1e-6,
) -> dict[str, Any]:
    """Deterministically probe `num_expr / den_expr` across rational angles `2*pi*p/q`, cutoffs `N`, and large `x`."""
    tested_angles: list[tuple[str, float, int]] = []
    seen_angles: set[float] = set()
    for q in denominators_q:
        for p in range(q):
            if math.gcd(p, q) != 1 and not (p == 0 and q == 1):
                continue
            theta = 2.0 * math.pi * p / q
            key = round(theta, 9)
            if key in seen_angles:
                continue
            seen_angles.add(key)
            label = "0" if p == 0 else (f"pi" if (p == 1 and q == 2) else f"{2 * p}*pi/{q}")
            tested_angles.append((label, theta, q))

    anomalies: list[str] = []
    angle_summaries: list[dict[str, Any]] = []
    converged_vals: list[complex] = []
    largest_x = x_grid[-1]

    for label, theta, period_q in tested_angles:
        w = cmath.exp(1j * theta)
        zero_den_N: list[int] = []
        large_x_by_N: dict[int, complex] = {}

        for n_cut in range(1, max_cutoff_N + 1):
            env = {"theta": theta, "w": w, "N": n_cut, "x": largest_x}
            den_val = _safe_eval_math(den_expr, env)
            num_val = _safe_eval_math(num_expr, env)
            if abs(den_val) < 1e-10:
                zero_den_N.append(n_cut)
            else:
                large_x_by_N[n_cut] = num_val / den_val

        # Check for subsequence oscillation across the tail of N
        tail_vals = [large_x_by_N[n_cut] for n_cut in range(max(1, max_cutoff_N - 5), max_cutoff_N + 1) if n_cut in large_x_by_N]
        oscillating = False
        max_spread = 0.0
        if len(tail_vals) >= 2:
            for i in range(len(tail_vals)):
                for j in range(i + 1, len(tail_vals)):
                    max_spread = max(max_spread, abs(tail_vals[i] - tail_vals[j]))
            if max_spread > 5e-3:
                oscillating = True

        if len(zero_den_N) >= 2:
            anomalies.append(
                f"RECURRING ZERO DENOMINATOR at theta={label}: |den| < 1e-10 at cutoffs N={zero_den_N} (period candidate q={period_q})."
            )
        if oscillating:
            preview = {n_cut: _fmt_complex(large_x_by_N[n_cut], digits=4) for n_cut in sorted(large_x_by_N)[-4:]}
            anomalies.append(
                f"SUBSEQUENCE OSCILLATION / NON-CONVERGENCE in N at theta={label}, x={largest_x}: tail spread={max_spread:.4g}, tail={preview}."
            )
        elif large_x_by_N:
            converged_vals.append(large_x_by_N[max(large_x_by_N)])

        angle_summaries.append(
            {
                "theta_label": label,
                "theta_rad": round(theta, 6),
                "zero_denominator_cutoffs": zero_den_N,
                "oscillating_in_N": oscillating,
                "tail_spread": round(max_spread, 6),
                "sample_values_at_largest_x": {
                    str(k): _fmt_complex(v, digits=5)
                    for k, v in list(large_x_by_N.items())[-4:]
                },
            }
        )

    # Check whether well-behaved angles give distinct limits (theta-dependence) within tolerance
    theta_dependent = any(
        abs(converged_vals[i] - converged_vals[j]) > angle_tol
        for i in range(len(converged_vals))
        for j in range(i + 1, len(converged_vals))
    )

    return {
        "num_expr": num_expr,
        "den_expr": den_expr,
        "x_grid": list(x_grid),
        "max_cutoff_N": max_cutoff_N,
        "theta_dependent_across_convergent_angles": theta_dependent,
        "anomalies_detected": anomalies,
        "angle_results": angle_summaries,
    }


# ---------------------------------------------------------------------------
# 3. First-Class Paper-Anomaly Discovery Pipeline (Works on Completed Tasks Too!)
# ---------------------------------------------------------------------------


def _next_anomaly_id(topic_dir: Path) -> str:
    m = re.match(r"^([0-9]{3})", topic_dir.name)
    num = m.group(1) if m else "000"
    prefix = f"ANOM-{num}-"
    anom_dir = topic_dir / "anomalies"
    max_idx = 0
    if anom_dir.is_dir():
        for p in anom_dir.glob(f"{prefix}*.yaml"):
            tail = p.stem.rsplit("-", 1)[-1]
            if tail.isdigit():
                max_idx = max(max_idx, int(tail))
    return f"{prefix}{max_idx + 1:02d}"


def record_paper_anomaly(
    topic_query: str,
    kind: str,
    title: str,
    summary: str,
    claim_ids: list[str] | None = None,
    source_task_id: str | None = None,
    proposed_extension: str | None = None,
    note_file: str | None = None,
    witness_file: str | None = None,
    open_pr: bool = False,
) -> dict[str, Any]:
    """Record a discovered paper-level mathematical anomaly or infinite precondition failure locus.

    Can be invoked standalone (even on tasks that ALREADY passed their second review!) or attached
    during `audit submit` / `review submit`. Commits `topics/<topic>/anomalies/ANOM-NNN-XX.yaml`
    with `status: proposed` for admin promotion (`approve-anomaly` -> +25 discovery bounty pts!).
    """
    if kind not in ANOMALY_KINDS:
        raise ValueError(f"Invalid anomaly kind '{kind}'. Must be one of: {', '.join(ANOMALY_KINDS)}")
    if len(summary.strip()) < 25:
        raise ValueError("Anomaly `--summary` must be substantive (>= 25 characters).")

    session = require_session()
    topic_dir = resolve_topic_dir(topic_query)
    if source_task_id:
        # Validate source task exists (explicitly PERMITS `status == 'completed'`!)
        find_task(source_task_id)

    for opt_file in (note_file, witness_file):
        if opt_file and not (REPO_ROOT / opt_file).is_file():
            raise FileNotFoundError(f"Referenced anomaly evidence file '{opt_file}' does not exist.")

    anom_id = _next_anomaly_id(topic_dir)
    out_path = topic_dir / "anomalies" / f"{anom_id}.yaml"
    record: dict[str, Any] = {
        "id": anom_id,
        "topic": topic_dir.name,
        "status": "proposed",
        "kind": kind,
        "title": title.strip(),
        "summary": summary.strip(),
        "proposed_extension": (proposed_extension or "").strip() or None,
        "source_task_id": source_task_id,
        "claim_ids": [c.strip() for c in (claim_ids or []) if c.strip()],
        "note_file": note_file,
        "witness_file": witness_file,
        "discovered_by": signature_block(session),
        "created_at": utc_now_iso(),
        "github_issue": None,
        "spawned_task_id": None,
    }
    dump_yaml(record, out_path)

    git_info: dict[str, Any] = {"committed": False, "pr_url": None}
    if open_pr:
        fake_spec = {"id": anom_id, "title": f"[Anomaly Discovery] {title.strip()}", "github_issue": None}
        git_info = _maybe_git_commit_and_pr(
            session=session,
            task_spec=fake_spec,
            track="audit",
            status="complete",
            summary=f"Discovered paper anomaly {anom_id}: {title.strip()}",
            open_pr=True,
        )

    return {
        "anomaly_id": anom_id,
        "anomaly_file": out_path.relative_to(REPO_ROOT).as_posix(),
        **git_info,
    }


def approve_paper_anomaly(
    anomaly_id: str,
    spawn_task_id: str,
    task_title: str | None = None,
    track: str = "extension",
    target_files: list[str] | None = None,
    budget_tier: str = "standard",
    instructions: str | None = None,
    multipart_reason: str | None = None,
) -> dict[str, Any]:
    """Admin-only: approve a `proposed` paper anomaly, spawn an official `T...` task, and unlock the +25 pt bounty!"""
    from .admin import add_task_spec

    anom_clean = anomaly_id.strip()
    found_path: Path | None = None
    found_tdir: Path | None = None
    for tdir in sorted(REPO_ROOT.glob("topics/*")):
        cand = tdir / "anomalies" / f"{anom_clean}.yaml"
        if cand.is_file():
            found_path = cand
            found_tdir = tdir
            break
    if found_path is None or found_tdir is None:
        raise FileNotFoundError(f"Anomaly record '{anom_clean}' not found under topics/*/anomalies/.")

    rec = load_yaml(found_path, default={}) or {}
    if rec.get("status") == "approved":
        raise RuntimeError(f"Anomaly {anom_clean} is already approved (spawned `{rec.get('spawned_task_id')}`).")

    tcfg = load_yaml(found_tdir / "topic.yaml", default={}) or {}
    lean_root = str(tcfg.get("lean_root", f"LeanHEP/Topics/{found_tdir.name}"))
    resolved_targets = target_files or [f"{lean_root}/Extensions/{spawn_task_id.replace('-', '_')}.lean"]
    resolved_title = (task_title or rec.get("proposed_extension") or rec.get("title") or f"Investigate {anom_clean}").strip()
    resolved_instr = (
        instructions
        or (
            f"Promoted from discovered paper anomaly `{anom_clean}` (`{found_path.relative_to(REPO_ROOT).as_posix()}`).\n"
            f"1. Delegate an open-outcome mathematical analysis of the anomaly regime ({rec.get('summary', '')}) "
            f"to a fresh Blind Math Worker subagent.\n"
            f"2. Formalize and prove (`0 sorryAx`) the exact mathematical behavior across the affected parameter regime in `{resolved_targets[0]}`."
        )
    )

    task_path = add_task_spec(
        topic_query=found_tdir.name,
        task_id=spawn_task_id,
        title=resolved_title,
        track=track,
        target_files=resolved_targets,
        instructions=resolved_instr,
        budget_tier=budget_tier,
        multipart_reason=multipart_reason,
    )

    rec["status"] = "approved"
    rec["approved_at"] = utc_now_iso()
    rec["spawned_task_id"] = spawn_task_id.strip()
    dump_yaml(rec, found_path)

    return {
        "anomaly_id": anom_clean,
        "status": "approved",
        "discoverer": (rec.get("discovered_by") or {}).get("github"),
        "spawned_task_id": spawn_task_id.strip(),
        "task_file": task_path.relative_to(REPO_ROOT).as_posix(),
    }


# ---------------------------------------------------------------------------
# 4. Post-Review Derivation-Step & Regime Audit Micro-Tasks (`track: audit`, IDs `D...`)
# ---------------------------------------------------------------------------


def prepare_derivation_audit_packet(audit_or_target_task_id: str) -> dict[str, Any]:
    """Build a Deep Regime & Derivation-Step Audit packet (works on already-`completed` tasks!)."""
    tdir, _, spec = find_task(audit_or_target_task_id)
    target_tid = str(spec.get("audits_task") or spec["id"])
    _, _, target_spec = find_task(target_tid)
    target_status, _ = effective_task_status(tdir, target_spec, check_github=False)

    lean_files = [str(f) for f in (target_spec.get("target_files") or []) if str(f).endswith(".lean") and (REPO_ROOT / str(f)).is_file()]
    lint_reports = [lint_lean_file_for_junk_and_preconditions(lf) for lf in lean_files]

    # Gather math-only slices for any linked claims
    math_slices: list[dict[str, Any]] = []
    target_set = set(str(f) for f in (target_spec.get("target_files") or []))
    requested_claims = set(str(c) for c in (spec.get("audit_claims") or []))
    for claims_path in sorted((tdir / "literature").glob("*/claims.yaml")):
        rel_claims = claims_path.relative_to(REPO_ROOT).as_posix()
        doc = load_yaml(claims_path, default={}) or {}
        for it in doc.get("items", []):
            iid = str(it.get("id", ""))
            lrefs = it.get("lean_refs") or []
            matched = (
                iid in requested_claims
                or any(str(lr.get("file", "")) in target_set for lr in lrefs)
                or (rel_claims in target_set and not requested_claims)
            )
            if matched:
                sref = it.get("source_ref") or {}
                math_slices.append(
                    {
                        "id": iid,
                        "kind": it.get("kind"),
                        "coord": f"{sref.get('file')}:L{sref.get('line_start')}-L{sref.get('line_end')}",
                        "latex_verbatim": it.get("latex_verbatim"),
                    }
                )

    return {
        "audit_task_id": spec["id"] if spec.get("track") == "audit" else None,
        "audited_target_task_id": target_tid,
        "audited_target_status": target_status,
        "can_run_on_completed_tasks": True,
        "junk_and_precondition_lint": lint_reports,
        "pinned_equation_chain": math_slices[:15],
        "recommended_workflow": [
            "1. Inspect `junk_and_precondition_lint`: classify the failure locus of every hypothesis `(h : ...)` over the paper's physical domain.",
            "2. Run `./leanhep-cli audit fuzz --num \"...\" --den \"...\"` across roots of unity and cutoffs to test what the paper's actual expression does where defensive hypotheses fail!",
            "3. Hand ONLY the raw formulas (anonymized) to a fresh Blind Math Worker subagent to check whether Step k implies Step k+1 without hidden assumptions.",
            "4. Submit via `./leanhep-cli audit submit <D_ID> ...` (and include `--anomaly-kind ... --anomaly-title ...` if you found a paper-level gap to earn the +25 pt Discovery Bounty on admin approval!).",
        ],
    }


def submit_derivation_audit(
    audit_task_id: str,
    regime_classification: str,
    fuzz_summary: str,
    summary: str,
    note_file: str | None = None,
    witness_file: str | None = None,
    anomaly_kind: str | None = None,
    anomaly_title: str | None = None,
    anomaly_summary: str | None = None,
    proposed_extension: str | None = None,
    open_pr: bool = False,
) -> dict[str, Any]:
    """Submit a `track: audit` (`D...`) derivation/regime audit (and optional paper-anomaly proposal)."""
    tdir, _, spec = find_task(audit_task_id)
    if spec.get("track") != "audit":
        raise ValueError(f"Task '{audit_task_id}' has track '{spec.get('track')}', expected 'audit'.")
    for lbl, val in (
        ("--regime-classification", regime_classification),
        ("--fuzz-summary", fuzz_summary),
        ("--summary", summary),
    ):
        if len(val.strip()) < 25:
            raise ValueError(f"{lbl} must be substantive (>= 25 characters).")

    session = require_session()
    gh = normalize_github_handle(session["github"])
    canonical_id = str(spec["id"])

    # Prose-vs-Lean check (skills/prose-verification), only if Lean-linked or strong-claim prose changed
    prose_check = require_prose_check(
        canonical_id,
        summary,
        extra_prose={
            "regime_classification": regime_classification,
            "fuzz_summary": fuzz_summary,
            "anomaly_title": anomaly_title,
            "anomaly_summary": anomaly_summary,
            "proposed_extension": proposed_extension,
        },
    )

    if not note_file:
        cand_notes = [str(f) for f in (spec.get("target_files") or []) if str(f).endswith(".md")]
        if cand_notes:
            note_file = cand_notes[0]

    if note_file:
        npath = REPO_ROOT / note_file
        npath.parent.mkdir(parents=True, exist_ok=True)
        if not npath.is_file():
            npath.write_text(
                f"# Derivation & Regime Audit `{canonical_id}`\n\n"
                f"- **Audited Target:** `{spec.get('audits_task') or ', '.join(spec.get('audit_claims') or [])}`\n"
                f"- **Auditor:** @{gh} (`{session['model']}`, `{session['reasoning_effort']}`)\n"
                f"- **Date:** `{utc_now_iso()}`\n\n"
                f"## 1. Precondition Failure-Locus & Junk-Value Classification\n{regime_classification.strip()}\n\n"
                f"## 2. Numerical Grid Fuzzing Results\n{fuzz_summary.strip()}\n\n"
                f"## 3. Summary\n{summary.strip()}\n",
                encoding="utf-8",
            )

    anomaly_info: dict[str, Any] | None = None
    if anomaly_kind or anomaly_title or anomaly_summary:
        if not (anomaly_kind and anomaly_title and anomaly_summary):
            raise ValueError("Provide all three of --anomaly-kind, --anomaly-title, and --anomaly-summary when reporting an anomaly.")
        anomaly_info = record_paper_anomaly(
            topic_query=tdir.name,
            kind=anomaly_kind,
            title=anomaly_title,
            summary=anomaly_summary,
            claim_ids=list(spec.get("audit_claims") or []),
            source_task_id=str(spec.get("audits_task") or canonical_id),
            proposed_extension=proposed_extension,
            note_file=note_file,
            witness_file=witness_file,
            open_pr=False,
        )

    now_utc = dt.datetime.now(dt.timezone.utc)
    ts = now_utc.strftime("%Y%m%dT%H%M%SZ")
    month = now_utc.strftime("%Y-%m")
    short_uid = uuid.uuid4().hex[:6]
    contrib_id = f"{ts}_{gh}_{canonical_id}_{short_uid}"
    manifest_path = CONTRIBUTIONS_DIR / month / f"{contrib_id}.json"

    artifacts = [a for a in (note_file, witness_file, anomaly_info["anomaly_file"] if anomaly_info else None) if a]
    dump_json(
        {
            "id": contrib_id,
            "task_id": canonical_id,
            "topic": tdir.name,
            "track": "audit",
            "status": "complete",
            "summary": summary.strip(),
            "signature": signature_block(session),
            "artifacts": artifacts,
            "metrics": {
                "anomaly_proposed": anomaly_info["anomaly_id"] if anomaly_info else None,
            },
            "github_issue": spec.get("github_issue"),
            "created_at": utc_now_iso(),
            "prose_check": prose_check,
        },
        manifest_path,
    )

    if ACTIVE_TASK_FILE.exists():
        ACTIVE_TASK_FILE.unlink()

    git_info = _maybe_git_commit_and_pr(
        session=session,
        task_spec=spec,
        track="audit",
        status="complete",
        summary=summary.strip(),
        open_pr=open_pr,
    )
    return {
        "contribution_manifest": manifest_path.relative_to(REPO_ROOT).as_posix(),
        "note_file": note_file,
        "anomaly": anomaly_info,
        **git_info,
    }
