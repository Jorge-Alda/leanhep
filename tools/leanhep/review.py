"""Epistemically isolated two-stage blind adversarial review engine.

Prevents motivated reasoning and domain-prior leakage via two mechanisms:
1. Stage 1 (`review prepare <ID> --stage 1 [--anonymize]`): outputs ONLY docstring- and
   provenance-stripped Lean code (optionally anonymizing domain/physics identifiers into neutral
   symbols `Struct_1`, `Fn_1`, `Thm_1`, `field_1` to suppress pre-training physics priors) plus
   isolated math excerpts — completely hiding task titles, PR summaries, and `claims.yaml` badges.
   Designed to be evaluated by a fresh, context-isolated Blind Math Worker subagent.
2. Stage-1 Cryptographic Lock (`review lock-stage1 <ID> --backtranslation "..."`): hashes and
   timestamps the Stage-1 back-translation locally BEFORE `--stage 2` unlocks the public prose
   summaries and `claims.yaml` statuses. `review submit` and CI verify that the submitted
   `blind_backtranslation` matches `stage1_sha256` locked prior to Stage-2 reveal.
"""

from __future__ import annotations

import datetime as dt
import hashlib
import re
import uuid
from pathlib import Path
from typing import Any

from .workspaces import check_targets, package_path
from .checkpoint import _maybe_git_commit_and_pr
from .constants import (
    ACTIVE_TASK_FILE,
    BLIND_REVIEWS_DIR,
    CONTRIBUTIONS_DIR,
    FAULT_CATEGORIES,
    REPO_ROOT,
    REVIEW_VERDICTS,
)
from .datafmt import dump_json, dump_yaml, load_json, load_yaml
from .harvest import parse_lean_declarations, strip_lean_comments_and_strings
from .latex import verify_topic_literature
from .prose import require_prose_check
from .session import (
    load_session,
    normalize_github_handle,
    normalize_model_slug,
    require_session,
    signature_block,
    utc_now_iso,
)
from .tasks import (
    collect_task_authors,
    collect_task_models,
    find_task,
    latest_completed_contribution,
    review_exception_handle,
)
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


_PHYSICS_VAR_ALIASES: dict[str, str] = {
    "θbar": "α_param",
    "θeff": "α_eff",
    "f_pi": "c_1",
    "m_u": "μ_1",
    "m_d": "μ_2",
}


def _apply_symbol_substitutions(
    text: str,
    symbol_map: dict[str, str],
    namespaces: list[str] | None = None,
) -> str:
    """Apply Stage-1 anonymization substitutions consistently across code and linter diagnostics."""
    out = re.sub(r"\bLeanHEP(?:\.[A-Za-z0-9_']+)+\.", "BlindContext.", text)
    if namespaces:
        for ns in sorted(set(namespaces), key=len, reverse=True):
            out = re.sub(rf"\b{re.escape(ns)}\.", "BlindContext.", out)
    # Replace registered identifiers (longest first, word-bounded), skipping physics var keys handled below
    for orig in sorted(symbol_map, key=len, reverse=True):
        if orig in _PHYSICS_VAR_ALIASES:
            continue
        alias = symbol_map[orig]
        out = re.sub(rf"\b{re.escape(orig)}\b", alias, out)
    for pvar, nvar in _PHYSICS_VAR_ALIASES.items():
        if pvar in out:
            out = re.sub(rf"\b{re.escape(pvar)}\b", nvar, out)
    return out


def _anonymize_lint_report(
    report: dict[str, Any],
    file_alias: str,
    symbol_map: dict[str, str],
    namespaces: list[str] | None = None,
) -> dict[str, Any]:
    """Rewrite a junk-value/precondition lint report using Stage-1 file and declaration aliases."""
    anon_decls: list[dict[str, Any]] = []
    fallback_idx = 0
    for d_rep in report.get("declarations", []):
        raw_decl = str(d_rep.get("declaration", ""))
        short_name = raw_decl.rsplit(".", 1)[-1]
        decl_alias = symbol_map.get(short_name)
        if not decl_alias:
            fallback_idx += 1
            decl_alias = f"AnonDecl_{fallback_idx}"

        anon_preconds: list[dict[str, str]] = []
        for pc in d_rep.get("defensive_preconditions", []):
            raw_name = str(pc.get("name", ""))
            raw_type = str(pc.get("type", ""))
            anon_name = _apply_symbol_substitutions(raw_name, symbol_map, namespaces)
            anon_type = _apply_symbol_substitutions(raw_type, symbol_map, namespaces)
            raw_q = str(pc.get("failure_locus_question", ""))
            anon_q = raw_q.replace(f"`{raw_name} : {raw_type}`", f"`{anon_name} : {anon_type}`")
            anon_q = anon_q.replace(f"`{raw_name}`", f"`{anon_name}`")
            anon_preconds.append(
                {
                    "name": anon_name,
                    "type": anon_type,
                    "failure_locus_question": anon_q,
                }
            )

        anon_decls.append(
            {
                "kind": d_rep.get("kind"),
                "declaration": decl_alias,
                "line_start": d_rep.get("line_start"),
                "junk_value_hazards": list(d_rep.get("junk_value_hazards", [])),
                "defensive_preconditions": anon_preconds,
            }
        )

    return {
        "file": file_alias,
        "exists": bool(report.get("exists", True)),
        "declarations": anon_decls,
    }


def anonymize_lean_code(stripped_lean: str) -> tuple[str, dict[str, str]]:
    """Replace domain-specific module, structure, field, def, and theorem names with neutral symbols.

    Suppresses pre-training physics priors (e.g. 'StrongCP', 'theta_independent', 'chiralCondensate')
    when delegating Stage-1 back-translation to a Blind Math Worker subagent, while leaving all
    Lean keywords and Mathlib identifiers (`Filter.Tendsto`, `Complex.exp`, `Real.cos`, etc.) intact.
    """
    symbol_map: dict[str, str] = {}
    counts = {"Struct": 0, "Fn": 0, "Thm": 0, "field": 0}
    namespaces: list[str] = []

    def register(orig: str, category: str) -> str:
        if orig in symbol_map:
            return symbol_map[orig]
        counts[category] += 1
        alias = f"{category}_{counts[category]}"
        symbol_map[orig] = alias
        return alias

    # 1. Neutralize LeanHEP imports and namespace/end headers so topic names do not leak
    lines: list[str] = []
    in_structure = False
    decl_pat = re.compile(
        r"^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+|unsafe\s+|partial\s+)*"
        r"(?P<kind>structure|inductive|def|abbrev|theorem|lemma)\s+(?P<name>[A-Za-z0-9_']+(?:\.[A-Za-z0-9_']+)*)"
    )
    field_pat = re.compile(r"^(\s{2,})([A-Za-z_][A-Za-z0-9_']*)\s*:")

    for ln in stripped_lean.splitlines():
        s = ln.strip()
        if s.startswith("import LeanHEP."):
            lines.append("import BlindUpstreamDefs")
            continue
        ns_m = re.match(r"^\s*namespace\s+([A-Za-z0-9_.']+)", ln)
        if ns_m:
            in_structure = False
            namespaces.append(ns_m.group(1))
            lines.append("namespace BlindContext")
            continue
        if re.match(r"^\s*end\s+[A-Za-z0-9_.']+", ln):
            in_structure = False
            lines.append("end BlindContext")
            continue
        if s.startswith("open "):
            # Keep standard Mathlib opens (`Filter`, `Topology`, `BigOperators`), redact local ones
            kept_opens = [tok for tok in s[5:].split() if tok in ("Filter", "Topology", "BigOperators", "Classical", "Complex", "Real", "Finset", "Set")]
            if kept_opens:
                lines.append("open " + " ".join(kept_opens))
            continue

        dm = decl_pat.match(ln)
        if dm:
            dkind = dm.group("kind")
            dname = dm.group("name")
            if dkind in ("structure", "inductive"):
                in_structure = dkind == "structure"
                register(dname, "Struct")
            elif dkind in ("def", "abbrev"):
                in_structure = False
                register(dname, "Fn")
            else:
                in_structure = False
                register(dname, "Thm")
        elif in_structure:
            if not ln.startswith(" ") and s:
                in_structure = False
            else:
                fm = field_pat.match(ln)
                if fm and fm.group(2) not in ("where", "deriving", "extends"):
                    register(fm.group(2), "field")

        lines.append(ln)

    joined = "\n".join(lines)
    for pvar, nvar in _PHYSICS_VAR_ALIASES.items():
        if re.search(rf"\b{re.escape(pvar)}\b", joined):
            symbol_map[pvar] = nvar
    anonymized = _apply_symbol_substitutions(joined, symbol_map, namespaces)

    return anonymized, symbol_map


_GENERIC_NAMESPACE_SEGMENTS: set[str] = {
    "LeanHEP",
    "Topics",
    "Claims",
    "Defs",
    "Extensions",
    "Proofs",
    "Audits",
    "Common",
    "Provenance",
    "Real",
    "Complex",
    "Set",
    "Filter",
    "Topology",
    "BigOperators",
    "Classical",
    "Finset",
    "Matrix",
    "Fin",
    "Nat",
    "Int",
    "List",
    "Function",
    "Submodule",
    "LinearMap",
    "ContinuousLinearMap",
    "MeasureTheory",
    "Polynomial",
    "PowerSeries",
    "Algebra",
    "Module",
    "Derivation",
}


def _collect_upstream_lean_files(bare_sources: list[str], package: Path) -> list[str]:
    """Transitively collect imported `LeanHEP.*` files (excluding `Provenance`) in dependency-first order."""
    visited: set[str] = set()
    ordered: list[str] = []
    import_pat = re.compile(r"^\s*import\s+(LeanHEP\.[A-Za-z0-9_.']+)", re.MULTILINE)

    def visit_source(src: str) -> None:
        for mod in import_pat.findall(src):
            if mod == "LeanHEP.Common.Provenance":
                continue
            rel = (package / (mod.replace(".", "/") + ".lean")).as_posix()
            if rel in visited:
                continue
            fpath = REPO_ROOT / rel
            if not fpath.is_file():
                continue
            visited.add(rel)
            raw = fpath.read_text(encoding="utf-8")
            bare = _strip_provenance_records(strip_lean_comments_and_strings(raw))
            visit_source(bare)
            ordered.append(rel)

    for src in bare_sources:
        visit_source(src)
    return ordered


def _extract_upstream_decls(bare_lean: str) -> tuple[list[dict[str, Any]], list[str]]:
    """Extract top-level declaration blocks and namespace identifiers from a stripped upstream Lean file."""
    decl_pat = re.compile(
        r"^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+|unsafe\s+|partial\s+)*"
        r"(?P<kind>structure|inductive|def|abbrev|theorem|lemma)\s+(?P<name>[A-Za-z0-9_']+(?:\.[A-Za-z0-9_']+)*)"
    )
    boundary_pat = re.compile(
        r"^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+|unsafe\s+|partial\s+)*"
        r"(?:structure|inductive|def|abbrev|theorem|lemma|instance|class|namespace|section|end|variable|open|attribute|set_option)\b"
    )
    field_pat = re.compile(r"^(\s{2,})([A-Za-z_][A-Za-z0-9_']*)\s*:")

    lines = bare_lean.splitlines()
    namespaces: list[str] = []
    decls: list[dict[str, Any]] = []
    i = 0
    while i < len(lines):
        ln = lines[i]
        ns_m = re.match(r"^\s*namespace\s+([A-Za-z0-9_.']+)", ln)
        if ns_m:
            ns_full = ns_m.group(1)
            namespaces.append(ns_full)
            for seg in ns_full.split("."):
                if seg and seg not in _GENERIC_NAMESPACE_SEGMENTS:
                    namespaces.append(seg)
            i += 1
            continue
        dm = decl_pat.match(ln)
        if dm:
            dkind = dm.group("kind")
            dname = dm.group("name")
            block_lines = [ln]
            fields: list[str] = []
            j = i + 1
            while j < len(lines):
                nxt = lines[j]
                if nxt and not nxt.startswith(" ") and boundary_pat.match(nxt):
                    break
                block_lines.append(nxt)
                if dkind == "structure":
                    fm = field_pat.match(nxt)
                    if fm and fm.group(2) not in ("where", "deriving", "extends"):
                        fields.append(fm.group(2))
                j += 1
            while block_lines and not block_lines[-1].strip():
                block_lines.pop()
            block_text = "\n".join(block_lines)
            decls.append(
                {
                    "kind": dkind,
                    "name": dname,
                    "short_name": dname.rsplit(".", 1)[-1],
                    "fields": fields,
                    "block_text": block_text,
                    "tokens": set(re.findall(r"[A-Za-z_][A-Za-z0-9_']*", block_text)),
                }
            )
            i = j
            continue
        i += 1
    return decls, namespaces


def _build_upstream_anonymization(
    target_bare_sources: list[str],
    existing_symbol_maps: dict[str, dict[str, str]],
    package: Path,
) -> tuple[dict[str, str], list[str], str]:
    """Anonymize imported `LeanHEP.*` symbols and include referenced upstream definitions for Stage 1."""
    upstream_files = _collect_upstream_lean_files(target_bare_sources, package)
    upstream_namespaces: list[str] = []
    # Also harvest namespace segments from `import LeanHEP.*` lines even if a file is absent
    for src in target_bare_sources:
        for mod in re.findall(r"^\s*import\s+(LeanHEP\.[A-Za-z0-9_.']+)", src, flags=re.MULTILINE):
            for seg in mod.split("."):
                if seg and seg not in _GENERIC_NAMESPACE_SEGMENTS:
                    upstream_namespaces.append(seg)

    if not upstream_files:
        return {}, sorted(set(upstream_namespaces), key=len, reverse=True), ""

    all_upstream_decls: list[dict[str, Any]] = []
    for urel in upstream_files:
        raw = (REPO_ROOT / urel).read_text(encoding="utf-8")
        bare = _strip_provenance_records(strip_lean_comments_and_strings(raw))
        udecls, uns = _extract_upstream_decls(bare)
        all_upstream_decls.extend(udecls)
        upstream_namespaces.extend(uns)

    needed_tokens: set[str] = set()
    for src in target_bare_sources:
        needed_tokens.update(re.findall(r"[A-Za-z_][A-Za-z0-9_']*", src))

    # Fixed-point expansion: include upstream `structure`/`inductive`/`def`/`abbrev` transitively referenced
    included_indices: set[int] = set()
    changed = True
    while changed:
        changed = False
        for idx, d in enumerate(all_upstream_decls):
            if idx in included_indices:
                continue
            if d["kind"] in ("structure", "inductive", "def", "abbrev"):
                if d["name"] in needed_tokens or d["short_name"] in needed_tokens:
                    included_indices.add(idx)
                    needed_tokens.update(d["tokens"])
                    changed = True

    reserved: set[str] = set()
    for smap in existing_symbol_maps.values():
        reserved.update(smap.keys())

    upstream_map: dict[str, str] = {}
    ucounts = {"UpstreamStruct": 0, "UpstreamFn": 0, "UpstreamThm": 0, "ufield": 0}

    def reg_up(orig: str, cat: str) -> None:
        if orig in reserved or orig in upstream_map or orig in _PHYSICS_VAR_ALIASES:
            return
        ucounts[cat] += 1
        upstream_map[orig] = f"{cat}_{ucounts[cat]}"

    for idx, d in enumerate(all_upstream_decls):
        referenced = idx in included_indices or d["name"] in needed_tokens or d["short_name"] in needed_tokens
        if not referenced:
            continue
        if d["kind"] in ("structure", "inductive"):
            reg_up(d["name"], "UpstreamStruct")
            if d["short_name"] != d["name"]:
                reg_up(d["short_name"], "UpstreamStruct")
            for fld in d["fields"]:
                reg_up(fld, "ufield")
        elif d["kind"] in ("def", "abbrev"):
            reg_up(d["name"], "UpstreamFn")
            if d["short_name"] != d["name"]:
                reg_up(d["short_name"], "UpstreamFn")
        else:
            reg_up(d["name"], "UpstreamThm")
            if d["short_name"] != d["name"]:
                reg_up(d["short_name"], "UpstreamThm")

    dedup_ns = sorted(set(upstream_namespaces), key=len, reverse=True)
    combined_map: dict[str, str] = {}
    for smap in existing_symbol_maps.values():
        combined_map.update(smap)
    combined_map.update(upstream_map)

    included_blocks = [
        all_upstream_decls[idx]["block_text"]
        for idx in sorted(included_indices)
    ]
    if included_blocks:
        raw_defs = "\n\n".join(included_blocks)
        anon_defs = _apply_symbol_substitutions(raw_defs, combined_map, dedup_ns)
    else:
        anon_defs = ""

    return upstream_map, dedup_ns, anon_defs


def compute_backtranslation_sha256(text: str) -> str:
    return hashlib.sha256(text.strip().encode("utf-8")).hexdigest()


def _lock_file_path(review_id: str) -> Path:
    return BLIND_REVIEWS_DIR / f"{review_id.strip()}.json"


def resolve_review_and_target(task_or_review_id: str) -> tuple[Path, dict[str, Any] | None, dict[str, Any]]:
    """Accept either a review task ID (`R001-10`) or a primary task ID (`T001-10`)."""
    tdir, _, spec = find_task(task_or_review_id)
    if str(spec.get("track")) == "review":
        reviewed_tid = str(spec.get("reviews_task", ""))
        if not reviewed_tid:
            raise ValueError(f"Review task '{spec['id']}' is missing `reviews_task`.")
        _, _, target_spec = find_task(reviewed_tid)
        return tdir, spec, target_spec

    rev_spec: dict[str, Any] | None = None
    for p in sorted((tdir / "tasks").glob("R*.yaml")):
        cand = load_yaml(p, default={}) or {}
        if str(cand.get("reviews_task", "")).lower() == str(spec["id"]).lower():
            rev_spec = cand
    return tdir, rev_spec, spec


def _enforce_dual_independence(
    tdir: Path,
    rev_spec: dict[str, Any] | None,
    target_tid: str,
    allow_author_preview: bool = False,
) -> tuple[set[str], set[str]]:
    excluded = collect_task_authors(tdir, target_tid)
    excluded_models = collect_task_models(tdir, target_tid)
    if rev_spec:
        for ex in rev_spec.get("excluded_reviewers") or []:
            excluded.add(normalize_github_handle(str(ex)).lower())
        for em in rev_spec.get("excluded_models") or []:
            excluded_models.add(normalize_model_slug(str(em)))
        excluded.discard(review_exception_handle(tdir, str(rev_spec["id"]), target_tid) or "")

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
    return excluded, excluded_models


def prepare_blind_review_packet(
    task_or_review_id: str,
    stage: int = 1,
    anonymize: bool = False,
    allow_author_preview: bool = False,
) -> dict[str, Any]:
    """Generate Stage-1 (blind code/math only) or Stage-2 (unlocked ONLY after locking Stage 1!) packet."""
    if stage not in (1, 2):
        raise ValueError("`stage` must be 1 (blind back-translation) or 2 (unlocked after lock-stage1).")

    tdir, rev_spec, target_spec = resolve_review_and_target(task_or_review_id)
    target_tid = str(target_spec["id"])
    rev_key = str(rev_spec["id"]) if rev_spec else target_tid
    excluded, excluded_models = _enforce_dual_independence(
        tdir, rev_spec, target_tid, allow_author_preview=allow_author_preview
    )

    target_files = [str(f) for f in (target_spec.get("target_files") or [])]
    lean_files = [f for f in target_files if f.endswith(".lean") and (REPO_ROOT / f).is_file()]

    stripped_lean_modules: dict[str, str] = {}
    bare_sources: list[str] = []
    symbol_maps: dict[str, dict[str, str]] = {}
    file_aliases: dict[str, str] = {}
    file_namespaces: dict[str, list[str]] = {}
    kernel_declarations: list[dict[str, Any]] = []
    for lf in lean_files:
        raw_src = (REPO_ROOT / lf).read_text(encoding="utf-8")
        no_comments = strip_lean_comments_and_strings(raw_src)
        bare = _strip_provenance_records(no_comments)
        bare_sources.append(bare)
        file_namespaces[lf] = re.findall(r"^\s*namespace\s+([A-Za-z0-9_.']+)", bare, flags=re.MULTILINE)
        if stage == 1 and anonymize:
            anon_code, smap = anonymize_lean_code(bare)
            file_alias = f"BlindModule_{len(stripped_lean_modules) + 1}.lean"
            stripped_lean_modules[file_alias] = anon_code
            file_aliases[lf] = file_alias
            symbol_maps[lf] = smap
        else:
            stripped_lean_modules[lf] = bare

        for d in parse_lean_declarations(lf):
            if d["kind"] in ("theorem", "lemma", "def", "abbrev"):
                if stage == 1 and anonymize:
                    decl_name = symbol_maps[lf].get(d["short_name"], "(anonymized in stage 1)")
                    decl_file = file_aliases[lf]
                else:
                    decl_name = d["full_name"]
                    decl_file = lf
                kernel_declarations.append(
                    {
                        "kind": d["kind"],
                        "full_name": decl_name,
                        "file": decl_file,
                        "line": d["line_start"],
                        "has_direct_sorry": d["has_direct_sorry"],
                    }
                )

    upstream_map: dict[str, str] = {}
    upstream_namespaces: list[str] = []
    anonymized_upstream_definitions = ""
    if stage == 1 and anonymize and bare_sources:
        upstream_map, upstream_namespaces, anonymized_upstream_definitions = _build_upstream_anonymization(
            bare_sources, symbol_maps, package_path(lean_files[0])
        )
        if upstream_map or upstream_namespaces:
            for file_alias in list(stripped_lean_modules.keys()):
                stripped_lean_modules[file_alias] = _apply_symbol_substitutions(
                    stripped_lean_modules[file_alias], upstream_map, upstream_namespaces
                )
        if upstream_map:
            symbol_maps["BlindUpstreamDefs"] = upstream_map

    pinned_latex_sources: list[dict[str, Any]] = []
    public_claim_records: list[dict[str, Any]] = []
    target_set = set(target_files)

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
                and (not excluded or eb_gh in excluded)
            )
            if matches_lean or matches_lit_task:
                sref = it.get("source_ref") or {}
                pinned_latex_sources.append(
                    {
                        "id": it.get("id") if not (stage == 1 and anonymize) else f"SOURCE_{len(pinned_latex_sources) + 1}",
                        "kind": it.get("kind"),
                        "coord": f"{sref.get('file')}:L{sref.get('line_start')}-L{sref.get('line_end')}" if not (stage == 1 and anonymize) else f"L{sref.get('line_start')}-L{sref.get('line_end')}",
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

    if stage == 1:
        from .audit import lint_lean_file_for_junk_and_preconditions

        junk_lint = []
        for lf in lean_files:
            rep = lint_lean_file_for_junk_and_preconditions(lf)
            if anonymize:
                combined_smap = dict(upstream_map)
                combined_smap.update(symbol_maps[lf])
                combined_ns = list(file_namespaces.get(lf) or []) + upstream_namespaces
                rep = _anonymize_lint_report(
                    rep,
                    file_alias=file_aliases[lf],
                    symbol_map=combined_smap,
                    namespaces=combined_ns,
                )
            junk_lint.append(rep)
        if symbol_maps:
            BLIND_REVIEWS_DIR.mkdir(parents=True, exist_ok=True)
            dump_json(symbol_maps, BLIND_REVIEWS_DIR / f"{rev_key}_symbols.json")

        return {
            "stage": 1,
            "anonymized": anonymize,
            "review_task_id": rev_spec["id"] if rev_spec else None,
            "reviewed_task_id": target_tid,
            "reviewed_track": target_spec.get("track"),
            "excluded_reviewers": sorted(excluded),
            "excluded_models": sorted(excluded_models),
            "stage_1_blind_inspection": {
                "epistemic_firewall_rule": (
                    "Stage 2 (task title, public contribution summary, and claims.yaml badges) is HIDDEN until you "
                    "lock your blind back-translation via `./leanhep-cli review lock-stage1`. "
                    "If your harness supports subagents, hand ONLY `stripped_lean_code` (and `pinned_latex_sources` for "
                    "literature tasks) to a fresh Blind Math Worker subagent with ZERO repo context!"
                ),
                "anonymized_upstream_definitions": anonymized_upstream_definitions,
                "stripped_lean_code": stripped_lean_modules,
                "declarations": kernel_declarations,
                "junk_value_and_precondition_lint": junk_lint,
                "pinned_latex_sources": pinned_latex_sources if target_spec.get("track") == "literature" or not anonymize else [],
                "next_command": f'./leanhep-cli review lock-stage1 {rev_key} --backtranslation "<STRONGEST_CLAIM_JUSTIFIED_BY_TYPES_ALONE>"',
            },
        }

    # STAGE 2: Require pre-locked Stage-1 record!
    lock_path = _lock_file_path(rev_key)
    lock_rec = load_json(lock_path)
    if not isinstance(lock_rec, dict) or not lock_rec.get("stage1_sha256"):
        raise RuntimeError(
            f"Epistemic firewall active: Stage 2 for `{rev_key}` cannot be viewed yet!\n"
            f"1. Run `./leanhep-cli review prepare {rev_key} --stage 1 --anonymize` (ideally via a fresh blind subagent).\n"
            f"2. Lock your blind back-translation with `./leanhep-cli review lock-stage1 {rev_key} --backtranslation \"...\"`.\n"
            f"3. Then run `./leanhep-cli review prepare {rev_key} --stage 2`."
        )

    if not lock_rec.get("stage2_unlocked_at"):
        lock_rec["stage2_unlocked_at"] = utc_now_iso()
        dump_json(lock_rec, lock_path)

    saved_symbols = load_json(BLIND_REVIEWS_DIR / f"{rev_key}_symbols.json", default={}) or {}
    latest_sub = latest_completed_contribution(target_tid)

    return {
        "stage": 2,
        "review_task_id": rev_spec["id"] if rev_spec else None,
        "reviewed_task_id": target_tid,
        "reviewed_track": target_spec.get("track"),
        "locked_stage_1": {
            "blind_backtranslation": lock_rec["blind_backtranslation"],
            "stage1_sha256": lock_rec["stage1_sha256"],
            "locked_at": lock_rec["locked_at"],
            "stage2_unlocked_at": lock_rec["stage2_unlocked_at"],
            "symbol_legend": saved_symbols,
        },
        "stage_2_adversarial_breakage_and_public_audit": {
            "mandatory_checks": [
                "1. Compare your locked Stage-1 back-translation against `public_contribution_summary` and `public_claim_records` below — flag ANY scope overclaim!",
                "2. Division-by-zero (`a / 0 = 0` in Lean): Test roots of unity (e.g. w = exp(2 pi i / 3) at cutoffs N = 3k + 1) and check whether divided quantities can vanish.",
                "3. Non-vacuity & degenerate couplings: Verify all structure fields/hypotheses can hold simultaneously with non-zero physical couplings (e.g. B0, m_q, |lambda| > 0).",
                "4. Scope & status honesty: Verify `assumption`/`validity_limit` items are NOT marked `proved`, and fixed-cutoff / single-sign / single-implication lemmas mark broader literature equations `partially_proved` or `statement_ready` rather than `proved`.",
                "5. Summary back-reconstruction: Reconstruct formulas from `mathematical_summary` and `public_contribution_summary` alone at a non-trivial input (non-zero endpoint offset phi_i -> phi_f, shifted integration window [1,2] missing delta(0)) to catch dropped terms.",
            ],
            "task_title": target_spec.get("title"),
            "pinned_latex_sources": pinned_latex_sources,
            "public_contribution_summary": latest_sub.get("summary") if latest_sub else None,
            "public_claim_records": public_claim_records,
        },
    }


def lock_stage1_backtranslation(
    task_or_review_id: str,
    backtranslation: str,
    subagent_used: bool = False,
    force_reset: bool = False,
) -> dict[str, Any]:
    """Cryptographically lock Stage-1 blind back-translation prior to unlocking Stage 2."""
    cleaned = backtranslation.strip()
    if len(cleaned) < 25:
        raise ValueError("Stage-1 `--backtranslation` must be substantive (>= 25 characters).")

    tdir, rev_spec, target_spec = resolve_review_and_target(task_or_review_id)
    target_tid = str(target_spec["id"])
    rev_key = str(rev_spec["id"]) if rev_spec else target_tid
    _enforce_dual_independence(tdir, rev_spec, target_tid, allow_author_preview=False)

    lock_path = _lock_file_path(rev_key)
    existing = load_json(lock_path)
    if isinstance(existing, dict) and existing.get("stage1_sha256") and not force_reset:
        if existing.get("stage2_unlocked_at"):
            raise RuntimeError(
                f"Stage 1 for `{rev_key}` was already locked BEFORE Stage 2 was revealed "
                f"(sha256={existing['stage1_sha256'][:12]}...) and cannot be retroactively edited after seeing Stage 2!"
            )
        return existing

    BLIND_REVIEWS_DIR.mkdir(parents=True, exist_ok=True)
    record = {
        "review_task_id": rev_key,
        "reviewed_task_id": target_tid,
        "blind_backtranslation": cleaned,
        "stage1_sha256": compute_backtranslation_sha256(cleaned),
        "subagent_used": bool(subagent_used),
        "locked_at": utc_now_iso(),
        "stage2_unlocked_at": None,
    }
    dump_json(record, lock_path)
    return record


def format_blind_packet_markdown(packet: dict[str, Any]) -> str:
    stage = int(packet.get("stage", 1))
    if stage == 1:
        s1 = packet["stage_1_blind_inspection"]
        lines: list[str] = [
            f"# Blind Adversarial Review — STAGE 1 ONLY (`{packet.get('review_task_id') or packet['reviewed_task_id']}`)",
            f"- **Anonymized Identifiers:** `{packet.get('anonymized', False)}`",
            f"- **Excluded Reviewers:** `{', '.join(packet['excluded_reviewers']) or 'none'}`",
            f"- **Excluded Exact Models:** `{', '.join(packet.get('excluded_models', [])) or 'none'}`",
            "",
            "> **EPISTEMIC FIREWALL:** Stage 2 (task title, PR prose, `claims.yaml` statuses) is hidden.",
            f"> {s1['epistemic_firewall_rule']}",
            "",
        ]
        if s1.get("anonymized_upstream_definitions"):
            lines.append("## Anonymized Upstream Definitions (`BlindUpstreamDefs`)")
            lines.append("```lean")
            lines.append(s1["anonymized_upstream_definitions"])
            lines.append("```")
            lines.append("")
        for lf, code in s1["stripped_lean_code"].items():
            lines.append(f"## Stripped Lean Module: `{lf}`")
            lines.append("```lean")
            lines.append(code)
            lines.append("```")
            lines.append("")
        if s1.get("junk_value_and_precondition_lint"):
            lines.append("## Automated Junk-Value & Defensive-Precondition Linter")
            for f_rep in s1["junk_value_and_precondition_lint"]:
                for d_rep in f_rep.get("declarations", []):
                    lines.append(f"- **`{d_rep['declaration']}`** (L{d_rep['line_start']}):")
                    for hz in d_rep.get("junk_value_hazards", []):
                        lines.append(f"  - ⚠️ `{hz['hazard']}` (lines {hz['lines']}): {hz['audit_prompt']}")
                    for pc in d_rep.get("defensive_preconditions", []):
                        lines.append(f"  - 🔎 `{pc['name']} : {pc['type']}` — {pc['failure_locus_question']}")
            lines.append("")
        if s1["pinned_latex_sources"]:
            lines.append("## Pinned Verbatim LaTeX Excerpts")
            for src in s1["pinned_latex_sources"]:
                lines.append(f"- **`{src['id']}`** (`{src['kind']}`, `{src['coord']}`):")
                lines.append("  ```latex")
                for sl in str(src.get("latex_verbatim", "")).splitlines():
                    lines.append(f"  {sl}")
                lines.append("  ```")
            lines.append("")
        lines.append("## Next Step (Lock Stage 1 to Unlock Stage 2)")
        lines.append("```bash")
        lines.append(s1["next_command"])
        lines.append("```")
        return "\n".join(lines)

    locked = packet["locked_stage_1"]
    s2 = packet["stage_2_adversarial_breakage_and_public_audit"]
    lines = [
        f"# Blind Adversarial Review — STAGE 2 UNLOCKED (`{packet.get('review_task_id') or packet['reviewed_task_id']}`)",
        f"- **Locked Stage-1 SHA-256:** `{locked['stage1_sha256']}` (locked at `{locked['locked_at']}`)",
        f"- **Locked Blind Back-Translation:**\n  > {locked['blind_backtranslation']}",
        "",
    ]
    if locked.get("symbol_legend"):
        lines.append("### Symbol De-Anonymization Legend")
        for lf, smap in locked["symbol_legend"].items():
            pairs = ", ".join(f"`{alias} = {orig}`" for orig, alias in smap.items())
            lines.append(f"- `{lf}`: {pairs}")
        lines.append("")
    lines.append("## Mandatory Adversarial Breakage & Scope Checks")
    for chk in s2["mandatory_checks"]:
        lines.append(f"- {chk}")
    lines.append("")
    lines.append(f"**Original Task Title:** `{s2.get('task_title')}`")
    lines.append(
        f"**Public Contribution Summary (Scoreboard/Reports):**\n> {s2['public_contribution_summary'] or '(none)'}"
    )
    lines.append("")
    lines.append("**Public `claims.yaml` Statuses & Summaries:**")
    for cr in s2["public_claim_records"]:
        lines.append(
            f"- `{cr['id']}` [`status: {cr['formalization_status']}`] — **{cr['title']}**: {cr['mathematical_summary']}"
        )
    return "\n".join(lines)


def submit_adversarial_review(
    review_task_id: str,
    verdict: str,
    edge_cases_tested: str,
    summary: str,
    blind_backtranslation: str | None = None,
    witness_file: str | None = None,
    fault_category: str | None = None,
    anomaly_kind: str | None = None,
    anomaly_title: str | None = None,
    anomaly_summary: str | None = None,
    proposed_extension: str | None = None,
    anomaly_note_file: str | None = None,
    open_pr: bool = False,
) -> dict[str, Any]:
    """Validate pre-locked Stage-1 hash, Lean witness, and dual independence, then record review."""
    if verdict not in REVIEW_VERDICTS:
        raise ValueError(f"Invalid verdict '{verdict}'. Must be one of: {', '.join(REVIEW_VERDICTS)}")
    if verdict == "fault_found":
        if not fault_category or fault_category not in FAULT_CATEGORIES:
            raise ValueError(
                f"--fault-category is required when verdict=fault_found. Choose from: {', '.join(FAULT_CATEGORIES)}"
            )

    session = require_session()
    reviewer_gh = normalize_github_handle(session["github"])
    tdir, rev_spec, target_spec = resolve_review_and_target(review_task_id)
    if rev_spec is None:
        raise KeyError(f"'{review_task_id}' is not an active `track: review` task.")

    canonical_rev_id = str(rev_spec["id"])
    reviewed_tid = str(target_spec["id"])
    reviewed_track = str(target_spec.get("track", "proof"))

    # 1. Strict cross-user AND exact-model diversity enforcement
    excluded, excluded_models = _enforce_dual_independence(
        tdir, rev_spec, reviewed_tid, allow_author_preview=False
    )

    # 2. Enforce pre-locked Stage-1 blind back-translation (prevents post-Stage-2 retroactive editing!)
    lock_path = _lock_file_path(canonical_rev_id)
    lock_rec = load_json(lock_path)
    if not isinstance(lock_rec, dict) or not lock_rec.get("stage1_sha256"):
        raise RuntimeError(
            f"Cannot submit `{canonical_rev_id}` without a pre-locked Stage-1 blind back-translation!\n"
            f"Run `./leanhep-cli review prepare {canonical_rev_id} --stage 1 --anonymize`, then "
            f"`./leanhep-cli review lock-stage1 {canonical_rev_id} --backtranslation \"...\"` first."
        )

    locked_bt = str(lock_rec["blind_backtranslation"]).strip()
    locked_sha = str(lock_rec["stage1_sha256"])
    if blind_backtranslation is not None and blind_backtranslation.strip() != locked_bt:
        raise RuntimeError(
            "Epistemic firewall violation: `--blind-backtranslation` passed to `review submit` differs from "
            "the pre-locked Stage-1 text! Stage-1 back-translations cannot be altered after unlocking Stage 2."
        )
    resolved_bt = locked_bt

    for field_label, val in (
        ("Stage-1 backtranslation", resolved_bt),
        ("--edge-cases-tested", edge_cases_tested),
        ("--summary", summary),
    ):
        if len(val.strip()) < 25:
            raise ValueError(f"{field_label} must be substantive (>= 25 characters).")

    # 2b. Prose-vs-Lean check (skills/prose-verification), only if Lean-linked or strong-claim prose changed
    prose_check = require_prose_check(
        canonical_rev_id,
        summary,
        extra_prose={
            "edge_cases_tested": edge_cases_tested,
            "anomaly_title": anomaly_title,
            "anomaly_summary": anomaly_summary,
            "proposed_extension": proposed_extension,
        },
    )

    # 3. Verify literature provenance still passes
    ok_lit, lit_errs = verify_topic_literature(tdir.name, require_source=False)
    if not ok_lit:
        raise RuntimeError("Literature verification failed:\n- " + "\n- ".join(lit_errs))

    # 4. Enforce machine-checked Lean witness file for all Lean tracks (`statement`, `proof`, `extension`)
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
            f"containing at least one `sorry`-free `theorem` or `lemma`."
        )

    if resolved_witness:
        check_targets(tdir, [resolved_witness])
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

    # 5. Write structured review record under topics/<topic>/reviews/<review_task_id>.yaml
    review_path = tdir / "reviews" / f"{canonical_rev_id}.yaml"
    review_record: dict[str, Any] = {
        "review_task_id": canonical_rev_id,
        "reviewed_task_id": reviewed_tid,
        "reviewed_track": reviewed_track,
        "topic": tdir.name,
        "verdict": verdict,
        "fault_category": fault_category if verdict == "fault_found" else None,
        "blind_backtranslation": resolved_bt,
        "stage1_sha256": locked_sha,
        "stage1_locked_at": lock_rec.get("locked_at"),
        "stage1_subagent_used": bool(lock_rec.get("subagent_used", False)),
        "stage2_unlocked_at": lock_rec.get("stage2_unlocked_at") or utc_now_iso(),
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

    # 5b. Optional Paper-Anomaly Proposal (even when verdict == 'certified'!)
    anomaly_info: dict[str, Any] | None = None
    if anomaly_kind or anomaly_title or anomaly_summary:
        if not (anomaly_kind and anomaly_title and anomaly_summary):
            raise ValueError(
                "Provide all three of --anomaly-kind, --anomaly-title, and --anomaly-summary when reporting a paper anomaly."
            )
        from .audit import record_paper_anomaly

        anomaly_info = record_paper_anomaly(
            topic_query=tdir.name,
            kind=anomaly_kind,
            title=anomaly_title,
            summary=anomaly_summary,
            source_task_id=reviewed_tid,
            proposed_extension=proposed_extension,
            note_file=anomaly_note_file,
            witness_file=resolved_witness,
            open_pr=False,
        )
        review_record["paper_anomaly_id"] = anomaly_info["anomaly_id"]
        dump_yaml(review_record, review_path)

    # 6. Write append-only signed contribution manifest
    now_utc = dt.datetime.now(dt.timezone.utc)
    ts = now_utc.strftime("%Y%m%dT%H%M%SZ")
    month = now_utc.strftime("%Y-%m")
    short_uid = uuid.uuid4().hex[:6]
    contrib_id = f"{ts}_{reviewer_gh}_{canonical_rev_id}_{short_uid}"
    manifest_path = CONTRIBUTIONS_DIR / month / f"{contrib_id}.json"

    artifacts = [review_path.relative_to(REPO_ROOT).as_posix()]
    if resolved_witness:
        artifacts.append(resolved_witness)
    if anomaly_info:
        artifacts.append(anomaly_info["anomaly_file"])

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
            "stage1_subagent_used": bool(lock_rec.get("subagent_used", False)),
        },
        "github_issue": rev_spec.get("github_issue"),
        "created_at": utc_now_iso(),
        "prose_check": prose_check,
    }
    dump_json(manifest_payload, manifest_path)

    if ACTIVE_TASK_FILE.exists():
        ACTIVE_TASK_FILE.unlink()
    lock_path.unlink(missing_ok=True)
    (BLIND_REVIEWS_DIR / f"{canonical_rev_id}_symbols.json").unlink(missing_ok=True)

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
        "stage1_sha256": locked_sha,
        "witness_theorems": witness_theorems,
        "paper_anomaly": anomaly_info,
        **git_info,
    }
