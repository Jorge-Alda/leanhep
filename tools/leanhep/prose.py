"""Provider-agnostic prose-vs-Lean verification gate.

Before `submit`, `review submit` and `audit submit`, the contributor's agent checks that every
piece of prose (Lean docstrings, `ProvenanceRecord`s, `claims.yaml` text and statuses, the
`--summary` that becomes the commit message and PR body) states exactly what the Lean
declarations prove. The procedure lives in `skills/prose-verification/SKILL.md`; this module only
does the deterministic part:

- `prose_scope` decides whether a check is needed at all. It is needed only when the branch
  changes a `.lean` file or a `claims.yaml` item that is linked to Lean (non-empty `lean_refs`
  or a status other than `extracted`). Literature-only, notes-only and YAML-only work is exempt.
- `attest_prose_check` records the verdict, keyed by a SHA-256 fingerprint of the in-scope files'
  contents and of the summary. Any later edit to those files or to the summary invalidates it.
- `require_prose_check` is called by the submit commands and refuses to proceed without a passing
  attestation whose fingerprint still matches.

`checkpoint` is deliberately NOT gated: it is the low-token escape hatch and must always work.

The check is run by the session's own model (in-session, or in a fresh subagent on that same
model). The attestation records that model; no model is ever pinned here.

Human opt-out: `LEANHEP_SKIP_PROSE_CHECK=1`. When a check was required and is bypassed this way,
the manifest records `skipped` (with the reason), so reviewers can see it.
"""

from __future__ import annotations

import hashlib
import os
import re
import subprocess
from pathlib import Path
from typing import Any

from .workspaces import package_path
from .constants import LOCAL_STATE_DIR, REPO_ROOT
from .datafmt import _fallback_yaml_load, dump_json, load_json
from .session import normalize_model_slug, require_session, utc_now_iso

try:  # pragma: no cover - optional dependency, mirrors datafmt
    import yaml as _pyyaml  # type: ignore
except Exception:  # pragma: no cover
    _pyyaml = None

PROSE_CHECKS_DIR = LOCAL_STATE_DIR / "prose_checks"
SKIP_ENV = "LEANHEP_SKIP_PROSE_CHECK"
SKILL_PATH = "skills/prose-verification/SKILL.md"
CLAIMS_RE = re.compile(r"^topics/[^/]+/literature/[^/]+/claims\.yaml$")
VERDICT_RE = re.compile(r"^\s*VERDICT:\s*(PASS|FAIL)\b", re.IGNORECASE)
LITERATURE_ONLY_STATUSES = {"", "extracted"}
PROSE_VERDICTS = ("pass", "fail")

# Deterministic prose-vs-Lean check patterns (emitted as `P-01`, `P-02`, ... by `prose prepare`)
TOTALIZED_POWER_RE = re.compile(
    r"(?<![.\d])0\s*\^\s*(?:\{\s*([a-zA-Z][a-zA-Z0-9_]*)\s*\}|\(\s*([a-zA-Z][a-zA-Z0-9_]*)\s*\)|([a-zA-Z][a-zA-Z0-9_]*))\s*=\s*0\b"
)
TOTALIZED_POWER_OK_RE = re.compile(
    r"(?:≠\s*0|!=\s*0|\\neq\s*0|\bnonzero\b|\bnon-zero\b|\bpositive\b|>\s*0|0\s*\^\s*0\s*=\s*1|0\s*\^\s*\(0\s*:\s*[ℤℕ]\)\s*=\s*1)",
    re.IGNORECASE,
)
POLE_OR_ZERO_DIV_RE = re.compile(r"\bpole(?:s)?\b|(?<!\d)0\s*/\s*0(?!\d)", re.IGNORECASE)
LITERATURE_STRONG_CLAIM_RE = re.compile(
    r"\b(?:necessary|necessarily|sufficient|if and only if|iff|only at|only when|only for|"
    r"at every|for every|for all|always|never|every nonzero|Jordan block(?:s)?)\b",
    re.IGNORECASE,
)
PROV_HEAD_RE = re.compile(
    r"^\s*(?:noncomputable\s+|private\s+)?def\s+([A-Za-z_][A-Za-z0-9_'.]*)\s*:\s*ProvenanceRecord\s*(where|:=)"
)
DECL_RE = re.compile(
    r"^\s*(?:(?:noncomputable|private|protected|public|partial|unsafe)\s+)*"
    r"(?:def|theorem|lemma|abbrev|structure|inductive|class|instance|axiom)\s+([A-Za-z_][A-Za-z0-9_'.]*)"
)
NAMESPACE_RE = re.compile(r"^\s*namespace\s+([A-Za-z_][A-Za-z0-9_'.]*)\s*$")
END_RE = re.compile(r"^\s*end(?:\s+([A-Za-z_][A-Za-z0-9_'.]*))?\s*$")
IMPORT_RE = re.compile(r"^\s*import\s+(LeanHEP\.[A-Za-z0-9_.]+)\s*$")
BACKTICK_RE = re.compile(r"`([A-Za-z_][A-Za-z0-9_.]*)`")
QUALIFIED_REF_RE = re.compile(r"^(?:LeanHEP|T\d{3}_\d+|R\d{3}_\d+|F\d{3}_\d+|D\d{3}_\d+|AnalyticInsertion|Extensions|Audits)\.[A-Za-z0-9_.]+$")
LONG_SNAKE_REF_RE = re.compile(r"^[a-z][A-Za-z0-9]*_[A-Za-z0-9_]+$")
FINDING_ID_RE = re.compile(r"\bP-\d{2,}\b")
DOMAIN_DIV_RE = re.compile(r"(?<![/\-])/(?![/\-])|⁻¹")
MAX_LITERATURE_NOTE_ITEMS = 25


# --------------------------------------------------------------------------- git helpers


def _git(root: Path, *args: str) -> tuple[int, str]:
    try:
        proc = subprocess.run(["git", *args], cwd=root, capture_output=True, text=True, check=False)
    except FileNotFoundError:
        return 1, ""
    return proc.returncode, proc.stdout


def _git_lines(root: Path, *args: str) -> list[str]:
    code, out = _git(root, *args)
    if code != 0:
        return []
    return [ln.strip() for ln in out.splitlines() if ln.strip()]


def diff_base(root: Path = REPO_ROOT) -> str | None:
    """Commit the branch is compared against: merge-base with origin/main (or main), else HEAD."""
    for ref in ("origin/main", "main"):
        base = _git_lines(root, "merge-base", ref, "HEAD")
        if base:
            return base[0]
    head = _git_lines(root, "rev-parse", "--verify", "HEAD")
    return head[0] if head else None


def changed_files(root: Path = REPO_ROOT, base: str | None = None) -> list[str]:
    """Files changed on the branch: committed since `base`, staged, unstaged and untracked."""
    files: set[str] = set()
    if base:
        files.update(_git_lines(root, "diff", "--name-only", base))
    files.update(_git_lines(root, "diff", "--name-only", "HEAD"))
    files.update(_git_lines(root, "ls-files", "--others", "--exclude-standard"))
    return sorted(files)


# --------------------------------------------------------------------------- scope


def _loads_yaml(text: str) -> Any:
    if not text.strip():
        return None
    try:
        if _pyyaml is not None:
            return _pyyaml.safe_load(text)
        return _fallback_yaml_load(text)
    except Exception:
        return None


def _items_by_id(doc: Any) -> dict[str, dict[str, Any]]:
    out: dict[str, dict[str, Any]] = {}
    if isinstance(doc, dict):
        for it in doc.get("items") or []:
            if isinstance(it, dict) and it.get("id"):
                out[str(it["id"])] = it
    return out


def _is_lean_linked(item: dict[str, Any]) -> bool:
    status = str(item.get("formalization_status") or "").strip()
    return bool(item.get("lean_refs")) or status not in LITERATURE_ONLY_STATUSES


def _has_strong_literature_claim(item: dict[str, Any]) -> bool:
    """Detect `extracted` items whose prose asserts necessity, universality, or degeneracy structure."""
    text = " ".join(str(item.get(k) or "") for k in ("mathematical_summary", "notes"))
    return bool(LITERATURE_STRONG_CLAIM_RE.search(text))


def lean_linked_claim_changes(root: Path, rel_path: str, base: str | None) -> tuple[list[str], list[str]]:
    """Return `(all_in_scope_ids, literature_only_strong_claim_ids)` edited since `base`."""
    path = root / rel_path
    new_text = path.read_text(encoding="utf-8") if path.is_file() else ""
    old_text = ""
    if base:
        code, out = _git(root, "show", f"{base}:{rel_path}")
        if code == 0:
            old_text = out
    new_items = _items_by_id(_loads_yaml(new_text))
    old_items = _items_by_id(_loads_yaml(old_text))
    if new_text.strip() and not new_items and new_text != old_text:
        # Unparseable but edited: be conservative and treat it as in scope.
        return ["<unparsed>"], []
    changed: list[str] = []
    lit_notes: list[str] = []
    for item_id, item in new_items.items():
        old = old_items.get(item_id)
        if old == item:
            continue
        if _is_lean_linked(item) or (old is not None and _is_lean_linked(old)):
            changed.append(item_id)
        elif _has_strong_literature_claim(item):
            changed.append(item_id)
            lit_notes.append(item_id)
    return changed, lit_notes


def prose_scope(root: Path = REPO_ROOT) -> dict[str, Any]:
    """Decide whether a prose-vs-Lean check is required and which files it covers."""
    base = diff_base(root)
    files = changed_files(root, base)
    lean_files = [f for f in files if f.endswith(".lean")]
    claims: dict[str, list[str]] = {}
    lit_notes: dict[str, list[str]] = {}
    for f in files:
        if CLAIMS_RE.match(f):
            ids, strong_ids = lean_linked_claim_changes(root, f, base)
            if ids:
                claims[f] = ids
            if strong_ids:
                lit_notes[f] = strong_ids
    in_scope = sorted(set(lean_files) | set(claims))
    return {
        "required": bool(in_scope),
        "base": base,
        "lean_files": lean_files,
        "claims_items": claims,
        "literature_notes_items": lit_notes,
        "files": in_scope,
    }


# --------------------------------------------------------------------------- deterministic lint


def _strip_lean_line_comment(line: str) -> str:
    """Strip a `-- ...` Lean line comment outside double-quoted string literals."""
    in_str = False
    esc = False
    i = 0
    while i < len(line):
        ch = line[i]
        if esc:
            esc = False
        elif ch == "\\" and in_str:
            esc = True
        elif ch == '"':
            in_str = not in_str
        elif not in_str and ch == "-" and i + 1 < len(line) and line[i + 1] == "-":
            return line[:i]
        i += 1
    return line


def _extract_lean_docstrings(text: str) -> list[tuple[int, str, bool]]:
    """Return `(start_line_1idx, content, is_module_doc)` for all `/-! ... -/` and `/-- ... -/` blocks."""
    out: list[tuple[int, str, bool]] = []
    i = 0
    line = 1
    n = len(text)
    while i < n - 2:
        if text[i] == "\n":
            line += 1
            i += 1
            continue
        if text[i : i + 3] in ("/-!", "/--"):
            is_mod = text[i + 2] == "!"
            start_line = line
            end = text.find("-/", i + 3)
            if end == -1:
                break
            content = text[i + 3 : end]
            out.append((start_line, content, is_mod))
            line += text[i : end + 2].count("\n")
            i = end + 2
            continue
        i += 1
    return out


def _collect_lean_decls(text: str) -> tuple[set[str], set[str], set[str]]:
    """Return `(short_names, full_names, imported_modules)` for a Lean source file."""
    short: set[str] = set()
    full: set[str] = set()
    imports: set[str] = set()
    ns_stack: list[str] = []
    for raw in text.splitlines():
        imp = IMPORT_RE.match(raw)
        if imp:
            imports.add(imp.group(1))
            continue
        code = _strip_lean_line_comment(raw)
        ns = NAMESPACE_RE.match(code)
        if ns:
            ns_stack.append(ns.group(1))
            continue
        en = END_RE.match(code)
        if en:
            if en.group(1) and ns_stack:
                if ns_stack[-1] == en.group(1):
                    ns_stack.pop()
            elif ns_stack:
                ns_stack.pop()
            continue
        dm = DECL_RE.match(code)
        if dm:
            name = dm.group(1)
            short.add(name)
            short.add(name.rsplit(".", 1)[-1])
            prefix = ".".join(ns_stack)
            if prefix:
                full.add(f"{prefix}.{name}")
                # Allow suffix matches relative to enclosing namespaces
                parts = prefix.split(".")
                for k in range(len(parts)):
                    full.add(".".join(parts[k:]) + "." + name)
            else:
                full.add(name)
    return short, full, imports


def _collect_repo_claims(root: Path) -> tuple[dict[str, dict[str, Any]], dict[tuple[str, str], list[dict[str, Any]]]]:
    """Load all `claims.yaml` items keyed by `id` and grouped by `(inspire_key, source_ref.file)`."""
    by_id: dict[str, dict[str, Any]] = {}
    by_file: dict[tuple[str, str], list[dict[str, Any]]] = {}
    for p in sorted(root.glob("topics/*/literature/*/claims.yaml")):
        doc = _loads_yaml(p.read_text(encoding="utf-8"))
        if not isinstance(doc, dict):
            continue
        doc_key = str(doc.get("inspire_key") or "")
        for it in doc.get("items") or []:
            if not isinstance(it, dict) or not it.get("id"):
                continue
            iid = str(it["id"])
            by_id[iid] = it
            sr = it.get("source_ref")
            if isinstance(sr, dict) and sr.get("file"):
                ikey = str(it.get("inspire_key") or doc_key)
                by_file.setdefault((ikey, str(sr["file"])), []).append(it)
    return by_id, by_file


def _parse_provenance_records(text: str) -> list[dict[str, Any]]:
    """Extract `ProvenanceRecord` definitions (including `{ base with ... }` updates)."""
    lines = text.splitlines()
    records: list[dict[str, Any]] = []
    by_name: dict[str, dict[str, Any]] = {}
    i = 0
    while i < len(lines):
        m = PROV_HEAD_RE.match(lines[i])
        if not m:
            i += 1
            continue
        rec_name = m.group(1)
        start_line = i + 1
        chunk_lines = [_strip_lean_line_comment(lines[i])]
        j = i + 1
        while j < len(lines):
            raw = lines[j]
            stripped = raw.strip()
            if j > i and stripped and not raw[0].isspace():
                break
            chunk_lines.append(_strip_lean_line_comment(raw))
            j += 1
        block = "\n".join(chunk_lines)
        rec: dict[str, Any] = {"name": rec_name, "line": start_line}
        upd = re.search(r"\{\s*([A-Za-z_][A-Za-z0-9_']*)\s+with\b", block)
        if upd and upd.group(1) in by_name:
            base = by_name[upd.group(1)]
            for k in ("registryId", "leanDecl", "file", "lineStart", "lineEnd", "latexLabel", "inspireKey"):
                if k in base:
                    rec[k] = base[k]
        for key in ("registryId", "leanDecl", "file", "inspireKey"):
            km = re.search(rf"\b{key}\s*:=\s*\"([^\"]*)\"", block)
            if km:
                rec[key] = km.group(1)
        for key in ("lineStart", "lineEnd"):
            km = re.search(rf"\b{key}\s*:=\s*(\d+)", block)
            if km:
                rec[key] = int(km.group(1))
        lm = re.search(r"\blatexLabel\s*:=\s*(?:some\s+\"([^\"]*)\"|(none)\b)", block)
        if lm:
            rec["latexLabel"] = lm.group(1) if lm.group(1) is not None else None
        by_name[rec_name] = rec
        records.append(rec)
        i = j
    return records


def _ranges_overlap(a0: int, a1: int, b0: int, b1: int) -> bool:
    return a0 <= b1 and b0 <= a1


def _strip_comments_for_code_scan(text: str) -> str:
    """Remove block comments and `--` comments so division detection checks Lean code, not prose."""
    text = re.sub(r"/-[\s\S]*?-/", " ", text)
    return "\n".join(_strip_lean_line_comment(ln) for ln in text.splitlines())


def _normalize_extra_prose(extra_prose: dict[str, str | None] | None) -> dict[str, str]:
    if not extra_prose:
        return {}
    out: dict[str, str] = {}
    for k, v in sorted(extra_prose.items()):
        norm = " ".join((v or "").split())
        if norm:
            out[str(k)] = norm
    return out


def lint_prose_findings(
    scope: dict[str, Any],
    summary: str | None = None,
    root: Path = REPO_ROOT,
    extra_prose: dict[str, str | None] | None = None,
) -> list[dict[str, str]]:
    """Run deterministic prose-vs-Lean checks and return numbered `P-xx` findings."""
    raw_findings: list[dict[str, str]] = []
    claims_by_id, claims_by_file = _collect_repo_claims(root)

    def add(category: str, location: str, message: str, excerpt: str = "") -> None:
        raw_findings.append(
            {
                "category": category,
                "location": location,
                "message": message,
                "excerpt": " ".join(excerpt.split())[:220],
            }
        )

    def scan_text_patterns(text: str, location: str, has_div_code: bool) -> None:
        if not text.strip():
            return
        for sent in re.split(r"(?<=[.!?])\s+|\n+", text):
            if not sent.strip():
                continue
            for m in TOTALIZED_POWER_RE.finditer(sent):
                exp_var = m.group(1) or m.group(2) or m.group(3)
                if not TOTALIZED_POWER_OK_RE.search(sent):
                    add(
                        "totalized_power",
                        location,
                        f"Writes `{m.group(0)}` without excluding `{exp_var} = 0`. In Lean 4, `0 ^ 0 = 1` for both `ℕ` and `ℤ` powers; explicitly state `{exp_var} ≠ 0` (and `0 ^ 0 = 1`).",
                        sent,
                    )
            if has_div_code:
                pm = POLE_OR_ZERO_DIV_RE.search(sent)
                if pm:
                    add(
                        "pole_vs_zero",
                        location,
                        f"Mentions `{pm.group(0)}` on a file containing division. Verify each denominator zero: distinguish (a) removable singularity (finite punctured limit), (b) `nonzero / 0 = 0`, and (c) `0 / 0 = 0`.",
                        sent,
                    )

    known_short: set[str] = set()
    known_full: set[str] = set()
    known_modules: set[str] = set()
    any_div_code = False
    # Docstrings may legitimately cross-reference audit witness files (not imported to avoid cycles).
    audit_short: set[str] = set()
    audit_full: set[str] = set()
    packages = {package_path(rel) for rel in scope.get("lean_files") or []} or {Path(".")}
    for ap in sorted(p for pkg in packages for p in (root / pkg).glob("LeanHEP/Topics/*/Audits/*.lean")):
        ashort, afull, _ = _collect_lean_decls(ap.read_text(encoding="utf-8"))
        audit_short |= ashort
        audit_full |= afull

    # Load all changed .lean files + their local LeanHEP imports
    lean_texts: dict[str, str] = {}
    for rel in scope.get("lean_files") or []:
        p = root / rel
        if not p.is_file():
            continue
        txt = p.read_text(encoding="utf-8")
        lean_texts[rel] = txt
        code_only = _strip_comments_for_code_scan(txt)
        has_div = bool(DOMAIN_DIV_RE.search(code_only))
        if has_div:
            any_div_code = True
        short, full, imports = _collect_lean_decls(txt)
        known_short |= short
        known_full |= full
        known_modules |= imports
        workspace = root / package_path(rel)
        known_modules.add(".".join(p.relative_to(workspace).with_suffix("").parts))
        for imp in sorted(imports):
            imp_path = workspace / (imp.replace(".", "/") + ".lean")
            if imp_path.is_file():
                ishort, ifull, _ = _collect_lean_decls(imp_path.read_text(encoding="utf-8"))
                known_short |= ishort
                known_full |= ifull

        # 1. Scan docstrings for totalized-op shorthand & missing declaration refs
        for start_line, doc, is_mod in _extract_lean_docstrings(txt):
            loc = f"{rel}:{start_line}"
            scan_text_patterns(doc, loc, has_div)
            if is_mod:
                seen_refs: set[str] = set()
                for bm in BACKTICK_RE.finditer(doc):
                    tok = bm.group(1)
                    if tok in seen_refs:
                        continue
                    seen_refs.add(tok)
                    if _is_missing_decl_ref(
                        tok, known_short | audit_short, known_full | audit_full, known_modules
                    ):
                        add(
                            "missing_decl_ref",
                            loc,
                            f"Backticked reference `{tok}` does not match any declaration in `{rel}`, its imported local `LeanHEP.*` modules, or audit witness files.",
                            tok,
                        )

        # 2. Cross-check ProvenanceRecords against claims.yaml and local declarations
        for rec in _parse_provenance_records(txt):
            loc = f"{rel}:{rec['line']}"
            ldecl = rec.get("leanDecl")
            if ldecl and ldecl not in full and ldecl.rsplit(".", 1)[-1] not in short:
                add(
                    "provenance_mismatch",
                    loc,
                    f"`{rec['name']}.leanDecl` references `{ldecl}`, which was not found in `{rel}`.",
                    ldecl,
                )
            rid = rec.get("registryId")
            if not rid:
                continue
            claim = claims_by_id.get(rid)
            if claim is None:
                # Only flag missing registryId when claims.yaml exists for that paper/repo
                if claims_by_id:
                    add(
                        "provenance_mismatch",
                        loc,
                        f"`{rec['name']}.registryId` `{rid}` was not found in any `claims.yaml`.",
                        rid,
                    )
                continue
            sr = claim.get("source_ref") if isinstance(claim.get("source_ref"), dict) else {}
            r_file = rec.get("file")
            c_file = sr.get("file")
            if r_file and c_file and r_file != c_file:
                add(
                    "provenance_mismatch",
                    loc,
                    f"`{rec['name']}` cites file `{r_file}`, but `{rid}` in `claims.yaml` cites `{c_file}`.",
                    rid,
                )
            r0, r1 = rec.get("lineStart"), rec.get("lineEnd")
            c0, c1 = sr.get("line_start"), sr.get("line_end")
            if isinstance(r0, int) and isinstance(r1, int) and isinstance(c0, int) and isinstance(c1, int):
                if not _ranges_overlap(r0, r1, c0, c1):
                    ikey = rec.get("inspireKey") or str(claim.get("inspire_key") or "")
                    overlaps = [
                        f"{it['id']} (L{it['source_ref']['line_start']}–{it['source_ref']['line_end']})"
                        for it in claims_by_file.get((ikey, str(r_file or c_file or "")), [])
                        if isinstance(it.get("source_ref", {}).get("line_start"), int)
                        and isinstance(it.get("source_ref", {}).get("line_end"), int)
                        and _ranges_overlap(r0, r1, it["source_ref"]["line_start"], it["source_ref"]["line_end"])
                    ]
                    hint = f" Overlapping entries in `claims.yaml`: {', '.join(overlaps[:6])}." if overlaps else ""
                    add(
                        "provenance_mismatch",
                        loc,
                        f"`{rec['name']}` cites `{rid}` (`L{c0}–{c1}`), which does not overlap the record's own span `L{r0}–{r1}`.{hint}",
                        f"{rid} L{c0}-{c1} vs L{r0}-{r1}",
                    )
            r_lbl = rec.get("latexLabel")
            c_lbl = sr.get("latex_label")
            if r_lbl and c_lbl and r_lbl != c_lbl:
                add(
                    "provenance_mismatch",
                    loc,
                    f"`{rec['name']}` specifies `latexLabel := some \"{r_lbl}\"`, but `{rid}` in `claims.yaml` has `latex_label: \"{c_lbl}\"`.",
                    f"{r_lbl} vs {c_lbl}",
                )

    # 3. Scan in-scope claims.yaml items (including `literature_notes_items` strong assertions)
    lit_note_set = {f: set(ids) for f, ids in (scope.get("literature_notes_items") or {}).items()}
    for cpath, ids in (scope.get("claims_items") or {}).items():
        p = root / cpath
        if not p.is_file():
            continue
        items = _items_by_id(_loads_yaml(p.read_text(encoding="utf-8")))
        lit_count = 0
        for iid in ids:
            it = items.get(iid)
            if not it:
                continue
            lrefs = it.get("lean_refs") or []
            if str(it.get("formalization_status") or "extracted") == "extracted" and isinstance(lrefs, list) and lrefs:
                add(
                    "stale_extracted_status",
                    f"{cpath}#{iid}",
                    f"`{iid}` is marked `formalization_status: extracted` but already has {len(lrefs)} `lean_refs` entry(ies). Reassess its status (`encoded_as_hypothesis`, `defined`, `partially_proved`, etc.) or explain in `notes` why the links do not cover it.",
                    f"{iid} ({len(lrefs)} lean_refs)",
                )
            combined = " ".join(str(it.get(k) or "") for k in ("mathematical_summary", "notes"))
            scan_text_patterns(combined, f"{cpath}#{iid}", any_div_code)
            if iid in lit_note_set.get(cpath, set()) and lit_count < MAX_LITERATURE_NOTE_ITEMS:
                lit_count += 1
                m = LITERATURE_STRONG_CLAIM_RE.search(combined)
                kw = m.group(0) if m else "strong claim"
                add(
                    "literature_strong_claim",
                    f"{cpath}#{iid}",
                    f"Extracted item asserts `{kw}` in summary/notes. Probe origin/boundary degeneracies (e.g., `k = 0, m_I = 0`, `φ = π`, `cos δ = -1`) and verify `necessary` vs `sufficient`.",
                    combined,
                )

    # 4. Scan draft --summary and optional extra_prose fields
    prose_fields: list[tuple[str, str]] = []
    if summary and summary.strip():
        prose_fields.append(("--summary", summary))
    for k, v in _normalize_extra_prose(extra_prose).items():
        prose_fields.append((f"--{k.replace('_', '-')}", v))
    for loc, text in prose_fields:
        scan_text_patterns(text, loc, any_div_code)
        if lean_texts:
            seen_refs: set[str] = set()
            for bm in BACKTICK_RE.finditer(text):
                tok = bm.group(1)
                if tok in seen_refs:
                    continue
                seen_refs.add(tok)
                if _is_missing_decl_ref(tok, known_short, known_full, known_modules):
                    add(
                        "missing_decl_ref",
                        loc,
                        f"Backticked reference `{tok}` in `{loc}` does not match any declaration in the in-scope `.lean` file(s) or their local imports.",
                        tok,
                    )

    findings: list[dict[str, str]] = []
    for idx, item in enumerate(raw_findings, start=1):
        findings.append({"id": f"P-{idx:02d}", **item})
    return findings


def _is_missing_decl_ref(tok: str, short: set[str], full: set[str], modules: set[str]) -> bool:
    """High-precision check for whether a backticked token looks like a missing Lean declaration."""
    if tok in short or tok in full or tok in modules:
        return False
    tail = tok.rsplit(".", 1)[-1]
    if tail in short or tok.endswith(".lean"):
        return False
    if QUALIFIED_REF_RE.match(tok):
        # Skip plain module paths if they point to an existing file-style prefix like `LeanHEP.Topics.X`
        if tok.startswith("LeanHEP.") and not any(tok.startswith(m + ".") for m in modules):
            return False
        return True
    if len(tok) >= 10 and LONG_SNAKE_REF_RE.match(tok):
        return True
    return False


# --------------------------------------------------------------------------- fingerprint


def _normalize_summary(summary: str | None) -> str:
    return " ".join((summary or "").split())


def fingerprint(
    files: list[str],
    summary: str | None,
    root: Path = REPO_ROOT,
    extra_prose: dict[str, str | None] | None = None,
) -> str:
    """SHA-256 over in-scope file contents, normalized summary, and any non-empty extra prose fields."""
    h = hashlib.sha256()
    for rel in sorted(files):
        p = root / rel
        digest = hashlib.sha256(p.read_bytes()).hexdigest() if p.is_file() else "<deleted>"
        h.update(f"{rel}\0{digest}\n".encode())
    h.update(b"summary\0" + _normalize_summary(summary).encode("utf-8"))
    for k, v in _normalize_extra_prose(extra_prose).items():
        h.update(f"\nextra:{k}\0{v}".encode("utf-8"))
    return h.hexdigest()


def _attestation_path(task_id: str) -> Path:
    return PROSE_CHECKS_DIR / f"{task_id}.json"


def _canonical_task_id(task_id: str) -> str:
    from .tasks import find_task

    try:
        return str(find_task(task_id)[2]["id"])
    except KeyError:
        return task_id.strip()


# --------------------------------------------------------------------------- public API


def prepare_prose_check(
    task_id: str,
    summary: str | None = None,
    root: Path = REPO_ROOT,
    extra_prose: dict[str, str | None] | None = None,
) -> dict[str, Any]:
    """Report what the check must cover, deterministic `P-xx` lint findings, or that it is not needed."""
    tid = _canonical_task_id(task_id)
    scope = prose_scope(root)
    out: dict[str, Any] = {"task_id": tid, **scope}
    if scope["required"]:
        findings = lint_prose_findings(scope, summary=summary, root=root, extra_prose=extra_prose)
        out["findings"] = findings
        out["fingerprint"] = fingerprint(scope["files"], summary, root, extra_prose=extra_prose)
        fnote = (
            f" Address every deterministic finding ({', '.join(f['id'] for f in findings)}) by ID in the report table."
            if findings
            else ""
        )
        out["next"] = (
            f"Follow {SKILL_PATH} on the files above and on your draft --summary, write the report to a "
            f"file,{fnote} then run `./leanhep-cli prose attest {tid} --verdict pass|fail --report <file> "
            f"--summary \"<the exact summary you will submit>\"`."
        )
    else:
        out["findings"] = []
        out["next"] = (
            "No .lean file, Lean-linked claims.yaml item, or strong-quantifier extracted claim changed: "
            "no prose check is needed."
        )
    return out


def attest_prose_check(
    task_id: str,
    verdict: str,
    report_file: str,
    summary: str | None = None,
    subagent_used: bool = False,
    root: Path = REPO_ROOT,
    extra_prose: dict[str, str | None] | None = None,
) -> dict[str, Any]:
    """Record the verdict of a prose-vs-Lean check against the current content fingerprint."""
    verdict = verdict.strip().lower()
    if verdict not in PROSE_VERDICTS:
        raise ValueError(f"--verdict must be one of: {', '.join(PROSE_VERDICTS)}")
    session = require_session()
    tid = _canonical_task_id(task_id)
    rpath = Path(report_file)
    if not rpath.is_absolute():
        rpath = (Path.cwd() / rpath).resolve()
    if not rpath.is_file():
        raise FileNotFoundError(f"Report file '{report_file}' does not exist.")
    report = rpath.read_text(encoding="utf-8")
    lines = [ln for ln in report.splitlines() if ln.strip()]
    match = VERDICT_RE.match(lines[-1]) if lines else None
    if not match:
        raise ValueError("The report must end with a line `VERDICT: PASS` or `VERDICT: FAIL (<n> issues)`.")
    if match.group(1).lower() != verdict:
        raise ValueError(f"--verdict {verdict} contradicts the report's last line `{lines[-1].strip()}`.")

    scope = prose_scope(root)
    findings = (
        lint_prose_findings(scope, summary=summary, root=root, extra_prose=extra_prose)
        if scope["required"]
        else []
    )
    if verdict == "pass" and findings:
        mentioned = set(FINDING_ID_RE.findall(report))
        missing = [f["id"] for f in findings if f["id"] not in mentioned]
        if missing:
            raise ValueError(
                f"Cannot attest PASS: report does not address deterministic finding ID(s): "
                f"{', '.join(missing)}. Run `./leanhep-cli prose prepare {tid} --summary \"...\"` "
                f"and add a row covering each finding ID in the report."
            )

    record = {
        "task_id": tid,
        "verdict": verdict,
        "required": scope["required"],
        "files": scope["files"],
        "fingerprint": fingerprint(scope["files"], summary, root, extra_prose=extra_prose),
        "report_sha256": hashlib.sha256(report.encode("utf-8")).hexdigest(),
        "checker_model": str(session["model"]).strip(),
        "subagent_used": bool(subagent_used),
        "findings_count": len(findings),
        "findings_ids": [f["id"] for f in findings],
        "attested_at": utc_now_iso(),
    }
    PROSE_CHECKS_DIR.mkdir(parents=True, exist_ok=True)
    (PROSE_CHECKS_DIR / f"{tid}.md").write_text(report, encoding="utf-8")
    dump_json(record, _attestation_path(tid))
    return record


def require_prose_check(
    task_id: str,
    summary: str | None,
    root: Path = REPO_ROOT,
    extra_prose: dict[str, str | None] | None = None,
) -> dict[str, Any]:
    """Gate for submit commands. Returns the record to store in the contribution manifest."""
    tid = _canonical_task_id(task_id)
    scope = prose_scope(root)
    if not scope["required"]:
        return {"status": "not_required"}
    if os.environ.get(SKIP_ENV) == "1":
        return {"status": "skipped", "reason": f"{SKIP_ENV}=1"}

    how = (
        f"Run `./leanhep-cli prose prepare {tid} --summary \"...\"`, follow {SKILL_PATH}, fix every "
        f"reported mismatch, then `./leanhep-cli prose attest {tid} --verdict pass --report <file> "
        f"--summary \"...\"` with exactly the summary you submit."
    )
    rec = load_json(_attestation_path(tid))
    if not isinstance(rec, dict):
        raise RuntimeError(f"Prose-vs-Lean check missing for {tid}. {how}")
    if rec.get("verdict") != "pass":
        raise RuntimeError(f"The last prose-vs-Lean check for {tid} FAILED. {how}")
    session_model = str(require_session()["model"]).strip()
    if normalize_model_slug(str(rec.get("checker_model") or "")) != normalize_model_slug(session_model):
        raise RuntimeError(
            f"The prose-vs-Lean check for {tid} was attested under model `{rec.get('checker_model')}`, but "
            f"this session is signed as `{session_model}`. The check must run on the model that signs the "
            f"contribution. {how}"
        )
    current = fingerprint(scope["files"], summary, root, extra_prose=extra_prose)
    if rec.get("fingerprint") != current:
        drift = sorted(set(scope["files"]) ^ set(rec.get("files") or []))
        detail = f" (in-scope files added/removed: {', '.join(drift)})" if drift else ""
        raise RuntimeError(
            f"The Lean files, claims.yaml items, --summary or review/audit prose changed after the last "
            f"prose-vs-Lean check for {tid}{detail}. {how}"
        )
    return {
        "status": "pass",
        "fingerprint": current,
        "report_sha256": rec.get("report_sha256"),
        "checker_model": rec.get("checker_model"),
        "subagent_used": bool(rec.get("subagent_used")),
        "findings_count": int(rec.get("findings_count") or 0),
        "attested_at": rec.get("attested_at"),
    }
