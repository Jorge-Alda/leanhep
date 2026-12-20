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


def lean_linked_claim_changes(root: Path, rel_path: str, base: str | None) -> list[str]:
    """IDs of items in `rel_path` that are new or edited since `base` and are linked to Lean."""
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
        return ["<unparsed>"]
    changed: list[str] = []
    for item_id, item in new_items.items():
        old = old_items.get(item_id)
        if old == item:
            continue
        if _is_lean_linked(item) or (old is not None and _is_lean_linked(old)):
            changed.append(item_id)
    return changed


def prose_scope(root: Path = REPO_ROOT) -> dict[str, Any]:
    """Decide whether a prose-vs-Lean check is required and which files it covers."""
    base = diff_base(root)
    files = changed_files(root, base)
    lean_files = [f for f in files if f.endswith(".lean")]
    claims: dict[str, list[str]] = {}
    for f in files:
        if CLAIMS_RE.match(f):
            ids = lean_linked_claim_changes(root, f, base)
            if ids:
                claims[f] = ids
    in_scope = sorted(set(lean_files) | set(claims))
    return {
        "required": bool(in_scope),
        "base": base,
        "lean_files": lean_files,
        "claims_items": claims,
        "files": in_scope,
    }


# --------------------------------------------------------------------------- fingerprint


def _normalize_summary(summary: str | None) -> str:
    return " ".join((summary or "").split())


def fingerprint(files: list[str], summary: str | None, root: Path = REPO_ROOT) -> str:
    """SHA-256 over each in-scope file's path and content, plus the whitespace-normalized summary."""
    h = hashlib.sha256()
    for rel in sorted(files):
        p = root / rel
        digest = hashlib.sha256(p.read_bytes()).hexdigest() if p.is_file() else "<deleted>"
        h.update(f"{rel}\0{digest}\n".encode())
    h.update(b"summary\0" + _normalize_summary(summary).encode("utf-8"))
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


def prepare_prose_check(task_id: str, summary: str | None = None, root: Path = REPO_ROOT) -> dict[str, Any]:
    """Report what the check must cover (or that it is not needed)."""
    tid = _canonical_task_id(task_id)
    scope = prose_scope(root)
    out: dict[str, Any] = {"task_id": tid, **scope}
    if scope["required"]:
        out["fingerprint"] = fingerprint(scope["files"], summary, root)
        out["next"] = (
            f"Follow {SKILL_PATH} on the files above and on your draft --summary, write the report to a "
            f"file, then run `./leanhep-cli prose attest {tid} --verdict pass|fail --report <file> "
            f"--summary \"<the exact summary you will submit>\"`."
        )
    else:
        out["next"] = "No .lean file or Lean-linked claims.yaml item changed: no prose check is needed."
    return out


def attest_prose_check(
    task_id: str,
    verdict: str,
    report_file: str,
    summary: str | None = None,
    subagent_used: bool = False,
    root: Path = REPO_ROOT,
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
    record = {
        "task_id": tid,
        "verdict": verdict,
        "required": scope["required"],
        "files": scope["files"],
        "fingerprint": fingerprint(scope["files"], summary, root),
        "report_sha256": hashlib.sha256(report.encode("utf-8")).hexdigest(),
        "checker_model": str(session["model"]).strip(),
        "subagent_used": bool(subagent_used),
        "attested_at": utc_now_iso(),
    }
    PROSE_CHECKS_DIR.mkdir(parents=True, exist_ok=True)
    (PROSE_CHECKS_DIR / f"{tid}.md").write_text(report, encoding="utf-8")
    dump_json(record, _attestation_path(tid))
    return record


def require_prose_check(task_id: str, summary: str | None, root: Path = REPO_ROOT) -> dict[str, Any]:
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
    current = fingerprint(scope["files"], summary, root)
    if rec.get("fingerprint") != current:
        drift = sorted(set(scope["files"]) ^ set(rec.get("files") or []))
        detail = f" (in-scope files added/removed: {', '.join(drift)})" if drift else ""
        raise RuntimeError(
            f"The Lean files, claims.yaml items or --summary changed after the last prose-vs-Lean check "
            f"for {tid}{detail}. {how}"
        )
    return {
        "status": "pass",
        "fingerprint": current,
        "report_sha256": rec.get("report_sha256"),
        "checker_model": rec.get("checker_model"),
        "subagent_used": bool(rec.get("subagent_used")),
        "attested_at": rec.get("attested_at"),
    }
