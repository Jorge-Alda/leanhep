"""Pre-flight and CI verification: admin guardrails, signatures, LaTeX provenance, and Lean kernel axioms."""

from __future__ import annotations

import fnmatch
import re
import subprocess
from pathlib import Path
from typing import Any

from .constants import (
    ALLOWED_LEAN_AXIOMS,
    CONTRIBUTIONS_DIR,
    PROTECTED_ADMIN_GLOBS,
    REASONING_EFFORTS,
    REPO_ROOT,
    TASK_STATUSES,
    TRACKS,
)
from .datafmt import load_json, load_yaml
from .latex import list_topic_dirs, verify_topic_literature
from .onboard import augmented_env
from .session import is_admin, normalize_github_handle
from .tasks import find_task


def get_changed_files(base_ref: str) -> list[str]:
    proc = subprocess.run(
        ["git", "diff", "--name-only", f"{base_ref}...HEAD"],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        proc = subprocess.run(
            ["git", "diff", "--name-only", base_ref],
            cwd=REPO_ROOT,
            capture_output=True,
            text=True,
            check=False,
        )
    return [line.strip() for line in proc.stdout.splitlines() if line.strip()]


def verify_admin_guardrails(changed_files: list[str], actor: str) -> tuple[bool, list[str]]:
    """Reject non-admin modifications to topic definitions, admin lists, workflows, or tooling."""
    actor_norm = normalize_github_handle(actor)
    if is_admin(actor_norm):
        return True, []

    errors: list[str] = []
    for rel_path in changed_files:
        for pattern in PROTECTED_ADMIN_GLOBS:
            if fnmatch.fnmatch(rel_path, pattern):
                errors.append(
                    f"Admin guardrail violation: @{actor_norm} is not listed in config/admins.yaml "
                    f"and cannot modify protected path '{rel_path}' (matched '{pattern}')."
                )
                break
        # Regular users also cannot add brand-new official task YAMLs without admin approval
        if fnmatch.fnmatch(rel_path, "topics/*/tasks/*.yaml"):
            errors.append(
                f"Admin guardrail violation: @{actor_norm} modified official task definition '{rel_path}'. "
                f"To propose a new follow-up task or extension, open an Extension Proposal Issue for admin approval."
            )
    return len(errors) == 0, errors


def verify_contribution_records(
    changed_files: list[str] | None = None,
    expected_actor: str | None = None,
) -> tuple[bool, list[str]]:
    errors: list[str] = []
    if not CONTRIBUTIONS_DIR.exists():
        return True, []

    all_json = sorted(CONTRIBUTIONS_DIR.rglob("*.json"))
    changed_set = set(changed_files or [])

    for path in all_json:
        rel = path.relative_to(REPO_ROOT).as_posix()
        rec = load_json(path)
        if not isinstance(rec, dict):
            errors.append(f"{rel}: contribution manifest must be a JSON object.")
            continue
        for req in ("id", "task_id", "topic", "track", "status", "signature", "created_at"):
            if not rec.get(req):
                errors.append(f"{rel}: missing required field '{req}'.")
        if rec.get("track") not in TRACKS:
            errors.append(f"{rel}: invalid track '{rec.get('track')}'.")
        if rec.get("status") not in ("checkpoint", "complete"):
            errors.append(f"{rel}: status must be 'checkpoint' or 'complete'.")
        sig = rec.get("signature") or {}
        gh = normalize_github_handle(str(sig.get("github", "")))
        mdl = str(sig.get("model", "")).strip()
        eff = str(sig.get("reasoning_effort", "")).strip().lower()
        if not gh or not mdl or eff not in REASONING_EFFORTS:
            errors.append(f"{rel}: invalid signature {sig}.")
        if expected_actor and rel in changed_set:
            actor_norm = normalize_github_handle(expected_actor)
            if gh.lower() != actor_norm.lower() and not is_admin(actor_norm):
                errors.append(
                    f"{rel}: signature.github '@{gh}' does not match PR author '@{actor_norm}'."
                )
    return len(errors) == 0, errors


def compile_lean_files(lean_files: list[str] | None = None) -> tuple[bool, str]:
    """Compile specific Lean modules rapidly (`lake build <Mod>`) or the entire workspace (`lake build`)."""
    env = augmented_env()
    if not lean_files:
        proc = subprocess.run(
            ["lake", "build"],
            cwd=REPO_ROOT,
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        return proc.returncode == 0, (proc.stdout + "\n" + proc.stderr).strip()

    outputs: list[str] = []
    for rel in lean_files:
        mod = module_name_from_path(rel)
        cmd = ["lake", "build", mod] if mod.startswith("LeanHEP.") else ["lake", "env", "lean", rel]
        proc = subprocess.run(
            cmd,
            cwd=REPO_ROOT,
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        combined = (proc.stdout + "\n" + proc.stderr).strip()
        if combined:
            outputs.append(f"[{rel}]\n{combined}")
        if proc.returncode != 0:
            return False, "\n\n".join(outputs)
    return True, "\n\n".join(outputs)


def module_name_from_path(rel_lean_path: str) -> str:
    p = Path(rel_lean_path)
    no_ext = p.with_suffix("")
    return ".".join(no_ext.parts)


def parse_print_axioms_output(output: str) -> tuple[dict[str, list[str]], set[str]]:
    """Parse Lean 4 `#print axioms` output across arbitrary line-wrapping."""
    axiom_map: dict[str, list[str]] = {}
    seen: set[str] = set()

    depends_re = re.compile(
        r"'([^']+)'\s+depends\s+on\s+axioms:\s*\[([^\]]*)\]",
        re.MULTILINE | re.DOTALL,
    )
    no_ax_re = re.compile(
        r"'([^']+)'\s+does\s+not\s+depend\s+on\s+any\s+axioms",
        re.MULTILINE | re.DOTALL,
    )

    for m_dep in depends_re.finditer(output):
        dname = m_dep.group(1).strip()
        axs = [a.strip() for a in m_dep.group(2).split(",") if a.strip()]
        axiom_map[dname] = axs
        seen.add(dname)

    for m_no in no_ax_re.finditer(output):
        dname = m_no.group(1).strip()
        axiom_map[dname] = []
        seen.add(dname)

    return axiom_map, seen


def check_lean_axioms(
    lean_file: str,
    declarations: list[str],
    forbid_sorry: bool = True,
) -> tuple[bool, dict[str, list[str]], list[str]]:
    """Query the Lean 4 kernel via `#print axioms` to audit `sorryAx` and non-standard axioms."""
    if not declarations:
        return True, {}, []

    mod = module_name_from_path(lean_file)
    src_path = REPO_ROOT / lean_file
    olean_path = REPO_ROOT / ".lake" / "build" / "lib" / "lean" / Path(lean_file).with_suffix(".olean")
    if olean_path.is_file() and olean_path.stat().st_mtime >= src_path.stat().st_mtime:
        probe_lines = [f"import {mod}"]
    else:
        probe_lines = [src_path.read_text(encoding="utf-8")]
    for decl in declarations:
        probe_lines.append(f"#print axioms {decl}")
    probe_src = "\n".join(probe_lines) + "\n"

    env = augmented_env()
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        cwd=REPO_ROOT,
        env=env,
        input=probe_src,
        capture_output=True,
        text=True,
        check=False,
    )
    output = (proc.stdout + "\n" + proc.stderr).strip()
    errors: list[str] = []
    if proc.returncode != 0:
        errors.append(f"Lean axiom audit failed on {lean_file}:\n{output}")
        return False, {}, errors

    parsed_map, seen = parse_print_axioms_output(output)
    axiom_map: dict[str, list[str]] = {d: [] for d in declarations}
    axiom_map.update(parsed_map)

    for decl in declarations:
        matched_key = next((k for k in seen if k == decl or k.endswith(f".{decl}")), None)
        if matched_key is None:
            errors.append(f"Declaration '{decl}' was not resolved during `#print axioms` check in {mod}.")
            continue
        axs = axiom_map.get(matched_key, [])
        for ax in axs:
            if ax == "sorryAx":
                if forbid_sorry:
                    errors.append(f"Declaration '{matched_key}' still depends on `sorryAx` (unproved `sorry`).")
            elif ax not in ALLOWED_LEAN_AXIOMS:
                errors.append(
                    f"Declaration '{matched_key}' depends on unauthorized custom axiom '{ax}'. "
                    f"Physical assumptions must be explicit `structure` fields or theorem hypotheses, never global `axiom`s!"
                )
    return len(errors) == 0, axiom_map, errors


def verify_task_schemas() -> tuple[bool, list[str]]:
    errors: list[str] = []
    for tdir in list_topic_dirs():
        tasks_dir = tdir / "tasks"
        if not tasks_dir.is_dir():
            continue
        for fpath in sorted(tasks_dir.glob("*.yaml")):
            spec = load_yaml(fpath, default={}) or {}
            rel = fpath.relative_to(REPO_ROOT).as_posix()
            for req in ("id", "title", "track", "status"):
                if not spec.get(req):
                    errors.append(f"{rel}: missing required task field '{req}'.")
            if spec.get("track") not in TRACKS:
                errors.append(f"{rel}: invalid track '{spec.get('track')}'.")
            if spec.get("status") not in TASK_STATUSES:
                errors.append(f"{rel}: invalid status '{spec.get('status')}'.")
    return len(errors) == 0, errors


def run_full_verification(
    task_id: str | None = None,
    pr_actor: str | None = None,
    base_ref: str | None = None,
    require_latex_source: bool = False,
    forbid_sorry_on_task: bool = False,
) -> tuple[bool, list[str]]:
    errors: list[str] = []
    changed_files: list[str] | None = None

    if base_ref:
        changed_files = get_changed_files(base_ref)
        if pr_actor:
            ok_adm, adm_errs = verify_admin_guardrails(changed_files, pr_actor)
            if not ok_adm:
                errors.extend(adm_errs)

    ok_contrib, contrib_errs = verify_contribution_records(changed_files, pr_actor)
    if not ok_contrib:
        errors.extend(contrib_errs)

    ok_tasks, task_errs = verify_task_schemas()
    if not ok_tasks:
        errors.extend(task_errs)

    for tdir in list_topic_dirs():
        ok_lit, lit_errs = verify_topic_literature(tdir.name, require_source=require_latex_source)
        if not ok_lit:
            errors.extend(lit_errs)

    if task_id:
        _, _, spec = find_task(task_id)
        lean_targets = [f for f in (spec.get("target_files") or []) if str(f).endswith(".lean")]
        ok_lean, lean_out = compile_lean_files(lean_targets if lean_targets else None)
        if not ok_lean:
            errors.append(f"Lean build failed:\n{lean_out}")
        elif lean_targets and spec.get("target_declarations"):
            must_be_sorry_free = forbid_sorry_on_task or (spec.get("track") in ("proof", "extension") and spec.get("status") == "completed")
            for lf in lean_targets:
                ok_ax, _, ax_errs = check_lean_axioms(
                    lf,
                    list(spec.get("target_declarations") or []),
                    forbid_sorry=must_be_sorry_free,
                )
                if not ok_ax:
                    errors.extend(ax_errs)
    else:
        ok_lean, lean_out = compile_lean_files(None)
        if not ok_lean:
            errors.append(f"Lean workspace build failed:\n{lean_out}")

    return len(errors) == 0, errors
