"""Graceful token-budget checkpointing, append-only signed contributions, and PR submission."""

from __future__ import annotations

import datetime as dt
import re
import subprocess
import uuid
from pathlib import Path
from typing import Any

from .constants import ACTIVE_TASK_FILE, CONTRIBUTIONS_DIR, REPO_ROOT
from .datafmt import dump_json, dump_yaml, load_yaml
from .focus import lean_size_warnings
from .harvest import parse_lean_declarations
from .latex import verify_topic_literature
from .onboard import augmented_env
from .prose import require_prose_check
from .session import format_commit_trailers, require_session, signature_block, utc_now_iso
from .tasks import find_task
from .workspaces import check_targets
from .verify import check_lean_axioms, compile_lean_files


def _slug_timestamp() -> str:
    return dt.datetime.now(dt.timezone.utc).strftime("%Y%m%dT%H%M%SZ")


def _month_folder() -> str:
    return dt.datetime.now(dt.timezone.utc).strftime("%Y-%m")


def _scan_lean_declarations(rel_lean_path: str) -> tuple[list[str], list[str], list[str]]:
    """Return `(all_full_decls, theorem_or_lemma_decls, sorry_containing_full_decls)` using comment-safe parser."""
    parsed = parse_lean_declarations(rel_lean_path)
    all_decls = [d["full_name"] for d in parsed]
    thm_decls = [d["full_name"] for d in parsed if d["kind"] in ("theorem", "lemma")]
    sorry_decls = [d["full_name"] for d in parsed if d["has_direct_sorry"]]
    return all_decls, thm_decls, sorry_decls


def _write_contribution_manifest(
    session: dict[str, Any],
    topic_slug: str,
    task_spec: dict[str, Any],
    track: str,
    status: str,
    summary: str,
    artifacts: list[str],
    metrics: dict[str, Any],
    prose_check: dict[str, Any] | None = None,
) -> Path:
    ts = _slug_timestamp()
    short_uid = uuid.uuid4().hex[:6]
    gh = session["github"]
    task_id = str(task_spec["id"])
    contrib_id = f"{ts}_{gh}_{task_id}_{short_uid}"
    out_path = CONTRIBUTIONS_DIR / _month_folder() / f"{contrib_id}.json"

    payload = {
        "id": contrib_id,
        "task_id": task_id,
        "topic": topic_slug,
        "track": track,
        "status": status,
        "summary": summary.strip(),
        "signature": signature_block(session),
        "artifacts": artifacts,
        "metrics": metrics,
        "github_issue": task_spec.get("github_issue"),
        "created_at": utc_now_iso(),
    }
    if prose_check is not None:
        payload["prose_check"] = prose_check
    dump_json(payload, out_path)
    return out_path


def _maybe_git_commit_and_pr(
    session: dict[str, Any],
    task_spec: dict[str, Any],
    track: str,
    status: str,
    summary: str,
    open_pr: bool,
) -> dict[str, Any]:
    result: dict[str, Any] = {"committed": False, "pr_url": None}
    if not open_pr:
        return result

    task_id = str(task_spec["id"])
    branch_prefix = "checkpoint" if status == "checkpoint" else "task"
    branch_name = f"{branch_prefix}/{task_id.lower()}-{session['github'].lower()}"
    env = augmented_env()

    subprocess.run(["git", "checkout", "-B", branch_name], cwd=REPO_ROOT, env=env, check=False)
    subprocess.run(["git", "add", "-A"], cwd=REPO_ROOT, env=env, check=False)

    trailers = format_commit_trailers(session, task_id=task_id, track=track, status=status)
    prefix = f"[Checkpoint] {task_id}" if status == "checkpoint" else f"{task_id}"
    commit_msg = f"{prefix}: {summary.strip()}\n\n{trailers}\n"
    commit_proc = subprocess.run(
        ["git", "commit", "-m", commit_msg],
        cwd=REPO_ROOT,
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    result["committed"] = commit_proc.returncode == 0

    issue_num = task_spec.get("github_issue")
    issue_clause = (
        f"Progresses #{issue_num} (renews 48h soft lease)"
        if (issue_num and status == "checkpoint")
        else (f"Closes #{issue_num}" if issue_num else f"Task `{task_id}`")
    )
    pr_title = f"{prefix}: {task_spec.get('title', summary.strip())}"
    pr_body = (
        f"## Summary\n{summary.strip()}\n\n"
        f"- **Task:** `{task_id}` ({issue_clause})\n"
        f"- **Track:** `{track}`\n"
        f"- **Status:** `{status}`\n"
        f"- **Contributor GitHub:** `@{session['github']}`\n"
        f"- **Agent Model:** `{session['model']}`\n"
        f"- **Reasoning Effort:** `{session['reasoning_effort']}`\n"
    )
    push_proc = subprocess.run(
        ["git", "push", "-u", "origin", branch_name],
        cwd=REPO_ROOT,
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    if push_proc.returncode == 0:
        pr_cmd = ["gh", "pr", "create", "--title", pr_title, "--body", pr_body]
        if status == "checkpoint":
            pr_cmd.append("--draft")
        pr_proc = subprocess.run(
            pr_cmd,
            cwd=REPO_ROOT,
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        if pr_proc.returncode == 0:
            result["pr_url"] = pr_proc.stdout.strip()
    return result


def create_checkpoint(
    task_id: str,
    summary: str,
    completed_items: list[str] | None = None,
    remaining_subgoals: list[str] | None = None,
    failed_approaches: list[str] | None = None,
    open_pr: bool = False,
) -> dict[str, Any]:
    """Save graceful partial progress when running out of tokens, verifying compilability first."""
    session = require_session()
    topic_dir, _, spec = find_task(task_id)
    canonical_id = str(spec["id"])
    target_files = [str(f) for f in (spec.get("target_files") or [])]
    check_targets(topic_dir, target_files)

    # 1. Verify literature YAML remains valid
    ok_lit, lit_errs = verify_topic_literature(topic_dir.name, require_source=False)
    if not ok_lit:
        raise RuntimeError("Literature verification failed before checkpoint:\n- " + "\n- ".join(lit_errs))

    # 2. Any Lean target files must still compile cleanly (using helper sub-lemmas with `sorry` if incomplete)
    lean_targets = [f for f in target_files if f.endswith(".lean") and (REPO_ROOT / f).exists()]
    if lean_targets:
        ok_lean, lean_out = compile_lean_files(lean_targets)
        if not ok_lean:
            raise RuntimeError(
                "Lean target files must compile cleanly before saving a checkpoint "
                "(extract unfinished steps into named helper lemmas with `sorry`):\n" + lean_out
            )

    auto_proved: list[str] = []
    auto_sorry: list[str] = []
    for lf in lean_targets:
        _, thm_d, sorry_d = _scan_lean_declarations(lf)
        for d in thm_d:
            if d in sorry_d:
                auto_sorry.append(f"{lf}:{d}")
            else:
                auto_proved.append(f"{lf}:{d}")

    ts = _slug_timestamp()
    ckpt_path = topic_dir / "checkpoints" / canonical_id / f"{ts}_{session['github']}.yaml"
    ckpt_record = {
        "task_id": canonical_id,
        "topic": topic_dir.name,
        "created_at": utc_now_iso(),
        "signature": signature_block(session),
        "summary": summary.strip(),
        "completed_declarations": completed_items or auto_proved,
        "remaining_subgoals": remaining_subgoals or auto_sorry,
        "failed_approaches": failed_approaches or [],
        "target_files": target_files,
    }
    dump_yaml(ckpt_record, ckpt_path)

    manifest_path = _write_contribution_manifest(
        session=session,
        topic_slug=topic_dir.name,
        task_spec=spec,
        track="checkpoint",
        status="checkpoint",
        summary=summary,
        artifacts=[ckpt_path.relative_to(REPO_ROOT).as_posix()] + target_files,
        metrics={
            "helper_declarations_proved": len(ckpt_record["completed_declarations"]),
            "remaining_subgoals_count": len(ckpt_record["remaining_subgoals"]),
            "documented_dead_ends": len(ckpt_record["failed_approaches"]),
        },
    )

    git_info = _maybe_git_commit_and_pr(
        session=session,
        task_spec=spec,
        track="checkpoint",
        status="checkpoint",
        summary=summary,
        open_pr=open_pr,
    )
    return {
        "checkpoint_file": ckpt_path.relative_to(REPO_ROOT).as_posix(),
        "contribution_manifest": manifest_path.relative_to(REPO_ROOT).as_posix(),
        "warnings": lean_size_warnings(lean_targets),
        **git_info,
    }


def submit_completed_task(
    task_id: str,
    summary: str,
    open_pr: bool = False,
) -> dict[str, Any]:
    """Verify full task completion (including kernel `#print axioms` check for proofs) and record signed submission."""
    session = require_session()
    topic_dir, _, spec = find_task(task_id)
    canonical_id = str(spec["id"])
    track = str(spec.get("track", "proof"))
    if track == "review":
        raise RuntimeError(
            f"Task {canonical_id} is an adversarial review task. "
            f"Submit it with `./leanhep-cli review submit {canonical_id} ...`."
        )
    target_files = [str(f) for f in (spec.get("target_files") or [])]
    check_targets(topic_dir, target_files)

    # 0. Prose-vs-Lean check (skills/prose-verification). Not applied to checkpoints.
    prose_check = require_prose_check(canonical_id, summary)

    # 1. Verify literature provenance
    ok_lit, lit_errs = verify_topic_literature(topic_dir.name, require_source=False)
    if not ok_lit:
        raise RuntimeError("Literature verification failed:\n- " + "\n- ".join(lit_errs))

    # 2. Verify Lean compilation & axiom cleanliness
    lean_targets = [f for f in target_files if f.endswith(".lean")]
    for lf in lean_targets:
        if not (REPO_ROOT / lf).is_file():
            raise FileNotFoundError(f"Expected target Lean file '{lf}' does not exist.")

    proved_decls_count = 0
    if lean_targets:
        ok_lean, lean_out = compile_lean_files(lean_targets)
        if not ok_lean:
            raise RuntimeError(f"Lean compilation failed:\n{lean_out}")

        must_forbid_sorry = track in ("proof", "extension")
        explicit_decls = list(spec.get("target_declarations") or [])
        for lf in lean_targets:
            all_d, thm_d, sorry_d = _scan_lean_declarations(lf)
            decls_to_audit = explicit_decls if explicit_decls else all_d
            if must_forbid_sorry and not explicit_decls and sorry_d:
                raise RuntimeError(
                    f"Cannot mark `{track}` task {canonical_id} complete while `sorry` remains in {lf}: {sorry_d}. "
                    f"Use `./leanhep-cli checkpoint {canonical_id}` for partial progress!"
                )
            ok_ax, ax_map, ax_errs = check_lean_axioms(
                lf,
                decls_to_audit,
                forbid_sorry=must_forbid_sorry,
            )
            if not ok_ax:
                raise RuntimeError("Kernel axiom audit failed:\n- " + "\n- ".join(ax_errs))
            # Count only theorem/lemma declarations (never definitions or ProvenanceRecord metadata!)
            thm_set = set(thm_d)
            proved_decls_count += sum(
                1
                for k in ax_map
                if any(k == td or k.endswith(f".{td}") or td.endswith(f".{k}") for td in thm_set)
            )

    # Count extracted literature items if this is a literature task
    lit_items_by_user = 0
    if track == "literature":
        for claims_file in (topic_dir / "literature").glob("*/claims.yaml"):
            doc = load_yaml(claims_file, default={}) or {}
            for it in doc.get("items", []):
                eb = it.get("extracted_by") or {}
                if str(eb.get("github", "")).lower() == session["github"].lower():
                    lit_items_by_user += 1

    had_prior_checkpoint = (topic_dir / "checkpoints" / canonical_id).is_dir() and any(
        (topic_dir / "checkpoints" / canonical_id).glob("*.yaml")
    )

    manifest_path = _write_contribution_manifest(
        session=session,
        topic_slug=topic_dir.name,
        task_spec=spec,
        track=track,
        status="complete",
        summary=summary,
        artifacts=target_files,
        metrics={
            "verified_declarations": proved_decls_count,
            "literature_items_extracted": lit_items_by_user,
            "resumed_from_checkpoint": had_prior_checkpoint,
            "decomposition_depth": int(spec.get("decomposition_depth", 0)),
            "is_fix_task": bool(spec.get("fixes_task")),
        },
        prose_check=prose_check,
    )

    if ACTIVE_TASK_FILE.exists():
        ACTIVE_TASK_FILE.unlink()

    git_info = _maybe_git_commit_and_pr(
        session=session,
        task_spec=spec,
        track=track,
        status="complete",
        summary=summary,
        open_pr=open_pr,
    )
    return {
        "contribution_manifest": manifest_path.relative_to(REPO_ROOT).as_posix(),
        "track": track,
        "warnings": lean_size_warnings(lean_targets),
        **git_info,
    }
