"""Task discovery, token-budget matching, 48-hour GitHub Issue soft-lease claiming, and checkpoint resuming."""

from __future__ import annotations

import datetime as dt
import json
import re
import subprocess
from pathlib import Path
from typing import Any

from .constants import ACTIVE_TASK_FILE, BUDGET_TIERS, CLAIM_LEASE_HOURS, CONTRIBUTIONS_DIR, REPO_ROOT, TRACKS
from .datafmt import dump_json, load_json, load_yaml
from .latex import list_topic_dirs, resolve_topic_dir
from .onboard import augmented_env
from .session import load_session, normalize_github_handle, require_session, utc_now_iso

CLAIM_COMMENT_RE = re.compile(
    r"^\s*/claim\s+@?([A-Za-z0-9-]+)(?:\s*\|\s*model:\s*([^|\n]+))?(?:\s*\|\s*effort:\s*([^|\n]+))?",
    re.IGNORECASE | re.MULTILINE,
)
RELEASE_COMMENT_RE = re.compile(r"^\s*/release\b", re.IGNORECASE | re.MULTILINE)


def _parse_iso_utc(ts: str | None) -> dt.datetime | None:
    if not ts:
        return None
    cleaned = ts.strip().replace("Z", "+00:00")
    try:
        parsed = dt.datetime.fromisoformat(cleaned)
        if parsed.tzinfo is None:
            parsed = parsed.replace(tzinfo=dt.timezone.utc)
        return parsed.astimezone(dt.timezone.utc)
    except ValueError:
        return None


def iter_all_tasks(topic_query: str | None = None) -> list[tuple[Path, Path, dict[str, Any]]]:
    topic_dirs = [resolve_topic_dir(topic_query)] if topic_query else list_topic_dirs()
    results: list[tuple[Path, Path, dict[str, Any]]] = []
    for tdir in topic_dirs:
        tasks_dir = tdir / "tasks"
        if not tasks_dir.is_dir():
            continue
        for fpath in sorted(tasks_dir.glob("*.yaml")):
            spec = load_yaml(fpath, default={}) or {}
            spec.setdefault("topic", tdir.name)
            spec.setdefault("id", fpath.stem)
            results.append((tdir, fpath, spec))
    return results


def find_task(task_id: str) -> tuple[Path, Path, dict[str, Any]]:
    target = task_id.strip()
    for tdir, fpath, spec in iter_all_tasks():
        if str(spec.get("id", "")).lower() == target.lower() or fpath.stem.lower() == target.lower():
            return tdir, fpath, spec
    raise KeyError(f"Task '{task_id}' not found under any topic's tasks/ directory.")


def load_task_checkpoints(topic_dir: Path, task_id: str) -> list[dict[str, Any]]:
    ckpt_dir = topic_dir / "checkpoints" / task_id
    if not ckpt_dir.is_dir():
        return []
    records: list[dict[str, Any]] = []
    for p in sorted(ckpt_dir.glob("*.yaml")):
        rec = load_yaml(p, default={}) or {}
        rec["_file"] = p.name
        records.append(rec)
    return records


def query_github_issue_lease(issue_number: int | None) -> dict[str, Any] | None:
    """Inspect a linked GitHub Issue via `gh` to evaluate active 48-hour `/claim` soft leases."""
    if not issue_number:
        return None
    env = augmented_env()
    try:
        proc = subprocess.run(
            ["gh", "issue", "view", str(issue_number), "--json", "state,labels,comments,updatedAt"],
            cwd=REPO_ROOT,
            env=env,
            capture_output=True,
            text=True,
            timeout=10,
            check=False,
        )
        if proc.returncode != 0 or not proc.stdout.strip():
            return None
        payload = json.loads(proc.stdout)
    except (FileNotFoundError, subprocess.TimeoutExpired, json.JSONDecodeError):
        return None

    if str(payload.get("state", "")).upper() == "CLOSED":
        return {"issue_closed": True, "active_claimant": None}

    now = dt.datetime.now(dt.timezone.utc)
    claimant: str | None = None
    claimed_at: dt.datetime | None = None
    model_used: str | None = None
    effort_used: str | None = None

    for c in payload.get("comments", []):
        body = str(c.get("body", ""))
        author = normalize_github_handle(str((c.get("author") or {}).get("login", "")))
        created = _parse_iso_utc(c.get("createdAt"))
        if RELEASE_COMMENT_RE.search(body):
            if claimant and author.lower() == claimant.lower():
                claimant = None
                claimed_at = None
        m = CLAIM_COMMENT_RE.search(body)
        if m and created is not None:
            claimant = normalize_github_handle(m.group(1) or author)
            claimed_at = created
            model_used = (m.group(2) or "").strip() or None
            effort_used = (m.group(3) or "").strip() or None

    if claimant and claimed_at:
        expires_at = claimed_at + dt.timedelta(hours=CLAIM_LEASE_HOURS)
        if now < expires_at:
            remaining_h = round((expires_at - now).total_seconds() / 3600.0, 1)
            return {
                "issue_closed": False,
                "active_claimant": claimant,
                "claimed_at": claimed_at.isoformat().replace("+00:00", "Z"),
                "expires_at": expires_at.isoformat().replace("+00:00", "Z"),
                "remaining_hours": remaining_h,
                "model": model_used,
                "reasoning_effort": effort_used,
            }
    return {"issue_closed": False, "active_claimant": None}


def has_completed_contribution(task_id: str) -> bool:
    if not CONTRIBUTIONS_DIR.exists():
        return False
    target = task_id.strip().lower()
    for cpath in CONTRIBUTIONS_DIR.rglob("*.json"):
        rec = load_json(cpath)
        if (
            isinstance(rec, dict)
            and str(rec.get("task_id", "")).lower() == target
            and rec.get("status") == "complete"
        ):
            return True
    return False


def effective_task_status(topic_dir: Path, spec: dict[str, Any], check_github: bool = False) -> tuple[str, dict[str, Any]]:
    raw_status = str(spec.get("status", "open")).lower()
    tid = str(spec["id"])
    checkpoints = load_task_checkpoints(topic_dir, tid)
    meta: dict[str, Any] = {
        "checkpoint_count": len(checkpoints),
        "latest_checkpoint": checkpoints[-1] if checkpoints else None,
        "lease": None,
        "child_tasks": spec.get("child_tasks") or [],
    }
    if raw_status == "completed" or has_completed_contribution(tid):
        return "completed", meta

    if raw_status == "decomposed":
        children = spec.get("child_tasks") or []
        if children:
            all_done = True
            for cid in children:
                cfile = topic_dir / "tasks" / f"{cid}.yaml"
                if not cfile.is_file():
                    all_done = False
                    break
                cspec = load_yaml(cfile, default={}) or {}
                cspec.setdefault("id", cid)
                cst, _ = effective_task_status(topic_dir, cspec, check_github=False)
                if cst != "completed":
                    all_done = False
                    break
            if all_done:
                return "completed", meta
        return "decomposed", meta

    if check_github and spec.get("github_issue"):
        lease = query_github_issue_lease(int(spec["github_issue"]))
        meta["lease"] = lease
        if lease and lease.get("issue_closed"):
            return "completed", meta
        if lease and lease.get("active_claimant"):
            return "claimed", meta

    if checkpoints or raw_status == "checkpointed":
        return "checkpointed", meta
    return raw_status, meta


def _budget_rank(tier: str) -> int:
    order = {"micro": 0, "standard": 1, "deep": 2}
    return order.get(tier, 1)


def list_tasks(
    topic_query: str | None = None,
    track: str | None = None,
    budget: str | None = None,
    status_filter: str = "actionable",
    check_github: bool = False,
) -> list[dict[str, Any]]:
    if track and track not in TRACKS:
        raise ValueError(f"Unknown track '{track}'. Valid tracks: {', '.join(TRACKS)}")
    if budget and budget not in BUDGET_TIERS:
        raise ValueError(f"Unknown budget '{budget}'. Valid tiers: {', '.join(BUDGET_TIERS)}")

    sess = load_session()
    target_budget = budget or (sess.get("budget_tier") if sess else None)

    rows: list[dict[str, Any]] = []
    for tdir, fpath, spec in iter_all_tasks(topic_query):
        status, meta = effective_task_status(tdir, spec, check_github=check_github)
        if status_filter == "actionable" and status not in ("open", "checkpointed"):
            continue
        elif status_filter not in ("all", "actionable") and status != status_filter:
            continue

        task_track = str(spec.get("track", "proof"))
        if track and task_track != track:
            continue

        task_budget = str(spec.get("budget_tier", "micro"))
        if target_budget and _budget_rank(task_budget) > _budget_rank(target_budget):
            continue

        deps = spec.get("depends_on") or []
        rows.append(
            {
                "id": spec["id"],
                "topic": tdir.name,
                "title": spec.get("title", ""),
                "track": task_track,
                "budget_tier": task_budget,
                "estimated_tokens": spec.get("estimated_tokens", "5k-15k"),
                "status": status,
                "github_issue": spec.get("github_issue"),
                "checkpoints": meta["checkpoint_count"],
                "lease": meta["lease"],
                "depends_on": deps,
                "target_files": spec.get("target_files", []),
                "spec_file": str(fpath.relative_to(REPO_ROOT)),
            }
        )
    return rows


def claim_task(task_id: str, post_github_comment: bool = True) -> dict[str, Any]:
    session = require_session()
    tdir, fpath, spec = find_task(task_id)
    status, meta = effective_task_status(tdir, spec, check_github=post_github_comment)

    if status == "completed":
        raise RuntimeError(f"Task {spec['id']} is already completed.")
    if status == "decomposed":
        children = ", ".join(spec.get("child_tasks") or [])
        raise RuntimeError(
            f"Task {spec['id']} was decomposed into parallel sub-lemma micro-tasks ({children}). "
            f"Claim one of those child tasks instead!"
        )

    lease = meta.get("lease")
    if lease and lease.get("active_claimant"):
        active = lease["active_claimant"]
        if active.lower() != session["github"].lower():
            raise RuntimeError(
                f"Task {spec['id']} is currently leased by @{active} "
                f"({lease['remaining_hours']}h remaining on 48h lease; expires {lease['expires_at']})."
            )

    comment_posted = False
    issue_num = spec.get("github_issue")
    claim_body = (
        f"/claim @{session['github']} | model: {session['model']} | effort: {session['reasoning_effort']}\n\n"
        f"Claiming `{spec['id']}` (`{spec.get('track')}`, budget `{spec.get('budget_tier', 'micro')}`). "
        f"Soft lease: {CLAIM_LEASE_HOURS}h (auto-extended by checkpoint PRs)."
    )
    if post_github_comment and issue_num:
        env = augmented_env()
        try:
            proc = subprocess.run(
                ["gh", "issue", "comment", str(issue_num), "--body", claim_body],
                cwd=REPO_ROOT,
                env=env,
                capture_output=True,
                text=True,
                timeout=15,
                check=False,
            )
            comment_posted = proc.returncode == 0
        except (FileNotFoundError, subprocess.TimeoutExpired):
            comment_posted = False

    now = dt.datetime.now(dt.timezone.utc)
    expires = now + dt.timedelta(hours=CLAIM_LEASE_HOURS)
    active_record = {
        "task_id": spec["id"],
        "topic": tdir.name,
        "track": spec.get("track", "proof"),
        "github_issue": issue_num,
        "claimed_by": session["github"],
        "model": session["model"],
        "reasoning_effort": session["reasoning_effort"],
        "claimed_at": now.replace(microsecond=0).isoformat().replace("+00:00", "Z"),
        "lease_expires_at": expires.replace(microsecond=0).isoformat().replace("+00:00", "Z"),
        "github_comment_posted": comment_posted,
        "spec_file": str(fpath.relative_to(REPO_ROOT)),
        "target_files": spec.get("target_files", []),
    }
    dump_json(active_record, ACTIVE_TASK_FILE)
    return active_record


def resume_task(task_id: str) -> dict[str, Any]:
    tdir, _, spec = find_task(task_id)
    checkpoints = load_task_checkpoints(tdir, str(spec["id"]))
    claim_info = claim_task(task_id, post_github_comment=True)
    return {
        "claim": claim_info,
        "task": spec,
        "checkpoint_count": len(checkpoints),
        "latest_checkpoint": checkpoints[-1] if checkpoints else None,
        "all_failed_approaches": [
            fa
            for ck in checkpoints
            for fa in (ck.get("failed_approaches") or [])
        ],
    }
