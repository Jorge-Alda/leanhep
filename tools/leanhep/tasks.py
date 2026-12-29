"""Task discovery, token-budget matching, 48-hour GitHub Issue soft-lease claiming, and checkpoint resuming."""

from __future__ import annotations

import datetime as dt
import json
import os
import re
import subprocess
import sys
from pathlib import Path
from typing import Any

from .constants import (
    ACTIVE_TASK_FILE,
    BUDGET_TIERS,
    CLAIM_LEASE_HOURS,
    CONTRIBUTIONS_DIR,
    REPO_ROOT,
    TRACKS,
    UPSTREAM_GITHUB_REPO,
)
from .datafmt import dump_json, load_json, load_yaml
from .latex import list_topic_dirs, resolve_topic_dir
from .onboard import augmented_env
from .session import (
    is_admin,
    load_session,
    normalize_github_handle,
    normalize_model_slug,
    require_session,
    utc_now_iso,
)

CLAIM_COMMENT_RE = re.compile(
    r"^\s*/claim\s+@?([A-Za-z0-9-]+)(?:\s*\|\s*model:\s*([^|\n]+))?(?:\s*\|\s*effort:\s*([^|\n]+))?",
    re.IGNORECASE | re.MULTILINE,
)
RELEASE_COMMENT_RE = re.compile(r"^\s*/release\b", re.IGNORECASE | re.MULTILINE)
GITHUB_REMOTE_RE = re.compile(r"github\.com[:/]([A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+?)(?:\.git)?$")


def resolve_github_repo() -> str:
    """Resolve the canonical upstream GitHub repository (`owner/repo`) for issue leases and `/claim` comments."""
    override = os.environ.get("LEANHEP_GITHUB_REPO", "").strip()
    if override:
        return override
    try:
        proc = subprocess.run(
            ["git", "remote", "get-url", "upstream"],
            cwd=REPO_ROOT,
            capture_output=True,
            text=True,
            timeout=5,
            check=False,
        )
        if proc.returncode == 0:
            m = GITHUB_REMOTE_RE.search(proc.stdout.strip())
            if m:
                return m.group(1)
    except (FileNotFoundError, subprocess.TimeoutExpired):
        pass
    return UPSTREAM_GITHUB_REPO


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
    # Canonical task files are named after the ID. Avoid parsing every other topic
    # for each witness. Keep the case-insensitive legacy lookup below.
    if re.fullmatch(r"[A-Za-z0-9-]+", target):
        for tdir in list_topic_dirs():
            fpath = tdir / "tasks" / f"{target}.yaml"
            if fpath.is_file():
                spec = load_yaml(fpath, default={}) or {}
                spec.setdefault("topic", tdir.name)
                spec.setdefault("id", fpath.stem)
                return tdir, fpath, spec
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


def query_github_issue_lease(
    issue_number: int | None,
    *,
    strict: bool = False,
    repo: str | None = None,
) -> dict[str, Any] | None:
    """Inspect a linked GitHub Issue via `gh` to evaluate active 48-hour `/claim` soft leases."""
    if not issue_number:
        return None
    target_repo = repo or resolve_github_repo()
    env = augmented_env()
    try:
        proc = subprocess.run(
            [
                "gh",
                "issue",
                "view",
                str(issue_number),
                "--repo",
                target_repo,
                "--json",
                "state,labels,comments,updatedAt",
            ],
            cwd=REPO_ROOT,
            env=env,
            capture_output=True,
            text=True,
            timeout=10,
            check=False,
        )
        if proc.returncode != 0 or not proc.stdout.strip():
            if strict:
                detail = (proc.stderr or proc.stdout or f"exit code {proc.returncode}").strip()
                raise RuntimeError(
                    f"Failed to check GitHub Issue #{issue_number} in {target_repo} via `gh issue view`: {detail}\n"
                    f"Ensure `gh auth status` succeeds and network access is enabled (if running in a sandboxed "
                    f"agent environment, retry outside the sandbox), or pass `--local-only` to claim without a "
                    f"shared GitHub lease."
                )
            return None
        payload = json.loads(proc.stdout)
    except (FileNotFoundError, subprocess.TimeoutExpired, json.JSONDecodeError) as exc:
        if strict:
            raise RuntimeError(
                f"Failed to check GitHub Issue #{issue_number} in {target_repo} via `gh issue view`: {exc}\n"
                f"Ensure `gh` is installed, authenticated (`gh auth status`), and has network access, "
                f"or pass `--local-only` to claim without a shared GitHub lease."
            ) from exc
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


def load_task_reviews(topic_dir: Path, reviewed_task_id: str) -> list[dict[str, Any]]:
    rev_dir = topic_dir / "reviews"
    if not rev_dir.is_dir():
        return []
    target = reviewed_task_id.strip().lower()
    out: list[dict[str, Any]] = []
    for p in sorted(rev_dir.glob("*.yaml")):
        rec = load_yaml(p, default={}) or {}
        if str(rec.get("reviewed_task_id", "")).strip().lower() == target:
            rec["_file"] = p.name
            out.append(rec)
    out.sort(key=lambda r: str(r.get("created_at", "")))
    return out


def collect_task_authors(topic_dir: Path, task_id: str) -> set[str]:
    """Return lowercase GitHub handles of all contributors who authored or checkpointed `task_id` (or its fix lineage)."""
    visited: set[str] = set()
    authors: set[str] = set()
    queue = [task_id.strip()]

    while queue:
        cur_id = queue.pop(0)
        cur_low = cur_id.lower()
        if cur_low in visited:
            continue
        visited.add(cur_low)

        # Check task YAML for explicit lineage or excluded_reviewers
        tfile = topic_dir / "tasks" / f"{cur_id}.yaml"
        if tfile.is_file():
            tspec = load_yaml(tfile, default={}) or {}
            for ex in tspec.get("excluded_reviewers") or []:
                h = normalize_github_handle(str(ex)).lower()
                if h:
                    authors.add(h)
            for linked_key in ("reviews_task", "fixes_task"):
                if tspec.get(linked_key):
                    queue.append(str(tspec[linked_key]))

        # Check contributions/**/*.json
        if CONTRIBUTIONS_DIR.exists():
            for cpath in CONTRIBUTIONS_DIR.rglob("*.json"):
                rec = load_json(cpath)
                if isinstance(rec, dict) and str(rec.get("task_id", "")).lower() == cur_low:
                    gh = normalize_github_handle(str((rec.get("signature") or {}).get("github", ""))).lower()
                    if gh:
                        authors.add(gh)

        # Check checkpoints/<cur_id>/*.yaml
        for ck in load_task_checkpoints(topic_dir, cur_id):
            gh = normalize_github_handle(str((ck.get("signature") or {}).get("github", ""))).lower()
            if gh:
                authors.add(gh)

    return authors


def _direct_task_authors(topic_dir: Path, task_id: str) -> set[str]:
    """Return lowercase handles that submitted or checkpointed `task_id` itself (no lineage)."""
    target = task_id.strip().lower()
    records = [load_json(p) for p in CONTRIBUTIONS_DIR.rglob("*.json")] if CONTRIBUTIONS_DIR.exists() else []
    records = [r for r in records if isinstance(r, dict) and str(r.get("task_id", "")).lower() == target]
    records += load_task_checkpoints(topic_dir, task_id)
    handles = (normalize_github_handle(str((r.get("signature") or {}).get("github", ""))).lower() for r in records)
    return {h for h in handles if h}


def review_exception_handle(topic_dir: Path, review_task_id: str, reviewed_task_id: str) -> str | None:
    """Return the handle admitted by the `review_exception` block of one review task, if it is valid.

    The block lives in the admin-only task YAML and never applies to another review. It lifts only the
    lineage-based reviewer exclusion. Authors of the reviewed task itself and all excluded models stay barred.
    """
    if not review_task_id or not reviewed_task_id:
        return None
    spec = load_yaml(topic_dir / "tasks" / f"{review_task_id.strip()}.yaml", default={}) or {}
    exc = spec.get("review_exception")
    if not isinstance(exc, dict) or str(spec.get("reviews_task", "")).lower() != reviewed_task_id.strip().lower():
        return None
    handle = normalize_github_handle(str(exc.get("reviewer") or "")).lower()
    approver = normalize_github_handle(str(exc.get("approved_by") or "")).lower()
    if not handle or not str(exc.get("reason") or "").strip():
        return None
    if approver == handle or not is_admin(approver):
        return None
    if handle in _direct_task_authors(topic_dir, reviewed_task_id):
        return None
    return handle


def collect_task_models(topic_dir: Path, task_id: str) -> set[str]:
    """Return normalized model slugs of all AI models that authored or checkpointed `task_id` (or its fix lineage)."""
    visited: set[str] = set()
    models: set[str] = set()
    queue = [task_id.strip()]

    while queue:
        cur_id = queue.pop(0)
        cur_low = cur_id.lower()
        if cur_low in visited:
            continue
        visited.add(cur_low)

        tfile = topic_dir / "tasks" / f"{cur_id}.yaml"
        if tfile.is_file():
            tspec = load_yaml(tfile, default={}) or {}
            for em in tspec.get("excluded_models") or []:
                ms = normalize_model_slug(str(em))
                if ms:
                    models.add(ms)
            for linked_key in ("reviews_task", "fixes_task"):
                if tspec.get(linked_key):
                    queue.append(str(tspec[linked_key]))

        if CONTRIBUTIONS_DIR.exists():
            for cpath in CONTRIBUTIONS_DIR.rglob("*.json"):
                rec = load_json(cpath)
                if isinstance(rec, dict) and str(rec.get("task_id", "")).lower() == cur_low:
                    ms = normalize_model_slug(str((rec.get("signature") or {}).get("model", "")))
                    if ms:
                        models.add(ms)

        for ck in load_task_checkpoints(topic_dir, cur_id):
            ms = normalize_model_slug(str((ck.get("signature") or {}).get("model", "")))
            if ms:
                models.add(ms)

    return models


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


def latest_completed_contribution(task_id: str) -> dict[str, Any] | None:
    if not CONTRIBUTIONS_DIR.exists():
        return None
    target = task_id.strip().lower()
    matches: list[dict[str, Any]] = []
    for cpath in CONTRIBUTIONS_DIR.rglob("*.json"):
        rec = load_json(cpath)
        if (
            isinstance(rec, dict)
            and str(rec.get("task_id", "")).lower() == target
            and rec.get("status") == "complete"
        ):
            matches.append(rec)
    if not matches:
        return None
    matches.sort(key=lambda r: str(r.get("created_at", "")))
    return matches[-1]


def find_dependency_spec(topic_dir: Path, dep_id: str) -> tuple[Path, dict[str, Any]] | None:
    """Return `(topic_dir, spec)` of a `depends_on` entry, looking in `topic_dir` first, or None if it does not exist."""
    name = f"{dep_id.strip()}.yaml"
    for tdir in [topic_dir, *(d for d in list_topic_dirs() if d != topic_dir)]:
        fpath = tdir / "tasks" / name
        if fpath.is_file():
            spec = load_yaml(fpath, default={}) or {}
            spec.setdefault("id", dep_id.strip())
            return tdir, spec
    return None


def unmet_dependencies(topic_dir: Path, spec: dict[str, Any]) -> list[str]:
    """Return the `depends_on` task IDs that are not `completed` yet (unknown IDs count as unmet)."""
    unmet: list[str] = []
    for dep in spec.get("depends_on") or []:
        found = find_dependency_spec(topic_dir, str(dep))
        if found is None or effective_task_status(*found, check_dependencies=False)[0] != "completed":
            unmet.append(str(dep))
    return unmet


def effective_task_status(
    topic_dir: Path,
    spec: dict[str, Any],
    check_github: bool = False,
    *,
    strict_github: bool = False,
    check_dependencies: bool = True,
) -> tuple[str, dict[str, Any]]:
    """Derive the live status of a task from its YAML, contributions, reviews and checkpoints.

    An `open` task with unmet `depends_on` entries is reported as `blocked`. This status is never stored, so the
    task opens as soon as its last dependency is completed. Started (`checkpointed`) tasks are not blocked again.
    """
    raw_status = str(spec.get("status", "open")).lower()
    tid = str(spec["id"])
    track = str(spec.get("track", "proof")).lower()
    checkpoints = load_task_checkpoints(topic_dir, tid)
    reviews = load_task_reviews(topic_dir, tid)
    meta: dict[str, Any] = {
        "checkpoint_count": len(checkpoints),
        "latest_checkpoint": checkpoints[-1] if checkpoints else None,
        "review_count": len(reviews),
        "latest_review": reviews[-1] if reviews else None,
        "lease": None,
        "child_tasks": spec.get("child_tasks") or [],
        "unmet_dependencies": [],
    }

    # Review & Derivation-Audit tasks themselves complete directly upon submission (no infinite meta-review regress)
    if track in ("review", "audit"):
        rev_record_file = topic_dir / "reviews" / f"{tid}.yaml"
        if raw_status == "completed" or rev_record_file.is_file() or has_completed_contribution(tid):
            return "completed", meta
    else:
        # Primary / Fix tasks require an independent `certified` adversarial review to reach `completed`!
        if reviews:
            verdict = str(reviews[-1].get("verdict", "")).lower()
            if verdict == "certified":
                return "completed", meta
            if verdict == "fault_found":
                # Check if a downstream fix task has already been certified
                fix_tasks = spec.get("fix_tasks") or []
                if fix_tasks:
                    last_fix_id = str(fix_tasks[-1])
                    fix_file = topic_dir / "tasks" / f"{last_fix_id}.yaml"
                    if fix_file.is_file():
                        fspec = load_yaml(fix_file, default={}) or {}
                        fspec.setdefault("id", last_fix_id)
                        fst, _ = effective_task_status(topic_dir, fspec, check_dependencies=False)
                        if fst == "completed":
                            return "completed", meta
                return "needs_fix", meta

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
                    cst, _ = effective_task_status(topic_dir, cspec, check_dependencies=False)
                    if cst != "completed":
                        all_done = False
                        break
                if all_done:
                    return "completed", meta
            return "decomposed", meta

        if has_completed_contribution(tid) or raw_status in ("pending_review", "completed"):
            return "pending_review", meta
        if raw_status == "needs_fix":
            return "needs_fix", meta

    if check_github and spec.get("github_issue"):
        lease = query_github_issue_lease(int(spec["github_issue"]), strict=strict_github)
        meta["lease"] = lease
        if lease and lease.get("issue_closed"):
            return "completed", meta
        if lease and lease.get("active_claimant"):
            return "claimed", meta

    if checkpoints or raw_status == "checkpointed":
        return "checkpointed", meta
    if raw_status == "open" and check_dependencies:
        meta["unmet_dependencies"] = unmet_dependencies(topic_dir, spec)
        if meta["unmet_dependencies"]:
            return "blocked", meta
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

        # In actionable view, hide review tasks that the active contributor OR active exact model authored
        if status_filter == "actionable" and task_track == "review" and sess:
            reviewed_tid = str(spec.get("reviews_task", ""))
            excluded_users = collect_task_authors(tdir, reviewed_tid) if reviewed_tid else set()
            for ex in spec.get("excluded_reviewers") or []:
                excluded_users.add(normalize_github_handle(str(ex)).lower())
            excluded_users.discard(review_exception_handle(tdir, str(spec["id"]), reviewed_tid) or "")
            if sess.get("github") and normalize_github_handle(str(sess["github"])).lower() in excluded_users:
                continue

            excluded_models = collect_task_models(tdir, reviewed_tid) if reviewed_tid else set()
            for em in spec.get("excluded_models") or []:
                excluded_models.add(normalize_model_slug(str(em)))
            if sess.get("model") and normalize_model_slug(str(sess["model"])) in excluded_models:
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
                "unmet_dependencies": meta["unmet_dependencies"],
                "target_files": spec.get("target_files", []),
                "spec_file": str(fpath.relative_to(REPO_ROOT)),
            }
        )
    return rows


def claim_task(task_id: str, post_github_comment: bool = True) -> dict[str, Any]:
    session = require_session()
    tdir, fpath, spec = find_task(task_id)
    status, meta = effective_task_status(
        tdir,
        spec,
        check_github=post_github_comment,
        strict_github=post_github_comment,
    )

    if status == "completed":
        raise RuntimeError(f"Task {spec['id']} is already audited and completed.")
    if status == "pending_review":
        raise RuntimeError(
            f"Task {spec['id']} is already submitted and awaiting independent adversarial review. "
            f"A distinct contributor should claim its `R...` review task instead!"
        )
    if status == "needs_fix":
        fix_list = ", ".join(spec.get("fix_tasks") or []) or "its spawned F... fix task"
        raise RuntimeError(
            f"Task {spec['id']} had a fault discovered during adversarial review; claim {fix_list} to resolve it."
        )
    if status == "decomposed":
        children = ", ".join(spec.get("child_tasks") or [])
        raise RuntimeError(
            f"Task {spec['id']} was decomposed into parallel sub-lemma micro-tasks ({children}). "
            f"Claim one of those child tasks instead!"
        )

    # Recomputed here because a GitHub lease reports `claimed` and would hide unmet dependencies.
    if status != "checkpointed" and not meta["checkpoint_count"]:
        unmet = unmet_dependencies(tdir, spec)
        if unmet:
            raise RuntimeError(
                f"Task {spec['id']} is blocked: it depends on {', '.join(unmet)}, which must be completed "
                f"(certified by an independent review) first."
            )

    # Strict anti-self-review & exact-model diversity rules
    if str(spec.get("track", "")) == "review":
        reviewed_tid = str(spec.get("reviews_task", ""))
        excluded = collect_task_authors(tdir, reviewed_tid) if reviewed_tid else set()
        for ex in spec.get("excluded_reviewers") or []:
            excluded.add(normalize_github_handle(str(ex)).lower())
        excluded.discard(review_exception_handle(tdir, str(spec["id"]), reviewed_tid) or "")
        if session["github"].lower() in excluded:
            raise RuntimeError(
                f"Blind-review independence rule: @{session['github']} contributed to `{reviewed_tid}` "
                f"and cannot claim its adversarial review `{spec['id']}` (even with a different model)."
            )

        excluded_models = collect_task_models(tdir, reviewed_tid) if reviewed_tid else set()
        for em in spec.get("excluded_models") or []:
            excluded_models.add(normalize_model_slug(str(em)))
        sess_model_slug = normalize_model_slug(str(session["model"]))
        if sess_model_slug in excluded_models:
            raise RuntimeError(
                f"Blind-review model-diversity rule: `{reviewed_tid}` was authored using model `{session['model']}` "
                f"(`{sess_model_slug}`), so `{spec['id']}` must be reviewed using a different model "
                f"(another model from the same provider family is allowed)."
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
        target_repo = resolve_github_repo()
        env = augmented_env()
        try:
            proc = subprocess.run(
                ["gh", "issue", "comment", str(issue_num), "--repo", target_repo, "--body", claim_body],
                cwd=REPO_ROOT,
                env=env,
                capture_output=True,
                text=True,
                timeout=15,
                check=False,
            )
        except (FileNotFoundError, subprocess.TimeoutExpired) as exc:
            raise RuntimeError(
                f"Failed to post `/claim` comment on GitHub Issue #{issue_num} in {target_repo}: {exc}\n"
                f"Ensure `gh` is installed, authenticated (`gh auth status`), and has network access (if running "
                f"in a sandboxed agent environment, retry outside the sandbox), or pass `--local-only` to claim "
                f"without posting a GitHub lease."
            ) from exc
        if proc.returncode != 0:
            detail = (proc.stderr or proc.stdout or f"exit code {proc.returncode}").strip()
            raise RuntimeError(
                f"Failed to post `/claim` comment on GitHub Issue #{issue_num} in {target_repo}: {detail}\n"
                f"Ensure `gh auth status` succeeds and network access is enabled (if running in a sandboxed "
                f"agent environment, retry outside the sandbox), or pass `--local-only` to claim without posting "
                f"a GitHub lease."
            )
        comment_posted = True
    elif post_github_comment and not issue_num:
        print(
            f"Warning: Task {spec['id']} has no linked `github_issue` in {fpath.relative_to(REPO_ROOT)}; "
            f"no `/claim` comment was posted (pull latest `main` or ask an admin to run `admin sync-issues`).",
            file=sys.stderr,
        )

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


def resume_task(task_id: str, post_github_comment: bool = True) -> dict[str, Any]:
    tdir, _, spec = find_task(task_id)
    checkpoints = load_task_checkpoints(tdir, str(spec["id"]))
    claim_info = claim_task(task_id, post_github_comment=post_github_comment)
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
