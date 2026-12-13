"""Contributor session signature and GitHub identity management."""

from __future__ import annotations

import datetime as dt
import json
import re
import subprocess
from typing import Any

from .constants import (
    ADMINS_FILE,
    BUDGET_TIERS,
    LOCAL_STATE_DIR,
    REASONING_EFFORTS,
    REPO_ROOT,
    SESSION_FILE,
)
from .datafmt import dump_json, load_json, load_yaml


def utc_now_iso() -> str:
    return dt.datetime.now(dt.timezone.utc).replace(microsecond=0).isoformat().replace("+00:00", "Z")


def normalize_github_handle(handle: str) -> str:
    return handle.strip().lstrip("@")


def normalize_model_slug(model: str) -> str:
    """Normalize a model name for exact-model comparisons (case/punctuation-insensitive, not family-wide).

    Examples:
      'Claude Sonnet 5.5' -> 'claude-sonnet-5-5' (matches 'claude-sonnet-5-5')
      'claude-opus-5-5'   -> 'claude-opus-5-5'   (distinct from 'claude-sonnet-5-5')
    """
    return re.sub(r"[^a-z0-9]+", "-", model.strip().lower()).strip("-")


def detect_github_handle() -> str | None:
    """Detect authenticated GitHub username via `gh api user` or git config."""
    try:
        proc = subprocess.run(
            ["gh", "api", "user", "--jq", ".login"],
            cwd=REPO_ROOT,
            capture_output=True,
            text=True,
            timeout=8,
            check=False,
        )
        if proc.returncode == 0 and proc.stdout.strip():
            return normalize_github_handle(proc.stdout.strip())
    except (FileNotFoundError, subprocess.TimeoutExpired):
        pass

    try:
        proc = subprocess.run(
            ["git", "config", "--get", "github.user"],
            cwd=REPO_ROOT,
            capture_output=True,
            text=True,
            timeout=4,
            check=False,
        )
        if proc.returncode == 0 and proc.stdout.strip():
            return normalize_github_handle(proc.stdout.strip())
    except (FileNotFoundError, subprocess.TimeoutExpired):
        pass
    return None


def load_session() -> dict[str, Any] | None:
    data = load_json(SESSION_FILE)
    if not isinstance(data, dict):
        return None
    if not data.get("github") or not data.get("model"):
        return None
    return data


def require_session() -> dict[str, Any]:
    sess = load_session()
    if sess is None:
        raise RuntimeError(
            "Contributor session signature is not configured yet.\n"
            "Run: ./leanhep-cli onboard --github <HANDLE> --model <MODEL> --effort <low|medium|high|max>"
        )
    return sess


def save_session(
    github: str,
    model: str,
    reasoning_effort: str = "unknown",
    budget_tier: str = "standard",
) -> dict[str, Any]:
    gh = normalize_github_handle(github)
    if not gh:
        raise ValueError("GitHub handle cannot be empty.")
    mdl = model.strip()
    if not mdl:
        raise ValueError("Model name cannot be empty.")
    effort = reasoning_effort.strip().lower()
    if effort not in REASONING_EFFORTS:
        raise ValueError(f"Invalid reasoning_effort '{effort}'. Must be one of: {', '.join(REASONING_EFFORTS)}")
    tier = budget_tier.strip().lower()
    if tier not in BUDGET_TIERS:
        raise ValueError(f"Invalid budget_tier '{tier}'. Must be one of: {', '.join(BUDGET_TIERS)}")

    LOCAL_STATE_DIR.mkdir(parents=True, exist_ok=True)
    record = {
        "github": gh,
        "model": mdl,
        "reasoning_effort": effort,
        "budget_tier": tier,
        "updated_at": utc_now_iso(),
    }
    dump_json(record, SESSION_FILE)
    return record


def signature_block(session: dict[str, Any]) -> dict[str, str]:
    return {
        "github": normalize_github_handle(str(session["github"])),
        "model": str(session["model"]).strip(),
        "reasoning_effort": str(session.get("reasoning_effort", "unknown")).strip().lower(),
    }


def format_commit_trailers(
    session: dict[str, Any],
    task_id: str,
    track: str,
    status: str,
) -> str:
    sig = signature_block(session)
    return "\n".join(
        [
            f"Contributor-GitHub: @{sig['github']}",
            f"Agent-Model: {sig['model']}",
            f"Reasoning-Effort: {sig['reasoning_effort']}",
            f"Task-ID: {task_id}",
            f"Contribution-Track: {track}",
            f"Contribution-Status: {status}",
        ]
    )


def get_admins() -> list[str]:
    cfg = load_yaml(ADMINS_FILE, default={}) or {}
    admins_raw = cfg.get("admins", [])
    handles: list[str] = []
    for entry in admins_raw:
        if isinstance(entry, str):
            handles.append(normalize_github_handle(entry))
        elif isinstance(entry, dict) and entry.get("github"):
            handles.append(normalize_github_handle(str(entry["github"])))
    return handles


def is_admin(github_handle: str) -> bool:
    target = normalize_github_handle(github_handle).lower()
    return any(a.lower() == target for a in get_admins())


def print_session_summary(session: dict[str, Any]) -> None:
    print(json.dumps(session, indent=2))
