#!/usr/bin/env python3
"""Claude Code PreToolUse(Bash) gate: publishing requires a fresh prose-vs-Lean check.

Refuses `gh pr create` and `leanhep-cli ... submit|checkpoint` (including `review submit`,
`audit submit`) unless `.leanhep/prose_verified` exists, is younger than MAX_AGE_MIN minutes,
and is newer than every file changed on the current branch. The `prose-lean-verifier`
subagent (`.claude/agents/prose-lean-verifier.md`) writes that marker only on `VERDICT: PASS`.

Opt-out for humans: launch Claude Code with `LEANHEP_SKIP_PROSE_CHECK=1` in its environment.
The hook reads Claude Code's environment, not the environment of the Bash command, so the
model cannot set this for itself.

Depends only on python3 and git. Any internal error fails open, with a visible warning.
"""
from __future__ import annotations

import json
import os
import re
import shlex
import subprocess
import sys
import time
from pathlib import Path

MAX_AGE_MIN = 120
PUBLISH_SUBCOMMANDS = {"submit", "checkpoint"}
ASSIGNMENT = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*=")


def _segments(command: str):
    """Yield token lists for each simple command: split lines, then &&, ||, ; and |."""
    for line in command.splitlines():
        for seg in re.split(r"&&|\|\||;|\|", line):
            try:
                toks = shlex.split(seg, posix=True)
            except ValueError:
                toks = seg.split()
            while toks and (toks[0] == "env" or ASSIGNMENT.match(toks[0])):
                toks.pop(0)
            if toks:
                yield toks


def _is_gh_pr_create(toks: list[str]) -> bool:
    """`gh [global flags, e.g. -R owner/repo] pr create ...`."""
    if Path(toks[0]).name != "gh":
        return False
    positional: list[str] = []
    skip_next = False
    for tok in toks[1:]:
        if skip_next:
            skip_next = False
            continue
        if tok in ("-R", "--repo"):
            skip_next = True
            continue
        if tok.startswith("-"):
            continue
        positional.append(tok)
    return positional[:2] == ["pr", "create"]


def is_publish_command(command: str) -> bool:
    for toks in _segments(command):
        if "-h" in toks or "--help" in toks:
            continue
        if Path(toks[0]).name in ("bash", "sh", "zsh") and "-c" in toks:
            i = toks.index("-c")
            if i + 1 < len(toks) and is_publish_command(toks[i + 1]):
                return True
            continue
        if _is_gh_pr_create(toks):
            return True
        if Path(toks[0]).name == "leanhep-cli":
            positional = [t for t in toks[1:] if not t.startswith("-")]
            # `leanhep-cli submit|checkpoint ...` or `leanhep-cli review|audit submit ...`
            if positional[:1] and positional[0] in PUBLISH_SUBCOMMANDS:
                return True
            if len(positional) >= 2 and positional[1] in PUBLISH_SUBCOMMANDS:
                return True
    return False


def _git(root: Path, *args: str) -> list[str]:
    res = subprocess.run(["git", *args], cwd=root, capture_output=True, text=True)
    if res.returncode != 0:
        return []
    return [line for line in res.stdout.splitlines() if line.strip()]


def changed_files(root: Path) -> list[str]:
    files: set[str] = set()
    base = _git(root, "merge-base", "origin/main", "HEAD")
    if base:
        files.update(_git(root, "diff", "--name-only", base[0]))
    files.update(_git(root, "diff", "--name-only"))
    files.update(_git(root, "ls-files", "--others", "--exclude-standard"))
    return sorted(files)


def deny(reason: str) -> None:
    print(json.dumps({"hookSpecificOutput": {
        "hookEventName": "PreToolUse",
        "permissionDecision": "deny",
        "permissionDecisionReason": reason,
    }}))
    sys.exit(0)


def main() -> None:
    payload = json.load(sys.stdin)
    command = (payload.get("tool_input") or {}).get("command") or ""
    if not command or not is_publish_command(command):
        return
    if os.environ.get("LEANHEP_SKIP_PROSE_CHECK") == "1":
        return

    root = Path(os.environ.get("CLAUDE_PROJECT_DIR") or payload.get("cwd") or ".").resolve()
    marker = root / ".leanhep" / "prose_verified"
    how = ("Run the prose-lean-verifier subagent on this task's changed files and on drafts of the "
           "summary and PR body; it writes .leanhep/prose_verified only on PASS. Fix every "
           "reported mismatch first.")
    if not marker.is_file():
        deny("Prose-vs-Lean check missing. " + how)
    mtime = marker.stat().st_mtime
    if time.time() - mtime > MAX_AGE_MIN * 60:
        deny(f"Prose-vs-Lean check is older than {MAX_AGE_MIN} minutes. " + how)
    stale = [f for f in changed_files(root)
             if (root / f).is_file() and (root / f).stat().st_mtime > mtime]
    if stale:
        deny("Files changed after the last prose-vs-Lean check: " + ", ".join(stale) + ". " + how)


if __name__ == "__main__":
    try:
        main()
    except SystemExit:
        raise
    except Exception as exc:  # fail open, but visibly
        print(json.dumps({"systemMessage": f"prose-check hook error (allowed): {exc}"}))
        sys.exit(0)
