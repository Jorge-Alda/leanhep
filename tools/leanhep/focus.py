"""Task focus limits: one question per task, and a soft size limit on Lean files."""

from __future__ import annotations

import re
from typing import Any

from .constants import CONFIG_DIR, REPO_ROOT
from .datafmt import load_yaml

FOCUSED_TRACKS = ("statement", "proof", "extension")

# A list marker stands alone: "SU(2)", "U(1)" and "f(1)" are not markers.
_MARKER = re.compile(r"(?<![^\s:;.])\((\d{1,2})\)(?=\s)")


def _limits() -> dict[str, Any]:
    return load_yaml(CONFIG_DIR / "task_limits.yaml", default={}) or {}


def count_numbered_items(text: str) -> int:
    """Length of the longest run "(1)", "(2)", ... among the list markers in `text`."""
    found = {int(n) for n in _MARKER.findall(text or "")}
    count = 0
    while count + 1 in found:
        count += 1
    return count


def task_focus_error(spec: dict[str, Any]) -> str | None:
    """Explain why a task spec bundles too much work, or return None if it is acceptable."""
    if spec.get("track") not in FOCUSED_TRACKS or str(spec.get("multipart_reason") or "").strip():
        return None
    limit = int(_limits().get("max_numbered_items", 2))
    count = count_numbered_items(str(spec.get("instructions") or ""))
    if count <= limit:
        return None
    return (
        f"Task {spec.get('id')} lists {count} numbered items (limit {limit}). Give each question its own task "
        "with `admin add-task`, using `--depends-on` only where one needs another's result. If the items are "
        "steps of a single argument, record why with `--multipart-reason`."
    )


def lean_size_warnings(lean_files: list[str]) -> list[str]:
    """Advisory messages for Lean files over the soft line limit."""
    limit = int(_limits().get("lean_file_soft_limit_lines", 1500))
    warnings: list[str] = []
    for rel in lean_files:
        path = REPO_ROOT / rel
        if not rel.endswith(".lean") or not path.is_file():
            continue
        lines = len(path.read_text(encoding="utf-8").splitlines())
        if lines > limit:
            warnings.append(
                f"{rel} has {lines} lines (soft limit {limit}). This does not block you: check for extra "
                "cases or duplicated definitions, and propose generalizations as new tasks."
            )
    return warnings
