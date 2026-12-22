"""Plot published contributor totals using only Git and the standard library."""

from __future__ import annotations

import csv
import io
import json
import math
import subprocess
from datetime import datetime, timezone
from html import escape
from pathlib import Path
from typing import Any

from .session import normalize_github_handle

History = list[tuple[int, dict[str, int]]]
_MONTHS = "Jan Feb Mar Apr May Jun Jul Aug Sep Oct Nov Dec".split()
# Light and dark pairs, assigned in order of first appearance rather than rank.
_COLORS = (
    ("#be5515", "#ffae6c"), ("#087d71", "#55dbc2"), ("#2463d4", "#79b5ff"),
    ("#8450bf", "#cc9cfe"), ("#ba386b", "#ff94b8"), ("#65751b", "#c4d96e"),
)


def _totals(users: list[dict[str, Any]]) -> dict[str, int]:
    return {normalize_github_handle(u["github"]).lower(): int(u["total_points"]) for u in users}


def score_events(root: Path, users: list[dict[str, Any]]) -> History:
    """Keep the first published totals, then every change in first-parent order.

    UTC commit times put work on the board when it was published. Separate
    commits can have the same timestamp, so a timestamp must not be a key.
    """
    if not users or not (root / ".git").exists():
        return []

    def git(*args: str, data: bytes = b"") -> bytes:
        return subprocess.check_output(["git", *args], cwd=root, input=data)

    revisions = git(
        "rev-list", "--timestamp", "--first-parent", "--reverse", "HEAD", "--", "scoreboard/summary.json"
    ).splitlines()
    history: History = []

    # Bound memory without running a process or recalculating awards per commit.
    for offset in range(0, len(revisions), 512):
        batch = [line.split() for line in revisions[offset:offset + 512]]
        requests = b"".join(commit + b":scoreboard/summary.json\n" for _, commit in batch)
        stream = io.BytesIO(git("cat-file", "--batch", data=requests))
        for stamp, _ in batch:
            header = stream.readline().split()
            if header[-1] == b"missing":  # An earlier commit deleted the file.
                continue
            row = json.loads(stream.read(int(header[-1])))
            stream.read(1)  # newline after the blob
            scores = _totals(row["users"])
            if not history or scores != history[-1][1]:
                history.append((int(stamp), scores))

    # The workflow runs before the bot commits its new summary. Keep this
    # last step deterministic even if the build is repeated hours later.
    current = _totals(users)
    if not history or current != history[-1][1]:
        stamp = git("rev-list", "--timestamp", "-1", "HEAD").split()[0]
        history.append((int(stamp), current))
    return history


def _labels(ends: list[float], bottom: float, gap: int) -> list[float]:
    """Keep the colored endpoint labels separated, including tied scores."""
    positions: list[float] = []
    for y in ends:
        positions.append(max(y, positions[-1] + gap) if positions else y)
    ceiling = bottom
    for i in reversed(range(len(positions))):
        positions[i] = min(positions[i], ceiling)
        ceiling = positions[i] - gap
    return positions


def render_svg(history: History, handles: list[str]) -> str:
    """Plot each score change at its UTC time. Handles are in leaderboard order."""
    first = datetime.fromtimestamp(history[0][0], timezone.utc)
    last = datetime.fromtimestamp(history[-1][0], timezone.utc)
    latest = history[-1][1]
    left, right, top, gap = 78, 752, 80, 31
    bottom = top + max(282, gap * (len(handles) - 1))
    height = bottom + 54
    peak = max(1, max(value for _, scores in history for value in scores.values()))
    magnitude = 10 ** max(0, len(str(peak // 4)) - 1)
    step = next(magnitude * n for n in (1, 2, 5, 10) if magnitude * n * 5 >= peak)
    limit = ((peak + step - 1) // step) * step

    # Anchor ticks to UTC boundaries, independently of when the gains occurred.
    hour, day = 3600, 86400
    start = history[0][0] // day * day
    finish = history[-1][0]
    span = max(1, finish - start)

    def x(stamp: int) -> float:
        return round(right - (right - left) * (finish - stamp) / span, 3)

    def y(points: int) -> float:
        return round(bottom - (bottom - top) * points / limit, 2)

    def short(dt: datetime) -> str:
        return f"{dt.day} {_MONTHS[dt.month - 1]}"

    if first.date() == last.date():
        period = f"{short(last)} {last.year}"
    elif (first.year, first.month) == (last.year, last.month):
        period = f"{first.day}–{short(last)} {last.year}"
    else:
        since = short(first) + (f" {first.year}" if first.year != last.year else "")
        period = f"{since} – {short(last)} {last.year}"
    colors = {}
    for _, scores in history:
        for key in sorted(scores):
            if key not in colors:
                colors[key] = len(colors) % len(_COLORS)

    svg = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="1100" height="{height}" '
        f'viewBox="0 0 1100 {height}" role="img" aria-labelledby="title desc">',
        f'<title id="title">Score history, {period} (UTC)</title>',
        '<desc id="desc">Contributor totals after each score change. Latest scores in descending order: '
        + ", ".join(f'{escape(h)} {latest[h.lower()]:,}' for h in handles) + '.</desc>',
        '<style>',
        'text{font-family:-apple-system,BlinkMacSystemFont,"Segoe UI",sans-serif;font-variant-numeric:tabular-nums}',
        '.bg{fill:#fff;stroke:#d1d9e0}.ink{fill:#1f2937}.tick{fill:#596779;font-size:15px}.grid{stroke:#e2e8ef}',
        *(f'.s{i}{{color:{light}}}' for i, (light, _) in enumerate(_COLORS)),
        '@media (prefers-color-scheme:dark){',
        '.bg{fill:#0d1117;stroke:#3d444d}.ink{fill:#f0f6fc}.tick{fill:#adb8c7}.grid{stroke:#2c3542}',
        *(f'.s{i}{{color:{dark}}}' for i, (_, dark) in enumerate(_COLORS)),
        '}',
        '</style>',
        f'<rect class="bg" x="0.5" y="0.5" width="1099" height="{height - 1}" rx="14"/>',
        '<text class="ink" x="26" y="41" font-size="24" font-weight="650">Score history</text>',
        f'<text class="tick" x="1074" y="39" text-anchor="end">{period} · UTC</text>',
    ]
    for mark in range(0, limit + 1, step):
        svg.append(f'<path class="grid" d="M{left} {y(mark)}H{right}"/>')
        svg.append(f'<text class="tick" x="{left - 14}" y="{y(mark) + 5}" text-anchor="end">{mark:,}</text>')

    if span < 3 * day:
        interval = next(n * hour for n in (1, 2, 3, 6, 12) if n * hour * 9 >= span)
    else:
        interval = math.ceil(span / (day * (7 if span > 365 * day else 10))) * day
    for stamp in range(start, finish + 1, interval):
        dt = datetime.fromtimestamp(stamp, timezone.utc)
        if span > 365 * day:
            tick = f"{_MONTHS[dt.month - 1]} {dt.year}"
        elif interval < day and (dt.hour or first.date() == last.date()):
            tick = f"{dt.hour:02}:00"
        else:
            tick = short(dt)
        svg.append(f'<text class="tick" x="{x(stamp)}" y="{bottom + 30}" text-anchor="middle">{tick}</text>')

    ends = [y(latest[h.lower()]) for h in handles]
    for handle, end, label in zip(handles, ends, _labels(ends, bottom, gap)):
        key = handle.lower()
        # Hold the old total until the exact update. Do not draw a vertex
        # for every other contributor's score changes.
        points = history[0][1].get(key, 0)
        commands = [f"M{left} {y(points)}"]
        for stamp, scores in history[1:]:
            new = scores.get(key, 0)
            if new != points:
                commands.append(f"H{x(stamp)}V{y(new)}")
                points = new
        commands.append(f"H{right}")
        svg.append(f'<g class="s{colors[key]}" fill="currentColor">')
        svg.append(f'<path d="{"".join(commands)}" fill="none" stroke="currentColor" '
                   'stroke-width="2.7" stroke-linejoin="round"/>')
        svg.append(f'<circle cx="{right}" cy="{end}" r="5.5"/>')
        size = min(16, 390 / max(len(handle), 1))
        svg.append(f'<text x="783" y="{label + 5:.1f}" font-size="{size:.1f}" font-weight="600">@{escape(handle)}</text>')
        svg.append(f'<text x="1074" y="{label + 5:.1f}" text-anchor="end" font-size="18" '
                   f'font-weight="700">{latest[key]:,}</text>')
        svg.append('</g>')
    return "\n".join([*svg, "</svg>", ""])


def write_history(root: Path, users: list[dict[str, Any]]) -> bool:
    history = score_events(root, users)
    if len(history) < 2:
        return False
    handles = [u["github"] for u in users]
    directory = root / "scoreboard"
    directory.mkdir(parents=True, exist_ok=True)
    (directory / "history.svg").write_text(render_svg(history, handles), encoding="utf-8")
    keys = sorted(handles, key=str.lower)
    with (directory / "history.csv").open("w", encoding="utf-8", newline="") as stream:
        writer = csv.writer(stream, lineterminator="\n")
        # A handle is a label, never a spreadsheet expression.
        labels = ["'" + h if h.startswith(("=", "+", "-", "@")) else h for h in keys]
        writer.writerow(["Time (UTC)", *labels])
        for stamp, totals in history:
            time = datetime.fromtimestamp(stamp, timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
            writer.writerow([time, *(totals.get(h.lower(), 0) for h in keys)])
    return True
