"""Map repository-relative paths to Lake packages and plan topic CI jobs."""

from __future__ import annotations

import json
import re
import shutil
from pathlib import Path

from .constants import REPO_ROOT
from .datafmt import load_json, load_yaml

SLUG = re.compile(r"[0-9]{3}-[a-z0-9-]+")


def package_path(rel: str) -> Path:
    """The original topic lives at root. New packages always live in topics/<slug>/lean."""
    path = Path(rel)
    if path.is_absolute() or ".." in path.parts:
        raise ValueError(f"Expected repository-relative source path: {rel}")
    if len(path.parts) >= 3 and path.parts[0] == "topics" and path.parts[2] == "lean":
        return Path(*path.parts[:3])
    return Path(".")


def topic_package(tdir: Path) -> Path:
    if not SLUG.fullmatch(tdir.name):
        raise ValueError(f"Invalid topic directory: {tdir.name}")
    root = load_yaml(tdir / "topic.yaml")["lean_root"]
    package = package_path(root)
    if package not in (Path("."), Path("topics") / tdir.name / "lean") or not Path(root).is_relative_to(
        package / "LeanHEP/Topics"
    ):
        raise ValueError(f"Invalid lean_root for {tdir.name}: {root}")
    return package


def check_targets(tdir: Path, paths: list[str]) -> None:
    sources = [f for f in paths if f.endswith(".lean")]
    if sources:
        expected = topic_package(tdir)
        for rel in sources:
            if package_path(rel) != expected:
                raise ValueError(f"{tdir.name}: Lean target outside task workspace: {rel}")


def scaffold_package(tdir: Path) -> Path:
    package = tdir / "lean"
    source = package / "LeanHEP"
    source.mkdir(parents=True)
    for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json", "LeanHEP.lean"):
        shutil.copyfile(REPO_ROOT / name, package / name)
    # Share source only. Each toolchain builds its own Common oleans.
    (source / "Common").symlink_to("../../../../LeanHEP/Common", target_is_directory=True)
    return package


def is_generated(rel: str) -> bool:
    """Files the scoreboard bot rewrites. They are outputs, so changing them affects no topic."""
    parts = Path(rel).parts
    if rel == "SCOREBOARD.md" or parts[0] == "scoreboard":
        return True
    return len(parts) >= 3 and parts[0] == "topics" and (parts[2] == "reports" or parts[2:] == ("REPORT.md",))


def with_dependents(dirs: list[Path], selected: list[Path]) -> list[Path]:
    """Add topics with a task that depends on a task of a selected topic, since it may now be unblocked."""
    upstream = {p.stem for d in selected for p in (d / "tasks").glob("*.yaml")}
    result = []
    for d in dirs:
        if d in selected:
            result.append(d)
            continue
        own = {p.stem for p in (d / "tasks").glob("*.yaml")}
        if any(
            str(dep) in upstream and str(dep) not in own
            for p in (d / "tasks").glob("*.yaml")
            for dep in (load_yaml(p, default={}) or {}).get("depends_on") or []
        ):
            result.append(d)
    return result


def affected_topics(dirs: list[Path], changes: list[str] | None) -> list[Path]:
    """Unknown, deleted or shared inputs conservatively select every workspace."""
    by_name = {d.name: d for d in dirs}
    roots = {d: load_yaml(d / "topic.yaml")["lean_root"] for d in dirs}
    selected = set()
    for rel in changes or []:
        if is_generated(rel):
            continue
        parts = Path(rel).parts
        if len(parts) >= 2 and parts[0] == "topics":
            name = parts[1]
        elif rel in {"lakefile.toml", "lakefile.lean", "lean-toolchain", "lake-manifest.json", "LeanHEP.lean"}:
            selected.update(d.name for d, root in roots.items() if package_path(root) == Path("."))
            continue
        elif rel.startswith("LeanHEP/Topics/"):
            owners = [d for d, root in roots.items() if rel.startswith(root + "/") or rel == root + ".lean"]
            if len(owners) != 1:
                return dirs
            name = owners[0].name
        elif rel.startswith("contributions/") and rel.endswith(".json") and (REPO_ROOT / rel).is_file():
            name = load_json(REPO_ROOT / rel)["topic"]
        else:
            return dirs
        if name not in by_name:
            return dirs
        selected.add(name)
    return [d for d in dirs if d.name in selected] if selected else dirs


def ci_matrix(base: str | None, *, dependents: bool = False) -> dict:
    from .latex import list_topic_dirs
    from .verify import get_changed_files

    every = list_topic_dirs()
    dirs = affected_topics(every, get_changed_files(base) if base else None)
    if dependents:
        dirs = with_dependents(every, dirs)
    if not dirs:
        raise ValueError("No topic workspaces found")
    return {"include": [{"topic": d.name, "workspace": topic_package(d).as_posix()} for d in dirs]}


if __name__ == "__main__":
    import sys

    print(json.dumps(ci_matrix(sys.argv[1] if len(sys.argv) > 1 else None)))
