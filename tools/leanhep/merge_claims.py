"""Resolve the routine merge conflicts in `claims.yaml`: both sides appended to `notes` or added `lean_refs`.

Items and fields that only one side changed are copied as text, so their layout is preserved.
Anything that needs judgement raises `CannotResolve` and nothing is committed.
"""

from __future__ import annotations

import fnmatch
import json
import re
import shutil
import subprocess
import tempfile
import textwrap
from pathlib import Path
from typing import Any

from . import datafmt
from .constants import REPO_ROOT
from .latex import verify_topic_literature

CLAIMS_GLOB = "topics/*/literature/*/claims.yaml"
_ITEM = re.compile(r"^( *)- id:\s*(\S.*?)\s*$")


class CannotResolve(RuntimeError):
    """The conflict needs a human (or agent) decision."""


def _parsers_agree(text: str) -> bool:
    """Whether PyYAML and the stdlib fallback read `text` the same way (True without PyYAML)."""
    if datafmt._pyyaml is None:
        return True
    return datafmt._pyyaml.safe_load(text) == datafmt._fallback_yaml_load(text)


def _value(block: str | None) -> Any:
    """Value of a single `key: ...` block."""
    if block is None:
        return None
    text = textwrap.dedent(block)
    loaded = datafmt._pyyaml.safe_load(text) if datafmt._pyyaml else datafmt._fallback_yaml_load(text)
    return next(iter(loaded.values()))


def _split(text: str, start: re.Pattern[str]) -> tuple[str, dict[str, str]]:
    """Split text into a preamble and blocks, each beginning at a line that matches `start`."""
    preamble, blocks, key = [], {}, None
    for line in text.splitlines(keepends=True):
        if match := start.match(line):
            key = match.group(match.lastindex or 0).strip()
            if key in blocks:
                raise CannotResolve(f"duplicate entry '{key}'")
            blocks[key] = [line]
        elif key is None:
            preamble.append(line)
        else:
            blocks[key].append(line)
    return "".join(preamble), {k: "".join(v) for k, v in blocks.items()}


def _simple(base: str | None, ours: str | None, theirs: str | None) -> tuple[bool, str | None]:
    """Ordinary three-way merge of one block; returns (resolved, text)."""
    if ours == theirs or ours == base:
        return True, theirs
    if theirs == base:
        return True, ours
    return False, None


def _order(ours: dict[str, str], theirs: dict[str, str]) -> list[str]:
    """Keys in `theirs` order, with keys found only in `ours` placed after their predecessor."""
    keys, previous = list(theirs), None
    for key in ours:
        if key not in theirs:
            keys.insert(keys.index(previous) + 1 if previous in keys else 0, key)
        previous = key
    return keys


def _merge_notes(base: str | None, ours: str, theirs: str) -> str:
    """Keep both appended texts, the target branch's (`theirs`) first."""
    old = str(_value(base) or "").rstrip()
    values = [_value(ours), _value(theirs)]
    additions = []
    for value in values:
        if not isinstance(value, str) or not value.startswith(old):
            raise CannotResolve("one side rewrote existing `notes` text")
        rest = value[len(old) :]
        if old and rest and not rest[0].isspace():
            raise CannotResolve("one side edited the end of the existing `notes` text")
        additions.append(rest.strip())
    ours_add, theirs_add = additions
    if ours_add == theirs_add or not ours_add:
        return theirs
    parts = [p for p in (old, theirs_add, ours_add) if p]
    expected = " ".join(parts)
    indent = " " * (len(theirs) - len(theirs.lstrip(" ")))
    if any("\n" in p for p in parts):
        merged = f"{indent}notes: {json.dumps(expected, ensure_ascii=False)}\n"
    elif old and theirs.splitlines()[0].strip() == "notes: >-":
        merged = f"{theirs.rstrip()}\n{indent}  {ours_add}\n"
    else:
        merged = f"{indent}notes: >-\n" + "".join(f"{indent}  {p}\n" for p in parts)
    if _value(merged) != expected:
        raise CannotResolve("could not write the merged `notes` faithfully")
    return merged


def _merge_refs(base: str | None, ours: str, theirs: str) -> str:
    """Keep the links added by either side."""
    old, mine, other = (_value(b) or [] for b in (base, ours, theirs))
    if any(ref not in mine or ref not in other for ref in old):
        raise CannotResolve("one side removed or changed an existing `lean_refs` entry")
    new = [ref for ref in mine if ref not in other]
    if not new:
        return theirs
    if not other:
        return ours
    chunks = re.split(r"(?m)^(?= *- )", ours)[1:]
    added = [c.rstrip() + "\n" for c in chunks if _value("k:\n" + textwrap.indent(textwrap.dedent(c), "  "))[0] in new]
    merged = theirs.rstrip() + "\n" + "".join(added)
    if _value(merged) != other + new:
        raise CannotResolve("could not write the merged `lean_refs` faithfully")
    return merged


def _merge_item(item_id: str, indent: int, base: str, ours: str, theirs: str) -> str:
    field = re.compile(rf"^(?: {{{indent}}}- | {{{indent + 2}}})([A-Za-z_]+):")
    b, o, t = (_split(text, field)[1] for text in (base, ours, theirs))
    merged = []
    for key in _order(o, t):
        bb, ob, tb = b.get(key), o.get(key), t.get(key)
        done, text = _simple(*(x.rstrip() + "\n" if x is not None else None for x in (bb, ob, tb)))
        if not done:
            try:
                if ob is None or tb is None:
                    raise CannotResolve(f"one side removed `{key}` and the other changed it")
                if _value(ob) == _value(tb):
                    text = tb
                elif key == "notes":
                    text = _merge_notes(bb, ob, tb)
                elif key == "lean_refs":
                    text = _merge_refs(bb, ob, tb)
                else:
                    raise CannotResolve(f"both sides changed `{key}`")
            except CannotResolve as exc:
                raise CannotResolve(f"{item_id}: {exc}") from None
        if text is not None:
            merged.append(text.rstrip() + "\n")
    return "".join(merged)


def merge_claims_text(base: str, ours: str, theirs: str) -> str:
    """Three-way merge of one `claims.yaml`; `theirs` is the branch being merged in."""
    first = next((m for line in theirs.splitlines() if (m := _ITEM.match(line))), None)
    if first is None:
        raise CannotResolve("no items found")
    indent = len(first.group(1))
    start = re.compile(rf"^ {{{indent}}}- id:\s*(\S.*?)\s*$")
    (bh, b), (oh, o), (th, t) = (_split(text, start) for text in (base, ours, theirs))
    done, header = _simple(bh, oh, th)
    if not done:
        raise CannotResolve("both sides changed the file header")
    blocks = [header or ""]
    for key in _order(o, t):
        bb, ob, tb = (x[key].rstrip() + "\n" if key in x else None for x in (b, o, t))
        done, text = _simple(bb, ob, tb)
        if not done:
            if bb is None or ob is None or tb is None:
                raise CannotResolve(f"{key}: added differently, or removed on one side and changed on the other")
            text = _merge_item(key, indent, bb, ob, tb)
        if text is not None:
            blocks.append(text)
    merged = "".join(blocks)
    _value("k:\n" + textwrap.indent(merged, "  "))  # must still be valid YAML
    if _parsers_agree(ours) and _parsers_agree(theirs) and not _parsers_agree(merged):
        raise CannotResolve("the two YAML parsers read the merged text differently")
    return merged


def _git(repo: Path, *args: str, check: bool = True) -> subprocess.CompletedProcess[str]:
    proc = subprocess.run(["git", *args], cwd=repo, capture_output=True, text=True, encoding="utf-8", check=False)
    if check and proc.returncode != 0:
        raise RuntimeError(f"git {' '.join(args)} failed:\n{proc.stderr.strip()}")
    return proc


def resolve_conflicted_claims(repo: Path = REPO_ROOT) -> list[str]:
    """Resolve the `claims.yaml` conflicts of the merge in progress in `repo` and stage them."""
    if _git(repo, "rev-parse", "-q", "--verify", "MERGE_HEAD", check=False).returncode != 0:
        raise RuntimeError("No merge in progress. Run `git merge origin/main` first (not a rebase), or use --pr.")
    paths = _git(repo, "diff", "--name-only", "--diff-filter=U").stdout.split()
    if others := [p for p in paths if not fnmatch.fnmatch(p, CLAIMS_GLOB)]:
        raise CannotResolve(f"other files are in conflict: {', '.join(others)}")

    merged: dict[str, str] = {}
    for path in paths:
        try:
            stages = [_git(repo, "show", f":{n}:{path}").stdout for n in (1, 2, 3)]
            merged[path] = merge_claims_text(*stages)
        except RuntimeError as exc:
            raise CannotResolve(f"{path}: {exc}") from None

    for path, text in merged.items():
        (repo / path).write_text(text, encoding="utf-8")
    for topic in sorted({p.split("/")[1] for p in merged}):
        ok, errors = verify_topic_literature(topic, topic_dir=repo / "topics" / topic)
        if not ok:
            raise CannotResolve("merged claims fail literature verification:\n- " + "\n- ".join(errors))
    if merged:
        _git(repo, "add", "--", *merged)
    return list(merged)


def resolve_pull_request(number: int, push: bool = True) -> dict[str, Any]:
    """Merge the base branch into a PR in a temporary worktree, resolve, commit and push.

    Nothing from the PR branch is executed.
    """
    fields = "state,headRefName,baseRefName,headRepository,headRepositoryOwner,isCrossRepository"
    proc = subprocess.run(
        ["gh", "pr", "view", str(number), "--json", fields], cwd=REPO_ROOT, capture_output=True, text=True, check=False
    )
    if proc.returncode != 0:
        raise RuntimeError(f"gh pr view {number} failed:\n{proc.stderr.strip()}")
    pr = json.loads(proc.stdout)
    if pr["state"] != "OPEN":
        raise RuntimeError(f"PR #{number} is {pr['state']}.")
    branch, base = pr["headRefName"], pr["baseRefName"]
    remote = "origin"
    if pr["isCrossRepository"]:
        remote = f"https://github.com/{pr['headRepositoryOwner']['login']}/{pr['headRepository']['name']}.git"

    _git(REPO_ROOT, "fetch", "-q", "origin", base)
    _git(REPO_ROOT, "fetch", "-q", "origin", f"pull/{number}/head")
    head = _git(REPO_ROOT, "rev-parse", "FETCH_HEAD").stdout.strip()
    tmp = Path(tempfile.mkdtemp(prefix="leanhep-resolve-"))
    try:
        _git(REPO_ROOT, "worktree", "add", "-q", "--detach", str(tmp), head)
        merge = _git(tmp, "merge", "--no-commit", "--no-ff", f"origin/{base}", check=False)
        if not _git(tmp, "diff", "--name-only", "--diff-filter=U").stdout.strip():
            if merge.returncode != 0:
                raise RuntimeError(f"git merge failed:\n{merge.stderr.strip()}")
            return {"pr": number, "resolved": [], "pushed": False, "note": "no conflicts"}
        resolved = resolve_conflicted_claims(tmp)
        message = f"Merge {base} into {branch}: resolve claims.yaml conflicts"
        _git(tmp, "commit", "-q", "-m", message)
        commit = _git(tmp, "rev-parse", "HEAD").stdout.strip()
        if push:
            _git(tmp, "push", "-q", remote, f"HEAD:refs/heads/{branch}")
        return {"pr": number, "resolved": resolved, "commit": commit, "pushed": push}
    finally:
        _git(REPO_ROOT, "worktree", "remove", "--force", str(tmp), check=False)
        shutil.rmtree(tmp, ignore_errors=True)
