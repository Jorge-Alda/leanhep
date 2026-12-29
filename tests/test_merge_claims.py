"""Tests for `lit resolve`: automatic resolution of routine `claims.yaml` merge conflicts."""

from __future__ import annotations

import json
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))

from leanhep import datafmt, merge_claims  # noqa: E402
from leanhep.merge_claims import CannotResolve, merge_claims_text  # noqa: E402

PATH = "topics/901-demo/literature/A/claims.yaml"


def doc(notes: str = ' "Old."', refs: str = " []", status: str = "extracted", extra: str = "") -> str:
    return (
        "items:\n"
        '  - id: "A#EQ-01"\n'
        f"    formalization_status: {status}\n"
        f"    lean_refs:{refs}\n"
        f"    notes:{notes}\n"
        '  - id: "A#EQ-02"\n'
        "    formalization_status: extracted\n" + extra
    )


def ref(name: str) -> str:
    return f"\n      - file: {name}.lean\n        declaration: {name}.thm"


def first(text: str) -> dict:
    return datafmt._fallback_yaml_load(text)["items"][0]


class MergeClaimsTests(unittest.TestCase):
    def test_both_append_to_quoted_note(self) -> None:
        out = merge_claims_text(doc(), doc(' "Old. Ours."'), doc(' "Old. Theirs."'))
        self.assertEqual(first(out)["notes"], "Old. Theirs. Ours.")

    def test_both_append_to_folded_note_keeps_existing_lines(self) -> None:
        old = " >-\n      Old one.\n      Old two."
        out = merge_claims_text(doc(old), doc(old + "\n      Ours."), doc(old + "\n      Theirs."))
        self.assertIn("      Old one.\n      Old two.\n      Theirs.\n      Ours.\n", out)

    def test_both_add_refs(self) -> None:
        base = doc(refs=ref("B"))
        out = merge_claims_text(base, doc(refs=ref("B") + ref("O")), doc(refs=ref("B") + ref("T")))
        self.assertEqual([r["file"] for r in first(out)["lean_refs"]], ["B.lean", "T.lean", "O.lean"])

    def test_both_add_refs_to_empty_list(self) -> None:
        out = merge_claims_text(doc(), doc(refs=ref("O")), doc(refs=ref("T")))
        self.assertEqual([r["file"] for r in first(out)["lean_refs"]], ["T.lean", "O.lean"])

    def test_stops_on_rewrite(self) -> None:
        with self.assertRaisesRegex(CannotResolve, "rewrote"):
            merge_claims_text(doc(), doc(' "New."'), doc(' "Old. Theirs."'))

    def test_stops_on_status_disagreement(self) -> None:
        with self.assertRaisesRegex(CannotResolve, "formalization_status"):
            merge_claims_text(doc(), doc(status="proved"), doc(status="partially_proved"))

    def _merge_in_repo(self, other_file: bool) -> Path:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        repo = Path(tmp.name)

        def git(*args: str, check: bool = True) -> None:
            subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@example.invalid", *args],
                           cwd=repo, check=check, capture_output=True)

        def commit(note: str, extra: str) -> None:
            (repo / PATH).write_text(doc(f' "{note}"'), encoding="utf-8")
            (repo / "other.txt").write_text(extra, encoding="utf-8")
            git("add", "-A")
            git("commit", "-qm", note)

        (repo / PATH).parent.mkdir(parents=True)
        git("init", "-q", "-b", "main")
        commit("Old.", "base\n")
        git("checkout", "-qb", "pr")
        commit("Old. Ours.", "ours\n" if other_file else "base\n")
        git("checkout", "-q", "main")
        commit("Old. Theirs.", "theirs\n" if other_file else "base\n")
        git("checkout", "-q", "pr")
        git("merge", "main", check=False)
        return repo

    def test_resolves_merge_in_progress(self) -> None:
        repo = self._merge_in_repo(other_file=False)
        self.assertEqual(merge_claims.resolve_conflicted_claims(repo), [PATH])
        self.assertEqual(first((repo / PATH).read_text(encoding="utf-8"))["notes"], "Old. Theirs. Ours.")

    def test_pull_request_is_resolved_and_pushed(self) -> None:
        repo = self._merge_in_repo(other_file=False)
        origin = repo.parent / f"{repo.name}-origin.git"
        self.addCleanup(shutil.rmtree, origin, True)
        real_run = subprocess.run

        def git(*args: str) -> str:
            return real_run(["git", *args], cwd=repo, check=True, capture_output=True, text=True).stdout

        git("merge", "--abort")
        git("config", "user.name", "t")
        git("config", "user.email", "t@example.invalid")
        git("init", "-q", "--bare", str(origin))
        git("remote", "add", "origin", str(origin))
        git("push", "-q", "origin", "main", "pr", "pr:refs/pull/7/head")
        view = {"state": "OPEN", "headRefName": "pr", "baseRefName": "main", "isCrossRepository": False}

        def fake_run(cmd: list[str], **kwargs: object) -> subprocess.CompletedProcess[str]:
            if cmd[0] == "gh":
                return subprocess.CompletedProcess(cmd, 0, json.dumps(view), "")
            return real_run(cmd, **kwargs)

        with patch("leanhep.merge_claims.REPO_ROOT", repo), patch("subprocess.run", fake_run):
            result = merge_claims.resolve_pull_request(7)
        self.assertEqual((result["resolved"], result["pushed"]), ([PATH], True))
        self.assertEqual(git("ls-remote", "origin", "refs/heads/pr").split()[0], result["commit"])
        self.assertEqual(first(git("show", f"{result['commit']}:{PATH}"))["notes"], "Old. Theirs. Ours.")
        self.assertEqual(git("worktree", "list").count("\n"), 1)

    def test_leaves_everything_when_another_file_conflicts(self) -> None:
        repo = self._merge_in_repo(other_file=True)
        with self.assertRaisesRegex(CannotResolve, "other.txt"):
            merge_claims.resolve_conflicted_claims(repo)
        self.assertIn("<<<<<<<", (repo / PATH).read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
