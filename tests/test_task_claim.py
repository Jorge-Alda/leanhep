"""Tests for upstream `--repo` resolution and loud failure on GitHub `/claim` errors."""

from __future__ import annotations

import datetime as dt
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))

from leanhep import tasks  # noqa: E402
from leanhep.constants import UPSTREAM_GITHUB_REPO  # noqa: E402


def _cp(returncode: int = 0, stdout: str = "", stderr: str = "") -> subprocess.CompletedProcess[str]:
    return subprocess.CompletedProcess(args=[], returncode=returncode, stdout=stdout, stderr=stderr)


class TaskClaimTests(unittest.TestCase):
    def _sample_task(self, tmp: Path, github_issue: int | None = 312):
        tdir = tmp / "topics" / "001-demo"
        fpath = tdir / "tasks" / "R001-61.yaml"
        fpath.parent.mkdir(parents=True, exist_ok=True)
        spec = {
            "id": "R001-61",
            "topic": "001-demo",
            "title": "Demo task",
            "track": "proof",
            "budget_tier": "micro",
            "status": "open",
            "github_issue": github_issue,
            "target_files": ["LeanHEP/Demo.lean"],
        }
        return tdir, fpath, spec

    def test_resolve_github_repo_priority(self) -> None:
        with patch.dict(os.environ, {"LEANHEP_GITHUB_REPO": "custom-org/leanhep"}):
            self.assertEqual(tasks.resolve_github_repo(), "custom-org/leanhep")

        with (
            patch.dict(os.environ, {}, clear=False),
            patch("leanhep.tasks.subprocess.run", return_value=_cp(0, "git@github.com:org-up/leanhep.git\n")),
        ):
            os.environ.pop("LEANHEP_GITHUB_REPO", None)
            self.assertEqual(tasks.resolve_github_repo(), "org-up/leanhep")

        with (
            patch.dict(os.environ, {}, clear=False),
            patch("leanhep.tasks.subprocess.run", return_value=_cp(0, "https://github.com/org-https/leanhep.git\n")),
        ):
            os.environ.pop("LEANHEP_GITHUB_REPO", None)
            self.assertEqual(tasks.resolve_github_repo(), "org-https/leanhep")

        with (
            patch.dict(os.environ, {}, clear=False),
            patch("leanhep.tasks.subprocess.run", return_value=_cp(2, "", "fatal: No such remote 'upstream'")),
        ):
            os.environ.pop("LEANHEP_GITHUB_REPO", None)
            self.assertEqual(tasks.resolve_github_repo(), UPSTREAM_GITHUB_REPO)

    def test_claim_passes_repo_and_succeeds(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            root = Path(tmpdir)
            tdir, fpath, spec = self._sample_task(root, github_issue=312)
            active_file = root / ".leanhep" / "active_task.json"
            calls: list[list[str]] = []

            def fake_run(cmd, **kwargs):
                calls.append(list(cmd))
                if cmd[:3] == ["gh", "issue", "view"]:
                    return _cp(0, json.dumps({"state": "OPEN", "labels": [], "comments": [], "updatedAt": "2026-12-17T10:00:00Z"}))
                if cmd[:3] == ["gh", "issue", "comment"]:
                    return _cp(0, "https://github.com/Jorge-Alda/leanhep/issues/312#issuecomment-1\n")
                return _cp(2, "", "no upstream")

            session = {"github": "alice-hep", "model": "gemini-4-neon", "reasoning_effort": "medium"}
            with (
                patch.object(tasks, "REPO_ROOT", root),
                patch.object(tasks, "ACTIVE_TASK_FILE", active_file),
                patch.object(tasks, "CONTRIBUTIONS_DIR", root / "contributions"),
                patch("leanhep.tasks.require_session", return_value=session),
                patch("leanhep.tasks.find_task", return_value=(tdir, fpath, spec)),
                patch("leanhep.tasks.resolve_github_repo", return_value="Jorge-Alda/leanhep"),
                patch("leanhep.tasks.subprocess.run", side_effect=fake_run),
            ):
                rec = tasks.claim_task("R001-61", post_github_comment=True)

            self.assertTrue(rec["github_comment_posted"])
            self.assertTrue(active_file.is_file())
            self.assertIn("--repo", calls[0])
            self.assertIn("Jorge-Alda/leanhep", calls[0])
            self.assertIn("--repo", calls[1])
            self.assertIn("Jorge-Alda/leanhep", calls[1])

    def test_claim_fails_loudly_when_issue_view_fails(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            root = Path(tmpdir)
            tdir, fpath, spec = self._sample_task(root, github_issue=312)
            active_file = root / ".leanhep" / "active_task.json"
            session = {"github": "alice-hep", "model": "gemini-4-neon", "reasoning_effort": "medium"}

            with (
                patch.object(tasks, "REPO_ROOT", root),
                patch.object(tasks, "ACTIVE_TASK_FILE", active_file),
                patch.object(tasks, "CONTRIBUTIONS_DIR", root / "contributions"),
                patch("leanhep.tasks.require_session", return_value=session),
                patch("leanhep.tasks.find_task", return_value=(tdir, fpath, spec)),
                patch("leanhep.tasks.resolve_github_repo", return_value="Jorge-Alda/leanhep"),
                patch("leanhep.tasks.subprocess.run", return_value=_cp(1, "", "error connecting to api.github.com")),
            ):
                with self.assertRaises(RuntimeError) as ctx:
                    tasks.claim_task("R001-61", post_github_comment=True)

            self.assertIn("error connecting to api.github.com", str(ctx.exception))
            self.assertIn("--local-only", str(ctx.exception))
            self.assertFalse(active_file.exists())

    def test_claim_fails_loudly_when_issue_comment_fails(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            root = Path(tmpdir)
            tdir, fpath, spec = self._sample_task(root, github_issue=312)
            active_file = root / ".leanhep" / "active_task.json"
            session = {"github": "alice-hep", "model": "gemini-4-neon", "reasoning_effort": "medium"}

            def fake_run(cmd, **kwargs):
                if cmd[:3] == ["gh", "issue", "view"]:
                    return _cp(0, json.dumps({"state": "OPEN", "labels": [], "comments": [], "updatedAt": "2026-12-17T10:00:00Z"}))
                return _cp(1, "", "HTTP 403: Resource not accessible")

            with (
                patch.object(tasks, "REPO_ROOT", root),
                patch.object(tasks, "ACTIVE_TASK_FILE", active_file),
                patch.object(tasks, "CONTRIBUTIONS_DIR", root / "contributions"),
                patch("leanhep.tasks.require_session", return_value=session),
                patch("leanhep.tasks.find_task", return_value=(tdir, fpath, spec)),
                patch("leanhep.tasks.resolve_github_repo", return_value="Jorge-Alda/leanhep"),
                patch("leanhep.tasks.subprocess.run", side_effect=fake_run),
            ):
                with self.assertRaises(RuntimeError) as ctx:
                    tasks.claim_task("R001-61", post_github_comment=True)

            self.assertIn("HTTP 403", str(ctx.exception))
            self.assertFalse(active_file.exists())

    def test_claim_local_only_skips_github(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            root = Path(tmpdir)
            tdir, fpath, spec = self._sample_task(root, github_issue=312)
            active_file = root / ".leanhep" / "active_task.json"
            session = {"github": "alice-hep", "model": "gemini-4-neon", "reasoning_effort": "medium"}

            with (
                patch.object(tasks, "REPO_ROOT", root),
                patch.object(tasks, "ACTIVE_TASK_FILE", active_file),
                patch.object(tasks, "CONTRIBUTIONS_DIR", root / "contributions"),
                patch("leanhep.tasks.require_session", return_value=session),
                patch("leanhep.tasks.find_task", return_value=(tdir, fpath, spec)),
                patch("leanhep.tasks.subprocess.run", side_effect=AssertionError("gh should not be called")),
            ):
                rec = tasks.claim_task("R001-61", post_github_comment=False)

            self.assertFalse(rec["github_comment_posted"])
            self.assertTrue(active_file.is_file())

    def test_claim_blocks_when_other_user_holds_active_lease(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            root = Path(tmpdir)
            tdir, fpath, spec = self._sample_task(root, github_issue=312)
            active_file = root / ".leanhep" / "active_task.json"
            session = {"github": "bob-hep", "model": "gemini-4-neon", "reasoning_effort": "medium"}
            recent = (dt.datetime.now(dt.timezone.utc) - dt.timedelta(hours=1)).isoformat().replace("+00:00", "Z")
            issue_payload = {
                "state": "OPEN",
                "labels": [],
                "comments": [
                    {
                        "author": {"login": "alice-hep"},
                        "body": "/claim @alice-hep | model: gpt-5 | effort: high",
                        "createdAt": recent,
                    }
                ],
                "updatedAt": recent,
            }

            with (
                patch.object(tasks, "REPO_ROOT", root),
                patch.object(tasks, "ACTIVE_TASK_FILE", active_file),
                patch.object(tasks, "CONTRIBUTIONS_DIR", root / "contributions"),
                patch("leanhep.tasks.require_session", return_value=session),
                patch("leanhep.tasks.find_task", return_value=(tdir, fpath, spec)),
                patch("leanhep.tasks.resolve_github_repo", return_value="Jorge-Alda/leanhep"),
                patch("leanhep.tasks.subprocess.run", return_value=_cp(0, json.dumps(issue_payload))),
            ):
                with self.assertRaises(RuntimeError) as ctx:
                    tasks.claim_task("R001-61", post_github_comment=True)

            self.assertIn("currently leased by @alice-hep", str(ctx.exception))
            self.assertFalse(active_file.exists())


if __name__ == "__main__":
    unittest.main()
