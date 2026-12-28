"""Tests for `depends_on` enforcement: blocked status, claiming, issue sync and schema checks."""

from __future__ import annotations

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))

from leanhep import admin, harvest, tasks, verify  # noqa: E402
from leanhep.datafmt import dump_yaml, load_yaml  # noqa: E402

SESSION = {"github": "alice", "model": "model-a", "reasoning_effort": "high", "budget_tier": "deep"}


class TaskDependencyTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.topic = self.root / "topics" / "901-demo"
        self.other = self.root / "topics" / "902-demo"
        for d in (self.topic, self.other):
            (d / "tasks").mkdir(parents=True)
        contributions = self.root / "contributions"
        contributions.mkdir()

        def topic_dirs() -> list[Path]:
            return [self.topic, self.other]

        def resolve(query: str) -> Path:
            return next(d for d in topic_dirs() if d.name.startswith(query))

        self.gh_calls: list[list[str]] = []

        def fake_run(cmd: list[str], **_: object) -> subprocess.CompletedProcess[str]:
            self.gh_calls.append(cmd)
            url = f"https://github.com/o/r/issues/{len(self.gh_calls)}\n"
            return subprocess.CompletedProcess(cmd, 0, url, "")

        for target, value in (
            ("leanhep.tasks.list_topic_dirs", topic_dirs),
            ("leanhep.verify.list_topic_dirs", topic_dirs),
            ("leanhep.tasks.resolve_topic_dir", resolve),
            ("leanhep.admin.resolve_topic_dir", resolve),
            ("leanhep.harvest.resolve_topic_dir", resolve),
            ("leanhep.tasks.load_session", lambda: SESSION),
            ("leanhep.tasks.require_session", lambda: SESSION),
            ("leanhep.admin.subprocess.run", fake_run),
        ):
            self._patch(target, value)
        for module in ("tasks", "admin", "verify", "harvest"):
            self._patch(f"leanhep.{module}.REPO_ROOT", self.root)
        self._patch("leanhep.tasks.CONTRIBUTIONS_DIR", contributions)
        self._patch("leanhep.tasks.ACTIVE_TASK_FILE", self.root / "active_task.json")

    def _patch(self, target: str, value: object) -> None:
        p = patch(target, value)
        p.start()
        self.addCleanup(p.stop)

    def _task(self, tid: str, deps: list[str] | None = None, topic: Path | None = None, **extra: object) -> dict:
        tdir = topic or self.topic
        spec = {"id": tid, "topic": tdir.name, "title": tid, "track": "extension", "budget_tier": "micro",
                "status": "open", "github_issue": None, "depends_on": deps or [], "target_files": [], **extra}
        dump_yaml(spec, tdir / "tasks" / f"{tid}.yaml")
        return spec

    def _review(self, tid: str, verdict: str, topic: Path | None = None) -> None:
        dump_yaml({"id": f"R{tid[1:]}", "reviewed_task_id": tid, "verdict": verdict, "created_at": "2026-01-01"},
                  (topic or self.topic) / "reviews" / f"R{tid[1:]}.yaml")

    def _status(self, spec: dict) -> str:
        return tasks.effective_task_status(self.topic, spec)[0]

    def _issue(self, tid: str) -> int | None:
        return load_yaml(self.topic / "tasks" / f"{tid}.yaml")["github_issue"]

    def test_opens_only_after_every_dependency_is_certified(self) -> None:
        self._task("T901-01")
        self._task("T902-01", topic=self.other)
        self._review("T902-01", "certified", topic=self.other)
        child = self._task("T901-02", ["T901-01", "T902-01"])
        status, meta = tasks.effective_task_status(self.topic, child)
        self.assertEqual((status, meta["unmet_dependencies"]), ("blocked", ["T901-01"]))

        self._review("T901-01", "fault_found")
        self.assertEqual(self._status(child), "blocked")
        self._review("T901-01", "certified")
        self.assertEqual(self._status(child), "open")

    def test_unknown_dependency_and_cycle_stay_blocked(self) -> None:
        a = self._task("T901-01", ["T901-02"])
        self._task("T901-02", ["T901-01"])
        self.assertEqual(self._status(a), "blocked")
        self.assertEqual(self._status(self._task("T901-03", ["T901-99"])), "blocked")

    def test_checkpointed_task_is_not_blocked(self) -> None:
        self._task("T901-01")
        child = self._task("T901-02", ["T901-01"])
        dump_yaml({"summary": "partial"}, self.topic / "checkpoints" / "T901-02" / "c1.yaml")
        self.assertEqual(self._status(child), "checkpointed")
        self.assertEqual(tasks.claim_task("T901-02", post_github_comment=False)["task_id"], "T901-02")

    def test_listing_and_claiming(self) -> None:
        self._task("T901-01")
        self._task("T901-02", ["T901-01"])
        self.assertEqual([r["id"] for r in tasks.list_tasks("901")], ["T901-01"])
        blocked = tasks.list_tasks("901", status_filter="blocked")
        self.assertEqual([(r["id"], r["unmet_dependencies"]) for r in blocked], [("T901-02", ["T901-01"])])
        with self.assertRaisesRegex(RuntimeError, "blocked: it depends on T901-01"):
            tasks.claim_task("T901-02", post_github_comment=False)

        self._review("T901-01", "certified")
        self.assertEqual(tasks.claim_task("T901-02", post_github_comment=False)["task_id"], "T901-02")

    def test_github_lease_does_not_bypass_dependencies(self) -> None:
        self._task("T901-01")
        self._task("T901-02", ["T901-01"], github_issue=7)
        lease = {"issue_closed": False, "active_claimant": "alice"}
        with patch("leanhep.tasks.query_github_issue_lease", return_value=lease):
            with self.assertRaisesRegex(RuntimeError, "blocked"):
                tasks.claim_task("T901-02")

    def test_sync_skips_blocked_tasks(self) -> None:
        self._task("T901-01")
        self._task("T901-02", ["T901-01"])
        rows = {r["task_id"]: r for r in admin.sync_topic_issues_to_github("901")}
        self.assertEqual(rows["T901-01"]["action"], "created")
        self.assertEqual((rows["T901-02"]["action"], rows["T901-02"]["waits_for"]), ("blocked", ["T901-01"]))
        self.assertIsNone(self._issue("T901-02"))

    def test_harvest_opens_issue_when_last_dependency_is_completed(self) -> None:
        self._task("T901-01", github_issue=5)
        self._task("T901-02", ["T901-01"])
        harvest.harvest_topic_sorrys("901", sync_issues=True)
        self.assertEqual(self.gh_calls, [])

        dump_yaml({**load_yaml(self.topic / "tasks" / "T901-01.yaml"), "status": "completed"},
                  self.topic / "tasks" / "T901-01.yaml")
        self._review("T901-01", "certified")
        harvest.harvest_topic_sorrys("901", sync_issues=True)
        self.assertIsNotNone(self._issue("T901-02"))
        count = len(self.gh_calls)
        harvest.harvest_topic_sorrys("901", sync_issues=True)
        self.assertEqual(len(self.gh_calls), count)

    def test_schema_check_rejects_unknown_ids_and_cycles(self) -> None:
        self._task("T901-01")
        self._task("T901-02", ["T901-01"])
        self.assertEqual(verify.verify_task_schemas(), (True, []))
        self._task("T901-03", ["T901-99"])
        self._task("T901-04", ["T901-05"])
        self._task("T901-05", ["T901-04"])
        ok, errors = verify.verify_task_schemas()
        self.assertFalse(ok)
        self.assertEqual(len(errors), 2)
        self.assertIn("unknown task 'T901-99'", errors[0])
        self.assertIn("T901-04, T901-05", errors[1])


if __name__ == "__main__":
    unittest.main()
