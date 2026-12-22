"""Tests for the admin-approved, single-review `review_exception` block."""

from __future__ import annotations

import json
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))

from leanhep import review, tasks, verify  # noqa: E402
from leanhep.datafmt import dump_yaml  # noqa: E402

VALID = {"reviewer": "bob", "approved_by": "alice", "reason": "No eligible reviewer is left."}


class ReviewExceptionTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        self.tdir = root / "topics" / "001-demo"
        (self.tdir / "tasks").mkdir(parents=True)
        self.contrib = root / "contributions"
        self.contrib.mkdir()
        for tid, gh, extra in (
            ("T001-01", "alice", {}),
            ("F001-01", "bob", {"fixes_task": "T001-01"}),
            ("F-F001-01", "carol", {"fixes_task": "F001-01"}),
        ):
            dump_yaml({"id": tid, **extra}, self.tdir / "tasks" / f"{tid}.yaml")
            rec = {"task_id": tid, "signature": {"github": gh, "model": f"model-{gh}"}}
            (self.contrib / f"{tid}.json").write_text(json.dumps(rec))
        for p in (
            patch.object(tasks, "CONTRIBUTIONS_DIR", self.contrib),
            patch.object(tasks, "load_task_checkpoints", return_value=[]),
            patch.object(tasks, "is_admin", side_effect=lambda h: h.lower() in {"alice", "bob", "carol"}),
        ):
            p.start()
            self.addCleanup(p.stop)

    def _spec(self, exc: dict | None, rid: str = "R-F-F001-01") -> dict:
        spec = {
            "id": rid,
            "track": "review",
            "reviews_task": "F-F001-01",
            "excluded_reviewers": ["alice", "bob", "carol"],
        }
        if exc is not None:
            spec["review_exception"] = exc
        dump_yaml(spec, self.tdir / "tasks" / f"{rid}.yaml")
        return spec

    def _handle(self, exc: dict | None) -> str | None:
        self._spec(exc)
        return tasks.review_exception_handle(self.tdir, "R-F-F001-01", "F-F001-01")

    def test_only_valid_blocks_count(self) -> None:
        self.assertEqual(self._handle(VALID), "bob")
        self.assertIsNone(self._handle(None))
        for bad in (
            {"reason": ""},
            {"approved_by": "bob"},
            {"approved_by": "mallory"},
            {"reviewer": "carol"},
        ):
            with self.subTest(bad=bad):
                self.assertIsNone(self._handle({**VALID, **bad}))

    def test_scope_is_one_review(self) -> None:
        self._spec(VALID)
        self._spec(None, "R-F-F001-01b")
        self.assertIsNone(tasks.review_exception_handle(self.tdir, "R-F-F001-01b", "F-F001-01"))
        self.assertIsNone(tasks.review_exception_handle(self.tdir, "R-F-F001-01", "F001-01"))
        self.assertEqual(tasks.collect_task_authors(self.tdir, "F-F001-01"), {"alice", "bob", "carol"})

    def test_enforcement_admits_only_the_named_reviewer_and_new_models(self) -> None:
        spec = self._spec(VALID)

        def enforce(gh: str, model: str):
            with patch.object(review, "load_session", return_value={"github": gh, "model": model}):
                return review._enforce_dual_independence(self.tdir, spec, "F-F001-01")

        self.assertEqual(enforce("bob", "model-new")[0], {"alice", "carol"})
        for gh, model in (("alice", "model-new"), ("carol", "model-new"), ("bob", "model-alice")):
            with self.subTest(gh=gh, model=model), self.assertRaises(RuntimeError):
                enforce(gh, model)

    def test_ci_record_check_honours_the_exception(self) -> None:
        (self.tdir / "reviews").mkdir()

        def violations(gh: str, model: str, exc: dict | None) -> list[str]:
            self._spec(exc)
            rec = {
                "review_task_id": "R-F-F001-01",
                "reviewed_task_id": "F-F001-01",
                "reviewer": {"github": gh, "model": model, "reasoning_effort": "high"},
            }
            dump_yaml(rec, self.tdir / "reviews" / "R-F-F001-01.yaml")
            with (
                patch.object(verify, "list_topic_dirs", return_value=[self.tdir]),
                patch.object(verify, "REPO_ROOT", self.tdir.parents[1]),
            ):
                return [e for e in verify.verify_review_records()[1] if "violation" in e]

        self.assertEqual(violations("bob", "model-new", VALID), [])
        self.assertEqual(len(violations("bob", "model-new", None)), 1)
        self.assertEqual(len(violations("bob", "model-alice", VALID)), 1)
        self.assertEqual(len(violations("carol", "model-new", VALID)), 1)


if __name__ == "__main__":
    unittest.main()
