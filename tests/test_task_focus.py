"""Tests for the one-question-per-task limit and the Lean file size warning."""

from __future__ import annotations

import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))

from leanhep import admin, focus, verify  # noqa: E402
from leanhep.datafmt import dump_yaml, load_yaml  # noqa: E402

THREE = "Take SU(2) fields. (1) Compute a. (2) Compute b. (3) Compute c."


class TaskFocusTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.topic = self.root / "topics" / "901-demo"
        (self.topic / "tasks").mkdir(parents=True)
        for target, value in (
            ("leanhep.admin.resolve_topic_dir", lambda _: self.topic),
            ("leanhep.focus.REPO_ROOT", self.root),
            ("leanhep.verify.REPO_ROOT", self.root),
        ):
            patcher = patch(target, value)
            patcher.start()
            self.addCleanup(patcher.stop)

    def add(self, **extra: str) -> Path:
        return admin.add_task_spec("901", "T901-01", "t", "extension", [], THREE, **extra)

    def test_counts_list_markers_not_math(self) -> None:
        self.assertEqual(focus.count_numbered_items(THREE), 3)
        self.assertEqual(focus.count_numbered_items("SU(2) and U(1) at f(3) "), 0)
        self.assertEqual(focus.count_numbered_items("Equation (7) holds."), 0)

    def test_add_task_rejects_multipart(self) -> None:
        with self.assertRaisesRegex(ValueError, "3 numbered items"):
            self.add()
        self.assertEqual(list((self.topic / "tasks").iterdir()), [])

    def test_add_task_records_reason(self) -> None:
        path = self.add(multipart_reason="one chain")
        self.assertEqual(load_yaml(path)["multipart_reason"], "one chain")

    def test_verify_checks_only_given_task_files(self) -> None:
        rel = "topics/901-demo/tasks/T901-02.yaml"
        dump_yaml({"id": "T901-02", "track": "extension", "instructions": THREE}, self.root / rel)
        self.assertEqual(len(verify.verify_new_task_focus([rel])), 1)
        self.assertEqual(verify.verify_new_task_focus([]), [])

    def test_size_warning(self) -> None:
        (self.root / "Big.lean").write_text("-- x\n" * 1501, encoding="utf-8")
        (self.root / "Small.lean").write_text("-- x\n", encoding="utf-8")
        warnings = focus.lean_size_warnings(["Big.lean", "Small.lean", "Missing.lean"])
        self.assertEqual(len(warnings), 1)
        self.assertIn("Big.lean", warnings[0])


if __name__ == "__main__":
    unittest.main()
