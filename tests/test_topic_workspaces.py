"""Two independent Lake packages, exercised without downloading any dependencies."""
import json
import shutil
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

from leanhep import latex, verify, workspaces
from leanhep.datafmt import dump_yaml


class TopicWorkspaceTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.a = self.root / "topics/001-a"
        self.b = self.root / "topics/002-b"
        self.nested = self.b / "lean"
        self.dirs = [self.a, self.b]
        for module, key, value in [
            (workspaces, "REPO_ROOT", self.root),
            (verify, "REPO_ROOT", self.root),
            (verify, "CONTRIBUTIONS_DIR", self.root / "contributions"),
            (latex, "TOPICS_DIR", self.root / "topics"),
        ]:
            override = patch.object(module, key, value)
            override.start()
            self.addCleanup(override.stop)
        for directory, lean_root in [(self.a, "LeanHEP/Topics/A"), (self.b, "topics/002-b/lean/LeanHEP/Topics/B")]:
            directory.mkdir(parents=True)
            dump_yaml({"lean_root": lean_root}, directory / "topic.yaml")
        (self.root / "LeanHEP/Common").mkdir(parents=True)
        (self.root / "LeanHEP/Common/Base.lean").write_text("def baseNumber : Nat := 7\n")
        (self.root / "LeanHEP.lean").write_text("import LeanHEP.Common.Base\n")
        (self.root / "lakefile.toml").write_text('name = "testpkg"\ndefaultTargets = ["LeanHEP"]\n[[lean_lib]]\nname = "LeanHEP"\n')
        (self.root / "lake-manifest.json").write_text('{"version":"1.1.0","packages":[],"name":"testpkg"}')
        shutil.copyfile(ROOT / "lean-toolchain", self.root / "lean-toolchain")
        workspaces.scaffold_package(self.b)

    def test_matrix_selection(self):
        def plan(*paths):
            return workspaces.affected_topics(self.dirs, list(paths))

        self.assertEqual(plan("LeanHEP/Topics/A.lean", "topics/001-a/tasks/T001-01.yaml"), [self.a])
        self.assertEqual(plan("lean-toolchain", "lake-manifest.json"), [self.a])
        self.assertEqual(plan("topics/002-b/lean/lean-toolchain"), [self.b])
        record = self.root / "contributions/month/entry.json"
        record.parent.mkdir(parents=True)
        record.write_text(json.dumps({"topic": self.b.name}))
        self.assertEqual(plan("contributions/month/entry.json", "topics/002-b/lean/lakefile.toml"), [self.b])
        self.assertEqual(plan("LeanHEP/Topics/A/Old.lean", "topics/002-b/lean/LeanHEP/New.lean"), self.dirs)
        for shared in ("LeanHEP/Common/Base.lean", "tools/leanhep/verify.py", "topics/003-deleted/topic.yaml"):
            self.assertEqual(plan(shared), self.dirs)
        self.assertEqual(plan(), self.dirs)
        with patch.object(verify, "get_changed_files", return_value=["topics/002-b/lean/LeanHEP/New.lean"]):
            self.assertEqual(workspaces.ci_matrix("main"), {
                "include": [{"topic": "002-b", "workspace": "topics/002-b/lean"}]
            })
        with self.assertRaises(ValueError):
            workspaces.check_targets(self.b, ["LeanHEP/Topics/A/X.lean"])
        with self.assertRaises(ValueError):
            workspaces.check_targets(self.a, ["topics/002-b/lean/LeanHEP/X.lean"])

    def test_generated_files_select_nothing(self):
        bot = ["SCOREBOARD.md", "scoreboard/summary.json", "topics/001-a/REPORT.md", "topics/001-a/reports/T001-01.md"]
        self.assertEqual(
            workspaces.affected_topics(self.dirs, [*bot, "topics/002-b/tasks/T002-01.yaml"]), [self.b]
        )

    def test_dependent_topics_are_added(self):
        for directory, name, deps in [(self.a, "T001-01", []), (self.b, "T002-01", ["T001-01"])]:
            (directory / "tasks").mkdir()
            dump_yaml({"id": name, "depends_on": deps}, directory / "tasks" / f"{name}.yaml")
        self.assertEqual(workspaces.with_dependents(self.dirs, [self.a]), self.dirs)
        self.assertEqual(workspaces.with_dependents(self.dirs, [self.b]), [self.b])

    def test_mixed_review_batch(self):
        files = ["LeanHEP/Topics/A/W.lean", "topics/002-b/lean/LeanHEP/Topics/B/W.lean"]
        with patch.object(verify.subprocess, "run") as run:
            run.return_value.returncode = 0
            run.return_value.stdout = run.return_value.stderr = ""
            self.assertEqual(verify.compile_lean_files(files), (True, ""))
        self.assertEqual([(c.kwargs["cwd"], c.args[0][-1]) for c in run.call_args_list], [
            (self.root, "LeanHEP.Topics.A.W"),
            (self.nested, "LeanHEP.Topics.B.W"),
        ])

    def test_foreign_submission_and_invalid_topic(self):
        record = self.root / "contributions/submission.json"
        record.parent.mkdir()
        rel = record.relative_to(self.root).as_posix()
        task = {"id": "T002-01", "title": "test", "track": "proof", "status": "open",
                "target_files": ["topics/002-b/lean/LeanHEP/Proof.lean"]}
        (self.b / "tasks").mkdir()
        dump_yaml(task, self.b / "tasks/T002-01.yaml")
        (self.nested / "LeanHEP/Proof.lean").write_text("theorem witness : True := trivial\n")
        with (
            patch.object(verify, "get_changed_files", return_value=[rel]),
            patch.object(verify, "get_added_files", return_value=[]),
            patch.object(verify, "compile_lean_files", return_value=(True, "")),
            patch.object(verify, "check_lean_axioms") as audit,
        ):
            for topic in (self.b.name, "999-unknown"):
                record.write_text(json.dumps({
                    "id": "entry", "task_id": "T002-01", "track": "proof", "status": "complete",
                    "topic": topic, "created_at": "2026-01-01",
                    "signature": {"github": "alice", "model": "test", "reasoning_effort": "high"},
                }))
                ok, errors = verify.run_full_verification(topic="001", base_ref="main")
                self.assertEqual(ok, topic == self.b.name, errors)
            audit.assert_not_called()

    @unittest.skipUnless(shutil.which("lake"), "requires Lean")
    def test_failure_isolation_and_kernel(self):
        source = self.nested / "LeanHEP/Topics/B/Test.lean"
        source.parent.mkdir(parents=True)
        rel = source.relative_to(self.root).as_posix()
        source.write_text("import LeanHEP.Common.Base\ntheorem isolated : baseNumber = 7 := rfl\n")
        (self.b / "tasks").mkdir()
        dump_yaml({"id": "T002-01", "title": "test", "track": "proof", "status": "open",
                   "target_files": [rel], "target_declarations": ["isolated"]}, self.b / "tasks/T002-01.yaml")
        (self.root / "LeanHEP.lean").write_text("import BrokenRoot\n")
        self.assertEqual(verify.run_full_verification(task_id="T002-01", forbid_sorry_on_task=True), (True, []))
        self.assertTrue((self.nested / ".lake/build/lib/lean/LeanHEP/Topics/B/Test.olean").is_file())
        self.assertFalse((self.root / ".lake").exists())
        self.assertEqual(verify.run_full_verification(topic="002"), (True, []))
        (self.root / "LeanHEP.lean").write_text("import LeanHEP.Common.Base\n")
        source.write_text("import BrokenNested\n")
        self.assertEqual(verify.run_full_verification(topic="001"), (True, []))
        ok, errors = verify.run_full_verification()
        self.assertFalse(ok)
        self.assertIn("BrokenNested", str(errors))
        (self.b / "reviews").mkdir()
        dump_yaml({"witness_file": rel}, self.b / "reviews/R002-01.yaml")
        self.assertEqual(verify.run_full_verification(topic="001"), (True, []))
