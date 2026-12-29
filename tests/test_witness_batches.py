"""PR witness checks must fail closed even when modules share an environment."""
import hashlib
import shutil
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

from leanhep import verify
from leanhep.datafmt import dump_yaml


class WitnessBatches(unittest.TestCase):
    def test_only_topic_diffs_can_batch(self):
        normal = {"LeanHEP/Topics/A/Proof.lean", "contributions/month/entry.json",
                  "topics/002-b/lean/LeanHEP/Topics/B/W.lean", "topics/002-b/reviews/R002-01.yaml"}
        self.assertTrue(verify._topic_only_diff(normal))
        self.assertFalse(verify._topic_only_diff(set()))
        for shared in ("LeanHEP/Common/Base.lean", "lean-toolchain", "lakefile.toml", "unknown",
                       "topics/002-b/lean/lake-manifest.json", "tools/leanhep/verify.py"):
            self.assertFalse(verify._topic_only_diff(normal | {shared}))

    def test_changed_review_and_source_are_individual(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(verify, "REPO_ROOT", Path(tmp)):
            root = Path(tmp)
            topic = root / "topics/001-test"
            (topic / "reviews").mkdir(parents=True)
            dump_yaml({"lean_root": "LeanHEP/Topics/Test"}, topic / "topic.yaml")
            files = [f"LeanHEP/Topics/Test/Audits/W{i}.lean" for i in range(4)]
            for i, path in enumerate(files):
                (root / path).parent.mkdir(parents=True, exist_ok=True)
                (root / path).touch()
                dump_yaml({
                    "review_task_id": f"R001-0{i}", "reviewed_task_id": f"T001-0{i}",
                    "reviewed_track": "proof", "verdict": "certified", "witness_file": path,
                    "blind_backtranslation": "test", "stage1_sha256": hashlib.sha256(b"test").hexdigest(),
                    "reviewer": {"github": "alice", "model": "fixture", "reasoning_effort": "high"},
                    "edge_cases_tested": "test", "summary": "test",
                }, topic / f"reviews/R001-0{i}.yaml")
            with (
                patch.object(verify, "collect_task_authors", return_value=set()),
                patch.object(verify, "collect_task_models", return_value=set()),
                patch.object(verify, "find_task", side_effect=KeyError),
                patch.object(verify, "compile_lean_files", return_value=(True, "")) as build,
                patch("leanhep.harvest.parse_lean_declarations",
                      return_value=[{"kind": "lemma", "full_name": "A.test"}]),
                patch.object(verify, "_audit_witnesses", return_value=[]) as audit,
            ):
                changed = [files[0], "topics/001-test/reviews/R001-01.yaml"]
                self.assertEqual(verify.verify_review_records(changed, topic_dir=topic), (True, []))
                build.assert_called_once_with(files)
                self.assertEqual(audit.call_args.args[1], set(files[:2]))
                for paths in (None, changed + ["tools/leanhep/verify.py"]):
                    verify.verify_review_records(paths, topic_dir=topic)
                    self.assertEqual(audit.call_args.args[1], set(files))

    def test_strict_transcript(self):
        probes = {"LeanHEP/A.lean": ["A.first"], "LeanHEP/B.lean": ["B.second"]}
        first = "'A.first' depends on axioms: [Classical.choice, propext, Quot.sound]"
        second = "'B.second' does not depend on any axioms"
        with patch.object(verify.subprocess, "run") as process:
            proc = process.return_value
            proc.returncode = 0
            proc.stderr = ""
            proc.stdout = first + "\n" + second + "\n"
            self.assertTrue(verify._batch_axioms_ok(Path("."), probes))
            proc.stdout = proc.stdout.replace(", ", ",\n ")
            self.assertTrue(verify._batch_axioms_ok(Path("."), probes))
            for bad in [first, second, first + "\n" + first, second + "\n" + first,
                        first.replace("propext", "sorryAx") + "\n" + second,
                        first.replace("propext", "Custom.ax") + "\n" + second,
                        first.replace("A.first", "Other.A.first") + "\n" + second,
                        first + "\n" + second + "\n" + second]:
                proc.stdout = bad
                self.assertFalse(verify._batch_axioms_ok(Path("."), probes), bad)
            proc.stdout = first + "\n" + second
            proc.returncode = 1
            self.assertFalse(verify._batch_axioms_ok(Path("."), probes))

    def test_isolation_and_fallback(self):
        root = {"LeanHEP/A.lean": ["A.first"], "LeanHEP/B.lean": ["B.second"]}
        nested = {"topics/002-b/lean/" + path: decls for path, decls in root.items()}
        changed = "LeanHEP/New.lean"
        probes = {**root, **nested, changed: ["New.claim"]}
        with (
            patch.object(verify, "_batch_axioms_ok", side_effect=[True, False]) as batch,
            patch.object(verify, "check_lean_axioms", return_value=(False, {}, ["failure"])) as single,
        ):
            self.assertEqual(verify._audit_witnesses(probes, {changed}), ["failure"] * 3)
            self.assertEqual([c.args for c in batch.call_args_list],
                             [(Path("."), root), (Path("topics/002-b/lean"), nested)])
            self.assertEqual([c.args[0] for c in single.call_args_list], [*nested, changed])
            self.assertTrue(all(c.kwargs["forbid_sorry"] for c in single.call_args_list))

    @unittest.skipUnless(shutil.which("lake"), "requires Lean")
    def test_real_imported_sorry_and_wrong_owner(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(verify, "REPO_ROOT", Path(tmp)):
            root = Path(tmp)
            shutil.copyfile(ROOT / "lean-toolchain", root / "lean-toolchain")
            (root / "lakefile.toml").write_text('name = "testpkg"\n[[lean_lib]]\nname = "LeanHEP"\n')
            (root / "LeanHEP").mkdir()
            helper = root / "LeanHEP/Helper.lean"
            helper.write_text("theorem Helper.result : True := trivial\n")
            (root / "LeanHEP/A.lean").write_text(
                "import LeanHEP.Helper\ntheorem A.first : True := Helper.result\n")
            (root / "LeanHEP/B.lean").write_text("theorem B.second : True := trivial\n")
            probes = {"LeanHEP/A.lean": ["A.first"], "LeanHEP/B.lean": ["B.second"]}

            def build():
                ok, out = verify.compile_lean_files(list(probes))
                self.assertTrue(ok, out)

            build()
            self.assertTrue(verify._batch_axioms_ok(Path("."), probes))
            swapped = dict(zip(probes, reversed(list(probes.values()))))
            self.assertFalse(verify._batch_axioms_ok(Path("."), swapped))
            for source, expected in [
                ("theorem Helper.result : True := by sorry\n", "sorryAx"),
                ("axiom Helper.result : True\n", "Helper.result"),
            ]:
                helper.write_text(source)
                build()
                self.assertFalse(verify._batch_axioms_ok(Path("."), probes))
                self.assertIn(expected, str(verify._audit_witnesses(probes, set())))
