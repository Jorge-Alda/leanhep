"""End-to-end architecture tests for LeanHEP (topic-agnostic platform verification)."""

from __future__ import annotations

import shutil
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO_ROOT / "tools"))

from leanhep.admin import add_task_spec, render_codeowners_content, scaffold_topic  # noqa: E402
from leanhep.checkpoint import create_checkpoint, submit_completed_task  # noqa: E402
from leanhep.constants import ACTIVE_TASK_FILE, CONTRIBUTIONS_DIR, LEAN_DIR, SESSION_FILE, TOPICS_DIR  # noqa: E402
from leanhep import datafmt  # noqa: E402
from leanhep.datafmt import _fallback_yaml_dump, _fallback_yaml_load, load_yaml  # noqa: E402
from leanhep.harvest import harvest_topic_sorrys, parse_lean_declarations  # noqa: E402
from leanhep.latex import list_topic_dirs, verify_topic_literature  # noqa: E402
from leanhep.report import generate_topic_report  # noqa: E402
from leanhep.scoreboard import build_scoreboard  # noqa: E402
from leanhep.session import is_admin, save_session  # noqa: E402
from leanhep.tasks import claim_task, resume_task  # noqa: E402
from leanhep.verify import check_lean_axioms, parse_print_axioms_output, verify_admin_guardrails  # noqa: E402


class LeanHEPArchitectureTests(unittest.TestCase):
    def tearDown(self) -> None:
        # Clean up any temporary smoke-test topic/artifacts if created
        shutil.rmtree(TOPICS_DIR / "999-arch-smoke-test", ignore_errors=True)
        shutil.rmtree(LEAN_DIR / "Topics" / "ArchSmokeTest", ignore_errors=True)
        for p in CONTRIBUTIONS_DIR.rglob("*_T999-*.json"):
            p.unlink(missing_ok=True)
        for sub in list(CONTRIBUTIONS_DIR.glob("*")):
            if sub.is_dir() and not any(sub.iterdir()):
                sub.rmdir()
        ACTIVE_TASK_FILE.unlink(missing_ok=True)
        SESSION_FILE.unlink(missing_ok=True)

    def test_stdlib_yaml_fallback_roundtrip(self) -> None:
        sample = {
            "id": "Paper:2026abc#EQ-01",
            "kind": "equation",
            "line_start": 42,
            "verified": True,
            "latex_verbatim": "\\begin{equation}\n  E = m c^2\n\\end{equation}\n",
            "assumptions": ["Paper:2026abc#ASSUMP-01", "Paper:2026abc#ASSUMP-02"],
            "extracted_by": {
                "github": "alice",
                "model": "gemini-4-carbon",
                "reasoning_effort": "medium",
            },
        }
        dumped = _fallback_yaml_dump(sample)
        reloaded = _fallback_yaml_load(dumped)
        self.assertEqual(reloaded["id"], sample["id"])
        self.assertEqual(reloaded["line_start"], 42)
        self.assertIs(reloaded["verified"], True)
        self.assertEqual(reloaded["assumptions"], sample["assumptions"])
        self.assertEqual(reloaded["extracted_by"]["model"], "gemini-4-carbon")
        self.assertIn("E = m c^2", reloaded["latex_verbatim"])

    def test_bare_python_no_pyyaml_ci_verification(self) -> None:
        """Simulate a bare GitHub Actions Python runner (`_pyyaml = None`) across all committed YAML files."""
        saved_pyyaml = datafmt._pyyaml
        try:
            all_yaml = sorted((REPO_ROOT / "config").rglob("*.yaml")) + sorted(TOPICS_DIR.rglob("*.yaml"))
            for ypath in all_yaml:
                txt = ypath.read_text(encoding="utf-8")
                fb = _fallback_yaml_load(txt)
                self.assertIsNotNone(fb, msg=f"Fallback YAML returned None for {ypath}")
                if saved_pyyaml is not None:
                    self.assertEqual(
                        saved_pyyaml.safe_load(txt),
                        fb,
                        msg=f"PyYAML vs stdlib fallback mismatch in {ypath}",
                    )

            datafmt._pyyaml = None
            for tdir in list_topic_dirs():
                ok, errs = verify_topic_literature(tdir.name, require_source=False)
                self.assertTrue(ok, msg=f"Bare-Python lit verify failed on {tdir.name}: {errs}")
        finally:
            datafmt._pyyaml = saved_pyyaml

    def test_admin_guardrails_and_codeowners(self) -> None:
        self.assertTrue(is_admin("Jorge-Alda"))
        self.assertTrue(is_admin("@jorge-alda"))
        self.assertFalse(is_admin("random-contributor"))

        protected_edits = [
            "topics/001-strong-cp/topic.yaml",
            "topics/001-strong-cp/tasks/T001-01.yaml",
            "config/admins.yaml",
            ".github/workflows/verify-pr.yml",
            "leanhep-cli",
        ]
        ok_user, errs_user = verify_admin_guardrails(protected_edits, actor="random-contributor")
        self.assertFalse(ok_user)
        self.assertGreaterEqual(len(errs_user), 5)

        ok_admin, errs_admin = verify_admin_guardrails(protected_edits, actor="Jorge-Alda")
        self.assertTrue(ok_admin)
        self.assertEqual(errs_admin, [])

        # Regular contributor editing allowed paths passes
        allowed_edits = [
            "topics/001-strong-cp/literature/Ai_2022htq/claims.yaml",
            "LeanHEP/Topics/StrongCP/Proofs/T001_04.lean",
            "contributions/2026-12/sample.json",
        ]
        ok_contrib, errs_contrib = verify_admin_guardrails(allowed_edits, actor="random-contributor")
        self.assertTrue(ok_contrib, msg=str(errs_contrib))

        co = render_codeowners_content(["Jorge-Alda", "Future-Admin"])
        self.assertIn("@Jorge-Alda @Future-Admin", co)

    def test_kernel_axiom_verification_on_common_regime(self) -> None:
        ok, ax_map, errs = check_lean_axioms(
            "LeanHEP/Common/Regime.lean",
            ["LeanHEP.limitsDisagree_not_commute_same"],
            forbid_sorry=True,
        )
        self.assertTrue(ok, msg=str(errs))
        self.assertIn("LeanHEP.limitsDisagree_not_commute_same", ax_map)
        self.assertNotIn("sorryAx", ax_map["LeanHEP.limitsDisagree_not_commute_same"])

        # Also test multi-line wrapped `#print axioms` output for long declaration names
        wrapped_sample = (
            "'LeanHEP.Topics.StrongCP.fixed_cutoff_infinite_volume_theta_independent' depends on axioms: [propext,\n"
            " Classical.choice,\n"
            " Quot.sound]\n"
            "'LeanHEP.Topics.StrongCP.pure_rfl'\n"
            "  does not depend on any axioms\n"
        )
        parsed_map, seen = parse_print_axioms_output(wrapped_sample)
        self.assertEqual(
            parsed_map["LeanHEP.Topics.StrongCP.fixed_cutoff_infinite_volume_theta_independent"],
            ["propext", "Classical.choice", "Quot.sound"],
        )
        self.assertEqual(parsed_map["LeanHEP.Topics.StrongCP.pure_rfl"], [])
        self.assertIn("LeanHEP.Topics.StrongCP.fixed_cutoff_infinite_volume_theta_independent", seen)

        # Live kernel check on long declaration using all 3 standard axioms (`Complex.exp` -> wrapped list!)
        ok_cp, cp_map, cp_errs = check_lean_axioms(
            "LeanHEP/Topics/StrongCP/Defs/CanonicalParity.lean",
            ["LeanHEP.Topics.StrongCP.hiddenParityOp_sq"],
            forbid_sorry=True,
        )
        self.assertTrue(ok_cp, msg=str(cp_errs))
        self.assertEqual(
            set(cp_map["LeanHEP.Topics.StrongCP.hiddenParityOp_sq"]),
            {"propext", "Classical.choice", "Quot.sound"},
        )

    def test_end_to_end_checkpoint_resume_submit_report_and_scoreboard(self) -> None:
        save_session(
            github="alice-hep",
            model="claude-sonnet-4-5",
            reasoning_effort="high",
            budget_tier="micro",
        )
        scaffold_topic(
            topic_id="999-arch-smoke-test",
            title="Architecture Smoke Test Topic",
            description="Synthetic test topic removed during tearDown.",
            lean_namespace="ArchSmokeTest",
        )
        target_lean = "LeanHEP/Topics/ArchSmokeTest/Proofs/T999_01.lean"
        add_task_spec(
            topic_query="999",
            task_id="T999-01",
            title="Prove sample commutativity lemma",
            track="proof",
            target_files=[target_lean],
            target_declarations=["LeanHEP.Topics.ArchSmokeTest.add_comm_smoke"],
            instructions="Prove add_comm_smoke without sorry.",
        )

        # 1. Claim task locally
        claim = claim_task("T999-01", post_github_comment=False)
        self.assertEqual(claim["task_id"], "T999-01")

        # 2. Write partial compilable Lean code with a helper `sorry` and save a checkpoint
        lean_path = REPO_ROOT / target_lean
        lean_path.write_text(
            "import LeanHEP.Common.Provenance\n\n"
            "namespace LeanHEP.Topics.ArchSmokeTest\n\n"
            "lemma helper_step (a b : Nat) : a + b = b + a := by\n  sorry\n\n"
            "theorem add_comm_smoke (a b : Nat) : a + b = b + a := helper_step a b\n\n"
            "end LeanHEP.Topics.ArchSmokeTest\n",
            encoding="utf-8",
        )

        # Submitting while `sorry` remains must fail for a `proof` task!
        with self.assertRaises(RuntimeError):
            submit_completed_task("T999-01", summary="Premature submit with sorry")

        # Saving a checkpoint must succeed!
        ckpt = create_checkpoint(
            "T999-01",
            summary="Factored target into helper_step",
            failed_approaches=["rfl alone fails because Nat.add is defined by recursion on second arg"],
            open_pr=False,
        )
        self.assertTrue((REPO_ROOT / ckpt["checkpoint_file"]).is_file())

        # 3. Second contributor with a different model resumes from the checkpoint
        save_session(
            github="bob-pheno",
            model="gemini-4-carbon",
            reasoning_effort="medium",
            budget_tier="standard",
        )
        resumed = resume_task("T999-01")
        self.assertEqual(resumed["checkpoint_count"], 1)
        self.assertEqual(len(resumed["all_failed_approaches"]), 1)

        # 4. Eliminate `sorry` and run full verified submit
        lean_path.write_text(
            "import LeanHEP.Common.Provenance\n\n"
            "namespace LeanHEP.Topics.ArchSmokeTest\n\n"
            "theorem add_comm_smoke (a b : Nat) : a + b = b + a := Nat.add_comm a b\n\n"
            "end LeanHEP.Topics.ArchSmokeTest\n",
            encoding="utf-8",
        )
        sub = submit_completed_task("T999-01", summary="Completed sorry-free proof from checkpoint")
        self.assertEqual(sub["track"], "proof")

        # 5. Generate topic Markdown report and Scoreboard into temp files
        rep_path = generate_topic_report("999")
        self.assertTrue(rep_path.is_file())
        self.assertIn("T999-01", rep_path.read_text(encoding="utf-8"))

        with tempfile.TemporaryDirectory() as tmp:
            sb_md = Path(tmp) / "SCOREBOARD.md"
            sb_json = Path(tmp) / "summary.json"
            summary = build_scoreboard(output_md=sb_md, output_json=sb_json)
            self.assertEqual(summary["total_contributions"], 2)
            # alice-hep got 15 checkpoint pts; bob-pheno got 35 proof-from-checkpoint pts
            pts_by_user = {u["github"]: u["total_points"] for u in summary["users"]}
            self.assertEqual(pts_by_user["alice-hep"], 15)
            self.assertEqual(pts_by_user["bob-pheno"], 35)

    def test_automatic_sorry_harvesting_and_parallel_sublemmas(self) -> None:
        save_session(
            github="alice-hep",
            model="claude-sonnet-4-5",
            reasoning_effort="high",
            budget_tier="micro",
        )
        scaffold_topic(
            topic_id="999-arch-smoke-test",
            title="Architecture Smoke Test Topic",
            description="Synthetic test topic removed during tearDown.",
            lean_namespace="ArchSmokeTest",
        )
        stmt_lean = "LeanHEP/Topics/ArchSmokeTest/Claims/Statements.lean"
        add_task_spec(
            topic_query="999",
            task_id="T999-01",
            title="Formalize two sample statements",
            track="statement",
            target_files=[stmt_lean],
            instructions="Write two theorem statements with sorry.",
        )

        # Include a `sorry` mention inside a doc-comment on a proved def to verify comment stripping!
        stmt_path = REPO_ROOT / stmt_lean
        stmt_path.write_text(
            "import LeanHEP.Common.Provenance\n\n"
            "namespace LeanHEP.Topics.ArchSmokeTest\n\n"
            "/-- Docstring mentioning sorry must NOT count as an unproved sorry! -/\n"
            "def harmless_const : Nat := 42 -- inline sorry comment\n\n"
            "theorem claim_one (n : Nat) : n + 0 = n := by\n  sorry\n\n"
            "theorem claim_two (a b : Nat) : (a + b) + 0 = b + a := by\n  sorry\n\n"
            "end LeanHEP.Topics.ArchSmokeTest\n",
            encoding="utf-8",
        )

        parsed = parse_lean_declarations(stmt_lean)
        by_name = {d["short_name"]: d for d in parsed}
        self.assertFalse(by_name["harmless_const"]["has_direct_sorry"])
        self.assertTrue(by_name["claim_one"]["has_direct_sorry"])
        self.assertTrue(by_name["claim_two"]["has_direct_sorry"])

        # Complete the `statement` task -> harvest must spawn T999-02 and T999-03
        submit_completed_task("T999-01", summary="Formalized claim_one and claim_two statements")
        h1 = harvest_topic_sorrys("999")
        spawned_ids = [s["task_id"] for s in h1["spawned_from_statements"]]
        self.assertEqual(spawned_ids, ["T999-02", "T999-03"])

        # Idempotency check: immediate re-run spawns 0 duplicates
        h_idem = harvest_topic_sorrys("999")
        self.assertEqual(h_idem["spawned_from_statements"], [])

        # Anti-spam rule check on T999-02: checkpointing with only 1 helper sorry must NOT split!
        stmt_path.write_text(
            "import LeanHEP.Common.Provenance\n\n"
            "namespace LeanHEP.Topics.ArchSmokeTest\n\n"
            "lemma single_wrapper (n : Nat) : n + 0 = n := by\n  sorry\n\n"
            "theorem claim_one (n : Nat) : n + 0 = n := single_wrapper n\n\n"
            "theorem claim_two (a b : Nat) : (a + b) + 0 = b + a := by\n  sorry\n\n"
            "end LeanHEP.Topics.ArchSmokeTest\n",
            encoding="utf-8",
        )
        create_checkpoint("T999-02", summary="1-to-1 wrapper test")
        h_antispam = harvest_topic_sorrys("999")
        self.assertEqual(h_antispam["spawned_from_checkpoints"], [])

        # Genuine divide-and-conquer checkpoint on T999-03: split claim_two into 2 independent helper lemmas!
        stmt_path.write_text(
            "import LeanHEP.Common.Provenance\n\n"
            "namespace LeanHEP.Topics.ArchSmokeTest\n\n"
            "theorem claim_one (n : Nat) : n + 0 = n := Nat.add_zero n\n\n"
            "lemma helper_drop_zero (a b : Nat) : (a + b) + 0 = a + b := by\n  sorry\n\n"
            "lemma helper_swap (a b : Nat) : a + b = b + a := by\n  sorry\n\n"
            "theorem claim_two (a b : Nat) : (a + b) + 0 = b + a :=\n"
            "  (helper_drop_zero a b).trans (helper_swap a b)\n\n"
            "end LeanHEP.Topics.ArchSmokeTest\n",
            encoding="utf-8",
        )
        create_checkpoint("T999-03", summary="Factored claim_two into helper_drop_zero and helper_swap")
        h_split = harvest_topic_sorrys("999")
        child_ids = [c["task_id"] for c in h_split["spawned_from_checkpoints"]]
        self.assertEqual(child_ids, ["T999-03a", "T999-03b"])

        parent_spec = load_yaml(TOPICS_DIR / "999-arch-smoke-test" / "tasks" / "T999-03.yaml")
        self.assertEqual(parent_spec["status"], "decomposed")

        # Contributor B proves T999-03a (`helper_drop_zero`) while sibling `helper_swap` STILL has `sorry`!
        save_session(github="bob-pheno", model="gemini-4-carbon", reasoning_effort="medium")
        stmt_path.write_text(
            "import LeanHEP.Common.Provenance\n\n"
            "namespace LeanHEP.Topics.ArchSmokeTest\n\n"
            "theorem claim_one (n : Nat) : n + 0 = n := Nat.add_zero n\n\n"
            "lemma helper_drop_zero (a b : Nat) : (a + b) + 0 = a + b := Nat.add_zero (a + b)\n\n"
            "lemma helper_swap (a b : Nat) : a + b = b + a := by\n  sorry\n\n"
            "theorem claim_two (a b : Nat) : (a + b) + 0 = b + a :=\n"
            "  (helper_drop_zero a b).trans (helper_swap a b)\n\n"
            "end LeanHEP.Topics.ArchSmokeTest\n",
            encoding="utf-8",
        )
        sub_a = submit_completed_task("T999-03a", summary="Proved helper_drop_zero")
        self.assertEqual(sub_a["track"], "proof")

        # Contributor C proves T999-03b (`helper_swap`) -> next harvest auto-completes parent T999-03!
        save_session(github="carol-qcd", model="gpt-5", reasoning_effort="low")
        stmt_path.write_text(
            "import LeanHEP.Common.Provenance\n\n"
            "namespace LeanHEP.Topics.ArchSmokeTest\n\n"
            "theorem claim_one (n : Nat) : n + 0 = n := Nat.add_zero n\n\n"
            "lemma helper_drop_zero (a b : Nat) : (a + b) + 0 = a + b := Nat.add_zero (a + b)\n\n"
            "lemma helper_swap (a b : Nat) : a + b = b + a := Nat.add_comm a b\n\n"
            "theorem claim_two (a b : Nat) : (a + b) + 0 = b + a :=\n"
            "  (helper_drop_zero a b).trans (helper_swap a b)\n\n"
            "end LeanHEP.Topics.ArchSmokeTest\n",
            encoding="utf-8",
        )
        submit_completed_task("T999-03b", summary="Proved helper_swap")

        h_final = harvest_topic_sorrys("999")
        self.assertIn("T999-03", h_final["auto_completed_decomposed_parents"])
        parent_after = load_yaml(TOPICS_DIR / "999-arch-smoke-test" / "tasks" / "T999-03.yaml")
        self.assertEqual(parent_after["status"], "completed")

        with tempfile.TemporaryDirectory() as tmp:
            summary = build_scoreboard(output_md=Path(tmp) / "SB.md", output_json=Path(tmp) / "sb.json")
            pts_by_user = {u["github"]: u["total_points"] for u in summary["users"]}
            # bob-pheno & carol-qcd each proved a depth-1 split sub-lemma -> 25 pts each!
            self.assertEqual(pts_by_user["bob-pheno"], 25)
            self.assertEqual(pts_by_user["carol-qcd"], 25)


if __name__ == "__main__":
    unittest.main()
