"""End-to-end architecture tests for LeanHEP (topic-agnostic platform verification)."""

from __future__ import annotations

import json
import os
import re
import shutil
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

REPO_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO_ROOT / "tools"))

from leanhep.admin import add_task_spec, render_codeowners_content, scaffold_topic, seed_derivation_audits  # noqa: E402
from leanhep.audit import (  # noqa: E402
    approve_paper_anomaly,
    lint_topic_or_task,
    prepare_derivation_audit_packet,
    run_numerical_grid_fuzz,
    submit_derivation_audit,
)
from leanhep.checkpoint import create_checkpoint, submit_completed_task  # noqa: E402
from leanhep.constants import CONTRIBUTIONS_DIR, LOCAL_STATE_DIR, SESSION_FILE, TOPICS_DIR  # noqa: E402
from leanhep import datafmt  # noqa: E402
from leanhep.datafmt import _fallback_yaml_dump, _fallback_yaml_load, load_yaml, sanitize_md_table_cell  # noqa: E402
from leanhep.harvest import harvest_topic_sorrys, parse_lean_declarations  # noqa: E402
from leanhep.latex import list_topic_dirs, slice_latex_paper, verify_topic_literature  # noqa: E402
from leanhep.report import generate_topic_report  # noqa: E402
from leanhep.review import (  # noqa: E402
    format_blind_packet_markdown,
    lock_stage1_backtranslation,
    prepare_blind_review_packet,
    submit_adversarial_review,
)
from leanhep.prose import SKIP_ENV  # noqa: E402
from leanhep.scoreboard import build_scoreboard  # noqa: E402
from leanhep.session import is_admin, save_session  # noqa: E402
from leanhep.tasks import claim_task, resume_task  # noqa: E402
from leanhep.verify import check_lean_axioms, parse_print_axioms_output, verify_admin_guardrails, verify_anomaly_records  # noqa: E402

# Match the task ID field of `<timestamp>_<handle>_<task>_<hash>.json`, never the timestamp, handle or hash.
_SMOKE_RECORD = re.compile(r"_(?:R-)?[A-Z]999-\d+[a-z]*_[0-9a-f]+\.json$")


class LeanHEPArchitectureTests(unittest.TestCase):
    def setUp(self) -> None:
        # Keep the developer's own session, claimed task and blind-review locks out of reach,
        # even if the run is interrupted before tearDown.
        LOCAL_STATE_DIR.mkdir(parents=True, exist_ok=True)
        state = tempfile.TemporaryDirectory(prefix="arch-test-", dir=LOCAL_STATE_DIR)
        self.addCleanup(state.cleanup)
        isolated = {
            "SESSION_FILE": Path(state.name) / "session.json",
            "ACTIVE_TASK_FILE": Path(state.name) / "active_task.json",
            "BLIND_REVIEWS_DIR": Path(state.name) / "blind_reviews",
        }
        for name, module in list(sys.modules.items()):
            if name.startswith("leanhep."):
                for attr, path in isolated.items():
                    if hasattr(module, attr):
                        patcher = patch.object(module, attr, path)
                        patcher.start()
                        self.addCleanup(patcher.stop)
        # The prose-vs-Lean gate has its own tests (test_prose_check.py); these smoke tests use the human opt-out.
        self._prev_skip = os.environ.get(SKIP_ENV)
        os.environ[SKIP_ENV] = "1"

    def _scaffold(self, **kwargs):
        scaffold_topic(**kwargs)
        # Summarize only this fixture. Other workspaces can have thousands of reviews.
        topics = patch("leanhep.scoreboard.list_topic_dirs", return_value=[TOPICS_DIR / kwargs["topic_id"]])
        topics.start()
        self.addCleanup(topics.stop)
        # Reuse the installed Mathlib checkout for offline tests with identical pins.
        lake = TOPICS_DIR / kwargs["topic_id"] / "lean" / ".lake"
        lake.mkdir()
        (lake / "packages").symlink_to(REPO_ROOT / ".lake/packages", target_is_directory=True)

    def tearDown(self) -> None:
        if self._prev_skip is None:
            os.environ.pop(SKIP_ENV, None)
        else:
            os.environ[SKIP_ENV] = self._prev_skip
        # Clean up any temporary smoke-test topic/artifacts if created
        shutil.rmtree(TOPICS_DIR / "999-arch-smoke-test", ignore_errors=True)
        for p in CONTRIBUTIONS_DIR.rglob("*.json"):
            if _SMOKE_RECORD.search(p.name):
                p.unlink(missing_ok=True)
        for sub in list(CONTRIBUTIONS_DIR.glob("*")):
            if sub.is_dir() and not any(sub.iterdir()):
                sub.rmdir()

    def test_cleanup_spares_real_records_and_local_session(self) -> None:
        for name in ("20261222T011606Z_arossia94_R-F001-91_a96999.json", "20261222T099900Z_user999-1_T001-99_999abc.json"):
            self.assertIsNone(_SMOKE_RECORD.search(name), name)
        for task in ("T999-01", "T999-03a", "R999-03b", "F999-01", "R-F999-01", "D999-01"):
            self.assertIsNotNone(_SMOKE_RECORD.search(f"20261222T201611Z_alice-hep_{task}_0a2b6f.json"), task)
        before = SESSION_FILE.read_bytes() if SESSION_FILE.exists() else None
        save_session(github="alice-hep", model="claude-sonnet-4-5", reasoning_effort="high")
        self.assertEqual(SESSION_FILE.read_bytes() if SESSION_FILE.exists() else None, before)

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
            all_yaml = sorted((REPO_ROOT / "config").rglob("*.yaml")) + sorted(p for p in TOPICS_DIR.rglob("*.yaml") if ".lake" not in p.parts)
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
        self._scaffold(
            topic_id="999-arch-smoke-test",
            title="Architecture Smoke Test Topic",
            description="Synthetic test topic removed during tearDown.",
            lean_namespace="ArchSmokeTest",
        )
        target_lean = "topics/999-arch-smoke-test/lean/LeanHEP/Topics/ArchSmokeTest/Proofs/T999_01.lean"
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

        # Saving a checkpoint must succeed, and is never gated by the prose-vs-Lean check
        # (Lean files changed, no attestation, no opt-out).
        os.environ.pop(SKIP_ENV, None)
        try:
            ckpt = create_checkpoint(
                "T999-01",
                summary="Factored target into helper_step",
                failed_approaches=["rfl alone fails because Nat.add is defined by recursion on second arg"],
                open_pr=False,
            )
        finally:
            os.environ[SKIP_ENV] = "1"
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
        self._scaffold(
            topic_id="999-arch-smoke-test",
            title="Architecture Smoke Test Topic",
            description="Synthetic test topic removed during tearDown.",
            lean_namespace="ArchSmokeTest",
        )
        stmt_lean = "topics/999-arch-smoke-test/lean/LeanHEP/Topics/ArchSmokeTest/Claims/Statements.lean"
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

        # Complete the `statement` task -> enters `pending_review` and spawns R999-01 BEFORE spawning proof tasks!
        submit_completed_task("T999-01", summary="Formalized claim_one and claim_two statements")
        h_pre = harvest_topic_sorrys("999")
        self.assertEqual([r["review_task_id"] for r in h_pre["spawned_reviews"]], ["R999-01"])
        self.assertEqual(h_pre["spawned_from_statements"], [])

        # Distinct reviewer certifies R999-01 with Stage-1 lock + compiling Lean witness -> next harvest spawns T999-02 and T999-03!
        save_session(github="dan-auditor", model="gpt-5", reasoning_effort="high")
        lock_stage1_backtranslation(
            "R999-01",
            backtranslation="Two elementary Nat addition identities claim_one (n+0=n) and claim_two ((a+b)+0=b+a).",
            subagent_used=True,
        )
        w_r01 = "topics/999-arch-smoke-test/lean/LeanHEP/Topics/ArchSmokeTest/Audits/R999_01.lean"
        (REPO_ROOT / w_r01).write_text(
            "import LeanHEP.Topics.ArchSmokeTest.Claims.Statements\n\n"
            "namespace LeanHEP.Topics.ArchSmokeTest.Audits\n\n"
            "theorem statements_nonvacuous_witness : LeanHEP.Topics.ArchSmokeTest.harmless_const = 42 := rfl\n\n"
            "end LeanHEP.Topics.ArchSmokeTest.Audits\n",
            encoding="utf-8",
        )
        submit_adversarial_review(
            "R999-01",
            verdict="certified",
            edge_cases_tested="Checked n=0, a=0, b=0; no division or vacuous hypotheses present.",
            summary="Certified T999-01 formal statements as faithful and non-vacuous.",
            witness_file=w_r01,
        )

        h1 = harvest_topic_sorrys("999")
        spawned_ids = [s["task_id"] for s in h1["spawned_from_statements"]]
        self.assertEqual(spawned_ids, ["T999-02", "T999-03"])

        # Idempotency check: immediate re-run spawns 0 duplicates
        h_idem = harvest_topic_sorrys("999")
        self.assertEqual(h_idem["spawned_from_statements"], [])

        # Anti-spam rule check on T999-02: checkpointing with only 1 helper sorry must NOT split!
        save_session(github="alice-hep", model="claude-sonnet-4-5", reasoning_effort="high")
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

        # Harvest spawns R999-03a and R999-03b; parent T999-03 waits until both sub-lemmas pass adversarial audit!
        h_mid = harvest_topic_sorrys("999")
        self.assertEqual(h_mid["auto_completed_decomposed_parents"], [])
        self.assertEqual(
            sorted(r["review_task_id"] for r in h_mid["spawned_reviews"]),
            ["R999-03a", "R999-03b"],
        )

        # Distinct auditor (using sibling model `gpt-5-pro` != `gpt-5` / `gemini-4-carbon`) certifies both sub-lemmas!
        save_session(github="dan-auditor", model="gpt-5-pro", reasoning_effort="high")
        for rid, wname in (("R999-03a", "R999_03a"), ("R999-03b", "R999_03b")):
            lock_stage1_backtranslation(
                rid,
                backtranslation="Verified exact Nat helper lemma signature matches parent decomposition.",
                subagent_used=True,
            )
            wrel = f"topics/999-arch-smoke-test/lean/LeanHEP/Topics/ArchSmokeTest/Audits/{wname}.lean"
            (REPO_ROOT / wrel).write_text(
                "import LeanHEP.Topics.ArchSmokeTest.Claims.Statements\n\n"
                f"theorem witness_{wname} : (2 + 3) + 0 = 3 + 2 :=\n"
                "  LeanHEP.Topics.ArchSmokeTest.claim_two 2 3\n",
                encoding="utf-8",
            )
            submit_adversarial_review(
                rid,
                verdict="certified",
                edge_cases_tested="Checked zero and non-zero natural inputs (2, 3).",
                summary=f"Certified sub-lemma for {rid} with concrete witness.",
                witness_file=wrel,
            )

        h_final = harvest_topic_sorrys("999")
        self.assertIn("T999-03", h_final["auto_completed_decomposed_parents"])
        parent_after = load_yaml(TOPICS_DIR / "999-arch-smoke-test" / "tasks" / "T999-03.yaml")
        self.assertEqual(parent_after["status"], "completed")

        with tempfile.TemporaryDirectory() as tmp:
            summary = build_scoreboard(output_md=Path(tmp) / "SB.md", output_json=Path(tmp) / "sb.json")
            pts_by_user = {u["github"]: u["total_points"] for u in summary["users"]}
            # bob-pheno & carol-qcd each proved a depth-1 split sub-lemma -> 25 pts each!
            # dan-auditor certified 3 reviews -> 3 * 15 = 45 pts!
            self.assertEqual(pts_by_user["bob-pheno"], 25)
            self.assertEqual(pts_by_user["carol-qcd"], 25)
            self.assertEqual(pts_by_user["dan-auditor"], 45)

    def test_blind_adversarial_review_fault_bounty_and_anti_self_review(self) -> None:
        save_session(github="alice-hep", model="claude-sonnet-4-5", reasoning_effort="high")
        self._scaffold(
            topic_id="999-arch-smoke-test",
            title="Adversarial Review Smoke Test",
            lean_namespace="ArchSmokeTest",
        )
        proof_lean = "topics/999-arch-smoke-test/lean/LeanHEP/Topics/ArchSmokeTest/Proofs/DivZeroCheck.lean"
        add_task_spec(
            topic_query="999",
            task_id="T999-01",
            title="Prove sample ratio identity",
            track="proof",
            target_files=[proof_lean],
            target_declarations=["LeanHEP.Topics.ArchSmokeTest.ratio_cancel"],
            instructions="Prove ratio_cancel.",
        )
        (REPO_ROOT / proof_lean).write_text(
            "import LeanHEP.Common.Provenance\n\n"
            "namespace LeanHEP.Topics.ArchSmokeTest\n\n"
            "/-- SECRET DOCSTRING BIAS: Claims unrestricted cancellation for all c! -/\n"
            "theorem ratio_cancel (a c : Nat) (hc : c ≠ 0) : (c * a) / c = a :=\n"
            "  Nat.mul_div_right a (Nat.pos_of_ne_zero hc)\n\n"
            "end LeanHEP.Topics.ArchSmokeTest\n",
            encoding="utf-8",
        )
        submit_completed_task("T999-01", summary="Proved unrestricted cancellation for ALL c including c = 0")
        h1 = harvest_topic_sorrys("999")
        self.assertEqual([r["review_task_id"] for r in h1["spawned_reviews"]], ["R999-01"])

        # 1a. Even if alice-hep switches to a DIFFERENT AI model (`gpt-5`), same-user review MUST be blocked!
        save_session(github="alice-hep", model="gpt-5", reasoning_effort="max")
        with self.assertRaises(RuntimeError):
            claim_task("R999-01", post_github_comment=False)
        with self.assertRaises(RuntimeError):
            prepare_blind_review_packet("R999-01", allow_author_preview=False)

        # 1b. Even if a DIFFERENT user (`bob-pheno`) uses the SAME exact model (`Claude Sonnet 4.5` == `claude-sonnet-4-5`),
        # exact-model review MUST ALSO be blocked!
        save_session(github="bob-pheno", model="Claude Sonnet 4.5", reasoning_effort="high")
        with self.assertRaises(RuntimeError):
            claim_task("R999-01", post_github_comment=False)
        with self.assertRaises(RuntimeError):
            prepare_blind_review_packet("R999-01", allow_author_preview=False)

        # 2. Distinct user `bob-pheno` using a DIFFERENT model in the SAME family (`claude-opus-4-6`) IS allowed!
        save_session(github="bob-pheno", model="claude-opus-4-6", reasoning_effort="high")
        claim_bob = claim_task("R999-01", post_github_comment=False)
        self.assertEqual(claim_bob["task_id"], "R999-01")

        # 2a. Epistemic Firewall Check: Stage 2 MUST be locked until Stage 1 back-translation is committed!
        with self.assertRaises(RuntimeError):
            prepare_blind_review_packet("R999-01", stage=2)

        # 2b. Stage 1 with `anonymize=True` strips docstrings, public summaries, AND domain identifiers!
        pkt_s1 = prepare_blind_review_packet("R999-01", stage=1, anonymize=True)
        self.assertNotIn("stage_2_adversarial_breakage_and_public_audit", pkt_s1)
        anon_code = next(iter(pkt_s1["stage_1_blind_inspection"]["stripped_lean_code"].values()))
        self.assertNotIn("SECRET DOCSTRING BIAS", anon_code)
        self.assertNotIn("ArchSmokeTest", anon_code)
        self.assertNotIn("ratio_cancel", anon_code)
        self.assertIn("theorem Thm_1", anon_code)

        # 2c. Lock Stage 1 -> unlock Stage 2 -> verify post-Stage-2 retroactive Stage-1 tampering is blocked!
        locked_rec = lock_stage1_backtranslation(
            "R999-01",
            backtranslation="Lean theorem Thm_1 explicitly requires hc : c != 0 for (c * a) / c = a.",
            subagent_used=True,
        )
        pkt_s2 = prepare_blind_review_packet("R999-01", stage=2)
        self.assertEqual(pkt_s2["locked_stage_1"]["stage1_sha256"], locked_rec["stage1_sha256"])
        with self.assertRaises(RuntimeError):
            lock_stage1_backtranslation(
                "R999-01",
                backtranslation="Attempted retroactive edit after peeking at Stage 2 summary!",
            )

        # 3. Submitting a Lean review WITHOUT a compiling witness file must be rejected (anti-LGTM rule!)
        with self.assertRaises(RuntimeError):
            submit_adversarial_review(
                "R999-01",
                verdict="certified",
                edge_cases_tested="Tested c = 0 where theorem hypothesis hc : c != 0 excludes it.",
                summary="Attempted prose-only rubber stamp without Lean witness.",
            )

        # 4. bob-pheno catches the misleading summary ("including c = 0") and proves a counterexample witness at c = 0!
        w_fault = "topics/999-arch-smoke-test/lean/LeanHEP/Topics/ArchSmokeTest/Audits/R999_01.lean"
        (REPO_ROOT / w_fault).write_text(
            "import LeanHEP.Topics.ArchSmokeTest.Proofs.DivZeroCheck\n\n"
            "theorem zero_denom_counterexample : (0 * 5) / 0 ≠ 5 := by decide\n",
            encoding="utf-8",
        )
        # Attempting to alter `blind_backtranslation` at submit time must ALSO be rejected!
        with self.assertRaises(RuntimeError):
            submit_adversarial_review(
                "R999-01",
                verdict="fault_found",
                fault_category="summary_drift",
                witness_file=w_fault,
                blind_backtranslation="Tampered Stage-1 text different from locked SHA-256!",
                edge_cases_tested="At c = 0, a = 5, Lean evaluates (0 * 5) / 0 = 0 != 5.",
                summary="Contribution summary falsely claims c = 0 holds, whereas theorem requires hc : c != 0.",
            )

        rev_res = submit_adversarial_review(
            "R999-01",
            verdict="fault_found",
            fault_category="summary_drift",
            witness_file=w_fault,
            edge_cases_tested="At c = 0, a = 5, Lean evaluates (0 * 5) / 0 = 0 != 5.",
            summary="Contribution summary falsely claims c = 0 holds, whereas theorem requires hc : c != 0.",
        )
        self.assertEqual(rev_res["stage1_sha256"], locked_rec["stage1_sha256"])

        # Harvest transitions T999-01 -> needs_fix and spawns fix task F999-01!
        h2 = harvest_topic_sorrys("999")
        self.assertEqual([f["fix_task_id"] for f in h2["spawned_fixes"]], ["F999-01"])
        t01_spec = load_yaml(TOPICS_DIR / "999-arch-smoke-test" / "tasks" / "T999-01.yaml")
        self.assertEqual(t01_spec["status"], "needs_fix")

        # 5. alice-hep submits F999-01 with corrected summary -> carol-qcd certifies R-F999-01 -> T999-01 becomes completed!
        save_session(github="alice-hep", model="claude-sonnet-4-5", reasoning_effort="high")
        submit_completed_task("F999-01", summary="Corrected summary: (c * a) / c = a holds under explicit hypothesis c != 0")
        h3 = harvest_topic_sorrys("999")
        self.assertEqual([r["review_task_id"] for r in h3["spawned_reviews"]], ["R-F999-01"])

        save_session(github="carol-qcd", model="gpt-5", reasoning_effort="medium")
        lock_stage1_backtranslation(
            "R-F999-01",
            backtranslation="For a, c : Nat with hc : c != 0, (c * a) / c = a.",
            subagent_used=True,
        )
        w_cert = "topics/999-arch-smoke-test/lean/LeanHEP/Topics/ArchSmokeTest/Audits/R_F999_01.lean"
        (REPO_ROOT / w_cert).write_text(
            "import LeanHEP.Topics.ArchSmokeTest.Proofs.DivZeroCheck\n\n"
            "theorem nontrivial_ratio_witness : (3 * 7) / 3 = 7 :=\n"
            "  LeanHEP.Topics.ArchSmokeTest.ratio_cancel 7 3 (by decide)\n",
            encoding="utf-8",
        )
        submit_adversarial_review(
            "R-F999-01",
            verdict="certified",
            witness_file=w_cert,
            edge_cases_tested="Verified witness c = 3, a = 7 and accurate summary scope.",
            summary="Certified fix F999-01: summary and theorem hypothesis c != 0 match.",
        )
        harvest_topic_sorrys("999")
        t01_final = load_yaml(TOPICS_DIR / "999-arch-smoke-test" / "tasks" / "T999-01.yaml")
        self.assertEqual(t01_final["status"], "completed")

        with tempfile.TemporaryDirectory() as tmp:
            summary = build_scoreboard(output_md=Path(tmp) / "SB.md", output_json=Path(tmp) / "sb.json")
            by_user = {u["github"]: u for u in summary["users"]}
            # bob-pheno earned 40 fault_found bounty pts and 1 fault caught!
            self.assertEqual(by_user["bob-pheno"]["total_points"], 40)
            self.assertEqual(by_user["bob-pheno"]["faults_found"], 1)
            # carol-qcd earned 15 certified review pts!
            self.assertEqual(by_user["carol-qcd"]["total_points"], 15)
            # alice-hep earned 50 proof pts + 20 fix_points = 70 pts!
            self.assertEqual(by_user["alice-hep"]["total_points"], 70)

    def test_math_only_latex_slicing(self) -> None:
        sliced = slice_latex_paper(
            topic_query="001",
            paper_query="Ai:2024cnp",
            tex_file="cpconservation.tex",
            line_start=538,
            line_end=555,
            math_only=True,
        )
        self.assertIn("\\label{Z:Bessel}", sliced["content"])
        # Surrounding prose on line 538 and line 554 must be excluded in math_only mode!
        self.assertNotIn("central value for the number of instantons", sliced["content"])
        self.assertNotIn("dropping the divergent extensive contributions", sliced["content"])

    def test_post_review_audit_fuzzer_linter_and_anomaly_bounty(self) -> None:
        # 1. Verify junk-value & precondition linter runs cleanly on ALREADY-COMPLETED T001-08!
        lint_t08 = lint_topic_or_task(task_id="T001-08", include_completed=True)
        self.assertEqual(len(lint_t08), 1)
        self.assertEqual(lint_t08[0]["task_status"], "completed")
        decls_t08 = lint_t08[0]["audits"][0]["declarations"]
        self.assertTrue(any(d["junk_value_hazards"] for d in decls_t08))
        self.assertTrue(
            any(
                pc["name"] == "hPhase"
                for d in decls_t08
                for pc in d["defensive_preconditions"]
            )
        )

        # 2. Verify pure-stdlib numerical grid fuzzer catches BOTH recurring zero denominator AND Bessel oscillation at theta=2*pi/3!
        fuzz_lead = run_numerical_grid_fuzz(
            num_expr="sum((w**n) for n in range(-N, N + 1))",
            den_expr="sum((w**n) for n in range(-N, N + 1))",
            max_cutoff_N=10,
        )
        self.assertTrue(
            any("RECURRING ZERO DENOMINATOR at theta=2*pi/3" in a for a in fuzz_lead["anomalies_detected"]),
            msg=f"Expected recurring zero denominator at 2*pi/3, got: {fuzz_lead['anomalies_detected']}",
        )

        fuzz_bessel = run_numerical_grid_fuzz(
            num_expr="sum((w**n) * bessel_I_scaled(n + 1, x) for n in range(-N, N + 1))",
            den_expr="sum((w**n) * bessel_I_scaled(n, x) for n in range(-N, N + 1))",
            max_cutoff_N=10,
        )
        self.assertTrue(
            any("SUBSEQUENCE OSCILLATION" in a and "theta=2*pi/3" in a for a in fuzz_bessel["anomalies_detected"]),
            msg=f"Expected subsequence oscillation at 2*pi/3, got: {fuzz_bessel['anomalies_detected']}",
        )

        # 3. End-to-end retrospective post-review audit (`D999-01`) on an ALREADY-REVIEWED (`completed`) task (`T999-01`)!
        save_session(github="alice-hep", model="claude-sonnet-4-5", reasoning_effort="high")
        self._scaffold(
            topic_id="999-arch-smoke-test",
            title="Post-Review Discovery Audit Smoke Test",
            lean_namespace="ArchSmokeTest",
        )
        proof_lean = "topics/999-arch-smoke-test/lean/LeanHEP/Topics/ArchSmokeTest/Proofs/CompletedRatio.lean"
        add_task_spec(
            topic_query="999",
            task_id="T999-01",
            title="Prove conditional ratio identity",
            track="proof",
            target_files=[proof_lean],
            target_declarations=["LeanHEP.Topics.ArchSmokeTest.cond_ratio"],
            instructions="Prove cond_ratio.",
        )
        (REPO_ROOT / proof_lean).write_text(
            "import LeanHEP.Common.Provenance\n\n"
            "namespace LeanHEP.Topics.ArchSmokeTest\n\n"
            "theorem cond_ratio (a c : Nat) (hDen : c ≠ 0) : (c * a) / c = a :=\n"
            "  Nat.mul_div_right a (Nat.pos_of_ne_zero hDen)\n\n"
            "end LeanHEP.Topics.ArchSmokeTest\n",
            encoding="utf-8",
        )
        submit_completed_task("T999-01", summary="Proved (c * a) / c = a under explicit hypothesis hDen : c != 0.")
        harvest_topic_sorrys("999")

        # Pass second (`R999-01`) adversarial review so T999-01 is ALREADY `completed`!
        save_session(github="bob-pheno", model="gpt-5", reasoning_effort="high")
        lock_stage1_backtranslation(
            "R999-01",
            backtranslation="Under explicit hypothesis hDen : c != 0 on Nat, (c * a) / c = a.",
            subagent_used=True,
        )
        w_cert = "topics/999-arch-smoke-test/lean/LeanHEP/Topics/ArchSmokeTest/Audits/R999_01.lean"
        (REPO_ROOT / w_cert).write_text(
            "import LeanHEP.Topics.ArchSmokeTest.Proofs.CompletedRatio\n\n"
            "theorem cond_ratio_witness : (4 * 9) / 4 = 9 :=\n"
            "  LeanHEP.Topics.ArchSmokeTest.cond_ratio 9 4 (by decide)\n",
            encoding="utf-8",
        )
        submit_adversarial_review(
            "R999-01",
            verdict="certified",
            witness_file=w_cert,
            edge_cases_tested="Verified concrete witness c = 4, a = 9 and accurate conditional summary.",
            summary="Certified T999-01: theorem and summary match cleanly.",
        )
        harvest_topic_sorrys("999")
        t01_completed = load_yaml(TOPICS_DIR / "999-arch-smoke-test" / "tasks" / "T999-01.yaml")
        self.assertEqual(t01_completed["status"], "completed")

        # Now seed retrospective `D...` audit tasks on already-completed tasks in topic 999!
        seeded_audits = seed_derivation_audits("999")
        self.assertEqual(seeded_audits, ["D999-01"])

        save_session(github="carol-qcd", model="gemini-4-pro", reasoning_effort="high")
        pkt_aud = prepare_derivation_audit_packet("D999-01")
        self.assertEqual(pkt_aud["audited_target_task_id"], "T999-01")
        self.assertEqual(pkt_aud["audited_target_status"], "completed")
        self.assertTrue(pkt_aud["can_run_on_completed_tasks"])

        aud_res = submit_derivation_audit(
            "D999-01",
            regime_classification="Hypothesis hDen : c != 0 fails infinitely often on periodic root-of-unity lattice c_N = 0.",
            fuzz_summary="Grid fuzzer flagged recurring zero denominator at N = 3k + 1 and mod-3 subleading oscillation.",
            summary="Completed retrospective regime audit of T999-01 and proposed subleading anomaly extension.",
            anomaly_kind="precondition_failure_locus",
            anomaly_title="Infinite zero-denominator failure locus of hDen at rational roots of unity",
            anomaly_summary="When leading denominator vanishes at N = 3k + 1, subleading 1/x terms yield mod-3 oscillation.",
            proposed_extension="Formalize exact mod-3 subleading fixed-cutoff limits and outer divergence.",
        )
        anom_rel = aud_res["anomaly"]["anomaly_file"]
        self.assertEqual(aud_res["anomaly"]["anomaly_id"], "ANOM-999-01")

        # Harvest marks D999-01 completed directly (no recursive R-D999-01!) while keeping T999-01 completed!
        h_post = harvest_topic_sorrys("999")
        self.assertEqual(h_post["spawned_reviews"], [])
        self.assertEqual(load_yaml(TOPICS_DIR / "999-arch-smoke-test" / "tasks" / "D999-01.yaml")["status"], "completed")
        self.assertEqual(load_yaml(TOPICS_DIR / "999-arch-smoke-test" / "tasks" / "T999-01.yaml")["status"], "completed")

        # Non-admin self-approving ANOM-999-01 MUST be blocked by `verify_anomaly_records`!
        ok_prop, errs_prop = verify_anomaly_records(changed_files=[anom_rel], expected_actor="carol-qcd")
        self.assertTrue(ok_prop, msg=f"Proposed anomaly by discoverer should pass: {errs_prop}")

        appr_res = approve_paper_anomaly("ANOM-999-01", spawn_task_id="T999-02")
        self.assertEqual(appr_res["spawned_task_id"], "T999-02")
        self.assertTrue((TOPICS_DIR / "999-arch-smoke-test" / "tasks" / "T999-02.yaml").is_file())

        ok_spoof, _ = verify_anomaly_records(changed_files=[anom_rel], expected_actor="carol-qcd")
        self.assertFalse(ok_spoof, msg="Non-admin setting status=approved in PR MUST be rejected!")
        ok_admin, errs_adm = verify_anomaly_records(changed_files=[anom_rel], expected_actor="Jorge-Alda")
        self.assertTrue(ok_admin, msg=f"Admin approval in PR should pass: {errs_adm}")

        # Verify scoreboard: alice-hep keeps 50, bob-pheno keeps 15, carol-qcd earns 20 (audit) + 25 (bounty) = 45!
        with tempfile.TemporaryDirectory() as tmp:
            sb = build_scoreboard(output_md=Path(tmp) / "SB.md", output_json=Path(tmp) / "sb.json")
            by_u = {u["github"]: u for u in sb["users"]}
            self.assertEqual(by_u["alice-hep"]["total_points"], 50)
            self.assertEqual(by_u["bob-pheno"]["total_points"], 15)
            self.assertEqual(by_u["carol-qcd"]["total_points"], 45)
            self.assertEqual(by_u["carol-qcd"]["anomalies_approved"], 1)

    def test_sanitize_md_table_cell(self) -> None:
        raw = (
            "Line 1 with |λ| and B_0 m < 4|λ|f^2.\n"
            "- (<k^2> - <k>^2)/beta -> 1, while `<k>` and `a | b` stay code.\n"
            "\n"
            "Already escaped \\| stays escaped."
        )
        out = sanitize_md_table_cell(raw)
        self.assertNotIn("\n", out)
        self.assertNotIn("\r", out)
        self.assertIn(r"\|λ\|", out)
        self.assertIn(r"B_0 m < 4\|λ\|f^2", out)
        self.assertIn("(&lt;k^2> - &lt;k>^2)/beta", out)
        self.assertIn("`<k>`", out)
        self.assertIn(r"`a \| b`", out)
        self.assertIn(r"Already escaped \| stays escaped.", out)
        self.assertIn("<br>- ", out)

    def test_stage1_anonymize_linter_no_identifier_or_path_leak(self) -> None:
        """Issue #180: Stage-1 --anonymize must not leak declaration names, namespaces, or file paths in linter output."""
        self._scaffold(
            topic_id="999-arch-smoke-test",
            title="Arch Smoke Test",
            lean_namespace="ArchSmokeTest",
        )
        lean_rel = "topics/999-arch-smoke-test/lean/LeanHEP/Topics/ArchSmokeTest/Extensions/GaussLawT999.lean"
        lean_path = REPO_ROOT / lean_rel
        lean_path.parent.mkdir(parents=True, exist_ok=True)
        lean_path.write_text(
            "import LeanHEP.Topics.ArchSmokeTest.GaussLaw\n"
            "\n"
            "namespace LeanHEP.Topics.ArchSmokeTest.GaussLaw\n"
            "\n"
            "def boundedEvolution (θbar t : Nat) : Nat := θbar / t\n"
            "\n"
            "theorem boundedEvolution_commute (θbar t : Nat)\n"
            "    (h_evol : boundedEvolution θbar t ≠ 0)\n"
            "    (h_qual : LeanHEP.Topics.ArchSmokeTest.GaussLaw.boundedEvolution θbar t ≠ 0) :\n"
            "    boundedEvolution θbar t / boundedEvolution θbar t = 1 := by\n"
            "  sorry\n"
            "\n"
            "end LeanHEP.Topics.ArchSmokeTest.GaussLaw\n",
            encoding="utf-8",
        )
        add_task_spec(
            topic_query="999",
            task_id="T999-41",
            title="GaussLaw boundedEvolution commute",
            track="extension",
            target_files=[lean_rel],
            target_declarations=["LeanHEP.Topics.ArchSmokeTest.GaussLaw.boundedEvolution_commute"],
            instructions="Prove boundedEvolution_commute.",
        )

        pkt_anon = prepare_blind_review_packet(
            "T999-41",
            stage=1,
            anonymize=True,
            allow_author_preview=True,
        )
        md_anon = format_blind_packet_markdown(pkt_anon)
        json_anon = json.dumps(pkt_anon, ensure_ascii=False)

        # No domain-specific file path, namespace, declaration name, or physics var may leak in JSON or Markdown
        leaked_tokens = [
            "ArchSmokeTest",
            "GaussLaw",
            "GaussLawT999",
            "boundedEvolution",
            "boundedEvolution_commute",
            "θbar",
        ]
        for tok in leaked_tokens:
            self.assertNotIn(tok, json_anon, msg=f"Token '{tok}' leaked in anonymized Stage-1 JSON")
            self.assertNotIn(tok, md_anon, msg=f"Token '{tok}' leaked in anonymized Stage-1 Markdown")

        s1 = pkt_anon["stage_1_blind_inspection"]
        # Consistent file alias across stripped code, declarations, and linter report
        self.assertEqual(list(s1["stripped_lean_code"].keys()), ["BlindModule_1.lean"])
        self.assertTrue(all(d["file"] == "BlindModule_1.lean" for d in s1["declarations"]))
        self.assertEqual([d["full_name"] for d in s1["declarations"]], ["Fn_1", "Thm_1"])

        lint_reports = s1["junk_value_and_precondition_lint"]
        self.assertEqual(len(lint_reports), 1)
        self.assertEqual(lint_reports[0]["file"], "BlindModule_1.lean")

        by_decl = {d["declaration"]: d for d in lint_reports[0]["declarations"]}
        self.assertEqual(set(by_decl.keys()), {"Fn_1", "Thm_1"})

        # Non-anonymized Stage 1 still preserves original names and file paths
        pkt_raw = prepare_blind_review_packet(
            "T999-41",
            stage=1,
            anonymize=False,
            allow_author_preview=True,
        )
        raw_lint = pkt_raw["stage_1_blind_inspection"]["junk_value_and_precondition_lint"][0]
        self.assertEqual(raw_lint["file"], lean_rel)
        raw_by_decl = {d["declaration"]: d for d in raw_lint["declarations"]}
        fn_raw = raw_by_decl["LeanHEP.Topics.ArchSmokeTest.GaussLaw.boundedEvolution"]
        thm_raw = raw_by_decl["LeanHEP.Topics.ArchSmokeTest.GaussLaw.boundedEvolution_commute"]

        # Preserve line numbers and diagnostic categories identically between raw and anonymized reports
        self.assertEqual(by_decl["Fn_1"]["line_start"], fn_raw["line_start"])
        self.assertEqual(by_decl["Fn_1"]["junk_value_hazards"], fn_raw["junk_value_hazards"])
        self.assertEqual(by_decl["Fn_1"]["junk_value_hazards"][0]["hazard"], "division_by_zero_total")

        self.assertEqual(by_decl["Thm_1"]["line_start"], thm_raw["line_start"])
        self.assertEqual(by_decl["Thm_1"]["junk_value_hazards"], thm_raw["junk_value_hazards"])
        self.assertEqual(by_decl["Thm_1"]["junk_value_hazards"][0]["hazard"], "division_by_zero_total")

        # Hypothesis types and failure-locus questions use the same aliases
        preconds = {p["name"]: p for p in by_decl["Thm_1"]["defensive_preconditions"]}
        self.assertEqual(preconds["h_evol"]["type"], "Fn_1 α_param t ≠ 0")
        self.assertIn("`h_evol : Fn_1 α_param t ≠ 0`", preconds["h_evol"]["failure_locus_question"])
        self.assertEqual(preconds["h_qual"]["type"], "BlindContext.Fn_1 α_param t ≠ 0")
        self.assertIn("`h_qual : BlindContext.Fn_1 α_param t ≠ 0`", preconds["h_qual"]["failure_locus_question"])

        # Markdown renders the anonymized aliases and preserves diagnostics + line numbers
        self.assertIn(f"- **`Fn_1`** (L{fn_raw['line_start']}):", md_anon)
        self.assertIn(f"- **`Thm_1`** (L{thm_raw['line_start']}):", md_anon)
        self.assertIn(f"`division_by_zero_total` (lines {thm_raw['junk_value_hazards'][0]['lines']})", md_anon)
        self.assertIn("`h_evol : Fn_1 α_param t ≠ 0`", md_anon)
        self.assertIn("`h_qual : BlindContext.Fn_1 α_param t ≠ 0`", md_anon)


if __name__ == "__main__":
    unittest.main()
