"""Regression tests for Stage-1 anonymization of imported LeanHEP definitions and namespaces."""

import json
import shutil
import sys
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO_ROOT / "tools"))

from leanhep.admin import add_task_spec, scaffold_topic  # noqa: E402
from leanhep.constants import BLIND_REVIEWS_DIR  # noqa: E402
from leanhep.review import (  # noqa: E402
    anonymize_lean_code,
    format_blind_packet_markdown,
    prepare_blind_review_packet,
)


class Stage1UpstreamAnonymizeTests(unittest.TestCase):
    def setUp(self):
        self.topic_dir = REPO_ROOT / "topics" / "998-stage1-upstream-test"
        self.lean_dir = REPO_ROOT / "LeanHEP" / "Topics" / "Stage1UpstreamTest"
        self.sym_file = BLIND_REVIEWS_DIR / "T998-01_symbols.json"
        self._cleanup()

    def tearDown(self):
        self._cleanup()

    def _cleanup(self):
        for p in (self.topic_dir, self.lean_dir):
            if p.exists():
                shutil.rmtree(p)
        if self.sym_file.exists():
            self.sym_file.unlink()

    def test_imported_names_and_definitions_are_anonymized_and_included(self):
        scaffold_topic(
            topic_id="998-stage1-upstream-test",
            title="Stage 1 Upstream Test",
            lean_namespace="Stage1UpstreamTest",
        )
        upstream_rel = "topics/998-stage1-upstream-test/lean/LeanHEP/Topics/Stage1UpstreamTest/Claims/SubvolumeConvolution.lean"
        upstream_path = REPO_ROOT / upstream_rel
        upstream_path.parent.mkdir(parents=True, exist_ok=True)
        upstream_path.write_text(
            "namespace LeanHEP.Topics.Stage1UpstreamTest.SubvolumeConvolution\n\n"
            "def HelperWeight (x : Nat) : Nat := x + 1\n\n"
            "structure PhaseFactorizedSectorModel (w : Nat → Nat) : Prop where\n"
            "  sector_factor : ∀ n, w n = HelperWeight n\n\n"
            "def UnusedPhysicsConst : Nat := 7\n\n"
            "theorem upstream_helper_lemma (w : Nat → Nat) (h : PhaseFactorizedSectorModel w) :\n"
            "    w 0 = 1 := h.sector_factor 0\n\n"
            "end LeanHEP.Topics.Stage1UpstreamTest.SubvolumeConvolution\n",
            encoding="utf-8",
        )

        target_rel = "topics/998-stage1-upstream-test/lean/LeanHEP/Topics/Stage1UpstreamTest/Extensions/T998_01.lean"
        target_path = REPO_ROOT / target_rel
        target_path.parent.mkdir(parents=True, exist_ok=True)
        target_path.write_text(
            "import LeanHEP.Topics.Stage1UpstreamTest.Claims.SubvolumeConvolution\n\n"
            "namespace LeanHEP.Topics.Stage1UpstreamTest.Extensions\n\n"
            "open LeanHEP.Topics.Stage1UpstreamTest.SubvolumeConvolution\n\n"
            "theorem check_model (w : Nat → Nat)\n"
            "    (h : SubvolumeConvolution.PhaseFactorizedSectorModel w) : w 0 = 1 := by\n"
            "  exact upstream_helper_lemma w h\n\n"
            "end LeanHEP.Topics.Stage1UpstreamTest.Extensions\n",
            encoding="utf-8",
        )

        add_task_spec(
            topic_query="998",
            task_id="T998-01",
            title="Test upstream anonymization",
            track="extension",
            target_files=[target_rel],
            target_declarations=["LeanHEP.Topics.Stage1UpstreamTest.Extensions.check_model"],
            instructions="Check upstream anonymization.",
        )

        pkt = prepare_blind_review_packet(
            "T998-01",
            stage=1,
            anonymize=True,
            allow_author_preview=True,
        )
        md = format_blind_packet_markdown(pkt)
        raw_json = json.dumps(pkt, ensure_ascii=False)

        for leaked in (
            "Stage1UpstreamTest",
            "SubvolumeConvolution",
            "PhaseFactorizedSectorModel",
            "HelperWeight",
            "sector_factor",
            "upstream_helper_lemma",
            "UnusedPhysicsConst",
            "check_model",
        ):
            self.assertNotIn(leaked, raw_json, msg=f"Leaked '{leaked}' in Stage-1 JSON")
            self.assertNotIn(leaked, md, msg=f"Leaked '{leaked}' in Stage-1 Markdown")

        s1 = pkt["stage_1_blind_inspection"]
        up_defs = s1["anonymized_upstream_definitions"]
        # Both referenced upstream definitions (structure + transitively referenced def) are included
        self.assertIn("structure UpstreamStruct_1", up_defs)
        self.assertIn("ufield_1", up_defs)
        self.assertIn("def UpstreamFn_1", up_defs)
        # Upstream theorem proof body is NOT dumped into upstream definitions
        self.assertNotIn("theorem UpstreamThm_1", up_defs)
        # Target module uses the same anonymized upstream aliases
        target_code = s1["stripped_lean_code"]["BlindModule_1.lean"]
        self.assertIn("BlindContext.UpstreamStruct_1 w", target_code)
        self.assertIn("exact UpstreamThm_1 w h", target_code)
        # Markdown includes the upstream definitions section
        self.assertIn("## Anonymized Upstream Definitions (`BlindUpstreamDefs`)", md)

    def test_physics_var_alias_is_word_bounded(self):
        code, smap = anonymize_lean_code("theorem foo : Fin.sum_univ_four = m_u := by rfl\n")
        self.assertIn("Fin.sum_univ_four", code)
        self.assertIn("μ_1", code)
        self.assertEqual(smap.get("m_u"), "μ_1")


if __name__ == "__main__":
    unittest.main()
