"""Unit tests for auto-promoting certified `proved` claims and report progress metrics."""

from __future__ import annotations

import shutil
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))

from leanhep.admin import add_task_spec, scaffold_topic  # noqa: E402
from leanhep.constants import CONTRIBUTIONS_DIR, LEAN_DIR, TOPICS_DIR  # noqa: E402
from leanhep.datafmt import dump_json, dump_yaml, load_yaml  # noqa: E402
from leanhep.harvest import harvest_topic_sorrys  # noqa: E402
from leanhep.report import generate_topic_report  # noqa: E402


class AuditedPromotionAndReportTests(unittest.TestCase):
    TOPIC_ID = "998-audited-promo-test"
    LEAN_NS = "AuditedPromoTest"

    def setUp(self) -> None:
        self._cleanup()
        scaffold_topic(
            topic_id=self.TOPIC_ID,
            title="Audited Promotion Test Topic",
            description="Synthetic topic for testing proved -> audited claim promotion and report metrics.",
            lean_namespace=self.LEAN_NS,
        )
        self.topic_dir = TOPICS_DIR / self.TOPIC_ID
        self.claims_path = self.topic_dir / "literature" / "Test_2026abc" / "claims.yaml"
        self.claims_path.parent.mkdir(parents=True, exist_ok=True)
        self.lean_file = f"topics/{self.TOPIC_ID}/lean/LeanHEP/Topics/{self.LEAN_NS}/Claims/Sample.lean"
        (ROOT / self.lean_file).parent.mkdir(parents=True, exist_ok=True)
        (ROOT / self.lean_file).write_text(
            "namespace LeanHEP.Topics.AuditedPromoTest\n"
            "theorem thm_a : True := trivial\n"
            "theorem thm_b : True := trivial\n"
            "end LeanHEP.Topics.AuditedPromoTest\n",
            encoding="utf-8",
        )

    def tearDown(self) -> None:
        self._cleanup()

    def _cleanup(self) -> None:
        tdir = TOPICS_DIR / self.TOPIC_ID
        if tdir.exists():
            shutil.rmtree(tdir)
        ldir = LEAN_DIR / "Topics" / self.LEAN_NS
        if ldir.exists():
            shutil.rmtree(ldir)
        if CONTRIBUTIONS_DIR.exists():
            for p in list(CONTRIBUTIONS_DIR.rglob("*.json")):
                if self.TOPIC_ID in p.read_text(encoding="utf-8"):
                    p.unlink()

    def _write_claims(self, items: list[dict]) -> None:
        dump_yaml({"inspire_key": "Test:2026abc", "items": items}, self.claims_path)

    def _write_review(self, review_id: str, reviewed_task_id: str, verdict: str) -> None:
        rev_dir = self.topic_dir / "reviews"
        rev_dir.mkdir(parents=True, exist_ok=True)
        dump_yaml(
            {
                "review_task_id": review_id,
                "reviewed_task_id": reviewed_task_id,
                "reviewed_track": "proof",
                "topic": self.TOPIC_ID,
                "verdict": verdict,
                "fault_category": None if verdict == "certified" else "other",
                "summary": f"Synthetic {verdict} review for {reviewed_task_id}",
                "reviewer": {
                    "github": "bob-reviewer",
                    "model": "gpt-6",
                    "reasoning_effort": "high",
                },
                "created_at": "2026-12-24T12:00:00Z",
            },
            rev_dir / f"{review_id}.yaml",
        )

    def _write_complete_contrib(self, task_id: str, track: str = "proof") -> None:
        cdir = CONTRIBUTIONS_DIR / "2026-12"
        cdir.mkdir(parents=True, exist_ok=True)
        dump_json(
            {
                "id": f"contrib-{task_id}",
                "task_id": task_id,
                "topic": self.TOPIC_ID,
                "track": track,
                "status": "complete",
                "summary": f"Completed {task_id}",
                "signature": {
                    "github": "alice-author",
                    "model": "claude-opus",
                    "reasoning_effort": "medium",
                },
                "created_at": "2026-12-24T11:00:00Z",
            },
            cdir / f"test-{self.TOPIC_ID}-{task_id}.json",
        )

    def test_harvest_promotes_only_fully_certified_proved_claims_and_respects_dry_run(self) -> None:
        # T998-01 proves thm_a (certified); T998-02 proves thm_b (still pending_review).
        add_task_spec(
            topic_query="998",
            task_id="T998-01",
            title="Prove thm_a",
            track="proof",
            target_files=[self.lean_file],
            target_declarations=["LeanHEP.Topics.AuditedPromoTest.thm_a"],
            instructions="Prove thm_a.",
        )
        add_task_spec(
            topic_query="998",
            task_id="T998-02",
            title="Prove thm_b",
            track="proof",
            target_files=[self.lean_file],
            target_declarations=["LeanHEP.Topics.AuditedPromoTest.thm_b"],
            instructions="Prove thm_b.",
        )
        self._write_complete_contrib("T998-01")
        self._write_complete_contrib("T998-02")
        self._write_review("R998-01", "T998-01", "certified")

        self._write_claims(
            [
                {
                    "id": "Test:2026abc#EQ-01",
                    "kind": "equation",
                    "title": "Covered by certified T998-01",
                    "inspire_key": "Test:2026abc",
                    "formalization_status": "proved",
                    "lean_refs": [
                        {
                            "file": self.lean_file,
                            "declaration": "LeanHEP.Topics.AuditedPromoTest.thm_a",
                        }
                    ],
                },
                {
                    "id": "Test:2026abc#EQ-02",
                    "kind": "equation",
                    "title": "Blocked by unreviewed T998-02",
                    "inspire_key": "Test:2026abc",
                    "formalization_status": "proved",
                    "lean_refs": [
                        {
                            "file": self.lean_file,
                            "declaration": "LeanHEP.Topics.AuditedPromoTest.thm_a",
                        },
                        {
                            "file": self.lean_file,
                            "declaration": "LeanHEP.Topics.AuditedPromoTest.thm_b",
                        },
                    ],
                },
                {
                    "id": "Test:2026abc#EQ-03",
                    "kind": "equation",
                    "title": "Partially proved stays partially_proved",
                    "inspire_key": "Test:2026abc",
                    "formalization_status": "partially_proved",
                    "lean_refs": [
                        {
                            "file": self.lean_file,
                            "declaration": "LeanHEP.Topics.AuditedPromoTest.thm_a",
                        }
                    ],
                },
            ]
        )

        # Dry run reports EQ-01 without modifying claims.yaml
        dry = harvest_topic_sorrys("998", dry_run=True)
        self.assertEqual([p["id"] for p in dry["promoted_claims"]], ["Test:2026abc#EQ-01"])
        doc_after_dry = load_yaml(self.claims_path)
        statuses_dry = {it["id"]: it["formalization_status"] for it in doc_after_dry["items"]}
        self.assertEqual(statuses_dry["Test:2026abc#EQ-01"], "proved")

        # Real harvest promotes EQ-01 only; leaves EQ-02 proved and EQ-03 partially_proved
        res1 = harvest_topic_sorrys("998", dry_run=False)
        self.assertEqual([p["id"] for p in res1["promoted_claims"]], ["Test:2026abc#EQ-01"])
        doc1 = load_yaml(self.claims_path)
        statuses1 = {it["id"]: it["formalization_status"] for it in doc1["items"]}
        self.assertEqual(statuses1["Test:2026abc#EQ-01"], "audited")
        self.assertEqual(statuses1["Test:2026abc#EQ-02"], "proved")
        self.assertEqual(statuses1["Test:2026abc#EQ-03"], "partially_proved")

        # Report separates Partially Proved from Proved (Pending Audit) and Audited
        rep_path = generate_topic_report("998")
        rep_text = rep_path.read_text(encoding="utf-8")
        self.assertIn("| Partially Proved Claims | 1 |", rep_text)
        self.assertIn("| Proved Claims (Pending Audit) | 1 |", rep_text)
        self.assertIn("| Adversarially Audited / Extended Claims | 1 |", rep_text)
        self.assertNotIn("Proved / Partially Proved Claims (Pending Audit)", rep_text)

        # Once R998-02 certifies T998-02, EQ-02 promotes too, and re-running is idempotent
        self._write_review("R998-02", "T998-02", "certified")
        res2 = harvest_topic_sorrys("998", dry_run=False)
        self.assertEqual([p["id"] for p in res2["promoted_claims"]], ["Test:2026abc#EQ-02"])
        res3 = harvest_topic_sorrys("998", dry_run=False)
        self.assertEqual(res3["promoted_claims"], [])

    def test_statement_certification_alone_does_not_promote_proved_claim(self) -> None:
        add_task_spec(
            topic_query="998",
            task_id="T998-01",
            title="State thm_a",
            track="statement",
            target_files=[self.lean_file],
            instructions="State thm_a.",
        )
        self._write_complete_contrib("T998-01", track="statement")
        self._write_review("R998-01", "T998-01", "certified")
        self._write_claims(
            [
                {
                    "id": "Test:2026abc#EQ-01",
                    "kind": "equation",
                    "title": "Statement only",
                    "inspire_key": "Test:2026abc",
                    "formalization_status": "proved",
                    "lean_refs": [
                        {
                            "file": self.lean_file,
                            "declaration": "LeanHEP.Topics.AuditedPromoTest.thm_a",
                        }
                    ],
                }
            ]
        )

        res = harvest_topic_sorrys("998", dry_run=False)
        self.assertEqual(res["promoted_claims"], [])
        doc = load_yaml(self.claims_path)
        self.assertEqual(doc["items"][0]["formalization_status"], "proved")

    def test_fault_found_blocks_promotion_until_fix_is_certified(self) -> None:
        add_task_spec(
            topic_query="998",
            task_id="T998-01",
            title="Prove thm_a",
            track="extension",
            target_files=[self.lean_file],
            instructions="Prove thm_a.",
        )
        self._write_complete_contrib("T998-01", track="extension")
        self._write_review("R998-01", "T998-01", "fault_found")
        self._write_claims(
            [
                {
                    "id": "Test:2026abc#EQ-01",
                    "kind": "equation",
                    "title": "Needs fix before promotion",
                    "inspire_key": "Test:2026abc",
                    "formalization_status": "proved",
                    "lean_refs": [
                        {
                            "file": self.lean_file,
                            "declaration": "LeanHEP.Topics.AuditedPromoTest.thm_a",
                        }
                    ],
                }
            ]
        )

        # First harvest spawns F998-01 and must NOT promote EQ-01
        h1 = harvest_topic_sorrys("998", dry_run=False)
        self.assertEqual([f["fix_task_id"] for f in h1["spawned_fixes"]], ["F998-01"])
        self.assertEqual(h1["promoted_claims"], [])
        self.assertEqual(load_yaml(self.claims_path)["items"][0]["formalization_status"], "proved")

        # Once F998-01 is submitted and certified by R-F998-01, harvest promotes EQ-01
        self._write_complete_contrib("F998-01", track="extension")
        self._write_review("R-F998-01", "F998-01", "certified")
        h2 = harvest_topic_sorrys("998", dry_run=False)
        self.assertEqual([p["id"] for p in h2["promoted_claims"]], ["Test:2026abc#EQ-01"])
        self.assertEqual(load_yaml(self.claims_path)["items"][0]["formalization_status"], "audited")


if __name__ == "__main__":
    unittest.main()
