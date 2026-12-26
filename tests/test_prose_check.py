"""Tests for the provider-agnostic prose-vs-Lean gate (tools/leanhep/prose.py), in a throwaway git repo."""

from __future__ import annotations

import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

REPO_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO_ROOT / "tools"))

from leanhep import prose  # noqa: E402

CLAIMS = "topics/999-x/literature/Paper_2026/claims.yaml"
LEAN = "LeanHEP/Topics/X/T999_01.lean"
SUMMARY = "Proved bound D^2/(2K) for K > 0."

CLAIMS_BASE = """inspire_key: "Paper:2026"
items:
  - id: "Paper:2026#EQ-01"
    kind: equation
    mathematical_summary: "E = D^2/(2K)"
    formalization_status: proved
    lean_refs:
      - LeanHEP.Topics.X.bound
  - id: "Paper:2026#EQ-02"
    kind: equation
    mathematical_summary: "F = 0"
    formalization_status: extracted
    lean_refs: []
"""


def _git(root: Path, *args: str) -> None:
    subprocess.run(["git", *args], cwd=root, check=True, capture_output=True)


class ProseGateTests(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = Path(tempfile.mkdtemp(prefix="leanhep-prose-"))
        self.root = self.tmp / "repo"
        self.root.mkdir()
        _git(self.root, "init", "-q", "-b", "main")
        _git(self.root, "config", "user.email", "test@example.invalid")
        _git(self.root, "config", "user.name", "Test")
        self.write(CLAIMS, CLAIMS_BASE)
        self.write(LEAN, "theorem bound (K : Real) (hK : 0 < K) : True := trivial\n")
        self.write("README.md", "readme\n")
        _git(self.root, "add", "-A")
        _git(self.root, "commit", "-q", "-m", "base")
        _git(self.root, "checkout", "-q", "-b", "task/t999-01")

        self.session = {"github": "alice", "model": "some-model-1", "reasoning_effort": "high"}
        self.patches = [
            mock.patch.object(prose, "PROSE_CHECKS_DIR", self.tmp / "state"),
            mock.patch.object(prose, "require_session", lambda: self.session),
            mock.patch.dict(os.environ, {}, clear=False),
        ]
        for p in self.patches:
            p.start()
        os.environ.pop(prose.SKIP_ENV, None)

    def tearDown(self) -> None:
        for p in reversed(self.patches):
            p.stop()
        shutil.rmtree(self.tmp, ignore_errors=True)

    # helpers -------------------------------------------------------------
    def write(self, rel: str, text: str) -> None:
        p = self.root / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text, encoding="utf-8")

    def report(self, verdict_line: str = "VERDICT: PASS") -> str:
        p = self.tmp / "report.md"
        p.write_text(f"| loc | prose | lean | OK | - |\n\n{verdict_line}\n", encoding="utf-8")
        return str(p)

    def attest(self, verdict: str = "pass", summary: str = SUMMARY, line: str = "VERDICT: PASS") -> dict:
        return prose.attest_prose_check("T999-01", verdict, self.report(line), summary=summary, root=self.root)

    def gate(self, summary: str = SUMMARY) -> dict:
        return prose.require_prose_check("T999-01", summary, root=self.root)

    # scope ---------------------------------------------------------------
    def test_no_lean_changes_means_not_required(self) -> None:
        self.write("README.md", "edited\n")
        self.write("topics/999-x/notes/D999-01.md", "# audit note\n")
        self.write(".claude/settings.json", "{}\n")
        self.assertFalse(prose.prose_scope(self.root)["required"])
        self.assertEqual(self.gate(), {"status": "not_required"})

    def test_literature_only_claims_change_is_not_required(self) -> None:
        self.write(
            CLAIMS,
            CLAIMS_BASE
            + '  - id: "Paper:2026#EQ-03"\n    kind: equation\n    mathematical_summary: "G = 1"\n'
            "    formalization_status: extracted\n    lean_refs: []\n",
        )
        self.assertFalse(prose.prose_scope(self.root)["required"])

    def test_lean_linked_claims_change_is_required(self) -> None:
        self.write(CLAIMS, CLAIMS_BASE.replace('"E = D^2/(2K)"', '"E = D^2/(2K) for all K"'))
        scope = prose.prose_scope(self.root)
        self.assertTrue(scope["required"])
        self.assertEqual(scope["claims_items"], {CLAIMS: ["Paper:2026#EQ-01"]})

    def test_committed_lean_change_on_branch_is_in_scope(self) -> None:
        self.write(LEAN, "theorem bound (K : Real) : True := trivial\n")
        _git(self.root, "commit", "-q", "-am", "wip")
        self.assertEqual(prose.prose_scope(self.root)["lean_files"], [LEAN])

    # gate ----------------------------------------------------------------
    def test_gate_requires_passing_attestation_matching_content_and_summary(self) -> None:
        self.write(LEAN, "theorem bound (K : Real) (hK : 0 < K) : True := by trivial\n")
        with self.assertRaisesRegex(RuntimeError, "check missing"):
            self.gate()

        rec = self.attest()
        self.assertEqual(rec["checker_model"], "some-model-1")
        ok = self.gate()
        self.assertEqual(ok["status"], "pass")
        self.assertEqual(ok["checker_model"], "some-model-1")
        # Whitespace-only differences in the summary are tolerated.
        self.assertEqual(self.gate("  Proved bound D^2/(2K)\n for K > 0. ")["status"], "pass")

        with self.assertRaisesRegex(RuntimeError, "changed after"):
            self.gate("Proved bound D^2/(2K).")  # dropped hypothesis in the summary

        self.write(LEAN, "theorem bound (K : Real) : True := by trivial\n")
        with self.assertRaisesRegex(RuntimeError, "changed after"):
            self.gate()

    def test_failed_attestation_blocks(self) -> None:
        self.write(LEAN, "-- edit\n")
        self.attest("fail", line="VERDICT: FAIL (2 issues)")
        with self.assertRaisesRegex(RuntimeError, "FAILED"):
            self.gate()

    def test_attest_verdict_must_match_report(self) -> None:
        self.write(LEAN, "-- edit\n")
        with self.assertRaisesRegex(ValueError, "contradicts"):
            self.attest("pass", line="VERDICT: FAIL (1 issues)")
        for name, text in (("noverdict.md", "no verdict here\n"), ("trailing.md", "VERDICT: PASS\nmore rows\n")):
            p = self.tmp / name
            p.write_text(text, encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "must end with"):
                prose.attest_prose_check("T999-01", "pass", str(p), summary=SUMMARY, root=self.root)

    def test_attestation_from_another_model_is_rejected(self) -> None:
        self.write(LEAN, "-- edit\n")
        self.attest()
        self.session = {**self.session, "model": "other-model-2"}
        with self.assertRaisesRegex(RuntimeError, "model"):
            self.gate()

    def test_human_opt_out_is_recorded(self) -> None:
        os.environ[prose.SKIP_ENV] = "1"
        self.assertEqual(self.gate()["status"], "not_required")  # nothing to skip
        self.write(LEAN, "-- edit\n")
        self.assertEqual(self.gate(), {"status": "skipped", "reason": f"{prose.SKIP_ENV}=1"})

    # enhanced deterministic checks ---------------------------------------
    def test_totalized_power_finding_and_exemption(self) -> None:
        self.write(LEAN, "/-!\nUses `0 ^ m = 0`.\n-/\ntheorem bound (K : Real) : True := trivial\n")
        info = prose.prepare_prose_check("T999-01", summary="Handles 0^m = 0 and 0^2 = 0.", root=self.root)
        cats = [f["category"] for f in info["findings"]]
        self.assertEqual(cats, ["totalized_power", "totalized_power"])
        self.assertEqual([f["id"] for f in info["findings"]], ["P-01", "P-02"])

        # Explicitly qualifying `m ≠ 0` or `0 ^ 0 = 1` clears the warning.
        self.write(
            LEAN,
            "/-!\nFor m ≠ 0, `0 ^ m = 0` (while `0 ^ 0 = 1`).\n-/\ntheorem bound (K : Real) : True := trivial\n",
        )
        info2 = prose.prepare_prose_check("T999-01", summary="For m ≠ 0, 0^m = 0.", root=self.root)
        self.assertEqual(info2["findings"], [])

    def test_pole_vs_zero_finding_only_when_code_divides(self) -> None:
        self.write(LEAN, "/-!\nDenominator zeros are poles.\n-/\ntheorem f (x : Real) : Real := x / 2\n")
        info = prose.prepare_prose_check("T999-01", summary="Describes poles and 0 / 0.", root=self.root)
        self.assertEqual([f["category"] for f in info["findings"]], ["pole_vs_zero", "pole_vs_zero"])

        # Without division in Lean code, no pole_vs_zero finding is emitted.
        self.write(LEAN, "/-!\nDenominator zeros are poles.\n-/\ntheorem f (x : Real) : Real := x + 2\n")
        info2 = prose.prepare_prose_check("T999-01", summary="No div here.", root=self.root)
        self.assertEqual(info2["findings"], [])

    def test_provenance_record_span_label_and_decl_checks(self) -> None:
        self.write(
            CLAIMS,
            """inspire_key: "Paper:2026"
items:
  - id: "Paper:2026#EQ-01"
    kind: equation
    source_ref:
      file: paper.tex
      line_start: 10
      line_end: 20
      latex_label: "eq:alpha"
    mathematical_summary: "A"
    formalization_status: proved
    lean_refs: []
  - id: "Paper:2026#EQ-02"
    kind: equation
    source_ref:
      file: paper.tex
      line_start: 100
      line_end: 120
      latex_label: "eq:beta"
    mathematical_summary: "B"
    formalization_status: extracted
    lean_refs: []
""",
        )
        self.write(
            LEAN,
            """namespace LeanHEP.Topics.X
theorem real_thm : True := trivial

def provBase : ProvenanceRecord where
  registryId := "Paper:2026#EQ-01"
  leanDecl := "LeanHEP.Topics.X.real_thm"
  kind := .extension
  source := {
    inspireKey := "Paper:2026"
    file := "paper.tex"
    lineStart := 105
    lineEnd := 115
    latexLabel := some "eq:wrong"
  }

def provUpd : ProvenanceRecord :=
  { provBase with
    leanDecl := "LeanHEP.Topics.X.missing_thm" }
end LeanHEP.Topics.X
""",
        )
        info = prose.prepare_prose_check("T999-01", summary="check", root=self.root)
        msgs = "\n".join(f["message"] for f in info["findings"])
        self.assertIn("does not overlap", msgs)
        self.assertIn("Paper:2026#EQ-02", msgs)
        self.assertIn("eq:wrong", msgs)
        self.assertIn("missing_thm", msgs)

    def test_stale_extracted_status_with_lean_refs(self) -> None:
        self.write(
            CLAIMS,
            """inspire_key: "Paper:2026"
items:
  - id: "Paper:2026#LIMIT-01"
    kind: validity_limit
    source_ref:
      file: paper.tex
      line_start: 10
      line_end: 20
    mathematical_summary: "Regime bound."
    formalization_status: extracted
    lean_refs:
      - file: LeanHEP/Topics/X/M.lean
        declaration: LeanHEP.Topics.X.real_thm
""",
        )
        self.write(LEAN, "namespace LeanHEP.Topics.X\ntheorem real_thm : True := trivial\nend LeanHEP.Topics.X\n")
        info = prose.prepare_prose_check("T999-01", summary="check", root=self.root)
        cats = [f["category"] for f in info["findings"]]
        self.assertIn("stale_extracted_status", cats)

    def test_missing_decl_ref_in_module_doc_and_summary(self) -> None:
        self.write(
            LEAN,
            "/-!\nProves `renamed_helper_lemma` and `real_helper_lemma`.\n-/\n"
            "theorem real_helper_lemma : True := trivial\n",
        )
        info = prose.prepare_prose_check("T999-01", summary="Covers `also_missing_thm`.", root=self.root)
        refs = [f["excerpt"] for f in info["findings"] if f["category"] == "missing_decl_ref"]
        self.assertEqual(refs, ["renamed_helper_lemma", "also_missing_thm"])

    def test_strong_extracted_literature_claim_enters_scope(self) -> None:
        self.write(
            CLAIMS,
            CLAIMS_BASE
            + '  - id: "Paper:2026#EQ-03"\n    kind: equation\n'
            '    mathematical_summary: "Two Jordan blocks appear on k^2 = m_I^2."\n'
            '    notes: "Positive cosine is necessary for stability."\n'
            "    formalization_status: extracted\n    lean_refs: []\n",
        )
        info = prose.prepare_prose_check("T999-01", summary="Added EQ-03.", root=self.root)
        self.assertTrue(info["required"])
        self.assertEqual(info["literature_notes_items"], {CLAIMS: ["Paper:2026#EQ-03"]})
        self.assertEqual([f["category"] for f in info["findings"]], ["literature_strong_claim"])

    def test_attest_pass_requires_every_finding_id(self) -> None:
        self.write(LEAN, "/-!\nUses `0 ^ m = 0`.\n-/\ntheorem bound : True := trivial\n")
        with self.assertRaisesRegex(ValueError, "P-01"):
            self.attest("pass", summary=SUMMARY, line="VERDICT: PASS")

        rep = self.tmp / "report_with_id.md"
        rep.write_text(
            "| P-01 | `0^m = 0` | clarified `m != 0` and `0^0 = 1` | OK | - |\n\nVERDICT: PASS\n",
            encoding="utf-8",
        )
        rec = prose.attest_prose_check("T999-01", "pass", str(rep), summary=SUMMARY, root=self.root)
        self.assertEqual(rec["findings_ids"], ["P-01"])
        self.assertEqual(rec["findings_count"], 1)
        self.assertEqual(self.gate()["findings_count"], 1)

    def test_extra_prose_is_fingerprinted(self) -> None:
        self.write(LEAN, "theorem bound (K : Real) : True := by trivial\n")
        extra1 = {"edge_cases_tested": "Tested f = 0 and s = 0."}
        extra2 = {"edge_cases_tested": "Changed edge case prose after attest."}
        prose.attest_prose_check(
            "T999-01", "pass", self.report(), summary=SUMMARY, root=self.root, extra_prose=extra1
        )
        self.assertEqual(
            prose.require_prose_check("T999-01", SUMMARY, root=self.root, extra_prose=extra1)["status"], "pass"
        )
        with self.assertRaisesRegex(RuntimeError, "changed after"):
            prose.require_prose_check("T999-01", SUMMARY, root=self.root, extra_prose=extra2)


if __name__ == "__main__":
    unittest.main()
