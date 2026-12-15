"""Regression tests for dotted Lean declaration names (issue #227)."""

import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO_ROOT / "tools"))

from leanhep.harvest import parse_lean_declarations  # noqa: E402
from leanhep.verify import check_lean_axioms  # noqa: E402


DOTTED_SOURCE = """\
namespace ScannerProbe
def Sample : Type := Nat
theorem Sample.first : (0 : Nat) = 0 := rfl
theorem Sample.second : (1 : Nat) = 1 := rfl
end ScannerProbe
"""

NAMESPACE_SOURCE = """\
namespace ScannerProbe
def Sample : Type := Nat
namespace Sample
theorem first : (0 : Nat) = 0 := rfl
theorem second : (1 : Nat) = 1 := rfl
end Sample
end ScannerProbe
"""

DOTTED_SORRY_SOURCE = """\
namespace ScannerProbe
def Sample : Type := Nat
theorem Sample.first : (0 : Nat) = 0 := rfl
theorem Sample.second : (1 : Nat) = 1 := by sorry
end ScannerProbe
"""

ROOT_PREFIX_SOURCE = """\
namespace ScannerProbe
theorem _root_.TopLevel.bar : True := trivial
end ScannerProbe
"""


class DottedDeclarationTests(unittest.TestCase):
    def setUp(self):
        scratch_base = REPO_ROOT / ".leanhep"
        scratch_base.mkdir(parents=True, exist_ok=True)
        self._tmpdir = tempfile.TemporaryDirectory(dir=scratch_base, prefix="dotted_decl_test_")
        self.tmpdir = Path(self._tmpdir.name)

    def tearDown(self):
        self._tmpdir.cleanup()

    def _write_rel(self, name: str, content: str) -> str:
        fpath = self.tmpdir / name
        fpath.write_text(content, encoding="utf-8")
        return fpath.relative_to(REPO_ROOT).as_posix()

    def test_dotted_and_namespace_spellings_match_for_parsing_and_axiom_audit(self):
        dotted_rel = self._write_rel("DottedProbe.lean", DOTTED_SOURCE)
        ns_rel = self._write_rel("NamespaceProbe.lean", NAMESPACE_SOURCE)

        dotted_theorems = [d for d in parse_lean_declarations(dotted_rel) if d["kind"] == "theorem"]
        ns_theorems = [d for d in parse_lean_declarations(ns_rel) if d["kind"] == "theorem"]

        expected_full = ["ScannerProbe.Sample.first", "ScannerProbe.Sample.second"]
        expected_short = ["first", "second"]

        self.assertEqual([d["full_name"] for d in dotted_theorems], expected_full)
        self.assertEqual([d["full_name"] for d in ns_theorems], expected_full)
        self.assertEqual([d["short_name"] for d in dotted_theorems], expected_short)
        self.assertEqual([d["short_name"] for d in ns_theorems], expected_short)

        ok_dotted, ax_dotted, errs_dotted = check_lean_axioms(
            dotted_rel, [d["full_name"] for d in dotted_theorems], forbid_sorry=True
        )
        ok_ns, ax_ns, errs_ns = check_lean_axioms(
            ns_rel, [d["full_name"] for d in ns_theorems], forbid_sorry=True
        )

        self.assertTrue(ok_dotted, msg=f"Unexpected dotted audit errors: {errs_dotted}")
        self.assertTrue(ok_ns, msg=f"Unexpected namespace audit errors: {errs_ns}")
        self.assertEqual(errs_dotted, [])
        self.assertEqual(errs_ns, [])
        self.assertEqual(set(ax_dotted.keys()), set(expected_full))
        self.assertEqual(set(ax_ns.keys()), set(expected_full))
        self.assertEqual(ax_dotted, ax_ns)

    def test_dotted_theorem_sorry_is_not_masked_by_parent_def(self):
        sorry_rel = self._write_rel("DottedSorryProbe.lean", DOTTED_SORRY_SOURCE)
        names = [d["full_name"] for d in parse_lean_declarations(sorry_rel) if d["kind"] == "theorem"]
        self.assertEqual(names, ["ScannerProbe.Sample.first", "ScannerProbe.Sample.second"])

        ok, ax_map, errs = check_lean_axioms(sorry_rel, names, forbid_sorry=True)
        self.assertFalse(ok)
        self.assertIn("sorryAx", ax_map.get("ScannerProbe.Sample.second", []))
        self.assertTrue(any("ScannerProbe.Sample.second" in e for e in errs))

    def test_root_prefix_escapes_enclosing_namespace(self):
        root_rel = self._write_rel("RootPrefixProbe.lean", ROOT_PREFIX_SOURCE)
        theorems = [d for d in parse_lean_declarations(root_rel) if d["kind"] == "theorem"]
        self.assertEqual([(d["full_name"], d["short_name"]) for d in theorems], [("TopLevel.bar", "bar")])

        ok, ax_map, errs = check_lean_axioms(root_rel, [d["full_name"] for d in theorems], forbid_sorry=True)
        self.assertTrue(ok, msg=f"Unexpected _root_ audit errors: {errs}")
        self.assertEqual(set(ax_map.keys()), {"TopLevel.bar"})


if __name__ == "__main__":
    unittest.main()
