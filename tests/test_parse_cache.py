"""Cached parsing must never return stale or shared documents."""
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))

from leanhep.datafmt import load_json, load_yaml


class ParseCacheTests(unittest.TestCase):
    def test_rewrites_and_caller_edits(self):
        with tempfile.TemporaryDirectory() as tmp:
            for load, name, first, second in [
                (load_yaml, "a.yaml", "k:\n  - 1\n", "k:\n  - 2\n"),
                (load_json, "a.json", '{"k": [1]}', '{"k": [2]}'),
            ]:
                path = Path(tmp) / name
                path.write_text(first)
                load(path)["k"].append(9)
                self.assertEqual(load(path), {"k": [1]})
                path.write_text(second)
                self.assertEqual(load(path), {"k": [2]})


if __name__ == "__main__":
    unittest.main()
