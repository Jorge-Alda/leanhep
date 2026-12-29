"""Approved proposals are scored once, independently of task completion."""

import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))

from leanhep import scoreboard  # noqa: E402
from leanhep.admin import add_task_spec  # noqa: E402
from leanhep.datafmt import dump_yaml, load_yaml  # noqa: E402


class ProposalScoringTests(unittest.TestCase):
    def test_promotion_and_discovery_are_distinct(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "999-proposal"
            root.mkdir()
            dump_yaml({"lean_root": "LeanHEP/Topics/Test"}, root / "topic.yaml")
            (root / "tasks").mkdir()
            (root / "anomalies").mkdir()
            with patch("leanhep.admin.resolve_topic_dir", return_value=root):
                path = add_task_spec(
                    "999", "T999-01", "Test", "extension", ["Test.lean"], "Test",
                    proposal_issue=10, proposer="@alice", proposer_model="example",
                    proposer_effort="medium",
                )
            task = load_yaml(path)
            author = task["approved_proposal"]
            self.assertEqual(author["github"], "alice")
            dump_yaml({
                "status": "approved", "github_issue": 11, "spawned_task_id": "T999-03",
                "discovered_by": author,
            }, root / "anomalies" / "test.yaml")
            tasks = [
                task,
                dict(task, id="T999-02", status="completed"),
                dict(task, id="T999-03", approved_proposal=dict(author, issue=12)),
                dict(task, id="T999-04", approved_proposal=dict(author, issue=11)),
                {"id": "T999-05", "instructions": "Promoted from #13"},
            ]
            with (
                patch.object(scoreboard, "CONTRIBUTIONS_DIR", root / "empty"),
                patch.object(scoreboard, "list_topic_dirs", return_value=[root]),
                patch.object(scoreboard, "iter_all_tasks", return_value=[(root, path, t) for t in tasks]),
                patch.object(scoreboard, "effective_task_status", return_value=("open", {})),
            ):
                for _ in range(2):
                    result = scoreboard.build_scoreboard(root / "scores.md", root / "scores.json")
                    for group in ("users", "models"):
                        row, = result[group]
                        self.assertEqual(row["total_points"], 45)
                        self.assertEqual(row["by_track"]["proposal"], 20)
                        self.assertEqual(row["by_track"]["audit"], 25)
                        self.assertEqual(row["anomalies_approved"], 1)
                        self.assertEqual(row["completed_tasks"], 0)
                    self.assertEqual(result["total_contributions"], 0)
