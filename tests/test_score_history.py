"""Score changes follow snapshots published on the first-parent branch."""

import json
import os
import subprocess
import sys
import tempfile
import unittest
import xml.etree.ElementTree as ET
from datetime import datetime, timezone
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))

from leanhep import scoreboard  # noqa: E402
from leanhep.score_history import model_provider, render_svg, score_events, write_provider_history  # noqa: E402


def _users(**scores):
    return [{"github": name, "total_points": points} for name, points in scores.items()]


def _utc(day, hour, minute=0):
    return int(datetime(2026, 3, day, hour, minute, tzinfo=timezone.utc).timestamp())


class ScoreHistoryTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.summary = self.root / "scoreboard" / "summary.json"
        self.summary.parent.mkdir()
        env = patch.dict(
            os.environ,
            GIT_CEILING_DIRECTORIES=str(self.root.parent),
            GIT_CONFIG_GLOBAL=str(self.root / "no-config"),
            GIT_CONFIG_NOSYSTEM="1",
            GIT_AUTHOR_DATE="2025-01-01T00:00:00Z",  # Only committer times should matter.
        )
        env.start()
        self.addCleanup(env.stop)

    def git(self, *args, when="2026-03-01T12:00:00Z"):
        subprocess.run(
            ["git", "-c", "user.name=Test", "-c", "user.email=test@example.org", *args],
            cwd=self.root, env=dict(os.environ, GIT_COMMITTER_DATE=when),
            check=True, capture_output=True,
        )

    def snapshot(self, when, **scores):
        self.summary.write_text(json.dumps({"users": _users(**scores)}), encoding="utf-8")
        self.git("add", "scoreboard/summary.json")
        self.git("commit", "-m", "Update scores", when=when)

    def test_intraday_changes_keep_commit_order_and_skip_unchanged_scores(self):
        self.git("init", "--template=", "-b", "main")
        self.snapshot("2026-03-01T10:00:00Z", Alice=90)
        self.snapshot("2026-03-01T12:00:00Z", ALICE=90)
        self.snapshot("2026-03-02T00:30:00+02:00", ALICE=70)
        self.snapshot("2026-03-01T22:30:00Z", alice=80, Bob=20)
        self.git("commit", "--allow-empty", "-m", "Other work", when="2026-03-02T23:00:00-03:00")
        expected = [
            (_utc(1, 10), {"alice": 90}),
            (_utc(1, 22, 30), {"alice": 70}),
            (_utc(1, 22, 30), {"alice": 80, "bob": 20}),
        ]
        self.assertEqual(score_events(self.root, _users(Alice=80, BOB=20)), expected)
        self.summary.write_text('{"users": []}', encoding="utf-8")
        expected.append((_utc(3, 2), {"alice": 60, "bob": 25}))
        self.assertEqual(score_events(self.root, _users(Alice=60, BOB=25)), expected)
        self.assertEqual(score_events(self.root, []), [])

    def test_branch_scores_first_appear_at_merge_time(self):
        self.git("init", "--template=", "-b", "main")
        self.snapshot("2026-03-01T12:00:00Z", Alice=10)
        self.git("checkout", "-b", "topic")
        self.snapshot("2026-03-02T12:00:00Z", Alice=25)
        self.git("checkout", "main")
        self.git("merge", "--no-ff", "-m", "Merge topic", "topic", when="2026-03-03T12:00:00Z")
        self.snapshot("2026-03-04T12:00:00Z", Alice=30)
        self.assertEqual(score_events(self.root, _users(Alice=35)), [
            (_utc(1, 12), {"alice": 10}),
            (_utc(3, 12), {"alice": 25}),
            (_utc(4, 12), {"alice": 30}),
            (_utc(4, 12), {"alice": 35}),
        ])

    def test_build_reuses_ranked_totals_and_writes_repeatable_files(self):
        self.git("init", "--template=", "-b", "main")
        self.snapshot("2026-03-01T10:00:00Z", Alice=5)
        self.git("commit", "--allow-empty", "-m", "New award", when="2026-03-01T11:00:00Z")
        task = {"id": "T999-01", "approved_proposal": {"issue": 41, "github": "Bob"}}
        contrib = self.root / "contributions"
        contrib.mkdir()
        (contrib / "review.json").write_text(json.dumps({
            "track": "review", "status": "complete", "signature": {"github": "alice"},
        }), encoding="utf-8")
        page = self.root / "SCOREBOARD.md"
        chart = self.summary.with_name("history.svg")
        data = self.summary.with_name("history.csv")
        with (
            patch.object(scoreboard, "CONTRIBUTIONS_DIR", contrib),
            patch.object(scoreboard, "SCORING_FILE", self.root / "default"),
            patch.object(scoreboard, "list_topic_dirs", return_value=[]),
            patch.object(scoreboard, "iter_all_tasks", return_value=[(self.root, None, task)]),
            patch.object(scoreboard, "utc_now_iso", side_effect=["2026-04-01", "2026-05-01"]),
        ):
            result = scoreboard.build_scoreboard(page, self.summary)
            files = [page, chart, data]
            previous = [p.read_bytes() for p in files]
            scoreboard.build_scoreboard(page, self.summary)
            self.assertEqual(previous, [p.read_bytes() for p in files])

        text = page.read_text(encoding="utf-8")
        self.assertIn("(scoreboard/history.svg)", text)
        self.assertIn("(scoreboard/history.csv)", text)
        self.assertEqual(data.read_text(encoding="utf-8").splitlines(), [
            "Time (UTC),alice,Bob", "2026-03-01T10:00:00Z,5,0", "2026-03-01T11:00:00Z,15,20",
        ])
        image = ET.parse(chart)
        groups = image.findall(".//{*}g")
        self.assertEqual(len(groups), len(result["users"]))
        for group in groups:
            path, = group.findall("{*}path")  # No extra path connecting the label.
            commands = "".join(c for c in path.get("d") if c.isalpha())
            self.assertRegex(commands, r"^MHVH?$")
            self.assertEqual(len(group.findall("{*}circle")), 1)
            self.assertIsNone(group.find("{*}line"))
            self.assertIsNone(group.find("{*}polyline"))
        for u in result["users"]:
            self.assertIn(f"{u['github']} {u['total_points']}", image.find("{*}desc").text)

    def test_tied_handles_are_separate_and_escaped(self):
        names = ["A&B", "a<test>"] + [f"user-{i}" for i in range(12)]
        tied = {name.lower(): 0 for name in names}
        history = [(_utc(1, 10), {}), (_utc(1, 10), tied)]
        svg = ET.fromstring(render_svg(history, names))
        labels = {t.text: t.get("y") for t in svg.findall(".//{*}text") if t.text.startswith("@")}
        self.assertEqual(set(labels), {"@" + name for name in names})
        self.assertEqual(len(set(labels.values())), len(names))

    def test_no_repository(self):
        self.assertEqual(score_events(self.root, _users(Alice=10)), [])

    def test_model_names_map_to_their_developer(self):
        for model, provider in {
            "GPT-6.2-Sol": "OpenAI", "gpt-6.3-astra": "OpenAI", "o3": "OpenAI",
            "claude-opus-5-5": "Anthropic", "anthropic/Claude Opus 5.5": "Anthropic",
            "gemini-4-neon": "Google", "mistral-5-flash": "Mistral AI",
            "deepseek-v4.1-flash-free": "DeepSeek", "deepseek-r1-distill-llama-70b": "DeepSeek",
            "Muse Ember 1.1": "Meta", "qwen3-coder": "Alibaba",
            "unknown": "Other", "": "Other", "museum-1": "Other",
        }.items():
            with self.subTest(model=model):
                self.assertEqual(model_provider(model), provider)

    def test_provider_history_sums_models_and_skips_moves_within_a_provider(self):
        def models(**scores):
            return [{"model": name.replace("_", "-"), "total_points": n} for name, n in scores.items()]

        self.git("init", "--template=", "-b", "main")
        for when, rows in (
            ("2026-03-01T10:00:00Z", models(claude_opus=10)),
            ("2026-03-01T11:00:00Z", models(claude_opus=4, claude_sonnet=6)),
            ("2026-03-01T12:00:00Z", models(claude_opus=4, claude_sonnet=6, GPT_6=30, mystery=1)),
        ):
            self.summary.write_text(json.dumps({"users": [], "models": rows}), encoding="utf-8")
            self.git("add", "scoreboard/summary.json")
            self.git("commit", "-m", "Update scores", when=when)
        self.assertTrue(write_provider_history(self.root, rows))
        data = self.summary.with_name("provider-history.csv").read_text(encoding="utf-8")
        self.assertEqual(data.splitlines(), [
            "Time (UTC),Anthropic,OpenAI,Other", "2026-03-01T10:00:00Z,10,0,0", "2026-03-01T12:00:00Z,10,30,1",
        ])
        image = ET.parse(self.summary.with_name("provider-history.svg"))
        self.assertIn("OpenAI 30, Anthropic 10, Other 1", image.find("{*}desc").text)
        self.assertFalse([t.text for t in image.findall(".//{*}text") if t.text.startswith("@")])
