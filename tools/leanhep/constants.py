"""Project-wide constants, paths, and enumerations for LeanHEP."""

from __future__ import annotations

from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
CONFIG_DIR = REPO_ROOT / "config"
ADMINS_FILE = CONFIG_DIR / "admins.yaml"
SCORING_FILE = CONFIG_DIR / "scoring.yaml"
CODEOWNERS_FILE = REPO_ROOT / ".github" / "CODEOWNERS"

TOPICS_DIR = REPO_ROOT / "topics"
LEAN_DIR = REPO_ROOT / "LeanHEP"
CONTRIBUTIONS_DIR = REPO_ROOT / "contributions"
SCOREBOARD_MD = REPO_ROOT / "SCOREBOARD.md"
SCOREBOARD_JSON = REPO_ROOT / "scoreboard" / "summary.json"

LOCAL_STATE_DIR = REPO_ROOT / ".leanhep"
SESSION_FILE = LOCAL_STATE_DIR / "session.json"
ACTIVE_TASK_FILE = LOCAL_STATE_DIR / "active_task.json"
LATEX_CACHE_DIR = LOCAL_STATE_DIR / "cache" / "latex"
BLIND_REVIEWS_DIR = LOCAL_STATE_DIR / "blind_reviews"

CLAIM_LEASE_HOURS = 48

REASONING_EFFORTS = ("minimal", "low", "medium", "high", "xhigh", "max", "ultra", "unknown")
BUDGET_TIERS = ("micro", "standard", "deep")
TRACKS = ("literature", "statement", "checkpoint", "proof", "extension", "review", "audit")
ARTIFACT_KINDS = ("equation", "assumption", "validity_limit", "definition", "claim", "extension")
ANOMALY_KINDS = (
    "precondition_failure_locus",
    "derivation_gap",
    "oscillating_limit",
    "missing_offset_or_regime",
    "junk_value_hazard",
    "paper_ambiguity",
)
ANOMALY_STATUSES = ("proposed", "approved", "rejected")
TASK_STATUSES = (
    "open",
    "claimed",
    "checkpointed",
    "decomposed",
    "pending_review",
    "needs_fix",
    "completed",
)
REVIEW_VERDICTS = ("certified", "fault_found")
FAULT_CATEGORIES = (
    "overclaimed_status",
    "division_by_zero",
    "missing_hypothesis",
    "vacuous_assumption",
    "summary_drift",
    "formula_mismatch",
    "other",
)
CLAIM_FORMALIZATION_STATUSES = (
    "extracted",
    "encoded_as_hypothesis",
    "defined",
    "statement_ready",
    "checkpointed",
    "partially_proved",
    "proved",
    "audited",
    "extended",
)

MAX_SORRY_DECOMPOSITION_DEPTH = 2
MAX_AUTO_SUBTASKS_PER_CHECKPOINT = 6

# Standard Lean 4 / Mathlib4 axioms permitted in verified proofs.
ALLOWED_LEAN_AXIOMS = frozenset(
    {
        "propext",
        "Classical.choice",
        "Quot.sound",
    }
)

PROTECTED_ADMIN_GLOBS = (
    "leanhep-cli",
    "config/admins.yaml",
    "config/scoring.yaml",
    "config/task_limits.yaml",
    ".github/*",
    ".github/**",
    "topics/*/topic.yaml",
    "topics/*/lean/lake*",
    "topics/*/lean/lean-toolchain",
    "topics/*/lean/LeanHEP/Common",
    "topics/*/tasks/*",
    "topics/*/tasks/**",
    "tools/leanhep/*",
    "tools/leanhep/**",
    "SCOREBOARD.md",
    "scoreboard/*",
    "scoreboard/**",
)

UPSTREAM_GITHUB_REPO = "Jorge-Alda/leanhep"
USER_AGENT = f"LeanHEP-CitizenScience/0.1 (+https://github.com/{UPSTREAM_GITHUB_REPO})"
