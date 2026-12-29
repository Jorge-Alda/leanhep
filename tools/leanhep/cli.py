"""Command-line interface dispatcher for `./leanhep-cli`."""

from __future__ import annotations

import argparse
import json
import sys
from typing import Sequence

from .admin import (
    add_admin_user,
    add_task_spec,
    scaffold_topic,
    seed_derivation_audits,
    sync_codeowners,
    sync_topic_issues_to_github,
)
from .audit import (
    approve_paper_anomaly,
    lint_topic_or_task,
    prepare_derivation_audit_packet,
    record_paper_anomaly,
    run_numerical_grid_fuzz,
    submit_derivation_audit,
)
from .checkpoint import create_checkpoint, submit_completed_task
from .constants import (
    ANOMALY_KINDS,
    ARTIFACT_KINDS,
    BUDGET_TIERS,
    FAULT_CATEGORIES,
    REASONING_EFFORTS,
    REVIEW_VERDICTS,
    TRACKS,
)
from .harvest import harvest_all_topics, harvest_topic_sorrys
from .merge_claims import resolve_conflicted_claims, resolve_pull_request
from .review import (
    format_blind_packet_markdown,
    lock_stage1_backtranslation,
    prepare_blind_review_packet,
    submit_adversarial_review,
)
from .inspire import search_inspire
from .latex import (
    fetch_paper_into_topic,
    index_latex_paper,
    list_topic_dirs,
    record_literature_item,
    slice_latex_paper,
    sync_topic_latex,
    verify_topic_literature,
)
from .onboard import run_onboard
from .prose import PROSE_VERDICTS, attest_prose_check, prepare_prose_check
from .report import generate_all_reports, generate_topic_report
from .scoreboard import build_scoreboard
from .session import load_session, print_session_summary, save_session
from .tasks import claim_task, find_task, list_tasks, resume_task
from .verify import run_full_verification


def _parse_line_range(spec: str) -> tuple[int, int]:
    cleaned = spec.strip().lstrip("Ll")
    if "-" in cleaned:
        a, _, b = cleaned.partition("-")
        return int(a), int(b.lstrip("Ll"))
    n = int(cleaned)
    return n, n


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="leanhep-cli",
        description="LeanHEP provider-agnostic citizen-science CLI for formalizing and extending hep-ph in Lean 4.",
    )
    sub = parser.add_subparsers(dest="cmd", required=True)

    # 1. onboard
    p_on = sub.add_parser("onboard", help="Install/verify Lean 4, Mathlib cache, gh check, and contributor signature.")
    p_on.add_argument("--topic", help="Prepare the Lake workspace of this topic")
    p_on.add_argument("--github", help="Contributor GitHub handle")
    p_on.add_argument("--model", help="AI agent model identifier (e.g. claude-sonnet-4-5, gpt-5, gemini-4-carbon)")
    p_on.add_argument("--effort", choices=REASONING_EFFORTS, help="Model reasoning effort level")
    p_on.add_argument("--budget", choices=BUDGET_TIERS, help="Session token budget tier")
    p_on.add_argument("--skip-cache", action="store_true", help="Skip `lake exe cache get`")
    p_on.add_argument("--no-install-missing", action="store_true", help="Do not auto-install missing `elan`")
    p_on.add_argument("--non-interactive", action="store_true", help="Never prompt on stdin")

    # 2. session
    p_sess = sub.add_parser("session", help="Show or update local contributor signature (.leanhep/session.json).")
    sess_sub = p_sess.add_subparsers(dest="session_cmd", required=True)
    sess_sub.add_parser("show", help="Print active session signature.")
    p_sset = sess_sub.add_parser("set", help="Set contributor GitHub handle, AI model, and reasoning effort.")
    p_sset.add_argument("--github", required=True)
    p_sset.add_argument("--model", required=True)
    p_sset.add_argument("--effort", default="medium", choices=REASONING_EFFORTS)
    p_sset.add_argument("--budget", default="standard", choices=BUDGET_TIERS)

    # 3. tasks
    p_tasks = sub.add_parser("tasks", help="Discover, claim (48h soft lease), inspect, or resume micro-tasks.")
    tasks_sub = p_tasks.add_subparsers(dest="tasks_cmd", required=True)

    p_tlist = tasks_sub.add_parser("list", help="List tasks filtered by topic, track, or token budget.")
    p_tlist.add_argument("--topic", help="Topic ID or prefix (e.g. 001)")
    p_tlist.add_argument("--track", choices=TRACKS)
    p_tlist.add_argument("--budget", choices=BUDGET_TIERS)
    p_tlist.add_argument(
        "--status",
        default="actionable",
        choices=("actionable", "open", "blocked", "checkpointed", "claimed", "decomposed", "pending_review", "needs_fix", "completed", "all"),
    )
    p_tlist.add_argument("--check-github", action="store_true", help="Query live GitHub Issue comments for 48h lease status")
    p_tlist.add_argument("--json", action="store_true", dest="as_json")

    p_tshow = tasks_sub.add_parser("show", help="Show full instructions and checkpoint state for a task.")
    p_tshow.add_argument("task_id")

    p_tclaim = tasks_sub.add_parser("claim", help="Claim a task (posts /claim on GitHub Issue with 48h soft lease).")
    p_tclaim.add_argument("task_id")
    p_tclaim.add_argument("--local-only", action="store_true", help="Skip posting GitHub Issue comment")

    p_tres = tasks_sub.add_parser("resume", help="Resume a checkpointed task and display prior dead-ends to avoid.")
    p_tres.add_argument("task_id")
    p_tres.add_argument("--local-only", action="store_true", help="Skip posting GitHub Issue comment")

    # 4. lit
    p_lit = sub.add_parser("lit", help="InspireHEP search, arXiv LaTeX source downloader, line indexer & claim verifier.")
    lit_sub = p_lit.add_subparsers(dest="lit_cmd", required=True)

    p_lres = lit_sub.add_parser(
        "resolve",
        help="Resolve `claims.yaml` merge conflicts where both sides only appended to `notes` or added `lean_refs`.",
    )
    p_lres.add_argument("--pr", type=int, help="Merge the base branch into this PR, resolve, commit and push")
    p_lres.add_argument("--no-push", action="store_true", help="With --pr: try the resolution without pushing")

    p_lsearch = lit_sub.add_parser("search", help="Search InspireHEP literature database.")
    p_lsearch.add_argument("query", help="InspireHEP query (e.g. 'a Garbrecht and t strong CP' or 'eprint:2205.15093')")
    p_lsearch.add_argument("--size", type=int, default=5)
    p_lsearch.add_argument("--json", action="store_true", dest="as_json")

    p_lfetch = lit_sub.add_parser("fetch", help="Resolve paper on InspireHEP, download arXiv LaTeX to cache & lock hashes.")
    p_lfetch.add_argument("identifier", help="arXiv ID (e.g. 2205.15093) or Inspire texkey (e.g. Ai:2022htq)")
    p_lfetch.add_argument("--topic", required=True, help="Target topic ID or prefix")
    p_lfetch.add_argument("--version", help="Explicit arXiv version (e.g. v2)")

    p_lsync = lit_sub.add_parser("sync", help="Download missing gitignored arXiv LaTeX sources from sources.lock.json.")
    p_lsync.add_argument("--topic", help="Topic ID or prefix (syncs all topics if omitted)")

    p_lidx = lit_sub.add_parser("index", help="Output 1-based LaTeX line index of sections, equations, labels & cues.")
    p_lidx.add_argument("paper", help="Inspire texkey or arXiv ID")
    p_lidx.add_argument("--topic", required=True)
    p_lidx.add_argument("--filter", default="all", choices=("all", "sections", "equations", "cues"))
    p_lidx.add_argument("--json", action="store_true", dest="as_json")

    p_lslice = lit_sub.add_parser(
        "slice",
        help="Extract an isolated LaTeX line range (or --math-only display equations) for a Blind Math Worker subagent.",
    )
    p_lslice.add_argument("paper", help="Inspire texkey or arXiv ID")
    p_lslice.add_argument("--topic", required=True)
    p_lslice.add_argument("--file", required=True, dest="tex_file", help="Relative .tex file inside paper bundle")
    p_lslice.add_argument("--lines", required=True, help="1-based inclusive line range, e.g. 502-553")
    p_lslice.add_argument("--math-only", action="store_true", help="Strip surrounding prose and emit only display-math blocks")
    p_lslice.add_argument("--json", action="store_true", dest="as_json")

    p_lrec = lit_sub.add_parser("record", help="Record an equation, assumption, validity limit, or claim with exact LaTeX line hash.")
    p_lrec.add_argument("--topic", required=True)
    p_lrec.add_argument("--paper", required=True, help="Inspire texkey or arXiv ID")
    p_lrec.add_argument("--kind", required=True, choices=ARTIFACT_KINDS)
    p_lrec.add_argument("--file", required=True, dest="tex_file", help="Relative .tex file inside paper bundle")
    p_lrec.add_argument("--lines", required=True, help="1-based inclusive line range, e.g. 184-192")
    p_lrec.add_argument("--title", required=True)
    p_lrec.add_argument("--summary", required=True, help="Mathematical/physical statement")
    p_lrec.add_argument("--id", dest="item_id", help="Explicit item ID (auto-assigned if omitted)")
    p_lrec.add_argument("--label", dest="latex_label")
    p_lrec.add_argument("--assumptions", default="", help="Comma-separated ASSUMP IDs")
    p_lrec.add_argument("--limits", default="", help="Comma-separated LIMIT IDs")
    p_lrec.add_argument("--notes", default="")

    p_lver = lit_sub.add_parser("verify", help="Verify all extracted claims against sources.lock.json and LaTeX line hashes.")
    p_lver.add_argument("--topic", help="Topic ID or prefix (verifies all topics if omitted)")
    p_lver.add_argument("--require-source", action="store_true", help="Auto-sync LaTeX and enforce byte-exact line hash match")

    # 5. checkpoint
    p_ckpt = sub.add_parser("checkpoint", help="Gracefully save partial compilable progress when running out of tokens.")
    p_ckpt.add_argument("task_id")
    p_ckpt.add_argument("--summary", required=True, help="Concise description of partial progress achieved")
    p_ckpt.add_argument("--completed", action="append", default=[], help="Declaration or item completed (repeatable)")
    p_ckpt.add_argument("--remaining", action="append", default=[], help="Remaining subgoal or sorry (repeatable)")
    p_ckpt.add_argument("--dead-end", action="append", default=[], help="Failed tactic/approach for next session to avoid (repeatable)")
    p_ckpt.add_argument("--open-pr", action="store_true", help="Commit signed trailers, push branch & open Draft Checkpoint PR")

    # 6. submit
    p_sub = sub.add_parser("submit", help="Verify full task completion (including kernel #print axioms) and record signed submission.")
    p_sub.add_argument("task_id")
    p_sub.add_argument("--summary", required=True, help="Summary of completed proof, statement, or literature extraction")
    p_sub.add_argument("--open-pr", action="store_true", help="Commit signed trailers, push branch & open PR")

    # 6b. review (epistemically isolated two-stage blind adversarial review track)
    p_prose = sub.add_parser(
        "prose",
        help="Prose-vs-Lean check required before submit / review submit / audit submit (not checkpoint).",
    )
    prose_sub = p_prose.add_subparsers(dest="prose_cmd", required=True)
    def _add_extra_prose_args(p: argparse.ArgumentParser) -> None:
        p.add_argument("--edge-cases-tested", help="Draft --edge-cases-tested (review submit)")
        p.add_argument("--regime-classification", help="Draft --regime-classification (audit submit)")
        p.add_argument("--fuzz-summary", help="Draft --fuzz-summary (audit submit)")
        p.add_argument("--anomaly-title", help="Draft --anomaly-title (review/audit submit)")
        p.add_argument("--anomaly-summary", help="Draft --anomaly-summary (review/audit submit)")
        p.add_argument("--proposed-extension", help="Draft --proposed-extension (review/audit submit)")

    p_pprep = prose_sub.add_parser("prepare", help="Show whether a check is needed, which files it covers, and P-xx findings.")
    p_pprep.add_argument("task_id")
    p_pprep.add_argument("--summary", help="Draft --summary you intend to submit")
    _add_extra_prose_args(p_pprep)
    p_pprep.add_argument("--json", action="store_true", dest="as_json")
    p_patt = prose_sub.add_parser(
        "attest", help="Record the check's verdict against the current Lean/claims content and summary."
    )
    p_patt.add_argument("task_id")
    p_patt.add_argument("--verdict", required=True, choices=PROSE_VERDICTS)
    p_patt.add_argument("--report", required=True, help="Report file ending in `VERDICT: PASS` or `VERDICT: FAIL (<n> issues)`")
    p_patt.add_argument("--summary", help="Exactly the --summary you will submit")
    _add_extra_prose_args(p_patt)
    p_patt.add_argument("--subagent-used", action="store_true", help="The check ran in a fresh subagent on the session's model")

    p_rev = sub.add_parser("review", help="Two-stage epistemically isolated blind review packets, locks, and submissions.")
    rev_sub = p_rev.add_subparsers(dest="review_cmd", required=True)

    p_rprep = rev_sub.add_parser("prepare", help="Stage 1 (blind code/math only) or Stage 2 (unlocked after lock-stage1).")
    p_rprep.add_argument("task_id", help="Review task ID (e.g. R001-10) or target task ID (e.g. T001-10)")
    p_rprep.add_argument("--stage", type=int, default=1, choices=(1, 2), help="1 = blind types only (default); 2 = public claims (requires lock-stage1 first)")
    p_rprep.add_argument("--anonymize", action="store_true", help="Replace domain/physics Lean identifiers in Stage 1 with neutral symbols (Struct_1, Fn_1, Thm_1)")
    p_rprep.add_argument("--json", action="store_true", dest="as_json")
    p_rprep.add_argument("--allow-author-preview", action="store_true", help="Inspect packet locally even if current session authored target")

    p_rlock = rev_sub.add_parser(
        "lock-stage1",
        help="Cryptographically lock Stage-1 blind back-translation BEFORE unlocking Stage 2.",
    )
    p_rlock.add_argument("task_id", help="Review task ID (e.g. R001-10)")
    p_rlock.add_argument("--backtranslation", required=True, help="Strongest mathematical claim justified by stripped Stage-1 types alone")
    p_rlock.add_argument("--subagent-used", action="store_true", help="Record that Stage 1 was evaluated by an isolated Blind Math Worker subagent")
    p_rlock.add_argument("--force-reset", action="store_true", help="Overwrite an unlocked Stage-1 draft (blocked once Stage 2 has been revealed)")

    p_rsub = rev_sub.add_parser("submit", help="Verify pre-locked Stage-1 hash, Lean witness & dual independence, then submit review.")
    p_rsub.add_argument("review_task_id", help="Review task ID (e.g. R001-10)")
    p_rsub.add_argument("--verdict", required=True, choices=REVIEW_VERDICTS)
    p_rsub.add_argument("--blind-backtranslation", help="Optional (uses pre-locked Stage-1 text automatically; if passed, must match Stage-1 SHA-256)")
    p_rsub.add_argument("--edge-cases-tested", required=True, help="Roots of unity, zero denominators, offsets, or degenerate couplings tested")
    p_rsub.add_argument("--summary", required=True, help="Concise review verdict summary")
    p_rsub.add_argument("--witness-file", help="Path to compiling sorry-free Lean witness/counterexample file under LeanHEP/Topics/*/Audits/")
    p_rsub.add_argument("--fault-category", choices=FAULT_CATEGORIES, help="Required when --verdict fault_found")
    p_rsub.add_argument("--anomaly-kind", choices=ANOMALY_KINDS, help="Optional: propose a paper-level anomaly / follow-up task (+25 pt bounty on admin approval)")
    p_rsub.add_argument("--anomaly-title", help="Short title for discovered paper anomaly")
    p_rsub.add_argument("--anomaly-summary", help="Mathematical summary of paper anomaly / infinite failure locus")
    p_rsub.add_argument("--proposed-extension", help="Proposed follow-up Lean extension task")
    p_rsub.add_argument("--anomaly-note", help="Optional Markdown/Lean note file documenting the anomaly")
    p_rsub.add_argument("--open-pr", action="store_true", help="Commit signed trailers, push branch & open PR")

    # 6c. audit (junk-value linter, numerical grid fuzzer, post-review derivation audits & anomaly discoveries)
    p_aud = sub.add_parser(
        "audit",
        help="Mathlib junk-value linter, root-of-unity numerical fuzzer, post-review audits & paper anomaly reports.",
    )
    aud_sub = p_aud.add_subparsers(dest="audit_cmd", required=True)

    p_alint = aud_sub.add_parser(
        "lint",
        help="Scan Lean theorems (including already-reviewed `completed` tasks!) for totalized junk values & defensive preconditions.",
    )
    p_alint.add_argument("--topic", help="Topic ID or prefix (scans all topics if omitted)")
    p_alint.add_argument("--task", dest="task_id", help="Scan a specific task ID (works on completed tasks too)")
    p_alint.add_argument("--exclude-completed", action="store_true", help="Skip already-certified `completed` tasks")
    p_alint.add_argument("--json", action="store_true", dest="as_json")

    p_afuzz = aud_sub.add_parser(
        "fuzz",
        help="Deterministically probe an analytic expression across rational angles 2*pi*p/q, cutoffs N, and large volumes x.",
    )
    p_afuzz.add_argument("--num", required=True, help="Numerator Python math expression using theta, w (=e^{i*theta}), N, x, bessel_I_scaled(n, x)")
    p_afuzz.add_argument("--den", default="1.0", help="Denominator Python math expression (flags recurring |den| < 1e-10 across N)")
    p_afuzz.add_argument("--max-n", type=int, default=12, help="Maximum cutoff N to probe (default: 12)")
    p_afuzz.add_argument("--json", action="store_true", dest="as_json")

    p_aprep = aud_sub.add_parser("prepare", help="Build a derivation-step & regime audit packet (works on already-completed tasks!).")
    p_aprep.add_argument("task_id", help="Audit task ID (e.g. D001-08) or completed target task ID (e.g. T001-08)")
    p_aprep.add_argument("--json", action="store_true", dest="as_json")

    p_asub = aud_sub.add_parser("submit", help="Submit a `track: audit` (`D...`) regime audit and optional paper anomaly proposal.")
    p_asub.add_argument("audit_task_id", help="Audit task ID (e.g. D001-08)")
    p_asub.add_argument("--regime-classification", required=True, help="Failure-locus classification of every precondition & junk operator")
    p_asub.add_argument("--fuzz-summary", required=True, help="Results of numerical grid probe across roots of unity & cutoffs")
    p_asub.add_argument("--summary", required=True, help="Overall audit finding summary")
    p_asub.add_argument("--note-file", help="Path to Markdown note under topics/<topic>/notes/")
    p_asub.add_argument("--witness-file", help="Optional Lean witness file")
    p_asub.add_argument("--anomaly-kind", choices=ANOMALY_KINDS, help="Optional: attach a paper anomaly proposal (+25 pt bounty on approval)")
    p_asub.add_argument("--anomaly-title", help="Title of discovered paper anomaly")
    p_asub.add_argument("--anomaly-summary", help="Mathematical summary of discovered paper anomaly")
    p_asub.add_argument("--proposed-extension", help="Proposed follow-up Lean extension task")
    p_asub.add_argument("--open-pr", action="store_true", help="Commit signed trailers, push branch & open PR")

    p_aanom = aud_sub.add_parser(
        "report-anomaly",
        help="Propose a discovered paper anomaly / unmodeled singular regime standalone (even on already-completed tasks!).",
    )
    p_aanom.add_argument("--topic", required=True, help="Topic ID or prefix (e.g. 001)")
    p_aanom.add_argument("--kind", required=True, choices=ANOMALY_KINDS)
    p_aanom.add_argument("--title", required=True)
    p_aanom.add_argument("--summary", required=True)
    p_aanom.add_argument("--source-task", help="Source task ID (e.g. already-completed T001-08 or T001-10)")
    p_aanom.add_argument("--claims", default="", help="Comma-separated claim IDs (e.g. Ai:2024cnp#EQ-05)")
    p_aanom.add_argument("--proposed-extension", help="Proposed follow-up Lean extension task")
    p_aanom.add_argument("--note-file", help="Optional Markdown evidence note")
    p_aanom.add_argument("--witness-file", help="Optional Lean witness file")
    p_aanom.add_argument("--open-pr", action="store_true", help="Commit signed trailers, push branch & open PR")

    # 7. verify
    p_ver = sub.add_parser("verify", help="Run pre-flight or CI checks (admin guardrails, signatures, provenance, Lean build & axioms).")
    scope = p_ver.add_mutually_exclusive_group()
    scope.add_argument("--topic", help="Verify one topic by ID or prefix")
    scope.add_argument("--task", help="Verify only a specific task ID for fast iteration")
    p_ver.add_argument("--pr-actor", help="GitHub username of PR author (enforces admin rules & signature match)")
    p_ver.add_argument("--base-ref", help="Git base ref for diffing changed files (e.g. origin/main)")
    p_ver.add_argument("--require-latex-source", action="store_true")
    p_ver.add_argument("--forbid-sorry", action="store_true")

    # 8. report
    p_rep = sub.add_parser("report", help="Generate Markdown progress & traceability reports linking LaTeX <-> Lean.")
    p_rep.add_argument("--topic", help="Topic ID or prefix (generates for all topics if omitted)")

    # 9. scoreboard
    sub.add_parser("scoreboard", help="Rebuild SCOREBOARD.md, score totals and contributor/provider histories.")

    # 10. admin
    p_adm = sub.add_parser("admin", help="Admin-only management of admins, research topics, tasks, and GitHub Issues.")
    adm_sub = p_adm.add_subparsers(dest="admin_cmd", required=True)

    p_aadm = adm_sub.add_parser("add-admin", help="Add a GitHub user to config/admins.yaml and sync .github/CODEOWNERS.")
    p_aadm.add_argument("github")
    p_aadm.add_argument("--note", default="")

    adm_sub.add_parser("sync-codeowners", help="Regenerate .github/CODEOWNERS from config/admins.yaml.")

    p_atop = adm_sub.add_parser("add-topic", help="Scaffold a new research topic directory, Lean namespace, and optional arXiv locks.")
    p_atop.add_argument("--id", required=True, dest="topic_id", help="Topic slug, e.g. 001-strong-cp-garbrecht-tamarit")
    p_atop.add_argument("--title", required=True)
    p_atop.add_argument("--description", default="")
    p_atop.add_argument("--arxiv", default="", help="Comma-separated seed arXiv IDs")
    p_atop.add_argument("--lean-namespace", help="Custom CamelCase namespace under LeanHEP.Topics.<NS>")
    p_atop.add_argument("--fetch-sources", action="store_true", help="Immediately resolve InspireHEP & lock arXiv LaTeX sources")
    p_atop.add_argument("--seed-wave1", action="store_true", help="Auto-create Wave-1 literature digestion micro-tasks")

    p_atask = adm_sub.add_parser("add-task", help="Add an official micro-task YAML to a topic.")
    p_atask.add_argument("--topic", required=True)
    p_atask.add_argument("--id", required=True, dest="task_id")
    p_atask.add_argument("--title", required=True)
    p_atask.add_argument("--track", required=True, choices=TRACKS)
    p_atask.add_argument("--target-file", action="append", required=True, dest="target_files")
    p_atask.add_argument("--target-decl", action="append", default=[], dest="target_decls")
    p_atask.add_argument("--budget", default="micro", choices=BUDGET_TIERS)
    p_atask.add_argument("--tokens", default="8k-20k")
    p_atask.add_argument("--depends-on", default="")
    p_atask.add_argument("--instructions", required=True)
    p_atask.add_argument("--multipart-reason", help="Why one task may list more numbered items than config/task_limits.yaml allows")
    p_atask.add_argument("--proposal-issue", type=int, help="Approved proposal issue number")
    p_atask.add_argument("--proposer", help="Original proposal author on GitHub")
    p_atask.add_argument("--proposer-model")
    p_atask.add_argument("--proposer-effort", choices=REASONING_EFFORTS)

    p_async = adm_sub.add_parser("sync-issues", help="Create GitHub Issues for unlinked tasks in a topic (tasks with unmet dependencies are skipped).")
    p_async.add_argument("--topic", required=True)
    p_async.add_argument("--dry-run", action="store_true")

    p_aharv = adm_sub.add_parser(
        "harvest-sorrys",
        help="Auto-spawn `proof` micro-tasks from merged `statement` tasks and multi-lemma checkpoints.",
    )
    p_aharv.add_argument("--topic", help="Topic ID or prefix (harvests all topics if omitted)")
    p_aharv.add_argument("--dry-run", action="store_true")
    p_aharv.add_argument("--sync-issues", action="store_true", help="Also create/close linked GitHub Issues via `gh`")

    p_aappr = adm_sub.add_parser(
        "approve-anomaly",
        help="Approve a proposed paper anomaly (`ANOM-...`), spawn an official task (`T...`), and award +25 Discovery Bounty pts.",
    )
    p_aappr.add_argument("anomaly_id", help="Anomaly ID (e.g. ANOM-001-01)")
    p_aappr.add_argument("--spawn-task", required=True, help="New official task ID to spawn (e.g. T001-15)")
    p_aappr.add_argument("--title", help="Custom title for spawned task")
    p_aappr.add_argument("--track", default="extension", choices=TRACKS)
    p_aappr.add_argument("--target-file", action="append", default=[], dest="target_files")
    p_aappr.add_argument("--budget", default="standard", choices=BUDGET_TIERS)
    p_aappr.add_argument("--instructions", help="Custom task instructions")
    p_aappr.add_argument("--multipart-reason", help="Why one task may list more numbered items than config/task_limits.yaml allows")

    p_aseed = adm_sub.add_parser(
        "seed-audits",
        help="Seed retrospective `D...` (`track: audit`) micro-tasks on already-certified (`completed`) tasks.",
    )
    p_aseed.add_argument("--topic", required=True, help="Topic ID or prefix (e.g. 001)")
    p_aseed.add_argument("--task", action="append", default=[], dest="task_ids", help="Specific task IDs to seed (defaults to all `completed` Lean tasks)")

    return parser


def main(argv: Sequence[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)

    try:
        if args.cmd == "onboard":
            return run_onboard(
                github=args.github,
                model=args.model,
                effort=args.effort,
                budget=args.budget,
                skip_cache=args.skip_cache,
                topic=args.topic,
                install_missing=not args.no_install_missing,
                non_interactive=args.non_interactive,
            )

        if args.cmd == "session":
            if args.session_cmd == "show":
                sess = load_session()
                if not sess:
                    print("No session configured. Run `./leanhep-cli onboard` or `./leanhep-cli session set ...`.")
                    return 1
                print_session_summary(sess)
                return 0
            if args.session_cmd == "set":
                rec = save_session(args.github, args.model, args.effort, args.budget)
                print_session_summary(rec)
                return 0

        if args.cmd == "tasks":
            if args.tasks_cmd == "list":
                rows = list_tasks(
                    topic_query=args.topic,
                    track=args.track,
                    budget=args.budget,
                    status_filter=args.status,
                    check_github=args.check_github,
                )
                if args.as_json:
                    print(json.dumps(rows, indent=2))
                    return 0
                if not rows:
                    print("No matching tasks found. (Admins can seed a topic via `./leanhep-cli admin add-topic`.)")
                    return 0
                for r in rows:
                    ck_tag = f" | {r['checkpoints']} ckpt(s)" if r["checkpoints"] else ""
                    iss_tag = f" | Issue #{r['github_issue']}" if r["github_issue"] else ""
                    dep_tag = f" | waits for {', '.join(r['unmet_dependencies'])}" if r["unmet_dependencies"] else ""
                    print(
                        f"[{r['id']}] ({r['status']} | {r['track']} | budget:{r['budget_tier']} ~{r['estimated_tokens']}"
                        f"{ck_tag}{iss_tag}{dep_tag})\n  {r['title']}"
                    )
                return 0

            if args.tasks_cmd == "show":
                tdir, fpath, spec = find_task(args.task_id)
                from .tasks import effective_task_status, load_task_checkpoints

                ckpts = load_task_checkpoints(tdir, str(spec["id"]))
                status, meta = effective_task_status(tdir, spec)
                print(
                    json.dumps(
                        {
                            "spec_file": str(fpath),
                            "effective_status": status,
                            "unmet_dependencies": meta["unmet_dependencies"],
                            "task": spec,
                            "checkpoints": ckpts,
                        },
                        indent=2,
                    )
                )
                return 0

            if args.tasks_cmd == "claim":
                info = claim_task(args.task_id, post_github_comment=not args.local_only)
                print(json.dumps(info, indent=2))
                return 0

            if args.tasks_cmd == "resume":
                info = resume_task(args.task_id, post_github_comment=not args.local_only)
                print(json.dumps(info, indent=2))
                return 0

        if args.cmd == "lit":
            if args.lit_cmd == "resolve":
                if args.pr:
                    res = resolve_pull_request(args.pr, push=not args.no_push)
                else:
                    res = {"resolved": resolve_conflicted_claims(), "next": "review `git diff --cached`, then `git commit`"}
                print(json.dumps(res, indent=2))
                return 0
            if args.lit_cmd == "search":
                hits = search_inspire(args.query, size=args.size)
                if args.as_json:
                    print(json.dumps(hits, indent=2))
                else:
                    for h in hits:
                        print(f"- {h['inspire_key']} (arXiv:{h.get('arxiv_id') or '-'}, cites:{h['citation_count']}): {h['title']}")
                return 0

            if args.lit_cmd == "fetch":
                locked = fetch_paper_into_topic(args.identifier, args.topic, explicit_version=args.version)
                print(json.dumps(locked, indent=2))
                return 0

            if args.lit_cmd == "sync":
                topics = [args.topic] if args.topic else [d.name for d in list_topic_dirs()]
                out = {t: sync_topic_latex(t) for t in topics}
                print(json.dumps(out, indent=2))
                return 0

            if args.lit_cmd == "index":
                entries = index_latex_paper(args.topic, args.paper, filter_kind=args.filter)
                if args.as_json:
                    print(json.dumps(entries, indent=2))
                else:
                    for e in entries:
                        coord = f"{e['file']}:L{e['line_start']}-L{e['line_end']}"
                        if e["kind"] == "section":
                            print(f"[SECTION]  {coord:<24} \\{e['level']}{{{e['title']}}}")
                        elif e["kind"] == "equation_env":
                            lbl = f" labels={e['labels']}" if e["labels"] else ""
                            print(f"[EQUATION] {coord:<24} ({e['env']}){lbl} :: {e['preview']}")
                        else:
                            print(f"[CUE:{e['keyword'].upper()}] {coord:<18} :: {e['preview']}")
                return 0

            if args.lit_cmd == "slice":
                lstart, lend = _parse_line_range(args.lines)
                sliced = slice_latex_paper(
                    topic_query=args.topic,
                    paper_query=args.paper,
                    tex_file=args.tex_file,
                    line_start=lstart,
                    line_end=lend,
                    math_only=args.math_only,
                )
                if args.as_json:
                    print(json.dumps(sliced, indent=2))
                else:
                    print(sliced["content"])
                return 0

            if args.lit_cmd == "record":
                lstart, lend = _parse_line_range(args.lines)
                assumps = [x.strip() for x in args.assumptions.split(",") if x.strip()]
                limits = [x.strip() for x in args.limits.split(",") if x.strip()]
                rec = record_literature_item(
                    topic_query=args.topic,
                    paper_query=args.paper,
                    kind=args.kind,
                    tex_file=args.tex_file,
                    line_start=lstart,
                    line_end=lend,
                    title=args.title,
                    mathematical_summary=args.summary,
                    item_id=args.item_id,
                    latex_label=args.latex_label,
                    assumptions=assumps,
                    validity_limits=limits,
                    notes=args.notes or None,
                )
                print(json.dumps(rec, indent=2))
                return 0

            if args.lit_cmd == "verify":
                topics = [args.topic] if args.topic else [d.name for d in list_topic_dirs()]
                all_ok = True
                for t in topics:
                    ok, errs = verify_topic_literature(t, require_source=args.require_source)
                    if not ok:
                        all_ok = False
                        for err in errs:
                            print(f"ERROR [{t}]: {err}", file=sys.stderr)
                    else:
                        print(f"OK [{t}]: literature provenance verified.")
                return 0 if all_ok else 1

        if args.cmd == "checkpoint":
            res = create_checkpoint(
                task_id=args.task_id,
                summary=args.summary,
                completed_items=args.completed or None,
                remaining_subgoals=args.remaining or None,
                failed_approaches=args.dead_end or None,
                open_pr=args.open_pr,
            )
            print(json.dumps(res, indent=2))
            return 0

        if args.cmd == "submit":
            res = submit_completed_task(
                task_id=args.task_id,
                summary=args.summary,
                open_pr=args.open_pr,
            )
            print(json.dumps(res, indent=2))
            return 0

        if args.cmd == "prose":
            extra_prose = {
                "edge_cases_tested": args.edge_cases_tested,
                "regime_classification": args.regime_classification,
                "fuzz_summary": args.fuzz_summary,
                "anomaly_title": args.anomaly_title,
                "anomaly_summary": args.anomaly_summary,
                "proposed_extension": args.proposed_extension,
            }
            if args.prose_cmd == "prepare":
                info = prepare_prose_check(args.task_id, summary=args.summary, extra_prose=extra_prose)
                if args.as_json:
                    print(json.dumps(info, indent=2))
                    return 0
                print(f"Prose-vs-Lean check for {info['task_id']}: {'REQUIRED' if info['required'] else 'not required'}")
                for f in info["lean_files"]:
                    print(f"  lean:   {f}")
                lit_only = {k: set(v) for k, v in (info.get("literature_notes_items") or {}).items()}
                for f, ids in info["claims_items"].items():
                    tag = " [incl. extracted strong-claim notes]" if lit_only.get(f) else ""
                    print(f"  claims: {f} ({', '.join(ids)}){tag}")
                findings = info.get("findings") or []
                if findings:
                    print(f"Deterministic findings ({len(findings)} — address each ID in your report):")
                    for fd in findings:
                        print(f"  [{fd['id']}] ({fd['category']}) {fd['location']}: {fd['message']}")
                        if fd.get("excerpt"):
                            print(f"         excerpt: {fd['excerpt']}")
                print(info["next"])
                return 0
            if args.prose_cmd == "attest":
                rec = attest_prose_check(
                    args.task_id,
                    verdict=args.verdict,
                    report_file=args.report,
                    summary=args.summary,
                    subagent_used=args.subagent_used,
                    extra_prose=extra_prose,
                )
                print(json.dumps(rec, indent=2))
                return 0 if rec["verdict"] == "pass" else 1

        if args.cmd == "review":
            if args.review_cmd == "prepare":
                pkt = prepare_blind_review_packet(
                    args.task_id,
                    stage=args.stage,
                    anonymize=args.anonymize,
                    allow_author_preview=args.allow_author_preview,
                )
                if args.as_json:
                    print(json.dumps(pkt, indent=2))
                else:
                    print(format_blind_packet_markdown(pkt))
                return 0
            if args.review_cmd == "lock-stage1":
                rec = lock_stage1_backtranslation(
                    args.task_id,
                    backtranslation=args.backtranslation,
                    subagent_used=args.subagent_used,
                    force_reset=args.force_reset,
                )
                print(json.dumps(rec, indent=2))
                return 0
            if args.review_cmd == "submit":
                res = submit_adversarial_review(
                    review_task_id=args.review_task_id,
                    verdict=args.verdict,
                    blind_backtranslation=args.blind_backtranslation,
                    edge_cases_tested=args.edge_cases_tested,
                    summary=args.summary,
                    witness_file=args.witness_file,
                    fault_category=args.fault_category,
                    anomaly_kind=args.anomaly_kind,
                    anomaly_title=args.anomaly_title,
                    anomaly_summary=args.anomaly_summary,
                    proposed_extension=args.proposed_extension,
                    anomaly_note_file=args.anomaly_note,
                    open_pr=args.open_pr,
                )
                print(json.dumps(res, indent=2))
                return 0

        if args.cmd == "audit":
            if args.audit_cmd == "lint":
                rep = lint_topic_or_task(
                    topic_query=args.topic,
                    task_id=args.task_id,
                    include_completed=not args.exclude_completed,
                )
                if args.as_json:
                    print(json.dumps(rep, indent=2))
                else:
                    for item in rep:
                        print(f"=== [{item['task_id']}] (status: {item['task_status']} | track: {item['track']}) ===")
                        for aud in item["audits"]:
                            print(f"  File: {aud['file']}")
                            if not aud["declarations"]:
                                print("    (no junk-value operators or theorem preconditions flagged)")
                            for d in aud["declarations"]:
                                print(f"    * {d['kind']} {d['declaration']} (L{d['line_start']})")
                                for hz in d["junk_value_hazards"]:
                                    print(f"      [JUNK:{hz['hazard']}] lines={hz['lines']} :: {hz['audit_prompt']}")
                                for pc in d["defensive_preconditions"]:
                                    print(f"      [PRECOND] ({pc['name']} : {pc['type']})")
                                    print(f"        -> {pc['failure_locus_question']}")
                return 0

            if args.audit_cmd == "fuzz":
                fres = run_numerical_grid_fuzz(
                    num_expr=args.num,
                    den_expr=args.den,
                    max_cutoff_N=args.max_n,
                )
                if args.as_json:
                    print(json.dumps(fres, indent=2))
                else:
                    print(f"Fuzzing ({fres['num_expr']}) / ({fres['den_expr']}) across N=1..{fres['max_cutoff_N']}, x={fres['x_grid']}:")
                    print(f"Theta-dependent across convergent angles: {fres['theta_dependent_across_convergent_angles']}")
                    if fres["anomalies_detected"]:
                        print("\nANOMALIES DETECTED:")
                        for a in fres["anomalies_detected"]:
                            print(f"  [!] {a}")
                    else:
                        print("\nNo zero-denominator recurrences or cutoff oscillations detected on standard rational grid.")
                return 0

            if args.audit_cmd == "prepare":
                pkt = prepare_derivation_audit_packet(args.task_id)
                print(json.dumps(pkt, indent=2))
                return 0

            if args.audit_cmd == "submit":
                res = submit_derivation_audit(
                    audit_task_id=args.audit_task_id,
                    regime_classification=args.regime_classification,
                    fuzz_summary=args.fuzz_summary,
                    summary=args.summary,
                    note_file=args.note_file,
                    witness_file=args.witness_file,
                    anomaly_kind=args.anomaly_kind,
                    anomaly_title=args.anomaly_title,
                    anomaly_summary=args.anomaly_summary,
                    proposed_extension=args.proposed_extension,
                    open_pr=args.open_pr,
                )
                print(json.dumps(res, indent=2))
                return 0

            if args.audit_cmd == "report-anomaly":
                cids = [x.strip() for x in args.claims.split(",") if x.strip()]
                res = record_paper_anomaly(
                    topic_query=args.topic,
                    kind=args.kind,
                    title=args.title,
                    summary=args.summary,
                    claim_ids=cids,
                    source_task_id=args.source_task,
                    proposed_extension=args.proposed_extension,
                    note_file=args.note_file,
                    witness_file=args.witness_file,
                    open_pr=args.open_pr,
                )
                print(json.dumps(res, indent=2))
                return 0

        if args.cmd == "verify":
            ok, errs = run_full_verification(
                task_id=args.task,
                pr_actor=args.pr_actor,
                base_ref=args.base_ref,
                require_latex_source=args.require_latex_source,
                forbid_sorry_on_task=args.forbid_sorry,
                topic=args.topic,
            )
            if ok:
                print("VERIFICATION PASSED: All checks succeeded.")
                return 0
            print("VERIFICATION FAILED:", file=sys.stderr)
            for err in errs:
                print(f"  - {err}", file=sys.stderr)
            return 1

        if args.cmd == "report":
            if args.topic:
                p = generate_topic_report(args.topic)
                print(f"Generated report: {p}")
            else:
                paths = generate_all_reports()
                if not paths:
                    print("No topics present yet; nothing to report.")
                for p in paths:
                    print(f"Generated report: {p}")
            return 0

        if args.cmd == "scoreboard":
            summary = build_scoreboard()
            print(
                f"Rebuilt SCOREBOARD.md ({summary['total_contributions']} contributions, "
                f"{len(summary['users'])} contributors, {len(summary['models'])} model/effort pairs)."
            )
            return 0

        if args.cmd == "admin":
            if args.admin_cmd == "add-admin":
                info = add_admin_user(args.github, note=args.note)
                print(json.dumps(info, indent=2))
                return 0
            if args.admin_cmd == "sync-codeowners":
                path = sync_codeowners()
                print(f"Synced {path}")
                return 0
            if args.admin_cmd == "add-topic":
                arxiv_list = [x.strip() for x in args.arxiv.split(",") if x.strip()]
                info = scaffold_topic(
                    topic_id=args.topic_id,
                    title=args.title,
                    description=args.description,
                    arxiv_ids=arxiv_list,
                    lean_namespace=args.lean_namespace,
                    fetch_sources=args.fetch_sources,
                    seed_wave1_tasks=args.seed_wave1,
                )
                print(json.dumps(info, indent=2))
                return 0
            if args.admin_cmd == "add-task":
                deps = [x.strip() for x in args.depends_on.split(",") if x.strip()]
                path = add_task_spec(
                    topic_query=args.topic,
                    task_id=args.task_id,
                    title=args.title,
                    track=args.track,
                    target_files=args.target_files,
                    instructions=args.instructions,
                    budget_tier=args.budget,
                    estimated_tokens=args.tokens,
                    depends_on=deps,
                    target_declarations=args.target_decls or None,
                    proposal_issue=args.proposal_issue,
                    proposer=args.proposer,
                    proposer_model=args.proposer_model,
                    proposer_effort=args.proposer_effort,
                    multipart_reason=args.multipart_reason,
                )
                print(f"Created task spec: {path}")
                return 0
            if args.admin_cmd == "sync-issues":
                res = sync_topic_issues_to_github(args.topic, dry_run=args.dry_run)
                print(json.dumps(res, indent=2))
                return 0
            if args.admin_cmd == "harvest-sorrys":
                if args.topic:
                    out = harvest_topic_sorrys(args.topic, dry_run=args.dry_run, sync_issues=args.sync_issues)
                else:
                    out = harvest_all_topics(dry_run=args.dry_run, sync_issues=args.sync_issues)
                print(json.dumps(out, indent=2))
                return 0
            if args.admin_cmd == "approve-anomaly":
                out = approve_paper_anomaly(
                    anomaly_id=args.anomaly_id,
                    spawn_task_id=args.spawn_task,
                    task_title=args.title,
                    track=args.track,
                    target_files=args.target_files or None,
                    budget_tier=args.budget,
                    instructions=args.instructions,
                    multipart_reason=args.multipart_reason,
                )
                print(json.dumps(out, indent=2))
                return 0
            if args.admin_cmd == "seed-audits":
                seeded = seed_derivation_audits(
                    topic_query=args.topic,
                    task_ids=args.task_ids or None,
                    include_completed=True,
                )
                print(json.dumps({"topic": args.topic, "seeded_audit_tasks": seeded}, indent=2))
                return 0

    except Exception as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 1

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
