"""Command-line interface dispatcher for `./leanhep-cli`."""

from __future__ import annotations

import argparse
import json
import sys
from typing import Sequence

from .admin import add_admin_user, add_task_spec, scaffold_topic, sync_codeowners, sync_topic_issues_to_github
from .checkpoint import create_checkpoint, submit_completed_task
from .constants import ARTIFACT_KINDS, BUDGET_TIERS, FAULT_CATEGORIES, REASONING_EFFORTS, REVIEW_VERDICTS, TRACKS
from .harvest import harvest_all_topics, harvest_topic_sorrys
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
        choices=("actionable", "open", "checkpointed", "claimed", "decomposed", "pending_review", "needs_fix", "completed", "all"),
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

    # 4. lit
    p_lit = sub.add_parser("lit", help="InspireHEP search, arXiv LaTeX source downloader, line indexer & claim verifier.")
    lit_sub = p_lit.add_subparsers(dest="lit_cmd", required=True)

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
    p_rsub.add_argument("--open-pr", action="store_true", help="Commit signed trailers, push branch & open PR")

    # 7. verify
    p_ver = sub.add_parser("verify", help="Run pre-flight or CI checks (admin guardrails, signatures, provenance, Lean build & axioms).")
    p_ver.add_argument("--task", help="Verify only a specific task ID for fast iteration")
    p_ver.add_argument("--pr-actor", help="GitHub username of PR author (enforces admin rules & signature match)")
    p_ver.add_argument("--base-ref", help="Git base ref for diffing changed files (e.g. origin/main)")
    p_ver.add_argument("--require-latex-source", action="store_true")
    p_ver.add_argument("--forbid-sorry", action="store_true")

    # 8. report
    p_rep = sub.add_parser("report", help="Generate Markdown progress & traceability reports linking LaTeX <-> Lean.")
    p_rep.add_argument("--topic", help="Topic ID or prefix (generates for all topics if omitted)")

    # 9. scoreboard
    sub.add_parser("scoreboard", help="Rebuild SCOREBOARD.md and scoreboard/summary.json from contributions/.")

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

    p_async = adm_sub.add_parser("sync-issues", help="Create GitHub Issues for unlinked tasks in a topic.")
    p_async.add_argument("--topic", required=True)
    p_async.add_argument("--dry-run", action="store_true")

    p_aharv = adm_sub.add_parser(
        "harvest-sorrys",
        help="Auto-spawn `proof` micro-tasks from merged `statement` tasks and multi-lemma checkpoints.",
    )
    p_aharv.add_argument("--topic", help="Topic ID or prefix (harvests all topics if omitted)")
    p_aharv.add_argument("--dry-run", action="store_true")
    p_aharv.add_argument("--sync-issues", action="store_true", help="Also create/close linked GitHub Issues via `gh`")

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
                    print(
                        f"[{r['id']}] ({r['status']} | {r['track']} | budget:{r['budget_tier']} ~{r['estimated_tokens']}"
                        f"{ck_tag}{iss_tag})\n  {r['title']}"
                    )
                return 0

            if args.tasks_cmd == "show":
                tdir, fpath, spec = find_task(args.task_id)
                from .tasks import load_task_checkpoints

                ckpts = load_task_checkpoints(tdir, str(spec["id"]))
                print(json.dumps({"spec_file": str(fpath), "task": spec, "checkpoints": ckpts}, indent=2))
                return 0

            if args.tasks_cmd == "claim":
                info = claim_task(args.task_id, post_github_comment=not args.local_only)
                print(json.dumps(info, indent=2))
                return 0

            if args.tasks_cmd == "resume":
                info = resume_task(args.task_id)
                print(json.dumps(info, indent=2))
                return 0

        if args.cmd == "lit":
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

    except Exception as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 1

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
