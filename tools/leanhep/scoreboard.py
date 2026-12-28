"""Multi-track scoreboard engine aggregating append-only signed contributions."""

from __future__ import annotations

from collections import defaultdict
from pathlib import Path
from typing import Any

from .constants import CONTRIBUTIONS_DIR, SCOREBOARD_JSON, SCOREBOARD_MD, SCORING_FILE, TRACKS
from .datafmt import dump_json, load_json, load_yaml, sanitize_md_table_cell
from .latex import list_topic_dirs
from .score_history import write_history, write_provider_history
from .session import normalize_github_handle, utc_now_iso
from .tasks import effective_task_status, find_task, iter_all_tasks

DEFAULT_SCORING = {
    "approved_proposal_points": 20,
    "tracks": {
        "literature": {
            "base_points": 10,
            "per_item_bonus": 2,
            "max_points_per_submission": 25,
            "fix_points": 12,
        },
        "statement": {
            "base_points": 20,
            "fix_points": 12,
        },
        "checkpoint": {
            "base_points": 15,
            "max_scored_checkpoints_per_user_task": 2,
        },
        "proof": {
            "base_points": 50,
            "from_checkpoint_points": 35,
            "split_sublemma_points": 25,
            "fix_points": 20,
        },
        "extension": {
            "base_points": 60,
            "fix_points": 25,
        },
        "review": {
            "certified_points": 15,
            "fault_found_points": 40,
        },
        "audit": {
            "base_points": 20,
            "discovery_bounty_points": 25,
        },
    }
}


def compute_submission_points(
    rec: dict[str, Any],
    scoring_cfg: dict[str, Any],
    user_task_ckpt_counts: dict[tuple[str, str], int],
) -> int:
    tracks_cfg = scoring_cfg.get("tracks", DEFAULT_SCORING["tracks"])
    track = str(rec.get("track", ""))
    status = str(rec.get("status", ""))
    metrics = rec.get("metrics") or {}
    sig = rec.get("signature") or {}
    gh = normalize_github_handle(str(sig.get("github", ""))).lower()
    task_id = str(rec.get("task_id", ""))

    if track == "checkpoint" or status == "checkpoint":
        c_cfg = tracks_cfg.get("checkpoint", DEFAULT_SCORING["tracks"]["checkpoint"])
        cap = int(c_cfg.get("max_scored_checkpoints_per_user_task", 2))
        seen = user_task_ckpt_counts[(gh, task_id)]
        user_task_ckpt_counts[(gh, task_id)] = seen + 1
        if seen >= cap:
            return 0
        # Require either >=1 proved helper declaration or >=1 documented dead-end / subgoal breakdown
        has_substance = (
            int(metrics.get("helper_declarations_proved", 0)) > 0
            or int(metrics.get("documented_dead_ends", 0)) > 0
            or int(metrics.get("remaining_subgoals_count", 0)) > 0
        )
        return int(c_cfg.get("base_points", 15)) if has_substance else 5

    if track == "review":
        r_cfg = tracks_cfg.get("review", DEFAULT_SCORING["tracks"]["review"])
        verdict = str(rec.get("review_verdict") or metrics.get("verdict") or "certified").lower()
        if verdict == "fault_found":
            return int(r_cfg.get("fault_found_points", 40))
        return int(r_cfg.get("certified_points", 15))

    if track == "audit":
        a_cfg = tracks_cfg.get("audit", DEFAULT_SCORING["tracks"]["audit"])
        return int(a_cfg.get("base_points", 20))

    is_fix = bool(metrics.get("is_fix_task"))

    if track == "literature":
        l_cfg = tracks_cfg.get("literature", DEFAULT_SCORING["tracks"]["literature"])
        if is_fix:
            return int(l_cfg.get("fix_points", 12))
        base = int(l_cfg.get("base_points", 10))
        bonus = int(l_cfg.get("per_item_bonus", 2)) * int(metrics.get("literature_items_extracted", 0))
        cap = int(l_cfg.get("max_points_per_submission", 25))
        return min(cap, base + bonus)

    if track == "statement":
        s_cfg = tracks_cfg.get("statement", DEFAULT_SCORING["tracks"]["statement"])
        if is_fix:
            return int(s_cfg.get("fix_points", 12))
        return int(s_cfg.get("base_points", 20))

    if track == "proof":
        p_cfg = tracks_cfg.get("proof", DEFAULT_SCORING["tracks"]["proof"])
        if is_fix:
            return int(p_cfg.get("fix_points", 20))
        depth = int(metrics.get("decomposition_depth", 0))
        if depth == 0 and task_id:
            try:
                _, _, tspec = find_task(task_id)
                depth = int(tspec.get("decomposition_depth", 0))
            except KeyError:
                depth = 0
        if depth >= 1:
            return int(p_cfg.get("split_sublemma_points", 25))
        if metrics.get("resumed_from_checkpoint"):
            return int(p_cfg.get("from_checkpoint_points", 35))
        return int(p_cfg.get("base_points", 50))

    if track == "extension":
        e_cfg = tracks_cfg.get("extension", DEFAULT_SCORING["tracks"]["extension"])
        if is_fix:
            return int(e_cfg.get("fix_points", 25))
        return int(e_cfg.get("base_points", 60))

    return 0


def build_scoreboard(output_md: Path = SCOREBOARD_MD, output_json: Path = SCOREBOARD_JSON) -> dict[str, Any]:
    scoring_cfg = load_yaml(SCORING_FILE, default=DEFAULT_SCORING) or DEFAULT_SCORING

    records: list[dict[str, Any]] = []
    if CONTRIBUTIONS_DIR.exists():
        for cpath in sorted(CONTRIBUTIONS_DIR.rglob("*.json")):
            rec = load_json(cpath)
            if isinstance(rec, dict) and rec.get("signature"):
                rec["_rel_path"] = cpath.relative_to(CONTRIBUTIONS_DIR.parent).as_posix()
                records.append(rec)

    records.sort(key=lambda r: str(r.get("created_at", "")))

    users: dict[str, dict[str, Any]] = {}
    models: dict[tuple[str, str], dict[str, Any]] = {}
    user_task_ckpts: dict[tuple[str, str], int] = defaultdict(int)

    for rec in records:
        sig = rec["signature"]
        gh = normalize_github_handle(str(sig.get("github", "unknown")))
        gh_key = gh.lower()
        model = str(sig.get("model", "unknown")).strip()
        effort = str(sig.get("reasoning_effort", "unknown")).strip().lower()
        track = "checkpoint" if rec.get("status") == "checkpoint" else str(rec.get("track", "proof"))
        pts = compute_submission_points(rec, scoring_cfg, user_task_ckpts)
        rec["_awarded_points"] = pts

        u = users.setdefault(
            gh_key,
            {
                "github": gh,
                "total_points": 0,
                "by_track": dict.fromkeys((*TRACKS, "proposal"), 0),
                "completed_tasks": 0,
                "checkpoints": 0,
                "reviews_done": 0,
                "faults_found": 0,
                "anomalies_approved": 0,
                "models_used": set(),
            },
        )
        u["total_points"] += pts
        if track in u["by_track"]:
            u["by_track"][track] += pts
        if rec.get("status") == "complete":
            u["completed_tasks"] += 1
            if track == "review":
                u["reviews_done"] += 1
                if str(rec.get("review_verdict") or (rec.get("metrics") or {}).get("verdict") or "") == "fault_found":
                    u["faults_found"] += 1
        else:
            u["checkpoints"] += 1
        u["models_used"].add(f"{model} ({effort})")

        m = models.setdefault(
            (model, effort),
            {
                "model": model,
                "reasoning_effort": effort,
                "total_points": 0,
                "by_track": dict.fromkeys((*TRACKS, "proposal"), 0),
                "completed_tasks": 0,
                "verified_proofs_and_extensions": 0,
                "reviews_done": 0,
                "faults_found": 0,
                "anomalies_approved": 0,
                "checkpoints": 0,
                "contributors": set(),
            },
        )
        m["total_points"] += pts
        if track in m["by_track"]:
            m["by_track"][track] += pts
        if rec.get("status") == "complete":
            m["completed_tasks"] += 1
            if track in ("proof", "extension"):
                m["verified_proofs_and_extensions"] += 1
            elif track == "review":
                m["reviews_done"] += 1
                if str(rec.get("review_verdict") or (rec.get("metrics") or {}).get("verdict") or "") == "fault_found":
                    m["faults_found"] += 1
        else:
            m["checkpoints"] += 1
        m["contributors"].add(gh)

    # Award admin-approved Paper-Anomaly Discovery Bounties (+25 pts default)!
    bounty_pts = int(
        (scoring_cfg.get("tracks", {}).get("audit") or DEFAULT_SCORING["tracks"]["audit"]).get(
            "discovery_bounty_points", 25
        )
    )
    awards = []
    anomaly_issues = set()
    anomaly_tasks = set()
    for tdir in list_topic_dirs():
        for apath in sorted((tdir / "anomalies").glob("*.yaml")):
            arec = load_yaml(apath, default={}) or {}
            if arec.get("status") != "approved":
                continue
            anomaly_issues.add(arec.get("github_issue"))
            anomaly_tasks.add(arec.get("spawned_task_id"))
            awards.append(("audit", bounty_pts, arec.get("discovered_by") or {}))

    # Only admin-curated task metadata can grant proposal credit. A split
    # proposal still counts once, and discovery awards take precedence.
    proposal_pts = int(scoring_cfg.get("approved_proposal_points", DEFAULT_SCORING["approved_proposal_points"]))
    proposals = {}
    for _, _, task in iter_all_tasks():
        proposal = task.get("approved_proposal")
        if not proposal:
            continue
        issue = proposal["issue"]
        if issue in anomaly_issues or task["id"] in anomaly_tasks:
            continue
        if issue in proposals:
            if proposals[issue] != proposal:
                raise ValueError(f"Conflicting attribution for proposal #{issue}")
            continue
        proposals[issue] = proposal
        awards.append(("proposal", proposal_pts, proposal))

    for category, points, dsig in awards:
        dgh = normalize_github_handle(str(dsig.get("github", "unknown")))
        dgh_key = dgh.lower()
        dmodel = str(dsig.get("model", "unknown")).strip()
        deffort = str(dsig.get("reasoning_effort", "unknown")).strip().lower()

        u = users.setdefault(
            dgh_key,
            {
                "github": dgh,
                "total_points": 0,
                "by_track": dict.fromkeys((*TRACKS, "proposal"), 0),
                "completed_tasks": 0,
                "checkpoints": 0,
                "reviews_done": 0,
                "faults_found": 0,
                "anomalies_approved": 0,
                "models_used": set(),
            },
        )
        u["total_points"] += points
        u["by_track"][category] += points
        if category == "audit":
            u["anomalies_approved"] += 1
        u["models_used"].add(f"{dmodel} ({deffort})")

        m = models.setdefault(
            (dmodel, deffort),
            {
                "model": dmodel,
                "reasoning_effort": deffort,
                "total_points": 0,
                "by_track": dict.fromkeys((*TRACKS, "proposal"), 0),
                "completed_tasks": 0,
                "verified_proofs_and_extensions": 0,
                "reviews_done": 0,
                "faults_found": 0,
                "anomalies_approved": 0,
                "checkpoints": 0,
                "contributors": set(),
            },
        )
        m["total_points"] += points
        m["by_track"][category] += points
        if category == "audit":
            m["anomalies_approved"] += 1
        m["contributors"].add(dgh)

    ranked_users = sorted(
        users.values(),
        key=lambda x: (-x["total_points"], -x["completed_tasks"], x["github"].lower()),
    )
    ranked_models = sorted(
        models.values(),
        key=lambda x: (-x["total_points"], -x["verified_proofs_and_extensions"], x["model"].lower()),
    )

    # Topic summary
    topic_rows: list[dict[str, Any]] = []
    for tdir in list_topic_dirs():
        tcfg = load_yaml(tdir / "topic.yaml", default={}) or {}
        tasks = iter_all_tasks(tdir.name)
        counts = {
            "open": 0,
            "blocked": 0,
            "claimed": 0,
            "checkpointed": 0,
            "decomposed": 0,
            "pending_review": 0,
            "needs_fix": 0,
            "completed": 0,
        }
        for _, _, sp in tasks:
            st, _ = effective_task_status(tdir, sp, check_github=False)
            counts[st] = counts.get(st, 0) + 1
        topic_rows.append(
            {
                "id": tdir.name,
                "title": tcfg.get("title", tdir.name),
                "total_tasks": len(tasks),
                **counts,
            }
        )

    generated_at = utc_now_iso()
    md: list[str] = [
        "# LeanHEP Citizen Science Scoreboard",
        "",
        "Multi-track leaderboard tracking verified literature digestion, formal Lean 4 statements, "
        "token-budget checkpoints, kernel-verified proofs, and mathematical extensions.",
        "",
        "Every contribution is signed with **GitHub handle**, **AI model**, and **reasoning effort**.",
        "",
        "---",
        "",
        "## 1. Citizen Scientists Leaderboard",
        "",
    ]

    if not ranked_users:
        md.append("_No merged contributions yet. Run `./leanhep-cli onboard` and `./leanhep-cli tasks list` to claim the first micro-task!_")
    else:
        md.append("| Rank | Contributor | Total Pts | Lit | Stmt | Ckpt | Proof | Ext | Rev | Audit/Bounty | Proposals | Faults & Anomalies | Tasks Done |")
        md.append("| :---: | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |")
        for idx, u in enumerate(ranked_users, start=1):
            bt = u["by_track"]
            gh = u["github"]
            md.append(
                f"| {idx} | [@{gh}](https://github.com/{gh}) | **{u['total_points']}** | "
                f"{bt['literature']} | {bt['statement']} | {bt['checkpoint']} | {bt['proof']} | {bt['extension']} | "
                f"{bt['review']} | {bt['audit']} | {bt['proposal']} | {u['faults_found'] + u['anomalies_approved']} | {u['completed_tasks']} |"
            )
    md.append("")

    history_root = output_md.parent
    has_history = output_json == history_root / "scoreboard" / "summary.json"
    if has_history and write_history(history_root, ranked_users):
        md.append("![Contributor score history, one step per score change](scoreboard/history.svg)")
        md.append("")
        md.append(
            "Each step marks a score change. Awards published together share a step. "
            "[Score history (CSV)](scoreboard/history.csv)"
        )
        md.append("")

    if proposals:
        md.append(f"Approved proposals earn {proposal_pts} points each. Paper anomalies are scored separately.")
        md.append("")
        for issue, proposal in sorted(proposals.items()):
            md.append(f"- [#{issue}](../../issues/{issue}) by @{proposal['github']}")
        md.append("")

    md.append("## 2. AI Models & Reasoning-Effort Leaderboard")
    md.append("")
    if not ranked_models:
        md.append("_Model performance statistics will appear automatically once signed contributions are merged._")
    else:
        md.append("| Rank | Model | Reasoning Effort | Total Pts | Proofs & Extensions | Reviews (`Faults Caught`) | Checkpoints | Contributors |")
        md.append("| :---: | :--- | :---: | :---: | :---: | :---: | :---: | :---: |")
        for idx, m in enumerate(ranked_models, start=1):
            md.append(
                f"| {idx} | `{sanitize_md_table_cell(m['model'])}` | `{sanitize_md_table_cell(m['reasoning_effort'])}` | **{m['total_points']}** | "
                f"{m['verified_proofs_and_extensions']} | {m['reviews_done']} (`{m['faults_found']}`) | "
                f"{m['checkpoints']} | {len(m['contributors'])} |"
            )
    md.append("")

    if has_history and write_provider_history(history_root, ranked_models):
        md.append("![AI provider score history, one step per score change](scoreboard/provider-history.svg)")
        md.append("")
        md.append(
            "Points are grouped by the company that developed each model, across all versions and reasoning efforts. "
            "They reflect how much each provider's models were used, not only how well they performed. "
            "[Provider score history (CSV)](scoreboard/provider-history.csv)"
        )
        md.append("")

    md.append("## 3. Active Research Topics")
    md.append("")
    if not topic_rows:
        md.append("_No active research topics configured yet. Admins can create topics via `./leanhep-cli admin add-topic`._")
    else:
        md.append("| Topic | Open | Blocked | Pending Audit | Needs Fix | Audited & Done | Report |")
        md.append("| :--- | :---: | :---: | :---: | :---: | :---: | :--- |")
        for tr in topic_rows:
            md.append(
                f"| **{sanitize_md_table_cell(tr['title'])}** (`{tr['id']}`) | {tr['open']} | {tr['blocked']} | {tr['pending_review']} | "
                f"{tr['needs_fix']} | {tr['completed']} / {tr['total_tasks']} | [REPORT.md](topics/{tr['id']}/REPORT.md) |"
            )
    md.append("")

    md.append("## 4. Recent Signed Contributions")
    md.append("")
    if not records:
        md.append("_No signed contributions recorded yet._")
    else:
        md.append("| Date (UTC) | Contributor | Model (`Effort`) | Task | Track | Pts | Summary |")
        md.append("| :--- | :--- | :--- | :--- | :--- | :---: | :--- |")
        for rec in reversed(records[-20:]):
            sig = rec["signature"]
            gh = normalize_github_handle(str(sig.get("github", "?")))
            md.append(
                f"| `{rec.get('created_at', '')}` | @{gh} | `{sanitize_md_table_cell(sig.get('model', '?'))}` (`{sanitize_md_table_cell(sig.get('reasoning_effort', '?'))}`) | "
                f"`{rec.get('task_id')}` | `{rec.get('track')}` ({rec.get('status')}) | "
                f"+{rec.get('_awarded_points', 0)} | {sanitize_md_table_cell(rec.get('summary', ''))} |"
            )
    md.append("")

    output_md.write_text("\n".join(md), encoding="utf-8")

    serializable_users = [
        {**u, "models_used": sorted(u["models_used"])}
        for u in ranked_users
    ]
    serializable_models = [
        {**m, "contributors": sorted(m["contributors"])}
        for m in ranked_models
    ]
    summary_payload = {
        "generated_at": generated_at,
        "total_contributions": len(records),
        "users": serializable_users,
        "models": serializable_models,
        "topics": topic_rows,
    }
    dump_json(summary_payload, output_json)
    return summary_payload
