"""Markdown progress and traceability report generator linking Inspire+LaTeX to Lean 4 code."""

from __future__ import annotations

import os
import re
from pathlib import Path
from typing import Any

from .constants import CONTRIBUTIONS_DIR, REPO_ROOT
from .datafmt import load_json, load_yaml, sanitize_md_table_cell
from .latex import list_topic_dirs, resolve_topic_dir
from .session import utc_now_iso
from .tasks import effective_task_status, iter_all_tasks, load_task_checkpoints

STATUS_BADGE = {
    "extracted": "📄 Extracted",
    "encoded_as_hypothesis": "⚙️ Hypothesis Field",
    "defined": "📐 Defined",
    "statement_ready": "🔵 Formal Statement",
    "checkpointed": "🟡 Checkpointed",
    "partially_proved": "🌗 Partially Proved",
    "proved": "🟠 Proved (Pending Audit)",
    "audited": "✅ Audited Proof",
    "extended": "🧪 Extended",
}

TASK_BADGE = {
    "open": "⚪ Open",
    "blocked": "🔒 Blocked",
    "claimed": "🟠 Claimed",
    "checkpointed": "🟡 Checkpointed",
    "decomposed": "🔀 Split into Sub-Tasks",
    "pending_review": "🔍 Pending Adversarial Audit",
    "needs_fix": "🚨 Fault Found (Needs Fix)",
    "completed": "✅ Audited & Completed",
}


_LAST_GENERATED_RE = re.compile(r"^- \*\*Last Generated:\*\*.*$", re.MULTILINE)


def _find_decl_line(rel_lean_path: str, decl_name: str) -> int | None:
    fpath = REPO_ROOT / rel_lean_path
    if not fpath.is_file():
        return None
    short_name = decl_name.rsplit(".", 1)[-1]
    pat = re.compile(rf"\b(?:theorem|lemma|def|structure|abbrev)\s+(?:[A-Za-z0-9_']+\.)*{re.escape(short_name)}\b")
    for idx, line in enumerate(fpath.read_text(encoding="utf-8").splitlines(), start=1):
        if pat.search(line):
            return idx
    return None


def _rel_link(from_dir: Path, target_rel_repo: str, line: int | None = None) -> str:
    target_abs = REPO_ROOT / target_rel_repo
    rel = Path(os.path.relpath(target_abs, start=from_dir)).as_posix()
    if line is not None:
        return f"{rel}#L{line}"
    return rel


def generate_topic_report(topic_query: str) -> Path:
    topic_dir = resolve_topic_dir(topic_query)
    topic_cfg = load_yaml(topic_dir / "topic.yaml", default={}) or {}
    lit_dir = topic_dir / "literature"
    lock_data = load_json(lit_dir / "sources.lock.json", default={"papers": {}}) or {"papers": {}}

    # Collect papers & extracted literature artifacts
    papers_meta: list[dict[str, Any]] = []
    all_claims: list[tuple[Path, dict[str, Any]]] = []
    if lit_dir.is_dir():
        for pdir in sorted(d for d in lit_dir.iterdir() if d.is_dir()):
            meta = load_json(pdir / "metadata.json", default={}) or {}
            if meta:
                papers_meta.append(meta)
            claims_path = pdir / "claims.yaml"
            if claims_path.exists():
                doc = load_yaml(claims_path, default={}) or {}
                for it in doc.get("items", []):
                    all_claims.append((claims_path, it))

    # Collect tasks & checkpoints
    tasks_info = iter_all_tasks(topic_dir.name)
    task_counts = {
        "open": 0,
        "blocked": 0,
        "claimed": 0,
        "checkpointed": 0,
        "decomposed": 0,
        "pending_review": 0,
        "needs_fix": 0,
        "completed": 0,
    }
    for _, _, spec in tasks_info:
        st, _ = effective_task_status(topic_dir, spec, check_github=False)
        task_counts[st] = task_counts.get(st, 0) + 1

    # Collect signed contributions for this topic
    topic_contribs: list[dict[str, Any]] = []
    if CONTRIBUTIONS_DIR.exists():
        for cpath in sorted(CONTRIBUTIONS_DIR.rglob("*.json"), reverse=True):
            rec = load_json(cpath, default={}) or {}
            if rec.get("topic") == topic_dir.name:
                topic_contribs.append(rec)

    lines: list[str] = []
    lines.append(f"# Research Topic Report: {topic_cfg.get('title', topic_dir.name)}")
    lines.append("")
    lines.append(f"- **Topic ID:** `{topic_dir.name}`")
    lines.append(f"- **Status:** `{topic_cfg.get('status', 'active')}`")
    lines.append(f"- **Last Generated:** `{utc_now_iso()}`")
    lines.append("")
    if topic_cfg.get("description"):
        lines.append(str(topic_cfg["description"]).strip())
        lines.append("")

    # Section 1: Summary Metrics
    eq_count = sum(1 for _, c in all_claims if c.get("kind") == "equation")
    assump_count = sum(1 for _, c in all_claims if c.get("kind") == "assumption")
    limit_count = sum(1 for _, c in all_claims if c.get("kind") == "validity_limit")
    claim_count = sum(1 for _, c in all_claims if c.get("kind") in ("claim", "definition", "extension"))
    partially_proved_claims = sum(1 for _, c in all_claims if c.get("formalization_status") == "partially_proved")
    proved_pending_claims = sum(1 for _, c in all_claims if c.get("formalization_status") == "proved")
    audited_claims = sum(1 for _, c in all_claims if c.get("formalization_status") in ("audited", "extended"))

    lines.append("## 1. Progress Snapshot")
    lines.append("")
    lines.append("| Metric | Count |")
    lines.append("| :--- | :---: |")
    lines.append(f"| Locked Source Papers (InspireHEP / arXiv) | {len(lock_data.get('papers', {}))} |")
    lines.append(f"| Extracted Equations (`EQ`) | {eq_count} |")
    lines.append(f"| Explicit Physical Assumptions (`ASSUMP`) | {assump_count} |")
    lines.append(f"| Validity Limits (`LIMIT`) | {limit_count} |")
    lines.append(f"| Formal Claims, Definitions & Extensions | {claim_count} |")
    lines.append(f"| Partially Proved Claims | {partially_proved_claims} |")
    lines.append(f"| Proved Claims (Pending Audit) | {proved_pending_claims} |")
    lines.append(f"| Adversarially Audited / Extended Claims | {audited_claims} |")
    lines.append(
        f"| Micro-Tasks (`Open / Blocked / Pending Audit / Needs Fix / Audited`) | "
        f"`{task_counts.get('open', 0)} / {task_counts.get('blocked', 0)} / {task_counts.get('pending_review', 0)} / "
        f"{task_counts.get('needs_fix', 0)} / {task_counts.get('completed', 0)}` |"
    )
    lines.append("")

    # Section 2: Seed Literature
    lines.append("## 2. Locked Literature Sources")
    lines.append("")
    if not papers_meta:
        lines.append("_No papers fetched yet. Run `./leanhep-cli lit fetch <arxiv_id> --topic " + topic_dir.name + "`._")
    else:
        lines.append("| Inspire Key | arXiv Version | Title | Citations |")
        lines.append("| :--- | :--- | :--- | :---: |")
        for pm in papers_meta:
            ikey = pm.get("inspire_key", "?")
            iurl = pm.get("inspire_url") or f"https://inspirehep.net/literature?q=texkeys:{ikey}"
            eprint = pm.get("arxiv_eprint") or pm.get("arxiv_id") or "-"
            aurl = f"https://arxiv.org/abs/{eprint}" if eprint != "-" else "#"
            title = sanitize_md_table_cell(pm.get("title", ""))
            cites = pm.get("citation_count", 0)
            lines.append(f"| [`{ikey}`]({iurl}) | [`{eprint}`]({aurl}) | {title} | {cites} |")
    lines.append("")

    # Section 3: Literature <-> Lean Traceability Matrix
    lines.append("## 3. Literature-to-Lean Traceability Matrix")
    lines.append("")
    if not all_claims:
        lines.append("_No equations, assumptions, or validity limits recorded yet._")
    else:
        stale_extracted = [
            str(it.get("id", "?"))
            for _, it in all_claims
            if str(it.get("formalization_status", "extracted")) == "extracted" and (it.get("lean_refs") or [])
        ]
        if stale_extracted:
            sample = ", ".join(f"`{cid}`" for cid in stale_extracted[:10])
            more = f" (+{len(stale_extracted) - 10} more)" if len(stale_extracted) > 10 else ""
            lines.append(
                f"> **Status-drift note:** {len(stale_extracted)} item(s) remain `extracted` despite carrying `lean_refs`: "
                f"{sample}{more}. Reassess `formalization_status` in `claims.yaml`."
            )
            lines.append("")
        lines.append("| ID | Kind | Paper & LaTeX Line | Assumptions & Limits | Lean Code | Status | Signed By |")
        lines.append("| :--- | :--- | :--- | :--- | :--- | :--- | :--- |")
        for cpath, item in all_claims:
            iid = item.get("id", "?")
            kind = item.get("kind", "?")
            sref = item.get("source_ref") or {}
            ikey = item.get("inspire_key", "?")
            tex_coord = f"{ikey} (`{sref.get('file', '?')}:L{sref.get('line_start', '?')}-L{sref.get('line_end', '?')}`)"
            claims_rel = _rel_link(topic_dir, cpath.relative_to(REPO_ROOT).as_posix())
            lit_link = f"[{tex_coord}]({claims_rel})"

            deps = (item.get("assumptions") or []) + (item.get("validity_limits") or [])
            deps_str = ", ".join(f"`{d}`" for d in deps) if deps else "—"

            lean_links: list[str] = []
            for lref in item.get("lean_refs") or []:
                lfile = lref.get("file", "")
                ldecl = lref.get("declaration", "")
                lineno = _find_decl_line(lfile, ldecl) if lfile and ldecl else None
                href = _rel_link(topic_dir, lfile, lineno) if lfile else "#"
                short_decl = ldecl.rsplit(".", 1)[-1] if ldecl else Path(lfile).name
                lean_links.append(f"[`{short_decl}`]({href})")
            lean_col = "<br>".join(lean_links) if lean_links else "—"

            st_raw = str(item.get("formalization_status", "extracted"))
            badge = STATUS_BADGE.get(st_raw, st_raw)

            sig = item.get("extracted_by") or {}
            sig_str = f"@{sig.get('github', '?')} (`{sig.get('model', '?')}`, `{sig.get('reasoning_effort', '?')}`)"
            lines.append(f"| `{iid}` | `{kind}` | {lit_link} | {deps_str} | {lean_col} | {badge} | {sig_str} |")
    lines.append("")

    # Section 4: Micro-Tasks & Active Partial Checkpoints
    lines.append("## 4. Micro-Tasks & Partial Checkpoints")
    lines.append("")
    if not tasks_info:
        lines.append("_No tasks queued for this topic yet._")
    else:
        lines.append("| Task ID | Track | Budget | Status | Target Files | Latest Checkpoint Note |")
        lines.append("| :--- | :--- | :---: | :--- | :--- | :--- |")
        for _, fpath, spec in tasks_info:
            tid = str(spec["id"])
            st, meta = effective_task_status(topic_dir, spec, check_github=False)
            tlink = _rel_link(topic_dir, fpath.relative_to(REPO_ROOT).as_posix())
            tfiles = ", ".join(
                f"[`{Path(tf).name}`]({_rel_link(topic_dir, tf)})"
                for tf in (spec.get("target_files") or [])
            ) or "—"
            latest_ck = meta.get("latest_checkpoint")
            ck_note = "—"
            if latest_ck:
                cksig = latest_ck.get("signature") or {}
                ck_note = (
                    f"{sanitize_md_table_cell(latest_ck.get('summary', ''))} "
                    f"_(@{cksig.get('github', '?')}, `{sanitize_md_table_cell(cksig.get('model', '?'))}`)_"
                )
            badge = TASK_BADGE.get(st, st)
            if meta["unmet_dependencies"]:
                badge += " (waits for " + ", ".join(f"`{d}`" for d in meta["unmet_dependencies"]) + ")"
            lines.append(
                f"| [`{tid}`]({tlink}) | `{spec.get('track')}` | `{spec.get('budget_tier', 'micro')}` | "
                f"{badge} | {tfiles} | {ck_note} |"
            )

            # Also emit detailed per-task report when checkpoints exist
            ckpts = load_task_checkpoints(topic_dir, tid)
            if ckpts:
                _write_task_checkpoint_report(topic_dir, spec, ckpts)
    lines.append("")

    # Section 5: Adversarial Reviews Log
    rev_dir = topic_dir / "reviews"
    topic_reviews: list[tuple[Path, dict[str, Any]]] = []
    if rev_dir.is_dir():
        for rpath in sorted(rev_dir.glob("*.yaml"), reverse=True):
            rrec = load_yaml(rpath, default={}) or {}
            if rrec:
                topic_reviews.append((rpath, rrec))

    lines.append("## 5. Independent Adversarial Reviews")
    lines.append("")
    if not topic_reviews:
        lines.append("_No adversarial reviews merged yet. Claim an open `R...` review task to audit a submitted contribution!_")
    else:
        lines.append("| Review ID | Target Task | Verdict | Witness / Counterexample | Reviewer (`Model`, `Effort`) | Summary |")
        lines.append("| :--- | :--- | :--- | :--- | :--- | :--- |")
        for rpath, rrec in topic_reviews:
            rid = rrec.get("review_task_id", rpath.stem)
            rlink = _rel_link(topic_dir, rpath.relative_to(REPO_ROOT).as_posix())
            vraw = str(rrec.get("verdict", ""))
            fcat = rrec.get("fault_category")
            vbadge = "✅ Certified" if vraw == "certified" else f"🚨 Fault (`{fcat}`)"
            wf = rrec.get("witness_file")
            wcol = f"[`{Path(wf).name}`]({_rel_link(topic_dir, wf)})" if wf else "—"
            rsig = rrec.get("reviewer") or {}
            rwho = f"@{rsig.get('github', '?')} (`{rsig.get('model', '?')}`, `{rsig.get('reasoning_effort', '?')}`)"
            lines.append(
                f"| [`{rid}`]({rlink}) | `{rrec.get('reviewed_task_id')}` | {vbadge} | {wcol} | "
                f"{rwho} | {sanitize_md_table_cell(rrec.get('summary', ''))} |"
            )
    lines.append("")

    # Section 5b: Discovered Paper Anomalies & Follow-Up Proposals
    anom_dir = topic_dir / "anomalies"
    topic_anoms: list[tuple[Path, dict[str, Any]]] = []
    if anom_dir.is_dir():
        for apath in sorted(anom_dir.glob("*.yaml"), reverse=True):
            arec = load_yaml(apath, default={}) or {}
            if arec:
                topic_anoms.append((apath, arec))

    lines.append("## 6. Discovered Paper Anomalies & Follow-Up Proposals")
    lines.append("")
    if not topic_anoms:
        lines.append(
            "_No paper-level anomalies proposed yet. Run `./leanhep-cli audit lint --topic "
            + topic_dir.name
            + "` or `./leanhep-cli audit fuzz` to probe precondition failure loci (even on already-certified tasks!)._"
        )
    else:
        lines.append("| Anomaly ID | Kind | Source Task / Claims | Status | Discoverer (`Model`, `Effort`) | Title |")
        lines.append("| :--- | :--- | :--- | :--- | :--- | :--- |")
        for apath, arec in topic_anoms:
            aid = arec.get("id", apath.stem)
            alink = _rel_link(topic_dir, apath.relative_to(REPO_ROOT).as_posix())
            st = arec.get("status", "proposed")
            spawned = arec.get("spawned_task_id")
            sbadge = (
                f"🏆 Approved → `{spawned}`"
                if st == "approved"
                else ("💡 Proposed" if st == "proposed" else f"⚪ {st}")
            )
            src_parts = []
            if arec.get("source_task_id"):
                src_parts.append(f"`{arec['source_task_id']}`")
            for cid in arec.get("claim_ids") or []:
                src_parts.append(f"`{cid}`")
            dsig = arec.get("discovered_by") or {}
            dwho = f"@{dsig.get('github', '?')} (`{dsig.get('model', '?')}`, `{dsig.get('reasoning_effort', '?')}`)"
            lines.append(
                f"| [`{aid}`]({alink}) | `{arec.get('kind')}` | {', '.join(src_parts) or '—'} | "
                f"{sbadge} | {dwho} | {sanitize_md_table_cell(arec.get('title', ''))} |"
            )
    lines.append("")

    # Section 7: Signed Contributions Log
    lines.append("## 7. Recent Signed Contributions")
    lines.append("")
    if not topic_contribs:
        lines.append("_No contributions merged for this topic yet._")
    else:
        lines.append("| Timestamp | Task | Track | Status | Contributor | Model (`Effort`) | Summary |")
        lines.append("| :--- | :--- | :--- | :--- | :--- | :--- | :--- |")
        for rec in topic_contribs[:25]:
            sig = rec.get("signature") or {}
            lines.append(
                f"| `{rec.get('created_at', '')}` | `{rec.get('task_id')}` | `{rec.get('track')}` | "
                f"`{rec.get('status')}` | @{sig.get('github', '?')} | "
                f"`{sanitize_md_table_cell(sig.get('model', '?'))}` (`{sanitize_md_table_cell(sig.get('reasoning_effort', '?'))}`) | "
                f"{sanitize_md_table_cell(rec.get('summary', ''))} |"
            )
    lines.append("")

    report_path = topic_dir / "REPORT.md"
    text = "\n".join(lines)
    previous = report_path.read_text(encoding="utf-8") if report_path.exists() else ""
    # Keep the old file, and its timestamp, when nothing else changed.
    if _LAST_GENERATED_RE.sub("", previous) != _LAST_GENERATED_RE.sub("", text):
        report_path.write_text(text, encoding="utf-8")
    return report_path


def _write_task_checkpoint_report(
    topic_dir: Path,
    spec: dict[str, Any],
    checkpoints: list[dict[str, Any]],
) -> Path:
    tid = str(spec["id"])
    out_dir = topic_dir / "reports"
    out_dir.mkdir(parents=True, exist_ok=True)
    out_path = out_dir / f"{tid}.md"

    lines = [
        f"# Partial Progress & Checkpoint Log: `{tid}` — {spec.get('title', '')}",
        "",
        f"- **Track:** `{spec.get('track')}` | **Budget Tier:** `{spec.get('budget_tier', 'micro')}`",
        f"- **Total Checkpoints:** {len(checkpoints)}",
        "",
    ]
    for idx, ck in enumerate(checkpoints, start=1):
        sig = ck.get("signature") or {}
        lines.append(
            f"## Checkpoint {idx} — `{ck.get('created_at', '')}` "
            f"by @{sig.get('github', '?')} (`{sig.get('model', '?')}`, effort `{sig.get('reasoning_effort', '?')}`)"
        )
        lines.append("")
        lines.append(str(ck.get("summary", "")).strip())
        lines.append("")
        if ck.get("completed_declarations"):
            lines.append("**Completed / Verified Items:**")
            for c in ck["completed_declarations"]:
                lines.append(f"- `{c}`")
            lines.append("")
        if ck.get("remaining_subgoals"):
            lines.append("**Remaining Subgoals (`sorry`s to close):**")
            for r in ck["remaining_subgoals"]:
                lines.append(f"- `{r}`")
            lines.append("")
        if ck.get("failed_approaches"):
            lines.append("**Dead-Ends Tried (Do NOT Repeat):**")
            for fa in ck["failed_approaches"]:
                lines.append(f"- {fa}")
            lines.append("")

    out_path.write_text("\n".join(lines), encoding="utf-8")
    return out_path


def generate_all_reports() -> list[Path]:
    return [generate_topic_report(d.name) for d in list_topic_dirs()]
