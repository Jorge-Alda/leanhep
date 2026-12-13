"""Markdown progress and traceability report generator linking Inspire+LaTeX to Lean 4 code."""

from __future__ import annotations

import os
import re
from pathlib import Path
from typing import Any

from .constants import CONTRIBUTIONS_DIR, REPO_ROOT
from .datafmt import load_json, load_yaml
from .latex import list_topic_dirs, resolve_topic_dir
from .session import utc_now_iso
from .tasks import effective_task_status, iter_all_tasks, load_task_checkpoints

STATUS_BADGE = {
    "extracted": "📄 Extracted",
    "statement_ready": "🔵 Formal Statement",
    "checkpointed": "🟡 Checkpointed",
    "proved": "✅ Verified Proof",
    "extended": "🧪 Extended",
}

TASK_BADGE = {
    "open": "⚪ Open",
    "claimed": "🟠 Claimed",
    "checkpointed": "🟡 Checkpointed",
    "decomposed": "🔀 Split into Sub-Tasks",
    "completed": "✅ Completed",
}


def _find_decl_line(rel_lean_path: str, decl_name: str) -> int | None:
    fpath = REPO_ROOT / rel_lean_path
    if not fpath.is_file():
        return None
    short_name = decl_name.rsplit(".", 1)[-1]
    pat = re.compile(rf"\b(?:theorem|lemma|def|structure|abbrev)\s+{re.escape(short_name)}\b")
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
    task_counts = {"open": 0, "claimed": 0, "checkpointed": 0, "decomposed": 0, "completed": 0}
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
    proved_claims = sum(1 for _, c in all_claims if c.get("formalization_status") in ("proved", "extended"))

    lines.append("## 1. Progress Snapshot")
    lines.append("")
    lines.append("| Metric | Count |")
    lines.append("| :--- | :---: |")
    lines.append(f"| Locked Source Papers (InspireHEP / arXiv) | {len(lock_data.get('papers', {}))} |")
    lines.append(f"| Extracted Equations (`EQ`) | {eq_count} |")
    lines.append(f"| Explicit Physical Assumptions (`ASSUMP`) | {assump_count} |")
    lines.append(f"| Validity Limits (`LIMIT`) | {limit_count} |")
    lines.append(f"| Formal Claims, Definitions & Extensions | {claim_count} |")
    lines.append(f"| Kernel-Verified / Extended Claims | {proved_claims} |")
    lines.append(
        f"| Micro-Tasks (`Open / Checkpointed / Completed`) | "
        f"`{task_counts.get('open', 0)} / {task_counts.get('checkpointed', 0)} / {task_counts.get('completed', 0)}` |"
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
            title = str(pm.get("title", "")).replace("|", "\\|")
            cites = pm.get("citation_count", 0)
            lines.append(f"| [`{ikey}`]({iurl}) | [`{eprint}`]({aurl}) | {title} | {cites} |")
    lines.append("")

    # Section 3: Literature <-> Lean Traceability Matrix
    lines.append("## 3. Literature-to-Lean Traceability Matrix")
    lines.append("")
    if not all_claims:
        lines.append("_No equations, assumptions, or validity limits recorded yet._")
    else:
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
                    f"{str(latest_ck.get('summary', '')).replace('|', '/')} "
                    f"_(@{cksig.get('github', '?')}, `{cksig.get('model', '?')}`)_"
                )
            lines.append(
                f"| [`{tid}`]({tlink}) | `{spec.get('track')}` | `{spec.get('budget_tier', 'micro')}` | "
                f"{TASK_BADGE.get(st, st)} | {tfiles} | {ck_note} |"
            )

            # Also emit detailed per-task report when checkpoints exist
            ckpts = load_task_checkpoints(topic_dir, tid)
            if ckpts:
                _write_task_checkpoint_report(topic_dir, spec, ckpts)
    lines.append("")

    # Section 5: Signed Contributions Log
    lines.append("## 5. Recent Signed Contributions")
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
                f"`{sig.get('model', '?')}` (`{sig.get('reasoning_effort', '?')}`) | "
                f"{str(rec.get('summary', '')).replace('|', '/')} |"
            )
    lines.append("")

    report_path = topic_dir / "REPORT.md"
    report_path.write_text("\n".join(lines), encoding="utf-8")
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
