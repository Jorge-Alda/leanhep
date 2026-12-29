"""Automatic `sorry` -> micro-task harvester with anti-farming safeguards.

Handles three lifecycle transitions (typically invoked on merge to `main` and by admins):
1. Completed `statement` tasks -> spawns 1 `track: proof` micro-task per `sorry` theorem.
2. Checkpointed `proof`/`extension` tasks -> if the main target theorem is now `sorry`-free in its
   own body and factored into 2..MAX_AUTO_SUBTASKS_PER_CHECKPOINT helper `sorry` lemmas (within
   `MAX_SORRY_DECOMPOSITION_DEPTH`), splits them into parallel child `proof` micro-tasks and marks
   the parent task `decomposed`. (Single-`sorry` checkpoints stay on the existing task to prevent
   1-to-1 wrapper farming.)
3. `decomposed` parent tasks whose child tasks are all completed -> audits `#print axioms` on the
   parent theorem and auto-transitions the parent task to `completed`.
"""

from __future__ import annotations

import re
import subprocess
from pathlib import Path
from typing import Any

from .admin import sync_topic_issues_to_github
from .constants import (
    MAX_AUTO_SUBTASKS_PER_CHECKPOINT,
    MAX_SORRY_DECOMPOSITION_DEPTH,
    REPO_ROOT,
)
from .datafmt import dump_yaml, load_yaml
from .latex import list_topic_dirs, resolve_topic_dir
from .onboard import augmented_env
from .tasks import (
    collect_task_authors,
    collect_task_models,
    effective_task_status,
    has_completed_contribution,
    iter_all_tasks,
    load_task_checkpoints,
)
from .workspaces import package_path
from .verify import check_lean_axioms, compile_lean_files, module_name_from_path


def strip_lean_comments_and_strings(src: str) -> str:
    """Replace Lean comments (`-- ...`, nested `/- ... -/`) and string literals with spaces, preserving newlines."""
    out: list[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    in_line_comment = False
    in_string = False

    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""

        if in_line_comment:
            if ch == "\n":
                in_line_comment = False
                out.append("\n")
            else:
                out.append(" ")
            i += 1
            continue

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.extend((" ", " "))
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.extend((" ", " "))
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue

        if in_string:
            if ch == "\\" and i + 1 < n:
                out.extend((" ", "\n" if nxt == "\n" else " "))
                i += 2
            elif ch == '"':
                in_string = False
                out.append(" ")
                i += 1
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue

        # Normal code state
        if ch == "-" and nxt == "-":
            in_line_comment = True
            out.extend((" ", " "))
            i += 2
        elif ch == "/" and nxt == "-":
            block_depth = 1
            out.extend((" ", " "))
            i += 2
        elif ch == '"':
            in_string = True
            out.append(" ")
            i += 1
        else:
            out.append(ch)
            i += 1

    return "".join(out)


_TOKEN_RE = re.compile(
    r"(?P<ns>^\s*namespace\s+(?P<ns_name>[A-Za-z0-9_.']+))|"
    r"(?P<sec>^\s*(?:noncomputable\s+)?section(?:\s+(?P<sec_name>[A-Za-z0-9_.']+))?\s*$)|"
    r"(?P<end>^\s*end(?:\s+(?P<end_name>[A-Za-z0-9_.']+))?\s*$)|"
    r"(?P<decl>^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+|unsafe\s+|partial\s+)*"
    r"(?P<decl_kind>theorem|lemma|def|abbrev|instance)\s+(?P<decl_name>[A-Za-z0-9_']+(?:\.[A-Za-z0-9_']+)*))",
    re.MULTILINE,
)


def parse_lean_declarations(rel_lean_path: str) -> list[dict[str, Any]]:
    """Parse declarations in a Lean file with namespace qualification and comment-safe `sorry` detection."""
    fpath = REPO_ROOT / rel_lean_path
    if not fpath.is_file():
        return []

    raw = fpath.read_text(encoding="utf-8")
    cleaned = strip_lean_comments_and_strings(raw)

    # Precompute line start offsets for 1-based line calculation
    line_offsets = [0]
    for idx, ch in enumerate(cleaned):
        if ch == "\n":
            line_offsets.append(idx + 1)

    def offset_to_line(pos: int) -> int:
        lo, hi = 0, len(line_offsets) - 1
        while lo <= hi:
            mid = (lo + hi) // 2
            if line_offsets[mid] <= pos:
                lo = mid + 1
            else:
                hi = mid - 1
        return hi + 1

    # Scope stack entries: ("namespace", ["A", "B"]) or ("section", ["S"])
    scopes: list[tuple[str, list[str]]] = []
    decls_raw: list[dict[str, Any]] = []

    tokens = list(_TOKEN_RE.finditer(cleaned))
    for idx, m in enumerate(tokens):
        if m.group("ns"):
            parts = [p for p in m.group("ns_name").split(".") if p]
            scopes.append(("namespace", parts))
        elif m.group("sec"):
            sname = m.group("sec_name")
            scopes.append(("section", [sname] if sname else []))
        elif m.group("end"):
            ename = m.group("end_name")
            if scopes:
                if not ename:
                    scopes.pop()
                else:
                    end_parts = [p for p in ename.split(".") if p]
                    # Pop matching namespace/section frames
                    while scopes:
                        kind, parts = scopes.pop()
                        if len(parts) >= len(end_parts) and parts[-len(end_parts) :] == end_parts:
                            rem = parts[: -len(end_parts)]
                            if rem:
                                scopes.append((kind, rem))
                            break
                        end_parts = end_parts[: max(0, len(end_parts) - len(parts))]
                        if not end_parts:
                            break
        elif m.group("decl"):
            dkind = m.group("decl_kind")
            dname = m.group("decl_name")
            if dname.startswith("_root_."):
                full_name = dname[len("_root_.") :]
            else:
                ns_prefix = [p for kind, parts in scopes if kind == "namespace" for p in parts]
                full_name = ".".join(ns_prefix + [dname]) if ns_prefix else dname
            short_name = full_name.rsplit(".", 1)[-1]
            body_start = m.start()
            body_end = tokens[idx + 1].start() if idx + 1 < len(tokens) else len(cleaned)
            snippet = cleaned[body_start:body_end]
            has_sorry = bool(re.search(r"\bsorry\b", snippet))
            raw_Idents = set(re.findall(r"[A-Za-z0-9_.']+", snippet))
            short_idents = {tok.rsplit(".", 1)[-1] for tok in raw_Idents}
            decls_raw.append(
                {
                    "kind": dkind,
                    "short_name": short_name,
                    "full_name": full_name,
                    "file": rel_lean_path,
                    "line_start": offset_to_line(body_start),
                    "has_direct_sorry": has_sorry,
                    "body_tokens": raw_Idents | short_idents,
                }
            )

    return decls_raw


def _next_sequential_task_id(topic_slug: str, existing_ids: set[str]) -> str:
    m_num = re.match(r"^([0-9]{3})", topic_slug)
    prefix = f"T{m_num.group(1)}-" if m_num else "T000-"
    max_seq = 0
    for eid in existing_ids:
        m = re.fullmatch(rf"{re.escape(prefix)}([0-9]+)", eid)
        if m:
            max_seq = max(max_seq, int(m.group(1)))
    return f"{prefix}{max_seq + 1:02d}"


def _child_task_ids(parent_id: str, depth: int, count: int, existing_ids: set[str]) -> list[str]:
    generated: list[str] = []
    if depth == 0:
        # T001-05 -> T001-05a, T001-05b, ...
        alphabet = "abcdefghijklmnopqrstuvwxyz"
        idx = 0
        while len(generated) < count:
            suffix = alphabet[idx] if idx < len(alphabet) else f"s{idx + 1}"
            cand = f"{parent_id}{suffix}"
            if cand not in existing_ids:
                generated.append(cand)
                existing_ids.add(cand)
            idx += 1
    else:
        # T001-05a -> T001-05a-1, T001-05a-2, ...
        idx = 1
        while len(generated) < count:
            cand = f"{parent_id}-{idx}"
            if cand not in existing_ids:
                generated.append(cand)
                existing_ids.add(cand)
            idx += 1
    return generated


def _matches_decl(target: str, decl: dict[str, Any]) -> bool:
    return target == decl["full_name"] or target == decl["short_name"] or decl["full_name"].endswith(f".{target}")


def _decl_matches_any(decl: str, targets: list[str]) -> bool:
    if not decl:
        return False
    short = decl.rsplit(".", 1)[-1]
    for target in targets:
        if (
            decl == target
            or short == target
            or decl.endswith(f".{target}")
            or target.endswith(f".{decl}")
        ):
            return True
    return False


def _update_claim_statuses_in_file(
    claims_path: Path,
    promoted_ids: set[str],
    updated_doc: dict[str, Any],
) -> None:
    """Update `formalization_status: proved` -> `audited` for promoted IDs with minimal diff."""
    raw = claims_path.read_text(encoding="utf-8")
    lines = raw.splitlines(keepends=True)

    # Split into item blocks starting at `  - id: ...`
    item_starts: list[tuple[int, str]] = []
    id_re = re.compile(r'^\s*-\s+id:\s*(?:"([^"]+)"|\'([^\']+)\'|([^\s#]+))\s*$')
    for idx, line in enumerate(lines):
        m = id_re.match(line)
        if m:
            iid = m.group(1) or m.group(2) or m.group(3) or ""
            item_starts.append((idx, iid))

    status_re = re.compile(r'^(\s*formalization_status:\s*)(?:"proved"|\'proved\'|proved)(\s*)$')
    replaced_ids: set[str] = set()
    for pos, (start_idx, iid) in enumerate(item_starts):
        if iid not in promoted_ids:
            continue
        end_idx = item_starts[pos + 1][0] if pos + 1 < len(item_starts) else len(lines)
        for line_idx in range(start_idx, end_idx):
            m = status_re.match(lines[line_idx].rstrip("\r\n"))
            if m:
                eol = "\r\n" if lines[line_idx].endswith("\r\n") else ("\n" if lines[line_idx].endswith("\n") else "")
                lines[line_idx] = f"{m.group(1)}audited{m.group(2)}{eol}"
                replaced_ids.add(iid)
                break

    if replaced_ids == promoted_ids:
        claims_path.write_text("".join(lines), encoding="utf-8")
        reloaded = load_yaml(claims_path, default={}) or {}
        by_id = {str(it.get("id", "")): it.get("formalization_status") for it in (reloaded.get("items") or [])}
        if all(by_id.get(iid) == "audited" for iid in promoted_ids):
            return

    # Fallback to canonical serialization if minimal line edit could not match
    dump_yaml(updated_doc, claims_path)


def _promote_certified_claims(
    topic_dir: Path,
    tasks_entries: list[tuple[Path, Path, dict[str, Any]]],
    eff_status_by_id: dict[str, str] | None = None,
    dry_run: bool = False,
) -> list[dict[str, str]]:
    """Promote `proved` claims in `literature/*/claims.yaml` to `audited` once all linked Lean refs are certified."""
    lit_dir = topic_dir / "literature"
    if not lit_dir.is_dir():
        return []

    tasks_by_id: dict[str, dict[str, Any]] = {str(sp["id"]): sp for _, _, sp in tasks_entries}

    # Exact `verify.py` set: files targeted by tasks with a `certified` review record.
    certified_target_files: set[str] = set()
    rev_dir = topic_dir / "reviews"
    if rev_dir.is_dir():
        for rp in sorted(rev_dir.glob("*.yaml")):
            rec = load_yaml(rp, default={}) or {}
            if str(rec.get("verdict", "")).lower() == "certified":
                reviewed_tid = str(rec.get("reviewed_task_id", "")).strip()
                tspec = tasks_by_id.get(reviewed_tid)
                if tspec:
                    for tf in tspec.get("target_files") or []:
                        certified_target_files.add(str(tf))

    if not certified_target_files:
        return []

    # Partition proof/extension tasks into certified vs still-uncertified coverage per Lean file.
    certified_coverage: dict[str, list[list[str]]] = {}
    uncertified_coverage: dict[str, list[list[str]]] = {}
    for _, _, sp in tasks_entries:
        track = str(sp.get("track", "")).lower()
        if track not in ("proof", "extension"):
            continue
        tid = str(sp["id"])
        if eff_status_by_id is not None and tid in eff_status_by_id:
            eff_st = eff_status_by_id[tid]
        else:
            eff_st, _ = effective_task_status(topic_dir, sp, check_github=False)
        tdecls = [str(d) for d in (sp.get("target_declarations") or []) if str(d)]
        tfiles = [str(tf) for tf in (sp.get("target_files") or []) if str(tf).endswith(".lean")]
        if eff_st == "completed":
            for tf in tfiles:
                if tf in certified_target_files:
                    certified_coverage.setdefault(tf, []).append(tdecls)
        elif eff_st != "decomposed":
            for tf in tfiles:
                uncertified_coverage.setdefault(tf, []).append(tdecls)

    promoted: list[dict[str, str]] = []
    for claims_path in sorted(lit_dir.glob("*/claims.yaml")):
        rel_claims = claims_path.relative_to(REPO_ROOT).as_posix()
        doc = load_yaml(claims_path, default={}) or {}
        items = doc.get("items") or []
        file_promoted_ids: set[str] = set()

        for it in items:
            if it.get("formalization_status") != "proved":
                continue
            lrefs = [
                (str(lr.get("file", "")), str(lr.get("declaration", "")))
                for lr in (it.get("lean_refs") or [])
                if lr.get("file")
            ]
            if not lrefs:
                continue

            # Must satisfy verify.py's `audited` invariant.
            if not ((rel_claims in certified_target_files) or any(lf in certified_target_files for lf, _ in lrefs)):
                continue

            # Every referenced (file, declaration) must be covered by a certified proof/extension task
            # and must not overlap any still-uncertified proof/extension task.
            all_covered = True
            for lf, ldecl in lrefs:
                cert_lists = certified_coverage.get(lf) or []
                ref_certified = any((not tdecls) or _decl_matches_any(ldecl, tdecls) for tdecls in cert_lists)
                if not ref_certified:
                    all_covered = False
                    break
                uncert_lists = uncertified_coverage.get(lf) or []
                ref_blocked = any((not tdecls) or _decl_matches_any(ldecl, tdecls) for tdecls in uncert_lists)
                if ref_blocked:
                    all_covered = False
                    break

            if all_covered:
                iid = str(it.get("id", ""))
                it["formalization_status"] = "audited"
                file_promoted_ids.add(iid)
                promoted.append({"id": iid, "claims_file": rel_claims})

        if file_promoted_ids and not dry_run:
            _update_claim_statuses_in_file(claims_path, file_promoted_ids, doc)

    return promoted


def _next_review_task_id(target_tid: str, existing_ids: set[str]) -> str:
    base = ("R" + target_tid[1:]) if target_tid.startswith("T") else f"R-{target_tid}"
    if base not in existing_ids:
        return base
    round_num = 2
    while f"{base}-r{round_num}" in existing_ids:
        round_num += 1
    return f"{base}-r{round_num}"


def _next_fix_task_id(target_tid: str, existing_ids: set[str]) -> str:
    base = ("F" + target_tid[1:]) if target_tid.startswith("T") else f"F-{target_tid}"
    if base not in existing_ids:
        return base
    round_num = 2
    while f"{base}-r{round_num}" in existing_ids:
        round_num += 1
    return f"{base}-r{round_num}"


def harvest_topic_sorrys(
    topic_query: str,
    dry_run: bool = False,
    sync_issues: bool = False,
) -> dict[str, Any]:
    """Scan a topic's tasks and Lean files to auto-spawn `proof` micro-tasks from `sorry` declarations."""
    topic_dir = resolve_topic_dir(topic_query)
    topic_cfg = load_yaml(topic_dir / "topic.yaml", default={}) or {}
    lean_root = str(topic_cfg.get("lean_root", f"LeanHEP/Topics/{topic_dir.name}"))
    tasks_entries = iter_all_tasks(topic_dir.name)

    existing_ids: set[str] = {str(sp["id"]) for _, _, sp in tasks_entries}
    assigned_proof_targets: set[tuple[str, str]] = set()

    # Track existing open/active review tasks and fix tasks so we remain 100% idempotent
    active_review_for_target: dict[str, str] = {}
    fix_for_review_id: dict[str, str] = {}
    for _, _, sp in tasks_entries:
        if sp.get("track") == "review" and sp.get("reviews_task"):
            rev_st, _ = effective_task_status(topic_dir, sp, check_github=False)
            if rev_st != "completed":
                active_review_for_target[str(sp["reviews_task"])] = str(sp["id"])
        if sp.get("triggered_by_review"):
            fix_for_review_id[str(sp["triggered_by_review"])] = str(sp["id"])

    # Pass 0: Reconcile task YAML `status` on main, spawn `[REVIEW]` tasks for `pending_review` work,
    # and spawn `[FIX]` tasks when an adversarial review reports `fault_found`!
    status_updates: list[str] = []
    spawned_reviews: list[dict[str, Any]] = []
    spawned_fixes: list[dict[str, Any]] = []
    eff_status_by_id: dict[str, str] = {}

    for _, fpath, spec in tasks_entries:
        tid = str(spec["id"])
        track = str(spec.get("track", "proof"))
        eff_st, meta = effective_task_status(topic_dir, spec, check_github=False)
        eff_status_by_id[tid] = eff_st

        if (
            spec.get("status") != "decomposed"
            and spec.get("status") != eff_st
            and eff_st in ("pending_review", "needs_fix", "completed")
        ):
            was_prev = spec.get("status")
            spec["status"] = eff_st
            status_updates.append(f"{tid}:{was_prev}->{eff_st}")
            if not dry_run:
                dump_yaml(spec, fpath)
                if eff_st == "completed" and track not in ("review", "audit") and sync_issues and spec.get("github_issue"):
                    latest_rev = meta.get("latest_review") or {}
                    rev_by = (latest_rev.get("reviewer") or {}).get("github", "reviewer")
                    env = augmented_env()
                    subprocess.run(
                        [
                            "gh",
                            "issue",
                            "close",
                            str(spec["github_issue"]),
                            "--comment",
                            f"Certified by independent adversarial review `{latest_rev.get('review_task_id', '')}` (@{rev_by})!",
                        ],
                        cwd=REPO_ROOT,
                        env=env,
                        capture_output=True,
                        check=False,
                    )

        # Spawn `[REVIEW]` micro-task for newly submitted `pending_review` tasks
        if track not in ("review", "audit") and eff_st == "pending_review" and tid not in active_review_for_target:
            rev_id = _next_review_task_id(tid, existing_ids)
            existing_ids.add(rev_id)
            active_review_for_target[tid] = rev_id
            excluded = sorted(collect_task_authors(topic_dir, tid))
            excluded_models = sorted(collect_task_models(topic_dir, tid))
            rev_yaml_rel = f"topics/{topic_dir.name}/reviews/{rev_id}.yaml"
            rev_targets = [rev_yaml_rel]
            witness_instruction = ""
            if track in ("statement", "proof", "extension"):
                witness_rel = f"{lean_root}/Audits/{rev_id.replace('-', '_')}.lean"
                rev_targets.append(witness_rel)
                witness_instruction = (
                    f"3. Create `{witness_rel}` proving at least one `sorry`-free `theorem` or `lemma` "
                    f"(either a concrete non-vacuity/non-degeneracy witness if certifying, or a counterexample/zero-denominator/subsequence lemma if reporting a fault).\n"
                )
            else:
                witness_instruction = (
                    "3. Reconstruct formulas from `mathematical_summary` alone at a non-trivial input (non-zero endpoint offset, shifted window, sign convention) and compare against the pinned LaTeX excerpt.\n"
                )

            rev_spec = {
                "id": rev_id,
                "topic": topic_dir.name,
                "reviews_task": tid,
                "excluded_reviewers": excluded,
                "excluded_models": excluded_models,
                "title": f"Blind adversarial review of `{tid}` ({spec.get('title', '')})",
                "track": "review",
                "budget_tier": "micro",
                "estimated_tokens": "6k-15k",
                "status": "open",
                "github_issue": None,
                "depends_on": [],
                "target_files": rev_targets,
                "instructions": (
                    f"Independent blind adversarial audit of `{tid}` (`track: {track}`).\n"
                    f"Excluded original author(s): {', '.join('@' + h for h in excluded) or 'none'}.\n"
                    f"Excluded exact model(s): {', '.join(excluded_models) or 'none'} (other models in the same family are permitted).\n"
                    f"1. Read `skills/adversarial-review/SKILL.md` and run `./leanhep-cli review prepare {rev_id} --stage 1 --anonymize`.\n"
                    f"2. Delegate Stage-1 blind back-translation to a fresh context-isolated subagent (zero repo context), then lock it via `./leanhep-cli review lock-stage1 {rev_id} --backtranslation \"...\" --subagent-used` BEFORE running `--stage 2`.\n"
                    f"{witness_instruction}"
                    f"4. Submit via `./leanhep-cli review submit {rev_id} --verdict <certified|fault_found> ...`."
                ),
            }
            if not dry_run:
                dump_yaml(rev_spec, topic_dir / "tasks" / f"{rev_id}.yaml")
            spawned_reviews.append(
                {
                    "review_task_id": rev_id,
                    "reviews_task": tid,
                    "excluded_reviewers": excluded,
                    "excluded_models": excluded_models,
                }
            )

        # Spawn `[FIX]` micro-task when latest adversarial review found a fault
        if track not in ("review", "audit") and eff_st == "needs_fix":
            latest_rev = meta.get("latest_review") or {}
            trig_rev_id = str(latest_rev.get("review_task_id", ""))
            if trig_rev_id and trig_rev_id not in fix_for_review_id:
                fix_id = _next_fix_task_id(tid, existing_ids)
                existing_ids.add(fix_id)
                fix_for_review_id[trig_rev_id] = fix_id
                fault_cat = latest_rev.get("fault_category", "other")
                fault_sum = latest_rev.get("summary", "")
                fix_spec = {
                    "id": fix_id,
                    "topic": topic_dir.name,
                    "fixes_task": tid,
                    "triggered_by_review": trig_rev_id,
                    "title": f"Fix `{fault_cat}` discovered in `{tid}` (review `{trig_rev_id}`)",
                    "track": track,
                    "budget_tier": "micro",
                    "estimated_tokens": "6k-18k",
                    "status": "open",
                    "github_issue": None,
                    "depends_on": [trig_rev_id],
                    "target_files": spec.get("target_files", []),
                    "target_declarations": spec.get("target_declarations", []),
                    "instructions": (
                        f"Resolve the `{fault_cat}` fault identified by adversarial review `{trig_rev_id}` "
                        f"(`topics/{topic_dir.name}/reviews/{trig_rev_id}.yaml`).\n"
                        f"Reviewer finding: {fault_sum}\n"
                        f"Verify locally with `./leanhep-cli verify --task {fix_id}` and submit with `./leanhep-cli submit {fix_id}`."
                    ),
                }
                fix_list = list(spec.get("fix_tasks") or [])
                if fix_id not in fix_list:
                    fix_list.append(fix_id)
                spec["fix_tasks"] = fix_list
                if not dry_run:
                    dump_yaml(fix_spec, topic_dir / "tasks" / f"{fix_id}.yaml")
                    dump_yaml(spec, fpath)
                spawned_fixes.append({"fix_task_id": fix_id, "fixes_task": tid, "triggered_by_review": trig_rev_id})

        if track in ("proof", "extension"):
            for lf in spec.get("target_files") or []:
                for td in spec.get("target_declarations") or []:
                    assigned_proof_targets.add((str(lf), str(td)))
                    assigned_proof_targets.add((str(lf), str(td).rsplit(".", 1)[-1]))

    spawned_from_statements: list[dict[str, Any]] = []
    spawned_from_checkpoints: list[dict[str, Any]] = []
    auto_completed_parents: list[str] = []
    skipped_notes: list[str] = []

    # Reload after Pass 0 status updates
    tasks_entries = iter_all_tasks(topic_dir.name) if not dry_run else tasks_entries

    # Pass 0b: Auto-promote `formalization_status: proved` -> `audited` in `claims.yaml`
    # once all linked Lean declarations are covered by certified proof/extension reviews.
    promoted_claims = _promote_certified_claims(
        topic_dir,
        tasks_entries,
        eff_status_by_id=eff_status_by_id,
        dry_run=dry_run,
    )

    # Pass 1: Checkpointed `proof` / `extension` tasks -> parallel child tasks when reduced to 2..N helper `sorry`s.
    # (Runs BEFORE `statement` harvesting so helper lemmas in a proof's dependency cone are claimed by
    # their parent proof task rather than mistaken for top-level statements in shared `.lean` files.)
    for _, fpath, spec in tasks_entries:
        tid = str(spec["id"])
        if spec.get("track") not in ("proof", "extension"):
            continue
        eff_status, _ = effective_task_status(topic_dir, spec, check_github=False)
        if eff_status != "checkpointed":
            continue

        depth = int(spec.get("decomposition_depth", 0))
        if depth >= MAX_SORRY_DECOMPOSITION_DEPTH:
            skipped_notes.append(
                f"{tid}: reached max auto-decomposition depth ({MAX_SORRY_DECOMPOSITION_DEPTH}); keep resuming `{tid}` directly."
            )
            continue

        lean_files = [str(f) for f in (spec.get("target_files") or []) if str(f).endswith(".lean") and (REPO_ROOT / str(f)).is_file()]
        if not lean_files:
            continue

        parent_targets = [str(d) for d in (spec.get("target_declarations") or [])]
        parent_still_has_direct_sorry = False
        helper_sorrys: list[dict[str, Any]] = []

        for lf in lean_files:
            decls = parse_lean_declarations(lf)
            if not decls:
                continue
            resolved_parents = (
                [d for d in decls if any(_matches_decl(pt, d) for pt in parent_targets)]
                if parent_targets
                else [decls[-1]]
            )
            if not resolved_parents:
                parent_still_has_direct_sorry = True
                break
            if any(p["has_direct_sorry"] for p in resolved_parents):
                parent_still_has_direct_sorry = True
                break

            parent_full_names = {p["full_name"] for p in resolved_parents}
            # Compute transitive local dependency cone of `resolved_parents` within `lf`
            # so sibling theorems' helpers and unused dead-code `sorry`s are ignored!
            reachable: dict[str, dict[str, Any]] = {}
            queue = list(resolved_parents)
            seen_names = set(parent_full_names)
            while queue:
                cur = queue.pop(0)
                tokens_used = cur.get("body_tokens", set())
                for cand in decls:
                    if cand["line_start"] > cur["line_start"]:
                        continue
                    if cand["full_name"] in seen_names:
                        continue
                    if cand["short_name"] in tokens_used or cand["full_name"] in tokens_used:
                        seen_names.add(cand["full_name"])
                        reachable[cand["full_name"]] = cand
                        queue.append(cand)

            for d in decls:
                if d["full_name"] not in reachable or not d["has_direct_sorry"]:
                    continue
                if (lf, d["full_name"]) in assigned_proof_targets or (lf, d["short_name"]) in assigned_proof_targets:
                    continue
                helper_sorrys.append(d)

        if parent_still_has_direct_sorry:
            skipped_notes.append(
                f"{tid}: target theorem still contains a direct `sorry` in its body (stays `checkpointed` on `{tid}`)."
            )
            continue

        # Reserve these reachable helpers under this proof task so Pass 2 (`statement` tasks sharing the file) never steals them
        for hdecl in helper_sorrys:
            assigned_proof_targets.add((hdecl["file"], hdecl["full_name"]))
            assigned_proof_targets.add((hdecl["file"], hdecl["short_name"]))

        if len(helper_sorrys) <= 1:
            skipped_notes.append(
                f"{tid}: {len(helper_sorrys)} helper `sorry` remaining (anti-spam rule requires >=2 independent sub-lemmas to split; keep resuming `{tid}`)."
            )
            if spec.get("status") != "checkpointed" and not dry_run:
                spec["status"] = "checkpointed"
                dump_yaml(spec, fpath)
            continue

        if len(helper_sorrys) > MAX_AUTO_SUBTASKS_PER_CHECKPOINT:
            skipped_notes.append(
                f"{tid}: {len(helper_sorrys)} helper `sorry`s exceeds cap ({MAX_AUTO_SUBTASKS_PER_CHECKPOINT}); requires admin review."
            )
            continue

        ok_compile, _ = compile_lean_files(lean_files)
        if not ok_compile:
            skipped_notes.append(f"{tid}: target Lean file failed compilation check; skipping auto-split.")
            continue

        ckpts = load_task_checkpoints(topic_dir, tid)
        dead_ends = [fa for ck in ckpts for fa in (ck.get("failed_approaches") or [])]
        dead_end_note = (
            "\nPrior dead-ends to avoid:\n" + "\n".join(f"- {de}" for de in dead_ends[-5:])
            if dead_ends
            else ""
        )

        child_ids = _child_task_ids(tid, depth=depth, count=len(helper_sorrys), existing_ids=existing_ids)
        for cid, hdecl in zip(child_ids, helper_sorrys):
            lf = hdecl["file"]
            child_spec = {
                "id": cid,
                "topic": topic_dir.name,
                "parent_task": tid,
                "decomposition_depth": depth + 1,
                "title": f"Prove checkpoint sub-lemma `{hdecl['short_name']}` (for `{tid}`)",
                "track": "proof",
                "budget_tier": "micro",
                "estimated_tokens": "5k-15k",
                "status": "open",
                "github_issue": None,
                "depends_on": [],
                "target_files": [lf],
                "target_declarations": [hdecl["full_name"]],
                "instructions": (
                    f"Auto-split from checkpointed task `{tid}` (decomposition depth {depth + 1}).\n"
                    f"1. Prove helper `{hdecl['kind']} {hdecl['full_name']}` in `{lf}` (line {hdecl['line_start']}) "
                    f"without altering its signature (parent `{tid}` depends on it!).\n"
                    f"2. You may leave sibling helper lemmas' `sorry`s untouched — `./leanhep-cli submit {cid}` "
                    f"verifies `#print axioms {hdecl['full_name']}` specifically.\n"
                    f"{dead_end_note}".rstrip()
                ),
            }
            if not dry_run:
                dump_yaml(child_spec, topic_dir / "tasks" / f"{cid}.yaml")
            spawned_from_checkpoints.append(
                {"task_id": cid, "parent_task": tid, "declaration": hdecl["full_name"], "file": lf}
            )

        spec["status"] = "decomposed"
        spec["child_tasks"] = child_ids
        if not dry_run:
            dump_yaml(spec, fpath)

    # Pass 2: Newly completed `statement` tasks -> 1 `proof` task per `sorry` theorem statement
    for _, fpath, spec in tasks_entries:
        tid = str(spec["id"])
        if spec.get("track") != "statement" or spec.get("statement_harvested"):
            continue
        eff_status, _ = effective_task_status(topic_dir, spec, check_github=False)
        if eff_status != "completed":
            continue

        lean_files = [str(f) for f in (spec.get("target_files") or []) if str(f).endswith(".lean")]
        for lf in lean_files:
            for decl in parse_lean_declarations(lf):
                if not decl["has_direct_sorry"]:
                    continue
                if (lf, decl["full_name"]) in assigned_proof_targets or (lf, decl["short_name"]) in assigned_proof_targets:
                    continue

                new_id = _next_sequential_task_id(topic_dir.name, existing_ids)
                existing_ids.add(new_id)
                assigned_proof_targets.add((lf, decl["full_name"]))
                assigned_proof_targets.add((lf, decl["short_name"]))

                new_spec = {
                    "id": new_id,
                    "topic": topic_dir.name,
                    "parent_task": tid,
                    "decomposition_depth": 0,
                    "title": f"Prove `{decl['short_name']}` in `{Path(lf).name}`",
                    "track": "proof",
                    "budget_tier": "micro",
                    "estimated_tokens": "10k-25k",
                    "status": "open",
                    "github_issue": None,
                    "depends_on": [tid],
                    "target_files": [lf],
                    "target_declarations": [decl["full_name"]],
                    "instructions": (
                        f"Auto-generated from formal statement task `{tid}`.\n"
                        f"1. Open `{lf}` (around line {decl['line_start']}) and prove `{decl['full_name']}` "
                        f"without modifying its type signature or hypothesis structure.\n"
                        f"2. Iterate fast with `cd {package_path(lf)} && lake build {module_name_from_path(lf)}` and follow `skills/lean-formalization/SKILL.md`.\n"
                        f"3. Verify zero `sorryAx` with `./leanhep-cli verify --task {new_id} --forbid-sorry`.\n"
                        f"4. Running low on tokens? Factor your progress into 2+ independent helper lemmas with `sorry` "
                        f"and run `./leanhep-cli checkpoint {new_id}` — LeanHEP will automatically split them into parallel micro-tasks on merge!"
                    ),
                }
                if not dry_run:
                    dump_yaml(new_spec, topic_dir / "tasks" / f"{new_id}.yaml")
                spawned_from_statements.append({"task_id": new_id, "parent_task": tid, "declaration": decl["full_name"], "file": lf})

        spec["statement_harvested"] = True
        if not dry_run:
            dump_yaml(spec, fpath)

    # Pass 3: Check `decomposed` parent tasks whose child sub-lemmas are now 100% proved
    refreshed_entries = iter_all_tasks(topic_dir.name) if not dry_run else tasks_entries
    for _, fpath, spec in refreshed_entries:
        if spec.get("status") != "decomposed":
            continue
        tid = str(spec["id"])
        eff_st, _ = effective_task_status(topic_dir, spec, check_github=False)
        if eff_st != "completed":
            continue

        lean_files = [str(f) for f in (spec.get("target_files") or []) if str(f).endswith(".lean")]
        parent_decls = list(spec.get("target_declarations") or [])
        verified_ok = True
        for lf in lean_files:
            ok_c, _ = compile_lean_files([lf])
            if not ok_c:
                verified_ok = False
                break
            decls_to_check = parent_decls or [d["full_name"] for d in parse_lean_declarations(lf)]
            ok_ax, _, _ = check_lean_axioms(lf, decls_to_check, forbid_sorry=True)
            if not ok_ax:
                verified_ok = False
                break

        if verified_ok:
            spec["status"] = "completed"
            auto_completed_parents.append(tid)
            if not dry_run:
                dump_yaml(spec, fpath)
                if sync_issues and spec.get("github_issue"):
                    env = augmented_env()
                    children_str = ", ".join(f"`{c}`" for c in (spec.get("child_tasks") or []))
                    subprocess.run(
                        [
                            "gh",
                            "issue",
                            "close",
                            str(spec["github_issue"]),
                            "--comment",
                            f"All decomposed sub-lemma tasks ({children_str}) are now proved and `#print axioms` verified zero `sorryAx`!",
                        ],
                        cwd=REPO_ROOT,
                        env=env,
                        capture_output=True,
                        check=False,
                    )

    has_unlinked_anomalies = any(
        (load_yaml(ap, default={}) or {}).get("status") == "proposed"
        and not (load_yaml(ap, default={}) or {}).get("github_issue")
        for ap in ((topic_dir / "anomalies").glob("*.yaml") if (topic_dir / "anomalies").is_dir() else [])
    )
    # Tasks whose last dependency has just been completed need an Issue even if nothing else was spawned.
    has_unblocked_tasks = sync_issues and any(
        sp.get("depends_on")
        and not sp.get("github_issue")
        and effective_task_status(topic_dir, sp, check_github=False)[0] == "open"
        for _, _, sp in iter_all_tasks(topic_dir.name)
    )
    synced_issues: list[dict[str, Any]] = []
    if sync_issues and (
        spawned_from_statements
        or spawned_from_checkpoints
        or spawned_reviews
        or spawned_fixes
        or has_unlinked_anomalies
        or has_unblocked_tasks
    ):
        synced_issues = sync_topic_issues_to_github(topic_dir.name, dry_run=dry_run)

    return {
        "topic": topic_dir.name,
        "dry_run": dry_run,
        "reconciled_task_statuses": status_updates,
        "promoted_claims": promoted_claims,
        "spawned_reviews": spawned_reviews,
        "spawned_fixes": spawned_fixes,
        "spawned_from_statements": spawned_from_statements,
        "spawned_from_checkpoints": spawned_from_checkpoints,
        "auto_completed_decomposed_parents": auto_completed_parents,
        "skipped": skipped_notes,
        "synced_issues": synced_issues,
    }


def harvest_all_topics(dry_run: bool = False, sync_issues: bool = False) -> list[dict[str, Any]]:
    return [
        harvest_topic_sorrys(d.name, dry_run=dry_run, sync_issues=sync_issues)
        for d in list_topic_dirs()
    ]
