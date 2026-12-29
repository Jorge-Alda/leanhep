"""Pre-flight and CI verification: admin guardrails, signatures, LaTeX provenance, and Lean kernel axioms."""

from __future__ import annotations

import fnmatch
import hashlib
import re
import subprocess
from pathlib import Path
from typing import Any

from .constants import (
    ALLOWED_LEAN_AXIOMS,
    ANOMALY_KINDS,
    ANOMALY_STATUSES,
    CONTRIBUTIONS_DIR,
    FAULT_CATEGORIES,
    PROTECTED_ADMIN_GLOBS,
    REASONING_EFFORTS,
    REPO_ROOT,
    REVIEW_VERDICTS,
    TASK_STATUSES,
    TRACKS,
)
from .datafmt import load_json, load_yaml
from .focus import task_focus_error
from .workspaces import check_targets, package_path, topic_package
from .latex import list_topic_dirs, resolve_topic_dir, verify_topic_literature
from .onboard import augmented_env
from .session import is_admin, normalize_github_handle, normalize_model_slug
from .tasks import collect_task_authors, collect_task_models, find_task, review_exception_handle


def get_changed_files(base_ref: str) -> list[str]:
    return _diff_paths(base_ref)


def get_added_files(base_ref: str) -> list[str]:
    return _diff_paths(base_ref, "--diff-filter=A")


def _diff_paths(base_ref: str, *options: str) -> list[str]:
    # Include both sides of moves between topics. Never mistake a bad diff for an empty PR.
    raw = subprocess.check_output(
        ["git", "diff", "--name-only", "--no-renames", "-z", *options, f"{base_ref}...HEAD", "--"],
        cwd=REPO_ROOT, text=True,
    )
    return [p for p in raw.split("\0") if p]


def verify_new_task_focus(added_files: list[str]) -> list[str]:
    """Apply the focus limit to newly added task specs only, so older tasks stay valid."""
    errors: list[str] = []
    for rel in added_files:
        if fnmatch.fnmatch(rel, "topics/*/tasks/*.yaml") and (REPO_ROOT / rel).is_file():
            if error := task_focus_error(load_yaml(REPO_ROOT / rel, default={}) or {}):
                errors.append(f"{rel}: {error}")
    return errors


def verify_admin_guardrails(changed_files: list[str], actor: str) -> tuple[bool, list[str]]:
    """Reject non-admin modifications to topic definitions, admin lists, workflows, or tooling."""
    actor_norm = normalize_github_handle(actor)
    if is_admin(actor_norm):
        return True, []

    errors: list[str] = []
    for rel_path in changed_files:
        for pattern in PROTECTED_ADMIN_GLOBS:
            if fnmatch.fnmatch(rel_path, pattern):
                errors.append(
                    f"Admin guardrail violation: @{actor_norm} is not listed in config/admins.yaml "
                    f"and cannot modify protected path '{rel_path}' (matched '{pattern}')."
                )
                break
        # Regular users also cannot add brand-new official task YAMLs without admin approval
        if fnmatch.fnmatch(rel_path, "topics/*/tasks/*.yaml"):
            errors.append(
                f"Admin guardrail violation: @{actor_norm} modified official task definition '{rel_path}'. "
                f"To propose a new follow-up task or extension, open an Extension Proposal Issue for admin approval."
            )
    return len(errors) == 0, errors


def verify_contribution_records(
    changed_files: list[str] | None = None,
    expected_actor: str | None = None,
) -> tuple[bool, list[str]]:
    errors: list[str] = []
    if not CONTRIBUTIONS_DIR.exists():
        return True, []

    all_json = sorted(CONTRIBUTIONS_DIR.rglob("*.json"))
    changed_set = set(changed_files or [])

    for path in all_json:
        rel = path.relative_to(REPO_ROOT).as_posix()
        rec = load_json(path)
        if not isinstance(rec, dict):
            errors.append(f"{rel}: contribution manifest must be a JSON object.")
            continue
        for req in ("id", "task_id", "topic", "track", "status", "signature", "created_at"):
            if not rec.get(req):
                errors.append(f"{rel}: missing required field '{req}'.")
        if rec.get("track") not in TRACKS:
            errors.append(f"{rel}: invalid track '{rec.get('track')}'.")
        if rec.get("status") not in ("checkpoint", "complete"):
            errors.append(f"{rel}: status must be 'checkpoint' or 'complete'.")
        sig = rec.get("signature") or {}
        gh = normalize_github_handle(str(sig.get("github", "")))
        mdl = str(sig.get("model", "")).strip()
        eff = str(sig.get("reasoning_effort", "")).strip().lower()
        if not gh or not mdl or eff not in REASONING_EFFORTS:
            errors.append(f"{rel}: invalid signature {sig}.")
        if expected_actor and rel in changed_set:
            actor_norm = normalize_github_handle(expected_actor)
            if rec.get("track") == "review":
                # Strict anti-spoofing & anti-self-review on reviews: even admins must match actor and not self-review
                if gh.lower() != actor_norm.lower():
                    errors.append(
                        f"{rel}: review signature.github '@{gh}' must strictly match PR author '@{actor_norm}'."
                    )
                reviewed_tid = str(rec.get("reviewed_task_id", ""))
                if reviewed_tid and rec.get("topic"):
                    tdir = REPO_ROOT / "topics" / str(rec["topic"])
                    if tdir.is_dir():
                        excluded = collect_task_authors(tdir, reviewed_tid)
                        excluded.discard(review_exception_handle(tdir, str(rec.get("task_id", "")), reviewed_tid) or "")
                        if gh.lower() in excluded:
                            errors.append(
                                f"{rel}: blind-review violation — '@{gh}' contributed to `{reviewed_tid}` "
                                f"and cannot review their own work."
                            )
                        excluded_models = collect_task_models(tdir, reviewed_tid)
                        if normalize_model_slug(mdl) in excluded_models:
                            errors.append(
                                f"{rel}: blind-review model-diversity violation — model '{mdl}' authored `{reviewed_tid}` "
                                f"and cannot review it (use a different model)."
                            )
            elif gh.lower() != actor_norm.lower() and not is_admin(actor_norm):
                errors.append(
                    f"{rel}: signature.github '@{gh}' does not match PR author '@{actor_norm}'."
                )
    return len(errors) == 0, errors


def _source_files(package: Path) -> list[str]:
    # Submit even cached modules to Lake so changes in imported modules invalidate them.
    return [
        p.relative_to(REPO_ROOT).as_posix()
        for p in sorted((REPO_ROOT / package / "LeanHEP").rglob("*.lean"))
    ]


def verify_review_records(
    changed_files: list[str] | None = None,
    expected_actor: str | None = None,
    topic_dir: Path | None = None,
) -> tuple[bool, list[str]]:
    """Audit all `topics/*/reviews/*.yaml` adversarial review records, witnesses, and cross-user independence."""
    from .harvest import parse_lean_declarations

    errors: list[str] = []
    changed_set = set(changed_files or [])
    witness_checks: list[tuple[str, str]] = []

    for tdir in ([topic_dir] if topic_dir else list_topic_dirs()):
        rev_dir = tdir / "reviews"
        certified_target_files: set[str] = set()

        if rev_dir.is_dir():
            for rpath in sorted(rev_dir.glob("*.yaml")):
                rel = rpath.relative_to(REPO_ROOT).as_posix()
                rec = load_yaml(rpath, default={}) or {}
                for req in (
                    "review_task_id",
                    "reviewed_task_id",
                    "reviewed_track",
                    "verdict",
                    "blind_backtranslation",
                    "edge_cases_tested",
                    "summary",
                    "reviewer",
                ):
                    if not rec.get(req):
                        errors.append(f"{rel}: missing required review field '{req}'.")

                verdict = rec.get("verdict")
                if verdict not in REVIEW_VERDICTS:
                    errors.append(f"{rel}: invalid verdict '{verdict}'.")
                if verdict == "fault_found" and rec.get("fault_category") not in FAULT_CATEGORIES:
                    errors.append(f"{rel}: verdict=fault_found requires a valid `fault_category`.")

                # Verify Stage-1 epistemic lock hash whenever present, and require it on all newly added reviews!
                bt_text = str(rec.get("blind_backtranslation", "")).strip()
                s1_sha = rec.get("stage1_sha256")
                if s1_sha:
                    expected_sha = hashlib.sha256(bt_text.encode("utf-8")).hexdigest()
                    if str(s1_sha) != expected_sha:
                        errors.append(
                            f"{rel}: stage1_sha256 mismatch — `blind_backtranslation` was altered after Stage-1 lock!"
                        )
                    s1_ts = str(rec.get("stage1_locked_at") or "")
                    s2_ts = str(rec.get("stage2_unlocked_at") or "")
                    if s1_ts and s2_ts and s1_ts > s2_ts:
                        errors.append(f"{rel}: stage1_locked_at ({s1_ts}) occurred after stage2_unlocked_at ({s2_ts}).")
                elif changed_set and rel in changed_set:
                    errors.append(
                        f"{rel}: missing `stage1_sha256` epistemic lock! Run `review prepare --stage 1` and "
                        f"`review lock-stage1` before `review prepare --stage 2` and `review submit`."
                    )

                reviewer = rec.get("reviewer") or {}
                rev_gh = normalize_github_handle(str(reviewer.get("github", "")))
                rev_mdl = str(reviewer.get("model", "")).strip()
                rev_eff = str(reviewer.get("reasoning_effort", "")).strip().lower()
                if not rev_gh or not rev_mdl or rev_eff not in REASONING_EFFORTS:
                    errors.append(f"{rel}: invalid `reviewer` signature {reviewer}.")

                reviewed_tid = str(rec.get("reviewed_task_id", ""))
                if reviewed_tid:
                    excluded = collect_task_authors(tdir, reviewed_tid)
                    excluded.discard(
                        review_exception_handle(tdir, str(rec.get("review_task_id", "")), reviewed_tid) or ""
                    )
                    if rev_gh.lower() in excluded:
                        errors.append(
                            f"{rel}: blind-review violation — '@{rev_gh}' authored/checkpointed `{reviewed_tid}` "
                            f"and cannot review their own contribution."
                        )
                    excluded_models = collect_task_models(tdir, reviewed_tid)
                    if normalize_model_slug(rev_mdl) in excluded_models:
                        errors.append(
                            f"{rel}: blind-review model-diversity violation — model '{rev_mdl}' authored/checkpointed "
                            f"`{reviewed_tid}` and cannot review it."
                        )
                    if verdict == "certified":
                        try:
                            _, _, tspec = find_task(reviewed_tid)
                            for tf in tspec.get("target_files") or []:
                                certified_target_files.add(str(tf))
                        except KeyError:
                            pass

                if expected_actor and rel in changed_set:
                    actor_norm = normalize_github_handle(expected_actor)
                    if rev_gh.lower() != actor_norm.lower():
                        errors.append(
                            f"{rel}: reviewer '@{rev_gh}' must match PR author '@{actor_norm}'."
                        )

                # Enforce compiling `sorry`-free Lean witness theorem for Lean tracks
                rtrack = str(rec.get("reviewed_track", ""))
                wfile = rec.get("witness_file")
                if rtrack in ("statement", "proof", "extension") and not wfile:
                    errors.append(f"{rel}: review of `{rtrack}` task requires a compiling `witness_file` in Lean.")
                if wfile:
                    wpath = REPO_ROOT / str(wfile)
                    if package_path(str(wfile)) != topic_package(tdir):
                        errors.append(f"{rel}: witness belongs to another workspace: {wfile}")
                    elif not wpath.is_file():
                        errors.append(f"{rel}: witness_file '{wfile}' does not exist.")
                    else:
                        witness_checks.append((rel, str(wfile)))

        # Ensure no `claims.yaml` item claims `formalization_status: audited` without a certified review
        lit_dir = tdir / "literature"
        if lit_dir.is_dir():
            for claims_path in sorted(lit_dir.glob("*/claims.yaml")):
                rel_claims = claims_path.relative_to(REPO_ROOT).as_posix()
                doc = load_yaml(claims_path, default={}) or {}
                for it in doc.get("items", []):
                    if it.get("formalization_status") == "audited":
                        lrefs = [str(lr.get("file", "")) for lr in (it.get("lean_refs") or [])]
                        covered = (rel_claims in certified_target_files) or any(
                            lf in certified_target_files for lf in lrefs
                        )
                        if not covered:
                            errors.append(
                                f"{it.get('id')}: cannot set `formalization_status: audited` before an "
                                f"independent `certified` review exists in {tdir.name}/reviews/."
                            )

    if witness_checks:
        unique_witness_files = list(dict.fromkeys(wf for _, wf in witness_checks))
        batch_ok, _ = compile_lean_files(unique_witness_files)
        compiled_cache: dict[str, tuple[bool, str]] = {}
        probes: dict[str, list[str]] = {}
        individual = {wf for rel, wf in witness_checks if rel in changed_set or wf in changed_set}
        for rel, wfile in witness_checks:
            if not batch_ok:
                if wfile not in compiled_cache:
                    compiled_cache[wfile] = compile_lean_files([wfile])
                ok_c, c_out = compiled_cache[wfile]
                if not ok_c:
                    errors.append(f"{rel}: witness_file '{wfile}' failed compilation:\n{c_out}")
                    continue
            wdecls = [
                d["full_name"]
                for d in parse_lean_declarations(wfile)
                if d["kind"] in ("theorem", "lemma")
            ]
            if not wdecls:
                errors.append(f"{rel}: witness_file '{wfile}' contains no `theorem` or `lemma`.")
            else:
                probes[wfile] = wdecls

        if not batch_ok or not _topic_only_diff(changed_set):
            individual = set(probes)
        errors.extend(_audit_witnesses(probes, individual))

    return len(errors) == 0, errors


def verify_anomaly_records(
    changed_files: list[str] | None = None,
    expected_actor: str | None = None,
    topic_dir: Path | None = None,
) -> tuple[bool, list[str]]:
    """Validate `topics/*/anomalies/*.yaml` and block non-admins from self-approving discovery bounties."""
    errors: list[str] = []
    changed_set = set(changed_files or [])
    actor_norm = normalize_github_handle(expected_actor) if expected_actor else None
    actor_is_admin = is_admin(actor_norm) if actor_norm else False

    for tdir in ([topic_dir] if topic_dir else list_topic_dirs()):
        anom_dir = tdir / "anomalies"
        if not anom_dir.is_dir():
            continue
        for apath in sorted(anom_dir.glob("*.yaml")):
            rel = apath.relative_to(REPO_ROOT).as_posix()
            rec = load_yaml(apath, default={}) or {}
            for req in ("id", "topic", "status", "kind", "title", "summary", "discovered_by"):
                if not rec.get(req):
                    errors.append(f"{rel}: missing required anomaly field '{req}'.")
            if rec.get("kind") not in ANOMALY_KINDS:
                errors.append(f"{rel}: invalid anomaly kind '{rec.get('kind')}'.")
            if rec.get("status") not in ANOMALY_STATUSES:
                errors.append(f"{rel}: invalid anomaly status '{rec.get('status')}'.")
            sig = rec.get("discovered_by") or {}
            gh = normalize_github_handle(str(sig.get("github", "")))
            mdl = str(sig.get("model", "")).strip()
            eff = str(sig.get("reasoning_effort", "")).strip().lower()
            if not gh or not mdl or eff not in REASONING_EFFORTS:
                errors.append(f"{rel}: invalid `discovered_by` signature {sig}.")

            if actor_norm and rel in changed_set and not actor_is_admin:
                if rec.get("status") != "proposed":
                    errors.append(
                        f"{rel}: only repository admins can set anomaly status to '{rec.get('status')}' "
                        f"(regular contributors must submit with `status: proposed`)."
                    )
                if gh.lower() != actor_norm.lower():
                    errors.append(f"{rel}: discovered_by.github '@{gh}' must match PR author '@{actor_norm}'.")

    return len(errors) == 0, errors


def compile_lean_files(lean_files: list[str] | None = None, *, package: Path = Path(".")) -> tuple[bool, str]:
    """Route repository paths to independent Lake processes, including review and harvest batches."""
    if not lean_files:
        return _compile_package(package, [])
    groups: dict[Path, list[str]] = {}
    for rel in lean_files:
        workspace = package_path(rel)
        groups.setdefault(workspace, []).append(Path(rel).relative_to(workspace).as_posix())
    errors = []
    for workspace, sources in groups.items():
        ok, output = _compile_package(workspace, sources)
        if not ok:
            errors.append(f"[{workspace}] {output}")
    return not errors, "\n".join(errors)


def _compile_package(package: Path, lean_files: list[str]) -> tuple[bool, str]:
    env = augmented_env()
    if not lean_files:
        proc = subprocess.run(
            ["lake", "--log-level=error", "build"],
            cwd=REPO_ROOT / package,
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        return proc.returncode == 0, (proc.stdout + "\n" + proc.stderr).strip()

    outputs: list[str] = []
    lake_mods: list[str] = []
    standalone_files: list[str] = []
    for rel in lean_files:
        mod = module_name_from_path(rel)
        if mod == "LeanHEP" or mod.startswith("LeanHEP."):
            if mod not in lake_mods:
                lake_mods.append(mod)
        else:
            standalone_files.append(rel)

    if lake_mods:
        proc = subprocess.run(
            ["lake", "--log-level=error", "build", *lake_mods],
            cwd=REPO_ROOT / package,
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        combined = (proc.stdout + "\n" + proc.stderr).strip()
        if combined:
            outputs.append(combined)
        if proc.returncode != 0:
            return False, "\n\n".join(outputs)

    for rel in standalone_files:
        proc = subprocess.run(
            ["lake", "env", "lean", rel],
            cwd=REPO_ROOT / package,
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        combined = (proc.stdout + "\n" + proc.stderr).strip()
        if combined:
            outputs.append(f"[{rel}]\n{combined}")
        if proc.returncode != 0:
            return False, "\n\n".join(outputs)
    return True, "\n\n".join(outputs)


def module_name_from_path(rel_lean_path: str) -> str:
    p = Path(rel_lean_path).relative_to(package_path(rel_lean_path))
    no_ext = p.with_suffix("")
    return ".".join(no_ext.parts)


def parse_print_axioms_output(output: str) -> tuple[dict[str, list[str]], set[str]]:
    """Parse Lean 4 `#print axioms` output across arbitrary line-wrapping."""
    axiom_map: dict[str, list[str]] = {}
    seen: set[str] = set()

    depends_re = re.compile(
        r"'([^']+)'\s+depends\s+on\s+axioms:\s*\[([^\]]*)\]",
        re.MULTILINE | re.DOTALL,
    )
    no_ax_re = re.compile(
        r"'([^']+)'\s+does\s+not\s+depend\s+on\s+any\s+axioms",
        re.MULTILINE | re.DOTALL,
    )

    for m_dep in depends_re.finditer(output):
        dname = m_dep.group(1).strip()
        axs = [a.strip() for a in m_dep.group(2).split(",") if a.strip()]
        axiom_map[dname] = axs
        seen.add(dname)

    for m_no in no_ax_re.finditer(output):
        dname = m_no.group(1).strip()
        axiom_map[dname] = []
        seen.add(dname)

    return axiom_map, seen


def _topic_only_diff(paths: set[str]) -> bool:
    """Shared inputs, dependency pins, and absent or unknown diffs use separate probes."""
    return bool(paths) and all(
        path.startswith(("LeanHEP/Topics/", "contributions/"))
        or re.fullmatch(
            r"topics/[^/]+/(?:lean/LeanHEP/Topics|tasks|reviews|checkpoints|literature|notes|anomalies)/.+",
            path,
        )
        for path in paths
    )


def _audit_witnesses(probes: dict[str, list[str]], individual: set[str]) -> list[str]:
    """Share Lean startup only. Every witness still gets fresh axiom queries."""
    groups: dict[Path, list[str]] = {}
    singles = set(individual)
    for path in probes:
        if path not in singles:
            groups.setdefault(package_path(path), []).append(path)

    # Bound import memory and the cost of falling back after an import conflict.
    for package, paths in groups.items():
        for start in range(0, len(paths), 32):
            batch = {path: probes[path] for path in paths[start:start + 32]}
            if len(batch) == 1 or not _batch_axioms_ok(package, batch):
                singles.update(batch)

    if groups:
        print(f"Witness audits: {len(probes) - len(singles)} files checked in batches, "
              f"{len(singles)} individually, {sum(map(len, probes.values()))} declarations total.")
    errors = []
    for path, decls in probes.items():
        if path in singles:
            ok, _, failures = check_lean_axioms(path, decls, forbid_sorry=True)
            if not ok:
                errors.extend(failures or [f"{path}: axiom check failed"])
    return errors


def _batch_axioms_ok(package: Path, batch: dict[str, list[str]]) -> bool:
    """Accept only a complete, unambiguous transcript from the current Lake build."""
    imports = ["import Lean"]
    checks = ["set_option pp.fullNames true"]
    expected = []
    for path, decls in batch.items():
        mod = module_name_from_path(path)
        # Limit generated syntax to simple, qualified names. The original probe
        # handles standalone files, quoted identifiers and unusual namespaces.
        if not mod.startswith("LeanHEP.") or not decls or not all(
            re.fullmatch(r"[\w']+(?:\.[\w']+)+", name) for name in [mod, *decls]
        ):
            return False
        imports.append(f"import {mod}")
        # A declaration from a sibling import must never satisfy a missing witness.
        names = ", ".join(f'"{name}"' for name in decls)
        checks.extend([
            "run_cmd do",
            "  let env ← Lean.getEnv",
            f'  let some idx := env.getModuleIdx? "{mod}".toName | throwError "missing module"',
            f"  for name in [{names}] do",
            "    unless env.getModuleIdxFor? name.toName == some idx do",
            '      throwError "unexpected witness owner"',
        ])
        for name in decls:
            checks.append(f"#print axioms {name}")
            expected.append(name)
    if not expected or len(expected) != len(set(expected)):
        return False

    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"], cwd=REPO_ROOT / package, env=augmented_env(),
        input="\n".join(imports + checks) + "\n", capture_output=True, text=True, check=False,
    )
    if proc.returncode or proc.stderr.strip():
        return False

    # Unlike the single-file diagnostics, allow no suffix matches, missing lines,
    # repeated answers or extraneous output. Any uncertainty reruns the whole
    # group in separate processes, including on an unsupported Lean release.
    # Lean wraps long axiom lists immediately after a comma.
    lines = re.sub(r",\n +", ", ", proc.stdout.strip()).splitlines()
    if len(lines) != len(expected):
        return False
    for name, line in zip(expected, lines):
        if line == f"'{name}' does not depend on any axioms":
            continue
        prefix = f"'{name}' depends on axioms: ["
        if not line.startswith(prefix) or not line.endswith("]"):
            return False
        if not set(line[len(prefix):-1].split(", ")) <= ALLOWED_LEAN_AXIOMS:
            return False
    return True


def check_lean_axioms(
    lean_file: str,
    declarations: list[str],
    forbid_sorry: bool = True,
) -> tuple[bool, dict[str, list[str]], list[str]]:
    """Query the Lean 4 kernel via `#print axioms` to audit `sorryAx` and non-standard axioms."""
    if not declarations:
        return True, {}, []

    mod = module_name_from_path(lean_file)
    src_path = REPO_ROOT / lean_file
    package = package_path(lean_file)
    local = Path(lean_file).relative_to(package)
    olean_path = REPO_ROOT / package / ".lake/build/lib/lean" / local.with_suffix(".olean")
    if olean_path.is_file() and olean_path.stat().st_mtime >= src_path.stat().st_mtime:
        probe_lines = [f"import {mod}"]
    else:
        probe_lines = [src_path.read_text(encoding="utf-8")]
    for decl in declarations:
        probe_lines.append(f"#print axioms {decl}")
    probe_src = "\n".join(probe_lines) + "\n"

    env = augmented_env()
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        cwd=REPO_ROOT / package,
        env=env,
        input=probe_src,
        capture_output=True,
        text=True,
        check=False,
    )
    output = (proc.stdout + "\n" + proc.stderr).strip()
    errors: list[str] = []
    if proc.returncode != 0:
        errors.append(f"Lean axiom audit failed on {lean_file}:\n{output}")
        return False, {}, errors

    parsed_map, seen = parse_print_axioms_output(output)
    axiom_map: dict[str, list[str]] = {d: [] for d in declarations}
    axiom_map.update(parsed_map)

    for decl in declarations:
        matched_key = next((k for k in seen if k == decl or k.endswith(f".{decl}")), None)
        if matched_key is None:
            errors.append(f"Declaration '{decl}' was not resolved during `#print axioms` check in {mod}.")
            continue
        axs = axiom_map.get(matched_key, [])
        for ax in axs:
            if ax == "sorryAx":
                if forbid_sorry:
                    errors.append(f"Declaration '{matched_key}' still depends on `sorryAx` (unproved `sorry`).")
            elif ax not in ALLOWED_LEAN_AXIOMS:
                errors.append(
                    f"Declaration '{matched_key}' depends on unauthorized custom axiom '{ax}'. "
                    f"Physical assumptions must be explicit `structure` fields or theorem hypotheses, never global `axiom`s!"
                )
    return len(errors) == 0, axiom_map, errors


def _verify_task_dependencies(depends_on: dict[str, list[str]], rel_paths: dict[str, str]) -> list[str]:
    """Reject `depends_on` entries that could never be satisfied: unknown task IDs and dependency cycles."""
    errors = [
        f"{rel_paths[tid]}: depends_on names unknown task '{dep}'."
        for tid, deps in depends_on.items()
        for dep in deps
        if dep not in depends_on
    ]
    # Repeatedly drop tasks whose known dependencies are all dropped; whatever remains contains a cycle.
    remaining = {tid: {d for d in deps if d in depends_on} for tid, deps in depends_on.items()}
    while ready := {tid for tid, deps in remaining.items() if not deps}:
        remaining = {tid: deps - ready for tid, deps in remaining.items() if tid not in ready}
    if remaining:
        errors.append(f"Task dependency cycle involving or blocking: {', '.join(sorted(remaining))}.")
    return errors


def verify_task_schemas() -> tuple[bool, list[str]]:
    errors: list[str] = []
    depends_on: dict[str, list[str]] = {}
    rel_paths: dict[str, str] = {}
    for tdir in list_topic_dirs():
        tasks_dir = tdir / "tasks"
        if not tasks_dir.is_dir():
            continue
        for fpath in sorted(tasks_dir.glob("*.yaml")):
            spec = load_yaml(fpath, default={}) or {}
            rel = fpath.relative_to(REPO_ROOT).as_posix()
            for req in ("id", "title", "track", "status"):
                if not spec.get(req):
                    errors.append(f"{rel}: missing required task field '{req}'.")
            if spec.get("track") not in TRACKS:
                errors.append(f"{rel}: invalid track '{spec.get('track')}'.")
            if spec.get("status") not in TASK_STATUSES:
                errors.append(f"{rel}: invalid status '{spec.get('status')}'.")
            try:
                check_targets(tdir, spec.get("target_files") or [])
            except ValueError as exc:
                errors.append(f"{rel}: {exc}")
            deps = spec.get("depends_on") or []
            if not isinstance(deps, list):
                errors.append(f"{rel}: 'depends_on' must be a list of task IDs.")
                deps = []
            tid = str(spec.get("id") or fpath.stem)
            depends_on[tid] = [str(d) for d in deps]
            rel_paths[tid] = rel
    errors.extend(_verify_task_dependencies(depends_on, rel_paths))
    return len(errors) == 0, errors


def run_full_verification(
    task_id: str | None = None,
    pr_actor: str | None = None,
    base_ref: str | None = None,
    require_latex_source: bool = False,
    forbid_sorry_on_task: bool = False,
    topic: str | None = None,
) -> tuple[bool, list[str]]:
    errors: list[str] = []
    changed_files: list[str] | None = None
    topic_dir = resolve_topic_dir(topic) if topic else None
    if task_id:
        topic_dir, _, spec = find_task(task_id)
    dirs = [topic_dir] if topic_dir else list_topic_dirs()
    packages = {topic_package(d) for d in dirs}

    if base_ref:
        changed_files = get_changed_files(base_ref)
        if pr_actor:
            ok_adm, adm_errs = verify_admin_guardrails(changed_files, pr_actor)
            if not ok_adm:
                errors.extend(adm_errs)
        errors.extend(verify_new_task_focus(get_added_files(base_ref)))

    ok_contrib, contrib_errs = verify_contribution_records(changed_files, pr_actor)
    if not ok_contrib:
        errors.extend(contrib_errs)

    # Task dependencies may cross topics, so validate the registry as a single graph.
    ok_tasks, task_errs = verify_task_schemas()
    if not ok_tasks:
        errors.extend(task_errs)

    ok_rev, rev_errs = verify_review_records(changed_files, pr_actor, topic_dir)
    if not ok_rev:
        errors.extend(rev_errs)

    ok_anom, anom_errs = verify_anomaly_records(changed_files, pr_actor, topic_dir)
    if not ok_anom:
        errors.extend(anom_errs)

    for tdir in dirs:
        ok_lit, lit_errs = verify_topic_literature(tdir.name, require_source=require_latex_source)
        if not ok_lit:
            errors.extend(lit_errs)

    if task_id:
        lean_targets = [f for f in (spec.get("target_files") or []) if str(f).endswith(".lean") and (REPO_ROOT / str(f)).is_file()]
        if any(package_path(f) not in packages for f in lean_targets):
            return False, errors + [f"{task_id}: Lean target outside task workspace"]
        ok_lean, lean_out = compile_lean_files(lean_targets, package=topic_package(topic_dir))
        if not ok_lean:
            errors.append(f"Lean build failed:\n{lean_out}")
        elif lean_targets and spec.get("target_declarations"):
            must_be_sorry_free = forbid_sorry_on_task or (
                spec.get("track") in ("proof", "extension")
                and (spec.get("status") in ("pending_review", "completed") or forbid_sorry_on_task)
            )
            for lf in lean_targets:
                ok_ax, _, ax_errs = check_lean_axioms(
                    lf,
                    list(spec.get("target_declarations") or []),
                    forbid_sorry=must_be_sorry_free,
                )
                if not ok_ax:
                    errors.extend(ax_errs)
    else:
        for package in sorted(packages):
            ok_lean, lean_out = compile_lean_files(package=package)
            if not ok_lean:
                errors.append(f"Lean workspace {package} build failed:\n{lean_out}")
                continue
            extra = set(_source_files(package))
            for cf in changed_files or []:
                if not cf.endswith(".lean") or not (REPO_ROOT / cf).is_file():
                    continue
                if package_path(cf) == package:
                    extra.add(cf)
                elif topic_dir and cf.startswith(f"topics/{topic_dir.name}/"):
                    errors.append(f"{cf}: changed Lean source outside the topic workspace")
            if extra:
                ok_extra, extra_out = compile_lean_files(sorted(extra))
                if not ok_extra:
                    errors.append(f"Un-imported or changed Lean module build failed:\n{extra_out}")

        # Also run task-level `#print axioms` audit on every task submitted in this PR diff!
        if changed_files:
            for cf in changed_files:
                if cf.startswith("contributions/") and cf.endswith(".json") and (REPO_ROOT / cf).is_file():
                    rec = load_json(REPO_ROOT / cf, default={}) or {}
                    sub_tid = rec.get("task_id")
                    sub_track = rec.get("track")
                    sub_status = rec.get("status")
                    if sub_tid and sub_status == "complete" and sub_track in ("proof", "extension"):
                        try:
                            owner, _, tspec = find_task(str(sub_tid))
                            if owner.name != rec.get("topic"):
                                errors.append(f"{cf}: contribution topic does not match task")
                                continue
                            if topic_dir and owner != topic_dir:
                                continue
                            t_lean = [
                                str(f)
                                for f in (tspec.get("target_files") or [])
                                if str(f).endswith(".lean") and (REPO_ROOT / str(f)).is_file()
                            ]
                            check_targets(owner, t_lean)
                            from .harvest import parse_lean_declarations

                            for lf in t_lean:
                                decls = list(tspec.get("target_declarations") or []) or [
                                    d["full_name"]
                                    for d in parse_lean_declarations(lf)
                                    if d["kind"] in ("theorem", "lemma")
                                ]
                                ok_ax, _, ax_errs = check_lean_axioms(lf, decls, forbid_sorry=True)
                                if not ok_ax:
                                    errors.extend(ax_errs)
                        except KeyError as exc:
                            errors.append(str(exc))

    return len(errors) == 0, errors
