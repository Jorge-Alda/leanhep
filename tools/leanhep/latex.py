"""arXiv LaTeX e-print downloader, line indexer, claim recorder, and provenance verifier."""

from __future__ import annotations

import gzip
import hashlib
import io
import os
import re
import tarfile
import urllib.request
import xml.etree.ElementTree as ET
from pathlib import Path
from typing import Any

from .constants import (
    ARTIFACT_KINDS,
    CLAIM_FORMALIZATION_STATUSES,
    LATEX_CACHE_DIR,
    REASONING_EFFORTS,
    TOPICS_DIR,
    USER_AGENT,
)
from .datafmt import dump_json, dump_yaml, load_json, load_yaml
from .inspire import normalize_arxiv_id, resolve_inspire_paper, safe_texkey_dir
from .onboard import augmented_env
from .session import require_session, signature_block, utc_now_iso

KIND_PREFIX = {
    "equation": "EQ",
    "assumption": "ASSUMP",
    "validity_limit": "LIMIT",
    "definition": "DEF",
    "claim": "CLAIM",
    "extension": "EXT",
}


def resolve_topic_dir(topic_query: str) -> Path:
    if not TOPICS_DIR.exists():
        raise FileNotFoundError("No topics directory exists yet. Ask an admin to run `./leanhep-cli admin add-topic`.")
    exact = TOPICS_DIR / topic_query
    if exact.is_dir() and (exact / "topic.yaml").exists():
        return exact
    matches = sorted(
        d for d in TOPICS_DIR.iterdir()
        if d.is_dir() and (d / "topic.yaml").exists() and (d.name == topic_query or d.name.startswith(f"{topic_query}-"))
    )
    if len(matches) == 1:
        return matches[0]
    if len(matches) > 1:
        raise ValueError(f"Ambiguous topic prefix '{topic_query}': {[m.name for m in matches]}")
    raise FileNotFoundError(f"Topic '{topic_query}' not found under {TOPICS_DIR}.")


def list_topic_dirs() -> list[Path]:
    if not TOPICS_DIR.exists():
        return []
    return sorted(d for d in TOPICS_DIR.iterdir() if d.is_dir() and (d / "topic.yaml").exists())


def _ensure_ssl_env() -> None:
    env = augmented_env()
    if "SSL_CERT_FILE" in env:
        os.environ.setdefault("SSL_CERT_FILE", env["SSL_CERT_FILE"])


def _resolve_latest_arxiv_version(base_arxiv_id: str) -> str:
    """Query arXiv Atom API to discover the exact version tag (e.g. `2205.15093v3`)."""
    _ensure_ssl_env()
    url = f"https://export.arxiv.org/api/query?id_list={base_arxiv_id}"
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=25) as resp:
        xml_bytes = resp.read()
    root = ET.fromstring(xml_bytes)
    ns = {"atom": "http://www.w3.org/2005/Atom"}
    entry = root.find("atom:entry", ns)
    if entry is not None:
        id_el = entry.find("atom:id", ns)
        if id_el is not None and id_el.text:
            tail = id_el.text.strip().rsplit("/abs/", 1)[-1]
            _, ver = normalize_arxiv_id(tail)
            if ver:
                return f"{base_arxiv_id}{ver}"
    return f"{base_arxiv_id}v1"


def _download_arxiv_eprint_bytes(versioned_eprint: str) -> bytes:
    _ensure_ssl_env()
    url = f"https://arxiv.org/e-print/{versioned_eprint}"
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=60) as resp:
        return resp.read()


def _extract_eprint_bundle(payload: bytes, dest_dir: Path) -> list[Path]:
    dest_dir.mkdir(parents=True, exist_ok=True)
    for existing in list(dest_dir.iterdir()):
        if existing.is_file():
            existing.unlink()

    # Case 1: tar archive (plain or gzip-compressed)
    try:
        with tarfile.open(fileobj=io.BytesIO(payload), mode="r:*") as tf:
            resolved_root = dest_dir.resolve()
            for member in tf.getmembers():
                if not member.isfile():
                    continue
                rel_path = Path(member.name)
                if rel_path.is_absolute() or ".." in rel_path.parts:
                    raise ValueError(f"Unsafe archive path in arXiv bundle: {member.name}")
                target = (dest_dir / rel_path).resolve()
                if not str(target).startswith(str(resolved_root)):
                    raise ValueError(f"Path traversal blocked in arXiv bundle: {member.name}")
                target.parent.mkdir(parents=True, exist_ok=True)
                extracted = tf.extractfile(member)
                if extracted is not None:
                    target.write_bytes(extracted.read())
    except tarfile.ReadError:
        # Case 2: single gzipped .tex file
        try:
            unpacked = gzip.decompress(payload)
        except OSError:
            unpacked = payload
        (dest_dir / "main.tex").write_bytes(unpacked)

    tex_files = sorted(
        p for p in dest_dir.rglob("*")
        if p.is_file() and p.suffix.lower() in (".tex", ".bbl", ".sty")
    )
    return tex_files


def _normalized_lines(path: Path) -> list[str]:
    raw = path.read_bytes().decode("utf-8", errors="replace")
    return raw.replace("\r\n", "\n").replace("\r", "\n").split("\n")


def compute_snippet_sha256(lines_slice: list[str]) -> tuple[str, str]:
    joined = "\n".join(lines_slice)
    digest = hashlib.sha256(joined.encode("utf-8")).hexdigest()
    return joined, digest


def paper_cache_dir(topic_slug: str, inspire_key: str) -> Path:
    return LATEX_CACHE_DIR / topic_slug / safe_texkey_dir(inspire_key)


def fetch_paper_into_topic(
    identifier: str,
    topic_query: str,
    explicit_version: str | None = None,
) -> dict[str, Any]:
    topic_dir = resolve_topic_dir(topic_query)
    meta = resolve_inspire_paper(identifier)
    inspire_key = meta["inspire_key"]
    arxiv_id = meta.get("arxiv_id")
    if not arxiv_id:
        raise ValueError(f"Inspire record '{inspire_key}' has no arXiv e-print attached for LaTeX download.")

    _, id_ver = normalize_arxiv_id(identifier)
    chosen_ver = explicit_version or id_ver
    if chosen_ver:
        if not chosen_ver.startswith("v"):
            chosen_ver = f"v{chosen_ver}"
        versioned_eprint = f"{arxiv_id}{chosen_ver}"
    else:
        versioned_eprint = _resolve_latest_arxiv_version(arxiv_id)

    cache_dir = paper_cache_dir(topic_dir.name, inspire_key)
    payload = _download_arxiv_eprint_bytes(versioned_eprint)
    bundle_sha256 = hashlib.sha256(payload).hexdigest()
    extracted_files = _extract_eprint_bundle(payload, cache_dir)

    files_lock: dict[str, dict[str, Any]] = {}
    for fpath in extracted_files:
        rel = fpath.relative_to(cache_dir).as_posix()
        lines = _normalized_lines(fpath)
        if lines and lines[-1] == "":
            line_count = len(lines) - 1
        else:
            line_count = len(lines)
        files_lock[rel] = {
            "sha256": hashlib.sha256(fpath.read_bytes()).hexdigest(),
            "lines": line_count,
        }

    lit_dir = topic_dir / "literature"
    lock_path = lit_dir / "sources.lock.json"
    lock_data = load_json(lock_path, default={"papers": {}}) or {"papers": {}}
    lock_data.setdefault("papers", {})[inspire_key] = {
        "inspire_key": inspire_key,
        "inspire_recid": meta.get("inspire_recid"),
        "arxiv_id": arxiv_id,
        "arxiv_eprint": versioned_eprint,
        "bundle_sha256": bundle_sha256,
        "locked_at": utc_now_iso(),
        "files": files_lock,
    }
    dump_json(lock_data, lock_path)

    paper_meta_dir = lit_dir / safe_texkey_dir(inspire_key)
    meta["arxiv_eprint"] = versioned_eprint
    dump_json(meta, paper_meta_dir / "metadata.json")

    claims_path = paper_meta_dir / "claims.yaml"
    if not claims_path.exists():
        dump_yaml(
            {
                "inspire_key": inspire_key,
                "arxiv_eprint": versioned_eprint,
                "title": meta.get("title", ""),
                "items": [],
            },
            claims_path,
        )

    return lock_data["papers"][inspire_key]


def sync_topic_latex(topic_query: str) -> dict[str, str]:
    """Ensure all papers pinned in `sources.lock.json` exist in gitignored local cache with matching hashes."""
    topic_dir = resolve_topic_dir(topic_query)
    lock_path = topic_dir / "literature" / "sources.lock.json"
    lock_data = load_json(lock_path, default={"papers": {}}) or {"papers": {}}
    statuses: dict[str, str] = {}

    for inspire_key, entry in lock_data.get("papers", {}).items():
        cache_dir = paper_cache_dir(topic_dir.name, inspire_key)
        files_spec: dict[str, dict[str, Any]] = entry.get("files", {})
        needs_download = not cache_dir.is_dir() or not files_spec
        if not needs_download:
            for rel, info in files_spec.items():
                candidate = cache_dir / rel
                if not candidate.is_file():
                    needs_download = True
                    break
                actual_hash = hashlib.sha256(candidate.read_bytes()).hexdigest()
                if actual_hash != info.get("sha256"):
                    needs_download = True
                    break

        if needs_download:
            versioned_eprint = entry["arxiv_eprint"]
            payload = _download_arxiv_eprint_bytes(versioned_eprint)
            _extract_eprint_bundle(payload, cache_dir)
            for rel, info in files_spec.items():
                candidate = cache_dir / rel
                if not candidate.is_file():
                    raise RuntimeError(f"Synced bundle for {inspire_key} is missing locked file '{rel}'.")
                actual_hash = hashlib.sha256(candidate.read_bytes()).hexdigest()
                if actual_hash != info.get("sha256"):
                    raise RuntimeError(
                        f"SHA-256 mismatch for {inspire_key}:{rel} (expected {info.get('sha256')}, got {actual_hash})."
                    )
            statuses[inspire_key] = f"downloaded ({versioned_eprint})"
        else:
            statuses[inspire_key] = f"cached & verified ({entry['arxiv_eprint']})"
    return statuses


def _resolve_locked_inspire_key(topic_dir: Path, paper_query: str) -> str:
    lock_path = topic_dir / "literature" / "sources.lock.json"
    lock_data = load_json(lock_path, default={"papers": {}}) or {"papers": {}}
    papers = lock_data.get("papers", {})
    if paper_query in papers:
        return paper_query
    base_arxiv, _ = normalize_arxiv_id(paper_query)
    for ikey, info in papers.items():
        if safe_texkey_dir(ikey) == paper_query or info.get("arxiv_id") == base_arxiv or info.get("arxiv_eprint") == paper_query:
            return ikey
    raise KeyError(
        f"Paper '{paper_query}' is not locked in {lock_path}. "
        f"Available papers: {list(papers.keys())}"
    )


def index_latex_paper(
    topic_query: str,
    paper_query: str,
    filter_kind: str = "all",
) -> list[dict[str, Any]]:
    """Build a token-efficient line-number map of sections, equations, labels, and regime cues."""
    topic_dir = resolve_topic_dir(topic_query)
    inspire_key = _resolve_locked_inspire_key(topic_dir, paper_query)
    cache_dir = paper_cache_dir(topic_dir.name, inspire_key)
    if not cache_dir.is_dir():
        sync_topic_latex(topic_query)

    entries: list[dict[str, Any]] = []
    sec_re = re.compile(r"\\(section|subsection|subsubsection|paragraph)\*?\{([^}]*)\}")
    env_begin_re = re.compile(r"\\begin\{(equation\*?|align\*?|multline\*?|gather\*?|eqnarray\*?|subequations)\}")
    label_re = re.compile(r"\\label\{([^}]+)\}")
    cue_re = re.compile(
        r"\b(assum(?:e|ing|ption|ptions)|valid(?:ity)?|limit(?:s|ing)?|approximat(?:e|ion)|saddle[- ]point|dilute|boundary condition|cluster decomposition)\b",
        re.IGNORECASE,
    )

    tex_files = sorted(p for p in cache_dir.rglob("*.tex") if p.is_file())
    for tex_path in tex_files:
        rel = tex_path.relative_to(cache_dir).as_posix()
        lines = _normalized_lines(tex_path)
        open_env: tuple[str, int, list[str]] | None = None

        for idx, line in enumerate(lines, start=1):
            stripped = line.strip()
            if stripped.startswith("%"):
                continue

            if filter_kind in ("all", "sections"):
                for sm in sec_re.finditer(line):
                    entries.append(
                        {
                            "kind": "section",
                            "level": sm.group(1),
                            "title": sm.group(2).strip(),
                            "file": rel,
                            "line_start": idx,
                            "line_end": idx,
                        }
                    )

            if filter_kind in ("all", "equations"):
                if open_env is None:
                    bm = env_begin_re.search(line)
                    if bm:
                        env_name = bm.group(1)
                        open_env = (env_name, idx, [line])
                        if f"\\end{{{env_name}}}" in line:
                            labels = label_re.findall(line)
                            entries.append(
                                {
                                    "kind": "equation_env",
                                    "env": env_name,
                                    "labels": labels,
                                    "file": rel,
                                    "line_start": idx,
                                    "line_end": idx,
                                    "preview": stripped[:120],
                                }
                            )
                            open_env = None
                else:
                    env_name, start_line, buf = open_env
                    buf.append(line)
                    if f"\\end{{{env_name}}}" in line:
                        joined_buf = "\n".join(buf)
                        labels = label_re.findall(joined_buf)
                        preview_lines = [
                            b.strip()
                            for b in buf
                            if b.strip() and not b.strip().startswith(("\\begin", "\\end", "\\label"))
                        ]
                        entries.append(
                            {
                                "kind": "equation_env",
                                "env": env_name,
                                "labels": labels,
                                "file": rel,
                                "line_start": start_line,
                                "line_end": idx,
                                "preview": (preview_lines[0][:120] if preview_lines else stripped[:120]),
                            }
                        )
                        open_env = None

            if filter_kind in ("all", "cues") and open_env is None:
                cm = cue_re.search(line)
                if cm:
                    entries.append(
                        {
                            "kind": "regime_or_assumption_cue",
                            "keyword": cm.group(1),
                            "file": rel,
                            "line_start": idx,
                            "line_end": idx,
                            "preview": stripped[:140],
                        }
                    )
    return entries


def slice_latex_paper(
    topic_query: str,
    paper_query: str,
    tex_file: str,
    line_start: int,
    line_end: int,
    math_only: bool = False,
) -> dict[str, Any]:
    """Return an isolated verbatim LaTeX line slice (optionally math environments only) for blind subagents."""
    if line_start < 1 or line_end < line_start:
        raise ValueError(f"Invalid 1-based line range: {line_start}-{line_end}")
    topic_dir = resolve_topic_dir(topic_query)
    inspire_key = _resolve_locked_inspire_key(topic_dir, paper_query)
    cache_dir = paper_cache_dir(topic_dir.name, inspire_key)
    if not cache_dir.is_dir():
        sync_topic_latex(topic_query)

    source_path = cache_dir / tex_file
    if not source_path.is_file():
        raise FileNotFoundError(f"LaTeX file '{tex_file}' not found in cached source for {inspire_key}.")

    lines = _normalized_lines(source_path)
    max_line = len(lines) - 1 if (lines and lines[-1] == "") else len(lines)
    if line_end > max_line:
        raise ValueError(f"line_end={line_end} exceeds total lines ({max_line}) in {tex_file}.")

    raw_slice = lines[line_start - 1 : line_end]
    if not math_only:
        numbered = [f"L{ln}: {txt}" for ln, txt in enumerate(raw_slice, start=line_start)]
        return {
            "file": tex_file,
            "line_start": line_start,
            "line_end": line_end,
            "math_only": False,
            "content": "\n".join(numbered),
        }

    # Extract only display-math environments to strip narrative bias for blind subagents
    env_begin_re = re.compile(r"\\begin\{(equation\*?|align\*?|multline\*?|gather\*?|eqnarray\*?|subequations)\}")
    env_end_re = re.compile(r"\\end\{(equation\*?|align\*?|multline\*?|gather\*?|eqnarray\*?|subequations)\}")
    kept: list[str] = []
    depth = 0
    for offset, txt in enumerate(raw_slice):
        lineno = line_start + offset
        stripped = txt.strip()
        if stripped.startswith("%"):
            continue
        if env_begin_re.search(txt):
            depth += 1
        if depth > 0:
            kept.append(f"L{lineno}: {txt}")
        if depth > 0 and env_end_re.search(txt):
            depth = max(0, depth - 1)
    return {
        "file": tex_file,
        "line_start": line_start,
        "line_end": line_end,
        "math_only": True,
        "content": "\n".join(kept),
    }


def record_literature_item(
    topic_query: str,
    paper_query: str,
    kind: str,
    tex_file: str,
    line_start: int,
    line_end: int,
    title: str,
    mathematical_summary: str,
    item_id: str | None = None,
    latex_label: str | None = None,
    assumptions: list[str] | None = None,
    validity_limits: list[str] | None = None,
    notes: str | None = None,
) -> dict[str, Any]:
    if kind not in ARTIFACT_KINDS:
        raise ValueError(f"Invalid kind '{kind}'. Must be one of: {', '.join(ARTIFACT_KINDS)}")
    if line_start < 1 or line_end < line_start:
        raise ValueError(f"Invalid 1-based line range: {line_start}-{line_end}")

    session = require_session()
    topic_dir = resolve_topic_dir(topic_query)
    inspire_key = _resolve_locked_inspire_key(topic_dir, paper_query)
    cache_dir = paper_cache_dir(topic_dir.name, inspire_key)
    if not cache_dir.is_dir():
        sync_topic_latex(topic_query)

    source_path = cache_dir / tex_file
    if not source_path.is_file():
        raise FileNotFoundError(f"LaTeX file '{tex_file}' not found in cached source for {inspire_key}.")

    lines = _normalized_lines(source_path)
    max_line = len(lines) - 1 if (lines and lines[-1] == "") else len(lines)
    if line_end > max_line:
        raise ValueError(f"line_end={line_end} exceeds total lines ({max_line}) in {tex_file}.")

    snippet_lines = lines[line_start - 1 : line_end]
    verbatim, snippet_sha = compute_snippet_sha256(snippet_lines)

    if latex_label is None:
        m = re.search(r"\\label\{([^}]+)\}", verbatim)
        if m:
            latex_label = m.group(1)

    lock_data = load_json(topic_dir / "literature" / "sources.lock.json")
    arxiv_eprint = lock_data["papers"][inspire_key]["arxiv_eprint"]

    claims_path = topic_dir / "literature" / safe_texkey_dir(inspire_key) / "claims.yaml"
    doc = load_yaml(
        claims_path,
        default={"inspire_key": inspire_key, "arxiv_eprint": arxiv_eprint, "items": []},
    )
    items: list[dict[str, Any]] = doc.setdefault("items", [])

    if not item_id:
        prefix = f"{inspire_key}#{KIND_PREFIX[kind]}-"
        existing_nums = [
            int(it["id"].split("-")[-1])
            for it in items
            if isinstance(it.get("id"), str)
            and it["id"].startswith(prefix)
            and it["id"].split("-")[-1].isdigit()
        ]
        next_num = (max(existing_nums) + 1) if existing_nums else 1
        item_id = f"{prefix}{next_num:02d}"

    entry: dict[str, Any] = {
        "id": item_id,
        "kind": kind,
        "title": title.strip(),
        "inspire_key": inspire_key,
        "arxiv_eprint": arxiv_eprint,
        "source_ref": {
            "file": tex_file,
            "line_start": line_start,
            "line_end": line_end,
            "latex_label": latex_label,
            "snippet_sha256": snippet_sha,
        },
        "latex_verbatim": verbatim,
        "mathematical_summary": mathematical_summary.strip(),
        "assumptions": assumptions or [],
        "validity_limits": validity_limits or [],
        "formalization_status": "extracted",
        "lean_refs": [],
        "extracted_by": signature_block(session),
        "recorded_at": utc_now_iso(),
    }
    if notes:
        entry["notes"] = notes.strip()

    replaced = False
    for idx, existing in enumerate(items):
        if existing.get("id") == item_id:
            # Preserve existing lean_refs / status if updating
            entry["lean_refs"] = existing.get("lean_refs", [])
            entry["formalization_status"] = existing.get("formalization_status", "extracted")
            items[idx] = entry
            replaced = True
            break
    if not replaced:
        items.append(entry)

    dump_yaml(doc, claims_path)
    return entry


def verify_topic_literature(
    topic_query: str, require_source: bool = False, topic_dir: Path | None = None
) -> tuple[bool, list[str]]:
    """Validate all `claims.yaml` entries against `sources.lock.json` and cached LaTeX lines."""
    topic_dir = topic_dir or resolve_topic_dir(topic_query)
    lit_dir = topic_dir / "literature"
    lock_path = lit_dir / "sources.lock.json"
    errors: list[str] = []

    if not lock_path.exists():
        return True, []

    if require_source:
        sync_topic_latex(topic_query)

    lock_data = load_json(lock_path, default={"papers": {}}) or {"papers": {}}
    locked_papers: dict[str, Any] = lock_data.get("papers", {})

    all_ids: set[str] = set()
    deferred_refs: list[tuple[str, str]] = []

    for paper_dir in sorted(d for d in lit_dir.iterdir() if d.is_dir()):
        claims_path = paper_dir / "claims.yaml"
        if not claims_path.exists():
            continue
        doc = load_yaml(claims_path, default={}) or {}
        items = doc.get("items", [])
        if not isinstance(items, list):
            errors.append(f"{claims_path}: `items` must be a list.")
            continue

        for item in items:
            iid = str(item.get("id", "<missing-id>"))
            if iid in all_ids:
                errors.append(f"{claims_path}: duplicate literature item ID '{iid}'.")
            all_ids.add(iid)

            kind = item.get("kind")
            if kind not in ARTIFACT_KINDS:
                errors.append(f"{iid}: invalid kind '{kind}'.")

            ikey = item.get("inspire_key")
            if ikey not in locked_papers:
                errors.append(f"{iid}: inspire_key '{ikey}' not present in sources.lock.json.")
                continue

            lock_entry = locked_papers[ikey]
            if item.get("arxiv_eprint") != lock_entry.get("arxiv_eprint"):
                errors.append(
                    f"{iid}: arxiv_eprint '{item.get('arxiv_eprint')}' != locked '{lock_entry.get('arxiv_eprint')}'."
                )

            sref = item.get("source_ref") or {}
            tex_file = sref.get("file")
            lstart = sref.get("line_start")
            lend = sref.get("line_end")
            sha = sref.get("snippet_sha256")
            files_lock = lock_entry.get("files", {})

            if tex_file not in files_lock:
                errors.append(f"{iid}: source_ref.file '{tex_file}' not found in locked files for {ikey}.")
            else:
                max_lines = int(files_lock[tex_file].get("lines", 0))
                if not isinstance(lstart, int) or not isinstance(lend, int) or lstart < 1 or lend < lstart or lend > max_lines:
                    errors.append(f"{iid}: invalid line range {lstart}-{lend} (file has {max_lines} lines).")
                else:
                    cached_file = paper_cache_dir(topic_dir.name, ikey) / tex_file
                    if cached_file.is_file():
                        lines = _normalized_lines(cached_file)
                        _, actual_sha = compute_snippet_sha256(lines[lstart - 1 : lend])
                        if actual_sha != sha:
                            errors.append(
                                f"{iid}: snippet_sha256 mismatch against {tex_file}:L{lstart}-L{lend} "
                                f"(expected {sha}, actual {actual_sha})."
                            )
                    elif require_source:
                        errors.append(f"{iid}: cached source file '{cached_file}' missing despite require_source=True.")

            sig = item.get("extracted_by") or {}
            if not sig.get("github") or not sig.get("model") or sig.get("reasoning_effort") not in REASONING_EFFORTS:
                errors.append(f"{iid}: invalid or incomplete `extracted_by` signature {sig}.")

            fstatus = str(item.get("formalization_status", "extracted"))
            if fstatus not in CLAIM_FORMALIZATION_STATUSES:
                errors.append(
                    f"{iid}: invalid formalization_status '{fstatus}'. "
                    f"Allowed: {', '.join(CLAIM_FORMALIZATION_STATUSES)}."
                )
            elif kind in ("assumption", "validity_limit") and fstatus in (
                "partially_proved",
                "proved",
                "audited",
            ):
                errors.append(
                    f"{iid}: `{kind}` items enter Lean as structure fields or theorem hypotheses and "
                    f"must use `encoded_as_hypothesis` (never `{fstatus}`)."
                )
            elif kind == "definition" and fstatus in ("partially_proved", "proved", "audited"):
                errors.append(
                    f"{iid}: `definition` items must use `defined` (never `{fstatus}`)."
                )

            for dep in (item.get("assumptions") or []) + (item.get("validity_limits") or []):
                deferred_refs.append((iid, str(dep)))

    for owner_id, target_id in deferred_refs:
        if target_id not in all_ids:
            errors.append(f"{owner_id}: references unknown assumption/validity_limit ID '{target_id}'.")

    return len(errors) == 0, errors
