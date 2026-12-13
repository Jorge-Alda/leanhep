"""InspireHEP REST API search, metadata normalization, and BibTeX retrieval."""

from __future__ import annotations

import json
import re
import urllib.parse
import urllib.request
from typing import Any

from .constants import USER_AGENT
from .onboard import augmented_env

INSPIRE_API = "https://inspirehep.net/api/literature"


def normalize_arxiv_id(raw: str) -> tuple[str, str | None]:
    """Split an arXiv identifier like `arXiv:2205.15093v3` into `('2205.15093', 'v3')`."""
    cleaned = raw.strip()
    cleaned = re.sub(r"^arxiv:", "", cleaned, flags=re.IGNORECASE).strip()
    m = re.fullmatch(r"([0-9]{4}\.[0-9]{4,5}|[a-z\-]+/[0-9]{7})(v[0-9]+)?", cleaned, flags=re.IGNORECASE)
    if m:
        base = m.group(1)
        ver = m.group(2).lower() if m.group(2) else None
        return base, ver
    return cleaned, None


def safe_texkey_dir(inspire_key: str) -> str:
    """Filesystem-safe folder name for an Inspire texkey (`Ai:2022htq` -> `Ai_2022htq`)."""
    return re.sub(r"[^A-Za-z0-9._-]+", "_", inspire_key.strip())


def _http_get(url: str, accept: str = "application/json", timeout: int = 25) -> bytes:
    # Ensure SSL_CERT_FILE adjustments are active in process env if needed
    env = augmented_env()
    if "SSL_CERT_FILE" in env:
        import os

        os.environ.setdefault("SSL_CERT_FILE", env["SSL_CERT_FILE"])
    req = urllib.request.Request(
        url,
        headers={
            "User-Agent": USER_AGENT,
            "Accept": accept,
        },
    )
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return resp.read()


def parse_inspire_hit(hit: dict[str, Any]) -> dict[str, Any]:
    meta = hit.get("metadata", {})
    recid = str(hit.get("id") or meta.get("control_number") or "")
    texkeys = meta.get("texkeys") or []
    inspire_key = texkeys[0] if texkeys else f"recid:{recid}"

    titles = meta.get("titles") or []
    title = titles[0].get("title", "") if titles else ""

    arxiv_eprints = meta.get("arxiv_eprints") or []
    arxiv_id = arxiv_eprints[0].get("value") if arxiv_eprints else None
    arxiv_categories = arxiv_eprints[0].get("categories", []) if arxiv_eprints else []

    dois = meta.get("dois") or []
    doi = dois[0].get("value") if dois else None

    authors = [
        a.get("full_name", "")
        for a in (meta.get("authors") or [])[:15]
        if a.get("full_name")
    ]
    abstracts = meta.get("abstracts") or []
    abstract = abstracts[0].get("value", "") if abstracts else ""

    return {
        "inspire_key": inspire_key,
        "inspire_recid": recid,
        "inspire_url": f"https://inspirehep.net/literature/{recid}" if recid else None,
        "title": title,
        "authors": authors,
        "arxiv_id": arxiv_id,
        "arxiv_categories": arxiv_categories,
        "doi": doi,
        "citation_count": meta.get("citation_count", 0),
        "earliest_date": meta.get("earliest_date"),
        "abstract": abstract,
    }


def search_inspire(query: str, size: int = 10) -> list[dict[str, Any]]:
    params = urllib.parse.urlencode({"q": query, "size": size})
    raw = _http_get(f"{INSPIRE_API}?{params}")
    payload = json.loads(raw.decode("utf-8"))
    hits = payload.get("hits", {}).get("hits", [])
    return [parse_inspire_hit(h) for h in hits]


def resolve_inspire_paper(identifier: str) -> dict[str, Any]:
    """Resolve an arXiv ID, Inspire texkey (`Author:2024xyz`), or recid to canonical metadata + BibTeX."""
    ident = identifier.strip()
    base_arxiv, explicit_ver = normalize_arxiv_id(ident)
    if re.fullmatch(r"[0-9]{4}\.[0-9]{4,5}|[a-z\-]+/[0-9]{7}", base_arxiv):
        query = f"eprint:{base_arxiv}"
    elif ":" in ident and not ident.lower().startswith("doi:"):
        query = f"texkeys:{ident}"
    elif ident.isdigit():
        query = f"recid:{ident}"
    else:
        query = ident

    results = search_inspire(query, size=3)
    if not results:
        raise LookupError(f"No InspireHEP record found for '{identifier}' (query: {query}).")

    record = results[0]
    if explicit_ver and record.get("arxiv_id"):
        record["requested_arxiv_version"] = f"{record['arxiv_id']}{explicit_ver}"

    recid = record.get("inspire_recid")
    if recid:
        try:
            bib_bytes = _http_get(f"{INSPIRE_API}/{recid}", accept="application/x-bibtex")
            record["bibtex"] = bib_bytes.decode("utf-8", errors="replace").strip()
        except Exception:
            record["bibtex"] = None
    return record
