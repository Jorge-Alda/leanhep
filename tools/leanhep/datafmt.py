"""Zero-dependency JSON and YAML serialization helpers.

Emits a deterministic, line-wrap-free YAML 1.2 subset (so git diffs are clean
and identical whether PyYAML is installed or not), and includes a stdlib YAML
subset parser capable of reading both canonical LeanHEP YAML and PyYAML-wrapped
flow scalars on bare CI/contributor Python installs without `pip` packages.
"""

from __future__ import annotations

import json
import re
from functools import lru_cache
from pathlib import Path
from typing import Any

try:
    import yaml as _pyyaml  # type: ignore[import-untyped]
except ImportError:
    _pyyaml = None


def _copy_tree(value: Any) -> Any:
    """Copy the containers of a parsed document, so callers can edit it without touching the cache."""
    if isinstance(value, dict):
        return {k: _copy_tree(v) for k, v in value.items()}
    if isinstance(value, list):
        return [_copy_tree(v) for v in value]
    return value


# Task status checks read the same files many thousands of times. The caches are keyed by
# the file's text (not its path or mtime), so a rewritten file is always parsed again.
@lru_cache(maxsize=8192)
def _parse_json(text: str) -> Any:
    return json.loads(text)


def load_json(path: Path, default: Any = None) -> Any:
    if not path.exists():
        return default
    return _copy_tree(_parse_json(path.read_text(encoding="utf-8")))


def dump_json(data: Any, path: Path) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")


_MD_CODE_SPAN_RE = re.compile(r"(`[^`]*`)")
_MD_HTML_TAG_START_RE = re.compile(r"<(?=[A-Za-z/!?])")
_MD_UNESCAPED_PIPE_RE = re.compile(r"(?<!\\)((?:\\\\)*)\|")


def sanitize_md_table_cell(value: Any) -> str:
    """Format arbitrary text safely for a single GFM Markdown table cell.

    - Escapes unescaped ``|`` as ``\\|`` (including inside inline code spans, per GFM).
    - Escapes HTML-like tag openers (e.g. ``<k>``, ``<k^2>``) outside inline code spans
      as ``&lt;`` so GitHub's HTML sanitizer does not strip bracket notation.
    - Joins multiple lines with ``<br>`` so newlines never split a Markdown table row.
    """
    text = str(value if value is not None else "")
    text = text.replace("\r\n", "\n").replace("\r", "\n").strip()
    if not text:
        return ""
    text = _MD_UNESCAPED_PIPE_RE.sub(r"\1\\|", text)

    parts = _MD_CODE_SPAN_RE.split(text)
    for idx in range(0, len(parts), 2):
        parts[idx] = _MD_HTML_TAG_START_RE.sub("&lt;", parts[idx])
    text = "".join(parts)

    lines = [ln.strip() for ln in text.split("\n")]
    return "<br>".join(ln for ln in lines if ln)


def _ends_with_unescaped_quote(s: str) -> bool:
    if len(s) < 2 or not s.endswith('"'):
        return False
    backslashes = 0
    i = len(s) - 2
    while i >= 0 and s[i] == "\\":
        backslashes += 1
        i -= 1
    return (backslashes % 2) == 0


def _unescape_yaml_double_quoted(inner: str) -> str:
    # Handle standard YAML/JSON escape sequences inside "..."
    out: list[str] = []
    i = 0
    n = len(inner)
    escapes = {
        "n": "\n",
        "r": "\r",
        "t": "\t",
        "\\": "\\",
        '"': '"',
        "/": "/",
        "b": "\b",
        "f": "\f",
        "0": "\0",
        " ": " ",
    }
    while i < n:
        ch = inner[i]
        if ch == "\\" and i + 1 < n:
            nxt = inner[i + 1]
            if nxt in escapes:
                out.append(escapes[nxt])
                i += 2
                continue
            if nxt == "u" and i + 5 < n:
                out.append(chr(int(inner[i + 2 : i + 6], 16)))
                i += 6
                continue
            if nxt == "U" and i + 9 < n:
                out.append(chr(int(inner[i + 2 : i + 10], 16)))
                i += 10
                continue
            if nxt == "x" and i + 3 < n:
                out.append(chr(int(inner[i + 2 : i + 4], 16)))
                i += 4
                continue
        out.append(ch)
        i += 1
    return "".join(out)


def _parse_scalar(token: str) -> Any:
    t = token.strip()
    if t == "" or t in ("null", "~", "Null", "NULL"):
        return None
    if t in ("true", "True", "TRUE"):
        return True
    if t in ("false", "False", "FALSE"):
        return False
    if t == "[]":
        return []
    if t == "{}":
        return {}
    if t.startswith('"') and _ends_with_unescaped_quote(t):
        try:
            return json.loads(t)
        except json.JSONDecodeError:
            return _unescape_yaml_double_quoted(t[1:-1])
    if len(t) >= 2 and t.startswith("'") and t.endswith("'"):
        return t[1:-1].replace("''", "'")
    if t.startswith("[") and t.endswith("]"):
        try:
            return json.loads(t)
        except json.JSONDecodeError:
            inner = t[1:-1].strip()
            return [_parse_scalar(part) for part in inner.split(",")] if inner else []
    if re.fullmatch(r"-?\d+", t):
        return int(t)
    if re.fullmatch(r"-?\d+\.\d+([eE][+-]?\d+)?", t):
        return float(t)
    return t


def _strip_comment(line: str) -> str:
    in_single = False
    in_double = False
    escaped = False
    for idx, ch in enumerate(line):
        if escaped:
            escaped = False
            continue
        if ch == "\\" and in_double:
            escaped = True
            continue
        if ch == "'" and not in_double:
            in_single = not in_single
        elif ch == '"' and not in_single:
            in_double = not in_double
        elif ch == "#" and not in_single and not in_double:
            if idx == 0 or line[idx - 1].isspace():
                return line[:idx].rstrip()
    return line.rstrip()


_BLOCK_HEADER_RE = re.compile(r"^([|>])([+-]?)([0-9]*)$")
_MAPPING_LINE_RE = re.compile(r'^("[^"]*"|\'[^\']*\'|[^"\':#][^:]*?):(?:\s+(.*))?$')


def _fallback_yaml_load(text: str) -> Any:
    stripped = text.strip()
    if not stripped:
        return None
    if stripped[0] in "{[":
        try:
            return json.loads(stripped)
        except json.JSONDecodeError:
            pass

    raw_lines = text.splitlines()
    n = len(raw_lines)

    def next_significant(idx: int) -> int:
        while idx < n:
            cleaned = _strip_comment(raw_lines[idx])
            if cleaned.strip() and cleaned.strip() != "---":
                return idx
            idx += 1
        return n

    def read_block_scalar(
        start_idx: int,
        parent_indent: int,
        folded: bool,
        chomp: str,
        explicit_indent: int | None,
    ) -> tuple[str, int]:
        collected: list[str] = []
        block_indent: int | None = (parent_indent + explicit_indent) if explicit_indent else None
        idx = start_idx
        while idx < n:
            raw = raw_lines[idx]
            if not raw.strip():
                collected.append("")
                idx += 1
                continue
            indent = len(raw) - len(raw.lstrip(" "))
            if block_indent is None:
                if indent <= parent_indent:
                    break
                block_indent = indent
            if indent < block_indent:
                break
            collected.append(raw[block_indent:])
            idx += 1
        while collected and collected[-1] == "":
            collected.pop()
        if folded:
            paragraphs = "\n".join(collected).split("\n\n")
            body = "\n\n".join(" ".join(p.splitlines()).strip() for p in paragraphs)
        else:
            body = "\n".join(collected)
        if chomp != "-" and body:
            body += "\n"
        return body, idx

    def read_value(v_str: str, idx: int, key_indent: int) -> tuple[Any, int]:
        bm = _BLOCK_HEADER_RE.fullmatch(v_str)
        if bm:
            folded = bm.group(1) == ">"
            chomp = bm.group(2)
            exp_ind = int(bm.group(3)) if bm.group(3) else None
            return read_block_scalar(idx + 1, key_indent, folded, chomp, exp_ind)

        # Multi-line double-quoted flow scalar: "foo...\n  bar"
        if v_str.startswith('"') and not _ends_with_unescaped_quote(v_str):
            acc = v_str[1:]
            cur_i = idx
            while cur_i + 1 < n:
                cur_i += 1
                nxt_raw = raw_lines[cur_i].strip()
                # Check if previous line ended with an unescaped line-continuation backslash
                bs = 0
                k = len(acc) - 1
                while k >= 0 and acc[k] == "\\":
                    bs += 1
                    k -= 1
                if (bs % 2) == 1:
                    # YAML escaped line break: drop trailing `\` and optional leading `\ ` on next line
                    acc = acc[:-1]
                    if nxt_raw.startswith("\\ "):
                        nxt_raw = " " + nxt_raw[2:]
                    elif nxt_raw.startswith("\\"):
                        nxt_raw = nxt_raw[1:]
                    acc += nxt_raw
                else:
                    acc += (" " if nxt_raw else "\n") + nxt_raw

                if _ends_with_unescaped_quote('"' + acc):
                    return _parse_scalar('"' + acc), cur_i + 1
            return _unescape_yaml_double_quoted(acc), cur_i + 1

        # Multi-line single-quoted flow scalar: 'foo\n  bar'
        if v_str.startswith("'") and not (len(v_str) >= 2 and v_str.endswith("'") and (v_str.count("'") % 2 == 0)):
            acc_sq = v_str
            cur_i = idx
            pending_newlines = 0
            while cur_i + 1 < n:
                cur_i += 1
                nxt_s = raw_lines[cur_i].strip()
                if nxt_s == "":
                    pending_newlines += 1
                    continue
                sep = ("\n" * pending_newlines) if pending_newlines > 0 else " "
                pending_newlines = 0
                acc_sq += sep + nxt_s
                if acc_sq.endswith("'") and (acc_sq.count("'") % 2 == 0):
                    return _parse_scalar(acc_sq), cur_i + 1
            return _parse_scalar(acc_sq + "'"), cur_i + 1

        # Single-line or multi-line wrapped plain unquoted scalar
        if v_str and v_str[0] not in "'\"[{":
            parts = [v_str]
            cur_i = idx
            while cur_i + 1 < n:
                peek_raw = raw_lines[cur_i + 1]
                if not peek_raw.strip():
                    break
                peek = _strip_comment(peek_raw)
                if not peek.strip():
                    cur_i += 1
                    continue
                p_indent = len(peek) - len(peek.lstrip(" "))
                p_body = peek[p_indent:]
                if p_indent <= key_indent:
                    break
                # Note: since `v_str` on `key:` was already non-empty and `p_indent > key_indent`,
                # this indented line cannot be a sibling/child sequence or sibling key; it is a wrapped scalar line.
                parts.append(p_body.strip())
                cur_i += 1
            return _parse_scalar(" ".join(parts)), cur_i + 1

        return _parse_scalar(v_str), idx + 1

    def parse_node(idx: int, min_indent: int) -> tuple[Any, int]:
        idx = next_significant(idx)
        if idx >= n:
            return None, idx
        line = _strip_comment(raw_lines[idx])
        indent = len(line) - len(line.lstrip(" "))
        if indent < min_indent:
            return None, idx
        content = line[indent:]

        if content.startswith("- ") or content == "-":
            items: list[Any] = []
            while idx < n:
                idx = next_significant(idx)
                if idx >= n:
                    break
                cur = _strip_comment(raw_lines[idx])
                cur_indent = len(cur) - len(cur.lstrip(" "))
                if cur_indent != indent:
                    break
                cur_body = cur[cur_indent:]
                if not (cur_body.startswith("- ") or cur_body == "-"):
                    break
                rest = cur_body[1:].strip()
                if not rest:
                    val, idx = parse_node(idx + 1, indent + 1)
                    items.append(val)
                else:
                    mm = _MAPPING_LINE_RE.match(rest)
                    if mm:
                        k = mm.group(1)
                        v_str = (mm.group(2) or "").strip()
                        obj: dict[str, Any] = {}
                        key_name = str(_parse_scalar(k))
                        if v_str == "":
                            next_i = next_significant(idx + 1)
                            if next_i < n:
                                nl = _strip_comment(raw_lines[next_i])
                                ni = len(nl) - len(nl.lstrip(" "))
                                if ni > cur_indent + 2 or (ni >= cur_indent + 2 and nl.lstrip().startswith("-")):
                                    val, idx = parse_node(next_i, cur_indent + 2)
                                    obj[key_name] = val
                                else:
                                    obj[key_name] = None
                                    idx += 1
                            else:
                                obj[key_name] = None
                                idx = next_i
                        else:
                            val, idx = read_value(v_str, idx, cur_indent + 2)
                            obj[key_name] = val

                        extra_idx = next_significant(idx)
                        if extra_idx < n:
                            extra_line = _strip_comment(raw_lines[extra_idx])
                            extra_indent = len(extra_line) - len(extra_line.lstrip(" "))
                            if extra_indent >= cur_indent + 2 and not extra_line.lstrip().startswith("-"):
                                more, idx = parse_node(extra_idx, cur_indent + 2)
                                if isinstance(more, dict):
                                    obj.update(more)
                        items.append(obj)
                    else:
                        val, idx = read_value(rest, idx, cur_indent + 2)
                        items.append(val)
            return items, idx

        mapping: dict[str, Any] = {}
        while idx < n:
            idx = next_significant(idx)
            if idx >= n:
                break
            cur = _strip_comment(raw_lines[idx])
            cur_indent = len(cur) - len(cur.lstrip(" "))
            if cur_indent != indent:
                break
            cur_body = cur[cur_indent:]
            if cur_body.startswith("- ") or cur_body == "-":
                break
            mm = _MAPPING_LINE_RE.match(cur_body)
            if not mm:
                break
            key_name = str(_parse_scalar(mm.group(1)))
            v_str = (mm.group(2) or "").strip()
            if v_str == "":
                next_i = next_significant(idx + 1)
                if next_i < n:
                    nl = _strip_comment(raw_lines[next_i])
                    ni = len(nl) - len(nl.lstrip(" "))
                    if ni > cur_indent or (ni == cur_indent and nl.lstrip().startswith("-")):
                        val, idx = parse_node(next_i, cur_indent)
                        mapping[key_name] = val
                    else:
                        mapping[key_name] = None
                        idx += 1
                else:
                    mapping[key_name] = None
                    idx = next_i
            else:
                val, idx = read_value(v_str, idx, cur_indent)
                mapping[key_name] = val
        return mapping, idx

    result, _ = parse_node(0, 0)
    return result


def _format_scalar(val: Any) -> str:
    if val is None:
        return "null"
    if isinstance(val, bool):
        return "true" if val else "false"
    if isinstance(val, (int, float)):
        return str(val)
    s = str(val)
    if s == "" or "\n" in s or "\r" in s or "\t" in s:
        return json.dumps(s, ensure_ascii=False)
    if any(ch in s for ch in ":#{}[]&*!|>'\"%@`\\") or s.strip() != s:
        return json.dumps(s, ensure_ascii=False)
    if s.lower() in ("null", "true", "false", "~", "yes", "no", "on", "off") or re.fullmatch(
        r"-?\d+(\.\d+)?([eE][+-]?\d+)?", s
    ):
        return json.dumps(s, ensure_ascii=False)
    return s


def _can_use_clean_block_scalar(s: str) -> bool:
    """True when `|-` block scalar round-trips byte-identically in both PyYAML and stdlib loader."""
    if "\n" not in s or "\r" in s or "\t" in s or s.endswith("\n"):
        return False
    lines = s.split("\n")
    if not lines or not lines[0] or lines[0].startswith(" "):
        return False
    return all(not ln.endswith(" ") for ln in lines)


def _fallback_yaml_dump(data: Any, indent: int = 0) -> str:
    pad = " " * indent
    if isinstance(data, dict):
        if not data:
            return f"{pad}{{}}\n"
        lines: list[str] = []
        for k, v in data.items():
            key_s = _format_scalar(str(k))
            if isinstance(v, str) and _can_use_clean_block_scalar(v):
                lines.append(f"{pad}{key_s}: |-")
                for sub in v.split("\n"):
                    lines.append(f"{pad}  {sub}" if sub else "")
            elif isinstance(v, dict):
                if not v:
                    lines.append(f"{pad}{key_s}: {{}}")
                else:
                    lines.append(f"{pad}{key_s}:")
                    lines.append(_fallback_yaml_dump(v, indent + 2).rstrip("\n"))
            elif isinstance(v, list):
                if not v:
                    lines.append(f"{pad}{key_s}: []")
                else:
                    lines.append(f"{pad}{key_s}:")
                    lines.append(_fallback_yaml_dump(v, indent + 2).rstrip("\n"))
            else:
                lines.append(f"{pad}{key_s}: {_format_scalar(v)}")
        return "\n".join(lines) + "\n"
    if isinstance(data, list):
        if not data:
            return f"{pad}[]\n"
        lines = []
        for item in data:
            if isinstance(item, dict) and item:
                rendered = _fallback_yaml_dump(item, indent + 2).rstrip("\n").splitlines()
                first = rendered[0].lstrip(" ")
                lines.append(f"{pad}- {first}")
                lines.extend(rendered[1:])
            elif isinstance(item, (list, dict)):
                lines.append(f"{pad}-")
                lines.append(_fallback_yaml_dump(item, indent + 2).rstrip("\n"))
            else:
                lines.append(f"{pad}- {_format_scalar(item)}")
        return "\n".join(lines) + "\n"
    return f"{pad}{_format_scalar(data)}\n"


def load_yaml(path: Path, default: Any = None) -> Any:
    if not path.exists():
        return default
    loaded = _copy_tree(_parse_yaml(path.read_text(encoding="utf-8"), _pyyaml))
    return default if loaded is None else loaded


@lru_cache(maxsize=8192)
def _parse_yaml(text: str, parser: Any) -> Any:
    return parser.safe_load(text) if parser is not None else _fallback_yaml_load(text)


def dump_yaml(data: Any, path: Path) -> None:
    """Always emit canonical line-wrap-free YAML so stdlib and PyYAML parse identically."""
    path.parent.mkdir(parents=True, exist_ok=True)
    rendered = _fallback_yaml_dump(data)
    path.write_text(rendered, encoding="utf-8")
