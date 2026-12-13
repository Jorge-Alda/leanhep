"""Zero-dependency JSON and YAML serialization helpers.

Uses PyYAML (`yaml`) automatically when installed, and falls back to a clean
Python stdlib YAML subset reader/emitter (plus JSON-as-YAML compatibility) so
`./leanhep-cli` runs out of the box on bare systems before any pip packages exist.
"""

from __future__ import annotations

import json
import re
from pathlib import Path
from typing import Any

try:
    import yaml as _pyyaml  # type: ignore[import-untyped]
except ImportError:
    _pyyaml = None


def load_json(path: Path, default: Any = None) -> Any:
    if not path.exists():
        return default
    return json.loads(path.read_text(encoding="utf-8"))


def dump_json(data: Any, path: Path) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")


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
    if (t.startswith('"') and t.endswith('"')) or (t.startswith("'") and t.endswith("'")):
        if t.startswith('"'):
            try:
                return json.loads(t)
            except json.JSONDecodeError:
                return t[1:-1]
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

    def read_block_scalar(start_idx: int, parent_indent: int, folded: bool) -> tuple[str, int]:
        collected: list[str] = []
        block_indent: int | None = None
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
            joined = "\n\n".join(" ".join(p.splitlines()).strip() for p in paragraphs)
            return joined, idx
        return "\n".join(collected) + ("\n" if collected else ""), idx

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
                elif ":" in rest and not rest.startswith(('"', "'")):
                    k, _, v_part = rest.partition(":")
                    v_str = v_part.strip()
                    obj: dict[str, Any] = {}
                    key_name = _parse_scalar(k)
                    if v_str in ("|", "|-", ">", ">-"):
                        val, idx = read_block_scalar(idx + 1, cur_indent + 2, v_str.startswith(">"))
                        if v_str.endswith("-"):
                            val = val.rstrip("\n")
                        obj[str(key_name)] = val
                    elif v_str == "":
                        val, idx = parse_node(idx + 1, cur_indent + 2)
                        obj[str(key_name)] = val
                    else:
                        obj[str(key_name)] = _parse_scalar(v_str)
                        idx += 1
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
                    items.append(_parse_scalar(rest))
                    idx += 1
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
            if cur_body.startswith("- ") or cur_body == "-" or ":" not in cur_body:
                break
            k, _, v_part = cur_body.partition(":")
            key_name = str(_parse_scalar(k))
            v_str = v_part.strip()
            if v_str in ("|", "|-", ">", ">-"):
                val, idx = read_block_scalar(idx + 1, cur_indent, v_str.startswith(">"))
                if v_str.endswith("-"):
                    val = val.rstrip("\n")
                mapping[key_name] = val
            elif v_str == "":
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
                mapping[key_name] = _parse_scalar(v_str)
                idx += 1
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
    if s == "" or any(ch in s for ch in ":#{}[]&*!|>'\"%@`") or s.strip() != s:
        return json.dumps(s, ensure_ascii=False)
    if s.lower() in ("null", "true", "false", "~") or re.fullmatch(r"-?\d+(\.\d+)?", s):
        return json.dumps(s, ensure_ascii=False)
    return s


def _fallback_yaml_dump(data: Any, indent: int = 0) -> str:
    pad = " " * indent
    if isinstance(data, dict):
        if not data:
            return f"{pad}{{}}\n"
        lines: list[str] = []
        for k, v in data.items():
            key_s = _format_scalar(str(k))
            if isinstance(v, str) and "\n" in v:
                lines.append(f"{pad}{key_s}: |")
                for sub in v.rstrip("\n").splitlines():
                    lines.append(f"{pad}  {sub}")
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
    text = path.read_text(encoding="utf-8")
    if _pyyaml is not None:
        loaded = _pyyaml.safe_load(text)
        return default if loaded is None else loaded
    loaded = _fallback_yaml_load(text)
    return default if loaded is None else loaded


def dump_yaml(data: Any, path: Path) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    if _pyyaml is not None:
        rendered = _pyyaml.safe_dump(
            data,
            sort_keys=False,
            allow_unicode=True,
            default_flow_style=False,
            width=100,
        )
    else:
        rendered = _fallback_yaml_dump(data)
    path.write_text(rendered, encoding="utf-8")
