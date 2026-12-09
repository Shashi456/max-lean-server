"""Lean 4 `(header, body)` parser, routing classifier, and line-preserving option injector."""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
import os
from pathlib import Path
import re
from typing import Any, Collection, Mapping

_OPTION_NAME_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_.]*\Z")
_SAFE_STR_OPTION_RE = re.compile(r"^[A-Za-z0-9_./:-]{1,128}\Z")
_INTROSPECT_TOKENS = ("#min_imports", "#redundant_imports", "#find_home", "minImports")
_HEADER_LINE_RE = re.compile(r"^(?:module\b|prelude\b|(?:public\s+)?(?:meta\s+)?import\b)")


class RoutingMode(str, Enum):
    CACHED_HEADER = "cached_header"
    EMPTY_HEADER = "empty_header"
    WHOLE_FILE_FRESH = "whole_file_fresh"


@dataclass(frozen=True, slots=True)
class ImportClause:
    module: str
    is_public: bool = False
    is_meta: bool = False
    is_all: bool = False

    @property
    def is_plain_import(self) -> bool:
        return not (self.is_public or self.is_meta or self.is_all)

    def format_canonical(self) -> str:
        parts = [p for p, on in (("public", self.is_public), ("meta", self.is_meta)) if on]
        return " ".join([*parts, "import", *(["all"] if self.is_all else []), self.module])


@dataclass(frozen=True, slots=True)
class ParsedSnippet:
    routing_mode: RoutingMode
    raw_header: str
    canonical_header: str
    import_clauses: tuple[ImportClause, ...]
    body: str
    line_aligned_body: str
    header_line_count: int
    body_col_offset: int

    @property
    def imports(self) -> tuple[str, ...]:
        return tuple(c.module if c.is_plain_import else c.format_canonical() for c in self.import_clauses)

    @property
    def is_empty_header(self) -> bool:
        return self.routing_mode == RoutingMode.EMPTY_HEADER

    @property
    def is_whole_file_fresh(self) -> bool:
        return self.routing_mode == RoutingMode.WHOLE_FILE_FRESH

    @property
    def is_canonical_mathlib(self) -> bool:
        return self.routing_mode == RoutingMode.CACHED_HEADER and len(self.import_clauses) == 1 and self.import_clauses[0].is_plain_import and self.import_clauses[0].module == "Mathlib"

    def is_mathlib_closure_equivalent(self, mathlib_closure: Collection[str] | None = None) -> bool:
        if self.routing_mode != RoutingMode.CACHED_HEADER or not self.import_clauses or not all(c.is_plain_import for c in self.import_clauses) or self.import_clauses[0].module != "Mathlib":
            return False
        return len(self.import_clauses) == 1 or bool(mathlib_closure and not any(t in self.body for t in _INTROSPECT_TOKENS) and all(c.module in mathlib_closure for c in self.import_clauses[1:]))

    def can_promote_to_mathlib(self, mathlib_closure: Collection[str] | None = None) -> bool:
        if self.routing_mode != RoutingMode.CACHED_HEADER or not self.import_clauses or not all(c.is_plain_import for c in self.import_clauses):
            return False
        return self.is_canonical_mathlib or bool(mathlib_closure and all(c.module in mathlib_closure for c in self.import_clauses))


_is_ascii_start = lambda ch: ("a" <= ch <= "z") or ("A" <= ch <= "Z") or ch == "_"
_is_ident_cont = lambda ch: _is_ascii_start(ch) or ("0" <= ch <= "9") or ch in ("'", "!", "?") or (ord(ch) > 127 and ch not in ("«", "»"))


def _skip_trivia(code: str, pos: int, n: int) -> int:
    while pos < n:
        ch = code[pos]
        if ch in (" ", "\r", "\n"):
            pos += 1
        elif ch == "\t":
            raise ValueError("Tab character in header")
        elif ch == "-" and pos + 1 < n and code[pos + 1] == "-":
            pos = n if (nl := code.find("\n", pos + 2)) == -1 else nl + 1
        elif ch == "/" and pos + 1 < n and code[pos + 1] == "-":
            if pos + 2 < n and code[pos + 2] in ("-", "!"):
                break
            depth, pos = 1, pos + 2
            while pos < n and depth > 0:
                two = code[pos : pos + 2]
                if two in ("/-", "-/"):
                    depth += 1 if two == "/-" else -1
                    pos += 2
                else:
                    pos += 1
            if depth != 0:
                raise ValueError("Unclosed block comment in header")
        else:
            break
    return pos


def _read_kw(code: str, pos: int, n: int, kw: str) -> int | None:
    end = pos + len(kw)
    return end if (end <= n and code.startswith(kw, pos) and (end == n or not _is_ident_cont(code[end]))) else None


def _read_module_name(code: str, pos: int, n: int) -> tuple[str, int] | None:
    start = pos
    if pos >= n:
        return None
    while pos < n:
        ch = code[pos]
        if ch == "«":
            close = code.find("»", pos + 1)
            if close == -1 or close == pos + 1 or "\n" in code[pos + 1 : close] or "\r" in code[pos + 1 : close]:
                raise ValueError("Malformed guillemet identifier")
            pos = close + 1
        elif _is_ascii_start(ch):
            pos += 1
            while pos < n and (_is_ascii_start(code[pos]) or ("0" <= code[pos] <= "9") or code[pos] == "'"):
                pos += 1
            if pos < n and ord(code[pos]) > 127 and code[pos] not in ("«", "»"):
                raise ValueError("Non-ASCII unescaped module identifier")
        elif ord(ch) > 127:
            raise ValueError("Non-ASCII unescaped module identifier")
        else:
            return None
        if pos < n and code[pos] == ".":
            pos += 1
            if pos >= n:
                raise ValueError("Trailing dot in module identifier")
            continue
        break
    return code[start:pos], pos


def _try_read_import_clause(code: str, pos: int, n: int) -> tuple[ImportClause, int] | None:
    p = pos
    if (pub_end := _read_kw(code, p, n, "public")) is not None:
        p = _skip_trivia(code, pub_end, n)
    if (meta_end := _read_kw(code, p, n, "meta")) is not None:
        p = _skip_trivia(code, meta_end, n)
    if (imp_end := _read_kw(code, p, n, "import")) is None:
        return None
    p2, is_all = _skip_trivia(code, imp_end, n), False
    if (all_end := _read_kw(code, p2, n, "all")) is not None:
        p3 = _skip_trivia(code, all_end, n)
        if p3 < n and (code[p3] == "«" or _is_ascii_start(code[p3]) or ord(code[p3]) > 127):
            is_all, p2 = True, p3
    if (mod_res := _read_module_name(code, p2, n)) is None:
        raise ValueError("Malformed import module identifier")
    return ImportClause(mod_res[0], pub_end is not None, meta_end is not None, is_all), mod_res[1]


def parse_lean_snippet(code: str) -> ParsedSnippet:
    n, pos, last_end, has_mod, has_pre, clauses = len(code), 0, 0, False, False, []
    try:
        p = _skip_trivia(code, 0, n)
        if (mod_end := _read_kw(code, p, n, "module")) is not None:
            has_mod, pos, last_end = True, mod_end, mod_end
            p = _skip_trivia(code, pos, n)
        if (pre_end := _read_kw(code, p, n, "prelude")) is not None:
            has_pre, pos, last_end = True, pre_end, pre_end
        while (res := _try_read_import_clause(code, _skip_trivia(code, pos, n), n)) is not None:
            clauses.append(res[0])
            pos = last_end = res[1]
        if not clauses and not has_pre and not has_mod:
            return ParsedSnippet(RoutingMode.EMPTY_HEADER, "", "", (), code, code, 0, 0)
        after_trivia = _skip_trivia(code, last_end, n)
    except ValueError:
        return ParsedSnippet(RoutingMode.WHOLE_FILE_FRESH, "", "", (), code, code, 0, 0)

    if has_mod or has_pre or len({c.module for c in clauses}) != len(clauses) or any(not c.is_plain_import for c in clauses):
        canon = [*(["module"] if has_mod else []), *(["prelude"] if has_pre else []), *(c.format_canonical() for c in clauses)]
        return ParsedSnippet(RoutingMode.WHOLE_FILE_FRESH, "", "\n".join(canon), tuple(clauses), code, code, 0, 0)

    raw_hdr = code[:after_trivia]
    h_lines = raw_hdr.count("\n")
    col_off = (after_trivia - (code.rfind("\n", 0, after_trivia) + 1)) if after_trivia < n else 0
    body = (" " * col_off) + code[after_trivia:]
    return ParsedSnippet(RoutingMode.CACHED_HEADER, raw_hdr, "\n".join(c.format_canonical() for c in clauses), tuple(clauses), body, ("\n" * h_lines) + body, h_lines, col_off)


def strip_lean_comments_and_strings(text: str) -> str:
    out, n, i, depth = [], len(text), 0, 0
    while i < n:
        two = text[i : i + 2]
        if depth > 0:
            if two in ("/-", "-/"):
                depth += 1 if two == "/-" else -1
                i += 2
                if depth == 0:
                    out.append(" ")
            else:
                if text[i] == "\n":
                    out.append("\n")
                i += 1
        elif two == "/-":
            depth, i = 1, i + 2
        elif two == "--":
            i = n if (nl := text.find("\n", i + 2)) == -1 else nl
        elif text[i] == "'" and (i == 0 or not _is_ident_cont(text[i - 1])):
            if i + 3 < n and text[i + 1] == "\\" and text[i + 3] == "'":
                out.append("' '")
                i += 4
            elif i + 2 < n and text[i + 1] not in ("'", "\n", "\\") and text[i + 2] == "'":
                out.append("' '")
                i += 3
            else:
                out.append("'")
                i += 1
        elif text[i] == '"':
            out.append('""')
            i += 1
            while i < n and text[i] != '"':
                i += 2 if text[i] == "\\" else 1
            i += 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def _module_relpath(module: str, suffix: str) -> Path:
    segs, cur, in_guil = [], [], False
    for ch in module:
        if ch in ("«", "»"):
            in_guil = ch == "«"
        elif ch == "." and not in_guil:
            segs.append("".join(cur))
            cur = []
        else:
            cur.append(ch)
    if cur:
        segs.append("".join(cur))
    return Path(*segs[:-1], f"{segs[-1]}{suffix}") if len(segs) > 1 else Path(f"{segs[0] if segs else module}{suffix}")


def resolve_mathlib_closure_from_disk(
    project_dir: str | Path, *, lean_path: str | None = None, lean_sysroot: str | None = None
) -> frozenset[str]:
    proj = Path(project_dir)
    if not proj.is_dir():
        return frozenset()
    olean_roots, seen_olean = [], set()

    def _add_olean(p: Path) -> None:
        if p.is_dir() and (rp := p.resolve()) not in seen_olean:
            seen_olean.add(rp)
            olean_roots.append(rp)

    for entry in (lean_path if lean_path is not None else os.environ.get("LEAN_PATH", "")).split(os.pathsep):
        if entry.strip():
            _add_olean(Path(entry.strip()))
    pkgs_dir = proj / ".lake" / "packages"
    pkg_roots = [proj, *(sorted(p for p in pkgs_dir.iterdir() if p.is_dir()) if pkgs_dir.is_dir() else ())]
    for base in pkg_roots:
        for rel in (".lake/build/lib/lean", ".lake/build/lib", "build/lib"):
            _add_olean(base / rel)
    raw_sys = lean_sysroot if lean_sysroot is not None else os.environ.get("LEAN_SYSROOT", "")
    if raw_sys:
        _add_olean(Path(raw_sys) / "lib" / "lean")
    if not olean_roots:
        return frozenset()

    src_roots = [*pkg_roots, *([Path(raw_sys) / "src" / "lean"] if raw_sys and (Path(raw_sys) / "src" / "lean").is_dir() else [])]
    has_olean = lambda mod: any((r / _module_relpath(mod, ".olean")).is_file() for r in olean_roots)
    find_src = lambda mod: next((r / _module_relpath(mod, ".lean") for r in src_roots if (r / _module_relpath(mod, ".lean")).is_file()), None)
    if not has_olean("Mathlib") or find_src("Mathlib") is None:
        return frozenset()

    closure, queue, visited = {"Mathlib", "Init"}, ["Mathlib"], set()
    while queue:
        if (cur_mod := queue.pop()) in visited:
            continue
        visited.add(cur_mod)
        if (src_file := find_src(cur_mod)) is None:
            continue
        try:
            with src_file.open("rb") as f:
                head_txt = f.read(524288).decode("utf-8", errors="replace")
        except OSError:
            continue
        for clause in parse_lean_snippet(head_txt).import_clauses:
            if clause.module not in closure and has_olean(clause.module):
                closure.add(clause.module)
                queue.append(clause.module)
    return frozenset(closure)


def validate_and_format_lean_options(options: Mapping[str, Any] | None) -> tuple[str, tuple[tuple[str, Any], ...]]:
    if not options:
        return "", ()
    cmds, items = [], []
    for key in sorted(options.keys()):
        if not isinstance(key, str) or not _OPTION_NAME_RE.match(key):
            raise ValueError(f"Invalid Lean option name: {key!r}")
        val = options[key]
        if isinstance(val, bool):
            lit = "true" if val else "false"
        elif isinstance(val, int) and 0 <= val <= 10**12:
            lit = str(val)
        elif isinstance(val, str) and _SAFE_STR_OPTION_RE.match(val):
            lit = f'"{val}"'
        else:
            raise ValueError(f"Invalid value for Lean option {key!r}: {val!r}")
        cmds.append(f"set_option {key} {lit}")
        items.append((key, val))
    return " ".join(cmds), tuple(items)


def inject_options_into_aligned_body(
    parsed: ParsedSnippet, options: Mapping[str, Any] | None, *, baked_options: Mapping[str, Any] | None = None
) -> tuple[str, bool]:
    eff = {k: v for k, v in options.items() if baked_options.get(k) != v} if (options and baked_options) else options
    if not (cmd_str := validate_and_format_lean_options(eff)[0]):
        return parsed.line_aligned_body, False
    if parsed.header_line_count >= 1 and parsed.line_aligned_body.startswith("\n"):
        return cmd_str + parsed.line_aligned_body, False
    return f"{cmd_str}\n{parsed.line_aligned_body}", True


def inject_options_into_whole_file(code: str, parsed: ParsedSnippet, options: Mapping[str, Any] | None) -> tuple[str, bool]:
    if not (cmd_str := validate_and_format_lean_options(options)[0]):
        return code, False
    if parsed.routing_mode == RoutingMode.EMPTY_HEADER:
        return f"{cmd_str}\n{code}", True
    if parsed.routing_mode == RoutingMode.CACHED_HEADER and (hdr := parsed.raw_header):
        sep = "" if hdr.endswith("\n") else "\n"
        return f"{hdr}{sep}{cmd_str}\n{code[len(hdr):]}", True

    lines, insert_after, block_depth = code.splitlines(keepends=True), 0, 0
    for idx, ln in enumerate(lines):
        s = ln.strip()
        if "/*" not in s and "/-" in s:
            block_depth += s.count("/-") - s.count("-/")
        elif "-/" in s and block_depth > 0:
            block_depth = max(0, block_depth - s.count("-/"))
        if block_depth > 0 or not s or s.startswith("--"):
            continue
        if not _HEADER_LINE_RE.match(s):
            break
        insert_after = idx + 1
    prefix = "".join(lines[:insert_after])
    p_sep = "" if (not prefix or prefix.endswith("\n")) else "\n"
    return f"{prefix}{p_sep}{cmd_str}\n{''.join(lines[insert_after:])}", True


def parse_lakefile_lean_options(project_dir: str | Path) -> dict[str, Any]:
    proj, out = Path(project_dir), {}
    for fname in ("lakefile.lean", "lakefile.toml"):
        if (fpath := proj / fname).is_file():
            try:
                txt = fpath.read_text(encoding="utf-8", errors="replace")
            except OSError:
                continue
            for opt_name in ("autoImplicit", "relaxedAutoImplicit", "pp.unicode.fun"):
                if m := re.search(rf"(?:`{re.escape(opt_name)}\s*,\s*|{re.escape(opt_name)}\s*=\s*)(true|false)\b", txt):
                    out[opt_name] = m.group(1) == "true"
    return out
