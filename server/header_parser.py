"""Lean 4 `(header, body)` parser, routing classifier, and line-preserving option injector."""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
import os
from pathlib import Path
import re
from typing import Any, Collection, Mapping

try:
    import tomllib as _tomllib
except ImportError:
    _tomllib = None  # type: ignore[assignment]

_OPTION_NAME_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_.]*\Z")
_SAFE_STR_OPTION_RE = re.compile(r"^[A-Za-z0-9_./:-]{1,128}\Z")
_INTROSPECT_TOKENS = (
    "#min_imports", "#redundant_imports", "#find_home", "minImports",
    "header.imports", "moduleNames", "getEnv", "importModules",
)
_COMMAND_EFFECT_RE = re.compile(
    r"(?:#eval\b"
    r"|\brun_(?:cmd|elab|meta|tac)\b|\bby_elab\b|\belab(?:_rules)?\b"
    r"|\bd?simproc_decl\b|\bdeclare_aesop_rule_sets\b|\bregister_(?:simp_attr|label_attr|option)\b"
    r"|\b(?:builtin_)?initialize\b|\bunsafe\b|\bextern\b|\bimplemented_by\b"
    r"|\bIO\.(?:FS|Process|monoMsNow|monoNanosNow|rand|getEnv|getRandomBytes|asTask|sleep|println)\b"
    r"|\bStd\.Time\.|\bTask\.spawn\b|\bSystem\.FilePath\b|\bopen\s+IO\b"
    r"|\b(?:inheritedTraceOptions|getFileMap|fileMap|include_str|lintersRef|persistentEnvExtensionsRef)\b"
    r"|«(?:IO|Lean|Elab|System|elab|run_|initialize))"
)
_HEADER_LINE_RE = re.compile(r"^(?:module\b|prelude\b|(?:public\s+)?(?:meta\s+)?import\b)")
_MOD_SEG_RE = re.compile(r"(?:«[^»]*»|[^.])+")
_BLOCKED_EXACT_OPTIONS = frozenset({"debug", "warn.sorry", "linter.sorry", "interpreter"})
_BLOCKED_OPTION_PREFIXES = ("debug.", "interpreter.")
_OPT_GUARD_SUFFIX = " section _lean_opt_guard_ end _lean_opt_guard_"
_GUIL_STRIP = {ord("«"): None, ord("»"): None}
_is_ascii_start = lambda ch: ("a" <= ch <= "z") or ("A" <= ch <= "Z") or ch == "_"
_is_ident_cont = lambda ch: _is_ascii_start(ch) or ("0" <= ch <= "9") or ch in ("'", "!", "?") or (ord(ch) > 127 and ch not in ("«", "»"))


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
        return " ".join([*(p for p, on in (("public", self.is_public), ("meta", self.is_meta)) if on), "import", *(["all"] if self.is_all else []), self.module])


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

    def _has_plain_imports(self) -> bool:
        return self.routing_mode == RoutingMode.CACHED_HEADER and bool(self.import_clauses) and all(c.is_plain_import for c in self.import_clauses)

    def is_mathlib_closure_equivalent(self, mathlib_closure: Collection[str] | None = None) -> bool:
        if not self._has_plain_imports() or self.import_clauses[0].module != "Mathlib":
            return False
        if len(self.import_clauses) == 1:
            return True
        if not mathlib_closure:
            return False
        stripped = strip_lean_comments_and_strings(self.body)
        if any(t in stripped for t in _INTROSPECT_TOKENS) or _COMMAND_EFFECT_RE.search(stripped) is not None:
            return False
        return all(c.module in mathlib_closure for c in self.import_clauses[1:])

    def can_promote_to_mathlib(self, mathlib_closure: Collection[str] | None = None) -> bool:
        return self._has_plain_imports() and (self.is_canonical_mathlib or bool(mathlib_closure and all(c.module in mathlib_closure for c in self.import_clauses)))


def _skip_trivia(code: str, pos: int, n: int, *, strict: bool = True) -> int:
    if strict and pos == 0 and n > 0 and code[0] == "\ufeff":
        raise ValueError("Leading UTF-8 BOM in header")
    while pos < n:
        ch, two = code[pos], code[pos : pos + 2]
        if ch in (" ", "\n") or (not strict and ch in ("\t", "\r")):
            pos += 1
        elif ch == "\r":
            if pos + 1 >= n or code[pos + 1] != "\n":
                raise ValueError("Isolated carriage return in header")
            pos += 2
        elif ch == "\t":
            raise ValueError("Tab character in header")
        elif two == "--":
            nl = code.find("\n", pos + 2)
            seg = code[pos + 2 : (n if nl == -1 else nl)]
            if strict and "\r" in (seg[:-1] if seg.endswith("\r") and nl != -1 else seg):
                raise ValueError("Isolated carriage return in header line comment")
            pos = n if nl == -1 else nl + 1
        elif two == "/-" and not (pos + 2 < n and code[pos + 2] in ("-", "!")):
            depth, pos = 1, pos + 2
            while pos < n and depth > 0:
                if (c2 := code[pos : pos + 2]) in ("/-", "-/"):
                    depth, pos = depth + (1 if c2 == "/-" else -1), pos + 2
                elif strict and code[pos] == "\r":
                    if pos + 1 >= n or code[pos + 1] != "\n":
                        raise ValueError("Isolated carriage return in header block comment")
                    pos += 2
                else:
                    pos += 1
            if depth != 0:
                if strict:
                    raise ValueError("Unclosed block comment in header")
                return -1
        else:
            break
    return pos


def _read_kw(code: str, pos: int, n: int, kw: str) -> int | None:
    end = pos + len(kw)
    return end if (end <= n and code.startswith(kw, pos) and (end == n or not _is_ident_cont(code[end]))) else None


def _try_read_import_clause(code: str, pos: int, n: int) -> tuple[ImportClause, int] | None:
    p = _skip_trivia(code, pub_end, n) if (pub_end := _read_kw(code, pos, n, "public")) is not None else pos
    if (meta_end := _read_kw(code, p, n, "meta")) is not None:
        p = _skip_trivia(code, meta_end, n)
    if (imp_end := _read_kw(code, p, n, "import")) is None:
        return None
    p2, is_all = _skip_trivia(code, imp_end, n), False
    if (all_end := _read_kw(code, p2, n, "all")) is not None and (p3 := _skip_trivia(code, all_end, n)) < n and (code[p3] == "«" or _is_ascii_start(code[p3]) or ord(code[p3]) > 127):
        is_all, p2 = True, p3
    if p2 >= n:
        raise ValueError("Malformed import module identifier")
    start = mp = p2
    while mp < n:
        ch = code[mp]
        if ch == "«":
            close = code.find("»", mp + 1)
            if close <= mp + 1 or "\n" in code[mp + 1 : close] or "\r" in code[mp + 1 : close]:
                raise ValueError("Malformed guillemet identifier")
            mp = close + 1
        elif _is_ascii_start(ch):
            mp += 1
            while mp < n and (_is_ascii_start(code[mp]) or ("0" <= code[mp] <= "9") or code[mp] == "'"):
                mp += 1
            if mp < n and ord(code[mp]) > 127 and code[mp] not in ("«", "»"):
                raise ValueError("Non-ASCII unescaped module identifier")
        else:
            raise ValueError("Non-ASCII unescaped module identifier" if ord(ch) > 127 else "Malformed import module identifier")
        if mp < n and code[mp] == ".":
            mp += 1
            if mp >= n:
                raise ValueError("Trailing dot in module identifier")
            continue
        break
    return ImportClause(code[start:mp], pub_end is not None, meta_end is not None, is_all), mp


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

    raw_hdr = code[:after_trivia]
    if has_mod or has_pre or len({c.module for c in clauses}) != len(clauses) or any(not c.is_plain_import for c in clauses):
        canon = [*(["module"] if has_mod else []), *(["prelude"] if has_pre else []), *(c.format_canonical() for c in clauses)]
        return ParsedSnippet(RoutingMode.WHOLE_FILE_FRESH, raw_hdr, "\n".join(canon), tuple(clauses), code, code, 0, 0)

    h_lines = raw_hdr.count("\n")
    col_off = (after_trivia - (code.rfind("\n", 0, after_trivia) + 1)) if after_trivia < n else 0
    body = (" " * col_off) + code[after_trivia:]
    return ParsedSnippet(RoutingMode.CACHED_HEADER, raw_hdr, "\n".join(c.format_canonical() for c in clauses), tuple(clauses), body, ("\n" * h_lines) + body, h_lines, col_off)


def strip_lean_comments_and_strings(text: str) -> str:
    out, interp_stack = [], []
    n, i, depth, prev_ch = len(text), 0, 0, ""

    def _consume_str(is_interp: bool) -> None:
        nonlocal i, prev_ch
        while i < n:
            ch = text[i]
            if ch == "\\":
                if i + 1 < n and text[i + 1] == "\n":
                    out.append("\n")
                i += 2 if i + 1 < n else 1
            elif ch == '"' or (is_interp and ch == "{"):
                out.append('"' if ch == '"' else " ")
                if ch != '"':
                    interp_stack.append(1)
                i, prev_ch = i + 1, ch
                return
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        out.append('"')
        prev_ch = '"'

    while i < n:
        ch, two = text[i], text[i : i + 2]
        if depth > 0:
            if two in ("/-", "-/"):
                depth += 1 if two == "/-" else -1
                i, prev_ch = i + 2, (" " if depth == 0 else "/")
                if depth == 0:
                    out.append(" ")
            else:
                if ch == "\n":
                    out.append("\n")
                    prev_ch = "\n"
                i += 1
        elif ch == "«":
            out.append("«")
            i += 1
            while i < n:
                gch = text[i]
                out.append(gch)
                i += 1
                if gch == "»":
                    break
            prev_ch = "»"
        elif two == "/-":
            depth, i, prev_ch = 1, i + 2, "-"
        elif two == "--":
            nl = text.find("\n", i + 2)
            i, prev_ch = (n if nl == -1 else nl), ""
        elif ch == "r" and (not prev_ch or not _is_ident_cont(prev_ch)) and i + 1 < n and text[i + 1] in ("#", '"'):
            j = i + 1
            while j < n and text[j] == "#":
                j += 1
            if j < n and text[j] == '"':
                close_tok = '"' + ("#" * (j - i - 1))
                close_pos = text.find(close_tok, j + 1)
                out.append('""' + ("\n" * text.count("\n", j + 1, n if close_pos == -1 else close_pos)))
                i, prev_ch = (n if close_pos == -1 else close_pos + len(close_tok)), '"'
            else:
                out.append("r")
                i, prev_ch = i + 1, "r"
        elif ch == "'" and (not prev_ch or not _is_ident_cont(prev_ch)):
            step = 4 if (i + 3 < n and text[i + 1] == "\\" and text[i + 3] == "'") else (3 if (i + 2 < n and text[i + 1] not in ("'", "\n", "\\") and text[i + 2] == "'") else 1)
            out.append("' '" if step > 1 else "'")
            i, prev_ch = i + step, "'"
        elif ch == '"':
            is_interp = bool(prev_ch == "!" and i >= 2 and text[i - 1] == "!" and (_is_ident_cont(text[i - 2]) or text[i - 2] == "»") and text[i - 2] != "!")
            out.append('"')
            i += 1
            _consume_str(is_interp)
        elif interp_stack and ch in ("{", "}"):
            i += 1
            if ch == "{":
                interp_stack[-1] += 1
                out.append("{")
                prev_ch = "{"
            else:
                interp_stack[-1] -= 1
                if interp_stack[-1] == 0:
                    interp_stack.pop()
                    out.append(" ")
                    _consume_str(True)
                else:
                    out.append("}")
                    prev_ch = "}"
        else:
            out.append(ch)
            prev_ch, i = ch, i + 1
    return "".join(out)


def has_command_side_effects(code: str) -> bool:
    return _COMMAND_EFFECT_RE.search(strip_lean_comments_and_strings(code)) is not None


def resolve_mathlib_closure_from_disk(project_dir: str | Path, *, lean_path: str | None = None, lean_sysroot: str | None = None) -> frozenset[str]:
    proj = Path(project_dir)
    if not proj.is_dir():
        return frozenset()
    olean_roots, seen_olean = [], set()

    def _add_olean(p: Path) -> None:
        if p.is_dir() and (rp := p.resolve()) not in seen_olean:
            seen_olean.add(rp)
            olean_roots.append(rp)

    def _mod_rel(module: str, suffix: str) -> Path:
        segs = [s.translate(_GUIL_STRIP) for s in _MOD_SEG_RE.findall(module)] or [module]
        return Path(*segs[:-1], f"{segs[-1]}{suffix}") if len(segs) > 1 else Path(f"{segs[0]}{suffix}")

    for entry in (lean_path if lean_path is not None else os.environ.get("LEAN_PATH", "")).split(os.pathsep):
        if entry.strip():
            _add_olean(Path(entry.strip()))
    pkgs_dir = proj / ".lake" / "packages"
    pkg_roots = [proj, *(sorted(p for p in pkgs_dir.iterdir() if p.is_dir()) if pkgs_dir.is_dir() else ())]
    for base in pkg_roots:
        for rel in (".lake/build/lib/lean", ".lake/build/lib", "build/lib"):
            _add_olean(base / rel)
    if raw_sys := (lean_sysroot if lean_sysroot is not None else os.environ.get("LEAN_SYSROOT", "")):
        _add_olean(Path(raw_sys) / "lib" / "lean")
    if not olean_roots:
        return frozenset()

    src_roots = [*pkg_roots, *([Path(raw_sys) / "src" / "lean"] if raw_sys and (Path(raw_sys) / "src" / "lean").is_dir() else [])]
    has_olean = lambda mod: any((r / _mod_rel(mod, ".olean")).is_file() for r in olean_roots)
    find_src = lambda mod: next((r / _mod_rel(mod, ".lean") for r in src_roots if (r / _mod_rel(mod, ".lean")).is_file()), None)
    if not has_olean("Mathlib") or find_src("Mathlib") is None:
        return frozenset()

    closure, queue, visited = {"Mathlib", "Init"}, ["Mathlib"], set()
    while queue:
        if (cur_mod := queue.pop()) in visited or (src_file := find_src(cur_mod)) is None:
            visited.add(cur_mod)
            continue
        visited.add(cur_mod)
        try:
            with src_file.open("rb") as f:
                head_txt = f.read(524288).decode("utf-8", errors="replace")
        except OSError:
            continue
        parsed_mod = parse_lean_snippet(head_txt)
        is_mod_file = parsed_mod.canonical_header == "module" or parsed_mod.canonical_header.startswith("module\n")
        for clause in parsed_mod.import_clauses:
            if not (clause.is_meta or (is_mod_file and not clause.is_public)) and clause.module not in closure and has_olean(clause.module):
                closure.add(clause.module)
                queue.append(clause.module)
    return frozenset(closure)


def _guard_opt_cmd(cmd_str: str, next_text: str) -> str:
    p = _skip_trivia(next_text, 0, len(next_text), strict=False)
    return (cmd_str + _OPT_GUARD_SUFFIX) if (p < 0 or _read_kw(next_text, p, len(next_text), "in") is not None) else cmd_str


def option_values_equal(a: Any, b: Any) -> bool:
    return type(a) is type(b) and a == b


def validate_and_format_lean_options(options: Mapping[str, Any] | None) -> tuple[str, tuple[tuple[str, Any], ...]]:
    if not options:
        return "", ()
    cmds, items = [], []
    for key in sorted(options.keys()):
        if not isinstance(key, str) or not _OPTION_NAME_RE.match(key):
            raise ValueError(f"Invalid Lean option name: {key!r}")
        if key in _BLOCKED_EXACT_OPTIONS or key.startswith(_BLOCKED_OPTION_PREFIXES):
            raise ValueError(f"Blocked unsafe Lean option: {key!r}")
        val = options[key]
        if type(val) is bool:
            lit = "true" if val else "false"
        elif type(val) is int and 0 <= val <= 10**12:
            lit = str(val)
        elif type(val) is str and _SAFE_STR_OPTION_RE.match(val):
            lit = f'"{val}"'
        else:
            raise ValueError(f"Invalid value for Lean option {key!r}: {val!r}")
        cmds.append(f"set_option {key} {lit}")
        items.append((key, val))
    return " ".join(cmds), tuple(items)


def inject_options_into_aligned_body(parsed: ParsedSnippet, options: Mapping[str, Any] | None, *, baked_options: Mapping[str, Any] | None = None) -> tuple[str, bool]:
    eff = {k: v for k, v in options.items() if not (k in baked_options and option_values_equal(baked_options[k], v))} if (options and baked_options) else options
    if not (cmd_str := validate_and_format_lean_options(eff)[0]):
        return parsed.line_aligned_body, False
    safe_cmd = _guard_opt_cmd(cmd_str, parsed.line_aligned_body)
    return (safe_cmd + parsed.line_aligned_body, False) if (parsed.header_line_count >= 1 and parsed.line_aligned_body.startswith("\n")) else (f"{safe_cmd}\n{parsed.line_aligned_body}", True)


def inject_options_into_whole_file(code: str, parsed: ParsedSnippet, options: Mapping[str, Any] | None) -> tuple[str, bool]:
    if not (cmd_str := validate_and_format_lean_options(options)[0]):
        return code, False
    if parsed.routing_mode == RoutingMode.EMPTY_HEADER:
        return f"{_guard_opt_cmd(cmd_str, code)}\n{code}", True
    if hdr := parsed.raw_header:
        rest, last_nl = code[len(hdr) :], hdr.rfind("\n")
        if last_nl != -1:
            hdr_head, tail = hdr[: last_nl + 1], hdr[last_nl + 1 :]
            if not tail.strip():
                rest = tail + rest
                return f"{hdr_head}{_guard_opt_cmd(cmd_str, rest)}\n{rest}", True
        col_off = len(hdr) - (last_nl + 1)
        indented_rest = ((" " * col_off) + rest) if (rest and col_off > 0) else rest
        return f"{hdr}\n{_guard_opt_cmd(cmd_str, indented_rest)}\n{indented_rest}", True

    parts, stripped_parts = code.split("\n"), strip_lean_comments_and_strings(code).split("\n")
    lines = [p + "\n" for p in parts[:-1]] + ([parts[-1]] if parts[-1] else []) if code else []
    insert_after = 0
    for idx, sln in enumerate(stripped_parts[: len(lines)]):
        if cleaned := sln.strip():
            if not _HEADER_LINE_RE.match(cleaned):
                break
            insert_after = idx + 1
    prefix, suffix = "".join(lines[:insert_after]), "".join(lines[insert_after:])
    sep = "" if (not prefix or prefix.endswith("\n")) else "\n"
    return f"{prefix}{sep}{_guard_opt_cmd(cmd_str, suffix)}\n{suffix}", True


def _flatten_toml_options(obj: Mapping[str, Any], prefix: str = "") -> dict[str, Any]:
    flat: dict[str, Any] = {}
    for k, v in obj.items():
        full_k = f"{prefix}.{k}" if prefix else str(k)
        if isinstance(v, Mapping):
            flat.update(_flatten_toml_options(v, full_k))
        elif type(v) in (bool, int, str):
            flat[full_k] = v
    return flat


def _strip_hash_comments(text: str) -> str:
    cleaned_lines = []
    for line in text.splitlines():
        out_ch, quote, esc = [], "", False
        for ch in line:
            if quote:
                out_ch.append(ch)
                if esc:
                    esc = False
                elif ch == "\\" and quote == '"':
                    esc = True
                elif ch == quote:
                    quote = ""
            elif ch in ('"', "'"):
                quote = ch
                out_ch.append(ch)
            elif ch == "#":
                break
            else:
                out_ch.append(ch)
        cleaned_lines.append("".join(out_ch))
    return "\n".join(cleaned_lines)


def parse_lakefile_lean_options(project_dir: str | Path) -> dict[str, Any]:
    proj, out = Path(project_dir), {}
    known_bools = ("autoImplicit", "relaxedAutoImplicit", "pp.unicode.fun")
    if (lean_p := proj / "lakefile.lean").is_file():
        try:
            cleaned = strip_lean_comments_and_strings(lean_p.read_text(encoding="utf-8", errors="replace"))
            for opt_name in known_bools:
                pat = rf"(?:`{re.escape(opt_name)}\s*,\s*\(?\s*(?:(?:Lean\.)?(?:DataValue)?\.ofBool\s+)?|{re.escape(opt_name)}\s*=\s*)(true|false)\b"
                if m := re.search(pat, cleaned):
                    out[opt_name] = m.group(1) == "true"
        except OSError:
            pass
    if (toml_p := proj / "lakefile.toml").is_file():
        try:
            txt = toml_p.read_text(encoding="utf-8", errors="replace")
            data = _tomllib.loads(txt) if _tomllib is not None else None
        except Exception:
            data, txt = None, ""
        if isinstance(data, dict):
            if isinstance(lo := data.get("leanOptions"), dict):
                for k, v in _flatten_toml_options(lo).items():
                    try:
                        validate_and_format_lean_options({k: v})
                        out[k] = v
                    except ValueError:
                        continue
            flat_top = _flatten_toml_options({k: v for k, v in data.items() if k != "leanOptions"})
            for opt_name in known_bools:
                if opt_name in flat_top and opt_name not in out and type(flat_top[opt_name]) is bool:
                    out[opt_name] = flat_top[opt_name]
        elif txt:
            cleaned_toml = _strip_hash_comments(txt)
            for opt_name in known_bools:
                if m := re.search(rf'(?:"{re.escape(opt_name)}"|{re.escape(opt_name)})\s*=\s*(true|false)\b', cleaned_toml):
                    out[opt_name] = m.group(1) == "true"
    return out
