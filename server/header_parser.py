"""Lean 4 `(header, body)` parser, routing classifier, and line-preserving option injector."""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
import os
from pathlib import Path
import re
from typing import Any, Collection, Dict, List, Mapping, Optional, Tuple

_OPTION_NAME_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_.]*$")
_SAFE_STR_OPTION_RE = re.compile(r"^[A-Za-z0-9_./:-]{1,128}$")
_IMPORT_INTROSPECTION_TOKENS = (
    "#min_imports",
    "#redundant_imports",
    "#find_home",
    "minImports",
)
_HEADER_LINE_PREFIX_RE = re.compile(
    r"^(?:module\b|prelude\b|(?:public\s+)?(?:meta\s+)?import\b)"
)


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
        parts: list[str] = []
        if self.is_public:
            parts.append("public")
        if self.is_meta:
            parts.append("meta")
        parts.append("import")
        if self.is_all:
            parts.append("all")
        parts.append(self.module)
        return " ".join(parts)


@dataclass(frozen=True, slots=True)
class ParsedSnippet:
    routing_mode: RoutingMode
    raw_header: str
    canonical_header: str
    import_clauses: Tuple[ImportClause, ...]
    has_prelude: bool
    has_module_kw: bool
    body: str
    line_aligned_body: str
    header_line_count: int
    body_col_offset: int

    @property
    def imports(self) -> Tuple[str, ...]:
        return tuple(
            c.module if c.is_plain_import else c.format_canonical()
            for c in self.import_clauses
        )

    @property
    def is_empty_header(self) -> bool:
        return self.routing_mode == RoutingMode.EMPTY_HEADER

    @property
    def is_whole_file_fresh(self) -> bool:
        return self.routing_mode == RoutingMode.WHOLE_FILE_FRESH

    @property
    def is_canonical_mathlib(self) -> bool:
        return (
            self.routing_mode == RoutingMode.CACHED_HEADER
            and len(self.import_clauses) == 1
            and self.import_clauses[0].is_plain_import
            and self.import_clauses[0].module == "Mathlib"
        )

    def is_mathlib_closure_equivalent(
        self, mathlib_closure: Optional[Collection[str]] = None
    ) -> bool:
        """Return True iff `Mathlib` is the first import and all co-imports belong to `mathlib_closure`."""
        if self.routing_mode != RoutingMode.CACHED_HEADER or not self.import_clauses:
            return False
        if not all(c.is_plain_import for c in self.import_clauses):
            return False
        if self.import_clauses[0].module != "Mathlib":
            return False
        if len(self.import_clauses) == 1:
            return True
        if not mathlib_closure:
            return False
        if any(tok in self.body for tok in _IMPORT_INTROSPECTION_TOKENS):
            return False
        return all(clause.module in mathlib_closure for clause in self.import_clauses[1:])

    def can_promote_to_mathlib(
        self, mathlib_closure: Optional[Collection[str]] = None
    ) -> bool:
        """Return True iff explicit opt-in `import_policy='promote_mathlib'` can safely run on Tier-1."""
        if self.routing_mode != RoutingMode.CACHED_HEADER or not self.import_clauses:
            return False
        if not all(c.is_plain_import for c in self.import_clauses):
            return False
        if self.is_canonical_mathlib:
            return True
        if not mathlib_closure:
            return False
        return all(clause.module in mathlib_closure for clause in self.import_clauses)


def _whole_file_fallback(code: str) -> ParsedSnippet:
    return ParsedSnippet(
        routing_mode=RoutingMode.WHOLE_FILE_FRESH,
        raw_header="",
        canonical_header="",
        import_clauses=(),
        has_prelude=False,
        has_module_kw=False,
        body=code,
        line_aligned_body=code,
        header_line_count=0,
        body_col_offset=0,
    )


def _is_ascii_ident_start(ch: str) -> bool:
    return ("a" <= ch <= "z") or ("A" <= ch <= "Z") or ch == "_"


def _is_ascii_ident_continue(ch: str) -> bool:
    return (
        ("a" <= ch <= "z")
        or ("A" <= ch <= "Z")
        or ("0" <= ch <= "9")
        or ch in ("_", "'", "!", "?")
    )


def _is_any_ident_continue(ch: str) -> bool:
    # Conservative check for keyword boundary so `importα` is not split as `import` + `α`.
    if _is_ascii_ident_continue(ch):
        return True
    if ord(ch) > 127 and ch not in ("«", "»"):
        return True
    return False


def _skip_trivia(code: str, pos: int, n: int) -> int:
    """Advance past header whitespace, `--` line comments, and nested `/- ... -/` block comments.

    Rejects `\t` and unclosed block comments via `ValueError`; stops before `/--` and `/-!` doc comments.
    """
    while pos < n:
        ch = code[pos]
        if ch in (" ", "\n"):
            pos += 1
            continue
        if ch == "\r":
            if pos + 1 < n and code[pos + 1] == "\n":
                pos += 2
                continue
            raise ValueError("Lone carriage return is not valid Lean 4 header whitespace")
        if ch == "\t":
            raise ValueError("Tab character is not valid Lean 4 whitespace")
        if ch == "-" and pos + 1 < n and code[pos + 1] == "-":
            nl = code.find("\n", pos + 2)
            pos = n if nl == -1 else nl + 1
            continue
        if ch == "/" and pos + 1 < n and code[pos + 1] == "-":
            if pos + 2 < n and code[pos + 2] in ("-", "!"):
                # `/--` and `/-!` are doc-comment tokens belonging to `body`
                break
            depth = 1
            pos += 2
            while pos < n and depth > 0:
                if code[pos] == "/" and pos + 1 < n and code[pos + 1] == "-":
                    depth += 1
                    pos += 2
                elif code[pos] == "-" and pos + 1 < n and code[pos + 1] == "/":
                    depth -= 1
                    pos += 2
                else:
                    pos += 1
            if depth != 0:
                raise ValueError("Unclosed block comment in header")
            continue
        break
    return pos


def _read_keyword(code: str, pos: int, n: int, kw: str) -> int | None:
    end = pos + len(kw)
    if end <= n and code.startswith(kw, pos):
        if end == n or not _is_any_ident_continue(code[end]):
            return end
    return None


def _read_module_name(code: str, pos: int, n: int) -> Tuple[str, int] | None:
    """Read a Lean 4 module identifier (`[A-Za-z_][A-Za-z0-9_']*` or `«...»` segments).

    Raises `ValueError` if an exotic non-ASCII unescaped character or malformed
    guillemet/trailing dot is encountered so the caller safely falls back to
    `WHOLE_FILE_FRESH` (letting Lean's native lexer judge).
    """
    start = pos
    if pos >= n:
        return None
    while pos < n:
        ch = code[pos]
        if ch == "«":
            close = code.find("»", pos + 1)
            if close == -1 or close == pos + 1:
                raise ValueError("Malformed guillemet identifier in import")
            if "\n" in code[pos + 1 : close] or "\r" in code[pos + 1 : close]:
                raise ValueError("Newline inside guillemet identifier")
            pos = close + 1
        elif _is_ascii_ident_start(ch):
            pos += 1
            while pos < n and (
                ("a" <= code[pos] <= "z")
                or ("A" <= code[pos] <= "Z")
                or ("0" <= code[pos] <= "9")
                or code[pos] in ("_", "'")
            ):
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


def _try_read_import_clause(code: str, pos: int, n: int) -> Tuple[ImportClause, int] | None:
    """Read `[public] [meta] import [all] <ModuleName>` per Lean 4 `Module.«import»`."""
    p = pos
    is_public = False
    is_meta = False

    pub_end = _read_keyword(code, p, n, "public")
    if pub_end is not None:
        is_public = True
        p = _skip_trivia(code, pub_end, n)

    meta_end = _read_keyword(code, p, n, "meta")
    if meta_end is not None:
        is_meta = True
        p = _skip_trivia(code, meta_end, n)

    imp_end = _read_keyword(code, p, n, "import")
    if imp_end is None:
        return None

    p2 = _skip_trivia(code, imp_end, n)
    is_all = False
    all_end = _read_keyword(code, p2, n, "all")
    if all_end is not None:
        p3 = _skip_trivia(code, all_end, n)
        # Disambiguate `import all Foo` vs `import all` (module named `all`)
        if p3 < n and (code[p3] == "«" or _is_ascii_ident_start(code[p3]) or ord(code[p3]) > 127):
            is_all = True
            p2 = p3

    mod_res = _read_module_name(code, p2, n)
    if mod_res is None:
        raise ValueError("Malformed import module identifier")

    mod_name, mod_end = mod_res
    return (
        ImportClause(
            module=mod_name,
            is_public=is_public,
            is_meta=is_meta,
            is_all=is_all,
        ),
        mod_end,
    )


def parse_lean_snippet(code: str) -> ParsedSnippet:
    """Parse Lean 4 source into a compiler-faithful `ParsedSnippet`."""
    n = len(code)
    pos = 0
    has_module_kw = False
    has_prelude = False
    clauses: list[ImportClause] = []
    last_header_stmt_end = 0

    try:
        first_tok = _skip_trivia(code, pos, n)
        mod_kw_end = _read_keyword(code, first_tok, n, "module")
        if mod_kw_end is not None:
            has_module_kw = True
            pos = mod_kw_end
            last_header_stmt_end = pos
            p = _skip_trivia(code, pos, n)
        else:
            p = first_tok

        pre_end = _read_keyword(code, p, n, "prelude")
        if pre_end is not None:
            has_prelude = True
            pos = pre_end
            last_header_stmt_end = pos

        while True:
            p = _skip_trivia(code, pos, n)
            clause_res = _try_read_import_clause(code, p, n)
            if clause_res is None:
                break
            clause, clause_end = clause_res
            clauses.append(clause)
            pos = clause_end
            last_header_stmt_end = pos

        if not clauses and not has_prelude and not has_module_kw:
            return ParsedSnippet(
                routing_mode=RoutingMode.EMPTY_HEADER,
                raw_header="",
                canonical_header="",
                import_clauses=(),
                has_prelude=False,
                has_module_kw=False,
                body=code,
                line_aligned_body=code,
                header_line_count=0,
                body_col_offset=0,
            )

        after_trivia = _skip_trivia(code, last_header_stmt_end, n)
    except ValueError:
        return _whole_file_fallback(code)

    has_non_plain_clause = any(not c.is_plain_import for c in clauses)
    seen_mods: set[str] = set()
    has_duplicate_imports = False
    for c in clauses:
        if c.module in seen_mods:
            has_duplicate_imports = True
            break
        seen_mods.add(c.module)

    routing_mode = (
        RoutingMode.WHOLE_FILE_FRESH
        if (has_module_kw or has_prelude or has_non_plain_clause or has_duplicate_imports)
        else RoutingMode.CACHED_HEADER
    )

    if routing_mode == RoutingMode.WHOLE_FILE_FRESH:
        canonical_lines: list[str] = []
        if has_module_kw:
            canonical_lines.append("module")
        if has_prelude:
            canonical_lines.append("prelude")
        for c in clauses:
            canonical_lines.append(c.format_canonical())
        return ParsedSnippet(
            routing_mode=RoutingMode.WHOLE_FILE_FRESH,
            raw_header="",
            canonical_header="\n".join(canonical_lines),
            import_clauses=tuple(clauses),
            has_prelude=has_prelude,
            has_module_kw=has_module_kw,
            body=code,
            line_aligned_body=code,
            header_line_count=0,
            body_col_offset=0,
        )

    raw_header = code[:after_trivia]
    header_line_count = raw_header.count("\n")
    if after_trivia < n:
        line_start = code.rfind("\n", 0, after_trivia) + 1
        col_offset = after_trivia - line_start
    else:
        col_offset = 0

    body = (" " * col_offset) + code[after_trivia:]
    line_aligned_body = ("\n" * header_line_count) + body
    canonical_header = "\n".join(c.format_canonical() for c in clauses)

    return ParsedSnippet(
        routing_mode=RoutingMode.CACHED_HEADER,
        raw_header=raw_header,
        canonical_header=canonical_header,
        import_clauses=tuple(clauses),
        has_prelude=False,
        has_module_kw=False,
        body=body,
        line_aligned_body=line_aligned_body,
        header_line_count=header_line_count,
        body_col_offset=col_offset,
    )


def _split_module_segments(module: str) -> List[str]:
    """Split a Lean module identifier (respecting `«...»` guillemets) into path segments."""
    segs: List[str] = []
    cur: List[str] = []
    in_guil = False
    for ch in module:
        if ch == "«":
            in_guil = True
        elif ch == "»":
            in_guil = False
        elif ch == "." and not in_guil:
            segs.append("".join(cur))
            cur = []
        else:
            cur.append(ch)
    if cur:
        segs.append("".join(cur))
    return segs


def _module_relpath(module: str, suffix: str) -> Path:
    segs = _split_module_segments(module)
    if not segs:
        return Path(f"{module}{suffix}")
    return Path(*segs[:-1], f"{segs[-1]}{suffix}") if len(segs) > 1 else Path(f"{segs[0]}{suffix}")


def resolve_mathlib_closure_from_disk(
    project_dir: str | Path,
    *,
    lean_path: Optional[str] = None,
    lean_sysroot: Optional[str] = None,
) -> frozenset[str]:
    """Pure-Python offline transitive DAG fallback for `Mathlib`'s verified `.olean` closure.

    Starts strictly at `Mathlib.lean` (never accepting arbitrary unimported `.olean` files
    on disk such as `Counterexamples` or `Lake`), follows `import` edges via `parse_lean_snippet`,
    and retains ONLY modules whose compiled `.olean` exists in `LEAN_PATH` / build roots.
    """
    proj = Path(project_dir)
    if not proj.is_dir():
        return frozenset()

    olean_roots: List[Path] = []
    seen_olean: set[Path] = set()

    def _add_olean_root(p: Path) -> None:
        if p.is_dir():
            rp = p.resolve()
            if rp not in seen_olean:
                seen_olean.add(rp)
                olean_roots.append(rp)

    raw_lp = lean_path if lean_path is not None else os.environ.get("LEAN_PATH", "")
    if raw_lp:
        for entry in raw_lp.split(os.pathsep):
            if entry.strip():
                _add_olean_root(Path(entry.strip()))

    for cand in (
        proj / ".lake" / "build" / "lib" / "lean",
        proj / ".lake" / "build" / "lib",
        proj / "build" / "lib",
    ):
        _add_olean_root(cand)

    pkgs_dir = proj / ".lake" / "packages"
    if pkgs_dir.is_dir():
        for pkg in sorted(pkgs_dir.iterdir()):
            _add_olean_root(pkg / ".lake" / "build" / "lib" / "lean")
            _add_olean_root(pkg / ".lake" / "build" / "lib")
            _add_olean_root(pkg / "build" / "lib")

    raw_sysroot = lean_sysroot if lean_sysroot is not None else os.environ.get("LEAN_SYSROOT", "")
    if raw_sysroot:
        _add_olean_root(Path(raw_sysroot) / "lib" / "lean")

    if not olean_roots:
        return frozenset()

    src_roots: List[Path] = [proj]
    if pkgs_dir.is_dir():
        for pkg in sorted(pkgs_dir.iterdir()):
            if pkg.is_dir():
                src_roots.append(pkg)
    if raw_sysroot:
        sys_src = Path(raw_sysroot) / "src" / "lean"
        if sys_src.is_dir():
            src_roots.append(sys_src)

    def _has_olean(mod: str) -> bool:
        rel = _module_relpath(mod, ".olean")
        return any((r / rel).is_file() for r in olean_roots)

    def _find_lean_source(mod: str) -> Optional[Path]:
        rel = _module_relpath(mod, ".lean")
        for r in src_roots:
            cand = r / rel
            if cand.is_file():
                return cand
        return None

    if not _has_olean("Mathlib") or _find_lean_source("Mathlib") is None:
        return frozenset()

    closure: set[str] = {"Mathlib", "Init"}
    queue: List[str] = ["Mathlib"]
    visited_src: set[str] = set()

    while queue:
        cur_mod = queue.pop()
        if cur_mod in visited_src:
            continue
        visited_src.add(cur_mod)

        src_file = _find_lean_source(cur_mod)
        if src_file is None:
            continue
        try:
            with open(src_file, "rb") as f:
                head_txt = f.read(32768).decode("utf-8", errors="replace")
        except OSError:
            continue

        parsed = parse_lean_snippet(head_txt)
        for clause in parsed.import_clauses:
            dep = clause.module
            if dep not in closure and _has_olean(dep):
                closure.add(dep)
                if dep not in visited_src:
                    queue.append(dep)

    return frozenset(closure)


def validate_and_format_lean_options(
    options: Optional[Mapping[str, Any]],
) -> Tuple[str, Tuple[Tuple[str, Any], ...]]:
    """Validate per-request / default `set_option` map against command injection.

    Returns `(command_prefix, canonical_sorted_items)` where `command_prefix` is a single-line
    space-separated sequence like `'set_option autoImplicit false set_option maxHeartbeats 400000'`.
    Raises `ValueError` on any invalid option name or unsafe value.
    """
    if not options:
        return "", ()

    cmds: List[str] = []
    canonical_items: List[Tuple[str, Any]] = []
    for key in sorted(options.keys()):
        if not isinstance(key, str) or not _OPTION_NAME_RE.match(key):
            raise ValueError(f"Invalid Lean option name: {key!r}")
        val = options[key]
        if isinstance(val, bool):
            lit = "true" if val else "false"
            norm_val: Any = val
        elif isinstance(val, int) and not isinstance(val, bool) and 0 <= val <= 10**12:
            lit = str(val)
            norm_val = val
        elif isinstance(val, str) and _SAFE_STR_OPTION_RE.match(val):
            lit = f'"{val}"'
            norm_val = val
        else:
            raise ValueError(f"Invalid value for Lean option {key!r}: {val!r}")
        cmds.append(f"set_option {key} {lit}")
        canonical_items.append((key, norm_val))

    return " ".join(cmds), tuple(canonical_items)


def inject_options_into_aligned_body(
    parsed: ParsedSnippet,
    options: Optional[Mapping[str, Any]],
    *,
    baked_options: Optional[Mapping[str, Any]] = None,
) -> Tuple[str, bool]:
    """Place `set_option` commands in line 1's header-padding line without shifting body positions."""
    eff_opts: Optional[Mapping[str, Any]] = options
    if options and baked_options:
        eff_opts = {k: v for k, v in options.items() if baked_options.get(k) != v}
    cmd_str, _ = validate_and_format_lean_options(eff_opts)
    if not cmd_str:
        return parsed.line_aligned_body, False
    if parsed.header_line_count >= 1 and parsed.line_aligned_body.startswith("\n"):
        return cmd_str + parsed.line_aligned_body, False
    return f"{cmd_str}\n{parsed.line_aligned_body}", True


def inject_options_into_whole_file(
    code: str,
    parsed: ParsedSnippet,
    options: Optional[Mapping[str, Any]],
) -> Tuple[str, bool]:
    """Inject `set_option` commands immediately AFTER imports on `WHOLE_FILE_FRESH` / `reuse=False`."""
    cmd_str, _ = validate_and_format_lean_options(options)
    if not cmd_str:
        return code, False
    if parsed.routing_mode == RoutingMode.EMPTY_HEADER:
        return f"{cmd_str}\n{code}", True
    if parsed.routing_mode == RoutingMode.CACHED_HEADER and parsed.raw_header:
        hdr = parsed.raw_header
        rest = code[len(hdr) :]
        sep = "" if hdr.endswith("\n") else "\n"
        return f"{hdr}{sep}{cmd_str}\n{rest}", True

    # `WHOLE_FILE_FRESH`: scan `\n`-delimited lines (never Unicode splitlines) to insert right after imports
    parts = code.split("\n")
    lines = [p + "\n" for p in parts[:-1]] + ([parts[-1]] if parts[-1] else [])
    insert_after = 0
    in_block_comment = 0
    for idx, ln in enumerate(lines):
        s = ln.strip()
        was_in_block = in_block_comment > 0
        if "/*" not in s and "/-" in s:
            in_block_comment = max(0, in_block_comment + s.count("/-") - s.count("-/"))
        elif "-/" in s and in_block_comment > 0:
            in_block_comment = max(0, in_block_comment - s.count("-/"))
        if was_in_block or in_block_comment > 0 or not s or s.startswith("--") or (s.startswith("/-") and s.endswith("-/")):
            continue
        if _HEADER_LINE_PREFIX_RE.match(s):
            insert_after = idx + 1
            continue
        break

    prefix = "".join(lines[:insert_after])
    suffix = "".join(lines[insert_after:])
    sep = "" if (not prefix or prefix.endswith("\n")) else "\n"
    return f"{prefix}{sep}{cmd_str}\n{suffix}", True


def parse_lakefile_lean_options(project_dir: str | Path) -> Dict[str, Any]:
    """Extract `autoImplicit` / `pp.unicode.fun` settings from `lakefile.lean` or `lakefile.toml`."""
    proj = Path(project_dir)
    out: Dict[str, Any] = {}
    for fname in ("lakefile.lean", "lakefile.toml"):
        fpath = proj / fname
        if not fpath.is_file():
            continue
        try:
            txt = fpath.read_text(encoding="utf-8", errors="replace")
        except OSError:
            continue
        # Match Lean syntax `⟨\`autoImplicit, false⟩` or TOML `autoImplicit = false`
        for opt_name in ("autoImplicit", "relaxedAutoImplicit", "pp.unicode.fun"):
            pat = re.compile(
                rf"(?:`{re.escape(opt_name)}\s*,\s*|{re.escape(opt_name)}\s*=\s*)(true|false)\b"
            )
            m = pat.search(txt)
            if m:
                out[opt_name] = m.group(1) == "true"
    return out
