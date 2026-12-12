#!/usr/bin/env python3
"""
Manifest-verified, idempotent patcher that installs `flat_hash.h` into Lean 4
v4.34.0-rc1 and replaces selected hot memoization container declarations.

Tiers:
  core        (default, 0 header ABI change): replace_fn.cpp (2), expr_eq_fn.cpp (1), for_each_fn.cpp (2)
  sharecommon (core + sharecommon.h (2) inside sharecommon_quick_fn)
  all         (sharecommon + type_checker.h (5) inside type_checker::state)

Usage:
  python3 apply_flathash_to_lean.py /path/to/lean4 [--tier core|sharecommon|all]
                                                   [--dry-run | --check | --revert]
"""
from __future__ import annotations

import argparse
import difflib
import os
import re
import shutil
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path

EXPECTED_GIT_HASH = "3447a668783dbce1a8fdb97101dd067687b2b418"
HEADER_REL_DEST = Path("src/runtime/flat_hash.h")
INCLUDE_DIRECTIVE = '#include "runtime/flat_hash.h"'

CORE_MANIFEST = {
    "src/kernel/replace_fn.cpp": 2,
    "src/kernel/expr_eq_fn.cpp": 1,
    "src/kernel/for_each_fn.cpp": 2,
}
SHARECOMMON_MANIFEST = {**CORE_MANIFEST, "src/runtime/sharecommon.h": 2}
ALL_MANIFEST = {**SHARECOMMON_MANIFEST, "src/kernel/type_checker.h": 5}
TIER_MANIFESTS = {"core": CORE_MANIFEST, "sharecommon": SHARECOMMON_MANIFEST, "all": ALL_MANIFEST}

CONTAINER_RE = re.compile(r"(?<![A-Za-z0-9_:])(?:(?:std|lean)::)?(unordered_(?:map|set))(?=\s*<)")
EXPR_MAP_RE = re.compile(r"(?<![A-Za-z0-9_:])(?:lean::)?expr_map\s*<")
DECL_MEMBER_RE = re.compile(r">\s*(?:const\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*(?:\[[^\]]*\]\s*)*(?:;|=|\(|\{)")
CLASS_HDR_RE = re.compile(
    r"\b(?:class|struct)\s+(?:(?:LEAN_EXPORT|alignas\s*\([^)]*\)|__attribute__\s*\(\([^)]*\)\))\s+)*"
    r"([A-Za-z_][A-Za-z0-9_]*)\b"
)
UNSAFE_REF_TEMPLATES = (
    r"\b(?:const\s+)?(?:auto|[A-Za-z_][A-Za-z0-9_:<>]*)(?:\s+const)?\s*&\s*[A-Za-z_][A-Za-z0-9_]*\s*=\s*[^;]*\b{name}\b",
    r"\b(?:const\s+)?(?:auto|[A-Za-z_][A-Za-z0-9_:<>]*)(?:\s+const)?\s*\*\s*(?:const\s+)?[A-Za-z_][A-Za-z0-9_]*\s*=\s*[^;]*(?:&|\baddressof\b)[^;]*\b{name}\b",
    r"\bauto\s+[A-Za-z_][A-Za-z0-9_]*\s*=\s*(?:&|(?:std::)?addressof\s*\()[^;]*\b{name}\b",
    r"(?:&\s*\(*|(?:std::)?addressof\s*\(\s*)(?:\*\s*)?\b{name}\s*(?:\[|\.\s*(?:at|find|begin|cbegin|emplace|try_emplace|insert|insert_or_assign)\b)",
)
HUNK_HDR_RE = re.compile(r"^@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@")


@dataclass
class Replacement:
    rel_path: str
    line_no: int
    old_line: str
    new_line: str


def find_balanced(text: str, start: int, open_ch: str, close_ch: str) -> int | None:
    depth = 0
    for i in range(start, len(text)):
        ch = text[i]
        if ch == open_ch:
            depth += 1
        elif ch == close_ch:
            depth -= 1
            if depth == 0:
                return i
    return None


def strip_comments_and_strings(line: str, in_block: bool) -> tuple[str, bool]:
    """Return same-length copy of `line` with C/C++ comments and string/char literals blanked."""
    out = list(line)
    i, n = 0, len(line)
    in_str, str_ch = False, ""
    while i < n:
        if in_block:
            if line[i : i + 2] == "*/":
                out[i] = out[i + 1] = " "
                in_block = False
                i += 2
            else:
                out[i] = " "
                i += 1
        elif in_str:
            out[i] = " "
            if line[i] == "\\" and i + 1 < n:
                out[i + 1] = " "
                i += 2
            elif line[i] == str_ch:
                in_str = False
                i += 1
            else:
                i += 1
        elif line[i : i + 2] == "//":
            for j in range(i, n):
                out[j] = " "
            break
        elif line[i : i + 2] == "/*":
            out[i] = out[i + 1] = " "
            in_block = True
            i += 2
        elif line[i] in ('"', "'"):
            str_ch = line[i]
            out[i] = " "
            in_str = True
            i += 1
        else:
            i += 1
    return "".join(out), in_block


def mask_lines(lines: list[str]) -> list[str]:
    masked, in_block = [], False
    for raw in lines:
        m, in_block = strip_comments_and_strings(raw, in_block)
        masked.append(m)
    return masked


def insert_include(text: str) -> str:
    if INCLUDE_DIRECTIVE in text:
        return text
    lines = text.splitlines(keepends=True)
    last_inc = max((i for i, ln in enumerate(lines) if ln.lstrip().startswith("#include ")), default=-1)
    lines.insert(last_inc + 1, INCLUDE_DIRECTIVE + "\n")
    return "".join(lines)


def statement_has_rhs_before_lhs_alias(stmt: str, name: str) -> bool:
    """Detect `name[...][...] = ... name ...` where RHS may rehash before LHS ref binds."""
    for m in re.finditer(rf"\b{re.escape(name)}\s*\[", stmt):
        pos = m.end() - 1
        while pos < len(stmt) and stmt[pos] == "[":
            rb = find_balanced(stmt, pos, "[", "]")
            if rb is None:
                pos = -1
                break
            pos = rb + 1
            while pos < len(stmt) and stmt[pos].isspace():
                pos += 1
        if pos >= 0 and stmt[pos:].startswith("=") and not stmt[pos:].startswith("=="):
            if re.search(rf"\b{re.escape(name)}\b", stmt[pos + 1 :]):
                return True
    return False


def statement_mutates_container(stmt: str, name: str) -> bool:
    esc = re.escape(name)
    return bool(
        re.search(rf"\b{esc}\s*\[", stmt)
        or re.search(rf"\b{esc}\s*\.\s*(?:emplace|try_emplace|insert|insert_or_assign|rehash|reserve|clear)\s*\(", stmt)
    )


def check_member_lifetimes(full_text: str, member_names: set[str]) -> list[str]:
    """Static reference/pointer-lifetime and RHS-before-LHS aliasing check across statements."""
    if not member_names:
        return []
    masked_full = "".join(mask_lines(full_text.splitlines(keepends=True)))
    sorted_names = sorted(member_names)
    patterns = {
        name: [re.compile(t.format(name=re.escape(name)), re.S) for t in UNSAFE_REF_TEMPLATES]
        for name in sorted_names
    }
    alias_vars: dict[str, set[str]] = {name: set() for name in sorted_names}
    warnings: list[str] = []
    brace_depth = 0
    for m in re.finditer(r"[^;{}]*[;{}]|[^;{}]+$", masked_full):
        chunk = m.group(0)
        delim = chunk[-1] if chunk and chunk[-1] in ";{}" else ""
        stmt = chunk[:-1] if delim else chunk
        start_line = masked_full.count("\n", 0, m.start()) + 1

        if stmt.strip():
            flagged_for: set[str] = set()
            for name in sorted_names:
                has_name = bool(re.search(rf"\b{re.escape(name)}\b", stmt))
                used_aliases = [v for v in sorted(alias_vars[name]) if re.search(rf"\b{re.escape(v)}\b", stmt)]
                unsafe = False
                if has_name and (
                    any(rx.search(stmt) for rx in patterns[name]) or statement_has_rhs_before_lhs_alias(stmt, name)
                ):
                    unsafe = True
                if not unsafe and used_aliases:
                    for v in used_aliases:
                        ev = re.escape(v)
                        if re.search(rf"(?:&|\baddressof\s*\()\s*\(*\s*(?:\*\s*{ev}\b|{ev}\s*(?:->|\.))", stmt) or re.search(
                            rf"\b(?:const\s+)?(?:auto|[A-Za-z_][A-Za-z0-9_:<>]*)(?:\s+const)?\s*&\s*[A-Za-z_][A-Za-z0-9_]*\s*=\s*[^;]*\b{ev}\b",
                            stmt,
                        ):
                            unsafe = True
                            break
                    if not unsafe and has_name and statement_mutates_container(stmt, name):
                        unsafe = True
                if unsafe and name not in flagged_for:
                    flagged_for.add(name)
                    snippet = " ".join(stmt.strip().split())[:120]
                    warnings.append(f"line {start_line}: unsafe reference/pointer aliasing on `{name}` -> {snippet}")

                if decl_m := re.search(r"\b([A-Za-z_][A-Za-z0-9_]*)\s*=\s*([^=].*)$", stmt, re.S):
                    var_name, rhs = decl_m.group(1), decl_m.group(2)
                    if re.search(rf"\b{re.escape(name)}\b", rhs) or any(
                        re.search(rf"\b{re.escape(v)}\b", rhs) for v in alias_vars[name]
                    ):
                        alias_vars[name].add(var_name)
                    elif var_name in alias_vars[name] and not has_name:
                        alias_vars[name].discard(var_name)

        if delim == "{":
            brace_depth += 1
        elif delim == "}":
            brace_depth = max(0, brace_depth - 1)
            if brace_depth <= 1:
                for s in alias_vars.values():
                    s.clear()
    return warnings


def enclosing_class_name(masked: list[str], line_idx: int) -> str | None:
    depth = 0
    for j in range(line_idx - 1, -1, -1):
        line = masked[j]
        for ch in reversed(line):
            if ch == "}":
                depth += 1
            elif ch == "{":
                depth -= 1
                if depth < 0:
                    header = (masked[j - 1] + " " + line) if j > 0 else line
                    cm = CLASS_HDR_RE.search(header)
                    if cm:
                        return cm.group(1)
                    depth = 0
    return None


def extract_typedef_members(text: str, typedef_names: set[str]) -> set[str]:
    if not typedef_names:
        return set()
    found: set[str] = set()
    for masked in mask_lines(text.splitlines()):
        for td in typedef_names:
            for m in re.finditer(
                rf"\b{re.escape(td)}\s*(?:\*\s*|\&\s*)?([A-Za-z_][A-Za-z0-9_]*)\s*(?:\[[^\]]*\]\s*)*(?:;|=|\()",
                masked,
            ):
                found.add(m.group(1))
    return found


def patch_file_content(
    rel_path: str, text: str, patch_expr_map_alias: bool = False
) -> tuple[str, list[Replacement], set[str]]:
    lines = text.splitlines(keepends=True)
    masked_all = mask_lines(lines)
    new_lines = list(lines)
    replacements: list[Replacement] = []
    members: set[str] = set()
    typedefs: set[str] = set()

    is_sharecommon = rel_path.endswith("sharecommon.h")
    is_type_checker = rel_path.endswith("type_checker.h")

    for idx, (raw_line, masked) in enumerate(zip(lines, masked_all)):
        stripped = masked.lstrip()
        if stripped.startswith("#") or re.match(
            r"^(?:template\s*<[^>]*>\s*)?using\s+(?:std::)?(?:unordered_(?:map|set)|expr_map)\b",
            stripped,
        ):
            continue

        matches = list(CONTAINER_RE.finditer(masked))
        expr_matches = list(EXPR_MAP_RE.finditer(masked)) if (patch_expr_map_alias and is_type_checker) else []
        if not matches and not expr_matches:
            continue
        if is_sharecommon and enclosing_class_name(masked_all, idx) != "sharecommon_quick_fn":
            continue

        updated = raw_line
        changed = False
        window = "".join(lines[idx : min(len(lines), idx + 4)])
        is_typedef = bool(re.match(r"^typedef\b", stripped))

        def record_decl(tail: str) -> None:
            mm = DECL_MEMBER_RE.match(tail)
            if mm:
                (typedefs if is_typedef else members).add(mm.group(1))

        for m in reversed(matches):
            target = "::lean::flat_hash_map" if m.group(1) == "unordered_map" else "::lean::flat_hash_set"
            updated = updated[: m.start()] + target + updated[m.end() :]
            changed = True
            lt = window.find("<", m.end())
            gt = find_balanced(window, lt, "<", ">") if lt != -1 else None
            if gt is not None:
                record_decl(window[gt:])

        if not matches and expr_matches:
            for m in reversed(expr_matches):
                lt = masked.find("<", m.start())
                gt = find_balanced(masked, lt, "<", ">") if lt != -1 else None
                if gt is None:
                    continue
                val_type = raw_line[lt + 1 : gt].strip()
                updated = updated[: m.start()] + f"::lean::flat_hash_map<expr, {val_type}, expr_hash>" + updated[gt + 1 :]
                changed = True
                record_decl(masked[gt:])

        if changed:
            new_lines[idx] = updated
            replacements.append(Replacement(rel_path, idx + 1, raw_line.rstrip("\r\n"), updated.rstrip("\r\n")))

    if not replacements:
        return text, [], set()
    patched = insert_include("".join(new_lines))
    return patched, replacements, members | extract_typedef_members(patched, typedefs)


def git_output(repo_dir: Path, *args: str) -> str | None:
    try:
        return subprocess.run(
            ["git", "-C", str(repo_dir), *args], capture_output=True, text=True, check=True
        ).stdout
    except (subprocess.SubprocessError, FileNotFoundError):
        return None


def format_unified_lines(diff_iter) -> str:
    out: list[str] = []
    for ln in diff_iter:
        if ln.endswith("\n"):
            out.append(ln)
        else:
            out.append(ln + "\n\\ No newline at end of file\n")
    return "".join(out)


def build_manifest_patch(header_text: str, file_diffs: list[tuple[str, str, str]]) -> str:
    chunks: list[str] = []
    hdr_body = format_unified_lines(
        difflib.unified_diff([], header_text.splitlines(keepends=True), "/dev/null", f"b/{HEADER_REL_DEST.as_posix()}")
    )
    if hdr_body:
        chunks.append(
            f"diff --git a/{HEADER_REL_DEST.as_posix()} b/{HEADER_REL_DEST.as_posix()}\nnew file mode 100644\n" + hdr_body
        )
    for rel, old_text, new_text in file_diffs:
        if old_text == new_text:
            continue
        ud_body = format_unified_lines(
            difflib.unified_diff(old_text.splitlines(keepends=True), new_text.splitlines(keepends=True), f"a/{rel}", f"b/{rel}")
        )
        if ud_body:
            chunks.append(f"diff --git a/{rel} b/{rel}\n" + ud_body)
    return "".join(chunks)


def parse_unified_patch_hunks(patch_text: str) -> dict[str, list[tuple[int, int, list[str]]]] | None:
    files: dict[str, list[tuple[int, int, list[str]]]] = {}
    cur_path: str | None = None
    cur_hunk: tuple[int, int, list[str]] | None = None
    for ln in patch_text.splitlines(keepends=True):
        if m := re.match(r"^diff --git a/(\S+) b/(\S+)\r?\n?$", ln):
            if m.group(1) != m.group(2):
                return None
            cur_path = m.group(2)
            files.setdefault(cur_path, [])
            cur_hunk = None
        elif cur_path is not None and cur_hunk is None and (
            ln.startswith("new file mode ") or ln.startswith("index ") or ln.startswith("--- ") or ln.startswith("+++ ")
        ):
            continue
        elif cur_path is not None and (hm := HUNK_HDR_RE.match(ln)):
            new_start = int(hm.group(3))
            new_count = int(hm.group(4)) if hm.group(4) is not None else 1
            cur_hunk = (new_start, new_count, [])
            files[cur_path].append(cur_hunk)
        elif cur_hunk is not None and ln[:1] in (" ", "+", "-"):
            cur_hunk[2].append(ln)
        elif cur_hunk is not None and ln.startswith("\\ No newline at end of file"):
            if cur_hunk[2]:
                cur_hunk[2][-1] = cur_hunk[2][-1].rstrip("\r\n")
        else:
            return None
    return files if files else None


def reverse_file_hunks(cur_text: str, hunks: list[tuple[int, int, list[str]]]) -> str | None:
    cur_lines = cur_text.splitlines(keepends=True)
    out: list[str] = []
    cursor = 0
    for new_start, new_count, hlines in hunks:
        idx = (new_start - 1) if new_count > 0 else new_start
        if idx < cursor or idx > len(cur_lines):
            return None
        out.extend(cur_lines[cursor:idx])
        pos = idx
        seen_new = 0
        for hl in hlines:
            tag, body = hl[0], hl[1:]
            if tag == " ":
                if pos >= len(cur_lines) or cur_lines[pos] != body:
                    return None
                out.append(body)
                pos += 1
                seen_new += 1
            elif tag == "+":
                if pos >= len(cur_lines) or cur_lines[pos] != body:
                    return None
                pos += 1
                seen_new += 1
            elif tag == "-":
                out.append(body)
            else:
                return None
        if seen_new != new_count:
            return None
        cursor = pos
    out.extend(cur_lines[cursor:])
    return "".join(out)


def write_text_atomic(path: Path, content: str) -> None:
    tmp = path.with_name(f".{path.name}.tmp.{os.getpid()}")
    try:
        tmp.write_text(content, encoding="utf-8")
        os.replace(tmp, path)
    finally:
        tmp.unlink(missing_ok=True)


def unpatch_candidate_for_check(rel_path: str, cur_text: str) -> str | None:
    if INCLUDE_DIRECTIVE not in cur_text:
        return None
    stripped = cur_text.replace(INCLUDE_DIRECTIVE + "\n", "", 1)
    if rel_path.endswith("type_checker.h"):
        stripped = re.sub(r"::lean::flat_hash_map<expr,\s*([^,>]+?),\s*expr_hash>", r"expr_map<\1>", stripped)
    for prefix in ("std::", ""):
        cand = re.sub(r"::lean::flat_hash_(map|set)(?=\s*<)", rf"{prefix}unordered_\1", stripped)
        expected, _, _ = patch_file_content(rel_path, cand, patch_expr_map_alias=rel_path.endswith("type_checker.h"))
        if expected == cur_text:
            return cand
    return None


def revert_tree(repo_dir: Path, patch_file: Path, manifest: dict[str, int], expected_header_bytes: bytes) -> int:
    hdr = repo_dir / HEADER_REL_DEST
    hdr_rel = HEADER_REL_DEST.as_posix()
    allowed = {hdr_rel} | set(manifest)

    if hdr.exists() and hdr.read_bytes() != expected_header_bytes:
        print(f"ERROR: refusing to unlink differing {HEADER_REL_DEST}", file=sys.stderr)
        return 3
    for rel in ALL_MANIFEST:
        if rel not in manifest:
            p = repo_dir / rel
            if p.is_file() and INCLUDE_DIRECTIVE in p.read_text(encoding="utf-8"):
                print(f"ERROR: out-of-tier file {rel} still includes {HEADER_REL_DEST}; pass its tier to --revert", file=sys.stderr)
                return 3

    if patch_file.is_file():
        patch_text = patch_file.read_text(encoding="utf-8")
        hunks_by_file = parse_unified_patch_hunks(patch_text)
        touched = set(hunks_by_file) if hunks_by_file else set()
        if not touched or (touched - allowed):
            print(f"ERROR: refusing to reverse {patch_file}; invalid or out-of-tier paths: {sorted(touched - allowed)}", file=sys.stderr)
            return 3
        restored_writes: list[tuple[Path, str]] = []
        for rel in manifest:
            p = repo_dir / rel
            if rel in hunks_by_file:
                if not p.is_file():
                    print(f"ERROR: missing target file {rel} required to reverse {patch_file}", file=sys.stderr)
                    return 3
                restored = reverse_file_hunks(p.read_text(encoding="utf-8"), hunks_by_file[rel])
                if restored is None or INCLUDE_DIRECTIVE in restored:
                    print(f"ERROR: patch {patch_file} does not reverse cleanly on {rel}", file=sys.stderr)
                    return 3
                restored_writes.append((p, restored))
            elif p.is_file() and INCLUDE_DIRECTIVE in p.read_text(encoding="utf-8"):
                print(f"ERROR: {rel} still includes {HEADER_REL_DEST} but is absent from {patch_file}", file=sys.stderr)
                return 3
        for path, restored in restored_writes:
            write_text_atomic(path, restored)
        if hdr.exists():
            hdr.unlink()
        print(f"Reversed manifest patch: {patch_file}")
        return 0

    originals: list[tuple[Path, str]] = []
    for rel in manifest:
        path = repo_dir / rel
        base = git_output(repo_dir, "show", f"HEAD:{rel}")
        if base is None or not path.is_file():
            print(f"ERROR: cannot revert {rel} without patch file {patch_file} or git HEAD baseline", file=sys.stderr)
            return 3
        expected, _, _ = patch_file_content(rel, base, patch_expr_map_alias=rel.endswith("type_checker.h"))
        cur = path.read_text(encoding="utf-8")
        if cur not in (base, expected) or INCLUDE_DIRECTIVE in base:
            print(f"ERROR: refusing to clobber unrelated local edits in {rel}", file=sys.stderr)
            return 3
        originals.append((path, base))
    for path, base in originals:
        write_text_atomic(path, base)
    if hdr.exists():
        hdr.unlink()
    print(f"Reverted {len(originals)} manifest files and removed {HEADER_REL_DEST}")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("lean4_src_dir", type=Path, help="Path to Lean 4 git checkout")
    ap.add_argument("--tier", choices=list(TIER_MANIFESTS), default="core", help="Patch tier (default: core)")
    ap.add_argument("--allow-any-commit", action="store_true", help="Allow HEAD other than v4.34.0-rc1")
    ap.add_argument("--force-unsafe", action="store_true", help="Proceed despite reference-lifetime warnings")
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--dry-run", action="store_true", help="Show planned edits without writing")
    mode.add_argument("--check", action="store_true", help="Verify exact manifest match for selected tier")
    mode.add_argument("--revert", action="store_true", help="Reverse recorded manifest patch")
    ap.add_argument("--emit-patch", type=Path, default=None, help="Output unified diff path")
    args = ap.parse_args()

    repo_dir = args.lean4_src_dir.resolve()
    if not (repo_dir / "src").is_dir():
        print(f"ERROR: {repo_dir}/src does not exist", file=sys.stderr)
        return 2

    raw_head = git_output(repo_dir, "rev-parse", "HEAD")
    head = raw_head.strip() if raw_head is not None else None
    if head is None:
        if not args.allow_any_commit:
            print(f"ERROR: {repo_dir} is not a git repo (pass --allow-any-commit to override)", file=sys.stderr)
            return 2
    elif head != EXPECTED_GIT_HASH:
        msg = f"HEAD={head} != expected v4.34.0-rc1 ({EXPECTED_GIT_HASH})"
        if not args.allow_any_commit:
            print(f"ERROR: {msg} (pass --allow-any-commit to override)", file=sys.stderr)
            return 2
        print(f"WARN: {msg}", file=sys.stderr)
    else:
        print(f"Verified Lean v4.34.0-rc1 HEAD: {head}")

    manifest = TIER_MANIFESTS[args.tier]
    out_patch = args.emit_patch or (repo_dir / "applied_flathash.patch")
    src_header = Path(__file__).resolve().parent / "flat_hash.h"
    if not src_header.is_file():
        print(f"ERROR: missing {src_header}", file=sys.stderr)
        return 2
    header_bytes = src_header.read_bytes()
    dest_header = repo_dir / HEADER_REL_DEST

    if args.revert:
        return revert_tree(repo_dir, out_patch, manifest, header_bytes)

    if head is not None:
        for rel in ALL_MANIFEST:
            if rel in manifest:
                continue
            base = git_output(repo_dir, "show", f"HEAD:{rel}")
            if base is not None:
                p = repo_dir / rel
                if not p.is_file() or p.read_text(encoding="utf-8") != base:
                    print(f"ERROR: out-of-tier file {rel} missing or differs from HEAD", file=sys.stderr)
                    return 4

    if dest_header.exists() and dest_header.read_bytes() != header_bytes:
        if args.check:
            print(f"CHECK (tier={args.tier}): header_synced=False (foreign {HEADER_REL_DEST})")
            return 1
        print(f"ERROR: refusing to overwrite differing {HEADER_REL_DEST}", file=sys.stderr)
        return 3

    all_reps: list[Replacement] = []
    all_warnings: list[str] = []
    planned_writes: list[tuple[Path, str]] = []
    manifest_diffs: list[tuple[str, str, str]] = []
    errors: list[str] = []

    saved_hunks: dict[str, list[tuple[int, int, list[str]]]] = {}
    for cand_patch in (out_patch, repo_dir / "applied_flathash.patch"):
        if cand_patch.is_file():
            parsed = parse_unified_patch_hunks(cand_patch.read_text(encoding="utf-8"))
            if parsed:
                saved_hunks = parsed
                break

    for rel, expected_count in manifest.items():
        path = repo_dir / rel
        if not path.is_file():
            errors.append(f"missing manifest file: {rel}")
            continue
        cur = path.read_text(encoding="utf-8")
        base = git_output(repo_dir, "show", f"HEAD:{rel}") if head is not None else None
        if base is None and rel in saved_hunks:
            base = reverse_file_hunks(cur, saved_hunks[rel])
        if base is None:
            base = unpatch_candidate_for_check(rel, cur) or cur
        expected, reps, members = patch_file_content(rel, base, patch_expr_map_alias=rel.endswith("type_checker.h"))
        if len(reps) != expected_count:
            errors.append(f"{rel}: expected {expected_count} container replacements, got {len(reps)}")
            continue

        all_warnings.extend(f"{rel}: {w}" for w in check_member_lifetimes(expected, members))
        if rel.endswith(".h") and members and path.with_suffix(".cpp").is_file():
            sib = path.with_suffix(".cpp").read_text(encoding="utf-8")
            all_warnings.extend(f"{rel[:-2]}.cpp: {w}" for w in check_member_lifetimes(sib, members))

        manifest_diffs.append((rel, base, expected))
        if cur == expected:
            continue
        if cur == base:
            all_reps.extend(reps)
            planned_writes.append((path, expected))
        else:
            errors.append(f"{rel}: matches neither clean HEAD nor expected {args.tier}-tier output")

    if errors:
        for e in errors:
            print(f"ERROR: {e}", file=sys.stderr)
        return 4
    if all_warnings:
        for w in all_warnings:
            print(f"WARN: {w}", file=sys.stderr)
        if not args.force_unsafe:
            print("ERROR: aborting on reference-lifetime warning (pass --force-unsafe to override)", file=sys.stderr)
            return 3

    hdr_synced = dest_header.is_file() and dest_header.read_bytes() == header_bytes
    total_sites = sum(manifest.values())
    if args.check:
        ok = hdr_synced and not planned_writes
        print(f"CHECK (tier={args.tier}): header_synced={hdr_synced}, sites={total_sites}, pending={len(planned_writes)}")
        return 0 if ok else 1

    print(f"Plan (tier={args.tier}): files={len(manifest)}, sites={total_sites}, pending={len(all_reps)}")
    for r in all_reps:
        print(f"  {r.rel_path}:{r.line_no}\n    - {r.old_line.strip()}\n    + {r.new_line.strip()}")
    if args.dry_run:
        return 0

    dest_header.parent.mkdir(parents=True, exist_ok=True)
    if not hdr_synced:
        shutil.copy2(src_header, dest_header)
    write_text_atomic(out_patch, build_manifest_patch(header_bytes.decode("utf-8"), manifest_diffs))
    for path, content in planned_writes:
        write_text_atomic(path, content)
    print(f"SUCCESS (tier={args.tier}): applied {len(all_reps)} replacements ({total_sites} active) -> {out_patch}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
