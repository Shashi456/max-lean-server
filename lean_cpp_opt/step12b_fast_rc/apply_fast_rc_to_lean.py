#!/usr/bin/env python3
"""
Idempotent patcher that installs `fast_rc_del.h` into Lean 4 v4.34.0-rc1 and wraps
`lean_dec_ref_cold` in `src/runtime/object.cpp`, keeping stock `lean_dec_ref_cold_stock`
verbatim for MT (`m_rc < 0`), exotic tags, and stack-overflow delegation.

Usage:
  python3 apply_fast_rc_to_lean.py /path/to/lean4 [--dry-run | --check | --revert]
"""
from __future__ import annotations

import argparse
import difflib
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

EXPECTED_GIT_HASH = "3447a668783dbce1a8fdb97101dd067687b2b418"
HEADER_REL_DEST = Path("src/runtime/fast_rc_del.h")
TARGET_REL_PATH = "src/runtime/object.cpp"
INCLUDE_DIRECTIVE = '#include "runtime/fast_rc_del.h"'
WRAPPER_MARKER = "::lean::fast_rc::dec_ref_cold_fast"

# Note: `"C"` inside `extern "C"` is blanked to spaces in masked text.
COLD_DEF_RE = re.compile(
    r"(?m)^(?P<prefix>[ \t]*(?:(?:extern|LEAN_EXPORT|LEAN_COLD|LEAN_NOINLINE)\s+)*void\s+)"
    r"lean_dec_ref_cold\s*\(\s*(?:lean_object\s*\*|lean_obj_arg)\s*(?P<param>[A-Za-z_][A-Za-z0-9_]*)\s*\)\s*(?:noexcept\s*)?\{"
)
STOCK_DEF_RE = re.compile(
    r"(?m)^LEAN_FRC_NOINLINE_COLD static void lean_dec_ref_cold_stock\(lean_object \* (?P<param>[A-Za-z_][A-Za-z0-9_]*)\) \{"
)
HUNK_HDR_RE = re.compile(r"^@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@")


def strip_comments_and_strings(text: str) -> str:
    """Return same-length copy of `text` with C/C++ comments and string/char literals blanked."""
    out = list(text)
    i, n = 0, len(text)
    in_block, in_str, str_ch = False, False, ""
    while i < n:
        if in_block:
            if text[i : i + 2] == "*/":
                out[i] = out[i + 1] = " "
                in_block = False
                i += 2
            else:
                if text[i] != "\n":
                    out[i] = " "
                i += 1
        elif in_str:
            if text[i] != "\n":
                out[i] = " "
            if text[i] == "\\" and i + 1 < n:
                if text[i + 1] != "\n":
                    out[i + 1] = " "
                i += 2
            elif text[i] == str_ch:
                in_str = False
                i += 1
            else:
                i += 1
        elif text[i : i + 2] == "//":
            while i < n and text[i] != "\n":
                out[i] = " "
                i += 1
        elif text[i : i + 2] == "/*":
            out[i] = out[i + 1] = " "
            in_block = True
            i += 2
        elif text[i] in ('"', "'"):
            str_ch = text[i]
            out[i] = " "
            in_str = True
            i += 1
        else:
            i += 1
    return "".join(out)


def find_matching_brace(masked: str, open_pos: int) -> int | None:
    depth = 0
    for i in range(open_pos, len(masked)):
        ch = masked[i]
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth == 0:
                return i
    return None


def insert_include(text: str, masked: str, cold_def_pos: int) -> str:
    """Insert fast_rc_del.h at unconditional file scope strictly before `cold_def_pos`."""
    if INCLUDE_DIRECTIVE in text:
        return text
    lines = text.splitlines(keepends=True)
    masked_lines = masked.splitlines(keepends=True)
    pp_depth = brace_depth = offset = 0
    object_h = lean_h = last_inc = -1

    for idx, (raw_ln, m_ln) in enumerate(zip(lines, masked_lines)):
        if offset >= cold_def_pos:
            break
        stripped = raw_ln.lstrip()
        if re.match(r"^#\s*if(?:def|ndef)?\b", stripped):
            pp_depth += 1
        elif re.match(r"^#\s*endif\b", stripped):
            pp_depth = max(0, pp_depth - 1)
        elif re.match(r"^#\s*include\b", stripped) and pp_depth == 0 and brace_depth == 0:
            last_inc = idx
            if '"runtime/object.h"' in raw_ln:
                object_h = idx
            elif "<lean/lean.h>" in raw_ln:
                lean_h = idx
        if not stripped.startswith("#"):
            for ch in m_ln:
                if ch == "{":
                    brace_depth += 1
                elif ch == "}":
                    brace_depth = max(0, brace_depth - 1)
        offset += len(raw_ln)

    anchor = object_h if object_h >= 0 else (lean_h if lean_h >= 0 else last_inc)
    if anchor < 0:
        raise ValueError(f"No unconditional file-scope #include before lean_dec_ref_cold in {TARGET_REL_PATH}")
    lines.insert(anchor + 1, INCLUDE_DIRECTIVE + "\n")
    return "".join(lines)


def transform_object_cpp(base_text: str) -> str:
    masked = strip_comments_and_strings(base_text)
    matches = list(COLD_DEF_RE.finditer(masked))
    if len(matches) != 1:
        raise ValueError(f"Expected 1 lean_dec_ref_cold definition in {TARGET_REL_PATH}, found {len(matches)}")
    m = matches[0]
    open_brace = m.end() - 1
    close_brace = find_matching_brace(masked, open_brace)
    if close_brace is None:
        raise ValueError(f"Unbalanced braces in lean_dec_ref_cold in {TARGET_REL_PATH}")

    orig_header = base_text[m.start() : open_brace]
    param = m.group("param")
    stock_header = f"LEAN_FRC_NOINLINE_COLD static void lean_dec_ref_cold_stock(lean_object * {param}) "
    wrapper = (
        f"\n\n{orig_header}{{\n"
        f"    ::lean::fast_rc::dec_ref_cold_fast(\n"
        f"        {param},\n"
        f"        [](lean_object * p) noexcept {{ ::lean_free_small_object(p); }},\n"
        f"        [](lean_object * p) noexcept {{ ::lean_free_object(p); }},\n"
        f"        lean_dec_ref_cold_stock);\n"
        f"}}"
    )
    rewritten = (
        base_text[: m.start()] + stock_header + base_text[open_brace : close_brace + 1] + wrapper + base_text[close_brace + 1 :]
    )
    return insert_include(rewritten, strip_comments_and_strings(rewritten), m.start())


def git_output(repo_dir: Path, *args: str) -> str | None:
    try:
        return subprocess.run(
            ["git", "-C", str(repo_dir), *args], capture_output=True, text=True, check=True
        ).stdout
    except (subprocess.SubprocessError, FileNotFoundError):
        return None


def untransform_object_cpp_for_check(patched_text: str) -> str | None:
    if INCLUDE_DIRECTIVE not in patched_text or WRAPPER_MARKER not in patched_text:
        return None
    stripped = patched_text.replace(INCLUDE_DIRECTIVE + "\n", "", 1)
    masked = strip_comments_and_strings(stripped)
    sm = STOCK_DEF_RE.search(masked)
    cm = COLD_DEF_RE.search(masked)
    if sm is None or cm is None or sm.start() >= cm.start():
        return None
    stock_open = sm.end() - 1
    stock_close = find_matching_brace(masked, stock_open)
    wrap_open = cm.end() - 1
    wrap_close = find_matching_brace(masked, wrap_open)
    if stock_close is None or wrap_close is None or stock_close >= cm.start():
        return None
    orig_header = stripped[cm.start() : wrap_open]
    cand = stripped[: sm.start()] + orig_header + stripped[stock_open : stock_close + 1] + stripped[wrap_close + 1 :]
    try:
        return cand if transform_object_cpp(cand) == patched_text else None
    except ValueError:
        return None


def format_unified_lines(diff_iter) -> str:
    out: list[str] = []
    for ln in diff_iter:
        if ln.endswith("\n"):
            out.append(ln)
        else:
            out.append(ln + "\n\\ No newline at end of file\n")
    return "".join(out)


def build_manifest_patch(header_text: str, old_obj: str, new_obj: str) -> str:
    chunks: list[str] = []
    hdr_body = format_unified_lines(
        difflib.unified_diff([], header_text.splitlines(keepends=True), "/dev/null", f"b/{HEADER_REL_DEST.as_posix()}")
    )
    if hdr_body:
        chunks.append(
            f"diff --git a/{HEADER_REL_DEST.as_posix()} b/{HEADER_REL_DEST.as_posix()}\nnew file mode 100644\n" + hdr_body
        )
    obj_body = format_unified_lines(
        difflib.unified_diff(old_obj.splitlines(keepends=True), new_obj.splitlines(keepends=True), f"a/{TARGET_REL_PATH}", f"b/{TARGET_REL_PATH}")
    )
    if obj_body:
        chunks.append(f"diff --git a/{TARGET_REL_PATH} b/{TARGET_REL_PATH}\n" + obj_body)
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


def revert_tree(repo_dir: Path, patch_file: Path, expected_header_bytes: bytes) -> int:
    hdr_rel = HEADER_REL_DEST.as_posix()
    allowed = {hdr_rel, TARGET_REL_PATH}
    hdr = repo_dir / HEADER_REL_DEST
    obj_path = repo_dir / TARGET_REL_PATH

    if hdr.exists() and hdr.read_bytes() != expected_header_bytes:
        print(f"ERROR: refusing to unlink foreign {HEADER_REL_DEST}", file=sys.stderr)
        return 3

    if patch_file.is_file():
        hunks_by_file = parse_unified_patch_hunks(patch_file.read_text(encoding="utf-8"))
        touched = set(hunks_by_file) if hunks_by_file else set()
        if not touched or (touched - allowed) or TARGET_REL_PATH not in touched:
            print(f"ERROR: refusing to reverse {patch_file}; unexpected paths: {sorted(touched - allowed)}", file=sys.stderr)
            return 3
        if not obj_path.is_file():
            print(f"ERROR: missing {obj_path} required to reverse {patch_file}", file=sys.stderr)
            return 3
        restored = reverse_file_hunks(obj_path.read_text(encoding="utf-8"), hunks_by_file[TARGET_REL_PATH])
        if restored is None or INCLUDE_DIRECTIVE in restored or WRAPPER_MARKER in restored:
            print(f"ERROR: patch {patch_file} does not reverse cleanly on {TARGET_REL_PATH}", file=sys.stderr)
            return 3
        write_text_atomic(obj_path, restored)
        if hdr.exists():
            hdr.unlink()
        print(f"Reversed fast-rc patch: {patch_file}")
        return 0

    base = git_output(repo_dir, "show", f"HEAD:{TARGET_REL_PATH}")
    if base is None or not obj_path.is_file():
        print(f"ERROR: cannot revert {TARGET_REL_PATH} without patch file {patch_file} or git HEAD baseline", file=sys.stderr)
        return 3
    cur = obj_path.read_text(encoding="utf-8")
    if cur not in (base, transform_object_cpp(base)) or INCLUDE_DIRECTIVE in base:
        print(f"ERROR: refusing to clobber unrelated edits in {TARGET_REL_PATH}", file=sys.stderr)
        return 3
    write_text_atomic(obj_path, base)
    if hdr.exists():
        hdr.unlink()
    print(f"Reverted {TARGET_REL_PATH} and removed {HEADER_REL_DEST}")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("lean4_src_dir", type=Path, help="Path to Lean 4 git checkout")
    ap.add_argument("--allow-any-commit", action="store_true", help="Allow HEAD other than v4.34.0-rc1")
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--dry-run", action="store_true", help="Show plan without writing")
    mode.add_argument("--check", action="store_true", help="Verify fast-rc installation")
    mode.add_argument("--revert", action="store_true", help="Reverse fast-rc patch")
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

    src_header = Path(__file__).resolve().parent / "fast_rc_del.h"
    if not src_header.is_file():
        print(f"ERROR: missing {src_header}", file=sys.stderr)
        return 2
    header_bytes = src_header.read_bytes()
    dest_header = repo_dir / HEADER_REL_DEST
    out_patch = args.emit_patch or (repo_dir / "applied_fast_rc.patch")

    if args.revert:
        return revert_tree(repo_dir, out_patch, header_bytes)

    if dest_header.exists() and dest_header.read_bytes() != header_bytes:
        if args.check:
            print(f"CHECK (fast-rc): header_synced=False (foreign {HEADER_REL_DEST})")
            return 1
        print(f"ERROR: refusing to overwrite foreign {HEADER_REL_DEST}", file=sys.stderr)
        return 3

    obj_path = repo_dir / TARGET_REL_PATH
    if not obj_path.is_file():
        print(f"ERROR: missing {obj_path}", file=sys.stderr)
        return 4

    current = obj_path.read_text(encoding="utf-8")
    base = git_output(repo_dir, "show", f"HEAD:{TARGET_REL_PATH}") if head is not None else None
    if base is None:
        for cand_patch in (out_patch, repo_dir / "applied_fast_rc.patch"):
            if cand_patch.is_file():
                parsed = parse_unified_patch_hunks(cand_patch.read_text(encoding="utf-8"))
                if parsed and TARGET_REL_PATH in parsed:
                    base = reverse_file_hunks(current, parsed[TARGET_REL_PATH])
                    if base is not None:
                        break
    if base is None:
        base = untransform_object_cpp_for_check(current)
        if base is None and (INCLUDE_DIRECTIVE in current or WRAPPER_MARKER in current):
            print(f"ERROR: {TARGET_REL_PATH} has modified fast-rc markers that do not match expected output", file=sys.stderr)
            return 4
        if base is None:
            base = current
    hdr_synced = dest_header.is_file() and dest_header.read_bytes() == header_bytes

    try:
        expected = transform_object_cpp(base)
    except ValueError as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 4
    obj_patched = current == expected
    if not obj_patched and current != base:
        print(f"ERROR: {TARGET_REL_PATH} matches neither clean baseline nor expected fast-rc output", file=sys.stderr)
        return 4

    if args.check:
        ok = hdr_synced and obj_patched
        print(f"CHECK (fast-rc): header_synced={hdr_synced}, object_cpp_patched={obj_patched}")
        return 0 if ok else 1

    print(f"Plan (fast-rc): target={TARGET_REL_PATH}, already_patched={obj_patched}")
    if args.dry_run:
        return 0

    dest_header.parent.mkdir(parents=True, exist_ok=True)
    if not hdr_synced:
        shutil.copy2(src_header, dest_header)
    write_text_atomic(out_patch, build_manifest_patch(header_bytes.decode("utf-8"), base, expected))
    if not obj_patched:
        write_text_atomic(obj_path, expected)
    print(f"SUCCESS (fast-rc): wrapped lean_dec_ref_cold -> {out_patch}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
