#!/usr/bin/env python3
"""
Surgical, idempotent, manifest-verified opt-in patcher for Step 12b (`--with-fast-rc`).
Installs `src/runtime/fast_rc_del.h` and wraps `lean_dec_ref_cold` in
`src/runtime/object.cpp` on Lean 4 v4.34.0-rc1 (3447a668783dbce1a8fdb97101dd067687b2b418),
preserving stock `lean_dec_ref_cold_stock` verbatim for MT (`m_rc < 0`), exotic tags,
and rare stack-overflow delegation.

Usage:
  python3 apply_fast_rc_to_lean.py /path/to/lean4 [--dry-run | --check | --revert]
"""
from __future__ import annotations

import argparse
import difflib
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

# Match the exact definition header of `lean_dec_ref_cold(lean_object * <param>)` followed by `{`.
# Allows arbitrary modifier ordering before `void`, `lean_object *` or `lean_obj_arg`, and optional `noexcept`.
# Note: in `masked`, `"C"` inside `extern "C"` is blanked to spaces.
COLD_DEF_RE = re.compile(
    r"(?m)^(?P<prefix>[ \t]*(?:(?:extern|LEAN_EXPORT|LEAN_COLD|LEAN_NOINLINE)\s+)*void\s+)"
    r"lean_dec_ref_cold\s*\(\s*(?:lean_object\s*\*|lean_obj_arg)\s*(?P<param>[A-Za-z_][A-Za-z0-9_]*)\s*\)\s*(?:noexcept\s*)?\{"
)


def strip_comments_and_strings(text: str) -> str:
    """Return same-length copy of `text` with C/C++ comments and string/char literals blanked."""
    out = list(text)
    i = 0
    n = len(text)
    in_block = False
    in_str = False
    str_ch = ""
    while i < n:
        if in_block:
            if text[i : i + 2] == "*/":
                out[i] = " "
                out[i + 1] = " "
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
        else:
            if text[i : i + 2] == "//":
                while i < n and text[i] != "\n":
                    out[i] = " "
                    i += 1
            elif text[i : i + 2] == "/*":
                out[i] = " "
                out[i + 1] = " "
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
    i = open_pos
    n = len(masked)
    while i < n:
        ch = masked[i]
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth == 0:
                return i
        i += 1
    return None


def insert_include(text: str, masked: str, cold_def_pos: int) -> str:
    """
    Insert `#include "runtime/fast_rc_del.h"` unconditionally at file scope
    (pp_depth == 0 AND brace_depth == 0 AND strictly before `cold_def_pos`),
    preferring immediately after `#include "runtime/object.h"`.
    Never lands inside `#if`/`#ifdef` guards, inside `namespace lean {`, or
    below `lean_dec_ref_cold`.
    """
    if INCLUDE_DIRECTIVE in text:
        return text

    lines = text.splitlines(keepends=True)
    masked_lines = masked.splitlines(keepends=True)
    pp_depth = 0
    brace_depth = 0
    offset = 0
    object_h_line = -1
    lean_h_line = -1
    last_top_inc = -1

    for idx, (raw_ln, m_ln) in enumerate(zip(lines, masked_lines)):
        if offset >= cold_def_pos:
            break
        stripped = raw_ln.lstrip()
        if re.match(r"^#\s*if(?:def|ndef)?\b", stripped):
            pp_depth += 1
        elif re.match(r"^#\s*endif\b", stripped):
            pp_depth = max(0, pp_depth - 1)
        elif re.match(r"^#\s*include\b", stripped) and pp_depth == 0 and brace_depth == 0:
            last_top_inc = idx
            if '"runtime/object.h"' in raw_ln:
                object_h_line = idx
            elif "<lean/lean.h>" in raw_ln:
                lean_h_line = idx

        # Track top-level braces (namespaces, extern "C" { ... }, functions) outside preprocessor lines.
        if not stripped.startswith("#"):
            for ch in m_ln:
                if ch == "{":
                    brace_depth += 1
                elif ch == "}":
                    brace_depth = max(0, brace_depth - 1)

        offset += len(raw_ln)

    anchor = object_h_line if object_h_line >= 0 else (lean_h_line if lean_h_line >= 0 else last_top_inc)
    if anchor < 0:
        raise ValueError(
            f"Could not find an unconditional file-scope #include before lean_dec_ref_cold in {TARGET_REL_PATH}"
        )
    lines.insert(anchor + 1, INCLUDE_DIRECTIVE + "\n")
    return "".join(lines)


def transform_object_cpp(base_text: str) -> str:
    masked = strip_comments_and_strings(base_text)
    matches = list(COLD_DEF_RE.finditer(masked))
    if len(matches) != 1:
        raise ValueError(
            f"Expected exactly 1 lean_dec_ref_cold definition in {TARGET_REL_PATH}, found {len(matches)}"
        )
    m = matches[0]
    open_brace = m.end() - 1
    close_brace = find_matching_brace(masked, open_brace)
    if close_brace is None:
        raise ValueError(f"Unbalanced braces in lean_dec_ref_cold in {TARGET_REL_PATH}")

    orig_header = base_text[m.start() : open_brace]
    param = m.group("param")
    # Preserve exact stock body under LEAN_FRC_NOINLINE_COLD static helper so
    # Clang -O3 never inlines the cold MT/exotic body back into Fast Path 0.
    stock_header = f"LEAN_FRC_NOINLINE_COLD static void lean_dec_ref_cold_stock(lean_object * {param}) "
    wrapper = (
        "\n\n"
        f"{orig_header}{{\n"
        f"    ::lean::fast_rc::dec_ref_cold_fast(\n"
        f"        {param},\n"
        f"        [](lean_object * p) noexcept {{ ::lean_free_small_object(p); }},\n"
        f"        [](lean_object * p) noexcept {{ ::lean_free_object(p); }},\n"
        f"        lean_dec_ref_cold_stock);\n"
        f"}}"
    )

    rewritten = (
        base_text[: m.start()]
        + stock_header
        + base_text[open_brace : close_brace + 1]
        + wrapper
        + base_text[close_brace + 1 :]
    )
    return insert_include(rewritten, strip_comments_and_strings(rewritten), m.start())


def get_git_head(repo_dir: Path) -> str | None:
    try:
        res = subprocess.run(
            ["git", "-C", str(repo_dir), "rev-parse", "HEAD"],
            capture_output=True,
            text=True,
            check=True,
        )
        return res.stdout.strip()
    except (subprocess.SubprocessError, FileNotFoundError):
        return None


def git_show_head(repo_dir: Path, rel_path: str) -> str | None:
    try:
        res = subprocess.run(
            ["git", "-C", str(repo_dir), "show", f"HEAD:{rel_path}"],
            capture_output=True,
            text=True,
            check=True,
        )
        return res.stdout
    except (subprocess.SubprocessError, FileNotFoundError):
        return None


def build_manifest_patch(header_text: str, old_obj: str, new_obj: str) -> str:
    chunks: list[str] = []
    hdr_diff = list(
        difflib.unified_diff(
            [],
            header_text.splitlines(keepends=True),
            fromfile="/dev/null",
            tofile=f"b/{HEADER_REL_DEST.as_posix()}",
        )
    )
    if hdr_diff:
        chunks.append(
            f"diff --git a/{HEADER_REL_DEST.as_posix()} b/{HEADER_REL_DEST.as_posix()}\n"
            f"new file mode 100644\n"
            + "".join(hdr_diff)
        )
    obj_diff = list(
        difflib.unified_diff(
            old_obj.splitlines(keepends=True),
            new_obj.splitlines(keepends=True),
            fromfile=f"a/{TARGET_REL_PATH}",
            tofile=f"b/{TARGET_REL_PATH}",
        )
    )
    if obj_diff:
        chunks.append(f"diff --git a/{TARGET_REL_PATH} b/{TARGET_REL_PATH}\n" + "".join(obj_diff))
    return "".join(chunks)


def parse_patch_paths(patch_text: str) -> set[str]:
    paths: set[str] = set()
    for line in patch_text.splitlines():
        m = re.match(r"^diff --git a/(\S+) b/(\S+)$", line)
        if m:
            paths.add(m.group(1))
            paths.add(m.group(2))
    return paths


def revert_tree(repo_dir: Path, patch_file: Path, expected_header_bytes: bytes) -> int:
    allowed = {HEADER_REL_DEST.as_posix(), TARGET_REL_PATH}
    hdr = repo_dir / HEADER_REL_DEST
    if patch_file.is_file():
        txt = patch_file.read_text(encoding="utf-8")
        touched = parse_patch_paths(txt)
        if not touched or (touched - allowed):
            print(
                f"ERROR: refusing to reverse {patch_file}; unexpected paths: {sorted(touched - allowed)}",
                file=sys.stderr,
            )
            return 3
        chk = subprocess.run(
            ["git", "-C", str(repo_dir), "apply", "--reverse", "--check", str(patch_file)],
            capture_output=True,
            text=True,
        )
        if chk.returncode != 0:
            print(f"ERROR: patch does not reverse cleanly:\n{chk.stderr}", file=sys.stderr)
            return 3
        subprocess.run(["git", "-C", str(repo_dir), "apply", "--reverse", str(patch_file)], check=True)
        print(f"Cleanly reversed Step 12b patch: {patch_file}")
        return 0

    if hdr.exists() and hdr.read_bytes() != expected_header_bytes:
        print(f"ERROR: refusing to unlink foreign {HEADER_REL_DEST}", file=sys.stderr)
        return 3
    obj_path = repo_dir / TARGET_REL_PATH
    base = git_show_head(repo_dir, TARGET_REL_PATH)
    if base is not None and obj_path.is_file():
        expected = transform_object_cpp(base)
        cur = obj_path.read_text(encoding="utf-8")
        if cur != base and cur != expected:
            print(f"ERROR: refusing to clobber unrelated edits in {TARGET_REL_PATH}", file=sys.stderr)
            return 3
        obj_path.write_text(base, encoding="utf-8")
    if hdr.exists():
        hdr.unlink()
    print(f"Reverted {TARGET_REL_PATH} and removed owned {HEADER_REL_DEST}")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("lean4_src_dir", type=Path, help="Path to Lean 4 git checkout")
    ap.add_argument("--allow-any-commit", action="store_true", help="Allow HEAD other than v4.34.0-rc1")
    mode_grp = ap.add_mutually_exclusive_group()
    mode_grp.add_argument("--dry-run", action="store_true", help="Show plan without writing")
    mode_grp.add_argument("--check", action="store_true", help="Verify exact Step 12b installation")
    mode_grp.add_argument("--revert", action="store_true", help="Safely reverse Step 12b patch")
    ap.add_argument(
        "--emit-patch",
        type=Path,
        default=None,
        help="Path to manifest-scoped unified diff (default: <lean4_src_dir>/applied_fast_rc.patch)",
    )
    args = ap.parse_args()

    repo_dir = args.lean4_src_dir.resolve()
    if not (repo_dir / "src").is_dir():
        print(f"ERROR: {repo_dir}/src does not exist", file=sys.stderr)
        return 2

    head = get_git_head(repo_dir)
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
        print(f"Verified exact Lean v4.34.0-rc1 HEAD: {head}")

    src_header = Path(__file__).resolve().parent / "fast_rc_del.h"
    if not src_header.is_file():
        print(f"ERROR: missing {src_header}", file=sys.stderr)
        return 2
    header_bytes = src_header.read_bytes()
    header_text = header_bytes.decode("utf-8")
    dest_header = repo_dir / HEADER_REL_DEST
    out_patch = args.emit_patch or (repo_dir / "applied_fast_rc.patch")

    if args.revert:
        return revert_tree(repo_dir, out_patch, header_bytes)

    if dest_header.exists() and dest_header.read_bytes() != header_bytes:
        if args.check:
            print(f"CHECK: header_synced=False (foreign {HEADER_REL_DEST})")
            return 1
        print(f"ERROR: refusing to overwrite foreign {HEADER_REL_DEST}", file=sys.stderr)
        return 3

    obj_path = repo_dir / TARGET_REL_PATH
    if not obj_path.is_file():
        print(f"ERROR: missing {obj_path}", file=sys.stderr)
        return 4

    current = obj_path.read_text(encoding="utf-8")
    base = git_show_head(repo_dir, TARGET_REL_PATH) if head is not None else None
    hdr_synced = dest_header.is_file() and dest_header.read_bytes() == header_bytes

    if base is not None:
        try:
            expected_patched = transform_object_cpp(base)
        except ValueError as exc:
            print(f"ERROR: {exc}", file=sys.stderr)
            return 4
        obj_patched = current == expected_patched
        if not obj_patched and current != base:
            print(
                f"ERROR: {TARGET_REL_PATH} matches neither clean HEAD nor expected Step 12b patched output",
                file=sys.stderr,
            )
            return 4
    else:
        # Non-git directory (--allow-any-commit): detect already-patched state so
        # --check and repeated applies are idempotent and never double-wrap.
        already_wrapped = (
            INCLUDE_DIRECTIVE in current
            and WRAPPER_MARKER in current
            and "lean_dec_ref_cold_stock" in current
        )
        if already_wrapped:
            base = current
            expected_patched = current
            obj_patched = True
        else:
            base = current
            try:
                expected_patched = transform_object_cpp(base)
            except ValueError as exc:
                print(f"ERROR: {exc}", file=sys.stderr)
                return 4
            obj_patched = False

    if args.check:
        ok = hdr_synced and obj_patched and (WRAPPER_MARKER in current)
        print(f"CHECK (fast-rc): header_synced={hdr_synced}, object_cpp_patched={obj_patched}")
        return 0 if ok else 1

    print(
        f"Plan (fast-rc): header -> {HEADER_REL_DEST}, "
        f"target={TARGET_REL_PATH}, already_patched={obj_patched}"
    )
    if args.dry_run:
        print("DRY-RUN complete (no files modified).")
        return 0

    dest_header.parent.mkdir(parents=True, exist_ok=True)
    if not hdr_synced:
        shutil.copy2(src_header, dest_header)
        print(f"Installed {dest_header}")
    if not obj_patched:
        obj_path.write_text(expected_patched, encoding="utf-8")

    if head is not None or not obj_patched or not out_patch.is_file():
        out_patch.write_text(build_manifest_patch(header_text, base, expected_patched), encoding="utf-8")
        print(f"Wrote manifest-scoped audit diff -> {out_patch}")
    print("SUCCESS (fast-rc): lean_dec_ref_cold wrapped cleanly.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
