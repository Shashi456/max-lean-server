#!/usr/bin/env python3
"""
Surgical, manifest-verified, idempotent patcher that installs `flat_hash.h` into
Lean 4 v4.34.0-rc1 (3447a668783dbce1a8fdb97101dd067687b2b418) and replaces ONLY
the exact audited hot memoization container declarations for the selected tier.

Tiers (pinned to leanprover/lean4@3447a668783dbce1a8fdb97101dd067687b2b418):
  core        (default, 0 public header layout changes):
                - src/kernel/replace_fn.cpp  (2 declarations: replace_fn, replace_rec_fn)
                - src/kernel/expr_eq_fn.cpp  (1 declaration: expr_eq_fn cache typedef)
                - src/kernel/for_each_fn.cpp (2 declarations: visited sets for for_each/find)
  sharecommon (core + runtime/sharecommon.h, requires rebuilding libleanrt + libleancpp together):
                - src/runtime/sharecommon.h  (2 declarations inside sharecommon_quick_fn)
  all         (sharecommon + kernel/type_checker.h, changes type_checker::state layout):
                - src/kernel/type_checker.h  (5 declarations inside type_checker::state)

Usage:
  python3 apply_flathash_to_lean.py /path/to/lean4 [--tier core|sharecommon|all]
                                                   [--dry-run | --check | --revert]
"""
from __future__ import annotations

import argparse
import difflib
import re
import shutil
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path

EXPECTED_GIT_HASH = "3447a668783dbce1a8fdb97101dd067687b2b418"
HEADER_REL_DEST = Path("src/runtime/flat_hash.h")
INCLUDE_DIRECTIVE = '#include "runtime/flat_hash.h"'

# Exact per-file replacement counts pinned to v4.34.0-rc1 (3447a668783dbce1a8fdb97101dd067687b2b418).
CORE_MANIFEST: dict[str, int] = {
    "src/kernel/replace_fn.cpp": 2,
    "src/kernel/expr_eq_fn.cpp": 1,
    "src/kernel/for_each_fn.cpp": 2,
}

SHARECOMMON_MANIFEST: dict[str, int] = {
    **CORE_MANIFEST,
    "src/runtime/sharecommon.h": 2,
}

ALL_MANIFEST: dict[str, int] = {
    **SHARECOMMON_MANIFEST,
    "src/kernel/type_checker.h": 5,
}

TIER_MANIFESTS: dict[str, dict[str, int]] = {
    "core": CORE_MANIFEST,
    "sharecommon": SHARECOMMON_MANIFEST,
    "all": ALL_MANIFEST,
}

ALL_KNOWN_TARGETS: list[str] = list(ALL_MANIFEST.keys())

CONTAINER_RE = re.compile(
    r"(?<![A-Za-z0-9_:])(?:(?:std|lean)::)?(unordered_(?:map|set))(?=\s*<)"
)

EXPR_MAP_RE = re.compile(r"(?<![A-Za-z0-9_:])(?:lean::)?expr_map\s*<")

DECL_MEMBER_RE = re.compile(
    r">\s*(?:const\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*(?:\[[^\]]*\]\s*)*(?:;|=|\(|\{)"
)

# Static reference-lifetime & C++17 RHS-before-LHS aliasing hazard checks (statement-level).
UNSAFE_REF_PATTERNS = [
    # auto & v = m_cache[k]; or T & v = it->second;
    re.compile(
        r"\b(?:auto|[A-Za-z_][A-Za-z0-9_:<>]*)\s*(?:const\s*)?&\s*[A-Za-z_][A-Za-z0-9_]*\s*=\s*[^;]*\b{name}\b",
        re.S,
    ),
    # T * p = &m_cache[k];
    re.compile(r"&\s*\(?{name}\s*\[", re.S),
]


def find_balanced_bracket_end(text: str, lb_pos: int) -> int | None:
    depth = 0
    i = lb_pos
    n = len(text)
    while i < n:
        ch = text[i]
        if ch == "[":
            depth += 1
        elif ch == "]":
            depth -= 1
            if depth == 0:
                return i
        i += 1
    return None


def statement_has_rhs_before_lhs_alias(stmt: str, name: str) -> bool:
    """Detect `name[...balanced...] = ... name ...` even across newlines, arrays, or nested subscripts."""
    pat = re.compile(rf"\b{re.escape(name)}\s*\[")
    for m in pat.finditer(stmt):
        pos = m.end() - 1
        # Consume one or more chained balanced subscript groups (e.g., `m_infer_type[0][arr[i]]`).
        while pos < len(stmt) and stmt[pos] == "[":
            rb = find_balanced_bracket_end(stmt, pos)
            if rb is None:
                pos = -1
                break
            pos = rb + 1
            while pos < len(stmt) and stmt[pos].isspace():
                pos += 1
        if pos < 0:
            continue
        rest = stmt[pos:]
        if rest.startswith("=") and not rest.startswith("=="):
            rhs = rest[1:]
            if re.search(rf"\b{re.escape(name)}\b", rhs):
                return True
    return False


@dataclass
class Replacement:
    rel_path: str
    line_no: int
    old_line: str
    new_line: str


def strip_comments_and_strings(line: str, in_block_comment: bool) -> tuple[str, bool]:
    """Return a masked copy of `line` (same length) with comments/strings blanked."""
    out = list(line)
    i = 0
    n = len(line)
    in_str = False
    str_ch = ""
    while i < n:
        if in_block_comment:
            if line[i : i + 2] == "*/":
                out[i] = " "
                out[i + 1] = " "
                in_block_comment = False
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
        else:
            if line[i : i + 2] == "//":
                for j in range(i, n):
                    out[j] = " "
                break
            elif line[i : i + 2] == "/*":
                out[i] = " "
                out[i + 1] = " "
                in_block_comment = True
                i += 2
            elif line[i] in ('"', "'"):
                str_ch = line[i]
                out[i] = " "
                in_str = True
                i += 1
            else:
                i += 1
    return "".join(out), in_block_comment


def find_balanced_template_end(text: str, lt_pos: int) -> int | None:
    depth = 0
    i = lt_pos
    n = len(text)
    while i < n:
        ch = text[i]
        if ch == "<":
            depth += 1
        elif ch == ">":
            depth -= 1
            if depth == 0:
                return i
        i += 1
    return None


def insert_include(text: str) -> str:
    if INCLUDE_DIRECTIVE in text:
        return text
    lines = text.splitlines(keepends=True)
    last_inc = -1
    for idx, line in enumerate(lines):
        if line.lstrip().startswith("#include "):
            last_inc = idx
    insert_at = last_inc + 1 if last_inc >= 0 else 0
    lines.insert(insert_at, INCLUDE_DIRECTIVE + "\n")
    return "".join(lines)


def audit_member_lifetimes(full_text: str, member_names: set[str]) -> list[str]:
    """Statement-level static reference-lifetime and C++17 RHS-before-LHS aliasing audit."""
    warnings: list[str] = []
    if not member_names:
        return warnings
    masked_lines: list[str] = []
    in_block = False
    for raw_line in full_text.splitlines(keepends=True):
        m, in_block = strip_comments_and_strings(raw_line, in_block)
        masked_lines.append(m)
    masked_full = "".join(masked_lines)

    # Split into statement spans while preserving exact starting line numbers.
    pos = 0
    for stmt in re.split(r"[;{}]", masked_full):
        start_line = masked_full.count("\n", 0, pos) + 1
        pos += len(stmt) + 1
        if not stmt.strip():
            continue
        for name in sorted(member_names):
            if name not in stmt:
                continue
            flagged = False
            for pat in UNSAFE_REF_PATTERNS:
                rx = re.compile(pat.pattern.format(name=re.escape(name)), pat.flags)
                if rx.search(stmt):
                    flagged = True
                    break
            if not flagged and statement_has_rhs_before_lhs_alias(stmt, name):
                flagged = True
            if flagged:
                snippet = " ".join(stmt.strip().split())[:120]
                warnings.append(
                    f"line {start_line}: unsafe reference/aliasing on `{name}` -> {snippet}"
                )
    return warnings


def enclosing_class_name(lines: list[str], line_idx: int) -> str | None:
    """Return the enclosing class/struct name for `line_idx` using brace depth."""
    masked_lines: list[str] = []
    in_block = False
    for raw in lines[: line_idx + 1]:
        m, in_block = strip_comments_and_strings(raw, in_block)
        masked_lines.append(m)

    depth = 0
    class_hdr_re = re.compile(
        r"\b(?:class|struct)\s+(?:(?:LEAN_EXPORT|alignas\s*\([^)]*\)|__attribute__\s*\(\([^)]*\)\))\s+)*([A-Za-z_][A-Za-z0-9_]*)\b"
    )
    for j in range(line_idx - 1, -1, -1):
        line = masked_lines[j]
        for ch in reversed(line):
            if ch == "}":
                depth += 1
            elif ch == "{":
                depth -= 1
                if depth < 0:
                    header = masked_lines[j - 1] + " " + line if j > 0 else line
                    cm = class_hdr_re.search(header)
                    if cm:
                        return cm.group(1)
                    depth = 0
    return None


def extract_typedef_members(text: str, typedef_names: set[str]) -> set[str]:
    """Find member names declared with any patched local typedef (incl. arrays like `m_infer_type[2]`)."""
    found: set[str] = set()
    if not typedef_names:
        return found
    in_block = False
    for raw_line in text.splitlines():
        masked, in_block = strip_comments_and_strings(raw_line, in_block)
        for td in typedef_names:
            for m in re.finditer(
                rf"\b{re.escape(td)}\s*(?:\*\s*|\&\s*)?([A-Za-z_][A-Za-z0-9_]*)\s*(?:\[[^\]]*\]\s*)*(?:;|=|\()",
                masked,
            ):
                found.add(m.group(1))
    return found


def patch_file_content(
    rel_path: str,
    text: str,
    patch_expr_map_alias: bool = False,
) -> tuple[str, list[Replacement], set[str]]:
    lines = text.splitlines(keepends=True)
    new_lines = list(lines)
    replacements: list[Replacement] = []
    members: set[str] = set()
    typedefs: set[str] = set()
    in_block = False

    is_sharecommon = rel_path.endswith("sharecommon.h")
    is_type_checker = rel_path.endswith("type_checker.h")

    for idx, raw_line in enumerate(lines):
        masked, in_block = strip_comments_and_strings(raw_line, in_block)
        stripped = masked.lstrip()
        if stripped.startswith("#"):
            continue
        if re.match(
            r"^(?:template\s*<[^>]*>\s*)?using\s+(?:std::)?(?:unordered_(?:map|set)|expr_map)\b",
            stripped,
        ):
            continue

        matches = list(CONTAINER_RE.finditer(masked))
        expr_map_matches = (
            list(EXPR_MAP_RE.finditer(masked))
            if (patch_expr_map_alias and is_type_checker)
            else []
        )
        if not matches and not expr_map_matches:
            continue

        if is_sharecommon and enclosing_class_name(lines, idx) != "sharecommon_quick_fn":
            continue

        updated = raw_line
        changed = False
        window = "".join(lines[idx : min(len(lines), idx + 4)])
        is_typedef_line = bool(re.match(r"^typedef\b", stripped))

        for m in reversed(matches):
            kind = m.group(1)
            target = "::lean::flat_hash_map" if kind == "unordered_map" else "::lean::flat_hash_set"
            updated = updated[: m.start()] + target + updated[m.end() :]
            changed = True

            lt_pos = window.find("<", m.end())
            if lt_pos != -1:
                gt_pos = find_balanced_template_end(window, lt_pos)
                if gt_pos is not None:
                    mm = DECL_MEMBER_RE.match(window[gt_pos:])
                    if mm:
                        if is_typedef_line:
                            typedefs.add(mm.group(1))
                        else:
                            members.add(mm.group(1))

        if not matches and expr_map_matches:
            for m in reversed(expr_map_matches):
                lt_pos = masked.find("<", m.start())
                gt_pos = find_balanced_template_end(masked, lt_pos) if lt_pos != -1 else None
                if gt_pos is None:
                    continue
                val_type = raw_line[lt_pos + 1 : gt_pos].strip()
                replacement = f"::lean::flat_hash_map<expr, {val_type}, expr_hash>"
                updated = updated[: m.start()] + replacement + updated[gt_pos + 1 :]
                changed = True
                mm = DECL_MEMBER_RE.match(masked[gt_pos:])
                if mm:
                    if is_typedef_line:
                        typedefs.add(mm.group(1))
                    else:
                        members.add(mm.group(1))

        if changed:
            new_lines[idx] = updated
            replacements.append(
                Replacement(
                    rel_path=rel_path,
                    line_no=idx + 1,
                    old_line=raw_line.rstrip("\r\n"),
                    new_line=updated.rstrip("\r\n"),
                )
            )

    if not replacements:
        return text, [], set()

    patched = insert_include("".join(new_lines))
    members |= extract_typedef_members(patched, typedefs)
    return patched, replacements, members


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


def build_manifest_patch(
    header_content: str,
    file_diffs: list[tuple[str, str, str]],
) -> str:
    """Emit a self-contained unified diff covering ONLY flat_hash.h + manifest files."""
    chunks: list[str] = []

    hdr_lines = header_content.splitlines(keepends=True)
    hdr_diff = list(
        difflib.unified_diff(
            [],
            hdr_lines,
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

    for rel_path, old_text, new_text in file_diffs:
        if old_text == new_text:
            continue
        ud = list(
            difflib.unified_diff(
                old_text.splitlines(keepends=True),
                new_text.splitlines(keepends=True),
                fromfile=f"a/{rel_path}",
                tofile=f"b/{rel_path}",
            )
        )
        if ud:
            chunks.append(f"diff --git a/{rel_path} b/{rel_path}\n" + "".join(ud))

    return "".join(chunks)


def parse_patch_paths(patch_text: str) -> set[str]:
    paths: set[str] = set()
    for line in patch_text.splitlines():
        m = re.match(r"^diff --git a/(\S+) b/(\S+)$", line)
        if m:
            paths.add(m.group(1))
            paths.add(m.group(2))
    return paths


def revert_tree(
    repo_dir: Path,
    patch_file: Path,
    manifest: dict[str, int],
    expected_header_bytes: bytes,
) -> int:
    hdr = repo_dir / HEADER_REL_DEST
    allowed_paths = {HEADER_REL_DEST.as_posix()} | set(manifest.keys())

    if patch_file.is_file():
        patch_text = patch_file.read_text(encoding="utf-8")
        touched = parse_patch_paths(patch_text)
        if not touched:
            print(f"ERROR: recorded patch {patch_file} contains no diff headers", file=sys.stderr)
            return 3
        unexpected = sorted(touched - allowed_paths)
        if unexpected:
            print(
                f"ERROR: refusing to reverse {patch_file}; touches paths outside selected tier: {unexpected}",
                file=sys.stderr,
            )
            return 3
        chk = subprocess.run(
            ["git", "-C", str(repo_dir), "apply", "--reverse", "--check", str(patch_file)],
            capture_output=True,
            text=True,
        )
        if chk.returncode == 0:
            subprocess.run(
                ["git", "-C", str(repo_dir), "apply", "--reverse", str(patch_file)],
                check=True,
            )
            print(f"Cleanly reversed manifest-verified patch: {patch_file}")
            return 0
        print(
            f"ERROR: recorded patch {patch_file} does not reverse cleanly:\n{chk.stderr}",
            file=sys.stderr,
        )
        return 3

    # Fallback when no recorded patch exists: verify strict ownership of every file & header.
    if hdr.exists() and hdr.read_bytes() != expected_header_bytes:
        print(
            f"ERROR: refusing to unlink {HEADER_REL_DEST}; contents do not match owned flat_hash.h",
            file=sys.stderr,
        )
        return 3
    for rel in ALL_KNOWN_TARGETS:
        if rel in manifest:
            continue
        p = repo_dir / rel
        if p.is_file() and INCLUDE_DIRECTIVE in p.read_text(encoding="utf-8"):
            print(
                f"ERROR: out-of-tier file {rel} still includes {HEADER_REL_DEST}; pass its tier to --revert",
                file=sys.stderr,
            )
            return 3
    for rel in manifest:
        path = repo_dir / rel
        base = git_show_head(repo_dir, rel)
        if base is None or not path.is_file():
            continue
        expected_patched, _, _ = patch_file_content(
            rel, base, patch_expr_map_alias=(rel.endswith("type_checker.h"))
        )
        current = path.read_text(encoding="utf-8")
        if current != base and current != expected_patched:
            print(
                f"ERROR: refusing to clobber unrelated local edits in {rel}",
                file=sys.stderr,
            )
            return 3
    for rel in manifest:
        path = repo_dir / rel
        base = git_show_head(repo_dir, rel)
        if base is not None and path.is_file():
            path.write_text(base, encoding="utf-8")
    if hdr.exists():
        hdr.unlink()
    print(f"Reverted {len(manifest)} manifest files and removed owned {HEADER_REL_DEST}")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("lean4_src_dir", type=Path, help="Path to Lean 4 git checkout")
    ap.add_argument(
        "--tier",
        choices=["core", "sharecommon", "all"],
        default="core",
        help="core (default, 5 .cpp sites, 0 header ABI change); sharecommon (+2 in sharecommon.h); all (+5 in type_checker.h)",
    )
    ap.add_argument(
        "--allow-any-commit",
        action="store_true",
        help="Allow patching a git HEAD other than v4.34.0-rc1",
    )
    ap.add_argument(
        "--force-unsafe",
        action="store_true",
        help="Proceed even if static reference-lifetime audit flags a warning",
    )
    mode_grp = ap.add_mutually_exclusive_group()
    mode_grp.add_argument("--dry-run", action="store_true", help="Report planned edits without writing")
    mode_grp.add_argument(
        "--check",
        action="store_true",
        help="Verify exact manifest match for the selected tier (fails on missing or out-of-tier edits)",
    )
    mode_grp.add_argument("--revert", action="store_true", help="Safely reverse the recorded manifest patch")
    ap.add_argument(
        "--emit-patch",
        type=Path,
        default=None,
        help="Path to manifest-scoped unified diff (default: <lean4_src_dir>/applied_flathash.patch)",
    )
    args = ap.parse_args()

    repo_dir = args.lean4_src_dir.resolve()
    if not (repo_dir / "src").is_dir():
        print(f"ERROR: {repo_dir}/src does not exist", file=sys.stderr)
        return 2

    head = get_git_head(repo_dir)
    if head is None:
        if not args.allow_any_commit:
            print(
                f"ERROR: {repo_dir} is not a git repo (pass --allow-any-commit for mock/tarball tests)",
                file=sys.stderr,
            )
            return 2
    elif head != EXPECTED_GIT_HASH:
        msg = f"HEAD={head} != expected v4.34.0-rc1 ({EXPECTED_GIT_HASH})"
        if not args.allow_any_commit:
            print(f"ERROR: {msg} (pass --allow-any-commit to override)", file=sys.stderr)
            return 2
        print(f"WARN: {msg}", file=sys.stderr)
    else:
        print(f"Verified exact Lean v4.34.0-rc1 HEAD: {head}")

    manifest = TIER_MANIFESTS[args.tier]
    out_patch = args.emit_patch or (repo_dir / "applied_flathash.patch")

    src_header = Path(__file__).resolve().parent / "flat_hash.h"
    if not src_header.is_file():
        print(f"ERROR: missing {src_header}", file=sys.stderr)
        return 2
    header_bytes = src_header.read_bytes()
    header_text = header_bytes.decode("utf-8")
    dest_header = repo_dir / HEADER_REL_DEST

    if args.revert:
        return revert_tree(repo_dir, out_patch, manifest, header_bytes)

    # Ensure out-of-tier files exist and are unmodified from HEAD.
    if head is not None:
        for rel in ALL_KNOWN_TARGETS:
            if rel in manifest:
                continue
            path = repo_dir / rel
            base = git_show_head(repo_dir, rel)
            if base is not None:
                if not path.is_file():
                    print(
                        f"ERROR: out-of-tier tracked file {rel} is missing from working tree",
                        file=sys.stderr,
                    )
                    return 4
                if path.read_text(encoding="utf-8") != base:
                    print(
                        f"ERROR: out-of-tier file {rel} differs from HEAD (revert previous tier before applying --tier {args.tier})",
                        file=sys.stderr,
                    )
                    return 4

    # Refuse to overwrite an existing destination flat_hash.h with foreign contents.
    if dest_header.exists() and dest_header.read_bytes() != header_bytes:
        if args.check:
            print(
                f"CHECK (tier={args.tier}): header_synced=False (foreign {HEADER_REL_DEST} bytes)"
            )
            return 1
        print(
            f"ERROR: refusing to overwrite differing {HEADER_REL_DEST}; inspect or remove it first",
            file=sys.stderr,
        )
        return 3

    all_replacements: list[Replacement] = []
    all_warnings: list[str] = []
    planned_writes: list[tuple[Path, str]] = []
    manifest_diffs: list[tuple[str, str, str]] = []
    mismatch_errors: list[str] = []

    for rel, expected_count in manifest.items():
        path = repo_dir / rel
        if not path.is_file():
            mismatch_errors.append(f"missing manifest file: {rel}")
            continue
        current = path.read_text(encoding="utf-8")
        base = git_show_head(repo_dir, rel) if head is not None else current
        if base is None:
            base = current

        expected_patched, base_reps, members = patch_file_content(
            rel,
            base,
            patch_expr_map_alias=(rel.endswith("type_checker.h")),
        )
        if len(base_reps) != expected_count:
            mismatch_errors.append(
                f"{rel}: expected exactly {expected_count} container replacements on pinned tree, got {len(base_reps)}"
            )
            continue

        # Run static lifetime audit unconditionally (including on already-patched files in --check!).
        for w in audit_member_lifetimes(expected_patched, members):
            all_warnings.append(f"{rel}: {w}")
        if rel.endswith(".h") and members:
            sibling_cpp = path.with_suffix(".cpp")
            if sibling_cpp.is_file():
                for w in audit_member_lifetimes(sibling_cpp.read_text(encoding="utf-8"), members):
                    all_warnings.append(f"{rel[:-2]}.cpp: {w}")

        manifest_diffs.append((rel, base, expected_patched))

        if current == expected_patched:
            continue
        elif current == base:
            all_replacements.extend(base_reps)
            planned_writes.append((path, expected_patched))
        else:
            mismatch_errors.append(
                f"{rel}: working tree matches neither clean HEAD nor expected {args.tier}-tier patched output"
            )

    if mismatch_errors:
        for err in mismatch_errors:
            print(f"ERROR: {err}", file=sys.stderr)
        return 4

    if all_warnings:
        print("STATIC LIFETIME AUDIT WARNINGS:", file=sys.stderr)
        for w in all_warnings:
            print(f"  [WARN] {w}", file=sys.stderr)
        if not args.force_unsafe:
            print(
                "ERROR: Aborting due to reference-lifetime/aliasing audit warning (pass --force-unsafe to override)",
                file=sys.stderr,
            )
            return 3

    hdr_synced = dest_header.is_file() and dest_header.read_bytes() == header_bytes
    total_manifest_sites = sum(manifest.values())

    if args.check:
        ok = hdr_synced and len(planned_writes) == 0
        print(
            f"CHECK (tier={args.tier}): header_synced={hdr_synced}, "
            f"manifest_sites={total_manifest_sites}, pending_files={len(planned_writes)}"
        )
        return 0 if ok else 1

    print(
        f"Plan (tier={args.tier}): header -> {HEADER_REL_DEST}, "
        f"manifest_files={len(manifest)}, manifest_sites={total_manifest_sites}, "
        f"pending_replacements={len(all_replacements)}"
    )
    for r in all_replacements:
        print(f"  {r.rel_path}:{r.line_no}")
        print(f"    - {r.old_line.strip()}")
        print(f"    + {r.new_line.strip()}")

    if args.dry_run:
        print("DRY-RUN complete (no files modified).")
        return 0

    dest_header.parent.mkdir(parents=True, exist_ok=True)
    if not hdr_synced:
        shutil.copy2(src_header, dest_header)
        print(f"Installed {dest_header}")

    for path, content in planned_writes:
        path.write_text(content, encoding="utf-8")

    patch_text = build_manifest_patch(header_text, manifest_diffs)
    out_patch.write_text(patch_text, encoding="utf-8")
    print(f"Wrote manifest-scoped audit diff (including flat_hash.h) -> {out_patch}")

    print(
        f"SUCCESS (tier={args.tier}): applied {len(all_replacements)} new replacements "
        f"({total_manifest_sites} verified manifest sites active)."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
