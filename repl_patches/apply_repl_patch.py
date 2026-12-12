#!/usr/bin/env python3
"""Apply `repl_fastpath.patch` cleanly and idempotently to a `leanprover-community/repl` checkout."""

from __future__ import annotations

import subprocess
import sys
from pathlib import Path

EXPECTED_PATCH_ID = "repl-fastpath-v3"
LEGACY_PATCH_MARKERS = (
    "repl-fastpath-",
    "repl_capabilities",
    "getNumHeartbeats",
    "failureGoals",
    "prefixCacheRef",
)


def main() -> int:
    repl_dir = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else Path("repl").resolve()
    patch_file = Path(__file__).resolve().parent / "repl_fastpath.patch"
    if not repl_dir.is_dir() or not patch_file.is_file():
        print(f"ERROR: Missing repl dir ({repl_dir}) or patch ({patch_file})", file=sys.stderr)
        return 1

    main_lean = repl_dir / "REPL" / "Main.lean"
    main_txt = main_lean.read_text(encoding="utf-8") if main_lean.is_file() else ""

    if EXPECTED_PATCH_ID in main_txt:
        rev = subprocess.run(
            ["git", "apply", "--reverse", "--check", str(patch_file)],
            cwd=repl_dir,
            capture_output=True,
            text=True,
        )
        if rev.returncode == 0:
            print(f"REPL fast-path patch ({EXPECTED_PATCH_ID}) already present in {repl_dir}")
            return 0
        print(
            f"ERROR: {main_lean} contains {EXPECTED_PATCH_ID!r} but does not match {patch_file.name}.\n"
            f"Reset the checkout (e.g., `git -C {repl_dir} checkout -- .`) before re-applying.\n"
            f"{rev.stderr}",
            file=sys.stderr,
        )
        return 1

    chk = subprocess.run(
        ["git", "apply", "--check", str(patch_file)],
        cwd=repl_dir,
        capture_output=True,
        text=True,
    )
    if chk.returncode != 0:
        has_legacy = any(marker in main_txt for marker in LEGACY_PATCH_MARKERS)
        if has_legacy:
            print(
                f"ERROR: Older or incompatible REPL patch already present in {repl_dir} "
                f"(expected {EXPECTED_PATCH_ID!r}).\n"
                f"Reset the checkout to clean upstream `d84f94d` (e.g., `git -C {repl_dir} checkout -- .`) "
                f"before applying {patch_file.name}.\n{chk.stderr}",
                file=sys.stderr,
            )
        else:
            print(
                f"ERROR: Patch check failed for {repl_dir} against {patch_file.name}:\n{chk.stderr}",
                file=sys.stderr,
            )
        return 1

    subprocess.run(["git", "apply", str(patch_file)], cwd=repl_dir, check=True)
    updated_txt = main_lean.read_text(encoding="utf-8") if main_lean.is_file() else ""
    if EXPECTED_PATCH_ID not in updated_txt:
        print(
            f"ERROR: Applied {patch_file.name} to {repl_dir}, but {EXPECTED_PATCH_ID!r} was not found in {main_lean}",
            file=sys.stderr,
        )
        return 1

    print(f"Applied {patch_file.name} ({EXPECTED_PATCH_ID}) to {repl_dir}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
