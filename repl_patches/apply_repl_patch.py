#!/usr/bin/env python3
"""Apply `repl_fastpath.patch` cleanly and idempotently to a `leanprover-community/repl` checkout."""

from __future__ import annotations

import subprocess
import sys
from pathlib import Path


def main() -> int:
    repl_dir = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else Path("repl").resolve()
    patch_file = Path(__file__).resolve().parent / "repl_fastpath.patch"
    if not repl_dir.is_dir():
        print(f"ERROR: REPL directory not found: {repl_dir}", file=sys.stderr)
        return 1
    if not patch_file.is_file():
        print(f"ERROR: Patch file not found: {patch_file}", file=sys.stderr)
        return 1

    main_lean = repl_dir / "REPL" / "Main.lean"
    if main_lean.is_file():
        txt = main_lean.read_text(encoding="utf-8")
        if "getNumHeartbeats" in txt and "--capabilities" in txt:
            print(f"REPL fast-path patch already present in {repl_dir}")
            return 0

    chk = subprocess.run(
        ["git", "apply", "--check", str(patch_file)],
        cwd=repl_dir,
        capture_output=True,
        text=True,
    )
    if chk.returncode != 0:
        print(
            f"Patch check failed for {repl_dir} (server will degrade cleanly to stock repl):\n{chk.stderr}",
            file=sys.stderr,
        )
        return 1

    subprocess.run(["git", "apply", str(patch_file)], cwd=repl_dir, check=True)
    print(f"Applied {patch_file.name} to {repl_dir}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
