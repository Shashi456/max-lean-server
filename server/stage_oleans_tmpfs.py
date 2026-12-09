#!/usr/bin/env python3
"""Lean 4 `.olean*`/`.ir*` page-cache warmer and optional read-only `tmpfs` stager."""

from __future__ import annotations

import argparse
import concurrent.futures
import json
import os
import shutil
import subprocess
import sys
import time
from pathlib import Path
from typing import Any

from lean_env import (
    compute_workspace_fingerprint,
    read_lean_toolchain,
    resolve_lake_env_once,
)

# Lean's IR loader resolves .ir/.ir.sig relative to the selected .olean path.
ARTIFACT_SUFFIXES = (".olean.server", ".olean.private", ".olean", ".ilean", ".ir.sig", ".ir")


def is_lean_artifact(filename: str) -> bool:
    return any(filename.endswith(suf) for suf in ARTIFACT_SUFFIXES)


def collect_artifact_files(roots: list[str]) -> list[tuple[str, str, int]]:
    """Return [(root_real, rel_path, size_bytes), ...] across unique LEAN_PATH roots."""
    items: list[tuple[str, str, int]] = []
    seen_roots: set[str] = set()
    for raw in roots:
        if not raw or not os.path.isdir(raw):
            continue
        real = os.path.realpath(raw)
        if real in seen_roots:
            continue
        seen_roots.add(real)
        for dirpath, _, filenames in os.walk(real):
            for fn in filenames:
                if not is_lean_artifact(fn):
                    continue
                fp = os.path.join(dirpath, fn)
                try:
                    sz = os.path.getsize(fp)
                except OSError:
                    continue
                rel = os.path.relpath(fp, real)
                items.append((real, rel, sz))
    return items


def _warm_one(path: str) -> int:
    total = 0
    try:
        fd = os.open(path, os.O_RDONLY)
        try:
            if hasattr(os, "posix_fadvise") and hasattr(os, "POSIX_FADV_WILLNEED"):
                try:
                    os.posix_fadvise(fd, 0, 0, os.POSIX_FADV_WILLNEED)
                except OSError:
                    pass
            while True:
                buf = os.read(fd, 1024 * 1024)
                if not buf:
                    break
                total += len(buf)
        finally:
            os.close(fd)
    except OSError:
        pass
    return total


def warm_page_cache(roots: list[str], workers: int = 16) -> dict[str, Any]:
    t0 = time.perf_counter()
    items = collect_artifact_files(roots)
    paths = [os.path.join(r, rel) for r, rel, _ in items]
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
        bytes_read = sum(ex.map(_warm_one, paths))
    dt = time.perf_counter() - t0
    return {
        "mode": "warm",
        "files_warmed": len(paths),
        "mb_read": round(bytes_read / (1024 * 1024), 1),
        "elapsed_s": round(dt, 2),
        "throughput_mb_s": round((bytes_read / (1024 * 1024)) / max(dt, 1e-6), 1),
    }


def _copy_one(task: tuple[str, str]) -> int:
    src, dst = task
    os.makedirs(os.path.dirname(dst), exist_ok=True)
    shutil.copy2(src, dst)
    return os.path.getsize(dst)


def stage_to_tmpfs(
    project_dir: str,
    repl_bin: str,
    roots: list[str],
    tmpfs_root: str,
    *,
    workers: int = 16,
    remount_ro: bool = False,
) -> dict[str, Any]:
    t0 = time.perf_counter()
    fp = compute_workspace_fingerprint(project_dir, repl_bin)
    toolchain = read_lean_toolchain(project_dir)

    tmp_path = Path(tmpfs_root)
    tmp_path.mkdir(parents=True, exist_ok=True)

    # Check if already staged with identical fingerprint
    manifest_file = tmp_path / "manifest.json"
    if manifest_file.is_file():
        try:
            existing = json.loads(manifest_file.read_text(encoding="utf-8"))
            if existing.get("workspace_fingerprint") == fp:
                return {
                    "mode": "stage",
                    "status": "already_staged_matching_fingerprint",
                    "workspace_fingerprint": fp,
                    "tmpfs_root": str(tmp_path),
                    "manifest": existing,
                }
        except (OSError, json.JSONDecodeError):
            pass

    # Clean stale contents if remounted rw
    for child in tmp_path.iterdir():
        if child.is_dir():
            shutil.rmtree(child)
        else:
            child.unlink()

    unique_roots: list[str] = []
    for raw in roots:
        if raw and os.path.isdir(raw):
            real = os.path.realpath(raw)
            if real not in unique_roots:
                unique_roots.append(real)

    lean_path_map: dict[str, str] = {}
    root_to_dst: dict[str, str] = {}
    for idx, real in enumerate(unique_roots):
        dst_root = str((tmp_path / f"root_{idx}").resolve())
        os.makedirs(dst_root, exist_ok=True)
        lean_path_map[real] = dst_root
        root_to_dst[real] = dst_root

    items = collect_artifact_files(unique_roots)
    copy_tasks = [
        (os.path.join(r, rel), os.path.join(root_to_dst[r], rel))
        for r, rel, _ in items
    ]

    # Pre-create parent directories cleanly to avoid race conditions in workers
    parent_dirs = {os.path.dirname(dst) for _, dst in copy_tasks}
    for d in parent_dirs:
        os.makedirs(d, exist_ok=True)

    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
        bytes_copied = sum(ex.map(_copy_one, copy_tasks))

    manifest = {
        "lean_toolchain": toolchain,
        "workspace_fingerprint": fp,
        "project_dir": os.path.realpath(project_dir),
        "includes_ir_siblings": True,
        "file_count": len(copy_tasks),
        "total_mb": round(bytes_copied / (1024 * 1024), 1),
        "lean_path_map": lean_path_map,
    }
    manifest_file.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")

    if remount_ro:
        subprocess.run(["mount", "-o", "remount,ro", str(tmp_path)], check=True)

    dt = time.perf_counter() - t0
    return {
        "mode": "stage",
        "status": "staged",
        "remounted_ro": remount_ro,
        "files_copied": len(copy_tasks),
        "mb_copied": round(bytes_copied / (1024 * 1024), 1),
        "elapsed_s": round(dt, 2),
        "workspace_fingerprint": fp,
        "tmpfs_root": str(tmp_path),
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Portable Lean 4 .olean page-cache warmer & tmpfs stager")
    ap.add_argument("--project-dir", required=True)
    ap.add_argument("--repl-bin", required=True)
    ap.add_argument("--mode", choices=("warm", "stage", "check"), default="warm")
    ap.add_argument("--tmpfs-root", default="/mnt/lean_oleans")
    ap.add_argument("--workers", type=int, default=16)
    ap.add_argument("--remount-ro", action="store_true")
    args = ap.parse_args()

    if args.mode == "check":
        fp = compute_workspace_fingerprint(args.project_dir, args.repl_bin)
        mf = Path(args.tmpfs_root) / "manifest.json"
        if mf.is_file():
            try:
                data = json.loads(mf.read_text(encoding="utf-8"))
                if data.get("workspace_fingerprint") == fp and data.get("includes_ir_siblings") is True:
                    print(json.dumps({"mode": "check", "status": "hit", "workspace_fingerprint": fp}))
                    return 0
            except (OSError, json.JSONDecodeError):
                pass
        print(json.dumps({"mode": "check", "status": "miss", "workspace_fingerprint": fp}))
        return 1

    env = resolve_lake_env_once(args.project_dir)
    roots = [p for p in env.get("LEAN_PATH", "").split(":") if p]
    if args.mode == "warm":
        res = warm_page_cache(roots, workers=args.workers)
    else:
        res = stage_to_tmpfs(
            args.project_dir,
            args.repl_bin,
            roots,
            args.tmpfs_root,
            workers=args.workers,
            remount_ro=args.remount_ro,
        )
    print(json.dumps(res, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
