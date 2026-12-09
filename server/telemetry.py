"""Static workspace pin discovery, bounded request trace ring, and async JSONL sink."""

from __future__ import annotations

import asyncio
from collections import deque
import hashlib
import json
import os
from pathlib import Path
import time
from typing import Any

from loguru import logger

from .fast_json import HAS_ORJSON, dumps_bytes
from .header_parser import parse_lakefile_lean_options

SEMANTICS_VERSION = 2


def _read_git_head_sha(repo_hint: Path) -> str:
    """Resolve git HEAD SHA purely from `.git/` files without spawning a `git` subprocess."""
    cur = repo_hint if repo_hint.is_dir() else repo_hint.parent
    git_dir: Path | None = None
    for candidate in (cur, *list(cur.parents)[:4]):
        dot_git = candidate / ".git"
        if dot_git.is_dir():
            git_dir = dot_git
            break
        if dot_git.is_file():
            try:
                txt = dot_git.read_text(encoding="utf-8").strip()
                if txt.startswith("gitdir:"):
                    rel = txt.split(":", 1)[1].strip()
                    resolved = (candidate / rel).resolve()
                    if resolved.is_dir():
                        git_dir = resolved
                        break
            except OSError:
                pass

    if git_dir is None:
        return "unknown"

    head_file = git_dir / "HEAD"
    if not head_file.is_file():
        return "unknown"
    try:
        head = head_file.read_text(encoding="utf-8").strip()
    except OSError:
        return "unknown"

    if not head.startswith("ref:"):
        return head[:40] if head else "unknown"

    ref_rel = head.split(":", 1)[1].strip()
    ref_file = git_dir / ref_rel
    if ref_file.is_file():
        try:
            return ref_file.read_text(encoding="utf-8").strip()[:40]
        except OSError:
            pass

    packed = git_dir / "packed-refs"
    if packed.is_file():
        try:
            for line in packed.read_text(encoding="utf-8", errors="replace").splitlines():
                if not line or line.startswith("#") or line.startswith("^"):
                    continue
                parts = line.split()
                if len(parts) >= 2 and parts[1] == ref_rel:
                    return parts[0][:40]
        except OSError:
            pass

    return "unknown"


def _normalize_lean_version(toolchain: str) -> str:
    """Normalize `'leanprover/lean4:v4.34.0-rc1'` -> `'v4.34.0-rc1'` for `atp/harness/pins.py`."""
    tc = toolchain.strip()
    if ":" in tc:
        tc = tc.rsplit(":", 1)[1].strip()
    return tc or "unknown"


def _read_mathlib_rev(project_dir: Path, project_git_sha: str) -> str:
    manifest = project_dir / "lake-manifest.json"
    if manifest.is_file():
        try:
            data = json.loads(manifest.read_text(encoding="utf-8"))
            for pkg in data.get("packages") or []:
                if isinstance(pkg, dict) and pkg.get("name") == "mathlib":
                    rev = str(pkg.get("rev") or "").strip()
                    if rev:
                        return rev
        except (OSError, ValueError):
            pass

    if (project_dir / "Mathlib.lean").is_file() or project_dir.name.lower().startswith("mathlib"):
        return project_git_sha
    return "unknown"


def resolve_static_health_pins(
    *,
    project_dir: Path,
    repl_path: Path,
    configured_lean_version: str,
    workspace_fingerprint: str,
    launch_spec: Any | None,
    server_version: str,
    default_options: dict[str, Any] | None = None,
    header_alias_mode: str = "mathlib-first-closure",
    profile: str = "throughput",
    cache_enabled: bool = True,
    singleflight_enabled: bool = True,
) -> dict[str, Any]:
    """Compute static toolchain, Mathlib, REPL, capability & BLAKE2b-128 `pins.fingerprint` ONCE."""
    tc_file = project_dir / "lean-toolchain"
    if tc_file.is_file():
        try:
            lean_toolchain = tc_file.read_text(encoding="utf-8").strip()
        except OSError:
            lean_toolchain = configured_lean_version
    else:
        lean_toolchain = str(
            getattr(launch_spec, "lean_toolchain", None) or configured_lean_version or "unknown"
        )

    lean_version = _normalize_lean_version(lean_toolchain)
    project_git_sha = _read_git_head_sha(project_dir)
    mathlib_rev = _read_mathlib_rev(project_dir, project_git_sha)
    repl_git_sha = _read_git_head_sha(repl_path)
    lake_opts = parse_lakefile_lean_options(project_dir)

    norm_profile = (
        "repro" if str(profile).strip().lower() in ("repro", "reproducible", "physical") else "throughput"
    )
    caps = getattr(launch_spec, "capabilities", None) if launch_spec is not None else None
    ndjson = bool(getattr(caps, "ndjson", False))
    ephemeral = bool(getattr(caps, "ephemeral", False))
    leak_env = bool(getattr(caps, "leak_env", False))
    rid_echo = bool(getattr(caps, "rid_echo", False) or getattr(caps, "rid", False))
    heartbeats = bool(getattr(caps, "heartbeats", False))
    failure_goals_native = bool(getattr(caps, "failure_goals", False))
    cancel_fd = bool(getattr(caps, "cancel_fd", False))
    native_tactics = bool(getattr(caps, "native_tactics", False) and norm_profile != "repro")
    native_tactics_sha = (
        str(getattr(caps, "native_tactics_sha", "") or "") if native_tactics else ""
    )
    zygote = bool(getattr(caps, "zygote_available", False))
    native_snaps = bool(getattr(caps, "native_header_snapshots", False))
    tmpfs_active = bool(getattr(launch_spec, "tmpfs_active", False))
    protocol = str(getattr(launch_spec, "protocol", "pretty_double_newline"))

    cap_tags = [
        name
        for name, enabled in (
            ("ndjson", ndjson),
            ("ephemeral", ephemeral),
            ("leak_env", leak_env),
            ("rid_echo", rid_echo),
            ("heartbeats", heartbeats),
            ("failure_goals", failure_goals_native),
            ("cancel_fd", cancel_fd),
            ("native_tactics", native_tactics),
            ("zygote", zygote),
        )
        if enabled
    ]
    repl_mode = "+".join(cap_tags) if cap_tags else "stock"
    repl_version = f"{repl_git_sha[:12]} ({repl_mode})" if repl_git_sha != "unknown" else repl_mode
    verifier_version = f"kimina-opt-{server_version}"

    pins_core: dict[str, Any] = {
        "semantics_version": SEMANTICS_VERSION,
        "server": {
            "name": "leanpool",
            "version": server_version,
            "verifier_version": verifier_version,
            "api": ["kimina-v2", "kimina-v1-verify"],
        },
        "lean": {
            "version": lean_version,
            "toolchain": lean_toolchain,
        },
        "project": {
            "name": project_dir.name or "workspace",
            "kind": "mathlib" if (project_dir / "Mathlib.lean").is_file() else "lake-project",
            "git_sha": project_git_sha,
            "mathlib_rev": mathlib_rev,
            "workspace_fingerprint": workspace_fingerprint,
            "lake_lean_options": lake_opts,
        },
        "repl": {
            "kind": "patched-repl" if cap_tags else "stock-repl",
            "git_sha": repl_git_sha,
            "protocol": protocol,
            "native_tactics_sha": native_tactics_sha,
        },
        "defaults": {
            "profile": norm_profile,
            "options": dict(default_options or {}),
            "import_policy": "exact",
            "header_alias": header_alias_mode,
            "strict_imports": True,
        },
    }
    fp_hash = hashlib.blake2b(
        json.dumps(pins_core, sort_keys=True).encode("utf-8"), digest_size=16
    ).hexdigest()
    fingerprint = f"b2b128:{fp_hash}"
    pins_obj = {"fingerprint": fingerprint, **pins_core}

    capabilities_obj = {
        "ndjson": ndjson,
        "ephemeral": ephemeral,
        "leak_env": leak_env,
        "rid_echo": rid_echo,
        "heartbeats": heartbeats,
        "failure_goals": True,
        "failure_goals_native": failure_goals_native,
        "cancel_fd": cancel_fd,
        "native_tactics": native_tactics,
        "zygote_available": zygote,
        "native_header_snapshots": native_snaps,
        "tmpfs_active": tmpfs_active,
        "orjson": HAS_ORJSON,
        "cache_enabled": cache_enabled,
        "singleflight_enabled": singleflight_enabled,
        "per_request_options": True,
        "group_cancel": True,
        "elastic_pool": True,
        "import_policy": ["exact", "promote_mathlib"],
        "infotree": ["full", "tactics", "original", "substantive", "failure_goals"],
    }

    return {
        "schema": "leanpool.health/1",
        "verifier_version": verifier_version,
        "server_version": server_version,
        "lean_version": lean_version,
        "lean_toolchain": lean_toolchain,
        "mathlib_rev": mathlib_rev,
        "project_dir": str(project_dir),
        "project_git_sha": project_git_sha,
        "repl_bin": str(repl_path),
        "repl_version": repl_version,
        "workspace_fingerprint": workspace_fingerprint,
        "fingerprint": fingerprint,
        "profile": norm_profile,
        "cache_enabled": cache_enabled,
        "singleflight_enabled": singleflight_enabled,
        "lake_lean_options": lake_opts,
        "protocol": protocol,
        "pins": pins_obj,
        "capabilities": capabilities_obj,
    }


class RequestTraceRing:
    """Always-on bounded in-memory request trace ring (~16k entries, zero user source code)."""

    def __init__(self, maxlen: int = 16384) -> None:
        self._ring: deque[dict[str, Any]] = deque(maxlen=maxlen)

    def append(self, entry: dict[str, Any]) -> None:
        self._ring.append(entry)

    def query(
        self,
        *,
        limit: int = 50,
        slow_ms: float | None = None,
        errors_only: bool = False,
    ) -> list[dict[str, Any]]:
        out: list[dict[str, Any]] = []
        for rec in reversed(self._ring):
            if errors_only and rec.get("errors", 0) == 0:
                continue
            if slow_ms is not None and float(rec.get("wall_ms", 0.0)) < slow_ms:
                continue
            out.append(rec)
            if len(out) >= max(1, min(limit, 500)):
                break
        return out

    def __len__(self) -> int:
        return len(self._ring)


class AsyncJsonlTelemetrySink:
    """Zero-hot-path-blocking async JSONL request telemetry sink (`LEAN_SERVER_TELEMETRY_LOG`)."""

    def __init__(self, log_path: str | Path, *, max_queue: int = 16384) -> None:
        self.path = Path(log_path)
        self.max_queue = max_queue
        self._queue: deque[bytes] = deque()
        self._wake = asyncio.Event()
        self._closed = False
        self._task: asyncio.Task[None] | None = None
        self.enqueued_total: int = 0
        self.flushed_total: int = 0
        self.dropped_total: int = 0

    def start(self) -> None:
        self.path.parent.mkdir(parents=True, exist_ok=True)
        if self._task is None:
            self._task = asyncio.create_task(self._flush_loop())

    def enqueue_event(self, event: dict[str, Any]) -> None:
        if self._closed:
            return
        if len(self._queue) >= self.max_queue:
            self.dropped_total += 1
            return
        try:
            line = dumps_bytes(event) + b"\n"
        except Exception:
            return
        self._queue.append(line)
        self.enqueued_total += 1
        self._wake.set()

    def _append_bytes(self, payload: bytes) -> None:
        fd = os.open(str(self.path), os.O_WRONLY | os.O_CREAT | os.O_APPEND, 0o644)
        try:
            os.write(fd, payload)
        finally:
            os.close(fd)

    async def _flush_once(self) -> None:
        if not self._queue:
            return
        chunks: list[bytes] = []
        while self._queue and len(chunks) < 512:
            chunks.append(self._queue.popleft())
        if not chunks:
            return
        payload = b"".join(chunks)
        loop = asyncio.get_running_loop()
        try:
            await loop.run_in_executor(None, self._append_bytes, payload)
            self.flushed_total += len(chunks)
        except Exception as exc:
            logger.warning("Async telemetry flush failed ({}): {}", self.path, exc)

    async def _flush_loop(self) -> None:
        try:
            while not self._closed:
                await self._wake.wait()
                self._wake.clear()
                await asyncio.sleep(0.025)
                while self._queue:
                    await self._flush_once()
        except asyncio.CancelledError:
            pass

    async def aclose(self) -> None:
        self._closed = True
        self._wake.set()
        if self._task is not None:
            self._task.cancel()
            try:
                await self._task
            except asyncio.CancelledError:
                pass
            self._task = None
        while self._queue:
            await self._flush_once()

    def stats(self) -> dict[str, Any]:
        return {
            "enabled": True,
            "path": str(self.path),
            "enqueued": self.enqueued_total,
            "flushed": self.flushed_total,
            "dropped": self.dropped_total,
            "queue_len": len(self._queue),
        }


def build_batch_trace_event(
    *,
    endpoint: str,
    results: list[dict[str, Any]],
    cache_status: str,
    wall_ms: float,
    lean_exec_ms: float,
    timeout_s: float,
    infotree: Any | None,
    bypass_cache: bool,
    import_policy: str,
    lean_version: str,
    fingerprint: str,
) -> dict[str, Any]:
    err_cnt = 0
    sorry_cnt = 0
    promoted_cnt = 0
    for item in results:
        if item.get("header_promoted"):
            promoted_cnt += 1
        if item.get("error") is not None:
            err_cnt += 1
        elif "_trace_has_err" in item:
            if item.get("_trace_has_err"):
                err_cnt += 1
            sorry_cnt += int(item.get("_trace_sorries") or 0)
            continue
        resp = item.get("response")
        if isinstance(resp, dict):
            if "message" in resp and "env" not in resp:
                err_cnt += 1
            sorries = resp.get("sorries")
            if isinstance(sorries, list):
                sorry_cnt += len(sorries)
            for m in resp.get("messages") or []:
                if isinstance(m, dict) and m.get("severity") == "error":
                    err_cnt += 1
                    break

    return {
        "ts": round(time.time(), 4),
        "endpoint": endpoint,
        "batch_size": len(results),
        "wall_ms": round(wall_ms, 3),
        "lean_exec_ms": round(lean_exec_ms, 3),
        "cache_status": cache_status,
        "bypass_cache": bypass_cache,
        "import_policy": import_policy,
        "promoted": promoted_cnt,
        "timeout_s": timeout_s,
        "infotree": (
            getattr(infotree, "value", str(infotree)) if infotree is not None else None
        ),
        "errors": err_cnt,
        "sorries": sorry_cnt,
        "lean_version": lean_version,
        "fingerprint": fingerprint,
    }
