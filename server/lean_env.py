"""Lean 4 / REPL runtime launch, capability probing, and Linux OS helpers."""

from __future__ import annotations

import asyncio
import hashlib
import json
import os
import re
import select
import shutil
import socket
import struct
import subprocess
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

DEFAULT_STREAM_READER_LIMIT = 16 * 1024 * 1024
MAX_STREAM_READER_LIMIT = 64 * 1024 * 1024

REPRO_PROFILES = frozenset({"repro", "reproducible", "physical"})

ALLOWED_BASE_ENV_KEYS = (
    "PATH",
    "HOME",
    "USER",
    "LANG",
    "LC_ALL",
    "TMPDIR",
    "ELAN_HOME",
    "LEAN_PATH",
    "LEAN_SRC_PATH",
    "LEAN_SYSROOT",
    "LEAN_GITHASH",
    "LD_LIBRARY_PATH",
    "DYLD_LIBRARY_PATH",
    "LEAN_NUM_THREADS",
    "LEAN_IMPORT_WORKERS",
)


def is_repro_profile(profile: str | None = None) -> bool:
    raw = os.environ.get("LEAN_SERVER_PROFILE", "throughput") if profile is None else profile
    return raw.strip().lower() in REPRO_PROFILES


@dataclass(frozen=True, slots=True)
class ReplCapabilities:
    ndjson: bool = False
    ephemeral: bool = False
    leak_env: bool = False
    rid: bool = False
    heartbeats: bool = False
    failure_goals: bool = False
    cancel_fd: bool = False
    load_dynlib: bool = False
    fast_sorry_scan: bool = False
    native_tactics: bool = False
    native_tactics_sha: str | None = None
    native_header_snapshots: bool = False
    zygote_available: bool = False
    zygote_socket: str | None = None
    bwrap_available: bool = False

    @property
    def rid_echo(self) -> bool:
        return self.rid

    @property
    def infotree_failure_goals(self) -> bool:
        return self.failure_goals


@dataclass(frozen=True, slots=True)
class CpuTopologyPlan:
    orchestrator_cpu: int
    housekeeping_cpu: int | None
    physical_worker_cpus: tuple[int, ...]
    smt_worker_cpus: tuple[int, ...]
    ccd_count: int

    @property
    def cpu_pool_order(self) -> tuple[int, ...]:
        return self.physical_worker_cpus + self.smt_worker_cpus


@dataclass(frozen=True, slots=True)
class ReplLaunchSpec:
    project_dir: str
    repl_bin: str
    lean_toolchain: str
    lean_sysroot: str
    workspace_fingerprint: str
    args: tuple[str, ...]
    env: dict[str, str]
    protocol: str
    capabilities: ReplCapabilities
    topology: CpuTopologyPlan
    tmpfs_active: bool = False
    stream_limit: int = DEFAULT_STREAM_READER_LIMIT
    extra: dict[str, Any] = field(default_factory=dict)

    def to_dict(self) -> dict[str, Any]:
        return {
            "project_dir": self.project_dir,
            "repl_bin": self.repl_bin,
            "lean_toolchain": self.lean_toolchain,
            "lean_sysroot": self.lean_sysroot,
            "workspace_fingerprint": self.workspace_fingerprint,
            "args": list(self.args),
            "protocol": self.protocol,
            "capabilities": {
                "ndjson": self.capabilities.ndjson,
                "ephemeral": self.capabilities.ephemeral,
                "leak_env": self.capabilities.leak_env,
                "rid": self.capabilities.rid,
                "heartbeats": self.capabilities.heartbeats,
                "failure_goals": self.capabilities.failure_goals,
                "cancel_fd": self.capabilities.cancel_fd,
                "load_dynlib": self.capabilities.load_dynlib,
                "fast_sorry_scan": self.capabilities.fast_sorry_scan,
                "native_tactics": self.capabilities.native_tactics,
                "native_tactics_sha": self.capabilities.native_tactics_sha,
                "native_header_snapshots": self.capabilities.native_header_snapshots,
                "zygote_available": self.capabilities.zygote_available,
                "zygote_socket": self.capabilities.zygote_socket,
                "bwrap_available": self.capabilities.bwrap_available,
            },
            "topology": {
                "orchestrator_cpu": self.topology.orchestrator_cpu,
                "housekeeping_cpu": self.topology.housekeeping_cpu,
                "physical_worker_cpus": list(self.topology.physical_worker_cpus),
                "smt_worker_cpus": list(self.topology.smt_worker_cpus),
                "ccd_count": self.topology.ccd_count,
            },
            "tmpfs_active": self.tmpfs_active,
            "stream_limit": self.stream_limit,
        }


def read_lean_toolchain(project_dir: str) -> str:
    tc_path = Path(project_dir) / "lean-toolchain"
    if tc_path.is_file():
        return tc_path.read_text(encoding="utf-8").strip()
    return os.environ.get("LEAN_SERVER_LEAN_VERSION", "unknown")


def read_manifest_mathlib_rev(project_dir: str) -> str | None:
    manifest = Path(project_dir) / "lake-manifest.json"
    if not manifest.is_file():
        return None
    try:
        data = json.loads(manifest.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        return None
    for pkg in data.get("packages") or []:
        if isinstance(pkg, dict) and pkg.get("name") == "mathlib" and isinstance(pkg.get("rev"), str):
            return pkg["rev"]
    return None


def compute_workspace_fingerprint(project_dir: str, repl_bin: str) -> str:
    """Deterministic fingerprint of toolchain, manifest, lakefile, repl binary, and build artifacts."""
    h = hashlib.blake2b(digest_size=12)
    h.update(read_lean_toolchain(project_dir).encode("utf-8"))
    for rel in ("lake-manifest.json", "lakefile.lean", "lakefile.toml"):
        p = Path(project_dir) / rel
        if p.is_file():
            h.update(rel.encode("utf-8"))
            h.update(p.read_bytes())
    real_repl = os.path.realpath(repl_bin) if os.path.exists(repl_bin) else repl_bin
    h.update(real_repl.encode("utf-8"))
    try:
        st = os.stat(real_repl)
        h.update(f"{st.st_size}:{int(st.st_mtime)}".encode("utf-8"))
    except OSError:
        pass
    build_lib = Path(project_dir) / ".lake" / "build" / "lib"
    if build_lib.is_dir():
        art_count = 0
        art_bytes = 0
        art_max_mtime = 0
        for root, _, files in os.walk(build_lib):
            for fn in files:
                if ".olean" in fn or fn.endswith((".ir", ".ir.sig")):
                    try:
                        st = os.stat(os.path.join(root, fn))
                        art_count += 1
                        art_bytes += st.st_size
                        if int(st.st_mtime) > art_max_mtime:
                            art_max_mtime = int(st.st_mtime)
                    except OSError:
                        pass
        h.update(f"build:{art_count}:{art_bytes}:{art_max_mtime}".encode("utf-8"))
    return h.hexdigest()


def parse_cpu_list(spec: str) -> list[int]:
    """Parse Linux sysfs cpu-list strings like '0-7,48-55' -> [0..7, 48..55]."""
    out: list[int] = []
    for part in spec.strip().split(","):
        part = part.strip()
        if not part:
            continue
        if "-" in part:
            lo_s, hi_s = part.split("-", 1)
            out.extend(range(int(lo_s), int(hi_s) + 1))
        else:
            out.append(int(part))
    return sorted(set(out))


def discover_cpu_topology(
    sysfs_cpu_root: str = "/sys/devices/system/cpu",
    allowed_cpus: set[int] | None = None,
    fallback_cpu_count: int | None = None,
) -> CpuTopologyPlan:
    """Discover physical cores, SMT siblings, and L3 CCD groups, striped round-robin across CCDs."""
    root = Path(sysfs_cpu_root)
    online_cpus: list[int] = []
    online_file = root / "online"
    if online_file.is_file():
        online_cpus = parse_cpu_list(online_file.read_text(encoding="utf-8"))
    else:
        n = fallback_cpu_count or (os.cpu_count() or 1)
        online_cpus = list(range(n))

    if allowed_cpus is None and hasattr(os, "sched_getaffinity") and sysfs_cpu_root == "/sys/devices/system/cpu":
        try:
            allowed_cpus = set(os.sched_getaffinity(0))
        except OSError:
            allowed_cpus = None

    if allowed_cpus is not None:
        filtered = [c for c in online_cpus if c in allowed_cpus]
        online_cpus = filtered if filtered else sorted(allowed_cpus)

    if not online_cpus:
        online_cpus = [0]

    online_set = set(online_cpus)
    core_groups: dict[tuple[int, ...], list[int]] = {}
    cpu_to_l3: dict[int, tuple[int, ...]] = {}

    for cpu in online_cpus:
        topo_dir = root / f"cpu{cpu}" / "topology"
        tsib_file = topo_dir / "thread_siblings_list"
        if tsib_file.is_file():
            sibs = tuple(c for c in parse_cpu_list(tsib_file.read_text(encoding="utf-8")) if c in online_set)
            if not sibs:
                sibs = (cpu,)
        else:
            sibs = (cpu,)
        core_groups[sibs] = list(sibs)

        l3_file = root / f"cpu{cpu}" / "cache" / "index3" / "shared_cpu_list"
        if l3_file.is_file():
            l3_key = tuple(parse_cpu_list(l3_file.read_text(encoding="utf-8")))
        else:
            l3_key = (0,)
        cpu_to_l3[cpu] = l3_key

    phys_cores = sorted(core_groups.values(), key=lambda g: g[0])
    orch_core = phys_cores[0]
    orchestrator_cpu = orch_core[0]
    housekeeping_cpu = orch_core[1] if len(orch_core) > 1 else None

    worker_cores = phys_cores[1:]
    if not worker_cores:
        return CpuTopologyPlan(
            orchestrator_cpu=orchestrator_cpu,
            housekeeping_cpu=housekeeping_cpu,
            physical_worker_cpus=(orchestrator_cpu,),
            smt_worker_cpus=(housekeeping_cpu,) if housekeeping_cpu is not None else (),
            ccd_count=1,
        )

    ccd_buckets: dict[tuple[int, ...], list[list[int]]] = {}
    for core in worker_cores:
        l3_key = cpu_to_l3.get(core[0], (0,))
        ccd_buckets.setdefault(l3_key, []).append(core)
    ordered_ccds = [
        sorted(cores, key=lambda c: c[0])
        for _, cores in sorted(ccd_buckets.items(), key=lambda kv: kv[0])
    ]

    striped_cores: list[list[int]] = []
    max_len = max(len(b) for b in ordered_ccds)
    for idx in range(max_len):
        for bucket in ordered_ccds:
            if idx < len(bucket):
                striped_cores.append(bucket[idx])

    physical_worker_cpus = tuple(core[0] for core in striped_cores)
    smt_worker_cpus = tuple(smt_cpu for core in striped_cores for smt_cpu in core[1:])

    return CpuTopologyPlan(
        orchestrator_cpu=orchestrator_cpu,
        housekeeping_cpu=housekeeping_cpu,
        physical_worker_cpus=physical_worker_cpus,
        smt_worker_cpus=smt_worker_cpus,
        ccd_count=len(ordered_ccds),
    )


def set_process_tree_affinity(pid: int, cpus: set[int]) -> int:
    """Pin all threads in `/proc/<pid>/task/*`."""
    if not hasattr(os, "sched_setaffinity"):
        return 0
    pinned = 0
    task_dir = Path(f"/proc/{pid}/task")
    if task_dir.is_dir():
        for entry in task_dir.iterdir():
            if entry.name.isdigit():
                try:
                    os.sched_setaffinity(int(entry.name), cpus)
                    pinned += 1
                except OSError:
                    pass
    if pinned == 0:
        try:
            os.sched_setaffinity(pid, cpus)
            pinned = 1
        except OSError:
            pass
    return pinned


def resolve_lean_sysroot(project_dir: str, env: dict[str, str]) -> str:
    """Resolve LEAN_SYSROOT once via `lean --print-prefix`."""
    existing = env.get("LEAN_SYSROOT")
    if existing and os.path.isdir(existing):
        return os.path.realpath(existing)
    try:
        proc = subprocess.run(
            ["lean", "--print-prefix"],
            cwd=project_dir,
            env=env,
            capture_output=True,
            text=True,
            timeout=10,
            check=True,
        )
        prefix = proc.stdout.strip()
        if prefix and os.path.isdir(prefix):
            return os.path.realpath(prefix)
    except (OSError, subprocess.SubprocessError):
        pass
    return ""


def resolve_lake_env_once(project_dir: str, *, allowlist_only: bool = True) -> dict[str, str]:
    """Invoke `lake env` once with NUL-delimited parsing, resolve `LEAN_SYSROOT`, and canonicalize paths."""
    raw_env: dict[str, str] = {}
    try:
        proc0 = subprocess.run(
            ["lake", "env", "env", "-0"],
            cwd=project_dir,
            capture_output=True,
            timeout=30,
            check=True,
        )
        for item in proc0.stdout.split(b"\0"):
            if b"=" in item:
                kb, vb = item.split(b"=", 1)
                raw_env[kb.decode("utf-8", errors="surrogateescape")] = vb.decode("utf-8", errors="surrogateescape")
    except (OSError, subprocess.SubprocessError):
        proc = subprocess.run(
            ["lake", "env", "printenv"],
            cwd=project_dir,
            capture_output=True,
            text=True,
            timeout=30,
            check=True,
        )
        for line in proc.stdout.splitlines():
            if "=" in line:
                k, v = line.split("=", 1)
                raw_env[k] = v

    if allowlist_only:
        env = {
            k: v
            for k, v in raw_env.items()
            if k in ALLOWED_BASE_ENV_KEYS or k.startswith("MIMALLOC_")
        }
    else:
        env = raw_env

    if "LEAN_PATH" in env:
        parts: list[str] = []
        seen: set[str] = set()
        for entry in env["LEAN_PATH"].split(":"):
            if not entry:
                continue
            resolved = entry if os.path.isabs(entry) else os.path.join(project_dir, entry)
            canon = os.path.realpath(resolved) if os.path.exists(resolved) else resolved
            if canon not in seen:
                seen.add(canon)
                parts.append(canon)
        env["LEAN_PATH"] = ":".join(parts)

    sysroot = resolve_lean_sysroot(project_dir, env)
    if sysroot:
        env["LEAN_SYSROOT"] = sysroot
        tc_bin = os.path.join(sysroot, "bin")
        if os.path.isdir(tc_bin):
            old_path = env.get("PATH", "")
            path_parts = [p for p in old_path.split(":") if p and p != tc_bin]
            env["PATH"] = ":".join([tc_bin] + path_parts)
    return env


def apply_tmpfs_olean_mirror(
    env: dict[str, str],
    tmpfs_root: str | None,
    expected_fingerprint: str,
) -> tuple[dict[str, str], bool]:
    """Rewrite LEAN_PATH to complete tmpfs mirror only if manifest fingerprint matches."""
    if not tmpfs_root:
        return env, False
    manifest_path = Path(tmpfs_root) / "manifest.json"
    if not manifest_path.is_file():
        return env, False
    try:
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        return env, False
    if manifest.get("workspace_fingerprint") != expected_fingerprint:
        return env, False
    if not manifest.get("includes_ir_siblings", False):
        return env, False
    path_map: dict[str, str] = manifest.get("lean_path_map", {})
    if not path_map or "LEAN_PATH" not in env:
        return env, False

    new_parts: list[str] = []
    rewrote_any = False
    for entry in env["LEAN_PATH"].split(":"):
        canon = os.path.realpath(entry) if os.path.exists(entry) else entry
        mapped = path_map.get(canon)
        if mapped and os.path.isdir(mapped):
            new_parts.append(mapped)
            rewrote_any = True
        else:
            new_parts.append(canon)

    if not rewrote_any:
        return env, False
    updated = dict(env)
    updated["LEAN_PATH"] = ":".join(new_parts)
    return updated, True


def resolve_dynlib_paths(
    raw_spec: str,
    project_dir: str,
    *,
    expected_githash: str | None = None,
) -> tuple[list[str], bool]:
    """Resolve and deduplicate colon-separated dynlib paths relative to project_dir.

    Validates optional `<lib>.meta.json` sidecar against `expected_githash` and workspace `mathlib` rev.
    Returns `(canonical_paths, all_valid)`.
    """
    entries = [p.strip() for p in raw_spec.split(":") if p.strip()]
    if not entries:
        return [], True
    mathlib_rev = read_manifest_mathlib_rev(project_dir)
    out: list[str] = []
    seen: set[str] = set()
    all_valid = True
    for raw in entries:
        joined = raw if os.path.isabs(raw) else os.path.join(project_dir, raw)
        if not os.path.isfile(joined):
            all_valid = False
            continue
        canon = os.path.realpath(joined)
        if canon in seen:
            continue
        meta_path = Path(canon + ".meta.json")
        if meta_path.is_file():
            try:
                meta = json.loads(meta_path.read_text(encoding="utf-8"))
                if expected_githash and meta.get("lean_githash") and meta["lean_githash"] != expected_githash:
                    all_valid = False
                    continue
                if mathlib_rev and meta.get("mathlib_rev") and meta["mathlib_rev"] != mathlib_rev:
                    all_valid = False
                    continue
            except (OSError, json.JSONDecodeError):
                all_valid = False
                continue
        seen.add(canon)
        out.append(canon)
    return out, all_valid and bool(out)


def _readline_with_deadline(stream: Any, deadline: float) -> str | None:
    fd = stream.fileno()
    rem = deadline - time.monotonic()
    if rem <= 0:
        return None
    ready, _, _ = select.select([fd], [], [], rem)
    if not ready:
        return None
    line = stream.readline()
    return line if line else None


def _probe_ndjson_live(
    repl_bin: str,
    env: dict[str, str],
    project_dir: str,
    *,
    dynlib_paths: list[str] | None = None,
    expect_ephemeral: bool = False,
    expect_rid: bool = False,
    expect_heartbeats: bool = False,
    expect_failure_goals: bool = False,
    expect_stats: bool = False,
    expect_cancel_fd: bool = False,
) -> tuple[bool, bool, bool, bool, bool, bool, bool]:
    """Live incremental NDJSON behavioral probe.

    Returns `(ndjson_ok, eph_ok, rid_ok, hb_ok, fg_ok, cancel_fd_ok, dynlib_stderr_ok)`.
    """
    probe_env = dict(env)
    probe_env.pop("LEAN_REPL_CANCEL_FD", None)
    probe_env.pop("LEAN_SERVER_PRECOMPILED_SO", None)

    cmd = [repl_bin, "--ndjson"]
    for p in dynlib_paths or []:
        cmd.extend(["--load-dynlib", p])

    c_r: int | None = None
    c_w: int | None = None
    pass_fds: tuple[int, ...] = ()
    if expect_cancel_fd:
        try:
            c_r, c_w = os.pipe()
            os.set_inheritable(c_r, True)
            probe_env["LEAN_REPL_CANCEL_FD"] = str(c_r)
            pass_fds = (c_r,)
        except OSError:
            c_r = c_w = None

    proc: subprocess.Popen[str] | None = None
    try:
        proc = subprocess.Popen(
            cmd,
            cwd=project_dir,
            env=probe_env,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            bufsize=1,
            pass_fds=pass_fds,
        )
    except (OSError, subprocess.SubprocessError):
        if c_r is not None:
            os.close(c_r)
        if c_w is not None:
            os.close(c_w)
        return False, False, False, False, False, False, False
    finally:
        if c_r is not None:
            try:
                os.close(c_r)
            except OSError:
                pass

    deadline = time.monotonic() + 10.0

    def exchange(obj: dict[str, Any]) -> dict[str, Any] | None:
        assert proc is not None and proc.stdin is not None and proc.stdout is not None
        try:
            proc.stdin.write(json.dumps(obj) + "\n")
            proc.stdin.flush()
        except OSError:
            return None
        ln = _readline_with_deadline(proc.stdout, deadline)
        if not ln:
            return None
        try:
            parsed = json.loads(ln)
            return parsed if isinstance(parsed, dict) else None
        except json.JSONDecodeError:
            return None

    try:
        f1: dict[str, Any] = {"cmd": "def _probe1 : Nat := 1"}
        f2: dict[str, Any] = {"cmd": "def _probe2 : Nat := 2", "env": 0}
        if expect_ephemeral:
            f2["ephemeral"] = True
        if expect_rid:
            f1["rid"] = "probe-1"
            f2["rid"] = "probe-2"
        if expect_failure_goals:
            f2["infotree"] = "failure_goals"

        r1 = exchange(f1)
        if r1 is None or type(r1.get("env")) is not int:
            return False, False, False, False, False, False, False
        r2 = exchange(f2)
        if r2 is None or type(r2.get("env")) is not int:
            return False, False, False, False, False, False, False

        eph_ok = expect_ephemeral and r1["env"] == 0 and r2["env"] == 0
        if eph_ok and expect_stats:
            rs = exchange({"stats": True, **({"rid": "probe-st"} if expect_rid else {})})
            if rs is not None and type(rs.get("cmdStatesSize")) is int and rs["cmdStatesSize"] != 1:
                eph_ok = False

        rid_ok = expect_rid and r1.get("rid") == "probe-1" and r2.get("rid") == "probe-2"
        hb_ok = (
            expect_heartbeats
            and type(r1.get("heartbeats")) is int
            and type(r2.get("heartbeats")) is int
        )

        fg_ok = expect_failure_goals and r2.get("infotree") == []
        if fg_ok:
            f3: dict[str, Any] = {
                "cmd": "example : False := by trivial",
                "env": 0,
                "infotree": "failure_goals",
            }
            if eph_ok:
                f3["ephemeral"] = True
            if expect_rid:
                f3["rid"] = "probe-fg"
            r3 = exchange(f3)
            fg_ok = False
            if r3 is not None:
                it = r3.get("infotree")
                if isinstance(it, list) and len(it) == 1 and isinstance(it[0], dict):
                    nd = it[0].get("node")
                    if isinstance(nd, dict) and isinstance(nd.get("goalsBefore"), list) and len(nd["goalsBefore"]) >= 1:
                        fg_ok = True

        if proc.stdin:
            proc.stdin.close()
        if c_w is not None:
            try:
                os.close(c_w)
            except OSError:
                pass
            c_w = None
        try:
            proc.wait(timeout=3.0)
        except subprocess.TimeoutExpired:
            proc.kill()
            proc.wait(timeout=2.0)
        stderr_txt = proc.stderr.read() if proc.stderr else ""
        cancel_fd_ok = expect_cancel_fd and ("warning: cancel fd" not in stderr_txt)
        dynlib_stderr_ok = "warning: could not load" not in stderr_txt
        return True, eph_ok, rid_ok, hb_ok, fg_ok, cancel_fd_ok, dynlib_stderr_ok
    finally:
        if c_w is not None:
            try:
                os.close(c_w)
            except OSError:
                pass
        if proc is not None and proc.poll() is None:
            try:
                proc.kill()
                proc.wait(timeout=2.0)
            except OSError:
                pass


def compute_dynlib_fingerprint(paths: list[str]) -> str | None:
    """Compute a deterministic BLAKE2b digest over existing precompiled tactic `.so` files."""
    existing = [os.path.realpath(p) for p in paths if p and os.path.isfile(p)]
    if not existing:
        return None
    h = hashlib.blake2b(digest_size=12)
    for p in existing:
        h.update(os.path.basename(p).encode("utf-8"))
        try:
            with open(p, "rb") as f:
                while True:
                    chunk = f.read(1024 * 1024)
                    if not chunk:
                        break
                    h.update(chunk)
        except OSError:
            return None
    return h.hexdigest()


def probe_repl_capabilities(
    repl_bin: str,
    env: dict[str, str],
    project_dir: str,
    zygote_socket: str | None = None,
    *,
    dynlib_spec: str | None = None,
) -> ReplCapabilities:
    """Probe REPL capabilities with immediate stdin EOF and live NDJSON behavioral verification."""
    ndjson = False
    ephemeral = False
    leak_env = False
    rid = False
    heartbeats = False
    failure_goals = False
    cancel_fd = False
    load_dynlib = False
    fast_sorry_scan = False
    native_snapshots = False
    native_tactics = False
    native_tactics_sha: str | None = None

    repro_mode = is_repro_profile()
    raw_dynlibs = env.get("LEAN_SERVER_PRECOMPILED_SO", "") if dynlib_spec is None else dynlib_spec
    dynlib_paths: list[str] = []
    dynlibs_valid = False
    if raw_dynlibs and not repro_mode:
        dynlib_paths, dynlibs_valid = resolve_dynlib_paths(raw_dynlibs, project_dir)

    clean_env = dict(env)
    clean_env.pop("LEAN_REPL_CANCEL_FD", None)
    clean_env.pop("LEAN_SERVER_PRECOMPILED_SO", None)

    cap_cmd = [repl_bin, "--capabilities"]
    if dynlibs_valid and dynlib_paths:
        for p in dynlib_paths:
            cap_cmd.extend(["--load-dynlib", p])

    # 1. Explicit `--capabilities` JSON probe (immediate EOF prevents hanging stock repl)
    try:
        p = subprocess.run(
            cap_cmd,
            cwd=project_dir,
            env=clean_env,
            input="",
            capture_output=True,
            text=True,
            timeout=5,
        )
        out = (p.stdout or "").strip()
        if p.returncode == 0 and out.startswith("{"):
            caps_obj = json.loads(out)
            if isinstance(caps_obj, dict) and caps_obj.get("repl_capabilities") is True:
                adv_eph = bool(caps_obj.get("ephemeral", False))
                adv_rid = bool(caps_obj.get("rid", False) or caps_obj.get("rid_echo", False))
                adv_hb = bool(caps_obj.get("heartbeats", False))
                adv_fg = bool(caps_obj.get("failure_goals", False) or caps_obj.get("infotree_failure_goals", False))
                adv_stats = bool(caps_obj.get("stats", False))
                adv_cancel = bool(caps_obj.get("cancel_fd", False))
                load_dynlib = bool(caps_obj.get("load_dynlib", False))
                fast_sorry_scan = bool(caps_obj.get("fast_sorry_scan", False))
                leak_env = bool(caps_obj.get("leak_env", False))

                # Re-verify optional dynlib sidecars against reported Lean githash
                reported_githash = caps_obj.get("lean_githash")
                if dynlibs_valid and dynlib_paths and isinstance(reported_githash, str) and reported_githash:
                    dynlib_paths, dynlibs_valid = resolve_dynlib_paths(
                        raw_dynlibs, project_dir, expected_githash=reported_githash
                    )

                loaded_list = caps_obj.get("loaded_dynlibs")
                failed_list = caps_obj.get("failed_dynlibs")
                caps_dynlib_ok = (
                    not repro_mode
                    and load_dynlib
                    and dynlibs_valid
                    and bool(dynlib_paths)
                    and isinstance(loaded_list, list)
                    and not failed_list
                    and all(dp in loaded_list for dp in dynlib_paths)
                )

                dynlib_probe_ok = False
                if caps_obj.get("ndjson") is True:
                    ndjson, ephemeral, rid, heartbeats, failure_goals, cancel_fd, dynlib_probe_ok = _probe_ndjson_live(
                        repl_bin,
                        clean_env,
                        project_dir,
                        dynlib_paths=dynlib_paths if caps_dynlib_ok else None,
                        expect_ephemeral=adv_eph,
                        expect_rid=adv_rid,
                        expect_heartbeats=adv_hb,
                        expect_failure_goals=adv_fg,
                        expect_stats=adv_stats,
                        expect_cancel_fd=adv_cancel,
                    )
                else:
                    ephemeral = adv_eph
                    rid = adv_rid
                    heartbeats = adv_hb
                    failure_goals = adv_fg
                    cancel_fd = adv_cancel
                    dynlib_probe_ok = caps_dynlib_ok

                if caps_dynlib_ok and dynlib_probe_ok:
                    sha = compute_dynlib_fingerprint(dynlib_paths)
                    if sha:
                        native_tactics = True
                        native_tactics_sha = sha
    except (OSError, subprocess.SubprocessError, json.JSONDecodeError):
        pass

    # 2. Check Lean compiler native header snapshot flags
    try:
        sysroot = clean_env.get("LEAN_SYSROOT", "")
        lean_bin = os.path.join(sysroot, "bin", "lean") if sysroot else ""
        if not lean_bin or not os.path.isfile(lean_bin):
            lean_bin = "lean"
        p_lean = subprocess.run(
            [lean_bin, "--help"],
            cwd=project_dir,
            env=clean_env,
            input="",
            capture_output=True,
            text=True,
            timeout=5,
        )
        help_txt = (p_lean.stdout or "") + "\n" + (p_lean.stderr or "")
        if p_lean.returncode == 0 and "--incr-header-save" in help_txt and "--incr-load" in help_txt:
            native_snapshots = True
    except (OSError, subprocess.SubprocessError):
        pass

    # 3. Verify live Zygote Unix socket if configured
    zygote_ok = False
    if zygote_socket and os.path.exists(zygote_socket):
        s = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        try:
            s.settimeout(1.0)
            s.connect(zygote_socket)
            s.sendall(b'{"op":"ping"}\n')
            resp = b""
            while b"\n" not in resp and len(resp) < 4096:
                chunk = s.recv(512)
                if not chunk:
                    break
                resp += chunk
            if resp.strip().startswith(b"{"):
                obj = json.loads(resp.decode("utf-8"))
                if obj.get("status") == "ok":
                    zygote_ok = True
        except (OSError, json.JSONDecodeError):
            zygote_ok = False
        finally:
            s.close()

    return ReplCapabilities(
        ndjson=ndjson,
        ephemeral=ephemeral,
        leak_env=leak_env,
        rid=rid,
        heartbeats=heartbeats,
        failure_goals=failure_goals,
        cancel_fd=cancel_fd,
        load_dynlib=load_dynlib,
        fast_sorry_scan=fast_sorry_scan,
        native_tactics=native_tactics,
        native_tactics_sha=native_tactics_sha,
        native_header_snapshots=native_snapshots,
        zygote_available=zygote_ok,
        zygote_socket=zygote_socket if zygote_ok else None,
        bwrap_available=bool(shutil.which("bwrap")),
    )


def build_bwrap_prefix(
    project_dir: str,
    repl_bin: str,
    lean_sysroot: str,
    lean_path: str = "",
    *,
    ld_library_path: str = "",
    extra_ro_paths: tuple[str, ...] | list[str] = (),
    unshare_pid: bool = True,
    bwrap_bin: str | None = None,
) -> list[str] | None:
    """Build opt-in `bwrap` isolation prefix (network/PID namespace + read-only toolchains)."""
    bwrap = bwrap_bin or shutil.which("bwrap")
    if not bwrap:
        return None
    cmd: list[str] = [bwrap, "--unshare-net"]
    if unshare_pid:
        cmd.append("--unshare-pid")
    cmd.extend([
        "--die-with-parent",
        "--new-session",
        "--proc", "/proc",
        "--dev", "/dev",
        "--tmpfs", "/tmp",
    ])
    for sys_dir in ("/usr", "/lib", "/lib64", "/bin", "/etc/ld.so.cache", "/etc/ld.so.conf", "/etc/ld.so.conf.d"):
        if os.path.exists(sys_dir):
            cmd.extend(["--ro-bind", sys_dir, sys_dir])

    ro_paths: list[str] = []
    for raw in (lean_sysroot, os.path.dirname(os.path.realpath(repl_bin)), project_dir, *extra_ro_paths):
        if raw and os.path.exists(raw):
            ro_paths.append(os.path.realpath(raw))
    for path_var in (lean_path, ld_library_path):
        for entry in path_var.split(":"):
            if entry and os.path.exists(entry):
                ro_paths.append(os.path.realpath(entry))

    seen: set[str] = set()
    for p in ro_paths:
        if p not in seen:
            seen.add(p)
            cmd.extend(["--ro-bind", p, p])

    cmd.extend(["--chdir", os.path.realpath(project_dir), "--"])
    return cmd


def get_repl_launch_spec(
    project_dir: str,
    repl_bin: str,
    *,
    lean_num_threads: int | None = 1,
    lean_import_workers: int | None = None,
    mimalloc_env: dict[str, str] | None = None,
    tmpfs_root: str | None = None,
    zygote_socket: str | None = None,
    prefer_ndjson: bool = True,
    probe_capabilities: bool = True,
    stream_limit: int = DEFAULT_STREAM_READER_LIMIT,
    base_env: dict[str, str] | None = None,
) -> ReplLaunchSpec:
    """Build a resolved ReplLaunchSpec with verified capabilities and CPU topology."""
    real_project = os.path.realpath(project_dir)
    real_repl = os.path.realpath(repl_bin) if os.path.exists(repl_bin) else repl_bin
    toolchain = read_lean_toolchain(real_project)
    fp = compute_workspace_fingerprint(real_project, real_repl)

    env = dict(base_env) if base_env is not None else resolve_lake_env_once(real_project)
    env, tmpfs_active = apply_tmpfs_olean_mirror(env, tmpfs_root, fp)

    if lean_num_threads is not None:
        env["LEAN_NUM_THREADS"] = str(lean_num_threads)
    if lean_import_workers is not None:
        env["LEAN_IMPORT_WORKERS"] = str(lean_import_workers)
    if mimalloc_env:
        for k, v in mimalloc_env.items():
            env[k] = str(v)

    # Always strip inherited cancel FD and pass dynlibs strictly via CLI args (single channel).
    env.pop("LEAN_REPL_CANCEL_FD", None)
    repro_mode = is_repro_profile()
    precompiled_so = os.environ.get("LEAN_SERVER_PRECOMPILED_SO", "").strip() or env.get("LEAN_SERVER_PRECOMPILED_SO", "").strip()
    env.pop("LEAN_SERVER_PRECOMPILED_SO", None)

    caps = (
        probe_repl_capabilities(
            real_repl,
            env,
            real_project,
            zygote_socket=zygote_socket,
            dynlib_spec="" if repro_mode else precompiled_so,
        )
        if probe_capabilities
        else ReplCapabilities()
    )

    use_ndjson = prefer_ndjson and caps.ndjson
    arg_list: list[str] = ["--ndjson"] if use_ndjson else []
    if caps.native_tactics and precompiled_so and not repro_mode:
        resolved_libs, ok_libs = resolve_dynlib_paths(precompiled_so, real_project)
        if ok_libs:
            for p in resolved_libs:
                arg_list.extend(["--load-dynlib", p])
    args: tuple[str, ...] = tuple(arg_list)
    protocol = "ndjson" if use_ndjson else "pretty_double_newline"
    topo = discover_cpu_topology()
    bounded_limit = min(max(stream_limit, 1024 * 1024), MAX_STREAM_READER_LIMIT)

    return ReplLaunchSpec(
        project_dir=real_project,
        repl_bin=real_repl,
        lean_toolchain=toolchain,
        lean_sysroot=env.get("LEAN_SYSROOT", ""),
        workspace_fingerprint=fp,
        args=args,
        env=env,
        protocol=protocol,
        capabilities=caps,
        topology=topo,
        tmpfs_active=tmpfs_active,
        stream_limit=bounded_limit,
    )


_PAGE_SIZE_KB = os.sysconf("SC_PAGE_SIZE") // 1024 if hasattr(os, "sysconf") else 4


def read_proc_rss_kb(pid: int) -> int | None:
    """Fast (<50us) resident pages read via /proc/<pid>/statm (includes shared pages)."""
    try:
        raw = Path(f"/proc/{pid}/statm").read_text(encoding="ascii").split()
        if len(raw) >= 2:
            return int(raw[1]) * _PAGE_SIZE_KB
    except (OSError, ValueError):
        return None
    return None


def read_proc_smaps_kb(pid: int) -> dict[str, int]:
    """True Private_Dirty / Pss / Shared_Clean / Rss via /proc/<pid>/smaps_rollup."""
    out: dict[str, int] = {}
    try:
        for line in Path(f"/proc/{pid}/smaps_rollup").read_text(encoding="ascii").splitlines():
            m = re.match(r"^([A-Za-z_]+):\s+(\d+)\s+kB", line)
            if m:
                out[m.group(1)] = int(m.group(2))
    except OSError:
        pass
    return out


async def spawn_from_zygote(
    sock_path: str,
    *,
    cpu_core: int | None = None,
    oom_score_adj: int | None = 500,
    cgroup_leaf: str | None = None,
    stream_limit: int = DEFAULT_STREAM_READER_LIMIT,
) -> tuple[int, int, asyncio.StreamReader, asyncio.StreamWriter, asyncio.StreamReader]:
    """Request a pre-warmed worker from a Zygote Unix socket, returning after child-ready ACK."""
    loop = asyncio.get_running_loop()

    in_r, in_w = os.pipe()
    out_r, out_w = os.pipe()
    err_r, err_w = os.pipe()
    for fd in (in_r, in_w, out_r, out_w, err_r, err_w):
        os.set_inheritable(fd, False)

    def _request_fork() -> tuple[int, int]:
        s = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        try:
            s.settimeout(5.0)
            s.connect(sock_path)
            req = json.dumps({
                "op": "fork",
                "cpu_core": cpu_core,
                "oom_score_adj": oom_score_adj,
                "cgroup_leaf": cgroup_leaf,
            }).encode("utf-8") + b"\n"
            fds = struct.pack("3i", in_r, out_w, err_w)
            s.sendmsg([req], [(socket.SOL_SOCKET, socket.SCM_RIGHTS, fds)])
            raw_reply = b""
            while not raw_reply.endswith(b"\n"):
                chunk = s.recv(4096)
                if not chunk:
                    raise ConnectionError("Zygote closed socket before child-ready ACK")
                raw_reply += chunk
                if len(raw_reply) > 65536:
                    raise RuntimeError("Zygote ACK exceeded 64 KiB limit")
            reply = json.loads(raw_reply.decode("utf-8"))
            if "error" in reply or not reply.get("ready"):
                raise RuntimeError(f"Zygote fork failed or not ready: {reply}")
            pid = int(reply["pid"])
            pgid = int(reply.get("pgid", pid))
            return pid, pgid
        finally:
            s.close()
            for child_fd in (in_r, out_w, err_w):
                try:
                    os.close(child_fd)
                except OSError:
                    pass

    parent_fds_owned = True
    try:
        pid, pgid = await loop.run_in_executor(None, _request_fork)
        bounded_limit = min(max(stream_limit, 1024 * 1024), MAX_STREAM_READER_LIMIT)
        stdout_reader = asyncio.StreamReader(limit=bounded_limit)
        stderr_reader = asyncio.StreamReader(limit=bounded_limit)
        stdout_proto = asyncio.StreamReaderProtocol(stdout_reader)
        stderr_proto = asyncio.StreamReaderProtocol(stderr_reader)

        out_file = os.fdopen(out_r, "rb", buffering=0)
        err_file = os.fdopen(err_r, "rb", buffering=0)
        in_file = os.fdopen(in_w, "wb", buffering=0)
        parent_fds_owned = False

        await loop.connect_read_pipe(lambda: stdout_proto, out_file)
        await loop.connect_read_pipe(lambda: stderr_proto, err_file)

        stdin_proto = asyncio.streams.FlowControlMixin()
        stdin_transport, _ = await loop.connect_write_pipe(lambda: stdin_proto, in_file)
        stdin_writer = asyncio.StreamWriter(stdin_transport, stdin_proto, None, loop)
        return pid, pgid, stdout_reader, stdin_writer, stderr_reader
    except BaseException:
        if parent_fds_owned:
            for parent_fd in (in_w, out_r, err_r):
                try:
                    os.close(parent_fd)
                except OSError:
                    pass
        raise
