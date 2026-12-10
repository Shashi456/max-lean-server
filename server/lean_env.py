"""Lean 4 / REPL runtime launch, capability probing, and Linux OS helpers."""

from __future__ import annotations

import asyncio
import hashlib
import json
import os
import re
import socket
import struct
import subprocess
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

DEFAULT_STREAM_READER_LIMIT = 16 * 1024 * 1024  # 16 MiB default (bounded across 94 workers)
MAX_STREAM_READER_LIMIT = 64 * 1024 * 1024

# Allowlisted base env keys passed to Lean worker subprocesses (security/hygiene)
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


@dataclass(frozen=True, slots=True)
class ReplCapabilities:
    ndjson: bool = False
    ephemeral: bool = False
    leak_env: bool = False
    rid: bool = False
    heartbeats: bool = False
    native_header_snapshots: bool = False
    zygote_available: bool = False
    zygote_socket: str | None = None
    bwrap_available: bool = False

    @property
    def rid_echo(self) -> bool:
        return self.rid


@dataclass(frozen=True, slots=True)
class CpuTopologyPlan:
    orchestrator_cpu: int
    housekeeping_cpu: int | None
    physical_worker_cpus: tuple[int, ...]
    smt_worker_cpus: tuple[int, ...]
    ccd_count: int

    @property
    def cpu_pool_order(self) -> tuple[int, ...]:
        """Min-rank order: all physical worker cores first, then SMT siblings."""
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
    protocol: str  # "ndjson" or "pretty_double_newline"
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


def compute_workspace_fingerprint(project_dir: str, repl_bin: str) -> str:
    """Deterministic fingerprint of (lean-toolchain, lake-manifest, lakefile, repl_bin, build artifacts).

    Includes aggregate build-tree metadata (count, total size, latest mtime of `.olean`/`.ir`)
    under `<project_dir>/.lake/build` so in-place local rebuilds automatically invalidate stale mirrors.
    """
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
    """Discover effective physical cores, SMT siblings, and L3 CCD groups on Linux.

    Respects `allowed_cpus` (or `os.sched_getaffinity(0)` on Linux when None),
    reserves the first physical core (CPU 0 for orchestrator + SMT sibling for
    Zygote/housekeeping), and stripes remaining physical cores round-robin across
    L3 CCDs followed by their SMT siblings.
    """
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
        if filtered:
            online_cpus = filtered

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
    """Pin all threads in `/proc/<pid>/task/*` (`sched_setaffinity(pid)` pins only the main TID)."""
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
    """Resolve LEAN_SYSROOT once via `lean --print-prefix` so REPL's `findSysroot` never spawns per proof."""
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
    return existing or ""


def resolve_lake_env_once(project_dir: str, *, allowlist_only: bool = True) -> dict[str, str]:
    """Invoke `lake env printenv` once, resolve `LEAN_SYSROOT`, and canonicalize paths."""
    proc = subprocess.run(
        ["lake", "env", "printenv"],
        cwd=project_dir,
        capture_output=True,
        text=True,
        check=True,
    )
    raw_env: dict[str, str] = {}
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

    # Canonicalize LEAN_PATH entries (preserving exact search order!)
    if "LEAN_PATH" in env:
        parts: list[str] = []
        seen: set[str] = set()
        for entry in env["LEAN_PATH"].split(":"):
            if not entry:
                continue
            canon = os.path.realpath(entry) if os.path.exists(entry) else entry
            if canon not in seen:
                seen.add(canon)
                parts.append(canon)
        env["LEAN_PATH"] = ":".join(parts)

    # Always resolve & export LEAN_SYSROOT so REPL never spawns `lean --print-prefix` per proof
    sysroot = resolve_lean_sysroot(project_dir, env)
    if sysroot:
        env["LEAN_SYSROOT"] = sysroot
        # Also ensure toolchain bin is first in PATH so elan proxy is bypassed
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
    """Rewrite LEAN_PATH to complete tmpfs mirror ONLY if manifest fingerprint matches."""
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


def _probe_ndjson_two_exchanges(
    repl_bin: str,
    env: dict[str, str],
    project_dir: str,
    *,
    expect_ephemeral: bool = False,
    expect_rid: bool = False,
    expect_heartbeats: bool = False,
) -> tuple[bool, bool, bool, bool]:
    """Behaviorally verify `--ndjson`, `ephemeral` (env stays 0), `rid` echo & `heartbeats` across 2 exchanges."""
    f1: dict[str, Any] = {"cmd": "def _probe1 : Nat := 1"}
    f2: dict[str, Any] = {"cmd": "def _probe2 : Nat := 2", "env": 0}
    if expect_ephemeral:
        f2["ephemeral"] = True
    if expect_rid:
        f1["rid"] = "probe-1"
        f2["rid"] = "probe-2"
    payload = json.dumps(f1) + "\n\n" + json.dumps(f2) + "\n\n"
    try:
        p = subprocess.run(
            [repl_bin, "--ndjson"],
            cwd=project_dir,
            env=env,
            input=payload,
            capture_output=True,
            text=True,
            timeout=10,
        )
    except (OSError, subprocess.SubprocessError):
        return False, False, False, False
    if p.returncode != 0:
        return False, False, False, False
    lines = [ln for ln in p.stdout.splitlines() if ln.strip()]
    if len(lines) != 2:
        return False, False, False, False
    try:
        r1 = json.loads(lines[0])
        r2 = json.loads(lines[1])
    except json.JSONDecodeError:
        return False, False, False, False
    ndjson_ok = isinstance(r1, dict) and isinstance(r2, dict) and "env" in r1 and "env" in r2
    if not ndjson_ok:
        return False, False, False, False
    eph_ok = expect_ephemeral and r1.get("env") == 0 and r2.get("env") == 0
    rid_ok = expect_rid and r1.get("rid") == "probe-1" and r2.get("rid") == "probe-2"
    hb_ok = (
        expect_heartbeats
        and isinstance(r1.get("heartbeats"), int)
        and isinstance(r2.get("heartbeats"), int)
    )
    return True, eph_ok, rid_ok, hb_ok


def probe_repl_capabilities(
    repl_bin: str,
    env: dict[str, str],
    project_dir: str,
    zygote_socket: str | None = None,
) -> ReplCapabilities:
    """Probe REPL capabilities with immediate stdin EOF so stock `repl` never hangs."""
    ndjson = False
    ephemeral = False
    leak_env = False
    rid = False
    heartbeats = False
    native_snapshots = False

    # 1. Explicit `--capabilities` JSON probe (immediate EOF prevents hanging stock repl!)
    try:
        p = subprocess.run(
            [repl_bin, "--capabilities"],
            cwd=project_dir,
            env=env,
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
                if caps_obj.get("ndjson") is True:
                    ndjson, ephemeral, rid, heartbeats = _probe_ndjson_two_exchanges(
                        repl_bin,
                        env,
                        project_dir,
                        expect_ephemeral=adv_eph,
                        expect_rid=adv_rid,
                        expect_heartbeats=adv_hb,
                    )
                else:
                    ephemeral = adv_eph
                    rid = adv_rid
                    heartbeats = adv_hb
                leak_env = bool(caps_obj.get("leak_env", False))
    except (OSError, subprocess.SubprocessError, json.JSONDecodeError):
        pass

    # 2. Check Lean compiler native header snapshot flags (`--incr-header-save` / `--incr-load`)
    try:
        sysroot = env.get("LEAN_SYSROOT", "")
        lean_bin = os.path.join(sysroot, "bin", "lean") if sysroot else ""
        if not lean_bin or not os.path.isfile(lean_bin):
            lean_bin = "lean"
        p_lean = subprocess.run(
            [lean_bin, "--help"],
            cwd=project_dir,
            env=env,
            input="",
            capture_output=True,
            text=True,
            timeout=5,
        )
        help_txt = (p_lean.stdout or "") + "\n" + (p_lean.stderr or "")
        if "--incr-header-save" in help_txt and "--incr-load" in help_txt:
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
            resp = s.recv(512)
            if resp.strip().startswith(b"{"):
                obj = json.loads(resp.decode("utf-8"))
                if obj.get("status") == "ok":
                    zygote_ok = True
        except (OSError, json.JSONDecodeError):
            zygote_ok = False
        finally:
            s.close()

    import shutil as _shutil

    return ReplCapabilities(
        ndjson=ndjson,
        ephemeral=ephemeral,
        leak_env=leak_env,
        rid=rid,
        heartbeats=heartbeats,
        native_header_snapshots=native_snapshots,
        zygote_available=zygote_ok,
        zygote_socket=zygote_socket if zygote_ok else None,
        bwrap_available=bool(_shutil.which("bwrap")),
    )


def build_bwrap_prefix(
    project_dir: str,
    repl_bin: str,
    lean_sysroot: str,
    lean_path: str = "",
    *,
    ld_library_path: str = "",
    extra_ro_paths: tuple[str, ...] = (),
    unshare_pid: bool = True,
    bwrap_bin: str | None = None,
) -> list[str] | None:
    """Build opt-in `bwrap` isolation prefix (network/PID namespace + read-only toolchains).

    With `unshare_pid=True`, `bwrap` remains PID 1 inside the namespace and `repl` is its child.
    """
    import shutil as _shutil

    bwrap = bwrap_bin or _shutil.which("bwrap")
    if not bwrap:
        return None
    cmd: list[str] = [
        bwrap,
        "--unshare-net",
    ]
    if unshare_pid:
        cmd.append("--unshare-pid")
    cmd.extend([
        "--die-with-parent",
        "--new-session",
        "--proc", "/proc",
        "--dev", "/dev",
        "--tmpfs", "/tmp",
    ])
    # Read-only system runtime dirs
    for sys_dir in ("/usr", "/lib", "/lib64", "/bin", "/etc/ld.so.cache", "/etc/ld.so.conf", "/etc/ld.so.conf.d"):
        if os.path.exists(sys_dir):
            cmd.extend(["--ro-bind", sys_dir, sys_dir])

    # Read-only Lean toolchain, REPL binary parent, project_dir, LEAN_PATH, and LD_LIBRARY_PATH roots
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
    """Build a resolved ReplLaunchSpec with probed capabilities and CPU topology."""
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

    caps = (
        probe_repl_capabilities(real_repl, env, real_project, zygote_socket=zygote_socket)
        if probe_capabilities
        else ReplCapabilities()
    )

    use_ndjson = prefer_ndjson and caps.ndjson
    args: tuple[str, ...] = ("--ndjson",) if use_ndjson else ()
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
    """Fast (<50us) resident pages read via /proc/<pid>/statm (includes shared pages!)."""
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

    try:
        pid, pgid = await loop.run_in_executor(None, _request_fork)
    except Exception:
        for parent_fd in (in_w, out_r, err_r):
            try:
                os.close(parent_fd)
            except OSError:
                pass
        raise

    bounded_limit = min(max(stream_limit, 1024 * 1024), MAX_STREAM_READER_LIMIT)
    stdout_reader = asyncio.StreamReader(limit=bounded_limit)
    stderr_reader = asyncio.StreamReader(limit=bounded_limit)
    stdout_proto = asyncio.StreamReaderProtocol(stdout_reader)
    stderr_proto = asyncio.StreamReaderProtocol(stderr_reader)

    out_file = os.fdopen(out_r, "rb", buffering=0)
    err_file = os.fdopen(err_r, "rb", buffering=0)
    in_file = os.fdopen(in_w, "wb", buffering=0)

    await loop.connect_read_pipe(lambda: stdout_proto, out_file)
    await loop.connect_read_pipe(lambda: stderr_proto, err_file)

    stdin_proto = asyncio.streams.FlowControlMixin()
    stdin_transport, _ = await loop.connect_write_pipe(lambda: stdin_proto, in_file)
    stdin_writer = asyncio.StreamWriter(stdin_transport, stdin_proto, None, loop)

    return pid, pgid, stdout_reader, stdin_writer, stderr_reader
