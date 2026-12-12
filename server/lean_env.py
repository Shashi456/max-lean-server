"""Lean 4 / REPL runtime launch, capability probing, HugeText staging, and Linux OS helpers."""

from __future__ import annotations

from dataclasses import dataclass, field, replace
import hashlib
import json
import os
from pathlib import Path
import select
import shutil
import signal
import subprocess
import time
from typing import Any

try:
    import psutil as _psutil
except ImportError:  # pragma: no cover
    _psutil = None  # type: ignore[assignment]

DEFAULT_STREAM_READER_LIMIT = 16 * 1024 * 1024
MAX_STREAM_READER_LIMIT = 64 * 1024 * 1024
DEFAULT_HUGETEXT_DIR = "/opt/leanhuge"
REPRO_PROFILES = frozenset({"repro", "reproducible", "physical", "strict"})
ALLOWED_BASE_ENV_KEYS = (
    "PATH", "HOME", "USER", "LANG", "LC_ALL", "TMPDIR", "ELAN_HOME", "LEAN_PATH", "LEAN_SRC_PATH",
    "LEAN_SYSROOT", "LEAN_GITHASH", "LD_LIBRARY_PATH", "DYLD_LIBRARY_PATH", "LEAN_NUM_THREADS",
    "LEAN_IMPORT_WORKERS", "LEAN_REPL_PREFIX_CACHE_DOCS", "LEAN_REPL_PREFIX_CACHE_RSS_MB",
)
DEFAULT_MIMALLOC_ENV: dict[str, str] = {
    "MIMALLOC_ALLOW_THP": "1", "MIMALLOC_ALLOW_LARGE_OS_PAGES": "1",
    "MIMALLOC_EAGER_COMMIT": "1", "MIMALLOC_ARENA_EAGER_COMMIT": "1",
    "MIMALLOC_PURGE_DELAY": "-1", "MIMALLOC_PURGE_DECOMMITS": "0",
}
_OFF_TOKENS = frozenset({"", "0", "off", "false", "no", "none"})
_HEX_CHARS = frozenset("0123456789abcdef")
_PAGE_SIZE = os.sysconf("SC_PAGE_SIZE") if hasattr(os, "sysconf") else 4096


def safe_close_fds(*fds: int | None) -> None:
    for fd in fds:
        if fd is not None:
            try:
                os.close(fd)
            except OSError:
                pass


def kill_process_group(pid: int | None) -> None:
    if pid is None:
        return
    for fn in (os.killpg, os.kill):
        try:
            fn(pid, signal.SIGKILL)
            return
        except OSError:
            continue


def atomic_write_bytes(target: Path, data: bytes, *, mode: int | None = None) -> None:
    target.parent.mkdir(parents=True, exist_ok=True)
    tmp = target.with_name(f".{target.name}.{os.getpid()}.{time.time_ns()}.tmp")
    try:
        tmp.write_bytes(data)
        if mode is not None:
            os.chmod(tmp, mode)
        os.replace(tmp, target)
    finally:
        if tmp.exists():
            try:
                tmp.unlink()
            except OSError:
                pass


def file_digest(path: str | Path, *, sha256: bool = False, digest_size: int = 16) -> bytes | None:
    h = hashlib.sha256() if sha256 else hashlib.blake2b(digest_size=digest_size)
    try:
        with open(path, "rb") as f:
            while chunk := f.read(1024 * 1024):
                h.update(chunk)
        return h.digest()
    except OSError:
        return None


def file_digest_hex(path: str | Path | None, *, sha256: bool = False, digest_size: int = 16) -> str:
    return d.hex() if (path is not None and (d := file_digest(path, sha256=sha256, digest_size=digest_size)) is not None) else ""


def proc_descendant_pids(root_pid: int) -> list[int]:
    pids, seen, stack = [root_pid], {root_pid}, [root_pid]
    while stack:
        if not (task_dir := Path(f"/proc/{stack.pop()}/task")).is_dir():
            continue
        try:
            for tid in task_dir.iterdir():
                try:
                    raw = (tid / "children").read_text(encoding="ascii")
                except OSError:
                    continue
                for tok in raw.split():
                    if tok.isdigit() and (cpid := int(tok)) not in seen:
                        seen.add(cpid)
                        pids.append(cpid)
                        stack.append(cpid)
        except OSError:
            continue
    return pids


def sample_proc_anon_rss_kb(pid: int, *, psutil_fallback: bool = False) -> int:
    """Private anonymous RSS (`RssAnon:` / `res - shr`) across `pid` and descendants."""
    if Path(f"/proc/{pid}").is_dir():
        total_kb = 0
        for p in proc_descendant_pids(pid):
            anon_kb: int | None = None
            try:
                for ln in Path(f"/proc/{p}/status").read_bytes().splitlines():
                    if ln.startswith(b"RssAnon:") and len(parts := ln.split()) >= 2 and parts[1].isdigit():
                        anon_kb = int(parts[1])
                        break
            except OSError:
                pass
            if anon_kb is not None:
                total_kb += anon_kb
                continue
            try:
                parts_b = Path(f"/proc/{p}/statm").read_bytes().split()
                pages = max(0, int(parts_b[1]) - int(parts_b[2])) if len(parts_b) > 2 else (int(parts_b[1]) if len(parts_b) > 1 else 0)
                total_kb += (pages * _PAGE_SIZE) // 1024
            except (OSError, ValueError):
                continue
        return total_kb
    if psutil_fallback and _psutil is not None:
        try:
            proc = _psutil.Process(pid)
            total = proc.memory_info().rss
            for child in proc.children(recursive=True):
                try:
                    total += child.memory_info().rss
                except Exception:
                    pass
            return total // 1024
        except Exception:
            pass
    return 0


def is_repro_profile(profile: str | None = None) -> bool:
    return (os.environ.get("LEAN_SERVER_PROFILE", "throughput") if profile is None else profile).strip().lower() in REPRO_PROFILES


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
    prefix_cache: bool = False
    sync_elab: bool = False
    deferred_drop: bool = False
    zygote_available: bool = False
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
        return self.physical_worker_cpus + self.smt_worker_cpus


@dataclass(frozen=True, slots=True)
class CpuPlan:
    allowed_cpus: tuple[int, ...]
    orchestrator_cpu: int | None
    worker_cpus: tuple[int, ...]
    physical_worker_cpus: tuple[int, ...] = ()
    smt_worker_cpus: tuple[int, ...] = ()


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


def read_lean_toolchain(project_dir: str, fallback: str | None = None) -> str:
    if (tc := Path(project_dir) / "lean-toolchain").is_file():
        try:
            return tc.read_text(encoding="utf-8").strip()
        except OSError:
            pass
    return fallback if fallback is not None else os.environ.get("LEAN_SERVER_LEAN_VERSION", "unknown")


def read_manifest_mathlib_rev(project_dir: str) -> str | None:
    if (manifest := Path(project_dir) / "lake-manifest.json").is_file():
        try:
            for pkg in json.loads(manifest.read_text(encoding="utf-8")).get("packages") or []:
                if isinstance(pkg, dict) and pkg.get("name") == "mathlib" and isinstance(pkg.get("rev"), str):
                    return pkg["rev"]
        except (OSError, json.JSONDecodeError):
            pass
    return None


def compute_workspace_fingerprint(project_dir: str, repl_bin: str) -> str:
    h = hashlib.blake2b(digest_size=12)
    h.update(read_lean_toolchain(project_dir).encode("utf-8"))
    for rel in ("lake-manifest.json", "lakefile.lean", "lakefile.toml"):
        if (p := Path(project_dir) / rel).is_file():
            h.update(rel.encode("utf-8") + p.read_bytes())
    real_repl = os.path.realpath(repl_bin) if os.path.exists(repl_bin) else repl_bin
    h.update(real_repl.encode("utf-8"))
    try:
        st = os.stat(real_repl)
        h.update(f"{st.st_size}:{int(st.st_mtime)}".encode("utf-8"))
    except OSError:
        pass
    if (build_lib := Path(project_dir) / ".lake" / "build" / "lib").is_dir():
        cnt = nbytes = max_mt = 0
        for root, _, files in os.walk(build_lib):
            for fn in files:
                if ".olean" in fn or fn.endswith((".ir", ".ir.sig")):
                    try:
                        st = os.stat(os.path.join(root, fn))
                        cnt, nbytes, max_mt = cnt + 1, nbytes + st.st_size, max(max_mt, int(st.st_mtime))
                    except OSError:
                        pass
        h.update(f"build:{cnt}:{nbytes}:{max_mt}".encode("utf-8"))
    return h.hexdigest()


def verify_hugetext_binary(
    bin_path: Path, *, src_path: Path | None = None, src_hex: str | None = None, require_exec: bool = True
) -> bool:
    if not (bin_path.is_file() and os.access(bin_path, os.R_OK | (os.X_OK if require_exec else 0))):
        return False
    try:
        parts = bin_path.with_name(bin_path.name + ".src_b2b").read_text(encoding="ascii").strip().lower().split()
    except OSError:
        return False
    if len(parts) != 2 or not all(len(p) == 32 and set(p) <= _HEX_CHARS for p in parts):
        return False
    exp_src, exp_bin = parts
    return (
        (src_hex is None or exp_src == src_hex)
        and file_digest_hex(bin_path) == exp_bin
        and (src_path is None or (src_path.is_file() and file_digest_hex(src_path) == exp_src))
    )


def _is_linux_tmpfs(dir_path: str) -> bool:
    if not (mounts := Path("/proc/mounts")).is_file():
        return False
    real_dir, best_mp, best_fs = os.path.realpath(dir_path), "", ""
    try:
        for ln in mounts.read_text(encoding="utf-8", errors="replace").splitlines():
            if len(parts := ln.split()) >= 3:
                mp = parts[1].replace("\\040", " ")
                if (real_dir == mp or real_dir.startswith(mp.rstrip("/") + "/")) and len(mp) >= len(best_mp):
                    best_mp, best_fs = mp, parts[2]
    except OSError:
        return False
    return best_fs in ("tmpfs", "hugetlbfs")


def resolve_hugetext_path(source_path: str, hugetext_dir: str | None = None, *, require_exec: bool = False) -> tuple[str, bool]:
    if require_exec and hugetext_dir is None and (explicit_bin := os.environ.get("LEAN_SERVER_HUGETEXT_REPL", "").strip()):
        if explicit_bin.lower() not in _OFF_TOKENS and verify_hugetext_binary(
            Path(explicit_bin), src_path=Path(source_path) if os.path.isfile(source_path) else None
        ):
            return os.path.realpath(explicit_bin), True
    explicit_env = os.environ.get("LEAN_SERVER_HUGETEXT_DIR")
    raw_dir = (explicit_env if explicit_env is not None else DEFAULT_HUGETEXT_DIR) if hugetext_dir is None else hugetext_dir
    if raw_dir.strip().lower() in _OFF_TOKENS or not os.path.isfile(source_path) or not os.path.isdir(hdir_raw := raw_dir.strip()):
        return source_path, False
    real_src, hdir = os.path.realpath(source_path), os.path.realpath(hdir_raw)
    if os.path.dirname(real_src) == hdir or os.path.dirname(os.path.dirname(real_src)) == hdir:
        return (real_src, True) if (not require_exec or verify_hugetext_binary(Path(real_src))) else (source_path, False)
    if not (src_hex := file_digest_hex(real_src)):
        return source_path, False
    fname = os.path.basename(real_src)
    ns_dir = os.path.join(hdir, src_hex[:16])
    ns_cand = os.path.join(ns_dir, fname)
    for cand in (ns_cand, os.path.join(hdir, fname)):
        if verify_hugetext_binary(Path(cand), src_hex=src_hex, require_exec=require_exec):
            return cand, True

    auto_stage = os.environ.get("LEAN_SERVER_HUGETEXT_AUTO_STAGE", "1").strip().lower() not in _OFF_TOKENS
    if not (auto_stage and (hugetext_dir is not None or explicit_env is not None or _is_linux_tmpfs(hdir)) and os.access(hdir, os.W_OK)):
        return source_path, False
    tmp_cand = f"{ns_cand}.{os.getpid()}.tmp"
    try:
        os.makedirs(ns_dir, exist_ok=True)
        shutil.copyfile(real_src, tmp_cand)
        os.chmod(tmp_cand, (os.stat(real_src).st_mode & 0o777) | (0o111 if require_exec else 0o444))
        os.replace(tmp_cand, ns_cand)
        atomic_write_bytes(Path(f"{ns_cand}.src_b2b"), f"{src_hex} {src_hex}\n".encode("ascii"), mode=0o644)
        if verify_hugetext_binary(Path(ns_cand), src_hex=src_hex, require_exec=require_exec):
            return ns_cand, True
    except OSError:
        pass
    finally:
        if os.path.exists(tmp_cand):
            try:
                os.unlink(tmp_cand)
            except OSError:
                pass
    return source_path, False


def parse_cpu_list(spec: str) -> list[int]:
    out: set[int] = set()
    for part in (p.strip() for p in spec.split(",") if p.strip()):
        if "-" in part:
            lo, hi = part.split("-", 1)
            out.update(range(int(lo), int(hi) + 1))
        else:
            out.add(int(part))
    return sorted(out)


def discover_cpu_topology(
    sysfs_cpu_root: str = "/sys/devices/system/cpu",
    allowed_cpus: set[int] | None = None,
    fallback_cpu_count: int | None = None,
) -> CpuTopologyPlan:
    root = Path(sysfs_cpu_root)
    online_f = root / "online"
    online = parse_cpu_list(online_f.read_text(encoding="utf-8")) if online_f.is_file() else list(range(fallback_cpu_count or os.cpu_count() or 1))
    if allowed_cpus is None and hasattr(os, "sched_getaffinity") and sysfs_cpu_root == "/sys/devices/system/cpu":
        try:
            allowed_cpus = set(os.sched_getaffinity(0))
        except OSError:
            pass
    if allowed_cpus is not None:
        online = [c for c in online if c in allowed_cpus] or sorted(allowed_cpus)
    online = online or [0]
    online_set = set(online)

    core_groups: dict[tuple[int, ...], list[int]] = {}
    cpu_to_l3: dict[int, tuple[int, ...]] = {}
    for cpu in online:
        tsib = root / f"cpu{cpu}" / "topology" / "thread_siblings_list"
        sibs = (tuple(c for c in parse_cpu_list(tsib.read_text(encoding="utf-8")) if c in online_set) if tsib.is_file() else ()) or (cpu,)
        core_groups[sibs] = list(sibs)
        l3 = root / f"cpu{cpu}" / "cache" / "index3" / "shared_cpu_list"
        cpu_to_l3[cpu] = tuple(parse_cpu_list(l3.read_text(encoding="utf-8"))) if l3.is_file() else (0,)

    phys_cores = sorted(core_groups.values(), key=lambda g: g[0])
    orch_cpu, hk_cpu = phys_cores[0][0], (phys_cores[0][1] if len(phys_cores[0]) > 1 else None)
    if not (workers := phys_cores[1:]):
        return CpuTopologyPlan(orch_cpu, hk_cpu, (orch_cpu,), (hk_cpu,) if hk_cpu is not None else (), 1)

    ccds: dict[tuple[int, ...], list[list[int]]] = {}
    for core in workers:
        ccds.setdefault(cpu_to_l3.get(core[0], (0,)), []).append(core)
    ordered = [sorted(v, key=lambda c: c[0]) for _, v in sorted(ccds.items())]
    striped = [b[i] for i in range(max(len(b) for b in ordered)) for b in ordered if i < len(b)]
    return CpuTopologyPlan(orch_cpu, hk_cpu, tuple(c[0] for c in striped), tuple(s for c in striped for s in c[1:]), len(ordered))


def capture_initial_allowed_cpus(cpu_list_spec: str | None = None, *, fallback_cpu_count: int | None = None) -> tuple[int, ...]:
    initial: list[int] = []
    if hasattr(os, "sched_getaffinity"):
        try:
            initial = sorted(os.sched_getaffinity(0))
        except OSError:
            pass
    if spec := (cpu_list_spec or "").strip():
        try:
            if parsed := parse_cpu_list(spec):
                return tuple([c for c in parsed if c in set(initial)] or parsed) if initial else tuple(parsed)
        except ValueError:
            pass
    return tuple(initial) if initial else tuple(range(max(1, fallback_cpu_count or os.cpu_count() or 1)))


def _topo_worker_lists(topo: Any) -> tuple[tuple[int, ...], tuple[int, ...]]:
    return (
        tuple(getattr(topo, "physical_worker_cpus", None) or getattr(topo, "physical_cpus", ()) or ()),
        tuple(getattr(topo, "smt_worker_cpus", None) or getattr(topo, "smt_cpus", ()) or ()),
    )


def build_cpu_plan(
    allowed_cpus: tuple[int, ...] | list[int] | set[int] | None, launch_spec: Any | None = None, *,
    profile: str = "throughput", sysfs_cpu_root: str = "/sys/devices/system/cpu",
) -> CpuPlan:
    topo = getattr(launch_spec, "topology", None) if launch_spec is not None else None
    if allowed_cpus:
        allowed_tuple = tuple(sorted(set(allowed_cpus)))
    elif topo is not None and not hasattr(os, "sched_getaffinity"):
        t_orch, (t_phys, t_smt) = getattr(topo, "orchestrator_cpu", None), _topo_worker_lists(topo)
        allowed_tuple = tuple(sorted({*([int(t_orch)] if isinstance(t_orch, int) else []), *t_phys, *t_smt})) or capture_initial_allowed_cpus()
    else:
        allowed_tuple = capture_initial_allowed_cpus()
    allowed_tuple = allowed_tuple or (0,)
    allowed_set = set(allowed_tuple)
    if topo is None:
        topo = discover_cpu_topology(sysfs_cpu_root=sysfs_cpu_root, allowed_cpus=allowed_set, fallback_cpu_count=max(allowed_tuple) + 1)

    raw_orch = getattr(topo, "orchestrator_cpu", None)
    orch_cpu: int | None = int(raw_orch) if (isinstance(raw_orch, int) and raw_orch in allowed_set) else allowed_tuple[0]
    raw_phys, raw_smt = _topo_worker_lists(topo)
    keep = lambda cs: tuple(c for c in cs if c in allowed_set and (len(allowed_tuple) == 1 or c != orch_cpu))
    phys = keep(raw_phys) or keep(allowed_tuple) or allowed_tuple
    smt = () if str(profile).strip().lower() in REPRO_PROFILES else keep(raw_smt)
    return CpuPlan(allowed_tuple, orch_cpu, tuple(dict.fromkeys(phys + smt)) or allowed_tuple, phys, smt)


def set_process_tree_affinity(pid: int, cpus: set[int]) -> int:
    if not hasattr(os, "sched_setaffinity"):
        return 0
    try:
        tids = [int(e.name) for e in Path(f"/proc/{pid}/task").iterdir() if e.name.isdigit()]
    except OSError:
        tids = []
    pinned = 0
    for tid in tids or [pid]:
        try:
            os.sched_setaffinity(tid, cpus)
            pinned += 1
        except OSError:
            pass
    if pinned == 0 and tids:
        try:
            os.sched_setaffinity(pid, cpus)
            return 1
        except OSError:
            pass
    return pinned


def resolve_lean_sysroot(project_dir: str, env: dict[str, str]) -> str:
    if (existing := env.get("LEAN_SYSROOT")) and os.path.isdir(existing):
        return os.path.realpath(existing)
    try:
        p = subprocess.run(["lean", "--print-prefix"], cwd=project_dir, env=env, capture_output=True, text=True, timeout=10, check=True)
        if os.path.isdir(out := p.stdout.strip()):
            return os.path.realpath(out)
    except (OSError, subprocess.SubprocessError):
        pass
    return ""


def resolve_lake_env_once(project_dir: str, *, allowlist_only: bool = True) -> dict[str, str]:
    try:
        p0 = subprocess.run(["lake", "env", "env", "-0"], cwd=project_dir, capture_output=True, timeout=30, check=True)
        entries = [x.decode("utf-8", errors="surrogateescape") for x in p0.stdout.split(b"\0") if b"=" in x]
    except (OSError, subprocess.SubprocessError):
        p = subprocess.run(["lake", "env", "printenv"], cwd=project_dir, capture_output=True, text=True, timeout=30, check=True)
        entries = [ln for ln in p.stdout.splitlines() if "=" in ln]
    raw_env = dict(item.split("=", 1) for item in entries)
    env = {k: v for k, v in raw_env.items() if k in ALLOWED_BASE_ENV_KEYS or k.startswith("MIMALLOC_")} if allowlist_only else raw_env
    if "LEAN_PATH" in env:
        parts = [os.path.realpath(p) if os.path.exists(p) else p for e in env["LEAN_PATH"].split(":") if e for p in (e if os.path.isabs(e) else os.path.join(project_dir, e),)]
        env["LEAN_PATH"] = ":".join(dict.fromkeys(parts))
    if sysroot := resolve_lean_sysroot(project_dir, env):
        env["LEAN_SYSROOT"] = sysroot
        if os.path.isdir(tc_bin := os.path.join(sysroot, "bin")):
            env["PATH"] = ":".join(dict.fromkeys([tc_bin, *(p for p in env.get("PATH", "").split(":") if p)]))
    return env


def resolve_dynlib_paths(raw_spec: str, project_dir: str, *, expected_githash: str | None = None) -> tuple[list[str], bool]:
    if not (entries := [p.strip() for p in raw_spec.split(":") if p.strip()]):
        return [], True
    mathlib_rev, out, seen, all_valid = read_manifest_mathlib_rev(project_dir), [], set(), True
    for raw in entries:
        joined = raw if os.path.isabs(raw) else os.path.join(project_dir, raw)
        if not os.path.isfile(joined):
            all_valid = False
            continue
        if (canon := os.path.realpath(joined)) in seen:
            continue
        if (meta_p := Path(canon + ".meta.json")).is_file():
            try:
                meta = json.loads(meta_p.read_text(encoding="utf-8"))
                if (expected_githash and meta.get("lean_githash") and meta["lean_githash"] != expected_githash) or (mathlib_rev and meta.get("mathlib_rev") and meta["mathlib_rev"] != mathlib_rev):
                    all_valid = False
                    continue
            except (OSError, json.JSONDecodeError):
                all_valid = False
                continue
        seen.add(canon)
        out.append(canon)
    return out, all_valid and bool(out)


def compute_dynlib_fingerprint(paths: list[str]) -> str | None:
    if not (existing := [os.path.realpath(p) for p in paths if p and os.path.isfile(p)]):
        return None
    h = hashlib.blake2b(digest_size=12)
    for p in existing:
        if (d := file_digest(p, digest_size=32)) is None:
            return None
        h.update(os.path.basename(p).encode("utf-8") + d)
    return h.hexdigest()


def _probe_ndjson_live(
    repl_bin: str, env: dict[str, str], project_dir: str, *, dynlib_paths: list[str] | None = None,
    expect_ephemeral: bool = False, expect_rid: bool = False, expect_heartbeats: bool = False,
    expect_failure_goals: bool = False, expect_stats: bool = False, expect_cancel_fd: bool = False,
) -> tuple[bool, bool, bool, bool, bool, bool, bool]:
    probe_env = {k: v for k, v in env.items() if k not in ("LEAN_REPL_CANCEL_FD", "LEAN_SERVER_PRECOMPILED_SO")}
    cmd = [repl_bin, "--ndjson", *(x for p in (dynlib_paths or []) for x in ("--load-dynlib", p))]
    c_r = c_w = None
    pass_fds: tuple[int, ...] = ()
    proc: subprocess.Popen[str] | None = None
    try:
        if expect_cancel_fd:
            try:
                c_r, c_w = os.pipe()
                os.set_inheritable(c_r, True)
                probe_env["LEAN_REPL_CANCEL_FD"], pass_fds = str(c_r), (c_r,)
            except OSError:
                c_r = c_w = None
        proc = subprocess.Popen(cmd, cwd=project_dir, env=probe_env, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, bufsize=1, pass_fds=pass_fds)
        safe_close_fds(c_r)
        c_r, deadline = None, time.monotonic() + 10.0

        def exchange(obj: dict[str, Any]) -> dict[str, Any] | None:
            assert proc is not None and proc.stdin and proc.stdout
            try:
                proc.stdin.write(json.dumps(obj) + "\n")
                proc.stdin.flush()
                if (rem := deadline - time.monotonic()) <= 0 or not select.select([proc.stdout.fileno()], [], [], rem)[0]:
                    return None
                parsed = json.loads(ln) if (ln := proc.stdout.readline()) else None
                return parsed if isinstance(parsed, dict) else None
            except (OSError, json.JSONDecodeError):
                return None

        rid_opt = lambda s: {"rid": s} if expect_rid else {}
        r1 = exchange({"cmd": "def _probe1 : Nat := 1", **rid_opt("probe-1")})
        r2 = exchange({"cmd": "def _probe2 : Nat := 2", "env": 0, **rid_opt("probe-2"), **({"ephemeral": True} if expect_ephemeral else {}), **({"infotree": "failure_goals"} if expect_failure_goals else {})})
        if not (r1 and r2 and type(r1.get("env")) is int and type(r2.get("env")) is int):
            return (False,) * 7

        eph_ok = expect_ephemeral and r1["env"] == 0 and r2["env"] == 0
        if eph_ok and expect_stats and (rs := exchange({"stats": True, **rid_opt("probe-st")})) is not None and type(rs.get("cmdStatesSize")) is int and rs["cmdStatesSize"] != 1:
            eph_ok = False
        rid_ok = expect_rid and r1.get("rid") == "probe-1" and r2.get("rid") == "probe-2"
        hb_ok = expect_heartbeats and type(r1.get("heartbeats")) is int and type(r2.get("heartbeats")) is int
        fg_ok = expect_failure_goals and r2.get("infotree") == []
        if fg_ok:
            r3 = exchange({"cmd": "example : False := by trivial", "env": 0, "infotree": "failure_goals", **({"ephemeral": True} if eph_ok else {}), **rid_opt("probe-fg")})
            it = r3.get("infotree") if r3 else None
            goals = it[0]["node"].get("goalsBefore") if isinstance(it, list) and len(it) == 1 and isinstance(it[0], dict) and isinstance(it[0].get("node"), dict) else None
            fg_ok = isinstance(goals, list) and bool(goals)

        if proc.stdin:
            proc.stdin.close()
        safe_close_fds(c_w)
        c_w = None
        try:
            proc.wait(timeout=3.0)
        except subprocess.TimeoutExpired:
            proc.kill()
            proc.wait(timeout=2.0)
        stderr_txt = proc.stderr.read() if proc.stderr else ""
        return True, eph_ok, rid_ok, hb_ok, fg_ok, expect_cancel_fd and ("warning: cancel fd" not in stderr_txt), "warning: could not load" not in stderr_txt
    except (OSError, subprocess.SubprocessError):
        return (False,) * 7
    finally:
        safe_close_fds(c_r, c_w)
        if proc is not None:
            if proc.poll() is None:
                try:
                    proc.kill()
                    proc.wait(timeout=2.0)
                except (OSError, subprocess.SubprocessError):
                    pass
            for stream in (proc.stdin, proc.stdout, proc.stderr):
                if stream is not None:
                    try:
                        stream.close()
                    except OSError:
                        pass


def probe_repl_capabilities(repl_bin: str, env: dict[str, str], project_dir: str, *, dynlib_spec: str | None = None) -> ReplCapabilities:
    flags: dict[str, Any] = {}
    repro_mode = is_repro_profile()
    raw_dynlibs = env.get("LEAN_SERVER_PRECOMPILED_SO", "") if dynlib_spec is None else dynlib_spec
    dynlib_paths, dynlibs_valid = resolve_dynlib_paths(raw_dynlibs, project_dir) if (raw_dynlibs and not repro_mode) else ([], False)
    clean_env = {k: v for k, v in env.items() if k not in ("LEAN_REPL_CANCEL_FD", "LEAN_SERVER_PRECOMPILED_SO")}
    if repro_mode:
        clean_env.update(LEAN_SERVER_PROFILE="repro", LEAN_REPL_PREFIX_CACHE_DOCS="0")
    cap_cmd = [repl_bin, "--capabilities", *(x for p in (dynlib_paths if dynlibs_valid else []) for x in ("--load-dynlib", p))]

    try:
        p = subprocess.run(cap_cmd, cwd=project_dir, env=clean_env, input="", capture_output=True, text=True, timeout=5)
        out = (p.stdout or "").strip()
        if p.returncode == 0 and out.startswith("{") and isinstance(caps_obj := json.loads(out), dict) and caps_obj.get("repl_capabilities") is True:
            adv = {
                "ephemeral": bool(caps_obj.get("ephemeral")), "rid": bool(caps_obj.get("rid") or caps_obj.get("rid_echo")),
                "heartbeats": bool(caps_obj.get("heartbeats")), "cancel_fd": bool(caps_obj.get("cancel_fd")),
                "failure_goals": bool(caps_obj.get("failure_goals") or caps_obj.get("infotree_failure_goals")),
            }
            flags.update(
                load_dynlib=bool(caps_obj.get("load_dynlib")), leak_env=bool(caps_obj.get("leak_env")),
                fast_sorry_scan=bool(caps_obj.get("fast_sorry_scan") or caps_obj.get("fast_sorry_prefilter")),
                prefix_cache=(not repro_mode) and bool(caps_obj.get("prefix_cache")),
                sync_elab=bool(caps_obj.get("sync_elab")), deferred_drop=bool(caps_obj.get("deferred_drop")),
            )
            if dynlibs_valid and dynlib_paths and isinstance(gh := caps_obj.get("lean_githash"), str) and gh:
                dynlib_paths, dynlibs_valid = resolve_dynlib_paths(raw_dynlibs, project_dir, expected_githash=gh)
            loaded = caps_obj.get("loaded_dynlibs")
            caps_dl_ok = not repro_mode and flags["load_dynlib"] and dynlibs_valid and bool(dynlib_paths) and isinstance(loaded, list) and not caps_obj.get("failed_dynlibs") and all(dp in loaded for dp in dynlib_paths)
            if caps_obj.get("ndjson") is True:
                ndjson, eph, rid, hb, fg, cfd, dl_ok = _probe_ndjson_live(
                    repl_bin, clean_env, project_dir, dynlib_paths=dynlib_paths if caps_dl_ok else None,
                    expect_ephemeral=adv["ephemeral"], expect_rid=adv["rid"], expect_heartbeats=adv["heartbeats"],
                    expect_failure_goals=adv["failure_goals"], expect_stats=bool(caps_obj.get("stats")), expect_cancel_fd=adv["cancel_fd"],
                )
                flags.update(ndjson=ndjson, ephemeral=eph, rid=rid, heartbeats=hb, failure_goals=fg, cancel_fd=cfd)
            else:
                flags.update(adv)
                dl_ok = caps_dl_ok
            if caps_dl_ok and dl_ok and (sha := compute_dynlib_fingerprint(dynlib_paths)):
                flags.update(native_tactics=True, native_tactics_sha=sha)
    except (OSError, subprocess.SubprocessError, json.JSONDecodeError):
        pass

    try:
        sysroot = clean_env.get("LEAN_SYSROOT", "")
        cand_lean = os.path.join(sysroot, "bin", "lean") if sysroot else ""
        p_lean = subprocess.run([cand_lean if (cand_lean and os.path.isfile(cand_lean)) else "lean", "--help"], cwd=project_dir, env=clean_env, input="", capture_output=True, text=True, timeout=5)
        txt = f"{p_lean.stdout or ''}\n{p_lean.stderr or ''}"
        flags["native_header_snapshots"] = p_lean.returncode == 0 and "--incr-header-save" in txt and "--incr-load" in txt
    except (OSError, subprocess.SubprocessError):
        pass
    flags["bwrap_available"] = bool(shutil.which("bwrap"))
    return ReplCapabilities(**flags)


def build_bwrap_prefix(
    project_dir: str, repl_bin: str, lean_sysroot: str, lean_path: str = "", *,
    ld_library_path: str = "", extra_ro_paths: tuple[str, ...] | list[str] = (),
    unshare_pid: bool = True, bwrap_bin: str | None = None,
) -> list[str] | None:
    if not (bwrap := bwrap_bin or shutil.which("bwrap")):
        return None
    cmd = [bwrap, "--unshare-net", *(["--unshare-pid"] if unshare_pid else []), "--die-with-parent", "--new-session", "--proc", "/proc", "--dev", "/dev", "--tmpfs", "/tmp"]
    for sys_dir in ("/usr", "/lib", "/lib64", "/bin", "/etc/ld.so.cache", "/etc/ld.so.conf", "/etc/ld.so.conf.d"):
        if os.path.exists(sys_dir):
            cmd.extend(["--ro-bind", sys_dir, sys_dir])
    raw_paths = [lean_sysroot, os.path.dirname(os.path.realpath(repl_bin)), project_dir, *extra_ro_paths, *(e for v in (lean_path, ld_library_path) for e in v.split(":"))]
    for p in dict.fromkeys(os.path.realpath(r) for r in raw_paths if r and os.path.exists(r)):
        cmd.extend(["--ro-bind", p, p])
    return [*cmd, "--chdir", os.path.realpath(project_dir), "--"]


def get_repl_launch_spec(
    project_dir: str, repl_bin: str, *, lean_num_threads: int | None = 1, lean_import_workers: int | None = None,
    mimalloc_env: dict[str, str] | None = None, prefer_ndjson: bool = True, probe_capabilities: bool = True,
    stream_limit: int = DEFAULT_STREAM_READER_LIMIT, base_env: dict[str, str] | None = None,
    allowed_cpus: set[int] | None = None,
) -> ReplLaunchSpec:
    real_project = os.path.realpath(project_dir)
    real_repl = os.path.realpath(repl_bin) if os.path.exists(repl_bin) else repl_bin
    fp = compute_workspace_fingerprint(real_project, real_repl)
    env = dict(base_env) if base_env is not None else resolve_lake_env_once(real_project)
    if lean_num_threads is not None:
        env["LEAN_NUM_THREADS"] = str(lean_num_threads)
    if lean_import_workers is not None:
        env["LEAN_IMPORT_WORKERS"] = str(lean_import_workers)
    for mk, mv in DEFAULT_MIMALLOC_ENV.items():
        env.setdefault(mk, os.environ.get(mk, mv))
    if mimalloc_env:
        env.update({k: str(v) for k, v in mimalloc_env.items()})
    env.pop("LEAN_REPL_CANCEL_FD", None)
    repro_mode = is_repro_profile()
    prefix_disabled = repro_mode or os.environ.get("LEAN_SERVER_PREFIX_CACHE", "1").strip().lower() in _OFF_TOKENS
    for pk in ("LEAN_REPL_PREFIX_CACHE_DOCS", "LEAN_REPL_PREFIX_CACHE_RSS_MB"):
        if pk in os.environ:
            env.setdefault(pk, os.environ[pk])
    if repro_mode:
        env["LEAN_SERVER_PROFILE"] = "repro"
    if prefix_disabled:
        env["LEAN_REPL_PREFIX_CACHE_DOCS"] = "0"
    precompiled_so = os.environ.get("LEAN_SERVER_PRECOMPILED_SO", "").strip() or env.pop("LEAN_SERVER_PRECOMPILED_SO", "").strip()
    env.pop("LEAN_SERVER_PRECOMPILED_SO", None)

    exec_repl, repl_huge = (real_repl, False) if repro_mode else resolve_hugetext_path(real_repl, require_exec=True)
    if probe_capabilities:
        caps = probe_repl_capabilities(exec_repl, env, real_project, dynlib_spec="" if repro_mode else precompiled_so)
        if exec_repl != real_repl and not caps.ndjson:
            exec_repl, repl_huge = real_repl, False
            caps = probe_repl_capabilities(real_repl, env, real_project, dynlib_spec="" if repro_mode else precompiled_so)
    else:
        caps = ReplCapabilities()
    use_ndjson = prefer_ndjson and caps.ndjson
    arg_list: list[str] = ["--ndjson"] if use_ndjson else []
    if prefix_disabled and caps.prefix_cache:
        arg_list.extend(["--prefix-cache-docs", "0"])
        caps = replace(caps, prefix_cache=False)
    any_lib_huge = False
    if caps.native_tactics and precompiled_so and not repro_mode:
        resolved_libs, ok_libs = resolve_dynlib_paths(precompiled_so, real_project)
        for lib_p in (resolved_libs if ok_libs else ()):
            exec_lib, lib_huge = resolve_hugetext_path(lib_p, require_exec=False)
            arg_list.extend(["--load-dynlib", exec_lib])
            any_lib_huge = any_lib_huge or lib_huge
    return ReplLaunchSpec(
        project_dir=real_project, repl_bin=exec_repl, lean_toolchain=read_lean_toolchain(real_project),
        lean_sysroot=env.get("LEAN_SYSROOT", ""), workspace_fingerprint=fp, args=tuple(arg_list),
        env=env, protocol="ndjson" if use_ndjson else "pretty_double_newline", capabilities=caps,
        topology=discover_cpu_topology(allowed_cpus=allowed_cpus), stream_limit=min(max(stream_limit, 1024 * 1024), MAX_STREAM_READER_LIMIT),
        extra={"hugetext_active": bool(repl_huge or any_lib_huge), "repl_hugetext_active": bool(repl_huge), "canonical_repl_bin": real_repl},
    )
