"""Lean 4 / REPL runtime launch, capability probing, HugeText staging, and Linux OS helpers."""

from __future__ import annotations

from dataclasses import asdict, dataclass, field, replace
import hashlib
import json
import os
from pathlib import Path
import re
import select
import shutil
import subprocess
import sys
import time
from typing import Any

from .settings import get_env

DEFAULT_STREAM_READER_LIMIT = 16 * 1024 * 1024
MAX_STREAM_READER_LIMIT = 64 * 1024 * 1024
DEFAULT_HUGETEXT_DIR = "/opt/leanhuge"
REPRO_PROFILES = frozenset({"repro", "reproducible", "physical", "strict"})
ENV_OFF_TOKENS = frozenset({"", "0", "off", "false", "no", "none"})
ALLOWED_BASE_ENV_KEYS = ("PATH", "HOME", "USER", "LANG", "LC_ALL", "TMPDIR", "ELAN_HOME", "LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN_GITHASH", "LD_LIBRARY_PATH", "DYLD_LIBRARY_PATH", "LEAN_NUM_THREADS", "LEAN_IMPORT_WORKERS", "LEAN_REPL_PREFIX_CACHE_DOCS", "LEAN_REPL_PREFIX_CACHE_RSS_MB")
DEFAULT_MIMALLOC_ENV: dict[str, str] = {"MIMALLOC_ALLOW_THP": "1", "MIMALLOC_ALLOW_LARGE_OS_PAGES": "1", "MIMALLOC_EAGER_COMMIT": "1", "MIMALLOC_ARENA_EAGER_COMMIT": "1", "MIMALLOC_PURGE_DELAY": "5000", "MIMALLOC_PURGE_DECOMMITS": "1"}


def is_repro_profile(profile: str | None = None) -> bool:
    return ((get_env("LEAN_SERVER_PROFILE", "throughput") or "throughput") if profile is None else profile).strip().lower() in REPRO_PROFILES


def is_bwrap_requested() -> bool:
    return (
        (get_env("LEAN_SERVER_USE_BWRAP", "0") or "").strip().lower() in ("1", "true", "yes", "on")
        or (get_env("LEAN_SERVER_SANDBOX_MODE", "") or "").strip().lower() == "bwrap"
        or (get_env("SANDBOX_MODE", "") or "").strip().lower() == "bwrap"
    )


def close_fd(fd: int | None) -> None:
    if fd is not None:
        try:
            os.close(fd)
        except OSError:
            pass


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
    declarations: bool = False
    max_heartbeats: bool = False
    result_fd: bool = False
    patch_id: str | None = None
    lean_githash: str | None = None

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
        topo = {**asdict(self.topology), "physical_worker_cpus": list(self.topology.physical_worker_cpus), "smt_worker_cpus": list(self.topology.smt_worker_cpus)}
        return {"project_dir": self.project_dir, "repl_bin": self.repl_bin, "lean_toolchain": self.lean_toolchain, "lean_sysroot": self.lean_sysroot, "workspace_fingerprint": self.workspace_fingerprint, "args": list(self.args), "protocol": self.protocol, "capabilities": asdict(self.capabilities), "topology": topo, "tmpfs_active": self.tmpfs_active, "stream_limit": self.stream_limit}


def read_lean_toolchain(project_dir: str) -> str:
    tc = Path(project_dir) / "lean-toolchain"
    return tc.read_text(encoding="utf-8").strip() if tc.is_file() else (get_env("LEAN_SERVER_LEAN_VERSION", "unknown") or "unknown")


def read_manifest_mathlib_rev(project_dir: str) -> str | None:
    if (manifest := Path(project_dir) / "lake-manifest.json").is_file():
        try:
            for pkg in json.loads(manifest.read_text(encoding="utf-8")).get("packages") or []:
                if isinstance(pkg, dict) and pkg.get("name") == "mathlib" and isinstance(rev := pkg.get("rev"), str) and rev.strip():
                    return rev.strip()
        except (OSError, json.JSONDecodeError):
            pass
    return None


def read_git_head_sha(repo_hint: Path, *, max_up: int = 4) -> str | None:
    cur, git_dir = (repo_hint if repo_hint.is_dir() else repo_hint.parent), None
    for cand in (cur, *list(cur.parents)[:max_up]):
        if (dot := cand / ".git").is_dir():
            git_dir = dot
            break
        if dot.is_file():
            try:
                if (txt := dot.read_text(encoding="utf-8").strip()).startswith("gitdir:") and (res := (cand / txt.split(":", 1)[1].strip()).resolve()).is_dir():
                    git_dir = res
                    break
            except OSError:
                pass
    if git_dir is None or not (git_dir / "HEAD").is_file():
        return None
    try:
        head = (git_dir / "HEAD").read_text(encoding="utf-8").strip()
        if not head.startswith("ref:"):
            return head[:40] or None
        ref_rel = head.split(":", 1)[1].strip()
        if (git_dir / ref_rel).is_file():
            return (git_dir / ref_rel).read_text(encoding="utf-8").strip()[:40] or None
        if (git_dir / "packed-refs").is_file():
            for line in (git_dir / "packed-refs").read_text(encoding="utf-8", errors="replace").splitlines():
                if line and not line.startswith(("#", "^")) and len(parts := line.split()) >= 2 and parts[1] == ref_rel:
                    return parts[0][:40] or None
    except OSError:
        pass
    return None


def _file_content_digest(path: str, digest_size: int = 16) -> bytes | None:
    try:
        return hashlib.blake2b(Path(path).read_bytes(), digest_size=digest_size).digest()
    except OSError:
        return None


def compute_workspace_fingerprint(project_dir: str, repl_bin: str, *, patch_id: str | None = None, lean_githash: str | None = None) -> str:
    h = hashlib.blake2b(digest_size=12)
    h.update(read_lean_toolchain(project_dir).encode("utf-8"))
    for rel in ("lake-manifest.json", "lakefile.lean", "lakefile.toml"):
        if (p := Path(project_dir) / rel).is_file():
            h.update(rel.encode("utf-8") + p.read_bytes())
    real_repl = os.path.realpath(repl_bin) if os.path.exists(repl_bin) else repl_bin
    h.update(b"exec_b2b:" + repl_dig if (repl_dig := _file_content_digest(real_repl, digest_size=16)) is not None else real_repl.encode("utf-8"))
    for tag, val in ((b"patch_id:", patch_id), (b"lean_githash:", lean_githash)):
        if val:
            h.update(tag + val.encode("utf-8"))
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


def _verify_dual_sidecar(sidecar: Path, d_src_hex: str, d_cand_hex: str) -> bool:
    try:
        parts = sidecar.read_text(encoding="ascii").strip().lower().split()
        return len(parts) == 2 and parts[0] == d_src_hex and parts[1] == d_cand_hex
    except (OSError, UnicodeDecodeError):
        return False


def _verify_sidecar_pair(sidecar: Path, real_src: str, cand: str) -> bool:
    if (d_src := _file_content_digest(real_src)) is None or (d_cand := _file_content_digest(cand)) is None:
        return False
    return _verify_dual_sidecar(sidecar, d_src.hex(), d_cand.hex())


def _is_staged_ok(cand: str, real_src: str, mode_flag: int) -> bool:
    if not (os.path.isfile(cand) and os.access(cand, mode_flag)):
        return False
    if (sidecar := Path(f"{cand}.src_b2b")).is_file():
        return _verify_sidecar_pair(sidecar, real_src, cand)
    if (d_src := _file_content_digest(real_src)) is None or (d_cand := _file_content_digest(cand)) is None:
        return False
    try:
        return os.stat(real_src).st_size == os.stat(cand).st_size and d_src == d_cand
    except OSError:
        return False


def resolve_hugetext_path(source_path: str, hugetext_dir: str | None = None, *, require_exec: bool = False) -> tuple[str, bool]:
    if not os.path.isfile(source_path):
        return source_path, False
    real_src = os.path.realpath(source_path)
    if require_exec and hugetext_dir is None and (exp := (get_env("LEAN_SERVER_HUGETEXT_REPL", "") or "").strip()).lower() not in ENV_OFF_TOKENS and os.path.isfile(exp) and os.access(exp, os.R_OK | os.X_OK):
        real_exp = os.path.realpath(exp)
        if (exp_sc := Path(f"{real_exp}.src_b2b")).is_file() and not _verify_sidecar_pair(exp_sc, real_src, real_exp):
            return source_path, False
        return real_exp, True
    explicit_env = get_env("LEAN_SERVER_HUGETEXT_DIR")
    raw_dir = ((explicit_env if explicit_env is not None else DEFAULT_HUGETEXT_DIR) if hugetext_dir is None else hugetext_dir).strip()
    if raw_dir.lower() in ENV_OFF_TOKENS or not os.path.isdir(raw_dir):
        return source_path, False
    hdir = os.path.realpath(raw_dir)
    if hdir in (os.path.dirname(real_src), os.path.dirname(os.path.dirname(real_src))):
        return real_src, True
    if (src_dig := _file_content_digest(real_src, digest_size=16)) is None:
        return source_path, False
    src_hex, fname = src_dig.hex(), os.path.basename(real_src)
    ca_dir = os.path.join(hdir, src_hex[:16])
    ca_cand, mode_flag = os.path.join(ca_dir, fname), os.R_OK | (os.X_OK if require_exec else 0)
    for cand in (ca_cand, os.path.join(hdir, fname)):
        if _is_staged_ok(cand, real_src, mode_flag):
            return cand, True

    is_tmpfs = False
    if hugetext_dir is None and explicit_env is None and (mounts := Path("/proc/mounts")).is_file():
        best_mp, best_fs = "", ""
        try:
            for ln in mounts.read_text(encoding="utf-8", errors="replace").splitlines():
                if len(parts := ln.split()) >= 3 and (hdir == (mp := parts[1].replace("\\040", " ")) or hdir.startswith(mp.rstrip("/") + "/")) and len(mp) >= len(best_mp):
                    best_mp, best_fs = mp, parts[2]
            is_tmpfs = best_fs in ("tmpfs", "hugetlbfs")
        except OSError:
            pass
    if (get_env("LEAN_SERVER_HUGETEXT_AUTO_STAGE", "1") or "1").strip().lower() in ENV_OFF_TOKENS or not ((hugetext_dir is not None or explicit_env is not None or is_tmpfs) and os.access(hdir, os.W_OK)):
        return source_path, False

    tmp_cand, tmp_sc = f"{ca_cand}.{os.getpid()}.tmp", f"{ca_cand}.{os.getpid()}.src_b2b.tmp"
    try:
        os.makedirs(ca_dir, exist_ok=True)
        shutil.copyfile(real_src, tmp_cand)
        os.chmod(tmp_cand, (os.stat(real_src).st_mode & 0o777) | (0o111 if require_exec else 0o444))
        Path(tmp_sc).write_text(f"{src_hex} {src_hex}\n", encoding="ascii")
        os.replace(tmp_cand, ca_cand)
        os.replace(tmp_sc, Path(f"{ca_cand}.src_b2b"))
        if _is_staged_ok(ca_cand, real_src, mode_flag):
            return ca_cand, True
    except OSError:
        pass
    finally:
        Path(tmp_cand).unlink(missing_ok=True)
        Path(tmp_sc).unlink(missing_ok=True)
    return source_path, False


def parse_cpu_list(spec: str) -> list[int]:
    out: set[int] = set()
    for part in (p.strip() for p in spec.split(",") if p.strip()):
        lo, hi = part.split("-", 1) if "-" in part else (part, part)
        out.update(range(int(lo), int(hi) + 1))
    return sorted(out)


def discover_cpu_topology(sysfs_cpu_root: str = "/sys/devices/system/cpu", allowed_cpus: set[int] | None = None, fallback_cpu_count: int | None = None) -> CpuTopologyPlan:
    root = Path(sysfs_cpu_root)
    of = root / "online"
    online = parse_cpu_list(of.read_text(encoding="utf-8")) if of.is_file() else list(range(fallback_cpu_count or os.cpu_count() or 1))
    if allowed_cpus is None and hasattr(os, "sched_getaffinity") and sysfs_cpu_root == "/sys/devices/system/cpu":
        try:
            allowed_cpus = set(os.sched_getaffinity(0))
        except OSError:
            pass
    if allowed_cpus is not None:
        online = [c for c in online if c in allowed_cpus] or sorted(allowed_cpus)
    online_set = set(online := online or [0])

    core_groups, cpu_to_l3 = {}, {}
    for cpu in online:
        tsib, l3 = root / f"cpu{cpu}" / "topology" / "thread_siblings_list", root / f"cpu{cpu}" / "cache" / "index3" / "shared_cpu_list"
        sibs = (tuple(c for c in parse_cpu_list(tsib.read_text(encoding="utf-8")) if c in online_set) if tsib.is_file() else ()) or (cpu,)
        core_groups[sibs], cpu_to_l3[cpu] = list(sibs), (tuple(parse_cpu_list(l3.read_text(encoding="utf-8"))) if l3.is_file() else (0,))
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


def collect_descendant_pids(root_pid: int) -> list[int]:
    if root_pid <= 0 or sys.platform != "linux":
        return [] if root_pid <= 0 else [root_pid]
    seen, seen_set, queue = [root_pid], {root_pid}, [root_pid]
    while queue:
        try:
            entries = list(Path(f"/proc/{queue.pop()}/task").iterdir())
        except OSError:
            continue
        for tid_dir in (e for e in entries if e.name.isdigit()):
            try:
                for tok in (tid_dir / "children").read_text(encoding="ascii").split():
                    if tok.isdigit() and (cpid := int(tok)) > 0 and cpid not in seen_set:
                        seen_set.add(cpid)
                        seen.append(cpid)
                        queue.append(cpid)
            except OSError:
                pass
    return seen


def set_process_tree_affinity(pid: int, cpus: set[int]) -> int:
    if not hasattr(os, "sched_setaffinity"):
        return 0

    def _pin(tid: int) -> int:
        try:
            os.sched_setaffinity(tid, cpus)
            return 1
        except OSError:
            return 0

    pinned = 0
    for target_pid in collect_descendant_pids(pid):
        try:
            tids = [int(e.name) for e in Path(f"/proc/{target_pid}/task").iterdir() if e.name.isdigit()]
        except OSError:
            tids = []
        sub = sum(_pin(tid) for tid in (tids or [target_pid]))
        pinned += sub if (sub > 0 or not tids) else _pin(target_pid)
    return pinned


def resolve_lake_env_once(project_dir: str, *, allowlist_only: bool = True) -> dict[str, str]:
    raw_env: dict[str, str] = {}
    try:
        for item in subprocess.run(["lake", "env", "env", "-0"], cwd=project_dir, capture_output=True, timeout=30, check=True).stdout.split(b"\0"):
            if b"=" in item:
                kb, vb = item.split(b"=", 1)
                raw_env[kb.decode("utf-8", errors="surrogateescape")] = vb.decode("utf-8", errors="surrogateescape")
    except (OSError, subprocess.SubprocessError):
        raw_env = dict(ln.split("=", 1) for ln in subprocess.run(["lake", "env", "printenv"], cwd=project_dir, capture_output=True, text=True, timeout=30, check=True).stdout.splitlines() if "=" in ln)
    env = {k: v for k, v in raw_env.items() if k in ALLOWED_BASE_ENV_KEYS or k.startswith("MIMALLOC_")} if allowlist_only else raw_env
    if "LEAN_PATH" in env:
        env["LEAN_PATH"] = ":".join(dict.fromkeys(os.path.realpath(p) if os.path.exists(p) else p for entry in env["LEAN_PATH"].split(":") if entry for p in (entry if os.path.isabs(entry) else os.path.join(project_dir, entry),)))
    sysroot = env.get("LEAN_SYSROOT", "")
    if not (sysroot and os.path.isdir(sysroot)):
        try:
            out_sr = subprocess.run(["lean", "--print-prefix"], cwd=project_dir, env=env, capture_output=True, text=True, timeout=10, check=True).stdout.strip()
            sysroot = out_sr if os.path.isdir(out_sr) else ""
        except (OSError, subprocess.SubprocessError):
            sysroot = ""
    if sysroot:
        env["LEAN_SYSROOT"] = sysroot = os.path.realpath(sysroot)
        if os.path.isdir(tc_bin := os.path.join(sysroot, "bin")):
            env["PATH"] = ":".join(dict.fromkeys([tc_bin, *(p for p in env.get("PATH", "").split(":") if p)]))
    return env


def resolve_dynlib_paths(raw_spec: str, project_dir: str, *, expected_githash: str | None = None) -> tuple[list[str], bool]:
    if not (entries := [p.strip() for p in raw_spec.split(":") if p.strip()]):
        return [], True
    proj = Path(project_dir)
    mathlib_rev = read_manifest_mathlib_rev(project_dir) or (read_git_head_sha(proj, max_up=0) if ((proj / "Mathlib.lean").is_file() or proj.name.lower().startswith("mathlib")) else None)
    out, seen, all_valid = [], set(), True
    for raw in entries:
        joined = raw if os.path.isabs(raw) else (cand if os.path.isfile(cand := os.path.join(project_dir, raw)) else os.path.abspath(raw))
        if not os.path.isfile(joined):
            all_valid = False
            continue
        if (canon := os.path.realpath(joined)) in seen:
            continue
        if (meta_p := Path(canon + ".meta.json")).is_file():
            try:
                meta = json.loads(meta_p.read_text(encoding="utf-8"))
                exp_sha = meta.get("sha256")
                if (expected_githash and meta.get("lean_githash") and meta["lean_githash"] != expected_githash) or (mathlib_rev and meta.get("mathlib_rev") and meta["mathlib_rev"] != mathlib_rev) or (isinstance(exp_sha, str) and bool(exp_sha.strip()) and hashlib.sha256(Path(canon).read_bytes()).hexdigest().lower() != exp_sha.strip().lower()):
                    all_valid = False
                    continue
            except (OSError, json.JSONDecodeError):
                all_valid = False
                continue
        seen.add(canon)
        out.append(canon)
    return out, all_valid and bool(out)


def _stop_proc(proc: subprocess.Popen[str] | None, *, wait_s: float = 0.0, close_streams: bool = False) -> None:
    if proc is None:
        return
    try:
        if wait_s > 0:
            proc.wait(timeout=wait_s)
    except subprocess.TimeoutExpired:
        pass
    if proc.poll() is None:
        try:
            proc.kill()
            proc.wait(timeout=2.0)
        except (OSError, subprocess.SubprocessError):
            pass
    for s in ((proc.stdin, proc.stdout, proc.stderr) if close_streams else ()):
        if s is not None:
            try:
                s.close()
            except OSError:
                pass


def _probe_ndjson_live(repl_bin: str, env: dict[str, str], project_dir: str, *, dynlib_paths: list[str] | None = None, expect_ephemeral: bool = False, expect_rid: bool = False, expect_heartbeats: bool = False, expect_failure_goals: bool = False, expect_stats: bool = False, expect_cancel_fd: bool = False) -> tuple[bool, bool, bool, bool, bool, bool, bool]:
    probe_env = {k: v for k, v in env.items() if k not in ("LEAN_REPL_CANCEL_FD", "LEAN_SERVER_PRECOMPILED_SO")}
    cmd = [repl_bin, "--ndjson", *(x for p in (dynlib_paths or []) for x in ("--load-dynlib", p))]
    c_r = c_w = proc = None
    pass_fds: tuple[int, ...] = ()
    try:
        if expect_cancel_fd:
            try:
                c_r, c_w = os.pipe()
                os.set_inheritable(c_r, True)
                probe_env["LEAN_REPL_CANCEL_FD"], pass_fds = str(c_r), (c_r,)
            except OSError:
                c_r = c_w = None
        proc = subprocess.Popen(cmd, cwd=project_dir, env=probe_env, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, bufsize=1, pass_fds=pass_fds)
        close_fd(c_r)
        c_r, deadline = None, time.monotonic() + 10.0

        def exchange(obj: dict[str, Any]) -> dict[str, Any] | None:
            assert proc is not None and proc.stdin and proc.stdout
            try:
                proc.stdin.write(json.dumps(obj) + "\n")
                proc.stdin.flush()
                if (rem := deadline - time.monotonic()) <= 0 or not select.select([proc.stdout.fileno()], [], [], rem)[0]:
                    return None
                return parsed if isinstance(parsed := (json.loads(ln) if (ln := proc.stdout.readline()) else None), dict) else None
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
            fg_ok = bool(isinstance(it, list) and len(it) == 1 and isinstance(it[0], dict) and isinstance(it[0].get("node"), dict) and isinstance(it[0]["node"].get("goalsBefore"), list) and it[0]["node"]["goalsBefore"])
        if proc.stdin:
            proc.stdin.close()
        close_fd(c_w)
        c_w = None
        _stop_proc(proc, wait_s=3.0)
        stderr_txt = proc.stderr.read() if proc.stderr else ""
        return True, eph_ok, rid_ok, hb_ok, fg_ok, expect_cancel_fd and ("warning: cancel fd" not in stderr_txt), "warning: could not load" not in stderr_txt
    except (OSError, subprocess.SubprocessError):
        return (False,) * 7
    finally:
        close_fd(c_r)
        close_fd(c_w)
        _stop_proc(proc, close_streams=True)


def resolve_native_tactics_spec(project_dir: str, env: dict[str, str] | None = None) -> str:
    if is_repro_profile() or (mode := (get_env("LEAN_SERVER_NATIVE_TACTICS", "auto") or "auto").strip().lower()) in ENV_OFF_TOKENS:
        return ""
    if explicit := ((get_env("LEAN_SERVER_PRECOMPILED_SO", "") or "").strip() or (str(env.get("LEAN_SERVER_PRECOMPILED_SO", "") or "").strip() if env else "")):
        return explicit
    if mode not in ("auto", "1", "true", "on", "yes") or not (raw_dir := (get_env("LEAN_SERVER_PRECOMPILED_SO_DIR", "native_tactics") or "native_tactics").strip()):
        return ""
    proj = Path(project_dir).resolve()
    search_dirs = [Path(raw_dir)] if os.path.isabs(raw_dir) else [proj.parent / raw_dir, proj / raw_dir]
    for cand in sorted((p for d in search_dirs if d.is_dir() for p in d.glob("libmathlib_tactics_*.so") if p.is_file()), key=lambda p: p.stat().st_mtime_ns if p.exists() else 0, reverse=True):
        resolved, ok = resolve_dynlib_paths(str(cand), project_dir)
        if ok and resolved:
            return resolved[0]
    return ""


def probe_repl_capabilities(repl_bin: str, env: dict[str, str], project_dir: str, *, dynlib_spec: str | None = None) -> ReplCapabilities:
    flags: dict[str, Any] = {"bwrap_available": bool(shutil.which("bwrap"))}
    repro_mode = is_repro_profile()
    raw_dynlibs = resolve_native_tactics_spec(project_dir, env) if dynlib_spec is None else dynlib_spec
    dynlib_paths, dynlibs_valid = resolve_dynlib_paths(raw_dynlibs, project_dir) if (raw_dynlibs and not repro_mode) else ([], False)
    clean_env = {k: v for k, v in env.items() if k not in ("LEAN_REPL_CANCEL_FD", "LEAN_REPL_RESULT_FD", "LEAN_SERVER_PRECOMPILED_SO")}
    if repro_mode:
        clean_env.update(LEAN_SERVER_PROFILE="repro", LEAN_REPL_PREFIX_CACHE_DOCS="0")
    cap_cmd = [repl_bin, "--capabilities", *(x for p in (dynlib_paths if dynlibs_valid else []) for x in ("--load-dynlib", p))]
    try:
        p = subprocess.run(cap_cmd, cwd=project_dir, env=clean_env, input="", capture_output=True, text=True, timeout=5)
        if p.returncode == 0 and (out := (p.stdout or "").strip()).startswith("{") and isinstance(c := json.loads(out), dict) and c.get("repl_capabilities") is True:
            adv = {"ephemeral": bool(c.get("ephemeral")), "rid": bool(c.get("rid") or c.get("rid_echo")), "heartbeats": bool(c.get("heartbeats")), "failure_goals": bool(c.get("failure_goals") or c.get("infotree_failure_goals")), "cancel_fd": bool(c.get("cancel_fd"))}
            str_opt = lambda v: str(v).strip() if isinstance(v, str) and v.strip() else None
            flags.update(load_dynlib=bool(c.get("load_dynlib")), fast_sorry_scan=bool(c.get("fast_sorry_scan") or c.get("fast_sorry_prefilter")), leak_env=bool(c.get("leak_env")), prefix_cache=(not repro_mode) and bool(c.get("prefix_cache")), sync_elab=bool(c.get("sync_elab")), deferred_drop=bool(c.get("deferred_drop")), declarations=bool(c.get("declarations")), max_heartbeats=bool(c.get("maxHeartbeats") or c.get("max_heartbeats")), result_fd=bool(c.get("resultFd") or c.get("result_fd")), patch_id=str_opt(c.get("patchId") or c.get("patch_id")), lean_githash=str_opt(c.get("lean_githash")))
            if dynlibs_valid and dynlib_paths and flags["lean_githash"]:
                dynlib_paths, dynlibs_valid = resolve_dynlib_paths(raw_dynlibs, project_dir, expected_githash=flags["lean_githash"])
            loaded_list = c.get("loaded_dynlibs")
            caps_dl_ok = not repro_mode and flags["load_dynlib"] and dynlibs_valid and bool(dynlib_paths) and isinstance(loaded_list, list) and not c.get("failed_dynlibs") and all(dp in loaded_list for dp in dynlib_paths)
            if c.get("ndjson") is True:
                ndjson, eph, rid, hb, fg, cfd, dl_ok = _probe_ndjson_live(repl_bin, clean_env, project_dir, dynlib_paths=dynlib_paths if caps_dl_ok else None, expect_ephemeral=adv["ephemeral"], expect_rid=adv["rid"], expect_heartbeats=adv["heartbeats"], expect_failure_goals=adv["failure_goals"], expect_stats=bool(c.get("stats")), expect_cancel_fd=adv["cancel_fd"])
                flags.update(ndjson=ndjson, ephemeral=eph, rid=rid, heartbeats=hb, failure_goals=fg, cancel_fd=cfd)
            else:
                flags.update(adv)
                dl_ok = caps_dl_ok
            if caps_dl_ok and dl_ok:
                digests = [(_file_content_digest(dp, digest_size=32), os.path.basename(dp)) for dp in dynlib_paths if os.path.isfile(dp)]
                if digests and all(d is not None for d, _ in digests):
                    h = hashlib.blake2b(digest_size=12)
                    for d, bname in digests:
                        h.update(bname.encode("utf-8") + (d or b""))
                    flags["native_tactics"], flags["native_tactics_sha"] = True, h.hexdigest()
    except (OSError, subprocess.SubprocessError, json.JSONDecodeError):
        pass
    return ReplCapabilities(**flags)


def build_bwrap_prefix(project_dir: str, repl_bin: str, lean_sysroot: str, lean_path: str = "", *, ld_library_path: str = "", extra_ro_paths: tuple[str, ...] | list[str] = (), unshare_pid: bool = True, tmpfs_size_bytes: int = 268435456, bwrap_bin: str | None = None) -> list[str] | None:
    if not (bwrap := bwrap_bin or shutil.which("bwrap")):
        return None
    cmd = [bwrap, "--unshare-net", *(["--unshare-pid"] if unshare_pid else []), "--die-with-parent", "--new-session", "--cap-drop", "ALL", "--proc", "/proc", "--dev", "/dev", "--size", str(max(16 * 1024 * 1024, int(tmpfs_size_bytes))), "--tmpfs", "/tmp"]
    for sdir in (d for d in ("/usr", "/lib", "/lib64", "/bin", "/etc/ld.so.cache", "/etc/ld.so.conf", "/etc/ld.so.conf.d") if os.path.exists(d)):
        cmd.extend(["--ro-bind", sdir, sdir])
    raw_paths = [lean_sysroot, os.path.dirname(os.path.realpath(repl_bin)), project_dir, *extra_ro_paths, *(e for v in (lean_path, ld_library_path) for e in v.split(":"))]
    for p in dict.fromkeys(os.path.realpath(r) for r in raw_paths if r and os.path.exists(r)):
        cmd.extend(["--ro-bind", p, p])
    return [*cmd, "--chdir", os.path.realpath(project_dir), "--"]


def get_repl_launch_spec(project_dir: str, repl_bin: str, *, lean_num_threads: int | None = 1, lean_import_workers: int | None = None, mimalloc_env: dict[str, str] | None = None, prefer_ndjson: bool = True, probe_capabilities: bool = True, stream_limit: int = DEFAULT_STREAM_READER_LIMIT, base_env: dict[str, str] | None = None) -> ReplLaunchSpec:
    real_project, real_repl = os.path.realpath(project_dir), (os.path.realpath(repl_bin) if os.path.exists(repl_bin) else repl_bin)
    env = dict(base_env) if base_env is not None else resolve_lake_env_once(real_project)
    if lean_num_threads is not None:
        env["LEAN_NUM_THREADS"] = str(lean_num_threads)
    if lean_import_workers is not None:
        env["LEAN_IMPORT_WORKERS"] = str(lean_import_workers)
    for mk, mv in DEFAULT_MIMALLOC_ENV.items():
        env.setdefault(mk, get_env(mk, mv) or mv)
    if mimalloc_env:
        env.update({k: str(v) for k, v in mimalloc_env.items()})
    for drop_k in ("LEAN_REPL_CANCEL_FD", "LEAN_REPL_RESULT_FD"):
        env.pop(drop_k, None)
    repro_mode = is_repro_profile()
    prefix_disabled = repro_mode or (get_env("LEAN_SERVER_PREFIX_CACHE", "1") or "1").strip().lower() in ENV_OFF_TOKENS
    for pk in ("LEAN_REPL_PREFIX_CACHE_DOCS", "LEAN_REPL_PREFIX_CACHE_RSS_MB"):
        if (pv := get_env(pk)) is not None:
            env.setdefault(pk, pv)
    if repro_mode:
        env["LEAN_SERVER_PROFILE"] = "repro"
    if prefix_disabled:
        env["LEAN_REPL_PREFIX_CACHE_DOCS"] = "0"
    precompiled_so = resolve_native_tactics_spec(real_project, env)
    env.pop("LEAN_SERVER_PRECOMPILED_SO", None)

    exec_repl, repl_huge = (real_repl, False) if repro_mode else resolve_hugetext_path(real_repl, require_exec=True)
    dyn_spec = "" if repro_mode else precompiled_so
    if probe_capabilities:
        caps = probe_repl_capabilities(exec_repl, env, real_project, dynlib_spec=dyn_spec)
        if exec_repl != real_repl and not caps.ndjson:
            exec_repl, repl_huge = real_repl, False
            caps = probe_repl_capabilities(real_repl, env, real_project, dynlib_spec=dyn_spec)
    else:
        caps = ReplCapabilities()
    exec_b2b = dig.hex() if (dig := _file_content_digest(exec_repl, digest_size=16)) is not None else ""
    fp = compute_workspace_fingerprint(real_project, exec_repl, patch_id=caps.patch_id, lean_githash=caps.lean_githash)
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
        project_dir=real_project, repl_bin=exec_repl, lean_toolchain=read_lean_toolchain(real_project), lean_sysroot=env.get("LEAN_SYSROOT", ""),
        workspace_fingerprint=fp, args=tuple(arg_list), env=env, protocol="ndjson" if use_ndjson else "pretty_double_newline",
        capabilities=caps, topology=discover_cpu_topology(), stream_limit=min(max(stream_limit, 1024 * 1024), MAX_STREAM_READER_LIMIT),
        extra={"hugetext_active": bool(repl_huge or any_lib_huge), "repl_hugetext_active": bool(repl_huge), "canonical_repl_bin": real_repl, "exec_b2b": exec_b2b, "patch_id": caps.patch_id or ""},
    )


def read_proc_smaps_kb(pid: int) -> dict[str, int]:
    try:
        return {m.group(1): int(m.group(2)) for line in Path(f"/proc/{pid}/smaps_rollup").read_text(encoding="ascii").splitlines() if (m := re.match(r"^([A-Za-z_]+):\s+(\d+)\s+kB", line))}
    except OSError:
        return {}
