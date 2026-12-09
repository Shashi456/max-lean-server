#!/usr/bin/env python3
"""
Linux VM resource telemetry collector for Lean verification server benchmarks.

Collects directly from /proc (no psutil/external dependencies required):
  - Host CPU utilization % (total, user, system, iowait) from /proc/stat deltas
  - Host RAM (total, available, used, cached, swap) from /proc/meminfo
  - Linux KSM stats from /sys/kernel/mm/ksm/ (if enabled)
  - Per-process & aggregated RSS and PSS (MB / GB) from /proc/<pid>/smaps_rollup
    (falling back to /proc/<pid>/status VmRSS if smaps_rollup is restricted),
    separating Lean REPL worker processes from HTTP server / Python processes.
  - Zombie / defunct REPL process count (for leak detection after timeout tests).

On non-Linux platforms (e.g., macOS local dry-run), degrades gracefully and returns
lightweight local host stats without crashing.
"""

from __future__ import annotations

import os
import platform
import re
import statistics
import subprocess
import threading
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple


IS_LINUX = platform.system().lower() == "linux"

# Patterns to classify Lean server vs REPL worker processes by /proc/<pid>/cmdline
REPL_PROC_PATTERNS = (
    "/.lake/build/bin/repl",
    "/bin/repl",
    "lake env repl",
    " repl",
    "lean --server",
    "lean --worker",
)
SERVER_PROC_PATTERNS = (
    "uvicorn",
    "gunicorn",
    "kimina",
    "lean_server",
    "fastapi",
    "prism",
    "hypercorn",
    "granian",
)


@dataclass
class WorkerProcMem:
    pid: int
    role: str  # "repl" | "server"
    rss_mb: float
    pss_mb: Optional[float]
    shared_clean_mb: Optional[float]
    private_dirty_mb: Optional[float]
    state: str
    cmd_short: str


@dataclass
class TelemetrySample:
    ts: float
    cpu_total_pct: Optional[float]
    cpu_user_pct: Optional[float]
    cpu_sys_pct: Optional[float]
    cpu_iowait_pct: Optional[float]
    mem_total_gb: float
    mem_used_gb: float
    mem_available_gb: float
    mem_cached_gb: float
    swap_used_gb: float
    repl_count: int
    zombie_repl_count: int
    server_proc_count: int
    repl_total_rss_gb: float
    repl_total_pss_gb: Optional[float]
    server_total_rss_gb: float
    server_total_pss_gb: Optional[float]
    total_stack_rss_gb: float
    total_stack_pss_gb: Optional[float]
    per_worker_rss_mb_mean: Optional[float]
    per_worker_rss_mb_max: Optional[float]
    per_worker_pss_mb_mean: Optional[float]
    per_worker_pss_mb_max: Optional[float]
    ksm_pages_sharing: Optional[int] = None


def _read_text(path: str) -> Optional[str]:
    try:
        return Path(path).read_text(encoding="utf-8", errors="replace")
    except OSError:
        return None


def read_cpu_times() -> Optional[Tuple[int, int, int, int, int]]:
    """Return (user+nice, system+irq+softirq, idle, iowait, total) jiffies from /proc/stat."""
    if not IS_LINUX:
        return None
    txt = _read_text("/proc/stat")
    if not txt:
        return None
    for line in txt.splitlines():
        if line.startswith("cpu "):
            parts = line.split()[1:]
            vals = [int(x) for x in parts[:8]]
            while len(vals) < 8:
                vals.append(0)
            user, nice, system, idle, iowait, irq, softirq, steal = vals[:8]
            u = user + nice
            s = system + irq + softirq + steal
            total = u + s + idle + iowait
            return (u, s, idle, iowait, total)
    return None


def read_meminfo_gb() -> Dict[str, float]:
    """Read Linux /proc/meminfo in GiB (or fallback on macOS)."""
    if not IS_LINUX:
        try:
            mem_bytes = int(subprocess.check_output(["sysctl", "-n", "hw.memsize"], text=True).strip())
            total_gb = mem_bytes / (1024 ** 3)
        except Exception:
            total_gb = 0.0
        return {
            "total_gb": total_gb,
            "available_gb": total_gb * 0.5,
            "used_gb": total_gb * 0.5,
            "cached_gb": 0.0,
            "swap_used_gb": 0.0,
        }

    txt = _read_text("/proc/meminfo") or ""
    kv: Dict[str, int] = {}
    for line in txt.splitlines():
        m = re.match(r"^(\w+):\s+(\d+)\s+kB", line)
        if m:
            kv[m.group(1)] = int(m.group(2))

    kb_to_gb = 1.0 / (1024.0 * 1024.0)
    total = kv.get("MemTotal", 0) * kb_to_gb
    avail = kv.get("MemAvailable", kv.get("MemFree", 0)) * kb_to_gb
    cached = (kv.get("Cached", 0) + kv.get("Buffers", 0) + kv.get("SReclaimable", 0)) * kb_to_gb
    swap_total = kv.get("SwapTotal", 0) * kb_to_gb
    swap_free = kv.get("SwapFree", 0) * kb_to_gb
    return {
        "total_gb": total,
        "available_gb": avail,
        "used_gb": max(0.0, total - avail),
        "cached_gb": cached,
        "swap_used_gb": max(0.0, swap_total - swap_free),
        "commit_limit_gb": kv.get("CommitLimit", 0) * kb_to_gb,
        "committed_as_gb": kv.get("Committed_AS", 0) * kb_to_gb,
    }


def read_ksm_stats() -> Dict[str, int]:
    if not IS_LINUX or not os.path.isdir("/sys/kernel/mm/ksm"):
        return {}
    out: Dict[str, int] = {}
    for key in ("run", "pages_shared", "pages_sharing", "pages_unshared"):
        txt = _read_text(f"/sys/kernel/mm/ksm/{key}")
        if txt is not None:
            try:
                out[key] = int(txt.strip())
            except ValueError:
                pass
    return out


def _classify_proc(cmdline: str, comm: str, own_pid: int, pid: int) -> Optional[str]:
    if pid == own_pid:
        return None
    low_cmd = cmdline.lower()
    low_comm = comm.lower().strip()
    # Ignore benchmark/verify scripts and protected unrelated host services (e.g. researchAF, caddy)
    if any(tok in low_cmd for tok in ("run_bench.py", "plot_results.py", "verify_suite.py", "researchaf", "caddy")):
        return None

    # Exact Lean REPL worker binary checks
    if low_comm in ("repl", "lean"):
        return "repl"
    for pat in REPL_PROC_PATTERNS:
        if pat in low_cmd:
            # Exclude parent `lake env repl` wrapper if it's only a tiny launcher? No, count repl/lean binaries directly;
            # if `lake` itself is running, check comm != lake so we don't double-count tiny lake wrapper alongside repl.
            if low_comm == "lake":
                return "server"
            return "repl"

    for pat in SERVER_PROC_PATTERNS:
        if pat in low_cmd:
            return "server"
    return None


def _read_proc_mem(pid: int) -> Tuple[float, Optional[float], Optional[float], Optional[float], str]:
    """Return (rss_mb, pss_mb, shared_clean_mb, private_dirty_mb, state)."""
    state = "?"
    rss_kb = 0
    status_txt = _read_text(f"/proc/{pid}/status")
    if status_txt:
        for line in status_txt.splitlines():
            if line.startswith("State:"):
                parts = line.split()
                if len(parts) >= 2:
                    state = parts[1]
            elif line.startswith("VmRSS:"):
                parts = line.split()
                if len(parts) >= 2:
                    try:
                        rss_kb = int(parts[1])
                    except ValueError:
                        pass

    pss_kb: Optional[int] = None
    shared_clean_kb: Optional[int] = None
    priv_dirty_kb: Optional[int] = None
    rollup = _read_text(f"/proc/{pid}/smaps_rollup")
    if rollup:
        for line in rollup.splitlines():
            if line.startswith("Rss:"):
                try:
                    rss_kb = int(line.split()[1])
                except (IndexError, ValueError):
                    pass
            elif line.startswith("Pss:"):
                try:
                    pss_kb = int(line.split()[1])
                except (IndexError, ValueError):
                    pass
            elif line.startswith("Shared_Clean:"):
                try:
                    shared_clean_kb = int(line.split()[1])
                except (IndexError, ValueError):
                    pass
            elif line.startswith("Private_Dirty:"):
                try:
                    priv_dirty_kb = int(line.split()[1])
                except (IndexError, ValueError):
                    pass

    return (
        rss_kb / 1024.0,
        (pss_kb / 1024.0) if pss_kb is not None else None,
        (shared_clean_kb / 1024.0) if shared_clean_kb is not None else None,
        (priv_dirty_kb / 1024.0) if priv_dirty_kb is not None else None,
        state,
    )


def scan_lean_processes() -> List[WorkerProcMem]:
    """Scan /proc for active Lean REPL workers and Kimina server processes."""
    if not IS_LINUX:
        return []
    own_pid = os.getpid()
    procs: List[WorkerProcMem] = []
    try:
        entries = os.listdir("/proc")
    except OSError:
        return []

    for name in entries:
        if not name.isdigit():
            continue
        pid = int(name)
        comm = (_read_text(f"/proc/{pid}/comm") or "").strip()
        raw_cmd = _read_text(f"/proc/{pid}/cmdline")
        if raw_cmd is None:
            continue
        cmdline = raw_cmd.replace("\x00", " ").strip()
        role = _classify_proc(cmdline, comm, own_pid, pid)
        if role is None:
            continue
        rss_mb, pss_mb, sc_mb, pd_mb, state = _read_proc_mem(pid)
        procs.append(
            WorkerProcMem(
                pid=pid,
                role=role,
                rss_mb=rss_mb,
                pss_mb=pss_mb,
                shared_clean_mb=sc_mb,
                private_dirty_mb=pd_mb,
                state=state,
                cmd_short=(cmdline[:120] if cmdline else comm),
            )
        )
    return procs


def collect_hardware_snapshot() -> Dict[str, Any]:
    """Collect static VM hardware & OS specs once per benchmark run."""
    info: Dict[str, Any] = {
        "hostname": platform.node(),
        "os": platform.system(),
        "kernel": platform.release(),
        "arch": platform.machine(),
        "vcpus": os.cpu_count() or 1,
        "physical_cores": None,
        "cpu_model": None,
        "ram_total_gb": round(read_meminfo_gb()["total_gb"], 2),
        "ksm": read_ksm_stats(),
    }

    if IS_LINUX:
        cpuinfo = _read_text("/proc/cpuinfo") or ""
        for line in cpuinfo.splitlines():
            if line.lower().startswith("model name") and ":" in line:
                info["cpu_model"] = line.split(":", 1)[1].strip()
                break
        try:
            lscpu = subprocess.check_output(["lscpu"], text=True, stderr=subprocess.DEVNULL)
            sockets = 1
            cores_per_socket = None
            for line in lscpu.splitlines():
                if line.startswith("Core(s) per socket:"):
                    cores_per_socket = int(line.split(":", 1)[1].strip())
                elif line.startswith("Socket(s):"):
                    sockets = int(line.split(":", 1)[1].strip())
                elif line.startswith("Model name:") and not info["cpu_model"]:
                    info["cpu_model"] = line.split(":", 1)[1].strip()
            if cores_per_socket:
                info["physical_cores"] = sockets * cores_per_socket
        except Exception:
            pass
    else:
        try:
            info["cpu_model"] = subprocess.check_output(
                ["sysctl", "-n", "machdep.cpu.brand_string"], text=True, stderr=subprocess.DEVNULL
            ).strip()
            info["physical_cores"] = int(
                subprocess.check_output(
                    ["sysctl", "-n", "hw.physicalcpu"], text=True, stderr=subprocess.DEVNULL
                ).strip()
            )
        except Exception:
            pass

    if info["physical_cores"] is None:
        info["physical_cores"] = max(1, (info["vcpus"] or 1) // 2)
    return info


def measure_idle_cpu_pct(duration_s: float = 0.5) -> Optional[float]:
    """Quick pre-flight check of current host CPU utilization %."""
    t0 = read_cpu_times()
    if t0 is None:
        return None
    time.sleep(duration_s)
    t1 = read_cpu_times()
    if t1 is None:
        return None
    dt = t1[4] - t0[4]
    if dt <= 0:
        return None
    busy = (t1[0] - t0[0]) + (t1[1] - t0[1])
    return round(100.0 * busy / dt, 2)


class TelemetryMonitor:
    """Background resource telemetry sampler for a benchmark phase."""

    def __init__(self, interval_s: float = 0.35) -> None:
        self.interval_s = interval_s
        self.samples: List[TelemetrySample] = []
        self._stop = threading.Event()
        self._thread: Optional[threading.Thread] = None
        self._prev_cpu: Optional[Tuple[int, int, int, int, int]] = None

    def start(self) -> None:
        self.samples = []
        self._stop.clear()
        self._prev_cpu = read_cpu_times()
        self._thread = threading.Thread(target=self._run, name="telemetry-monitor", daemon=True)
        self._thread.start()

    def stop(self) -> Dict[str, Any]:
        self._stop.set()
        if self._thread is not None:
            self._thread.join(timeout=3.0)
        # Always take one final snapshot so short phases have >=1 sample
        if not self.samples:
            self._take_sample()
        return self.summarize()

    def _run(self) -> None:
        while not self._stop.wait(self.interval_s):
            self._take_sample()

    def _take_sample(self) -> None:
        now = time.time()
        cpu_total = cpu_user = cpu_sys = cpu_iowait = None
        cur_cpu = read_cpu_times()
        if cur_cpu is not None and self._prev_cpu is not None:
            dt = cur_cpu[4] - self._prev_cpu[4]
            if dt > 0:
                du = cur_cpu[0] - self._prev_cpu[0]
                ds = cur_cpu[1] - self._prev_cpu[1]
                diow = cur_cpu[3] - self._prev_cpu[3]
                cpu_user = 100.0 * du / dt
                cpu_sys = 100.0 * ds / dt
                cpu_iowait = 100.0 * diow / dt
                cpu_total = 100.0 * (du + ds) / dt
        self._prev_cpu = cur_cpu

        mem = read_meminfo_gb()
        procs = scan_lean_processes()
        repls = [p for p in procs if p.role == "repl" and p.state != "Z"]
        zombies = [p for p in procs if p.role == "repl" and p.state == "Z"]
        servers = [p for p in procs if p.role == "server"]

        repl_rss_mb = [p.rss_mb for p in repls]
        repl_pss_mb = [p.pss_mb for p in repls if p.pss_mb is not None]
        srv_rss_mb = [p.rss_mb for p in servers]
        srv_pss_mb = [p.pss_mb for p in servers if p.pss_mb is not None]

        repl_total_rss_gb = sum(repl_rss_mb) / 1024.0
        repl_total_pss_gb = (sum(repl_pss_mb) / 1024.0) if (repls and len(repl_pss_mb) == len(repls)) else (
            0.0 if not repls else None
        )
        srv_total_rss_gb = sum(srv_rss_mb) / 1024.0
        srv_total_pss_gb = (sum(srv_pss_mb) / 1024.0) if (servers and len(srv_pss_mb) == len(servers)) else (
            0.0 if not servers else None
        )

        total_stack_rss_gb = repl_total_rss_gb + srv_total_rss_gb
        total_stack_pss_gb = (
            (repl_total_pss_gb + srv_total_pss_gb)
            if (repl_total_pss_gb is not None and srv_total_pss_gb is not None)
            else None
        )

        ksm = read_ksm_stats()
        self.samples.append(
            TelemetrySample(
                ts=now,
                cpu_total_pct=cpu_total,
                cpu_user_pct=cpu_user,
                cpu_sys_pct=cpu_sys,
                cpu_iowait_pct=cpu_iowait,
                mem_total_gb=mem["total_gb"],
                mem_used_gb=mem["used_gb"],
                mem_available_gb=mem["available_gb"],
                mem_cached_gb=mem["cached_gb"],
                swap_used_gb=mem["swap_used_gb"],
                repl_count=len(repls),
                zombie_repl_count=len(zombies),
                server_proc_count=len(servers),
                repl_total_rss_gb=repl_total_rss_gb,
                repl_total_pss_gb=repl_total_pss_gb,
                server_total_rss_gb=srv_total_rss_gb,
                server_total_pss_gb=srv_total_pss_gb,
                total_stack_rss_gb=total_stack_rss_gb,
                total_stack_pss_gb=total_stack_pss_gb,
                per_worker_rss_mb_mean=(statistics.mean(repl_rss_mb) if repl_rss_mb else None),
                per_worker_rss_mb_max=(max(repl_rss_mb) if repl_rss_mb else None),
                per_worker_pss_mb_mean=(statistics.mean(repl_pss_mb) if repl_pss_mb else None),
                per_worker_pss_mb_max=(max(repl_pss_mb) if repl_pss_mb else None),
                ksm_pages_sharing=ksm.get("pages_sharing"),
            )
        )

    def summarize(self) -> Dict[str, Any]:
        if not self.samples:
            return {"sample_count": 0}

        def _avg(vals: List[float]) -> Optional[float]:
            return round(statistics.mean(vals), 3) if vals else None

        def _max(vals: List[float]) -> Optional[float]:
            return round(max(vals), 3) if vals else None

        cpu_vals = [s.cpu_total_pct for s in self.samples if s.cpu_total_pct is not None]
        cpu_sys = [s.cpu_sys_pct for s in self.samples if s.cpu_sys_pct is not None]
        cpu_iow = [s.cpu_iowait_pct for s in self.samples if s.cpu_iowait_pct is not None]
        mem_used = [s.mem_used_gb for s in self.samples]
        mem_total = self.samples[-1].mem_total_gb
        repl_counts = [s.repl_count for s in self.samples]
        zombies = [s.zombie_repl_count for s in self.samples]

        stack_rss = [s.total_stack_rss_gb for s in self.samples]
        stack_pss = [s.total_stack_pss_gb for s in self.samples if s.total_stack_pss_gb is not None]
        pw_rss = [s.per_worker_rss_mb_mean for s in self.samples if s.per_worker_rss_mb_mean is not None]
        pw_pss = [s.per_worker_pss_mb_mean for s in self.samples if s.per_worker_pss_mb_mean is not None]

        # Estimate worker capacity in 80% of total VM RAM using per-worker PSS (or RSS fallback)
        est_worker_capacity: Optional[int] = None
        mem_per_worker_mb = _avg(pw_pss) or _avg(pw_rss)
        if mem_per_worker_mb and mem_per_worker_mb > 0 and mem_total > 0:
            budget_mb = mem_total * 1024.0 * 0.80
            est_worker_capacity = int(budget_mb // mem_per_worker_mb)

        return {
            "sample_count": len(self.samples),
            "cpu_mean_pct": _avg(cpu_vals),
            "cpu_peak_pct": _max(cpu_vals),
            "cpu_sys_mean_pct": _avg(cpu_sys),
            "cpu_iowait_mean_pct": _avg(cpu_iow),
            "host_ram_total_gb": round(mem_total, 3),
            "host_ram_used_mean_gb": _avg(mem_used),
            "host_ram_used_peak_gb": _max(mem_used),
            "host_swap_peak_gb": _max([s.swap_used_gb for s in self.samples]),
            "repl_workers_mean": round(statistics.mean(repl_counts), 2),
            "repl_workers_peak": max(repl_counts),
            "zombie_repl_peak": max(zombies),
            "server_procs_peak": max(s.server_proc_count for s in self.samples),
            "stack_rss_mean_gb": _avg(stack_rss),
            "stack_rss_peak_gb": _max(stack_rss),
            "stack_pss_mean_gb": _avg(stack_pss),
            "stack_pss_peak_gb": _max(stack_pss),
            "per_worker_rss_mb_mean": _avg(pw_rss),
            "per_worker_rss_mb_peak": _max([s.per_worker_rss_mb_max for s in self.samples if s.per_worker_rss_mb_max is not None]),
            "per_worker_pss_mb_mean": _avg(pw_pss),
            "per_worker_pss_mb_peak": _max([s.per_worker_pss_mb_max for s in self.samples if s.per_worker_pss_mb_max is not None]),
            "est_worker_capacity_80pct_ram": est_worker_capacity,
            "ksm_pages_sharing_peak": max(
                (s.ksm_pages_sharing for s in self.samples if s.ksm_pages_sharing is not None),
                default=None,
            ),
        }
