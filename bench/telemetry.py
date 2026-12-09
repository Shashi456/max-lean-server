#!/usr/bin/env python3
"""Zero-dependency Linux /proc resource telemetry collector for Lean server benchmarks."""

from __future__ import annotations

import os
import platform
import re
import statistics
import subprocess
import threading
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

IS_LINUX = platform.system().lower() == "linux"
REPL_PROC_PATTERNS = ("/.lake/build/bin/repl", "/bin/repl", "lake env repl", " repl", "lean --server", "lean --worker")
SERVER_PROC_PATTERNS = ("uvicorn", "gunicorn", "kimina", "lean_server", "fastapi", "prism", "hypercorn", "granian")
_IGNORED_CMD_TOKENS = ("run_bench.py", "plot_results.py", "verify_suite.py", "researchaf", "caddy")


@dataclass
class WorkerProcMem:
    pid: int
    role: str
    rss_mb: float
    pss_mb: Optional[float]
    shared_clean_mb: Optional[float]
    private_dirty_mb: Optional[float]
    state: str
    cmd_short: str


def _read_text(path: str) -> Optional[str]:
    try:
        return Path(path).read_text(encoding="utf-8", errors="replace")
    except OSError:
        return None


def read_cpu_times() -> Optional[Tuple[int, int, int, int, int]]:
    if not IS_LINUX:
        return None
    for line in (_read_text("/proc/stat") or "").splitlines():
        if line.startswith("cpu "):
            v = ([int(x) for x in line.split()[1:9]] + [0] * 8)[:8]
            u, s = v[0] + v[1], v[2] + v[5] + v[6] + v[7]
            return u, s, v[3], v[4], u + s + v[3] + v[4]
    return None


def read_meminfo_gb() -> Dict[str, float]:
    if not IS_LINUX:
        try:
            total = int(subprocess.check_output(["sysctl", "-n", "hw.memsize"], text=True).strip()) / (1024 ** 3)
        except Exception:
            total = 0.0
        return {"total_gb": total, "available_gb": total * 0.5, "used_gb": total * 0.5, "cached_gb": 0.0, "swap_used_gb": 0.0}
    kv = {m.group(1): int(m.group(2)) for line in (_read_text("/proc/meminfo") or "").splitlines() if (m := re.match(r"^(\w+):\s+(\d+)\s+kB", line))}
    s = 1.0 / (1024.0 * 1024.0)
    total, avail = kv.get("MemTotal", 0) * s, kv.get("MemAvailable", kv.get("MemFree", 0)) * s
    return {
        "total_gb": total, "available_gb": avail, "used_gb": max(0.0, total - avail),
        "cached_gb": (kv.get("Cached", 0) + kv.get("Buffers", 0) + kv.get("SReclaimable", 0)) * s,
        "swap_used_gb": max(0.0, (kv.get("SwapTotal", 0) - kv.get("SwapFree", 0)) * s),
        "commit_limit_gb": kv.get("CommitLimit", 0) * s, "committed_as_gb": kv.get("Committed_AS", 0) * s,
    }


def read_ksm_stats() -> Dict[str, int]:
    if not IS_LINUX or not os.path.isdir("/sys/kernel/mm/ksm"):
        return {}
    return {k: int(t.strip()) for k in ("run", "pages_shared", "pages_sharing", "pages_unshared") if (t := _read_text(f"/sys/kernel/mm/ksm/{k}")) and t.strip().isdigit()}


def _classify_proc(cmdline: str, comm: str, own_pid: int, pid: int) -> Optional[str]:
    low_cmd, low_comm = cmdline.lower(), comm.lower().strip()
    if pid == own_pid or any(tok in low_cmd for tok in _IGNORED_CMD_TOKENS):
        return None
    if low_comm in ("repl", "lean"):
        return "repl"
    if any(pat in low_cmd for pat in REPL_PROC_PATTERNS):
        return "server" if low_comm == "lake" else "repl"
    return "server" if any(pat in low_cmd for pat in SERVER_PROC_PATTERNS) else None


def _read_proc_mem(pid: int) -> Tuple[float, Optional[float], Optional[float], Optional[float], str]:
    state, rss_kb = "?", 0
    for line in (_read_text(f"/proc/{pid}/status") or "").splitlines():
        parts = line.split()
        if len(parts) >= 2 and parts[0] == "State:":
            state = parts[1]
        elif len(parts) >= 2 and parts[0] == "VmRSS:" and parts[1].isdigit():
            rss_kb = int(parts[1])
    fields = {p[0]: int(p[1]) for line in (_read_text(f"/proc/{pid}/smaps_rollup") or "").splitlines() if len(p := line.split()) >= 2 and p[0] in ("Rss:", "Pss:", "Shared_Clean:", "Private_Dirty:") and p[1].isdigit()}
    rss_kb = fields.get("Rss:", rss_kb)
    mb = lambda k: (fields[k] / 1024.0) if k in fields else None
    return rss_kb / 1024.0, mb("Pss:"), mb("Shared_Clean:"), mb("Private_Dirty:"), state


def scan_lean_processes() -> List[WorkerProcMem]:
    if not IS_LINUX:
        return []
    own_pid = os.getpid()
    try:
        entries = os.listdir("/proc")
    except OSError:
        return []
    procs: List[WorkerProcMem] = []
    for name in entries:
        if not name.isdigit() or (raw := _read_text(f"/proc/{name}/cmdline")) is None:
            continue
        pid, comm = int(name), (_read_text(f"/proc/{name}/comm") or "").strip()
        cmd = raw.replace("\x00", " ").strip()
        if role := _classify_proc(cmd, comm, own_pid, pid):
            procs.append(WorkerProcMem(pid, role, *_read_proc_mem(pid), cmd[:120] or comm))
    return procs


def collect_hardware_snapshot() -> Dict[str, Any]:
    info: Dict[str, Any] = {
        "hostname": platform.node(), "os": platform.system(), "kernel": platform.release(), "arch": platform.machine(),
        "vcpus": os.cpu_count() or 1, "physical_cores": None, "cpu_model": None,
        "ram_total_gb": round(read_meminfo_gb()["total_gb"], 2), "ksm": read_ksm_stats(),
    }
    if IS_LINUX:
        info["cpu_model"] = next((ln.split(":", 1)[1].strip() for ln in (_read_text("/proc/cpuinfo") or "").splitlines() if ln.lower().startswith("model name") and ":" in ln), None)
        try:
            kv = {k.strip(): v.strip() for ln in subprocess.check_output(["lscpu"], text=True, stderr=subprocess.DEVNULL).splitlines() if ":" in ln for k, v in [ln.split(":", 1)]}
            if kv.get("Core(s) per socket", "").isdigit():
                info["physical_cores"] = int(kv.get("Socket(s)", "1")) * int(kv["Core(s) per socket"])
            info["cpu_model"] = info["cpu_model"] or kv.get("Model name")
        except Exception:
            pass
    else:
        try:
            info["cpu_model"] = subprocess.check_output(["sysctl", "-n", "machdep.cpu.brand_string"], text=True, stderr=subprocess.DEVNULL).strip()
            info["physical_cores"] = int(subprocess.check_output(["sysctl", "-n", "hw.physicalcpu"], text=True, stderr=subprocess.DEVNULL).strip())
        except Exception:
            pass
    info["physical_cores"] = info["physical_cores"] or max(1, info["vcpus"] // 2)
    return info


def measure_idle_cpu_pct(duration_s: float = 0.5) -> Optional[float]:
    if (t0 := read_cpu_times()) is None:
        return None
    time.sleep(duration_s)
    if (t1 := read_cpu_times()) is None or t1[4] <= t0[4]:
        return None
    return round(100.0 * ((t1[0] - t0[0]) + (t1[1] - t0[1])) / (t1[4] - t0[4]), 2)


_AVG_MAP = (("cpu_mean_pct", "cpu_total"), ("cpu_sys_mean_pct", "cpu_sys"), ("cpu_iowait_mean_pct", "cpu_iow"), ("host_ram_used_mean_gb", "mem_used"), ("stack_rss_mean_gb", "stack_rss"), ("stack_pss_mean_gb", "stack_pss"), ("per_worker_rss_mb_mean", "pw_rss_mean"), ("per_worker_pss_mb_mean", "pw_pss_mean"))
_MAX_MAP = (("cpu_peak_pct", "cpu_total"), ("host_ram_used_peak_gb", "mem_used"), ("host_swap_peak_gb", "swap_used"), ("stack_rss_peak_gb", "stack_rss"), ("stack_pss_peak_gb", "stack_pss"), ("per_worker_rss_mb_peak", "pw_rss_max"), ("per_worker_pss_mb_peak", "pw_pss_max"))


class TelemetryMonitor:
    """Background resource telemetry sampler for a benchmark phase."""

    def __init__(self, interval_s: float = 0.35) -> None:
        self.interval_s = interval_s
        self.samples: List[Dict[str, Any]] = []
        self._stop = threading.Event()
        self._thread: Optional[threading.Thread] = None
        self._prev_cpu: Optional[Tuple[int, int, int, int, int]] = None

    def start(self) -> None:
        self.samples, self._prev_cpu = [], read_cpu_times()
        self._stop.clear()
        self._thread = threading.Thread(target=self._run, name="telemetry-monitor", daemon=True)
        self._thread.start()

    def stop(self) -> Dict[str, Any]:
        self._stop.set()
        if self._thread:
            self._thread.join(timeout=3.0)
        if not self.samples:
            self._take_sample()
        return self.summarize()

    def _run(self) -> None:
        while not self._stop.wait(self.interval_s):
            self._take_sample()

    def _take_sample(self) -> None:
        cpu_total = cpu_sys = cpu_iow = None
        if (cur := read_cpu_times()) and self._prev_cpu and cur[4] > self._prev_cpu[4]:
            dt = cur[4] - self._prev_cpu[4]
            du, ds, diow = cur[0] - self._prev_cpu[0], cur[1] - self._prev_cpu[1], cur[3] - self._prev_cpu[3]
            cpu_sys, cpu_iow, cpu_total = 100.0 * ds / dt, 100.0 * diow / dt, 100.0 * (du + ds) / dt
        self._prev_cpu = cur
        mem, procs = read_meminfo_gb(), scan_lean_processes()
        repls = [p for p in procs if p.role == "repl" and p.state != "Z"]
        servers = [p for p in procs if p.role == "server"]
        r_rss, r_pss = [p.rss_mb for p in repls], [p.pss_mb for p in repls if p.pss_mb is not None]
        s_rss, s_pss = [p.rss_mb for p in servers], [p.pss_mb for p in servers if p.pss_mb is not None]
        r_pgb = (sum(r_pss) / 1024.0) if (repls and len(r_pss) == len(repls)) else (0.0 if not repls else None)
        s_pgb = (sum(s_pss) / 1024.0) if (servers and len(s_pss) == len(servers)) else (0.0 if not servers else None)
        self.samples.append({
            "cpu_total": cpu_total, "cpu_sys": cpu_sys, "cpu_iow": cpu_iow,
            "mem_total": mem["total_gb"], "mem_used": mem["used_gb"], "swap_used": mem["swap_used_gb"],
            "repl_cnt": len(repls), "zombies": sum(1 for p in procs if p.role == "repl" and p.state == "Z"), "srv_cnt": len(servers),
            "stack_rss": (sum(r_rss) + sum(s_rss)) / 1024.0, "stack_pss": (r_pgb + s_pgb) if (r_pgb is not None and s_pgb is not None) else None,
            "pw_rss_mean": statistics.mean(r_rss) if r_rss else None, "pw_rss_max": max(r_rss) if r_rss else None,
            "pw_pss_mean": statistics.mean(r_pss) if r_pss else None, "pw_pss_max": max(r_pss) if r_pss else None,
            "ksm_sharing": read_ksm_stats().get("pages_sharing"),
        })

    def summarize(self) -> Dict[str, Any]:
        if not self.samples:
            return {"sample_count": 0}
        vals = lambda k: [s[k] for s in self.samples if s[k] is not None]
        out: Dict[str, Any] = {
            "sample_count": len(self.samples),
            "host_ram_total_gb": round(self.samples[-1]["mem_total"], 3),
            "repl_workers_mean": round(statistics.mean(vals("repl_cnt")), 2),
            "repl_workers_peak": max(vals("repl_cnt")),
            "zombie_repl_peak": max(vals("zombies")),
            "server_procs_peak": max(vals("srv_cnt")),
            "ksm_pages_sharing_peak": max(vals("ksm_sharing"), default=None),
        }
        out.update({k: round(statistics.mean(v), 3) if (v := vals(src)) else None for k, src in _AVG_MAP})
        out.update({k: round(max(v), 3) if (v := vals(src)) else None for k, src in _MAX_MAP})
        pw_mb, mem_total = out["per_worker_pss_mb_mean"] or out["per_worker_rss_mb_mean"], self.samples[-1]["mem_total"]
        out["est_worker_capacity_80pct_ram"] = int((mem_total * 1024.0 * 0.80) // pw_mb) if (pw_mb and pw_mb > 0 and mem_total > 0) else None
        return out
