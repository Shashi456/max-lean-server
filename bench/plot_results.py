#!/usr/bin/env python3
"""Generate 5 publication-grade 300-DPI optimization progression charts from `results.jsonl`."""

from __future__ import annotations

import argparse
import math
import os
import sys
import textwrap
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

if not os.environ.get("MPLCONFIGDIR"):
    try:
        Path("/tmp/lean_server_opt_mpl").mkdir(parents=True, exist_ok=True)
        os.environ["MPLCONFIGDIR"] = "/tmp/lean_server_opt_mpl"
    except OSError:
        pass

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.ticker as mticker
from matplotlib.gridspec import GridSpec
from matplotlib.patches import FancyBboxPatch, Patch
import numpy as np

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from ledger import find_baseline_pps, load_jsonl

CATEGORY_COLORS = {"baseline": "#475569", "runtime": "#2563EB", "os": "#0D9488", "server": "#EA580C", "caching": "#7C3AED", "combined": "#059669"}
CATEGORY_LABELS = {"baseline": "Baseline", "runtime": "Lean / REPL Runtime", "os": "OS & Kernel", "server": "Server & Pool", "caching": "Caching / Dedup", "combined": "Combined / Final"}


def setup_style() -> None:
    plt.rcParams.update({
        "figure.facecolor": "#FFFFFF", "axes.facecolor": "#FAFBFC", "axes.edgecolor": "#CBD5E1", "axes.linewidth": 0.9,
        "axes.grid": True, "grid.color": "#E2E8F0", "grid.linestyle": "--", "grid.linewidth": 0.7, "grid.alpha": 0.85,
        "axes.axisbelow": True, "font.family": "sans-serif", "font.sans-serif": ["DejaVu Sans", "Arial", "Helvetica"],
        "font.size": 10, "axes.titlesize": 12.5, "axes.titleweight": "bold", "axes.labelsize": 10.5,
        "axes.labelcolor": "#1E293B", "xtick.color": "#334155", "ytick.color": "#334155",
        "legend.frameon": True, "legend.facecolor": "#FFFFFF", "legend.edgecolor": "#CBD5E1", "legend.fontsize": 9.2,
        "savefig.dpi": 300, "savefig.bbox": "tight", "savefig.pad_inches": 0.22,
    })


def _despine(ax: plt.Axes, keep_right: bool = False) -> None:
    ax.spines["top"].set_visible(False)
    if not keep_right:
        ax.spines["right"].set_visible(False)


def _twinx(ax: plt.Axes, color: str, ylabel: str) -> plt.Axes:
    ax2 = ax.twinx()
    ax2.spines["top"].set_visible(False)
    ax2.grid(False)
    ax2.set_ylabel(ylabel, fontweight="bold", color=color)
    ax2.tick_params(axis="y", colors=color)
    return ax2


def _get(rec: Dict[str, Any], *keys: str, default: Any = None) -> Any:
    cur: Any = rec
    for k in keys:
        if not isinstance(cur, dict) or k not in cur:
            return default
        cur = cur[k]
    return cur


def _short_labels(records: Sequence[Dict[str, Any]], width: int = 15, max_lines: int = 3) -> List[str]:
    out = []
    for r in records:
        lines = textwrap.wrap(str(r.get("label") or r.get("step_id", "")), width=width, break_long_words=False)
        if len(lines) > max_lines:
            lines = lines[:max_lines]
            lines[-1] = lines[-1][: max(3, width - 1)].rstrip() + "…"
        out.append("\n".join(lines))
    return out


def _compact_labels(records: Sequence[Dict[str, Any]], max_chars: int = 20) -> List[str]:
    out = []
    for i, r in enumerate(records):
        lbl = str(r.get("label") or r.get("step_id", f"S{i}"))
        lbl = ("S" + lbl[5:]) if lbl.lower().startswith("step ") else lbl
        out.append((lbl[: max_chars - 1].rstrip() + "…") if len(lbl) > max_chars else lbl)
    return out


def _hw_subtitle(records: Sequence[Dict[str, Any]]) -> str:
    if not records:
        return ""
    hw = records[-1].get("hardware") or {}
    vcpus, phys, ram, cpu = hw.get("vcpus"), hw.get("physical_cores"), hw.get("ram_total_gb"), str(hw.get("cpu_model") or "")
    cpu = (cpu[:39] + "...") if len(cpu) > 42 else cpu
    parts = [(f"{vcpus} vCPUs ({phys} phys)" if phys else f"{vcpus} vCPUs") if vcpus else "", f"{ram:.0f} GB RAM" if ram else "", cpu, f"profile={records[-1].get('profile')}" if records[-1].get("profile") else ""]
    return " | ".join(p for p in parts if p)


def _auto_log_y(ax: plt.Axes, vals: Sequence[float], label: str, log_top_mult: Optional[float] = None) -> None:
    pos = [v for v in vals if isinstance(v, (int, float)) and not math.isnan(v) and v > 0]
    if pos and max(pos) / max(min(pos), 1e-3) > 10.0:
        ax.set_yscale("log")
        if log_top_mult:
            ax.set_ylim(min(pos) * 0.72, max(pos) * log_top_mult)
        ax.yaxis.set_major_formatter(mticker.FuncFormatter(lambda y, _: f"{y:g}"))
        ax.set_ylabel(f"{label} (ms, log scale)", fontweight="bold")
    else:
        if pos:
            ax.set_ylim(0, max(pos) * 1.25)
        ax.set_ylabel(f"{label} (ms)", fontweight="bold")


def _pill(ax: plt.Axes, xy: Tuple[float, float], text: str, xytext: Tuple[float, float], color: str, va: str = "bottom", size: float = 7.8, ec: str = "none", alpha: float = 0.84) -> None:
    ax.annotate(text, xy=xy, xytext=xytext, textcoords="offset points", ha="center", va=va, fontsize=size, fontweight="bold", color=color, zorder=9, bbox=dict(boxstyle="round,pad=0.12", facecolor="#FFFFFF", edgecolor=ec, linewidth=0.4, alpha=alpha))


def _set_ticks(ax: plt.Axes, x: np.ndarray, labels: Sequence[str], size: float = 8.5, rot: int = 0) -> None:
    ax.set_xticks(x)
    ax.set_xticklabels(labels, fontsize=size, rotation=rot, ha="right" if rot else "center")


def _pick_scaling_milestones(records: Sequence[Dict[str, Any]], max_curves: int = 5) -> List[Dict[str, Any]]:
    ws = [r for r in records if r.get("concurrency_sweep")]
    if len(ws) <= max_curves:
        return ws
    chosen = {0, len(ws) - 1}
    scored = sorted(
        [((float(_get(ws[i], "summary", "uncached_throughput_pps", default=0.0) or 0.0) - float(_get(ws[i - 1], "summary", "uncached_throughput_pps", default=0.0) or 0.0)) / max(float(_get(ws[i - 1], "summary", "uncached_throughput_pps", default=0.0) or 0.0), 1e-6), i) for i in range(1, len(ws) - 1)],
        reverse=True,
    )
    for _, idx in scored:
        if len(chosen) >= max_curves:
            break
        chosen.add(idx)
    return [ws[i] for i in sorted(chosen)]


def plot_01_throughput_progression(records: Sequence[Dict[str, Any]], out_path: Path) -> None:
    n, x = len(records), np.arange(len(records))
    fig, ax = plt.subplots(figsize=(max(10.5, min(18.0, 4.5 + n * 1.45)), 6.2))
    _despine(ax, keep_right=True)
    pps = [float(_get(r, "summary", "uncached_throughput_pps", default=0.0) or 0.0) for r in records]
    tier_a = [_get(r, "tiers", "tier_a_fast", "throughput_pps") for r in records]
    tier_b = [_get(r, "tiers", "tier_b_heavy", "throughput_pps") for r in records]
    cats = [str(r.get("category", "baseline")) for r in records]
    base_pps = find_baseline_pps(records) or (pps[0] if pps and pps[0] > 0 else 1.0)
    speedups = [v / base_pps for v in pps]

    bars = ax.bar(x, pps, width=0.58, color=[CATEGORY_COLORS.get(c, "#2563EB") for c in cats], edgecolor="#0F172A", linewidth=0.7, alpha=0.92, zorder=3)
    if any(v is not None for v in tier_a):
        ax.scatter(x, [v if v is not None else np.nan for v in tier_a], marker="^", s=48, color="#0F172A", facecolor="#FFFFFF", linewidth=1.3, zorder=5, label="Tier A (Fast Mathlib) p/s")
    if any(v is not None for v in tier_b):
        ax.scatter(x, [v if v is not None else np.nan for v in tier_b], marker="v", s=48, color="#475569", facecolor="#E2E8F0", linewidth=1.2, zorder=5, label="Tier B (Heavy Mathlib) p/s")

    ax2 = _twinx(ax, "#DC2626", "Speedup Multiplier vs Step 0 Baseline (×)")
    ax2.plot(x, speedups, color="#DC2626", marker="o", markersize=7, linewidth=2.3, markerfacecolor="#FFFFFF", markeredgewidth=2.1, zorder=6, label="Speedup vs Baseline (×)")
    ax2.yaxis.set_major_formatter(mticker.FormatStrFormatter("%.1f×"))

    max_y = max(1.0, max(pps, default=1.0), max((float(v) for v in tier_a if v is not None), default=0.0))
    ax.set_ylim(0, max_y * 1.32)
    ax2.set_ylim(0, max_y * 1.32 / base_pps)

    for i, (bar, val, sp) in enumerate(zip(bars, pps, speedups)):
        delta = f" ({'+' if (pct := (val - pps[i - 1]) / pps[i - 1] * 100.0) > 0 else ''}{pct:.0f}%)" if (i > 0 and pps[i - 1] > 0 and abs((val - pps[i - 1]) / pps[i - 1] * 100.0) >= 1.0) else ""
        bx = bar.get_x() + bar.get_width() / 2.0
        ax.text(bx, val + max_y * 0.032, f"{val:.1f} p/s\n{sp:.2f}×{delta}", ha="center", va="bottom", fontsize=8.3, fontweight="bold", color="#0F172A", bbox=dict(boxstyle="round,pad=0.18", facecolor="#FFFFFF", edgecolor="#CBD5E1", linewidth=0.5, alpha=0.94), zorder=8)
        if tier_a[i] is not None and float(tier_a[i]) > val * 1.45:
            ax.text(bx, float(tier_a[i]) + max_y * 0.032, f"Tier A: {float(tier_a[i]):.0f} p/s", ha="center", va="bottom", fontsize=7.8, fontweight="bold", color="#334155", zorder=8)
        if not _get(records[i], "integrity", "integrity_ok", default=True):
            ax.text(bx, max_y * 0.03, "INTEGRITY WARN", ha="center", va="bottom", fontsize=7.2, fontweight="bold", color="#B91C1C", rotation=90)

    _set_ticks(ax, x, _short_labels(records, width=15 if n <= 8 else 12), size=9.0)
    ax.set_ylabel("Uncached Proof Throughput (proofs / sec)", fontweight="bold")
    handles = [Patch(facecolor=CATEGORY_COLORS.get(c, "#2563EB"), edgecolor="#0F172A", linewidth=0.6, label=CATEGORY_LABELS.get(c, c)) for c in dict.fromkeys(cats)] + ax.get_legend_handles_labels()[0] + ax2.get_legend_handles_labels()[0]
    ax.legend(handles=handles, loc="upper left", ncol=min(4, len(handles)), framealpha=0.95)
    fig.suptitle("Kimina Lean Server: Uncached Mathlib Throughput Progression", fontsize=14.5, fontweight="bold", color="#0F172A", y=0.99)
    ax.set_title(f"Unique fresh theorems per request (cache bypassed)  •  {_hw_subtitle(records)}", fontsize=9.6, fontweight="normal", color="#475569", pad=12)
    fig.tight_layout(rect=[0, 0, 1, 0.95])
    fig.savefig(out_path)
    plt.close(fig)


def plot_02_latency_progression(records: Sequence[Dict[str, Any]], out_path: Path) -> None:
    n, x, labels = len(records), np.arange(len(records)), _compact_labels(records, 20)
    fig, axes = plt.subplots(1, 3, figsize=(max(13.5, min(18.5, 7.5 + n * 1.15)), 5.6))
    panel_specs = [
        ("Overall Uncached (Tier A + B)", ("summary",), ("uncached_p50_ms", "uncached_p95_ms", "uncached_p99_ms")),
        ("Tier A: Fast Mathlib", ("tiers", "tier_a_fast"), ("p50_ms", "p95_ms", "p99_ms")),
        ("Tier B: Heavy Mathlib", ("tiers", "tier_b_heavy"), ("p50_ms", "p95_ms", "p99_ms")),
    ]
    styles = [("p50 (median)", "#059669", "o", "-", -16, "top"), ("p95", "#EA580C", "s", "-", -7, "top"), ("p99", "#DC2626", "^", "--", 9, "bottom")]
    for ax, (title, base_path, keys) in zip(axes, panel_specs):
        _despine(ax)
        all_vals: List[float] = []
        for (s_name, color, marker, ls, dy, va), key in zip(styles, keys):
            arr = [float(v) if isinstance(v := _get(r, *base_path, key), (int, float)) and v > 0 else np.nan for r in records]
            all_vals.extend(v for v in arr if not math.isnan(v))
            ax.plot(x, arr, label=s_name, color=color, marker=marker, linestyle=ls, linewidth=2.0, markersize=6, markerfacecolor="#FFFFFF", markeredgewidth=1.8)
            valid = [(i, v) for i, v in enumerate(arr) if not math.isnan(v)]
            for idx_pt, v_pt in ([valid[0]] if len(valid) == 1 else ([valid[0], valid[-1]] if valid else [])):
                _pill(ax, (idx_pt, v_pt), f"{v_pt:.0f}ms", (0, dy), color, va=va, size=7.9, alpha=0.78)
        _auto_log_y(ax, all_vals, "Latency")
        ax.set_title(title, fontsize=11.2, pad=8)
        _set_ticks(ax, x, labels, size=8.3, rot=32 if n > 3 else 0)
        ax.legend(loc="upper right", framealpha=0.92)
    fig.suptitle("Kimina Lean Server: End-to-End Uncached Latency Progression (p50 / p95 / p99)", fontsize=14.0, fontweight="bold", color="#0F172A", y=1.01)
    fig.tight_layout(w_pad=2.2)
    fig.savefig(out_path)
    plt.close(fig)


def plot_03_memory_efficiency(records: Sequence[Dict[str, Any]], out_path: Path) -> None:
    n, x, labels, w = len(records), np.arange(len(records)), _compact_labels(records, 22), 0.34
    fig, (ax_l, ax_r) = plt.subplots(1, 2, figsize=(max(13.2, min(18.5, 7.5 + n * 1.1)), 5.8))
    rot = 28 if n > 4 else 0

    stack_rss = [float(_get(r, "telemetry", "stack_rss_peak_gb", default=0.0) or 0.0) for r in records]
    pss_plot = [float(v) if isinstance(v := _get(r, "telemetry", "stack_pss_peak_gb"), (int, float)) else 0.0 for r in records]
    host_used = [_get(r, "telemetry", "host_ram_used_peak_gb") for r in records]
    host_total = max((float(_get(r, "telemetry", "host_ram_total_gb", default=0.0) or 0.0) for r in records), default=0.0)

    _despine(ax_l)
    for bar, v in zip(ax_l.bar(x - w / 2, stack_rss, width=w, color="#94A3B8", edgecolor="#334155", linewidth=0.6, label="Stack Peak RSS (GB)"), stack_rss):
        if v > 0:
            ax_l.text(bar.get_x() + bar.get_width() / 2, v + 6, f"{v:.1f}G", ha="center", va="bottom", fontsize=7.8, color="#475569")
    if any(v > 0 for v in pss_plot):
        for bar, v in zip(ax_l.bar(x + w / 2, pss_plot, width=w, color="#0D9488", edgecolor="#0F172A", linewidth=0.6, label="Stack Peak PSS (True Physical RAM, GB)", zorder=3), pss_plot):
            if v > 0:
                _pill(ax_l, (bar.get_x() + bar.get_width() / 2, v), f"{v:.1f}G", (4, 5), "#0F766E", ec="#CCFBF1", alpha=0.92)
    if any(isinstance(v, (int, float)) and v > 0 for v in host_used):
        ax_l.plot(x, [float(v) if isinstance(v, (int, float)) else np.nan for v in host_used], color="#2563EB", marker="D", markersize=5.5, linewidth=1.8, linestyle="--", label="Host Peak RAM Used (GB)")
    max_l = max(max(stack_rss, default=1.0), max(pss_plot, default=1.0), max((float(v) for v in host_used if isinstance(v, (int, float))), default=0.0))
    if host_total > 0 and max_l > host_total * 0.4:
        ax_l.axhline(host_total, color="#DC2626", linestyle=":", linewidth=1.4, label=f"VM Total RAM ({host_total:.0f} GB)")
        max_l = max(max_l, host_total)
    ax_l.set_ylim(0, max(1.0, max_l) * 1.32)
    _set_ticks(ax_l, x, labels, rot=rot)
    ax_l.set_ylabel("Memory (GiB)", fontweight="bold")
    ax_l.set_title("Total Stack RAM Footprint (RSS vs Physical PSS)", fontsize=11.2, pad=8)
    ax_l.legend(loc="upper left", fontsize=8.4)

    pw_rss = [float(_get(r, "telemetry", "per_worker_rss_mb_mean", default=0.0) or 0.0) for r in records]
    pw_pss = [float(_get(r, "telemetry", "per_worker_pss_mb_mean", default=0.0) or 0.0) for r in records]
    w_peak = [_get(r, "telemetry", "repl_workers_peak") for r in records]
    cap_80 = [_get(r, "telemetry", "est_worker_capacity_80pct_ram") for r in records]
    _despine(ax_r, keep_right=True)
    for bar, v in zip(ax_r.bar(x - w / 2, pw_rss, width=w, color="#CBD5E1", edgecolor="#475569", linewidth=0.6, label="Per-Worker RSS (MB)", zorder=2), pw_rss):
        if v > 0:
            ax_r.text(bar.get_x() + bar.get_width() / 2, v + max(pw_rss, default=100.0) * 0.015, f"{v:.0f}", ha="center", va="bottom", fontsize=7.5, color="#64748B")
    for bar, v in zip(ax_r.bar(x + w / 2, pw_pss, width=w, color="#2563EB", edgecolor="#0F172A", linewidth=0.6, label="Per-Worker PSS (MB)", zorder=3), pw_pss):
        if v > 0:
            _pill(ax_r, (bar.get_x() + bar.get_width() / 2, v), f"{v:.0f}", (0, 3), "#1D4ED8", size=7.6, ec="#DBEAFE", alpha=0.92)
    ax_r.set_ylim(0, max(100.0, max(pw_rss, default=1.0), max(pw_pss, default=1.0)) * 1.48)
    _set_ticks(ax_r, x, labels, rot=rot)
    ax_r.set_ylabel("Per-Worker Memory (MiB)", fontweight="bold")

    ax_r2 = _twinx(ax_r, "#059669", "Worker Count / Capacity")
    if any(isinstance(v, (int, float)) and v > 0 for v in cap_80):
        c_arr = [float(v) if isinstance(v, (int, float)) else np.nan for v in cap_80]
        ax_r2.plot(x, c_arr, color="#059669", marker="o", linewidth=2.1, markersize=6, label="Est. Worker Capacity (80% RAM)", zorder=6)
        for xi, ci in zip(x, c_arr):
            if not math.isnan(ci):
                _pill(ax_r2, (xi, ci), f"{int(ci)}w", (0, 8), "#047857", size=7.9, alpha=0.82)
    if any(isinstance(v, (int, float)) and v > 0 for v in w_peak):
        ax_r2.plot(x, [float(v) if isinstance(v, (int, float)) else np.nan for v in w_peak], color="#EA580C", marker="s", linestyle="--", linewidth=1.8, markersize=5.5, label="Active REPL Workers (peak)", zorder=6)
    ax_r2.set_ylim(0, max(max((float(v) for v in cap_80 if isinstance(v, (int, float))), default=8.0), max((float(v) for v in w_peak if isinstance(v, (int, float))), default=8.0)) * 1.38)
    ax_r.legend(handles=ax_r.get_legend_handles_labels()[0] + ax_r2.get_legend_handles_labels()[0], loc="upper left", fontsize=8.2)
    ax_r.set_title("Per-Worker Footprint (PSS vs RSS) & RAM Capacity", fontsize=11.2, pad=8)
    fig.suptitle("Kimina Lean Server: Memory Efficiency & Mathlib Worker Density", fontsize=14.0, fontweight="bold", color="#0F172A", y=1.01)
    fig.tight_layout()
    fig.savefig(out_path)
    plt.close(fig)


def plot_04_concurrency_scaling(records: Sequence[Dict[str, Any]], out_path: Path) -> None:
    milestones = _pick_scaling_milestones(records, 5)
    fig, (ax_l, ax_r) = plt.subplots(1, 2, figsize=(13.2, 5.5))
    _despine(ax_l)
    _despine(ax_r)
    palette, markers = ["#475569", "#2563EB", "#7C3AED", "#EA580C", "#059669"], ["o", "s", "^", "D", "P"]

    if not milestones:
        for ax in (ax_l, ax_r):
            ax.text(0.5, 0.5, "No concurrency sweep data recorded yet.", ha="center", va="center", transform=ax.transAxes, color="#64748B")
    else:
        all_conc = sorted({int(pt["concurrency"]) for r in milestones for pt in r.get("concurrency_sweep", [])})
        all_p95, by_x = [], {}
        for idx, rec in enumerate(milestones):
            pts = sorted(rec.get("concurrency_sweep", []), key=lambda d: int(d["concurrency"]))
            cs, tputs, p95s = [int(p["concurrency"]) for p in pts], [float(p.get("throughput_pps") or 0.0) for p in pts], [float(p.get("p95_ms") or 0.0) for p in pts]
            all_p95.extend(v for v in p95s if v > 0)
            color = CATEGORY_COLORS["baseline"] if idx == 0 else (CATEGORY_COLORS["combined"] if idx == len(milestones) - 1 and len(milestones) > 1 else palette[idx % len(palette)])
            lw, lbl = (2.6 if idx in (0, len(milestones) - 1) else 1.8), (rec.get("label") or rec.get("step_id"))
            ax_l.plot(cs, tputs, label=lbl, color=color, marker=markers[idx % len(markers)], linewidth=lw, markersize=6.5)
            ax_r.plot(cs, p95s, label=lbl, color=color, marker=markers[idx % len(markers)], linewidth=lw, markersize=6.5)
            if tputs:
                bi = int(np.argmax(tputs))
                by_x.setdefault(cs[bi], []).append((tputs[bi], f"{tputs[bi]:.1f}", color))
        for cx, items in by_x.items():
            for rank, (cy, txt, col) in enumerate(sorted(items, key=lambda t: t[0])):
                dy, va = (8, "bottom") if (len(items) == 1 or rank == len(items) - 1) else ((-12, "top") if rank == 0 else (5, "bottom"))
                _pill(ax_l, (cx, cy), txt, (0, dy), col, va=va, size=8.1, alpha=0.80)
        hw = milestones[-1].get("hardware") or {}
        phys, vcpus = hw.get("physical_cores"), hw.get("vcpus")
        for ax in (ax_l, ax_r):
            if all_conc and max(all_conc) >= 8:
                ax.set_xscale("log", base=2)
            ax.set_xticks(all_conc)
            ax.get_xaxis().set_major_formatter(mticker.ScalarFormatter())
            ax.set_xlabel("Concurrent In-Flight Requests", fontweight="bold")
            for val, ls, col, lbl_txt, ha in ((phys, "--", "#94A3B8", f"{phys} phys ", "right"), (vcpus if vcpus != phys else None, ":", "#CBD5E1", f" {vcpus} vCPUs", "left")):
                if val and min(all_conc) <= val <= max(all_conc):
                    ax.axvline(val, color=col, linestyle=ls, linewidth=1.2)
                    ax.text(val, 0.97, lbl_txt, transform=ax.get_xaxis_transform(), fontsize=8.0, color="#475569" if ha == "right" else "#64748B", va="top", ha=ha)
        _auto_log_y(ax_r, all_p95, "p95 Latency", log_top_mult=2.15)
        ax_l.set_ylabel("Uncached Throughput (proofs / sec)", fontweight="bold")
        ax_l.set_ylim(0, max(1.0, max((float(p.get("throughput_pps") or 0.0) for r in milestones for p in r.get("concurrency_sweep", [])), default=1.0)) * 1.25)
        ax_l.legend(loc="upper left", fontsize=8.5)
        ax_r.legend(loc="upper left", fontsize=8.5)

    ax_l.set_title("Throughput Scaling vs Concurrency", fontsize=11.5, pad=8)
    ax_r.set_title("Tail Latency (p95) vs Concurrency", fontsize=11.5, pad=8)
    fig.suptitle(f"Kimina Lean Server: Concurrency Scaling (Baseline vs Milestones vs Final)  •  {_hw_subtitle(records)}", fontsize=13.2, fontweight="bold", color="#0F172A", y=1.01)
    fig.tight_layout()
    fig.savefig(out_path)
    plt.close(fig)


def plot_05_dashboard_summary(records: Sequence[Dict[str, Any]], out_path: Path) -> None:
    base, final, n, x = records[0], records[-1], len(records), np.arange(len(records))
    base_pps, final_pps = find_baseline_pps(records) or 1.0, float(_get(final, "summary", "uncached_throughput_pps", default=0.0) or 0.0)
    base_p95, final_p95 = _get(base, "summary", "uncached_p95_ms"), _get(final, "summary", "uncached_p95_ms")
    p95_red = ((base_p95 - final_p95) / base_p95 * 100.0) if (base_p95 and final_p95 and base_p95 > 0) else None
    base_pss = _get(base, "telemetry", "per_worker_pss_mb_mean") or _get(base, "telemetry", "per_worker_rss_mb_mean")
    final_pss = _get(final, "telemetry", "per_worker_pss_mb_mean") or _get(final, "telemetry", "per_worker_rss_mb_mean")
    final_cold, final_rec, final_acc = _get(final, "lifecycle", "cold_start_s"), _get(final, "lifecycle", "worker_recovery_s"), _get(final, "integrity", "classification_accuracy")
    all_ok, s_ticks = all(_get(r, "integrity", "integrity_ok", default=False) for r in records), [f"S{i}" for i in range(n)]

    fig = plt.figure(figsize=(17.5, 11.4))
    gs = GridSpec(3, 3, height_ratios=[0.50, 1.32, 1.28], hspace=0.52, wspace=0.46, figure=fig)

    ax_kpi = fig.add_subplot(gs[0, :])
    ax_kpi.axis("off")
    kpis = [
        ("Uncached Speedup", f"{final_pps / base_pps:.2f}×", f"{base_pps:.2f} → {final_pps:.2f} p/s", "#059669"),
        ("p95 Latency", f"{final_p95:.0f} ms" if final_p95 else "—", f"-{p95_red:.0f}% vs Baseline" if p95_red is not None else "Baseline recorded", "#2563EB"),
        ("Worker PSS / RAM", f"{final_pss:.0f} MB" if final_pss else "—", f"from {base_pss:.0f} MB/worker" if (base_pss and final_pss) else "smaps_rollup", "#0D9488"),
        ("Cold Start / Recovery", f"{final_cold:.1f}s / {final_rec:.2f}s" if (final_cold and final_rec) else (f"{final_rec:.2f}s rec" if final_rec else "—"), "TTFP / post-timeout", "#EA580C"),
        ("Verification Integrity", f"{final_acc * 100:.1f}%" if final_acc is not None else "—", "ALL STEPS PASS" if all_ok else "CHECK WARNINGS", "#059669" if all_ok else "#DC2626"),
    ]
    for idx, (title, val, sub, accent) in enumerate(kpis):
        x0 = 0.008 + idx * 0.203
        ax_kpi.add_patch(FancyBboxPatch((x0, 0.08), 0.172, 0.84, boxstyle="round,pad=0.008,rounding_size=0.04", facecolor="#F8FAFC", edgecolor=accent, linewidth=1.8, transform=ax_kpi.transAxes))
        for y_pos, txt, sz, wt, col in ((0.74, title, 9.0, "bold", "#475569"), (0.36, val, 14.5, "bold", accent), (0.14, sub, 8.2, "normal", "#64748B")):
            ax_kpi.text(x0 + 0.010, y_pos, txt, transform=ax_kpi.transAxes, fontsize=sz, fontweight=wt, color=col)

    ax1 = fig.add_subplot(gs[1, 0:2])
    _despine(ax1, keep_right=True)
    pps = [float(_get(r, "summary", "uncached_throughput_pps", default=0.0) or 0.0) for r in records]
    sps, max_p = [v / base_pps for v in pps], max(1.0, max(pps, default=1.0))
    bars = ax1.bar(x, pps, width=0.56, color=[CATEGORY_COLORS.get(str(r.get("category", "baseline")), "#2563EB") for r in records], edgecolor="#0F172A", linewidth=0.6, alpha=0.92)
    ax1_r = _twinx(ax1, "#DC2626", "Speedup (×)")
    ax1_r.plot(x, sps, color="#DC2626", marker="o", linewidth=2.1, markersize=6, markerfacecolor="#FFFFFF", markeredgewidth=1.8)
    ax1.set_ylim(0, max_p * 1.28)
    ax1_r.set_ylim(0, max_p * 1.28 / base_pps)
    for bar, v, sp in zip(bars, pps, sps):
        ax1.text(bar.get_x() + bar.get_width() / 2, v + max_p * 0.045, f"{v:.1f}\n({sp:.1f}×)", ha="center", va="bottom", fontsize=7.9, fontweight="bold", bbox=dict(boxstyle="round,pad=0.12", facecolor="#FFFFFF", edgecolor="none", alpha=0.86), zorder=8)
    _set_ticks(ax1, x, _short_labels(records, width=11, max_lines=2), size=7.2)
    ax1.set_ylabel("Uncached Proofs / sec", fontweight="bold")
    ax1.set_title("A. Step-by-Step Uncached Throughput Journey", fontsize=11.0, pad=8)

    ax2 = fig.add_subplot(gs[1, 2])
    _despine(ax2)
    lat_all: List[float] = []
    for lbl, key, col, mk, ls, lw in (("p50", "uncached_p50_ms", "#059669", "o", "-", 2.0), ("p95", "uncached_p95_ms", "#EA580C", "s", "-", 2.0), ("p99", "uncached_p99_ms", "#DC2626", "^", "--", 1.6)):
        vals = [v if (v := _get(r, "summary", key)) else np.nan for r in records]
        lat_all.extend(v for v in vals if isinstance(v, (int, float)) and not math.isnan(v) and v > 0)
        ax2.plot(x, vals, color=col, marker=mk, linestyle=ls, linewidth=lw, label=lbl)
    if lat_all and max(lat_all) / max(min(lat_all), 1e-3) > 10.0:
        ax2.set_yscale("log")
        ax2.yaxis.set_major_formatter(mticker.FuncFormatter(lambda y, _: f"{y:g}"))
    _set_ticks(ax2, x, s_ticks, size=8.3)
    ax2.set_ylabel("Uncached Latency (ms)", fontweight="bold")
    ax2.set_title("B. Latency Reduction (p50 / p95 / p99)", fontsize=11.0, pad=8)
    ax2.legend(loc="upper right", fontsize=8.5)

    ax3 = fig.add_subplot(gs[2, 0])
    _despine(ax3)
    tiers = [("tier_a_fast", "Tier A\nFast Mathlib"), ("tier_b_heavy", "Tier B\nHeavy Mathlib"), ("tier_c_mixed", "Tier C\nMixed/Edge")]
    tx, base_t, final_t = np.arange(3), [float(_get(base, "tiers", k, "throughput_pps", default=0.0) or 0.0) for k, _ in tiers], [float(_get(final, "tiers", k, "throughput_pps", default=0.0) or 0.0) for k, _ in tiers]
    for bar, bv in zip(ax3.bar(tx - 0.17, base_t, width=0.34, color=CATEGORY_COLORS["baseline"], label="Step 0 Baseline"), base_t):
        ax3.text(bar.get_x() + bar.get_width() / 2, bv, f"{bv:.1f}", ha="center", va="bottom", fontsize=7.8, color="#475569")
    if n > 1:
        for bar, bv, fv in zip(ax3.bar(tx + 0.17, final_t, width=0.34, color=CATEGORY_COLORS["combined"], label="Final Optimized"), base_t, final_t):
            ax3.text(bar.get_x() + bar.get_width() / 2, fv, f"{fv:.1f}\n({(fv / bv) if bv > 0 else 1.0:.1f}×)", ha="center", va="bottom", fontsize=8.0, fontweight="bold", color="#047857")
    ax3.set_ylim(0, max(1.0, max(base_t, default=0.0), max(final_t, default=0.0)) * 1.28)
    _set_ticks(ax3, tx, [lbl for _, lbl in tiers], size=8.8)
    ax3.set_ylabel("Throughput (proofs / sec)", fontweight="bold")
    ax3.set_title("C. Workload Tier Breakdown (Uncached)", fontsize=11.0, pad=8)
    ax3.legend(loc="upper right", fontsize=8.3)

    ax4 = fig.add_subplot(gs[2, 1])
    _despine(ax4, keep_right=True)
    pw_rss = [float(_get(r, "telemetry", "per_worker_rss_mb_mean", default=0.0) or 0.0) for r in records]
    pw_pss = [float(_get(r, "telemetry", "per_worker_pss_mb_mean", default=0.0) or 0.0) for r in records]
    caps = [_get(r, "telemetry", "est_worker_capacity_80pct_ram") for r in records]
    ax4.bar(x - 0.17, pw_rss, width=0.32, color="#CBD5E1", label="Worker RSS (MB)")
    ax4.bar(x + 0.17, pw_pss, width=0.32, color="#0D9488", label="Worker PSS (MB)")
    ax4.set_ylim(0, max(100.0, max(pw_rss, default=0.0), max(pw_pss, default=0.0)) * 1.44)
    _set_ticks(ax4, x, s_ticks, size=8.3)
    ax4.set_ylabel("MB / Worker", fontweight="bold")
    ax4_r = _twinx(ax4, "#EA580C", "Max Workers (80% RAM)")
    if any(isinstance(c, (int, float)) and c > 0 for c in caps):
        ax4_r.plot(x, [float(c) if isinstance(c, (int, float)) else np.nan for c in caps], color="#EA580C", marker="D", linewidth=2.0, label="RAM Worker Cap")
        ax4_r.set_ylim(0, max((float(c) for c in caps if isinstance(c, (int, float))), default=8.0) * 1.32)
    ax4.legend(handles=ax4.get_legend_handles_labels()[0] + ax4_r.get_legend_handles_labels()[0], loc="upper left", fontsize=7.8)
    ax4.set_title("D. Per-Worker Memory & Density", fontsize=11.0, pad=8)

    ax5 = fig.add_subplot(gs[2, 2])
    _despine(ax5)
    cached_steps = [r for r in records if _get(r, "tiers", "tier_cached", "throughput_pps")]
    if cached_steps:
        ref = cached_steps[-1]
        vals_cmp = [base_pps, float(_get(ref, "summary", "uncached_throughput_pps", default=0.0) or 0.0), float(_get(ref, "tiers", "tier_cached", "throughput_pps", default=0.0) or 0.0)]
        cbars = ax5.bar(np.arange(3), vals_cmp, width=0.55, color=[CATEGORY_COLORS["baseline"], CATEGORY_COLORS["combined"], CATEGORY_COLORS["caching"]], edgecolor="#0F172A", linewidth=0.8)
        cbars[2].set_hatch("//")
        for bar, v in zip(cbars, vals_cmp):
            ax5.text(bar.get_x() + bar.get_width() / 2, v, f"{v:.1f} p/s", ha="center", va="bottom", fontsize=8.8, fontweight="bold")
        if max(vals_cmp) / max(min(v for v in vals_cmp if v > 0), 1e-3) > 15.0:
            ax5.set_yscale("log")
            ax5.yaxis.set_major_formatter(mticker.FuncFormatter(lambda y, _: f"{y:g}"))
            ax5.set_ylim(bottom=max(0.1, min(vals_cmp) * 0.5), top=max(vals_cmp) * 2.8)
        else:
            ax5.set_ylim(0, max(vals_cmp) * 1.25)
        _set_ticks(ax5, np.arange(3), ["Baseline\nUncached", "Final\nUncached\n(Fresh Proofs)", "Final\nCached/Dedup\n(Separate)"], size=8.4)
        ax5.set_ylabel("Throughput (proofs / sec)", fontweight="bold")
    else:
        ax5.text(0.5, 0.55, "Cached / Deduped phase not yet recorded.\n\nUncached metrics use unique\ntheorem nonces + X-Bypass-Cache: 1.", ha="center", va="center", transform=ax5.transAxes, fontsize=9.2, color="#475569", bbox=dict(boxstyle="round,pad=0.5", facecolor="#F1F5F9", edgecolor="#CBD5E1"))
        ax5.set_xticks([])
        ax5.set_yticks([])
    ax5.set_title("E. Uncached vs Cached (Strictly Separate)", fontsize=11.0, pad=8)

    fig.suptitle(f"Mathlib Kimina Lean Server Optimization — Executive Dashboard\n{_hw_subtitle(records)}", fontsize=14.5, fontweight="bold", color="#0F172A", y=0.99)
    fig.savefig(out_path)
    plt.close(fig)


def generate_all_charts(records: Sequence[Dict[str, Any]], output_dir: Path) -> List[Path]:
    setup_style()
    output_dir.mkdir(parents=True, exist_ok=True)
    jobs = [
        ("01_throughput_progression.png", plot_01_throughput_progression),
        ("02_latency_progression.png", plot_02_latency_progression),
        ("03_memory_efficiency.png", plot_03_memory_efficiency),
        ("04_concurrency_scaling.png", plot_04_concurrency_scaling),
        ("05_dashboard_summary.png", plot_05_dashboard_summary),
    ]
    return [fn(records, out := output_dir / name) or out for name, fn in jobs]


def main() -> int:
    p = argparse.ArgumentParser(description="Generate publication-grade Lean server optimization charts")
    p.add_argument("--input", default=str(SCRIPT_DIR / "results.jsonl"))
    p.add_argument("--output-dir", default=str(SCRIPT_DIR.parent / "graphs"))
    args = p.parse_args()
    records = load_jsonl(Path(args.input))
    if not records:
        print(f"[plot] No records found in {args.input}; nothing to plot.", file=sys.stderr)
        return 1
    for out in generate_all_charts(records, Path(args.output_dir)):
        print(f"[plot] Wrote {out}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
