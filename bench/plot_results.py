#!/usr/bin/env python3
"""
Publication-grade progression charting pipeline for Kimina Lean Server optimization.

Reads canonical experiment ledger `results.jsonl` and generates 5 high-DPI (300 DPI)
charts in `lean_server_opt/graphs/`:
  1. 01_throughput_progression.png  - Step-by-step uncached throughput & speedup multiplier
  2. 02_latency_progression.png     - p50, p95, p99 latency progression across tiers
  3. 03_memory_efficiency.png       - Stack PSS/RSS GB, per-worker PSS/RSS MB & capacity
  4. 04_concurrency_scaling.png     - Throughput & p95 latency vs concurrency (milestones)
  5. 05_dashboard_summary.png       - Executive summary dashboard + tier breakdown + cached vs uncached

Usage:
  .venv/bin/python plot_results.py --input results.jsonl --output-dir ../graphs
  .venv/bin/python plot_results.py --demo --output-dir /tmp/demo_graphs
"""

from __future__ import annotations

import argparse
import math
import os
import sys
import textwrap
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

# Ensure matplotlib font cache uses a writable directory to avoid slow rebuild warnings
if not os.environ.get("MPLCONFIGDIR"):
    _mpl_dir = Path("/tmp/lean_server_opt_mpl")
    try:
        _mpl_dir.mkdir(parents=True, exist_ok=True)
        os.environ["MPLCONFIGDIR"] = str(_mpl_dir)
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
BENCH_DIR = SCRIPT_DIR.parent / "bench"
for _p in (str(SCRIPT_DIR), str(BENCH_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from ledger import find_baseline_pps, load_jsonl


# Colorblind-safe, high-contrast publication palette by optimization category
CATEGORY_COLORS: Dict[str, str] = {
    "baseline": "#475569",   # Slate
    "runtime": "#2563EB",    # Cobalt blue
    "os": "#0D9488",         # Teal
    "server": "#EA580C",     # Burnt orange
    "caching": "#7C3AED",    # Vivid purple
    "combined": "#059669",   # Emerald
}

CATEGORY_LABELS: Dict[str, str] = {
    "baseline": "Baseline",
    "runtime": "Lean / REPL Runtime",
    "os": "OS & Kernel",
    "server": "Server & Pool",
    "caching": "Caching / Dedup",
    "combined": "Combined / Final",
}


def setup_style() -> None:
    plt.rcParams.update(
        {
            "figure.facecolor": "#FFFFFF",
            "axes.facecolor": "#FAFBFC",
            "axes.edgecolor": "#CBD5E1",
            "axes.linewidth": 0.9,
            "axes.grid": True,
            "grid.color": "#E2E8F0",
            "grid.linestyle": "--",
            "grid.linewidth": 0.7,
            "grid.alpha": 0.85,
            "axes.axisbelow": True,
            "font.family": "sans-serif",
            "font.sans-serif": ["DejaVu Sans", "Arial", "Helvetica"],
            "font.size": 10,
            "axes.titlesize": 12.5,
            "axes.titleweight": "bold",
            "axes.labelsize": 10.5,
            "axes.labelcolor": "#1E293B",
            "xtick.color": "#334155",
            "ytick.color": "#334155",
            "legend.frameon": True,
            "legend.facecolor": "#FFFFFF",
            "legend.edgecolor": "#CBD5E1",
            "legend.fontsize": 9.2,
            "savefig.dpi": 300,
            "savefig.bbox": "tight",
            "savefig.pad_inches": 0.22,
        }
    )


def _despine(ax: plt.Axes, keep_right: bool = False) -> None:
    ax.spines["top"].set_visible(False)
    if not keep_right:
        ax.spines["right"].set_visible(False)


def _wrap_label(label: str, width: int = 16) -> str:
    return "\n".join(textwrap.wrap(str(label), width=width, break_long_words=False))


def _short_labels(records: Sequence[Dict[str, Any]], width: int = 15, max_lines: int = 3) -> List[str]:
    out: List[str] = []
    for r in records:
        txt = str(r.get("label") or r.get("step_id", ""))
        lines = textwrap.wrap(txt, width=width, break_long_words=False)
        if len(lines) > max_lines:
            lines = lines[:max_lines]
            lines[-1] = lines[-1][: max(3, width - 1)].rstrip() + "…"
        out.append("\n".join(lines))
    return out


def _compact_tick_labels(records: Sequence[Dict[str, Any]], max_chars: int = 20) -> List[str]:
    """Single-line compact labels ideal for rotated ticks in multi-panel figures."""
    out: List[str] = []
    for i, r in enumerate(records):
        lbl = str(r.get("label") or r.get("step_id", f"S{i}"))
        # Normalize "Step 0: ..." -> "S0: ..." for crispness in tight subplots
        if lbl.lower().startswith("step "):
            lbl = "S" + lbl[5:]
        if len(lbl) > max_chars:
            lbl = lbl[: max_chars - 1].rstrip() + "…"
        out.append(lbl)
    return out


def _get_nested(rec: Dict[str, Any], *keys: str, default: Any = None) -> Any:
    cur: Any = rec
    for k in keys:
        if not isinstance(cur, dict) or k not in cur:
            return default
        cur = cur[k]
    return cur


def _hw_subtitle(records: Sequence[Dict[str, Any]]) -> str:
    if not records:
        return ""
    hw = records[-1].get("hardware") or {}
    vcpus = hw.get("vcpus")
    phys = hw.get("physical_cores")
    ram = hw.get("ram_total_gb")
    cpu_model = hw.get("cpu_model") or ""
    if len(cpu_model) > 42:
        cpu_model = cpu_model[:39] + "..."
    parts = []
    if vcpus:
        parts.append(f"{vcpus} vCPUs ({phys} phys)" if phys else f"{vcpus} vCPUs")
    if ram:
        parts.append(f"{ram:.0f} GB RAM")
    if cpu_model:
        parts.append(cpu_model)
    prof = records[-1].get("profile")
    if prof:
        parts.append(f"profile={prof}")
    return " | ".join(parts)


def _pick_scaling_milestones(records: Sequence[Dict[str, Any]], max_curves: int = 5) -> List[Dict[str, Any]]:
    """Select Baseline, key inflection/category milestones, and Final among steps with sweep data."""
    with_sweep = [r for r in records if r.get("concurrency_sweep")]
    if len(with_sweep) <= max_curves:
        return with_sweep

    selected_idx = {0, len(with_sweep) - 1}
    # Pick steps with largest relative uncached throughput jump
    scored: List[Tuple[float, int]] = []
    for i in range(1, len(with_sweep) - 1):
        prev_p = _get_nested(with_sweep[i - 1], "summary", "uncached_throughput_pps", default=0.0) or 0.0
        cur_p = _get_nested(with_sweep[i], "summary", "uncached_throughput_pps", default=0.0) or 0.0
        gain = (cur_p - prev_p) / max(prev_p, 1e-6)
        scored.append((gain, i))
    scored.sort(reverse=True)
    for _, idx in scored:
        if len(selected_idx) >= max_curves:
            break
        selected_idx.add(idx)

    return [with_sweep[i] for i in sorted(selected_idx)]


# ---------------------------------------------------------------------------
# Chart 1: Uncached Throughput Progression & Speedup Multiplier
# ---------------------------------------------------------------------------

def plot_01_throughput_progression(records: Sequence[Dict[str, Any]], out_path: Path) -> None:
    n = len(records)
    fig_w = max(10.5, min(18.0, 4.5 + n * 1.45))
    fig, ax = plt.subplots(figsize=(fig_w, 6.2))
    _despine(ax, keep_right=True)

    x = np.arange(n)
    use_rot = n > 11
    labels = _compact_tick_labels(records, max_chars=24) if use_rot else _short_labels(records, width=15 if n <= 8 else 12)
    pps = [float(_get_nested(r, "summary", "uncached_throughput_pps", default=0.0) or 0.0) for r in records]
    tier_a = [_get_nested(r, "tiers", "tier_a_fast", "throughput_pps") for r in records]
    tier_b = [_get_nested(r, "tiers", "tier_b_heavy", "throughput_pps") for r in records]
    cats = [str(r.get("category", "baseline")) for r in records]
    colors = [CATEGORY_COLORS.get(c, "#2563EB") for c in cats]

    base_pps = find_baseline_pps(list(records)) or (pps[0] if pps and pps[0] > 0 else 1.0)
    speedups = [v / base_pps for v in pps]

    bars = ax.bar(x, pps, width=0.58, color=colors, edgecolor="#0F172A", linewidth=0.7, alpha=0.92, zorder=3)

    # Overlay Tier A / Tier B subtle reference markers if present
    if any(v is not None for v in tier_a):
        ax.scatter(
            x,
            [v if v is not None else np.nan for v in tier_a],
            marker="^",
            s=48,
            color="#0F172A",
            facecolor="#FFFFFF",
            linewidth=1.3,
            zorder=5,
            label="Tier A (Fast Mathlib) p/s",
        )
    if any(v is not None for v in tier_b):
        ax.scatter(
            x,
            [v if v is not None else np.nan for v in tier_b],
            marker="v",
            s=48,
            color="#475569",
            facecolor="#E2E8F0",
            linewidth=1.2,
            zorder=5,
            label="Tier B (Heavy Mathlib) p/s",
        )

    # Speedup multiplier secondary axis
    ax2 = ax.twinx()
    ax2.spines["top"].set_visible(False)
    ax2.grid(False)
    ax2.plot(
        x,
        speedups,
        color="#DC2626",
        marker="o",
        markersize=7,
        linewidth=2.3,
        markerfacecolor="#FFFFFF",
        markeredgewidth=2.1,
        zorder=6,
        label="Speedup vs Baseline (×)",
    )

    max_y = max(1.0, max(pps, default=1.0), max((v for v in tier_a if v is not None), default=0.0))
    y_top = max_y * 1.32
    ax.set_ylim(0, y_top)
    # Lock secondary speedup axis mathematically to primary axis (speedup = pps / base_pps)
    ax2.set_ylim(0, y_top / base_pps)

    # Direct bar & speedup annotations anchored cleanly to each bar top (and Tier A labeled separately)
    for i, (bar, val, sp) in enumerate(zip(bars, pps, speedups)):
        delta_txt = ""
        if i > 0 and pps[i - 1] > 0:
            pct = (val - pps[i - 1]) / pps[i - 1] * 100.0
            if abs(pct) >= 1.0:
                sign = "+" if pct > 0 else ""
                delta_txt = f" ({sign}{pct:.0f}%)"
        bx = bar.get_x() + bar.get_width() / 2.0
        ax.text(
            bx,
            val + max_y * 0.032,
            f"{val:.1f} p/s\n{sp:.2f}×{delta_txt}",
            ha="center",
            va="bottom",
            fontsize=7.1 if n >= 12 else 8.3,
            fontweight="bold",
            color="#0F172A",
            bbox=dict(boxstyle="round,pad=0.14" if n >= 12 else "round,pad=0.18", facecolor="#FFFFFF", edgecolor="#CBD5E1", linewidth=0.5, alpha=0.94),
            zorder=8,
        )
        # Label Tier A fast-proof peak directly above triangle when clearly separated from bar top
        if tier_a[i] is not None and float(tier_a[i]) > val * 1.45:
            ax.text(
                bx,
                float(tier_a[i]) + max_y * 0.032,
                f"A: {float(tier_a[i]):.0f}" if n >= 12 else f"Tier A: {float(tier_a[i]):.0f} p/s",
                ha="center",
                va="bottom",
                fontsize=7.3 if n >= 12 else 7.8,
                fontweight="bold",
                color="#334155",
                zorder=8,
            )
        if not _get_nested(records[i], "integrity", "integrity_ok", default=True):
            ax.text(
                bar.get_x() + bar.get_width() / 2.0,
                max_y * 0.03,
                "INTEGRITY WARN",
                ha="center",
                va="bottom",
                fontsize=7.2,
                fontweight="bold",
                color="#B91C1C",
                rotation=90,
            )

    ax.set_xticks(x)
    ax.set_xticklabels(labels, fontsize=8.4 if use_rot else 9.0, rotation=26 if use_rot else 0, ha="right" if use_rot else "center")
    ax.set_ylabel("Uncached Proof Throughput (proofs / sec)", fontweight="bold")
    ax2.set_ylabel("Speedup Multiplier vs Step 0 Baseline (×)", fontweight="bold", color="#DC2626")
    ax2.tick_params(axis="y", colors="#DC2626")
    ax2.yaxis.set_major_formatter(mticker.FormatStrFormatter("%.1f×"))

    # Category legend + line/marker legend
    used_cats = list(dict.fromkeys(cats))
    cat_handles = [
        Patch(facecolor=CATEGORY_COLORS.get(c, "#2563EB"), edgecolor="#0F172A", linewidth=0.6, label=CATEGORY_LABELS.get(c, c))
        for c in used_cats
    ]
    h1, l1 = ax.get_legend_handles_labels()
    h2, l2 = ax2.get_legend_handles_labels()
    ax.legend(
        handles=cat_handles + h1 + h2,
        loc="upper left",
        ncol=min(4, len(cat_handles) + len(h1) + len(h2)),
        framealpha=0.95,
    )

    subtitle = _hw_subtitle(records)
    fig.suptitle(
        "Kimina Lean Server: Uncached Mathlib Throughput Progression",
        fontsize=14.5,
        fontweight="bold",
        color="#0F172A",
        y=0.99,
    )
    ax.set_title(
        f"Unique fresh theorems per request (cache bypassed)  •  {subtitle}",
        fontsize=9.6,
        fontweight="normal",
        color="#475569",
        pad=12,
    )

    fig.tight_layout(rect=[0, 0, 1, 0.95])
    fig.savefig(out_path)
    plt.close(fig)


# ---------------------------------------------------------------------------
# Chart 2: Latency Progression (p50, p95, p99 across Overall / Tier A / Tier B)
# ---------------------------------------------------------------------------

def plot_02_latency_progression(records: Sequence[Dict[str, Any]], out_path: Path) -> None:
    n = len(records)
    fig_w = max(13.5, min(18.5, 7.5 + n * 1.15))
    fig, axes = plt.subplots(1, 3, figsize=(fig_w, 5.6), sharey=False)

    x = np.arange(n)
    labels = _compact_tick_labels(records, max_chars=20)

    panels = [
        (
            "Overall Uncached (Tier A + B)",
            [
                ("p50 (median)", [_get_nested(r, "summary", "uncached_p50_ms") for r in records], "#059669", "o", "-"),
                ("p95", [_get_nested(r, "summary", "uncached_p95_ms") for r in records], "#EA580C", "s", "-"),
                ("p99", [_get_nested(r, "summary", "uncached_p99_ms") for r in records], "#DC2626", "^", "--"),
            ],
        ),
        (
            "Tier A: Fast Mathlib",
            [
                ("p50 (median)", [_get_nested(r, "tiers", "tier_a_fast", "p50_ms") for r in records], "#059669", "o", "-"),
                ("p95", [_get_nested(r, "tiers", "tier_a_fast", "p95_ms") for r in records], "#EA580C", "s", "-"),
                ("p99", [_get_nested(r, "tiers", "tier_a_fast", "p99_ms") for r in records], "#DC2626", "^", "--"),
            ],
        ),
        (
            "Tier B: Heavy Mathlib",
            [
                ("p50 (median)", [_get_nested(r, "tiers", "tier_b_heavy", "p50_ms") for r in records], "#059669", "o", "-"),
                ("p95", [_get_nested(r, "tiers", "tier_b_heavy", "p95_ms") for r in records], "#EA580C", "s", "-"),
                ("p99", [_get_nested(r, "tiers", "tier_b_heavy", "p99_ms") for r in records], "#DC2626", "^", "--"),
            ],
        ),
    ]

    for ax, (title, series) in zip(axes, panels):
        _despine(ax)
        all_vals: List[float] = []
        for s_name, vals, color, marker, ls in series:
            arr = [float(v) if isinstance(v, (int, float)) and v > 0 else np.nan for v in vals]
            all_vals.extend([v for v in arr if not math.isnan(v)])
            ax.plot(
                x,
                arr,
                label=s_name,
                color=color,
                marker=marker,
                linestyle=ls,
                linewidth=2.0,
                markersize=6,
                markerfacecolor="#FFFFFF",
                markeredgewidth=1.8,
            )
            # Annotate first and last valid points cleanly without vertical collisions
            valid_pts = [(i, v) for i, v in enumerate(arr) if not math.isnan(v)]
            if valid_pts:
                endpoints = [valid_pts[0]] if len(valid_pts) == 1 else [valid_pts[0], valid_pts[-1]]
                for idx_pt, v_pt in endpoints:
                    if s_name == "p99":
                        dy, va = 9, "bottom"
                    elif s_name == "p95":
                        dy, va = -7, "top"
                    else:
                        dy, va = -16, "top"
                    ax.annotate(
                        f"{v_pt:.0f}ms",
                        xy=(idx_pt, v_pt),
                        xytext=(0, dy),
                        textcoords="offset points",
                        ha="center",
                        va=va,
                        fontsize=7.9,
                        fontweight="bold",
                        color=color,
                        bbox=dict(boxstyle="round,pad=0.10", facecolor="#FFFFFF", edgecolor="none", alpha=0.78),
                    )

        # Auto log-scale if dynamic range exceeds 10x
        if all_vals and (max(all_vals) / max(min(all_vals), 1e-3) > 10.0):
            ax.set_yscale("log")
            ax.yaxis.set_major_formatter(mticker.FuncFormatter(lambda y, _: f"{y:g}"))
            ax.set_ylabel("Latency (ms, log scale)")
        else:
            if all_vals:
                ax.set_ylim(0, max(all_vals) * 1.25)
            ax.set_ylabel("Latency (ms)")

        ax.set_title(title, fontsize=11.2, pad=8)
        ax.set_xticks(x)
        ax.set_xticklabels(labels, fontsize=8.3, rotation=32 if n > 3 else 0, ha="right" if n > 3 else "center")
        ax.legend(loc="upper right", framealpha=0.92)

    fig.suptitle(
        "Kimina Lean Server: End-to-End Uncached Latency Progression (p50 / p95 / p99)",
        fontsize=14.0,
        fontweight="bold",
        color="#0F172A",
        y=1.01,
    )
    fig.tight_layout(w_pad=2.2)
    fig.savefig(out_path)
    plt.close(fig)


# ---------------------------------------------------------------------------
# Chart 3: Memory Efficiency (Total Stack RAM + Per-Worker PSS/RSS + Capacity)
# ---------------------------------------------------------------------------

def plot_03_memory_efficiency(records: Sequence[Dict[str, Any]], out_path: Path) -> None:
    n = len(records)
    fig_w = max(13.2, min(18.5, 7.5 + n * 1.1))
    fig, (ax_l, ax_r) = plt.subplots(1, 2, figsize=(fig_w, 5.8))

    x = np.arange(n)
    labels = _compact_tick_labels(records, max_chars=22)
    w = 0.34

    # Left panel: Stack Peak RSS vs Peak PSS (GB) + Host RAM used
    stack_rss = [float(_get_nested(r, "telemetry", "stack_rss_peak_gb", default=0.0) or 0.0) for r in records]
    stack_pss = [_get_nested(r, "telemetry", "stack_pss_peak_gb") for r in records]
    host_used = [_get_nested(r, "telemetry", "host_ram_used_peak_gb") for r in records]
    host_total = max((_get_nested(r, "telemetry", "host_ram_total_gb", default=0.0) or 0.0) for r in records)

    _despine(ax_l)
    b1 = ax_l.bar(x - w / 2, stack_rss, width=w, color="#94A3B8", edgecolor="#334155", linewidth=0.6, label="Stack Peak RSS (GB)")
    pss_plot = [float(v) if isinstance(v, (int, float)) else 0.0 for v in stack_pss]
    has_pss = any(isinstance(v, (int, float)) and v > 0 for v in stack_pss)
    if has_pss:
        b2 = ax_l.bar(x + w / 2, pss_plot, width=w, color="#0D9488", edgecolor="#0F172A", linewidth=0.6, label="Stack Peak PSS (True Physical RAM, GB)", zorder=3)
        for bar, v in zip(b2, pss_plot):
            if v > 0:
                ax_l.annotate(
                    f"{v:.1f}G",
                    xy=(bar.get_x() + bar.get_width() / 2, v),
                    xytext=(4, 5),
                    textcoords="offset points",
                    ha="center",
                    va="bottom",
                    fontsize=7.8,
                    fontweight="bold",
                    color="#0F766E",
                    bbox=dict(boxstyle="round,pad=0.12", facecolor="#FFFFFF", edgecolor="#CCFBF1", linewidth=0.4, alpha=0.92),
                    zorder=9,
                )
    for bar, v in zip(b1, stack_rss):
        if v > 0:
            ax_l.text(bar.get_x() + bar.get_width() / 2, v + 6, f"{v:.1f}G", ha="center", va="bottom", fontsize=7.8, color="#475569")

    if any(isinstance(v, (int, float)) and v > 0 for v in host_used):
        ax_l.plot(
            x,
            [float(v) if isinstance(v, (int, float)) else np.nan for v in host_used],
            color="#2563EB",
            marker="D",
            markersize=5.5,
            linewidth=1.8,
            linestyle="--",
            label="Host Peak RAM Used (GB)",
        )

    max_l = max(
        max(stack_rss, default=1.0),
        max(pss_plot, default=1.0),
        max((v for v in host_used if isinstance(v, (int, float))), default=0.0),
    )
    if host_total > 0 and max_l > host_total * 0.4:
        ax_l.axhline(host_total, color="#DC2626", linestyle=":", linewidth=1.4, label=f"VM Total RAM ({host_total:.0f} GB)")
        max_l = max(max_l, host_total)
    ax_l.set_ylim(0, max(1.0, max_l) * 1.32)
    ax_l.set_xticks(x)
    ax_l.set_xticklabels(labels, fontsize=8.5, rotation=28 if n > 4 else 0, ha="right" if n > 4 else "center")
    ax_l.set_ylabel("Memory (GiB)", fontweight="bold")
    ax_l.set_title("Total Stack RAM Footprint (RSS vs Physical PSS)", fontsize=11.2, pad=8)
    ax_l.legend(loc="upper left", fontsize=8.4)

    # Right panel: Per-Worker Mean RSS vs PSS (MB) + Estimated Worker Capacity
    pw_rss = [float(_get_nested(r, "telemetry", "per_worker_rss_mb_mean", default=0.0) or 0.0) for r in records]
    pw_pss = [float(_get_nested(r, "telemetry", "per_worker_pss_mb_mean", default=0.0) or 0.0) for r in records]
    workers_peak = [_get_nested(r, "telemetry", "repl_workers_peak") for r in records]
    cap_80 = [_get_nested(r, "telemetry", "est_worker_capacity_80pct_ram") for r in records]

    _despine(ax_r, keep_right=True)
    r1 = ax_r.bar(x - w / 2, pw_rss, width=w, color="#CBD5E1", edgecolor="#475569", linewidth=0.6, label="Per-Worker RSS (MB)", zorder=2)
    r2 = ax_r.bar(x + w / 2, pw_pss, width=w, color="#2563EB", edgecolor="#0F172A", linewidth=0.6, label="Per-Worker PSS (MB)", zorder=3)
    for bar, v in zip(r2, pw_pss):
        if v > 0:
            ax_r.annotate(
                f"{v:.0f}",
                xy=(bar.get_x() + bar.get_width() / 2, v),
                xytext=(0, 3),
                textcoords="offset points",
                ha="center",
                va="bottom",
                fontsize=7.6,
                fontweight="bold",
                color="#1D4ED8",
                bbox=dict(boxstyle="round,pad=0.10", facecolor="#FFFFFF", edgecolor="#DBEAFE", linewidth=0.4, alpha=0.92),
                zorder=9,
            )
    for bar, v in zip(r1, pw_rss):
        if v > 0:
            ax_r.text(bar.get_x() + bar.get_width() / 2, v + max(pw_rss, default=100.0) * 0.015, f"{v:.0f}", ha="center", va="bottom", fontsize=7.5, color="#64748B")

    max_pw = max(max(pw_rss, default=1.0), max(pw_pss, default=1.0))
    ax_r.set_ylim(0, max(100.0, max_pw) * 1.48)
    ax_r.set_xticks(x)
    ax_r.set_xticklabels(labels, fontsize=8.5, rotation=28 if n > 4 else 0, ha="right" if n > 4 else "center")
    ax_r.set_ylabel("Per-Worker Memory (MiB)", fontweight="bold")

    ax_r2 = ax_r.twinx()
    ax_r2.spines["top"].set_visible(False)
    ax_r2.grid(False)
    if any(isinstance(v, (int, float)) and v > 0 for v in cap_80):
        c_arr = [float(v) if isinstance(v, (int, float)) else np.nan for v in cap_80]
        ax_r2.plot(x, c_arr, color="#059669", marker="o", linewidth=2.1, markersize=6, label="Est. Worker Capacity (80% RAM)", zorder=6)
        for xi, ci in zip(x, c_arr):
            if not math.isnan(ci):
                ax_r2.annotate(
                    f"{int(ci)}w",
                    xy=(xi, ci),
                    xytext=(0, 8),
                    textcoords="offset points",
                    ha="center",
                    fontsize=7.9,
                    fontweight="bold",
                    color="#047857",
                    bbox=dict(boxstyle="round,pad=0.12", facecolor="#FFFFFF", edgecolor="none", alpha=0.82),
                    zorder=8,
                )
    if any(isinstance(v, (int, float)) and v > 0 for v in workers_peak):
        w_arr = [float(v) if isinstance(v, (int, float)) else np.nan for v in workers_peak]
        ax_r2.plot(x, w_arr, color="#EA580C", marker="s", linestyle="--", linewidth=1.8, markersize=5.5, label="Active REPL Workers (peak)", zorder=6)
    max_cap = max(
        max((v for v in cap_80 if isinstance(v, (int, float))), default=8),
        max((v for v in workers_peak if isinstance(v, (int, float))), default=8),
    )
    ax_r2.set_ylim(0, max_cap * 1.38)
    ax_r2.set_ylabel("Worker Count / Capacity", fontweight="bold", color="#059669")
    ax_r2.tick_params(axis="y", colors="#059669")

    h1, l1 = ax_r.get_legend_handles_labels()
    h2, l2 = ax_r2.get_legend_handles_labels()
    ax_r.legend(handles=h1 + h2, loc="upper left", fontsize=8.2)
    ax_r.set_title("Per-Worker Footprint (PSS vs RSS) & RAM Capacity", fontsize=11.2, pad=8)

    fig.suptitle(
        "Kimina Lean Server: Memory Efficiency & Mathlib Worker Density",
        fontsize=14.0,
        fontweight="bold",
        color="#0F172A",
        y=1.01,
    )
    fig.tight_layout()
    fig.savefig(out_path)
    plt.close(fig)


# ---------------------------------------------------------------------------
# Chart 4: Concurrency Scaling (Throughput & p95 Latency vs Concurrency)
# ---------------------------------------------------------------------------

def plot_04_concurrency_scaling(records: Sequence[Dict[str, Any]], out_path: Path) -> None:
    milestones = _pick_scaling_milestones(records, max_curves=5)
    fig, (ax_l, ax_r) = plt.subplots(1, 2, figsize=(13.2, 5.5))
    _despine(ax_l)
    _despine(ax_r)

    palette = ["#475569", "#2563EB", "#7C3AED", "#EA580C", "#059669"]
    markers = ["o", "s", "^", "D", "P"]

    if not milestones:
        for ax in (ax_l, ax_r):
            ax.text(0.5, 0.5, "No concurrency sweep data recorded yet.", ha="center", va="center", transform=ax.transAxes, color="#64748B")
    else:
        all_conc = sorted({int(pt["concurrency"]) for r in milestones for pt in r.get("concurrency_sweep", [])})
        all_p95: List[float] = []

        peak_annots: List[Tuple[int, float, str, str]] = []
        for idx, rec in enumerate(milestones):
            pts = sorted(rec.get("concurrency_sweep", []), key=lambda d: int(d["concurrency"]))
            cs = [int(p["concurrency"]) for p in pts]
            tputs = [float(p.get("throughput_pps") or 0.0) for p in pts]
            p95s = [float(p.get("p95_ms") or 0.0) for p in pts]
            all_p95.extend([v for v in p95s if v > 0])

            color = palette[idx % len(palette)]
            if idx == 0:
                color = CATEGORY_COLORS["baseline"]
            elif idx == len(milestones) - 1 and len(milestones) > 1:
                color = CATEGORY_COLORS["combined"]
            lw = 2.6 if idx in (0, len(milestones) - 1) else 1.8
            lbl = rec.get("label") or rec.get("step_id")

            ax_l.plot(cs, tputs, label=lbl, color=color, marker=markers[idx % len(markers)], linewidth=lw, markersize=6.5)
            ax_r.plot(cs, p95s, label=lbl, color=color, marker=markers[idx % len(markers)], linewidth=lw, markersize=6.5)

            if tputs:
                best_i = int(np.argmax(tputs))
                peak_annots.append((cs[best_i], tputs[best_i], f"{tputs[best_i]:.1f}", color))

        # Place peak labels with collision-avoidance vertical offsets for shared peak x
        by_x: Dict[int, List[Tuple[float, str, str]]] = {}
        for cx, cy, txt, col in peak_annots:
            by_x.setdefault(cx, []).append((cy, txt, col))
        for cx, items in by_x.items():
            items.sort(key=lambda t: t[0])
            for rank, (cy, txt, col) in enumerate(items):
                if len(items) == 1:
                    dy, va = 8, "bottom"
                elif rank == 0:
                    dy, va = -12, "top"
                elif rank == len(items) - 1:
                    dy, va = 8, "bottom"
                else:
                    dy, va = 5, "bottom"
                ax_l.annotate(
                    txt,
                    xy=(cx, cy),
                    xytext=(0, dy),
                    textcoords="offset points",
                    ha="center",
                    va=va,
                    fontsize=8.1,
                    fontweight="bold",
                    color=col,
                    bbox=dict(boxstyle="round,pad=0.10", facecolor="#FFFFFF", edgecolor="none", alpha=0.80),
                )

        # Reference vertical markers for VM physical cores / vCPUs (opposite sides -> zero overlap)
        hw = milestones[-1].get("hardware") or {}
        phys = hw.get("physical_cores")
        vcpus = hw.get("vcpus")
        for ax in (ax_l, ax_r):
            if all_conc and max(all_conc) >= 8:
                ax.set_xscale("log", base=2)
            ax.set_xticks(all_conc)
            ax.get_xaxis().set_major_formatter(mticker.ScalarFormatter())
            ax.set_xlabel("Concurrent In-Flight Requests", fontweight="bold")
            if phys and min(all_conc) <= phys <= max(all_conc):
                ax.axvline(phys, color="#94A3B8", linestyle="--", linewidth=1.2)
                ax.text(phys, 0.97, f"{phys} phys ", transform=ax.get_xaxis_transform(), fontsize=8.0, color="#475569", va="top", ha="right")
            if vcpus and vcpus != phys and min(all_conc) <= vcpus <= max(all_conc):
                ax.axvline(vcpus, color="#CBD5E1", linestyle=":", linewidth=1.2)
                ax.text(vcpus, 0.97, f" {vcpus} vCPUs", transform=ax.get_xaxis_transform(), fontsize=8.0, color="#64748B", va="top", ha="left")

        if all_p95 and max(all_p95) / max(min(all_p95), 1e-3) > 10.0:
            ax_r.set_yscale("log")
            ax_r.set_ylim(min(all_p95) * 0.72, max(all_p95) * 2.15)
            ax_r.yaxis.set_major_formatter(mticker.FuncFormatter(lambda y, _: f"{y:g}"))
            ax_r.set_ylabel("p95 Latency (ms, log scale)", fontweight="bold")
        else:
            ax_r.set_ylabel("p95 Latency (ms)", fontweight="bold")

        ax_l.set_ylabel("Uncached Throughput (proofs / sec)", fontweight="bold")
        max_tput = max((float(p.get("throughput_pps") or 0.0) for r in milestones for p in r.get("concurrency_sweep", [])), default=1.0)
        ax_l.set_ylim(0, max(1.0, max_tput) * 1.25)
        ax_l.legend(loc="upper left", fontsize=8.5)
        ax_r.legend(loc="upper left", fontsize=8.5)

    ax_l.set_title("Throughput Scaling vs Concurrency", fontsize=11.5, pad=8)
    ax_r.set_title("Tail Latency (p95) vs Concurrency", fontsize=11.5, pad=8)
    fig.suptitle(
        f"Kimina Lean Server: Concurrency Scaling (Baseline vs Milestones vs Final)  •  {_hw_subtitle(records)}",
        fontsize=13.2,
        fontweight="bold",
        color="#0F172A",
        y=1.01,
    )
    fig.tight_layout()
    fig.savefig(out_path)
    plt.close(fig)


# ---------------------------------------------------------------------------
# Chart 5: Combined Executive Summary Dashboard
# ---------------------------------------------------------------------------

def plot_05_dashboard_summary(records: Sequence[Dict[str, Any]], out_path: Path) -> None:
    base = records[0]
    final = records[-1]
    base_pps = find_baseline_pps(list(records)) or 1.0
    final_pps = float(_get_nested(final, "summary", "uncached_throughput_pps", default=0.0) or 0.0)
    speedup = final_pps / base_pps if base_pps > 0 else 1.0

    base_p95 = _get_nested(base, "summary", "uncached_p95_ms")
    final_p95 = _get_nested(final, "summary", "uncached_p95_ms")
    p95_red = ((base_p95 - final_p95) / base_p95 * 100.0) if (base_p95 and final_p95 and base_p95 > 0) else None

    base_pss = _get_nested(base, "telemetry", "per_worker_pss_mb_mean") or _get_nested(base, "telemetry", "per_worker_rss_mb_mean")
    final_pss = _get_nested(final, "telemetry", "per_worker_pss_mb_mean") or _get_nested(final, "telemetry", "per_worker_rss_mb_mean")

    final_cold = _get_nested(final, "lifecycle", "cold_start_s")
    final_rec = _get_nested(final, "lifecycle", "worker_recovery_s")
    final_acc = _get_nested(final, "integrity", "classification_accuracy")
    all_ok = all(_get_nested(r, "integrity", "integrity_ok", default=False) for r in records)

    fig = plt.figure(figsize=(17.5, 11.4))
    gs = GridSpec(3, 3, height_ratios=[0.50, 1.32, 1.28], hspace=0.52, wspace=0.46, figure=fig)

    # --- Top KPI Banner ---
    ax_kpi = fig.add_subplot(gs[0, :])
    ax_kpi.axis("off")

    kpis = [
        ("Uncached Speedup", f"{speedup:.2f}×", f"{base_pps:.2f} → {final_pps:.2f} p/s", "#059669"),
        (
            "p95 Latency",
            f"{final_p95:.0f} ms" if final_p95 else "—",
            f"-{p95_red:.0f}% vs Baseline" if p95_red is not None else "Baseline recorded",
            "#2563EB",
        ),
        (
            "Worker PSS / RAM",
            f"{final_pss:.0f} MB" if final_pss else "—",
            f"from {base_pss:.0f} MB/worker" if (base_pss and final_pss) else "smaps_rollup",
            "#0D9488",
        ),
        (
            "Cold Start / Recovery",
            f"{final_cold:.1f}s / {final_rec:.2f}s" if (final_cold and final_rec) else (f"{final_rec:.2f}s rec" if final_rec else "—"),
            "TTFP / post-timeout",
            "#EA580C",
        ),
        (
            "Verification Integrity",
            f"{final_acc*100:.1f}%" if final_acc is not None else "—",
            "ALL STEPS PASS" if all_ok else "CHECK WARNINGS",
            "#059669" if all_ok else "#DC2626",
        ),
    ]

    card_w = 0.172
    gap = 0.031
    for idx, (k_title, k_val, k_sub, accent) in enumerate(kpis):
        x0 = 0.008 + idx * (card_w + gap)
        box = FancyBboxPatch(
            (x0, 0.08),
            card_w,
            0.84,
            boxstyle="round,pad=0.008,rounding_size=0.04",
            facecolor="#F8FAFC",
            edgecolor=accent,
            linewidth=1.8,
            transform=ax_kpi.transAxes,
        )
        ax_kpi.add_patch(box)
        ax_kpi.text(x0 + 0.010, 0.74, k_title, transform=ax_kpi.transAxes, fontsize=9.0, fontweight="bold", color="#475569")
        ax_kpi.text(x0 + 0.010, 0.36, k_val, transform=ax_kpi.transAxes, fontsize=14.5, fontweight="bold", color=accent)
        ax_kpi.text(x0 + 0.010, 0.14, k_sub, transform=ax_kpi.transAxes, fontsize=8.2, color="#64748B")

    # --- Panel 1 (Row 1, Col 0-1): Full Optimization Trajectory ---
    ax1 = fig.add_subplot(gs[1, 0:2])
    _despine(ax1, keep_right=True)
    n = len(records)
    x = np.arange(n)
    pps = [float(_get_nested(r, "summary", "uncached_throughput_pps", default=0.0) or 0.0) for r in records]
    cats = [str(r.get("category", "baseline")) for r in records]
    colors = [CATEGORY_COLORS.get(c, "#2563EB") for c in cats]
    bars = ax1.bar(x, pps, width=0.56, color=colors, edgecolor="#0F172A", linewidth=0.6, alpha=0.92)
    ax1_r = ax1.twinx()
    ax1_r.spines["top"].set_visible(False)
    ax1_r.grid(False)
    sps = [v / base_pps for v in pps]
    ax1_r.plot(x, sps, color="#DC2626", marker="o", linewidth=2.1, markersize=6, markerfacecolor="#FFFFFF", markeredgewidth=1.8)
    max_p = max(1.0, max(pps, default=1.0))
    y1_top = max_p * 1.28
    ax1.set_ylim(0, y1_top)
    ax1_r.set_ylim(0, y1_top / base_pps)
    for bar, v, sp in zip(bars, pps, sps):
        ax1.text(
            bar.get_x() + bar.get_width() / 2,
            v + max_p * 0.045,
            f"{v:.0f}\n({sp:.1f}×)" if n >= 12 else f"{v:.1f}\n({sp:.1f}×)",
            ha="center",
            va="bottom",
            fontsize=6.8 if n >= 12 else 7.9,
            fontweight="bold",
            bbox=dict(boxstyle="round,pad=0.10" if n >= 12 else "round,pad=0.12", facecolor="#FFFFFF", edgecolor="none", alpha=0.86),
            zorder=8,
        )
    ax1.set_xticks(x)
    if n > 11:
        ax1.set_xticklabels(_compact_tick_labels(records, max_chars=18), fontsize=7.1, rotation=28, ha="right")
    else:
        ax1.set_xticklabels(_short_labels(records, width=11, max_lines=2), fontsize=7.2)
    ax1.set_ylabel("Uncached Proofs / sec", fontweight="bold")
    ax1_r.set_ylabel("Speedup (×)", fontweight="bold", color="#DC2626")
    ax1_r.tick_params(axis="y", colors="#DC2626")
    ax1.set_title("A. Step-by-Step Uncached Throughput Journey", fontsize=11.0, pad=8)

    # --- Panel 2 (Row 1, Col 2): Latency Reduction (p50 & p95 across steps) ---
    ax2 = fig.add_subplot(gs[1, 2])
    _despine(ax2)
    p50s = [_get_nested(r, "summary", "uncached_p50_ms") for r in records]
    p95s = [_get_nested(r, "summary", "uncached_p95_ms") for r in records]
    p99s = [_get_nested(r, "summary", "uncached_p99_ms") for r in records]
    ax2.plot(x, [v if v else np.nan for v in p50s], color="#059669", marker="o", linewidth=2.0, label="p50")
    ax2.plot(x, [v if v else np.nan for v in p95s], color="#EA580C", marker="s", linewidth=2.0, label="p95")
    ax2.plot(x, [v if v else np.nan for v in p99s], color="#DC2626", marker="^", linestyle="--", linewidth=1.6, label="p99")
    valid_lat = [v for v in p50s + p95s + p99s if isinstance(v, (int, float)) and v > 0]
    if valid_lat and max(valid_lat) / max(min(valid_lat), 1e-3) > 10.0:
        ax2.set_yscale("log")
        ax2.yaxis.set_major_formatter(mticker.FuncFormatter(lambda y, _: f"{y:g}"))
    ax2.set_xticks(x)
    ax2.set_xticklabels([f"S{i}" for i in range(n)], fontsize=6.9 if n >= 12 else 8.3, rotation=35 if n >= 12 else 0, ha="right" if n >= 12 else "center")
    ax2.set_ylabel("Uncached Latency (ms)", fontweight="bold")
    ax2.set_title("B. Latency Reduction (p50 / p95 / p99)", fontsize=11.0, pad=8)
    ax2.legend(loc="upper right", fontsize=8.5)

    # --- Panel 3 (Row 2, Col 0): Workload Tier Breakdown (Baseline vs Final) ---
    ax3 = fig.add_subplot(gs[2, 0])
    _despine(ax3)
    tier_keys = [("tier_a_fast", "Tier A\nFast Mathlib"), ("tier_b_heavy", "Tier B\nHeavy Mathlib"), ("tier_c_mixed", "Tier C\nMixed/Edge")]
    tx = np.arange(len(tier_keys))
    tw = 0.34
    base_t = [float(_get_nested(base, "tiers", k, "throughput_pps", default=0.0) or 0.0) for k, _ in tier_keys]
    final_t = [float(_get_nested(final, "tiers", k, "throughput_pps", default=0.0) or 0.0) for k, _ in tier_keys]
    tb1 = ax3.bar(tx - tw / 2, base_t, width=tw, color=CATEGORY_COLORS["baseline"], label="Step 0 Baseline")
    if len(records) > 1:
        tb2 = ax3.bar(tx + tw / 2, final_t, width=tw, color=CATEGORY_COLORS["combined"], label="Final Optimized")
        for bar, bv, fv in zip(tb2, base_t, final_t):
            sp_t = (fv / bv) if bv > 0 else 1.0
            ax3.text(bar.get_x() + bar.get_width() / 2, fv, f"{fv:.1f}\n({sp_t:.1f}×)", ha="center", va="bottom", fontsize=8.0, fontweight="bold", color="#047857")
    for bar, bv in zip(tb1, base_t):
        ax3.text(bar.get_x() + bar.get_width() / 2, bv, f"{bv:.1f}", ha="center", va="bottom", fontsize=7.8, color="#475569")
    ax3.set_ylim(0, max(1.0, max(base_t, default=0.0), max(final_t, default=0.0)) * 1.28)
    ax3.set_xticks(tx)
    ax3.set_xticklabels([lbl for _, lbl in tier_keys], fontsize=8.8)
    ax3.set_ylabel("Throughput (proofs / sec)", fontweight="bold")
    ax3.set_title("C. Workload Tier Breakdown (Uncached)", fontsize=11.0, pad=8)
    ax3.legend(loc="upper right", fontsize=8.3)

    # --- Panel 4 (Row 2, Col 1): Memory Efficiency (Per-Worker PSS & Capacity) ---
    ax4 = fig.add_subplot(gs[2, 1])
    _despine(ax4, keep_right=True)
    pw_pss = [float(_get_nested(r, "telemetry", "per_worker_pss_mb_mean", default=0.0) or 0.0) for r in records]
    pw_rss = [float(_get_nested(r, "telemetry", "per_worker_rss_mb_mean", default=0.0) or 0.0) for r in records]
    caps = [_get_nested(r, "telemetry", "est_worker_capacity_80pct_ram") for r in records]
    ax4.bar(x - 0.17, pw_rss, width=0.32, color="#CBD5E1", label="Worker RSS (MB)")
    ax4.bar(x + 0.17, pw_pss, width=0.32, color="#0D9488", label="Worker PSS (MB)")
    ax4.set_ylim(0, max(100.0, max(pw_rss, default=0.0), max(pw_pss, default=0.0)) * 1.44)
    ax4.set_xticks(x)
    ax4.set_xticklabels([f"S{i}" for i in range(n)], fontsize=6.9 if n >= 12 else 8.3, rotation=35 if n >= 12 else 0, ha="right" if n >= 12 else "center")
    ax4.set_ylabel("MB / Worker", fontweight="bold")
    ax4_r = ax4.twinx()
    ax4_r.spines["top"].set_visible(False)
    ax4_r.grid(False)
    if any(isinstance(c, (int, float)) and c > 0 for c in caps):
        ax4_r.plot(x, [float(c) if isinstance(c, (int, float)) else np.nan for c in caps], color="#EA580C", marker="D", linewidth=2.0, label="RAM Worker Cap")
        ax4_r.set_ylim(0, max((c for c in caps if isinstance(c, (int, float))), default=8) * 1.32)
    ax4_r.set_ylabel("Max Workers (80% RAM)", fontweight="bold", color="#EA580C")
    ax4_r.tick_params(axis="y", colors="#EA580C")
    h1, l1 = ax4.get_legend_handles_labels()
    h2, l2 = ax4_r.get_legend_handles_labels()
    ax4.legend(handles=h1 + h2, loc="upper left", fontsize=7.8)
    ax4.set_title("D. Per-Worker Memory & Density", fontsize=11.0, pad=8)

    # --- Panel 5 (Row 2, Col 2): Uncached vs Cached/Deduped (Strictly Separated) ---
    ax5 = fig.add_subplot(gs[2, 2])
    _despine(ax5)
    cached_steps = [r for r in records if _get_nested(r, "tiers", "tier_cached", "throughput_pps")]
    if cached_steps:
        ref = cached_steps[-1]
        unc_val = float(_get_nested(ref, "summary", "uncached_throughput_pps", default=0.0) or 0.0)
        cac_val = float(_get_nested(ref, "tiers", "tier_cached", "throughput_pps", default=0.0) or 0.0)
        cats_cmp = ["Baseline\nUncached", "Final\nUncached\n(Fresh Proofs)", "Final\nCached/Dedup\n(Separate)"]
        vals_cmp = [base_pps, unc_val, cac_val]
        cols_cmp = [CATEGORY_COLORS["baseline"], CATEGORY_COLORS["combined"], CATEGORY_COLORS["caching"]]
        hatches = ["", "", "//"]
        cbars = ax5.bar(np.arange(3), vals_cmp, width=0.55, color=cols_cmp, edgecolor="#0F172A", linewidth=0.8)
        for bar, h, v in zip(cbars, hatches, vals_cmp):
            if h:
                bar.set_hatch(h)
            ax5.text(bar.get_x() + bar.get_width() / 2, v, f"{v:.1f} p/s", ha="center", va="bottom", fontsize=8.8, fontweight="bold")
        if max(vals_cmp) / max(min(v for v in vals_cmp if v > 0), 1e-3) > 15.0:
            ax5.set_yscale("log")
            ax5.yaxis.set_major_formatter(mticker.FuncFormatter(lambda y, _: f"{y:g}"))
            ax5.set_ylim(bottom=max(0.1, min(vals_cmp) * 0.5), top=max(vals_cmp) * 2.8)
        else:
            ax5.set_ylim(0, max(vals_cmp) * 1.25)
        ax5.set_xticks(np.arange(3))
        ax5.set_xticklabels(cats_cmp, fontsize=8.4)
        ax5.set_ylabel("Throughput (proofs / sec)", fontweight="bold")
    else:
        ax5.text(
            0.5,
            0.55,
            "Cached / Deduped phase not yet recorded.\n\nUncached metrics above use unique\ntheorem nonces + X-Bypass-Cache: 1.",
            ha="center",
            va="center",
            transform=ax5.transAxes,
            fontsize=9.2,
            color="#475569",
            bbox=dict(boxstyle="round,pad=0.5", facecolor="#F1F5F9", edgecolor="#CBD5E1"),
        )
        ax5.set_xticks([])
        ax5.set_yticks([])
    ax5.set_title("E. Uncached vs Cached (Strictly Separate)", fontsize=11.0, pad=8)

    fig.suptitle(
        f"Mathlib Kimina Lean Server Optimization — Executive Dashboard\n{_hw_subtitle(records)}",
        fontsize=14.5,
        fontweight="bold",
        color="#0F172A",
        y=0.99,
    )
    fig.savefig(out_path)
    plt.close(fig)


# ---------------------------------------------------------------------------
# Synthetic demo fixture (for local chart verification only — never written to real ledger)
# ---------------------------------------------------------------------------

def build_demo_records() -> List[Dict[str, Any]]:
    steps = [
        ("step00_baseline", "Step 0: Baseline Kimina", "baseline", 1.8, 1.4, 2.3, 1.1, 2100, 4400, 5600, 1450, 1420, 4, 22, 18.5, 4.8, None),
        ("step01_env_reuse", "Step 1: Persistent Mathlib env:0", "runtime", 6.4, 8.2, 4.5, 3.6, 480, 960, 1320, 1380, 1180, 8, 28, 11.2, 2.9, None),
        ("step02_direct_repl", "Step 2: Direct REPL + LEAN_THREADS=1", "runtime", 10.2, 13.5, 7.1, 5.8, 310, 620, 860, 1290, 980, 12, 34, 7.4, 1.8, None),
        ("step03_os_pagecache", "Step 3: Page-Cache Prewarm + KSM", "os", 12.1, 15.8, 8.4, 6.9, 265, 510, 720, 1240, 560, 16, 58, 4.1, 1.2, None),
        ("step04_pool_affinity", "Step 4: Header-Affinity Pool + uvloop", "server", 17.5, 22.4, 12.2, 11.8, 185, 340, 490, 1180, 510, 24, 64, 3.2, 0.45, None),
        ("step05_zygote_fork", "Step 5: Fork/Zygote CoW Pool", "runtime", 21.8, 28.0, 15.4, 14.2, 142, 265, 380, 1150, 290, 32, 112, 1.9, 0.12, None),
        ("step06_final_cached", "Step 6: Final + Singleflight Cache", "combined", 23.1, 29.5, 16.3, 15.1, 134, 248, 355, 1140, 285, 32, 114, 1.8, 0.11, 485.0),
    ]
    out: List[Dict[str, Any]] = []
    for sid, lbl, cat, pps, ta, tb, tc, p50, p95, p99, rss_w, pss_w, n_w, cap, cold, rec_s, cached_pps in steps:
        sweep = []
        for c in (1, 4, 8, 16, 32, 64):
            sat = min(c, n_w) / max(n_w, 1)
            c_pps = round(pps * (0.18 + 0.88 * (sat ** 0.85)) * (0.94 if c > n_w * 1.5 else 1.0), 2)
            c_p95 = round(p95 * (0.55 + 0.45 * (c / max(n_w, 1))), 1)
            sweep.append({"concurrency": c, "throughput_pps": c_pps, "p95_ms": c_p95})

        rec: Dict[str, Any] = {
            "step_id": sid,
            "label": lbl,
            "category": cat,
            "profile": "standard (demo)",
            "hardware": {"vcpus": 32, "physical_cores": 16, "ram_total_gb": 64.0, "cpu_model": "AMD EPYC Demo"},
            "summary": {
                "uncached_throughput_pps": pps,
                "uncached_p50_ms": p50,
                "uncached_p95_ms": p95,
                "uncached_p99_ms": p99,
                "uncached_mean_ms": round(p50 * 1.15, 1),
                "uncached_error_rate": 0.0,
            },
            "tiers": {
                "tier_a_fast": {"throughput_pps": ta, "p50_ms": p50 * 0.72, "p95_ms": p95 * 0.75, "p99_ms": p99 * 0.78, "match_rate": 1.0},
                "tier_b_heavy": {"throughput_pps": tb, "p50_ms": p50 * 1.45, "p95_ms": p95 * 1.35, "p99_ms": p99 * 1.32, "match_rate": 1.0},
                "tier_c_mixed": {"throughput_pps": tc, "p50_ms": p50 * 1.1, "p95_ms": p95 * 1.2, "p99_ms": p99 * 1.25, "match_rate": 1.0},
            },
            "concurrency_sweep": sweep,
            "lifecycle": {"cold_start_s": cold, "worker_recovery_s": rec_s},
            "telemetry": {
                "host_ram_total_gb": 64.0,
                "host_ram_used_peak_gb": round(2.5 + n_w * pss_w / 1024.0, 2),
                "stack_rss_peak_gb": round(n_w * rss_w / 1024.0, 2),
                "stack_pss_peak_gb": round(n_w * pss_w / 1024.0, 2),
                "per_worker_rss_mb_mean": rss_w,
                "per_worker_pss_mb_mean": pss_w,
                "repl_workers_peak": n_w,
                "est_worker_capacity_80pct_ram": cap,
            },
            "integrity": {"integrity_ok": True, "classification_accuracy": 1.0, "warnings": []},
        }
        if cached_pps is not None:
            rec["tiers"]["tier_cached"] = {"throughput_pps": cached_pps, "p50_ms": 4.2, "p95_ms": 9.8, "match_rate": 1.0}
        out.append(rec)
    return out


def generate_all_charts(records: Sequence[Dict[str, Any]], output_dir: Path) -> List[Path]:
    setup_style()
    output_dir.mkdir(parents=True, exist_ok=True)
    outputs = [
        output_dir / "01_throughput_progression.png",
        output_dir / "02_latency_progression.png",
        output_dir / "03_memory_efficiency.png",
        output_dir / "04_concurrency_scaling.png",
        output_dir / "05_dashboard_summary.png",
    ]
    plot_01_throughput_progression(records, outputs[0])
    plot_02_latency_progression(records, outputs[1])
    plot_03_memory_efficiency(records, outputs[2])
    plot_04_concurrency_scaling(records, outputs[3])
    plot_05_dashboard_summary(records, outputs[4])
    return outputs


def parse_args() -> argparse.Namespace:
    p = argparse.ArgumentParser(description="Generate publication-grade Lean server optimization charts")
    p.add_argument("--input", default=str(SCRIPT_DIR / "results.jsonl"), help="Path to results.jsonl")
    p.add_argument("--output-dir", default=str(SCRIPT_DIR.parent / "graphs"), help="Output directory for PNG charts")
    p.add_argument("--demo", action="store_true", help="Render demo charts from synthetic data (does not read results.jsonl)")
    return p.parse_args()


def main() -> int:
    args = parse_args()
    out_dir = Path(args.output_dir)
    if args.demo:
        records = build_demo_records()
    else:
        records = load_jsonl(Path(args.input))
        if not records:
            print(f"[plot] No records found in {args.input}; nothing to plot.", file=sys.stderr)
            return 1

    paths = generate_all_charts(records, out_dir)
    for p in paths:
        print(f"[plot] Wrote {p}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
