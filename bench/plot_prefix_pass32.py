#!/usr/bin/env python3
"""
Publication-grade 300-DPI plotter for `bench_prefix_pass32.py` reports.

Generates `06_prefix_pass32_speedup.png` comparing 1..N benchmark runs
(e.g., Step 11 pre-trie baseline vs Step 13 Lean-native snapshot reuse vs
Step 14 Rust HRW prefix affinity), showing:
  - Panel A: Wall-clock throughput (p/s) across pass@32 Batch, pass@32 Concurrent,
             and miniCTX 3-Depth Tree (with Unshared Control reference & speedup)
  - Panel B: Median (p50) & Tail (p95) latency across the 3 modes
  - Panel C: Per-problem speedup vs preamble length (42L -> 181L scaling curve)
  - Panel D: miniCTX 3-Depth incremental tree (depth 0 / 1 / 2) + CPU work speedup
             & Isolation Canary status.
"""

from __future__ import annotations

import argparse
import json
import math
import os
import sys
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

if not os.environ.get("MPLCONFIGDIR"):
    _mpl = Path("/tmp/lean_server_opt_mpl")
    try:
        _mpl.mkdir(parents=True, exist_ok=True)
        os.environ["MPLCONFIGDIR"] = str(_mpl)
    except OSError:
        pass

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.ticker as mticker
from matplotlib.gridspec import GridSpec
import numpy as np


SERIES_COLORS = ["#475569", "#2563EB", "#059669", "#7C3AED", "#EA580C"]
MODE_SPECS = [
    ("pass32_batch", "pass@32\nBatch (8×32)"),
    ("pass32_concurrent", "pass@32\nConcurrent"),
    ("minictx_tree", "miniCTX\n3-Depth Tree"),
]


def setup_style() -> None:
    plt.rcParams.update({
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
        "font.size": 9.8,
        "axes.titlesize": 11.4,
        "axes.titleweight": "bold",
        "axes.labelsize": 10.0,
        "axes.labelcolor": "#1E293B",
        "xtick.color": "#334155",
        "ytick.color": "#334155",
        "legend.frameon": True,
        "legend.facecolor": "#FFFFFF",
        "legend.edgecolor": "#CBD5E1",
        "legend.fontsize": 8.6,
        "savefig.dpi": 300,
        "savefig.bbox": "tight",
        "savefig.pad_inches": 0.22,
    })


def _despine(ax: plt.Axes, keep_right: bool = False) -> None:
    ax.spines["top"].set_visible(False)
    if not keep_right:
        ax.spines["right"].set_visible(False)


def _get_mode(rep: Dict[str, Any], key: str, arm: str = "shared") -> Dict[str, Any]:
    return ((rep.get("modes") or {}).get(key) or {}).get(arm) or {}


def _hw_subtitle(reports: Sequence[Dict[str, Any]]) -> str:
    hw = (reports[-1].get("hardware") or {}) if reports else {}
    vcpus, phys, ram = hw.get("vcpus"), hw.get("physical_cores"), hw.get("ram_total_gb")
    cpu = str(hw.get("cpu_model") or "")
    if len(cpu) > 38:
        cpu = cpu[:35] + "..."
    parts = [
        (f"{vcpus} vCPUs ({phys} phys)" if phys else f"{vcpus} vCPUs") if vcpus else "",
        f"{ram:.0f} GB RAM" if ram else "",
        cpu,
        "X-Bypass-Cache: 1 (L1 bypassed, unique leaves)",
    ]
    return " | ".join(p for p in parts if p)


def _short_lbl(rep: Dict[str, Any], idx: int) -> str:
    lbl = str(rep.get("label") or f"Run {idx}")
    return (lbl[:26] + "…") if len(lbl) > 27 else lbl


def plot_prefix_pass32(reports: Sequence[Dict[str, Any]], out_path: Path) -> None:
    setup_style()
    fig = plt.figure(figsize=(16.2, 10.2))
    gs = GridSpec(2, 2, hspace=0.38, wspace=0.28, figure=fig)

    # Determine present modes
    present = [(k, title) for k, title in MODE_SPECS if any(k in (r.get("modes") or {}) for r in reports)]
    if not present:
        raise ValueError("No benchmark modes found in input reports.")
    n_modes = len(present)
    x = np.arange(n_modes)

    # Build series: Optional Unshared Control from final report + each Shared report
    final_rep = reports[-1]
    has_ctrl = any(_get_mode(final_rep, k, "unshared_control").get("throughput_pps") for k, _ in present)
    series_defs: List[Tuple[str, str, str, Optional[Dict[str, Any]]]] = []
    if has_ctrl:
        series_defs.append(("Unshared Control (no trie)", "#94A3B8", "unshared_control", final_rep))
    for i, rep in enumerate(reports):
        col = SERIES_COLORS[min(i + (0 if len(reports) == 1 else 0), len(SERIES_COLORS) - 1)]
        if len(reports) == 1:
            col = "#059669"
        elif i == len(reports) - 1:
            col = "#059669"
        elif i == 0:
            col = "#475569"
        series_defs.append((_short_lbl(rep, i), col, "shared", rep))

    n_ser = len(series_defs)
    total_w = min(0.80, 0.22 * n_ser)
    bw = total_w / max(1, n_ser)

    # --- Panel A: Wall-Clock Throughput Across Modes ---
    ax_a = fig.add_subplot(gs[0, 0])
    _despine(ax_a)
    base_tps = [
        float(_get_mode(final_rep, k, "unshared_control").get("throughput_pps") or _get_mode(reports[0], k, "shared").get("throughput_pps") or 1.0)
        for k, _ in present
    ]
    max_tp = 1.0
    for s_idx, (s_lbl, col, arm, rep) in enumerate(series_defs):
        assert rep is not None
        vals = [float(_get_mode(rep, k, arm).get("throughput_pps") or 0.0) for k, _ in present]
        max_tp = max(max_tp, max(vals, default=1.0))
        offs = x - total_w / 2 + (s_idx + 0.5) * bw
        bars = ax_a.bar(offs, vals, width=bw * 0.90, color=col, edgecolor="#0F172A", linewidth=0.6, alpha=0.93, label=s_lbl, zorder=3)
        if arm == "unshared_control":
            for b in bars:
                b.set_hatch("//")
        for m_idx, (bar, v) in enumerate(zip(bars, vals)):
            if v <= 0:
                continue
            bx = bar.get_x() + bar.get_width() / 2
            is_best = (s_idx == n_ser - 1 and arm == "shared")
            if is_best and base_tps[m_idx] > 0:
                sp = v / base_tps[m_idx]
                txt = f"{v:.0f}\n({sp:.2f}×)"
                fc = "#047857"
            else:
                txt = f"{v:.0f}"
                fc = "#334155"
            ax_a.text(bx, v + max_tp * 0.018, txt, ha="center", va="bottom", fontsize=7.8 if is_best else 7.4, fontweight="bold" if is_best else "normal", color=fc)

    ax_a.set_ylim(0, max_tp * 1.44)
    ax_a.set_xticks(x)
    ax_a.set_xticklabels([t for _, t in present], fontsize=9.2)
    ax_a.set_ylabel("Verified Throughput (proofs / sec)", fontweight="bold")
    ax_a.set_title("A. Uncached Prefix-Reuse Throughput (Wall-Clock)", pad=8)
    ax_a.legend(loc="upper center", ncol=2, fontsize=7.8, framealpha=0.95)

    # --- Panel B: Latency Reduction (p50 bars + p95 markers) ---
    ax_b = fig.add_subplot(gs[0, 1])
    _despine(ax_b)
    all_lats: List[float] = []
    for s_idx, (s_lbl, col, arm, rep) in enumerate(series_defs):
        assert rep is not None
        p50s = [float(_get_mode(rep, k, arm).get("p50_ms") or 0.0) for k, _ in present]
        p95s = [float(_get_mode(rep, k, arm).get("p95_ms") or 0.0) for k, _ in present]
        all_lats.extend([v for v in p50s + p95s if v > 0])
        offs = x - total_w / 2 + (s_idx + 0.5) * bw
        bars = ax_b.bar(offs, p50s, width=bw * 0.88, color=col, edgecolor="#0F172A", linewidth=0.6, alpha=0.88, label=f"{s_lbl} (p50)", zorder=3)
        if arm == "unshared_control":
            for b in bars:
                b.set_hatch("//")
        ax_b.scatter(offs, [v if v > 0 else np.nan for v in p95s], marker="D", s=34, color="#DC2626", facecolor="#FFFFFF", linewidth=1.4, zorder=6, label="p95 tail" if s_idx == 0 else None)
        for bar, v, v95 in zip(bars, p50s, p95s):
            if v <= 0:
                continue
            bx = bar.get_x() + bar.get_width() / 2
            close_p95 = v95 > 0 and (v95 <= v * 1.42)
            if close_p95:
                ax_b.annotate(
                    f"{v:.0f}ms",
                    xy=(bx, v),
                    xytext=(0, -11),
                    textcoords="offset points",
                    ha="center",
                    va="top",
                    fontsize=7.3,
                    fontweight="bold",
                    color="#0F172A",
                    bbox=dict(boxstyle="round,pad=0.10", facecolor="#FFFFFF", edgecolor="none", alpha=0.86),
                    zorder=8,
                )
            else:
                ax_b.text(bx, v * 1.07, f"{v:.0f}ms", ha="center", va="bottom", fontsize=7.4, fontweight="bold" if s_idx == n_ser - 1 else "normal", color="#0F172A")

    if all_lats and max(all_lats) / max(min(all_lats), 1e-3) > 8.0:
        ax_b.set_yscale("log")
        ax_b.set_ylim(min(all_lats) * 0.45, max(all_lats) * 2.45)
        ax_b.yaxis.set_major_formatter(mticker.FuncFormatter(lambda y, _: f"{y:g}"))
        ax_b.set_ylabel("Latency (ms, log scale)", fontweight="bold")
    else:
        ax_b.set_ylim(0, max(all_lats, default=10.0) * 1.38)
        ax_b.set_ylabel("Latency (ms)", fontweight="bold")
    ax_b.set_xticks(x)
    ax_b.set_xticklabels([t for _, t in present], fontsize=9.2)
    ax_b.set_title("B. Latency Reduction: Median (p50 bars) & Tail (p95 ◆)", pad=8)
    ax_b.legend(loc="upper center", fontsize=7.5, ncol=2, framealpha=0.95)

    # --- Panel C: Preamble-Length Scaling Curve (42L -> 181L) ---
    ax_c = fig.add_subplot(gs[1, 0])
    _despine(ax_c)
    probs_meta = final_rep.get("problems") or []
    p32b = (final_rep.get("modes") or {}).get("pass32_batch") or {}
    per_sh = p32b.get("per_problem_shared") or {}
    per_un = p32b.get("per_problem_unshared") or {}

    if probs_meta and per_sh:
        ordered = sorted(probs_meta, key=lambda d: int(d.get("preamble_lines") or 0))
        plines = [int(d["preamble_lines"]) for d in ordered]
        pids = [str(d["problem_id"]) for d in ordered]
        sh_vals = [float((per_sh.get(pid) or {}).get("throughput_pps") or 0.0) for pid in pids]
        un_vals = [float((per_un.get(pid) or {}).get("throughput_pps") or 0.0) for pid in pids]
        px = np.arange(len(ordered))
        short_p = [f"{pid.split('_')[0].upper()}\n({ln}L)" for pid, ln in zip(pids, plines)]

        if any(v > 0 for v in un_vals):
            ax_c.plot(px, un_vals, color="#64748B", marker="s", linestyle="--", linewidth=2.0, markersize=6, label="Unshared Control (p/s)")
        ax_c.plot(px, sh_vals, color="#059669", marker="o", linewidth=2.4, markersize=6.8, label=f"{_short_lbl(final_rep, len(reports)-1)} Shared (p/s)")
        max_c = max(max(sh_vals, default=1.0), max(un_vals, default=1.0))
        for i, (sv, uv) in enumerate(zip(sh_vals, un_vals)):
            lbl = f"{sv / uv:.1f}×" if (uv > 0 and sv > 0) else f"{sv:.0f}"
            ax_c.annotate(
                lbl,
                xy=(i, sv),
                xytext=(0, 8),
                textcoords="offset points",
                ha="center",
                va="bottom",
                fontsize=7.9,
                fontweight="bold",
                color="#047857",
                bbox=dict(boxstyle="round,pad=0.12", facecolor="#FFFFFF", edgecolor="#A7F3D0", linewidth=0.5, alpha=0.90),
            )
        ax_c.set_ylim(0, max_c * 1.28)
        ax_c.set_xticks(px)
        ax_c.set_xticklabels(short_p, fontsize=8.3)
        ax_c.set_xlabel("Mathlib Problem Context (Sorted by Preamble Length)", fontweight="bold")
        ax_c.set_ylabel("Per-Problem pass@32 Throughput (p/s)", fontweight="bold")
        ax_c.legend(loc="upper left", fontsize=8.3)
    else:
        ax_c.text(0.5, 0.5, "Per-problem breakdown not present in report.", ha="center", va="center", transform=ax_c.transAxes, color="#64748B")
    ax_c.set_title("C. Prefix Speedup Scaling vs Preamble Length (42L → 181L)", pad=8)

    # --- Panel D: miniCTX 3-Depth Tree + CPU Work Reduction & Canary Badge ---
    ax_d = fig.add_subplot(gs[1, 1])
    _despine(ax_d)
    tree_m = (final_rep.get("modes") or {}).get("minictx_tree") or {}
    sh_depths = (tree_m.get("shared") or {}).get("by_depth") or {}
    un_depths = (tree_m.get("unshared_control") or {}).get("by_depth") or {}
    depth_keys = ["depth_0", "depth_1", "depth_2"]

    if any(k in sh_depths for k in depth_keys):
        dx = np.arange(3)
        d_sh = [float((sh_depths.get(k) or {}).get("throughput_pps") or 0.0) for k in depth_keys]
        d_un = [float((un_depths.get(k) or {}).get("throughput_pps") or 0.0) for k in depth_keys]
        d_sh_p50 = [float((sh_depths.get(k) or {}).get("p50_ms") or 0.0) for k in depth_keys]
        dw = 0.34
        if any(v > 0 for v in d_un):
            b_un = ax_d.bar(dx - dw / 2, d_un, width=dw, color="#94A3B8", edgecolor="#334155", linewidth=0.6, hatch="//", label="Unshared Control (p/s)")
            for bar, v in zip(b_un, d_un):
                if v > 0:
                    ax_d.text(bar.get_x() + bar.get_width() / 2, v, f"{v:.0f}", ha="center", va="bottom", fontsize=7.8, color="#475569")
        b_sh = ax_d.bar(dx + (dw / 2 if any(v > 0 for v in d_un) else 0.0), d_sh, width=dw, color="#2563EB", edgecolor="#0F172A", linewidth=0.7, label="Incremental Trie Shared (p/s)")
        for bar, sv, uv, p50 in zip(b_sh, d_sh, d_un, d_sh_p50):
            sp_txt = f" ({sv / uv:.1f}×)" if uv > 0 else ""
            ax_d.text(bar.get_x() + bar.get_width() / 2, sv, f"{sv:.0f}{sp_txt}\np50={p50:.0f}ms", ha="center", va="bottom", fontsize=7.7, fontweight="bold", color="#1D4ED8")
        ax_d.set_ylim(0, max(max(d_sh, default=1.0), max(d_un, default=1.0)) * 1.38)
        ax_d.set_xticks(dx)
        ax_d.set_xticklabels(["Depth 0\n(Base 162–181L)", "Depth 1\n(+Lemma 1)", "Depth 2\n(+Lemma 2)"], fontsize=8.8)
        ax_d.set_ylabel("Throughput (proofs / sec)", fontweight="bold")
        ax_d.legend(loc="upper left", fontsize=8.1)
    else:
        ax_d.text(0.5, 0.5, "miniCTX 3-depth tree data not present.", ha="center", va="center", transform=ax_d.transAxes, color="#64748B")

    # CPU Work Reduction & Canary summary pill in top-right of Panel D
    cpu_lines: List[str] = []
    for k, short_m in (("pass32_batch", "Batch"), ("pass32_concurrent", "Conc"), ("minictx_tree", "Tree")):
        m = (final_rep.get("modes") or {}).get(k) or {}
        if m.get("cpu_work_reduction_x"):
            cpu_lines.append(f"{short_m} CPU work: {m['cpu_work_reduction_x']:.2f}× less")
    canary = final_rep.get("canary")
    if canary is not None:
        cpu_lines.append(f"Isolation Canary: {'PASS (0 leaks)' if canary.get('passed') else 'FAIL'}")
    if cpu_lines:
        ax_d.text(
            0.98, 0.96, "\n".join(cpu_lines), transform=ax_d.transAxes, ha="right", va="top",
            fontsize=8.0, fontweight="bold", color="#0F172A",
            bbox=dict(boxstyle="round,pad=0.35", facecolor="#ECFDF5" if (canary is None or canary.get("passed")) else "#FEF2F2", edgecolor="#059669" if (canary is None or canary.get("passed")) else "#DC2626", linewidth=0.9),
        )
    ax_d.set_title("D. miniCTX 3-Depth Incremental Tree & CPU Work Reduction", pad=8)

    fig.suptitle(
        f"max-lean-server: Real-World pass@32 & miniCTX Prefix-Reuse Benchmark\n{_hw_subtitle(reports)}",
        fontsize=13.8,
        fontweight="bold",
        color="#0F172A",
        y=0.99,
    )
    out_path.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_path)
    plt.close(fig)


def build_demo_reports() -> List[Dict[str, Any]]:
    """Synthetic Step 11 vs Step 13 vs Step 14 comparison fixture for local visual verification."""
    probs = [
        ("p01_real_ineq_cs", 42), ("p02_field_rational_alg", 49), ("p04_topology_metric_cont", 58),
        ("p06_finset_comb_sets", 62), ("p05_poly_linear_alg", 65), ("p03_number_theory_div", 69),
        ("p07_minictx_analysis_deep", 162), ("p08_minictx_frontier_style", 181),
    ]
    hw = {"vcpus": 96, "physical_cores": 48, "ram_total_gb": 365.9, "cpu_model": "AMD EPYC 9B45 (Demo)"}

    def _mk(label: str, mult_b: float, mult_c: float, mult_t: float) -> Dict[str, Any]:
        base_b, base_c, base_t = 185.0, 210.0, 120.0
        per_un = {pid: {"throughput_pps": round(240.0 * (50.0 / ln) ** 0.72, 1)} for pid, ln in probs}
        per_sh = {pid: {"throughput_pps": round(per_un[pid]["throughput_pps"] * (1.0 + (mult_b - 1.0) * (ln / 120.0) ** 0.55), 1)} for pid, ln in probs}
        return {
            "label": label,
            "hardware": hw,
            "problems": [{"problem_id": pid, "preamble_lines": ln} for pid, ln in probs],
            "modes": {
                "pass32_batch": {
                    "shared": {"throughput_pps": round(base_b * mult_b, 2), "p50_ms": round(490.0 / mult_b, 1), "p95_ms": round(920.0 / mult_b, 1), "match_rate": 1.0},
                    "unshared_control": {"throughput_pps": base_b, "p50_ms": 490.0, "p95_ms": 920.0, "match_rate": 1.0},
                    "per_problem_shared": per_sh,
                    "per_problem_unshared": per_un,
                    "cpu_work_reduction_x": round(mult_b * 1.15, 2),
                },
                "pass32_concurrent": {
                    "shared": {"throughput_pps": round(base_c * mult_c, 2), "p50_ms": round(215.0 / mult_c, 1), "p95_ms": round(410.0 / mult_c, 1), "match_rate": 1.0},
                    "unshared_control": {"throughput_pps": base_c, "p50_ms": 215.0, "p95_ms": 410.0, "match_rate": 1.0},
                    "cpu_work_reduction_x": round(mult_c * 1.12, 2),
                },
                "minictx_tree": {
                    "shared": {
                        "throughput_pps": round(base_t * mult_t, 2), "p50_ms": round(310.0 / mult_t, 1), "p95_ms": round(520.0 / mult_t, 1), "match_rate": 1.0,
                        "by_depth": {
                            "depth_0": {"throughput_pps": round(130.0 * mult_t * 0.85, 1), "p50_ms": round(280.0 / (mult_t * 0.85), 1)},
                            "depth_1": {"throughput_pps": round(122.0 * mult_t * 1.05, 1), "p50_ms": round(310.0 / (mult_t * 1.05), 1)},
                            "depth_2": {"throughput_pps": round(115.0 * mult_t * 1.15, 1), "p50_ms": round(340.0 / (mult_t * 1.15), 1)},
                        },
                    },
                    "unshared_control": {
                        "throughput_pps": base_t, "p50_ms": 310.0, "p95_ms": 520.0, "match_rate": 1.0,
                        "by_depth": {
                            "depth_0": {"throughput_pps": 130.0, "p50_ms": 280.0},
                            "depth_1": {"throughput_pps": 122.0, "p50_ms": 310.0},
                            "depth_2": {"throughput_pps": 115.0, "p50_ms": 340.0},
                        },
                    },
                    "cpu_work_reduction_x": round(mult_t * 1.45, 2),
                },
            },
            "canary": {"passed": True, "poison_outcomes": ["invalid", "invalid"], "clean_sibling_outcomes": ["valid"] * 4},
        }

    return [
        _mk("Step 11 (No Prefix Reuse)", 1.02, 1.01, 1.00),
        _mk("Step 13 (Lean Snapshot Trie)", 3.85, 3.40, 4.90),
        _mk("Step 14 (Rust + HRW Trie)", 4.60, 4.35, 5.80),
    ]


def main() -> int:
    p = argparse.ArgumentParser(description="Plot 06_prefix_pass32_speedup.png from bench_prefix_pass32.py JSON reports")
    p.add_argument("--inputs", nargs="*", default=[], help="One or more JSON report paths from bench_prefix_pass32.py")
    p.add_argument("--output", default=str(Path(__file__).resolve().parent / "06_prefix_pass32_speedup.png"))
    p.add_argument("--demo", action="store_true", help="Render demo chart from synthetic Step 11/13/14 comparison")
    args = p.parse_args()

    if args.demo:
        reports = build_demo_reports()
    else:
        if not args.inputs:
            print("[plot-prefix] Provide --inputs <report.json ...> or --demo", file=sys.stderr)
            return 1
        reports = [json.loads(Path(path).read_text(encoding="utf-8")) for path in args.inputs]

    out = Path(args.output)
    plot_prefix_pass32(reports, out)
    print(f"[plot-prefix] Wrote {out}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
