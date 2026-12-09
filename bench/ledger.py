#!/usr/bin/env python3
"""
Experiment tracking ledger for Kimina Lean Server optimization steps.

Maintains:
  - results.jsonl : canonical append-only record per step (full structured data)
  - results.csv   : flattened summary table regenerated deterministically from results.jsonl

Also provides ledger auditing (verifying integrity flags, checking baseline presence,
no NaN/negative metrics) and a concise Markdown progression summary.
"""

from __future__ import annotations

import csv
import json
import math
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple


CSV_COLUMNS: List[str] = [
    "step_id",
    "step_order",
    "label",
    "category",
    "git_sha_or_config",
    "timestamp_utc",
    "profile",
    "integrity_ok",
    # Headline uncached metrics (NEVER mixed with cached!)
    "uncached_throughput_pps",
    "speedup_vs_baseline",
    "uncached_p50_ms",
    "uncached_p95_ms",
    "uncached_p99_ms",
    "uncached_mean_ms",
    "uncached_error_rate",
    "classification_accuracy",
    # Tier A (Fast Mathlib)
    "tier_a_throughput_pps",
    "tier_a_p50_ms",
    "tier_a_p95_ms",
    "tier_a_p99_ms",
    "tier_a_mean_ms",
    "tier_a_pass_rate",
    # Tier B (Heavy Mathlib)
    "tier_b_throughput_pps",
    "tier_b_p50_ms",
    "tier_b_p95_ms",
    "tier_b_p99_ms",
    "tier_b_mean_ms",
    "tier_b_pass_rate",
    # Tier C (Mixed headers & adversarial)
    "tier_c_throughput_pps",
    "tier_c_p50_ms",
    "tier_c_p95_ms",
    "tier_c_p99_ms",
    "tier_c_accuracy",
    # Tier D (Best concurrency & best batch)
    "peak_concurrency_level",
    "peak_concurrency_pps",
    "peak_concurrency_p95_ms",
    "peak_batch_size",
    "peak_batch_pps",
    # Separate Cached/Deduped metrics (only populated once caching is added)
    "cached_throughput_pps",
    "cached_p50_ms",
    "cached_p95_ms",
    # Lifecycle & resilience
    "cold_start_s",
    "worker_recovery_s",
    "zombie_repl_peak",
    # Resource telemetry
    "cpu_mean_pct",
    "cpu_peak_pct",
    "host_ram_total_gb",
    "host_ram_used_peak_gb",
    "stack_rss_peak_gb",
    "stack_pss_peak_gb",
    "per_worker_rss_mb_mean",
    "per_worker_pss_mb_mean",
    "repl_workers_peak",
    "est_worker_capacity_80pct_ram",
]


def load_jsonl(path: Path) -> List[Dict[str, Any]]:
    if not path.exists():
        return []
    records: List[Dict[str, Any]] = []
    with path.open("r", encoding="utf-8") as f:
        for line_no, line in enumerate(f, start=1):
            line = line.strip()
            if not line:
                continue
            try:
                records.append(json.loads(line))
            except json.JSONDecodeError as exc:
                raise ValueError(f"Malformed JSON at {path}:{line_no}: {exc}") from exc
    return records


def upsert_record(jsonl_path: Path, record: Dict[str, Any], replace_same_step_id: bool = False) -> List[Dict[str, Any]]:
    """
    Append `record` to `jsonl_path` (or replace an existing record with the same
    `step_id` if `replace_same_step_id=True`). Returns the full updated list.
    """
    jsonl_path.parent.mkdir(parents=True, exist_ok=True)
    records = load_jsonl(jsonl_path)
    step_id = record.get("step_id")
    if replace_same_step_id and step_id is not None:
        replaced = False
        for i, existing in enumerate(records):
            if existing.get("step_id") == step_id:
                records[i] = record
                replaced = True
                break
        if not replaced:
            records.append(record)
        with jsonl_path.open("w", encoding="utf-8") as f:
            for rec in records:
                f.write(json.dumps(rec, sort_keys=False) + "\n")
    else:
        records.append(record)
        with jsonl_path.open("a", encoding="utf-8") as f:
            f.write(json.dumps(record, sort_keys=False) + "\n")
    return records


def _get(d: Optional[Dict[str, Any]], *keys: str, default: Any = None) -> Any:
    cur: Any = d
    for k in keys:
        if not isinstance(cur, dict) or k not in cur:
            return default
        cur = cur[k]
    return cur


def flatten_record_for_csv(
    rec: Dict[str, Any],
    step_order: int,
    baseline_pps: Optional[float],
) -> Dict[str, Any]:
    summary = rec.get("summary") or {}
    tiers = rec.get("tiers") or {}
    tier_a = tiers.get("tier_a_fast") or {}
    tier_b = tiers.get("tier_b_heavy") or {}
    tier_c = tiers.get("tier_c_mixed") or {}
    cached = tiers.get("tier_cached") or {}
    sweep = rec.get("concurrency_sweep") or []
    batch_sweep = rec.get("batch_sweep") or []
    lifecycle = rec.get("lifecycle") or {}
    telem = rec.get("telemetry") or {}

    uncached_pps = summary.get("uncached_throughput_pps")
    speedup = None
    if baseline_pps and baseline_pps > 0 and isinstance(uncached_pps, (int, float)):
        speedup = round(uncached_pps / baseline_pps, 3)

    best_conc = max(sweep, key=lambda x: x.get("throughput_pps") or 0.0) if sweep else {}
    best_batch = max(batch_sweep, key=lambda x: x.get("throughput_pps") or 0.0) if batch_sweep else {}

    return {
        "step_id": rec.get("step_id"),
        "step_order": step_order,
        "label": rec.get("label"),
        "category": rec.get("category"),
        "git_sha_or_config": rec.get("git_sha_or_config"),
        "timestamp_utc": rec.get("timestamp_utc"),
        "profile": rec.get("profile"),
        "integrity_ok": _get(rec, "integrity", "integrity_ok"),
        "uncached_throughput_pps": uncached_pps,
        "speedup_vs_baseline": speedup,
        "uncached_p50_ms": summary.get("uncached_p50_ms"),
        "uncached_p95_ms": summary.get("uncached_p95_ms"),
        "uncached_p99_ms": summary.get("uncached_p99_ms"),
        "uncached_mean_ms": summary.get("uncached_mean_ms"),
        "uncached_error_rate": summary.get("uncached_error_rate"),
        "classification_accuracy": _get(rec, "integrity", "classification_accuracy"),
        "tier_a_throughput_pps": tier_a.get("throughput_pps"),
        "tier_a_p50_ms": tier_a.get("p50_ms"),
        "tier_a_p95_ms": tier_a.get("p95_ms"),
        "tier_a_p99_ms": tier_a.get("p99_ms"),
        "tier_a_mean_ms": tier_a.get("mean_ms"),
        "tier_a_pass_rate": tier_a.get("match_rate"),
        "tier_b_throughput_pps": tier_b.get("throughput_pps"),
        "tier_b_p50_ms": tier_b.get("p50_ms"),
        "tier_b_p95_ms": tier_b.get("p95_ms"),
        "tier_b_p99_ms": tier_b.get("p99_ms"),
        "tier_b_mean_ms": tier_b.get("mean_ms"),
        "tier_b_pass_rate": tier_b.get("match_rate"),
        "tier_c_throughput_pps": tier_c.get("throughput_pps"),
        "tier_c_p50_ms": tier_c.get("p50_ms"),
        "tier_c_p95_ms": tier_c.get("p95_ms"),
        "tier_c_p99_ms": tier_c.get("p99_ms"),
        "tier_c_accuracy": tier_c.get("match_rate"),
        "peak_concurrency_level": best_conc.get("concurrency"),
        "peak_concurrency_pps": best_conc.get("throughput_pps"),
        "peak_concurrency_p95_ms": best_conc.get("p95_ms"),
        "peak_batch_size": best_batch.get("batch_size"),
        "peak_batch_pps": best_batch.get("throughput_pps"),
        "cached_throughput_pps": cached.get("throughput_pps"),
        "cached_p50_ms": cached.get("p50_ms"),
        "cached_p95_ms": cached.get("p95_ms"),
        "cold_start_s": lifecycle.get("cold_start_s"),
        "worker_recovery_s": lifecycle.get("worker_recovery_s"),
        "zombie_repl_peak": telem.get("zombie_repl_peak"),
        "cpu_mean_pct": telem.get("cpu_mean_pct"),
        "cpu_peak_pct": telem.get("cpu_peak_pct"),
        "host_ram_total_gb": telem.get("host_ram_total_gb"),
        "host_ram_used_peak_gb": telem.get("host_ram_used_peak_gb"),
        "stack_rss_peak_gb": telem.get("stack_rss_peak_gb"),
        "stack_pss_peak_gb": telem.get("stack_pss_peak_gb"),
        "per_worker_rss_mb_mean": telem.get("per_worker_rss_mb_mean"),
        "per_worker_pss_mb_mean": telem.get("per_worker_pss_mb_mean"),
        "repl_workers_peak": telem.get("repl_workers_peak"),
        "est_worker_capacity_80pct_ram": telem.get("est_worker_capacity_80pct_ram"),
    }


def export_csv(records: List[Dict[str, Any]], csv_path: Path) -> None:
    """Deterministically regenerate results.csv from the JSONL records."""
    csv_path.parent.mkdir(parents=True, exist_ok=True)
    baseline_pps = find_baseline_pps(records)
    with csv_path.open("w", encoding="utf-8", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=CSV_COLUMNS)
        writer.writeheader()
        for idx, rec in enumerate(records):
            row = flatten_record_for_csv(rec, step_order=idx, baseline_pps=baseline_pps)
            writer.writerow(row)


def find_baseline_pps(records: List[Dict[str, Any]]) -> Optional[float]:
    for rec in records:
        if rec.get("category") == "baseline" or str(rec.get("step_id", "")).startswith("step0"):
            pps = _get(rec, "summary", "uncached_throughput_pps")
            if isinstance(pps, (int, float)) and pps > 0:
                return float(pps)
    if records:
        pps = _get(records[0], "summary", "uncached_throughput_pps")
        if isinstance(pps, (int, float)) and pps > 0:
            return float(pps)
    return None


def audit_ledger(records: List[Dict[str, Any]]) -> Tuple[bool, List[str]]:
    """Validate benchmark integrity across all recorded steps."""
    issues: List[str] = []
    seen_ids = set()
    for i, rec in enumerate(records):
        sid = rec.get("step_id", f"<idx:{i}>")
        if sid in seen_ids:
            issues.append(f"Duplicate step_id: {sid}")
        seen_ids.add(sid)

        integrity = rec.get("integrity") or {}
        if not integrity.get("integrity_ok", False):
            issues.append(f"[{sid}] integrity_ok=False: {integrity.get('warnings')}")
        acc = integrity.get("classification_accuracy")
        if acc is not None and acc < 0.99:
            issues.append(f"[{sid}] Low classification_accuracy={acc:.4f} (< 0.99)")

        pps = _get(rec, "summary", "uncached_throughput_pps")
        if not isinstance(pps, (int, float)) or math.isnan(pps) or pps <= 0:
            issues.append(f"[{sid}] Invalid uncached_throughput_pps={pps!r}")

    return (len(issues) == 0), issues


def format_markdown_summary(records: List[Dict[str, Any]]) -> str:
    if not records:
        return "_No benchmark runs recorded yet._\n"
    baseline_pps = find_baseline_pps(records)
    lines = [
        "| Step | Category | Uncached (p/s) | Speedup | p50 (ms) | p95 (ms) | p99 (ms) | Worker PSS (MB) | Stack PSS (GB) | Cached (p/s) | Integrity |",
        "|------|----------|---------------:|--------:|---------:|---------:|---------:|----------------:|---------------:|-------------:|:---------:|",
    ]
    for idx, rec in enumerate(records):
        row = flatten_record_for_csv(rec, idx, baseline_pps)

        def _f(v: Any, fmt: str = ".2f", suffix: str = "") -> str:
            if v is None:
                return "—"
            if isinstance(v, (int, float)):
                return f"{v:{fmt}}{suffix}"
            return str(v)

        ok = "PASS" if row["integrity_ok"] else "WARN"
        lines.append(
            f"| {row['label']} | {row['category']} | {_f(row['uncached_throughput_pps'])} | "
            f"{_f(row['speedup_vs_baseline'], '.2f', 'x')} | {_f(row['uncached_p50_ms'], '.1f')} | "
            f"{_f(row['uncached_p95_ms'], '.1f')} | {_f(row['uncached_p99_ms'], '.1f')} | "
            f"{_f(row['per_worker_pss_mb_mean'], '.0f')} | {_f(row['stack_pss_peak_gb'], '.2f')} | "
            f"{_f(row['cached_throughput_pps'])} | {ok} |"
        )
    return "\n".join(lines) + "\n"
