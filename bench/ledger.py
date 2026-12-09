#!/usr/bin/env python3
"""Experiment ledger (`results.jsonl` <-> `results.csv`), audit, and Markdown summary."""

from __future__ import annotations

import csv
import json
import math
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

_CSV_SPECS: List[Tuple[str, str]] = [
    ("step_id", "step_id"), ("step_order", ""), ("label", "label"), ("category", "category"),
    ("git_sha_or_config", "git_sha_or_config"), ("timestamp_utc", "timestamp_utc"),
    ("profile", "profile"), ("integrity_ok", "integrity.integrity_ok"),
    ("uncached_throughput_pps", "summary.uncached_throughput_pps"), ("speedup_vs_baseline", ""),
    ("uncached_p50_ms", "summary.uncached_p50_ms"), ("uncached_p95_ms", "summary.uncached_p95_ms"),
    ("uncached_p99_ms", "summary.uncached_p99_ms"), ("uncached_mean_ms", "summary.uncached_mean_ms"),
    ("uncached_error_rate", "summary.uncached_error_rate"), ("classification_accuracy", "integrity.classification_accuracy"),
    *[(f"tier_a_{c}", f"tiers.tier_a_fast.{k}") for c, k in (("throughput_pps", "throughput_pps"), ("p50_ms", "p50_ms"), ("p95_ms", "p95_ms"), ("p99_ms", "p99_ms"), ("mean_ms", "mean_ms"), ("pass_rate", "match_rate"))],
    *[(f"tier_b_{c}", f"tiers.tier_b_heavy.{k}") for c, k in (("throughput_pps", "throughput_pps"), ("p50_ms", "p50_ms"), ("p95_ms", "p95_ms"), ("p99_ms", "p99_ms"), ("mean_ms", "mean_ms"), ("pass_rate", "match_rate"))],
    *[(f"tier_c_{c}", f"tiers.tier_c_mixed.{k}") for c, k in (("throughput_pps", "throughput_pps"), ("p50_ms", "p50_ms"), ("p95_ms", "p95_ms"), ("p99_ms", "p99_ms"), ("accuracy", "match_rate"))],
    ("peak_concurrency_level", ""), ("peak_concurrency_pps", ""), ("peak_concurrency_p95_ms", ""),
    ("peak_batch_size", ""), ("peak_batch_pps", ""),
    ("cached_throughput_pps", "tiers.tier_cached.throughput_pps"), ("cached_p50_ms", "tiers.tier_cached.p50_ms"), ("cached_p95_ms", "tiers.tier_cached.p95_ms"),
    ("cold_start_s", "lifecycle.cold_start_s"), ("worker_recovery_s", "lifecycle.worker_recovery_s"),
    *[(k, f"telemetry.{k}") for k in ("zombie_repl_peak", "cpu_mean_pct", "cpu_peak_pct", "host_ram_total_gb", "host_ram_used_peak_gb", "stack_rss_peak_gb", "stack_pss_peak_gb", "per_worker_rss_mb_mean", "per_worker_pss_mb_mean", "repl_workers_peak", "est_worker_capacity_80pct_ram")],
]
CSV_COLUMNS: List[str] = [col for col, _ in _CSV_SPECS]


def _get(d: Any, path: str, default: Any = None) -> Any:
    cur = d
    for k in path.split("."):
        if not isinstance(cur, dict) or k not in cur:
            return default
        cur = cur[k]
    return cur


def load_jsonl(path: Path) -> List[Dict[str, Any]]:
    if not path.exists():
        return []
    records: List[Dict[str, Any]] = []
    for line_no, raw in enumerate(path.read_text(encoding="utf-8").splitlines(), start=1):
        if line := raw.strip():
            try:
                records.append(json.loads(line))
            except json.JSONDecodeError as exc:
                raise ValueError(f"Malformed JSON at {path}:{line_no}: {exc}") from exc
    return records


def upsert_record(jsonl_path: Path, record: Dict[str, Any], replace_same_step_id: bool = False) -> List[Dict[str, Any]]:
    jsonl_path.parent.mkdir(parents=True, exist_ok=True)
    records = load_jsonl(jsonl_path)
    step_id = record.get("step_id")
    if replace_same_step_id and step_id is not None:
        idx = next((i for i, r in enumerate(records) if r.get("step_id") == step_id), None)
        records.append(record) if idx is None else records.__setitem__(idx, record)
        jsonl_path.write_text("".join(json.dumps(r) + "\n" for r in records), encoding="utf-8")
    else:
        records.append(record)
        with jsonl_path.open("a", encoding="utf-8") as f:
            f.write(json.dumps(record) + "\n")
    return records


def find_baseline_pps(records: Sequence[Dict[str, Any]]) -> Optional[float]:
    for rec in records:
        if rec.get("category") == "baseline" or str(rec.get("step_id", "")).startswith("step0"):
            if isinstance((pps := _get(rec, "summary.uncached_throughput_pps")), (int, float)) and pps > 0:
                return float(pps)
    pps = _get(records[0], "summary.uncached_throughput_pps") if records else None
    return float(pps) if isinstance(pps, (int, float)) and pps > 0 else None


def flatten_record_for_csv(rec: Dict[str, Any], step_order: int, baseline_pps: Optional[float]) -> Dict[str, Any]:
    row = {col: _get(rec, path) for col, path in _CSV_SPECS if path}
    pps = row.get("uncached_throughput_pps")
    best_c = max(rec.get("concurrency_sweep") or (), key=lambda x: x.get("throughput_pps") or 0.0, default={})
    best_b = max(rec.get("batch_sweep") or (), key=lambda x: x.get("throughput_pps") or 0.0, default={})
    row.update({
        "step_order": step_order,
        "speedup_vs_baseline": round(pps / baseline_pps, 3) if (baseline_pps and baseline_pps > 0 and isinstance(pps, (int, float))) else None,
        "peak_concurrency_level": best_c.get("concurrency"),
        "peak_concurrency_pps": best_c.get("throughput_pps"),
        "peak_concurrency_p95_ms": best_c.get("p95_ms"),
        "peak_batch_size": best_b.get("batch_size"),
        "peak_batch_pps": best_b.get("throughput_pps"),
    })
    return row


def export_csv(records: Sequence[Dict[str, Any]], csv_path: Path) -> None:
    csv_path.parent.mkdir(parents=True, exist_ok=True)
    base = find_baseline_pps(records)
    with csv_path.open("w", encoding="utf-8", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=CSV_COLUMNS)
        writer.writeheader()
        for idx, rec in enumerate(records):
            writer.writerow(flatten_record_for_csv(rec, idx, base))


def audit_ledger(records: Sequence[Dict[str, Any]]) -> Tuple[bool, List[str]]:
    issues, seen = [], set()
    for i, rec in enumerate(records):
        sid = rec.get("step_id", f"<idx:{i}>")
        if sid in seen:
            issues.append(f"Duplicate step_id: {sid}")
        seen.add(sid)
        integrity = rec.get("integrity") or {}
        if not integrity.get("integrity_ok", False):
            issues.append(f"[{sid}] integrity_ok=False: {integrity.get('warnings')}")
        if (acc := integrity.get("classification_accuracy")) is not None and acc < 0.99:
            issues.append(f"[{sid}] Low classification_accuracy={acc:.4f} (< 0.99)")
        pps = _get(rec, "summary.uncached_throughput_pps")
        if not isinstance(pps, (int, float)) or math.isnan(pps) or pps <= 0:
            issues.append(f"[{sid}] Invalid uncached_throughput_pps={pps!r}")
    return (not issues), issues


def format_markdown_summary(records: Sequence[Dict[str, Any]]) -> str:
    if not records:
        return "_No benchmark runs recorded yet._\n"
    base = find_baseline_pps(records)
    lines = [
        "| Step | Category | Uncached (p/s) | Speedup | p50 (ms) | p95 (ms) | p99 (ms) | Worker PSS (MB) | Stack PSS (GB) | Cached (p/s) | Integrity |",
        "|------|----------|---------------:|--------:|---------:|---------:|---------:|----------------:|---------------:|-------------:|:---------:|",
    ]
    fmt = lambda v, f=".2f", s="": "—" if v is None else (f"{v:{f}}{s}" if isinstance(v, (int, float)) else str(v))
    for idx, rec in enumerate(records):
        r = flatten_record_for_csv(rec, idx, base)
        lines.append(
            f"| {r['label']} | {r['category']} | {fmt(r['uncached_throughput_pps'])} | "
            f"{fmt(r['speedup_vs_baseline'], '.2f', 'x')} | {fmt(r['uncached_p50_ms'], '.1f')} | "
            f"{fmt(r['uncached_p95_ms'], '.1f')} | {fmt(r['uncached_p99_ms'], '.1f')} | "
            f"{fmt(r['per_worker_pss_mb_mean'], '.0f')} | {fmt(r['stack_pss_peak_gb'], '.2f')} | "
            f"{fmt(r['cached_throughput_pps'])} | {'PASS' if r['integrity_ok'] else 'WARN'} |"
        )
    return "\n".join(lines) + "\n"
