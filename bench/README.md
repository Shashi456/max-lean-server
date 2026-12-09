# Kimina Lean Server Benchmark Harness & Experiment Ledger

Rigorous, reproducible benchmark suite, Linux `/proc` telemetry collector, experiment ledger (`results.jsonl` / `results.csv`), and publication-grade matplotlib charting pipeline (`../graphs/`).

## Files

| File | Role |
|---|---|
| `api_adapter.py` | Zero-dependency HTTP/1.1 keep-alive client with Kimina v1/v2 auto-detection, strict response outcome classifier (`valid`, `sorry`, `invalid`, `timeout`, `server_error`), and `X-Bypass-Cache: 1` support. |
| `workloads.py` | Real Mathlib 4 proof corpus across Tier A (Fast), Tier B (Heavy), Tier C (Mixed headers, failing/sorry/syntax-error/timeout probes), Tier D (Concurrency & Batch sweeps), and a strictly separate Cached/Deduped pool. |
| `telemetry.py` | Linux `/proc` telemetry sampler (host CPU %, RAM, swap, KSM, per-worker RSS & PSS via `/proc/<pid>/smaps_rollup`, worker count, zombie REPL detection). |
| `ledger.py` | Canonical `results.jsonl` schema manager, deterministic `results.csv` exporter, integrity auditor, and Markdown progression summary table. |
| `run_bench.py` | Main CLI runner (run directly on VM over `http://127.0.0.1:<port>` to eliminate WAN/SSH jitter). Includes `--validate-corpus` and `--dry-run-mock`. |
| `plot_results.py` | Generates 5 high-DPI (300 DPI) progression charts in `../assets/graphs/`. |

## Benchmark Integrity Guarantees

1. **Zero Hidden Cache Hits on Uncached Runs**: Every uncached proof gets a unique per-run & per-request theorem name nonce (`bench_<prefix>_<nonce>_<idx>`) AND sends `X-Bypass-Cache: 1` (+ optional `bypass_cache: true` when supported by server schema).
2. **Strict Uncached vs Cached Separation**: Cached/deduped throughput is measured only in its own opt-in phase (`--include-cached`) and stored in separate fields (`cached_throughput_pps`) — never mixed into headline uncached throughput or latency.
3. **Outcome Verification on Every Request**: Every response is checked against its ground-truth `expected_outcome`. Server errors or misclassified proofs flag `integrity_ok=False` so a broken fast-failing server can never record inflated throughput.
4. **Deterministic Apples-to-Apples Workloads**: Template ordering and numeric parameters are drawn from a fixed `--seed` (default `42`) so every optimization step evaluates the exact same mathematical proof distribution.
5. **Pre-Flight Noise & Leak Checks**: Warns if pre-flight host CPU > 15% and checks for zombie `repl` processes before and after controlled timeout probes.

## Quick Commands

```bash
# Local end-to-end dry run (in-process mock server, no GCP VM access):
python3 run_bench.py --dry-run-mock --step-id dryrun_0 --label "Mock Dry Run" --profile smoke --include-cached --no-ledger-write

# Validate all Mathlib templates locally against a running server:
python3 run_bench.py --validate-corpus --url http://127.0.0.1:8000

# Run a tracked optimization step on localhost:
python3 run_bench.py \
  --url http://127.0.0.1:8000 \
  --step-id step0_baseline \
  --label "Step 0: Baseline Kimina" \
  --category baseline \
  --git-sha-or-config "kimina-main default" \
  --profile standard \
  --include-cached

# Regenerate charts locally from results.jsonl:
python3 plot_results.py --input results.jsonl --output-dir ../assets/graphs
```
