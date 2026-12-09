# Verification & Benchmark Integrity Audit Checklist

**Scope:** Benchmark & Verification Integrity Audit  
**Suite Paths:**
- Correctness, Soundness, Isolation & Resilience Verifier: `/Users/paws/personal/af_dataset/lean_server_opt/verify/verify_suite.py`
- Automated Benchmark & Graph Integrity Auditor: `/Users/paws/personal/af_dataset/lean_server_opt/verify/audit_benchmark.py`

**Target VM:** `instance-20261201-052044` (`asia-south1-c`, project `mathbench`)  
- **Hardware:** AMD EPYC 9B45 (Zen 5), 48 physical cores / 96 vCPUs, 1 NUMA node, 365.9 GiB RAM (0 B swap), 1.5 TB NVMe SSD  
- **Toolchain:** Lean 4 & Mathlib `v4.34.0-rc1`  
- **Protected VM Services (DO NOT TOUCH):** `:8091` (`~/researchAF/server.py`), `:443` (`caddy`), and existing user directories (`~/arxivmeta`, `~/mathressumm`, `~/researchAF`, `~/venv`, `~/zbmath`).

---

## Gate 1: Correctness, Soundness, Isolation & Resilience (`verify_suite.py`)

Every optimization step (`Step 0 Baseline` -> `Final`) **MUST pass `verify_suite.py` with 0 critical failures and 0 regressions vs Step 0 Baseline** before its benchmark numbers are accepted into the canonical progression ledger.

### Standard Invocation on VM (over localhost)
```bash
# Step 0 Baseline (records canonical ground-truth verdicts):
python3 verify_suite.py \
  --base-url http://127.0.0.1:8000 \
  --step-label step0_baseline \
  --concurrency 32 \
  --wave-size 128 \
  --stress-count 120 \
  --check-procs \
  --output reports/step0_baseline_verify.json

# Every Subsequent Optimization Step i (diffs every verdict against Step 0 Baseline!):
python3 verify_suite.py \
  --base-url http://127.0.0.1:8000 \
  --step-label <step_id> \
  --concurrency 48 \
  --wave-size 144 \
  --stress-count 128 \
  --check-procs \
  --compare-baseline reports/step0_baseline_verify.json \
  --output reports/<step_id>_verify.json
```

### Mandatory Verification Invariants
- [ ] **1.1 Valid Mathlib & Multi-Command Chaining:** Valid `import Mathlib` proofs (`ring`, `norm_num`, `decide`, `omega`, `linarith`, `Finset.sum_range_succ`, `Real.sq_sqrt`) AND multi-declaration sequential snippets (`def` -> `lemma` -> `theorem` in a single request) return `VALID` (0 errors, 0 sorries).
- [ ] **1.2 Invalid Proof Rejection:** Type mismatches, false `omega`/`ring` claims, unsolved tactic goals, syntax errors, unknown identifiers, non-terminating `def`s, and `unsafe` calls from safe `theorem`s all return `INVALID` with compiler error diagnostics.
- [ ] **1.3 Zero False Acceptance of `sorry` / `admit`:** Direct `:= sorry`, `by sorry`, `by admit`, hidden `sorry` in earlier helper `lemma`s/`def`s when the final `theorem` has no `sorry` token, and `set_option linter.all false` + `sorry` ALL return `SORRY` (never `VALID`).
- [ ] **1.4 Custom Axiom & `#print axioms` Transparency:** Custom `axiom cheat : False` is either rejected outright or accurately exposed in `#print axioms` info diagnostics (info diagnostics must not be silently stripped if raw `axiom` declarations are permitted).
- [ ] **1.5 Header Splitter Soundness:** Leading `--` comments (with fake commented-out imports), nested `/- ... /- import Fake -/ ... -/` block comments, `/-! ... -/` module docstrings after imports, identifiers starting with `import_`/`module_`, `set_option`/`universe`/`open`/`namespace`/`section` preambles, empty imports, `import Init`, `import Std`, and `import Mathlib.*` submodules all match true Lean 4 semantics. Mid-file `import` after a `def` MUST fail (`INVALID`).
- [ ] **1.6 Superset-Import Soundness & Exactness:**
  - Non-existent `import Mathlib.BogusModule` MUST fail (`INVALID`).
  - Narrow imports (`import Mathlib.Data.Nat.Basic`, empty imports) defining root identifiers like `def Irrational` or `def Finset` MUST pass (`VALID`, no root-namespace collision from silent mapping to `import Mathlib`).
  - Narrow imports (`import Mathlib.Data.Nat.Basic`) using unimported tactics (`by ring`) MUST fail (`INVALID`) unless an explicit opt-in non-default mode is requested.
- [ ] **1.7 Strict Inter-Request State & Cache Isolation (`wave_size >= 128` > 96 vCPUs):**
  - Zero leakage across warm `env: 0` / Zygote workers for `def`s, `axiom`s + `@[simp]` attributes, typeclass `instance`s (`Inhabited Empty`), `set_option maxHeartbeats 1`, and `notation`/macros.
  - Response cache keys MUST include full canonicalized headers (`import Mathlib` vs `import Init` on identical body must never collide).
  - Transient timeouts (`timeout=1s`) MUST NOT poison the response cache for subsequent requests with larger timeout budgets (`timeout=15s`).
- [ ] **1.8 Fault & Concurrency Resilience:**
  - `set_option maxHeartbeats 0` + `run_elab while true` infinite loops terminate cleanly near the request timeout budget via process-group `SIGKILL`, leaving **0 zombie (`Z`) or spinning orphaned `repl` processes**, while concurrent fast Mathlib proofs succeed with low tail latency.
  - Memory-spike requests are cleanly contained without server crash, and 100% worker pool capacity recovers immediately afterward.
  - Heterogeneous batch requests preserve exact 1-to-1 `id`/`custom_id` mapping with zero collateral damage from failing/timing-out batch neighbours.
  - High-concurrency adversarial stress (`>= 96-128` mixed requests) achieves **100.0% deterministic classification accuracy**.
- [ ] **1.9 Lean-Version Portability & Capability Fallback Audit:**
  - Server, runtime, `tmpfs`, and `systemd` configs must dynamically resolve `LEAN_SERVER_LEAN_VERSION` / `lean-toolchain` / workspace paths (never hard-locked to `v4.34.0-rc1`).
  - Optional fast-path capabilities (`--ndjson`, `"ephemeral": true`, Zygote fork-server) must auto-probe at startup and fall back cleanly to direct-exec stock `repl` while still passing `verify_suite.py`.

---

## Gate 2: Benchmark Methodology & Graph Integrity Checklist (`audit_benchmark.py`)

Run after every benchmark step and before finalizing graphs:
```bash
python3 audit_benchmark.py \
  --bench-dir ../bench \
  --jsonl ../bench/results.jsonl \
  --csv ../bench/results.csv \
  --graphs-dir ../graphs \
  --output reports/benchmark_audit.json
```

### Mandatory Benchmark Honesty Checks
- [ ] **2.1 Localhost Execution Only:** Benchmarks execute directly on `instance-20261201-052044` targeting `http://127.0.0.1:8000` (zero WAN/SSH tunnel latency jitter).
- [ ] **2.2 Quiescent VM Pre-Flight:**
  - No background `lake build`, `git`, `apt`, or competing benchmark/verification load running during timed phases (`preflight_cpu_busy_pct <= 15%`, ideally `< 3%`).
  - Protected user services (`:8091`, `:443`) undisturbed.
  - CommitLimit / memory pressure monitored (`0 B` swap on VM with `vm.overcommit_memory=0`).
- [ ] **2.3 True Uncached Elaboration Measurement:**
  - Every uncached proof uses a unique per-run `run_nonce` + `idx` theorem identifier AND sends `X-Bypass-Cache: 1` (plus schema cache-bypass flag once caching is added).
  - If server exposes `/metrics` or cache hit counters, verify **0 cache hits** occur during uncached Tier A / B / C / D runs.
  - Physical elaboration sanity check: `uncached_p50_ms >= 0.4 ms` (flags any accidental sub-0.2ms hash-cache hit or stub).
- [ ] **2.4 Anti-Fast-Fail Response Verification Gate:**
  - Every response in `bench-harness` is checked against its ground-truth `expected_outcome` (`valid`, `invalid`, `sorry`, `timeout`).
  - Empty `{}` REPL responses without `"env"` MUST NOT be counted as `valid`.
  - Reported `uncached_throughput_pps` MUST match `verified_matched_proofs / wall_s` within 1%, with `tier_a_pass_rate >= 0.995`, `tier_b_pass_rate >= 0.995`, `tier_c_accuracy >= 0.98`, and `uncached_error_rate == 0.0`. A fast-failing broken server is NEVER recorded as high QPS.
- [ ] **2.5 Strict Separation of Uncached vs Cached/Deduped QPS:**
  - Content-addressed caching / singleflight deduplication throughput is recorded ONLY in `cached_throughput_pps` (`tier_cached`) and NEVER blended into `uncached_throughput_pps` or `speedup_vs_baseline`.
- [ ] **2.6 Apples-to-Apples Cross-Step Invariants:**
  - Identical `profile` (e.g., `standard` or `full`) and RNG `seed` across `Step 0 Baseline` and every subsequent optimization step in `results.jsonl`.
  - Warmup phase completed before steady-state timer starts on every step; cold-start (`cold_start_s`) measured separately.
- [ ] **2.7 Ledger <-> CSV <-> Final Graphs 1-to-1 Parity:**
  - `results.csv` row count, `step_id` ordering, `uncached_throughput_pps`, latencies, memory PSS/RSS, and `speedup_vs_baseline` (`step_pps / baseline_pps`) match `results.jsonl` exactly.
  - All 5 charts (`01_throughput_progression.png` .. `05_dashboard_summary.png`) exist, are high-DPI (`>= 1800x1000`), have `mtime >= results.jsonl`, and plot exact values from `results.jsonl`.
