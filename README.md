# max-lean-server

> **Starts from [Kimina Lean Server](https://github.com/project-numina/kimina-lean-server)** (`project-numina/kimina-lean-server`, MIT) and keeps full wire compatibility with `kimina-client` (`/api/check`, `/verify`, `/health`).
> **Takes architectural and verification-security inspiration from Mistral AI's [LeanstralSafeVerify](https://github.com/mistralai/LeanstralSafeVerify)** (`mistralai/LeanstralSafeVerify`, Apache-2.0) and [SafeVerify](https://github.com/GasStationManager/SafeVerify).

`max-lean-server` is a high-throughput, liveness-first Lean 4 + Mathlib verification server for `pass@k` evaluation, agentic provers, autoformalization sweeps, and RL rollouts. It runs a compiler-exact header router, L1 content cache + singleflight, cooperative `cancelTk` worker recovery, `infotree="failure_goals"` goal extraction, bounded elastic scaling, and opt-in native-compiled Mathlib tactics over a pre-warmed, topology-pinned pool of patched (or stock) Lean `repl` workers.

**Measured against unmodified Kimina (`fb2393d`) on a 48-core / 96-thread AMD EPYC 9B45 (Zen 5, 366 GiB RAM, Lean `v4.34.0-rc1`):**
- **10.81×–10.90×** uncached mixed throughput (`57.1 → 616.6 proofs/s` on Rust Step 14; `621.9 proofs/s` peak on Step 12), **25.6×–25.8×** fast Tier-A (`65.2 → 1,669.1–1,684.4 proofs/s`), and **6.0×** heavy Tier-B (`45.6 → 272.7–275.0 proofs/s`)
- **58.7×** high-concurrency throughput at `c=96` (`15.4 → 902.2 proofs/s`) and **46.6×–63.7×** batch `bs=96` throughput (`9.8 → 456.2–623.1 proofs/s`)
- **48.7×** lower median latency (`705.6 → 14.5 ms`), **6.4×** lower p99 (`1,041.3 → 162.2 ms`), **`-20.3%`** per-worker PSS (`577 → 460 MiB`), and **`0.09 ms` (90 µs)** single-request cached hits (**5,347–6,066 proofs/s** client-bound via L1 cache + singleflight)
- **3.39×–4.15×** wall speedup (**5.40×–6.50×** less Lean CPU) on `pass@32` shared-preamble batches and **14.3×** lower p50 (`514.1 → 35.9 ms`, `2.35×` wall) on `miniCTX` 3-depth proof trees via Lean-side `CommandParsedSnapshot` prefix reuse
- **0 / 380 False Accepts (`0.00%`)** in the live differential kernel parity prover vs attested stock unpatched cold Lean `v4.34.0-rc1` + **3,427,080** ASan+UBSan lockstep SwissTable ops (`0` mismatches/leaks) + **72/72** `verify_suite.py` + **32/32** `verify_turbo_invariants.py` + **109/109** `audit_benchmark.py` (`0` warnings)
- Hardened two-tier RL Checker on the [`rl-checker`](https://github.com/Shashi456/max-lean-server/tree/rl-checker) branch (`bwrap=ON`, 100%-stock C++ Tier-2 kernel replay TCB): **334.3 Mathlib RL proofs/s** on 16 T1 + 8 T2 cores (`19.2 ms` p50, `5.4 ms` Stock Tier-2), **28/28** live adversarial exploits blocked, **256/256** Stock-vs-Turbo verdict parity

---

## Quickstart

### Single toolchain

```bash
git clone https://github.com/Shashi456/max-lean-server.git && cd max-lean-server
cp .env.example .env                        # set LEAN_SERVER_LEAN_VERSION (e.g. v4.34.0-rc1)
bash scripts/setup.sh                       # elan + repl + fast-path patch + Mathlib cache + .venv
.venv/bin/python -m server                  # listens on 127.0.0.1:8000; /health returns 200 once warm

curl -s localhost:8000/health | jq .status  # "ok"
curl -s localhost:8000/api/check -H 'content-type: application/json' -d '{
  "snippets": [{"id": "t1", "code": "import Mathlib\ntheorem t (n : ℕ) : n + 0 = n := by simp"}],
  "timeout": 60
}'
```

### Opt-in native-compiled Mathlib tactics (Step 9)

Compile the curated 15-root Mathlib tactic closure (`Ring`, `Linarith`/`nlinarith`, `FieldSimp`, `GCongr`, `Positivity`, `NormNum`, `Abel`, `LinearCombination`, `Group`, `Tauto`, `Zify`, `Qify`, `Rify`, `CancelDenoms`, `Aesop` — `984` C-level modules, `~18s` on 32 cores) into a single `RTLD_NOW`-verified shared library without modifying `mathlib4/`:

```bash
.venv/bin/python scripts/build_native_mathlib_tactics.py \
  --project-dir ./mathlib4 \
  --repl-bin ./repl/.lake/build/bin/repl \
  --output-dir ./native_tactics \
  --opt-flags "-O3 -march=native" \
  --jobs 32 --benchmark-ab

# Enable in .env (automatically disabled under LEAN_SERVER_PROFILE=repro; fail-soft if missing):
echo "LEAN_SERVER_PRECOMPILED_SO=$(ls -1t native_tactics/libmathlib_tactics_*.so | head -n1)" >> .env
```

`repl --load-dynlib <so> --capabilities` attests `loaded_dynlibs`, `.meta.json` pins `lean_githash` + `mathlib_rev`, and `/health` publishes `capabilities.native_tactics=true` and `pins.repl.native_tactics_sha` inside `pins.fingerprint`.

### Native Rust orchestrator (Step 14 — drop-in replacement for Python `server/`)

```bash
cd rust_server
RUSTFLAGS="-C target-cpu=native" cargo build --release
./target/release/max-lean-server-rs         # reads the exact same .env / LEAN_SERVER_* flags
```

### Opt-in BOLT HugeText REPL & Lean C++ Zen 5 overlay (Steps 11–12)

```bash
# Step 11: BOLT-optimized 2 MiB HugeText REPL staged root-owned on /opt/leanhuge
bash scripts/build_bolt_repl.sh

# Step 12 + 12b: Lean C++ SIMD SwissTable flat_hash + fast_rc overlay (-march=znver5, ASan+UBSan gated)
bash lean_cpp_opt/step12_lean_cpp/build_lean_zen5.sh --mode fast-cpp --tier sharecommon --with-fast-rc
```

### Production (`systemd`)

```bash
sudo bash scripts/setup_os.sh               # THP=madvise, kimina-lean.slice (MemoryMax), page-cache warm
sudo cp deploy/systemd/kimina-lean.slice deploy/systemd/kimina-lean-server.service /etc/systemd/system/
sudo systemctl daemon-reload && sudo systemctl enable --now kimina-lean-server
```

### Multi-toolchain hosting on one machine

```bash
# Example /etc/kimina-lean/v4_28.env:
#   LEAN_SERVER_LEAN_VERSION=v4.28.1
#   LEAN_SERVER_PORT=8028
#   LEAN_SERVER_CPU_LIST=32-47,80-95
#   LEAN_SERVER_MIN_REPLS=0
sudo cp deploy/systemd/kimina-lean@.service /etc/systemd/system/
sudo systemctl enable --now kimina-lean@v4_28 kimina-lean@v4_34
```

Place Caddy or nginx in front (e.g. `handle_path /v4.28/* { reverse_proxy 127.0.0.1:8028 }`) so each client uses a standard base URL.

---

## Benchmarks

Host: AMD EPYC 9B45 (48C/96T Zen 5, 366 GiB RAM, Debian 13, Linux 6.12, Lean/Mathlib `v4.34.0-rc1`).
Suite: `bench/run_bench.py`, `profile=standard`, `seed=42`, uncached (`X-Bypass-Cache: 1`), 100% ground-truth verdict match on every step.

| Step | Optimization | Headline A+B @ c=48 (p/s) | Tier A fast (p/s) | Tier B heavy (p/s) | p50 (ms) | p95 (ms) | p99 (ms) | Peak conc. (p/s @ c) | Batch bs=96 (p/s) | PSS/worker (MiB) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | Unmodified Kimina (`fb2393d`) | 57.1 | 65.2 | 45.6 | 705.6 | 957.1 | 1,041.3 | 58.1 @ 48 | 11.0 | 577 |
| 1 | Direct `repl` exec, `LEAN_SYSROOT`, 1 Lean thread | 58.8 | 63.5 | 51.1 | 681.8 | 931.1 | 933.4 | 65.1 @ 48 | 22.0 | 581 |
| 2 | `uvloop` + `httptools` + `orjson`, zero-poll IPC | 47.8¹ | 36.8¹ | 119.9 | 36.2 | 317.9 | 2,520.5¹ | 211.6 @ 32 | 182.0 | 568 |
| 3 | Pinned pre-warmed pool, exact header router, Zen 5 topology | 344.1 | 1,127.9 | 144.0 | 24.2 | 247.5 | 321.6 | 465.2 @ 96 | 320.3 | 501 |
| 4 | REPL fast path (`ndjson`, `ephemeral`, `leak-env`) | 346.4 | 1,126.9 | 145.2 | 25.8 | 247.1 | 317.8 | 554.4 @ 96 | 266.1 | 473 |
| 5 | THP `madvise` + mimalloc tuning, 88 workers, cgroup slice | 346.4 | 1,149.8 | 144.5 | 24.3 | 251.6 | 322.3 | 427.2 @ 128 | 274.5 | **462** |
| 6 | O(1) standby swap, fast lane, `rid` anti-spoof, closure routing | 346.1 | 1,168.3 | 143.8 | 23.6 | 257.8 | 321.9 | 420.0 @ 96 | 331.4 | 477 |
| 7 | L1 cache + singleflight², telemetry, production `systemd` | 343.6 | 1,104.2 | 144.5 | 27.6 | 248.4 | 320.7 | 432.7 @ 96 | 332.5 | 474 |
| 8 | `failure_goals`, `cancel_fd` soft-cancel, `group_id`, elastic pool | 353.4 | 1,116.7 | 149.3 | 26.4 | 230.4 | 315.0 | 487.0 @ 96 | 370.8 | 473 |
| 9 | Native Zen 5 Mathlib tactics (`984`-mod `-O3 -march=znver5`) | 466.3 | 1,293.6 | 204.6 | 22.6 | 189.6 | 220.6 | 561.4 @ 96 | 426.2 | 474 |
| 10 | Slim-50 codebase refactor (`-52.4%` prod / `-54.1%` total LoC) | 489.7 | 1,463.1 | 210.1 | 17.8 | 182.2 | 217.9 | 593.0 @ 96 | 428.7 | 471 |
| 11 | Sync REPL v3 + `llvm-bolt-19` + 2 MiB HugeText + Bounded-LPT | 598.7 | 1,652.6 | 263.1 | 16.1 | 146.2 | 168.0 | 777.8 @ 96 | 591.7 | 469 |
| 12 | Lean C++ SIMD SwissTable `flat_hash` + `fast_rc` + Zen 5 | **621.9** | **1,684.4** | **275.0** | 16.0 | **137.2** | 162.6 | 896.6 @ 96 | **623.1** | 470 |
| 13 | Hardened incremental prefix snapshot + semantic `sorryAx` audit | 578.4 | 1,544.3 | 256.9 | 19.7 | 145.9 | 166.6 | 817.6 @ 128 | 496.0 | 462 |
| 14 | **Native Rust orchestrator (`max-lean-server-rs`) + prefix router** | **616.6** | 1,669.1 | 272.7 | **14.5** | 137.5 | **162.2** | **902.2 @ 96** | 456.2 | **460** |

¹ Step 2 removed Kimina's 100 ms poll quantization, exposing queuing tails in stock Kimina's unpinned pool (fixed in Step 3).
² On a strictly separate cached/deduplicated workload (`tier_cached`: 240 requests over 12 proofs), Steps 10–14 reach **5,347–6,066 proofs/s** (bounded by the benchmark's Python HTTP client; Step 14 answers single cached hits in **`0.09 ms` / 90 µs** with `100%` hit rate and `0` accidental hits across `1,367` uncached requests).

### Incremental Prefix Reuse (`pass@32` & `miniCTX`, `bench/prefix_bench_step14_rust.json`)

| Mode | Shared Prefix (p/s) | Control (p/s) | Wall Speedup | Lean CPU Speedup | Shared p50 (ms) | Control p50 (ms) | Match % |
|---|---:|---:|---:|---:|---:|---:|---:|
| `pass@32` Batch (`8×32`) | **159.29** (Step 13: 202.58) | 46.97 | **3.39×** (4.15×) | **5.40×** (6.50×) | 467.7 | 1,555.9 | 100.0% |
| `pass@32` Concurrent | **166.90** | 117.44 | **1.42×** | **1.70×** | **47.8** | 311.3 | 100.0% |
| `miniCTX` 3-Depth Tree | **35.79** | 15.25 | **2.35×** | **3.34×** | **35.9** | 514.1 | 100.0% |

Isolation canary: **PASS** (poisoned sibling leaves cannot leak across shared prefix snapshots).

### `infotree="failure_goals"` A/B (`bench/step8_infotree_ab.json`, `c=16`, uncached)

Drop-in replacement for agentic proof-state extractors (`goalsBefore` at the tightest failing tactic, `<=64 KiB` UTF-8 budget, `[]` on passing proofs while preserving `sorries`):

| Workload | `infotree="original"` | `infotree="failure_goals"` | Gain |
|---|---:|---:|---:|
| Passing proofs (`24`) | `63.4 p/s` · `51.6 ms` p50 · `7,780 B` mean | **`94.9 p/s` · `41.7 ms` p50 · `118 B` mean** | **`1.50×` throughput · `66.2×` smaller** |
| Failing multi-step (`16`) | `96.5 p/s` · `42.5 ms` p50 · `5,130 B` mean | **`108.2 p/s` · `36.9 ms` p50 · `1,026 B` mean** | **`1.12×` throughput · `5.0×` smaller · `16/16` `goalsBefore`** |

### Native Zen 5 Mathlib Tactics A/B (`bench/step9_native_ab_result.json`, isolated `CPU 2`, `110` proofs)

- **Overall**: Mean `28.19 → 23.46 ms` (**`1.202×`**) · p50 `17.25 → 14.18 ms` (**`1.217×`**) · `import Mathlib` `2,293 → 2,188 ms` (**`-105 ms`**) · `Private_Dirty` `439.1 → 431.0 MiB` (**`-8.1 MiB/worker`**; full 94-worker stack PSS `45.80 GiB` vs Step 8 `46.13 GiB`).
- **Per-tactic p50 speedup (11/11 faster)**: `aesop` **`2.47×`**, `norm_num` **`1.37×`**, `linarith` **`1.34×`**, `abel` **`1.28×`**, `simp` **`1.26×`**, `gcongr` **`1.24×`**, `omega` **`1.23×`**, `positivity` **`1.22×`**, `nlinarith` **`1.21×`**, `field_simp` **`1.14×`**, `ring` **`1.10×`**.

### Real-workflow, security & differential verification (`verify/verify_suite.py`, `verify/differential_conformance.py`)

| Scenario | Stock Kimina | max-lean-server |
|---|---:|---:|
| First call on `import Mathlib` + `import Aesop` (`pass@32` / agents) | 2,527 ms³ | **7.5 ms (`337×`)** |
| Mixed adversarial stress (120 requests @ c=32) | 4.8 req/s | **635.1 req/s (`132×`)** |
| Fast proofs while `maxHeartbeats 0` infinite loops run | 6,272 ms | **p50 19 ms / p95 20 ms (`315×` tail)** |
| Mixed-header Tier C (strict exact narrow `Mathlib.*` imports) | 3.6 p/s³ | **19.7–37.9 p/s** (`p50 52.9 ms`, exact) |
| Soundness, isolation, resilience, workflow, cancel, `group_id` & native-tactic suite | 52/58 | **72/72** + **32/32** `verify_turbo_invariants.py` + **109/109** `audit_benchmark.py` |
| Cold `lake env lean` differential oracle (72-case + 380-case adversarial parity prover) | — | **72/72 (100.0%)** + **0/380 False Accepts** (`379/380` exact + 1 strictly sounder `#guard_msgs` `sorryAx` catch) |

³ Measured under strict exact-import routing (stock Kimina silently rewrote narrow imports).

![Throughput](assets/graphs/01_throughput_progression.png)
![Latency](assets/graphs/02_latency_progression.png)
![Memory](assets/graphs/03_memory_efficiency.png)
![Concurrency](assets/graphs/04_concurrency_scaling.png)
![Summary](assets/graphs/05_dashboard_summary.png)
![Prefix Reuse](assets/graphs/06_prefix_pass32_speedup.png)

> [!TIP]
> Real-world sweep speed is bounded by client in-flight concurrency (`throughput = in_flight / latency`). Send all `k` candidates for a theorem in one `snippets[]` batch or scale client concurrency up to `GET /health` → `capacity.workers.tier1.target`.

---

## API

| Endpoint | Description |
|---|---|
| `POST /api/check` | Kimina v2: `{"snippets": [{"id", "code"}], "timeout", "debug", "reuse", "infotree"}` plus optional `options`, `import_policy` (`"exact"` \| `"promote_mathlib"`), `bypass_cache`, `group_id`, `stop_on_first_pass` (`false` default, `pass@k`-safe), `group_join`. |
| `POST /verify`, `POST /one_pass_verify_batch` | Kimina v1: `{"codes": [{"custom_id", "proof"\|"code"}], "timeout", "infotree_type", "disable_cache", "group_id", "stop_on_first_pass"}`. |
| `POST /api/groups/{group_id}/cancel` | Client-driven early cancellation of in-flight siblings for `group_id` after the client's own verdict check (`pass@k`-safe under default `stop_on_first_pass=false`). |
| `GET /health`, `/health/live`, `/health/ready`, `/api/info` | Readiness (503 while starting/draining), version pins (`pins.fingerprint`, `pins.repl.native_tactics_sha`), probed REPL capabilities, and pool capacity. |
| `GET /metrics` | Prometheus metrics (cumulative latency histograms, pool, cache, soft-cancel, group-cancel, exit reasons, build info); `?format=json` for JSON. |
| `GET /debug/workers`, `GET /debug/requests` | Live worker states and 16k in-memory request trace ring (auth required off loopback). |

Every check response carries `X-Leanpool-Fingerprint`, `X-Lean-Version`, `X-Cache-Status` (`HIT`/`MISS`/`BYPASS`), and `Server-Timing`. With `debug: true`, `diagnostics` includes deterministic `heartbeats` and `cpu_ms`.

---

## Configuration

See **[`FLAGS.md`](FLAGS.md)** for the full table of always-on wins and operator tradeoff flags. Key knobs:

| Flag | Default | Purpose |
|---|---|---|
| `LEAN_SERVER_PROFILE` | `throughput` | `repro` clamps workers to physical cores (`SMT=off`) and disables native tactic `.so` loading for load-invariant paper timing |
| `LEAN_SERVER_PRECOMPILED_SO` | `""` | Opt-in path to `libmathlib_tactics_<fp>.so` built by `scripts/build_native_mathlib_tactics.py` (auto-disabled in `repro`) |
| `LEAN_SERVER_MIN_REPLS` / `LEAN_SERVER_IDLE_TTL_S` | `max` / `300` | Bounded elastic `[min, max]` scaling with Drain-Time Guard + continuous saturation scale-up and idle reaper |
| `LEAN_SERVER_COOP_CANCEL` / `LEAN_SERVER_CANCEL_GRACE_MS` | `1` / `200` | Best-effort `LEAN_REPL_CANCEL_FD` cooperative `cancelTk` drain + `/proc` quiescence + barrier ping (hard-escalates meta/IO & dirty tasks to PGID `SIGKILL`) |
| `LEAN_SERVER_DEFAULT_OPTIONS` | `""` | `from-lakefile` applies project `leanOptions` (e.g. `autoImplicit=false`) with zero line shift |
| `LEAN_SERVER_HEADER_ALIAS` | `mathlib-first-closure` | `off` disables Tier-1 `Mathlib`-first closure aliasing |
| `LEAN_SERVER_CACHE_ENABLED` / `LEAN_SERVER_SINGLEFLIGHT` | `1` / `1` | Independently toggle L1 result cache and in-flight coalescing (`X-Bypass-Cache: 1` per request) |
| `LEAN_SERVER_API_KEY` | unset | Constant-time Bearer auth (required whenever exposing off `127.0.0.1`) |
| `LEAN_SERVER_USE_BWRAP` | `0` | `1` runs workers inside a `bubblewrap` network/filesystem sandbox |

---

## Portability & Security

- **Lean-version portable**: Every REPL fast path (`--ndjson`, `ephemeral`, `--leak-env`, `rid` anti-spoofing, `heartbeats`, `failure_goals`, `cancel_fd`, `load_dynlib`) is behaviorally probed at startup and degrades cleanly to unmodified `leanprover-community/repl` across Lean `v4.15`–`v4.35+`.
- **Liveness first**: Cooperative `cancelTk` (`LEAN_REPL_CANCEL_FD`) recovers pure timed-out or group-cancelled workers after proving snapshot-tree & `/proc` quiescence + barrier ping; meta/IO snippets (`#eval`, `run_elab`, `IO.FS`) and non-quiescent `"dirty": true` tasks escalate immediately to PGID `SIGKILL` with O(1) standby replacement while healthy siblings continue uninterrupted.
- **Security**: Binds to `127.0.0.1` by default, blocks direct-FD `/dev/stdout` frame forging via per-request `rid` nonces, and ships hardened `systemd` units (`NoNewPrivileges`, `IPAddressDeny=any`, `ReadOnlyPaths` on toolchains/`.olean`s). Lean elaboration executes arbitrary metaprograms (`#eval`, `run_elab`); never expose unauthenticated, and pair with an out-of-process kernel replay checker (e.g. `LeanstralSafeVerify` / `lake comparator`) for adversarial RL reward scoring.

---

## Repository Layout

```text
server/          FastAPI/uvloop server, header parser, Bounded-LPT pool manager, cache, telemetry
rust_server/     Native Rust axum/tokio drop-in orchestrator (max-lean-server-rs, Step 14)
lean_cpp_opt/    Step 12 SIMD SwissTable flat_hash + Step 12b fast_rc + Zen 5 builder & ASan equivalence proof
client/          Bundled kimina_client models for standalone installs
repl_patches/    Combined portable REPL v4 patch (sync elab, prefix snapshot, sorryAx scan, ndjson, cancel_fd, load_dynlib)
scripts/         setup.sh, setup_os.sh, restart_server.sh, build_native_mathlib_tactics.py, build_bolt_repl.sh
deploy/systemd/  kimina-lean.slice, kimina-lean-server.service, kimina-lean@.service
tests/           Unit and E2E server, runtime, cooperative-cancel, failure_goals, LPT & elastic-pool tests
bench/           Benchmark harness, pass@32/miniCTX prefix benchmark, 15-step results ledger, plotting
verify/          72-gate verify_suite, 32-gate turbo invariants, 380-case kernel parity prover & benchmark auditor
assets/graphs/   Step 0 -> Step 14 progression & pass@32 prefix charts (300 DPI)
FLAGS.md         Pure wins vs. operator/research tradeoff flags
```

---

## License & Acknowledgements

- **Server & tooling**: MIT License ([`LICENSE`](LICENSE)), starting from [Kimina Lean Server](https://github.com/project-numina/kimina-lean-server) (Project Numina, MIT).
- **REPL patches**: Apache-2.0, extending [leanprover-community/repl](https://github.com/leanprover-community/repl) (Scott Morrison & contributors).
- **Verification design inspiration**: [Mistral AI LeanstralSafeVerify](https://github.com/mistralai/LeanstralSafeVerify), [SafeVerify](https://github.com/GasStationManager/SafeVerify), and [Comparator](https://github.com/leanprover/comparator).
