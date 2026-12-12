# max-lean-server

> **Starts from [Kimina Lean Server](https://github.com/project-numina/kimina-lean-server)** (`project-numina/kimina-lean-server`, MIT) and maintains full wire compatibility with `kimina-client` (`/api/check`, `/verify`, `/health`).
> **Takes architectural and verification-security inspiration from Mistral AI's [LeanstralSafeVerify](https://github.com/mistralai/LeanstralSafeVerify)** (`mistralai/LeanstralSafeVerify`, Apache-2.0) and [SafeVerify](https://github.com/GasStationManager/SafeVerify).

`max-lean-server` is a high-throughput, liveness-first Lean 4 + Mathlib verification server built for `pass@k` evaluation, agentic theorem provers, autoformalization sweeps, and reinforcement learning rollouts.

---

## Why Standard Lean Servers Are Slow — and How `max-lean-server` Fixes It

Standard Lean 4 HTTP wrappers typically plateau around **50–60 proofs/s** (with ~700 ms median latency) on a 48-core server because of six compounding bottlenecks:

1. **Cold imports & header thrashing**: Importing `Mathlib` takes ~2.2–2.5 s per worker; narrow imports evict warm `Mathlib` workers, and unpatched `repl` processes re-spawn `lake env` / `lean --print-prefix` on startup.
2. **Polling & JSON overhead**: Periodic `sleep(0.1)` and `/proc` polling loops create a 100 ms latency floor, while re-parsing multi-megabyte `InfoTree` JSON payloads saturates the HTTP server core.
3. **CPU contention**: Unpinned multi-threaded Lean workers thrash L3 caches and starve the HTTP event loop on `CPU 0`.
4. **Redundant preamble work**: In `pass@k` and proof-tree search (`miniCTX`), every candidate repeats the same long file preamble (definitions, helper lemmas, `open`/`variable` scopes), forcing Lean to re-elaborate it `k` times.
5. **Interpreted Mathlib tactics**: Heavy tactics (`aesop`, `linarith`, `norm_num`, `ring`, `gcongr`) run inside Lean's bytecode interpreter instead of native machine code.
6. **Head-of-line blocking & hangs**: A single infinite loop (`maxHeartbeats 0`) or OOMing tactic can stall healthy proofs or leave zombie subprocesses behind.

`max-lean-server` removes each of these bottlenecks while preserving 100% kernel soundness:

```mermaid
flowchart TD
    Client["Client (kimina-client, HTTP/1.1 batch or concurrent)"]
    HTTP["HTTP Router + L1 Content Cache & Singleflight (Python uvloop/orjson or Drop-In Rust max-lean-server-rs)"]
    Route["Compiler-Exact Header Router + Bounded-LPT & Prefix-Sticky Scheduler"]
    T1["Tier-1 Pool: Pre-warmed import Mathlib (CCD-striped, pinned off CPU 0)"]
    SB["Standby Pool: Hot Spare Mathlib Workers (sub-0.05 ms O(1) swap)"]
    T2A["Tier-2a Pool: Empty-Header Init Workers"]
    T2B["Tier-2b Pool: Exact-Header LRU Workers"]
    REPL["Patched Sync Lean REPL Workers (CommandParsedSnapshot prefix cache + cooperative cancel_fd)"]
    OPT["Opt-In Speed Tiers: Native Mathlib Tactics .so + BOLT HugeText + Lean C++ SwissTable/FastRC"]

    Client --> HTTP
    HTTP -->|"L1 Cache HIT (0.09 ms)"| Client
    HTTP -->|"Cache MISS"| Route
    Route -->|"Mathlib & verified closure"| T1
    Route -->|"Empty header"| T2A
    Route -->|"Exact narrow imports"| T2B
    SB -.->|"Crash / timeout swap & fast-lane burst"| T1
    T1 --> REPL
    T2A --> REPL
    T2B --> REPL
    OPT -.->|"Progressive native acceleration"| REPL
```

### Key Capabilities

- **Compiler-Exact Routing & Partitioned Worker Pools**: A three-way Lean header lexer routes `import Mathlib` (and verified subsets of Mathlib's live module closure) to a dedicated CCD-striped, topology-pinned Tier-1 pool, empty-header snippets to a dedicated `Init` pool, and narrow/custom imports to an exact-header LRU pool — preserving exact `(line, column)` diagnostics and eliminating worker eviction.
- **Drop-In Native Rust Orchestrator (`max-lean-server-rs`)**: Wire-identical replacement for the Python FastAPI server written in Rust (`axum`/`tokio`) with a single-lock L1 content cache, 64-shard `DashMap` singleflight coalescing, zero-copy JSON response splicing, and 4-band Bounded-LPT scheduling.
- **Incremental Prefix Reuse for `pass@k` & `miniCTX`**: Lean-side `CommandParsedSnapshot` prefix caching paired with 2-level prefix-sticky routing reuses elaborated preambles across sibling proof attempts (`3.39×–4.15×` wall speedup, `5.40×–6.50×` lower aggregate reported REPL elapsed time, and `14.3×` lower median latency on deep proof trees) with strict leaf-to-prefix isolation.
- **Compact Failure-Goal Extraction (`infotree="failure_goals"`)**: Returns only `goalsBefore` at the tightest failing tactic (bounded to `64 KiB` UTF-8) and `[]` on passing proofs — cutting passing response payloads by **`66.2×`** and speeding up passing proof verification by **`1.50×`** compared to `infotree="original"`.
- **Native-Compiled Mathlib Tactics (Opt-In `.so`)**: Compiles the 15-root Mathlib tactic closure (`Ring`, `Linarith`, `FieldSimp`, `GCongr`, `Positivity`, `NormNum`, `Abel`, `LinearCombination`, `Group`, `Tauto`, `Zify`, `Qify`, `Rify`, `CancelDenoms`, `Aesop` — `984` C modules) into a single `RTLD_NOW`-verified shared library loaded via `--load-dynlib`, without modifying `mathlib4/`.
- **Liveness-First Isolation & Cooperative Cancellation**: Pure timed-out or group-cancelled proofs recover via a POSIX cancellation pipe (`LEAN_REPL_CANCEL_FD`) after verifying thread quiescence and a barrier ping; meta/IO code (`#eval`, `run_elab`, `IO.FS`) and non-quiescent workers escalate immediately to process-group `SIGKILL` with a `<0.05 ms` pre-warmed standby swap.
- **Hardened Two-Tier RL Checker (`rl-checker` branch)**: For adversarial RL reward scoring, the [`rl-checker`](https://github.com/Shashi456/max-lean-server/tree/rl-checker) branch isolates fast elaboration inside `bubblewrap` and replays every accepted proof term through a 100%-stock upstream Lean C++ kernel (`334.3 Mathlib RL proofs/s`, `28/28` live exploits blocked).

---

## Headline Performance

Measured against unmodified Kimina (`fb2393d`) on a 48-core / 96-thread AMD EPYC 9B45 (Zen 5, 366 GiB RAM, Debian 13, Linux 6.12, Lean & Mathlib `v4.34.0-rc1`):

| Metric | Unmodified Kimina (`fb2393d`) | `max-lean-server` | Gain |
|---|---:|---:|---:|
| **Uncached Mixed A+B (`c=48`)** | 57.1 proofs/s | **616.6 proofs/s** (Rust) / **621.9** (peak) | **10.8×–10.9×** |
| **Fast Tier-A (`c=48`, uncached)** | 65.2 proofs/s | **1,669.1–1,684.4 proofs/s** | **25.6×–25.8×** |
| **Heavy Tier-B (`c=48`, uncached)** | 45.6 proofs/s | **272.7–275.0 proofs/s** | **6.0×** |
| **High Concurrency (`c=96`, uncached)** | 15.4 proofs/s | **902.2 proofs/s** | **58.7×** |
| **Batch Throughput (`bs=96`, uncached)** | 9.8 proofs/s | **456.2–623.1 proofs/s** | **46.6×–63.7×** |
| **Median Latency (p50, uncached)** | 705.6 ms | **14.5 ms** | **48.7× lower** |
| **Tail Latency (p99, uncached)** | 1,041.3 ms | **162.2 ms** | **6.4× lower** |
| **Memory per Worker (PSS)** | 577 MiB | **460 MiB** | **-20.3%** |
| **Cached / Deduplicated Hits (L1 + Singleflight)** | — | **5,347–6,066 proofs/s** (`0.09 ms` single hit) | Client-bound |
| **`pass@32` Shared-Preamble Batch (`8×32`)** | 47.0 proofs/s (control) | **159.3–202.6 proofs/s** | **3.39×–4.15× wall** (`5.4×–6.5×` agg. REPL time) |
| **`miniCTX` 3-Depth Proof Trees** | 514.1 ms p50 (control) | **35.9 ms p50** (`35.8 proofs/s`) | **14.3× lower p50** (`2.35×` wall) |

---

## Quickstart

### 1. Standard Setup (Python Server)

Requires Linux or macOS, `git`, `curl`, and Python `3.10+`.

```bash
git clone https://github.com/Shashi456/max-lean-server.git && cd max-lean-server
cp .env.example .env                        # set LEAN_SERVER_LEAN_VERSION if needed (default: v4.34.0-rc1)
bash scripts/setup.sh                       # installs elan, builds patched repl, fetches Mathlib cache, sets up .venv
.venv/bin/python -m server                  # binds 127.0.0.1:8000; /health returns 200 once warm
```

Verify that the server is ready and check your first proof:

```bash
curl -s http://127.0.0.1:8000/health | jq '{status, lean_version, profile, workers: .capacity.workers.tier1}'

curl -s http://127.0.0.1:8000/api/check \
  -H 'content-type: application/json' \
  -d '{
    "snippets": [{"id": "t1", "code": "import Mathlib\ntheorem t (n : ℕ) : n + 0 = n := by simp"}],
    "timeout": 60
  }' | jq .
```

Or use the bundled `kimina_client` Python package directly:

```python
from kimina_client import KiminaClient

client = KiminaClient(api_url="http://127.0.0.1:8000")
resp = client.check("import Mathlib\ntheorem t (n : ℕ) : n + 0 = n := by simp", timeout=60)
print(resp.results[0].analyze())
```

### 2. Drop-In Rust Server (`max-lean-server-rs`)

The Rust server is a wire-identical, zero-copy replacement for `.venv/bin/python -m server` that cuts median latency to **14.5 ms** and single-hit cache latency to **0.09 ms** (requires Rust `1.85+`). Build it once and launch it **from the repository root** so it automatically picks up `.env`, `./repl`, `./mathlib4`, and `./native_tactics`:

```bash
RUSTFLAGS="-C target-cpu=native" cargo build --release --manifest-path rust_server/Cargo.toml
./rust_server/target/release/max-lean-server-rs
```

See [`rust_server/README.md`](rust_server/README.md) for shadow deployment and differential comparison commands.

---

## Optional Speed & Production Tiers

Everything below is strictly opt-in and degrades cleanly when absent. Start with the standard setup above, then enable any tier that fits your hardware and workload.

### Tier 1: Native-Compiled Mathlib Tactics (`.so`)

Compiles the 15-root Mathlib tactic closure (`984` C-level modules, `~18 s` on 32 cores) into a single shared library without touching `mathlib4/`. Yields **`1.20×–1.32×`** higher fleet throughput (`2.47×` on `aesop`, `1.37×` on `norm_num`, `1.34×` on `linarith`) and **`-8.1 MiB`** lower per-worker `Private_Dirty` RAM:

```bash
.venv/bin/python scripts/build_native_mathlib_tactics.py \
  --project-dir ./mathlib4 \
  --repl-bin ./repl/.lake/build/bin/repl \
  --output-dir ./native_tactics \
  --opt-flags "-O3 -march=native" \
  --jobs 32 --benchmark-ab

# Auto-discovered by default (LEAN_SERVER_NATIVE_TACTICS=auto; disabled under repro), or pin explicitly in .env:
echo "LEAN_SERVER_PRECOMPILED_SO=$(ls -1t native_tactics/libmathlib_tactics_*.so | head -n1)" >> .env
```

At startup, `repl --load-dynlib <so> --capabilities` attests `loaded_dynlibs`, `<so>.meta.json` pins `lean_githash` + `mathlib_rev`, and `GET /health` publishes `capabilities.native_tactics=true` and `pins.repl.native_tactics_sha` inside `pins.fingerprint`.

### Tier 2: BOLT-Optimized 2 MiB HugeText REPL (Linux)

Instruments and profile-optimizes the `repl` binary with `llvm-bolt` (using a built-in Mathlib training corpus or custom `--bodies`) and stages it (along with any native tactics `.so`) onto a 2 MiB huge-page `tmpfs` mount at `/opt/leanhuge` (reducing iTLB misses across 88+ workers):

```bash
bash scripts/build_bolt_repl.sh          # run with --help for --stage-dir, --bodies, --no-mount
```

Both the Python and Rust servers automatically detect BLAKE2b-attested binaries in `LEAN_SERVER_HUGETEXT_DIR` (default `/opt/leanhuge`, content-addressed at `/opt/leanhuge/<b2b16>/<fname>` with fail-closed dual-digest `<src_b2b> <bin_b2b>` sidecars) and fail soft to `./repl/.lake/build/bin/repl` if unavailable.

### Tier 3: Lean C++ SIMD SwissTable & FastRC Runtime Overlay (Linux x86_64)

Builds an isolated Lean C++ runtime overlay replacing hot kernel/elaborator hash tables (`replace_fn`, `expr_eq_fn`, `sharecommon`, `type_checker`) with an SSE2 16-way SwissTable (`flat_hash`) plus a single-threaded LIFO reference-count fast path (`fast_rc`), gated by ASan+UBSan hardware tests and pre/post-BOLT C++ kernel-unwind checks before atomic install. Never mutates `~/.elan`:

```bash
bash lean_cpp_opt/step12_lean_cpp/build_lean_zen5.sh \
  --mode fast-cpp \
  --tier sharecommon \
  --with-fast-rc \
  --arch auto \
  --repl-dir ./repl \
  --mathlib-dir ./mathlib4 \
  --out-bin /opt/leanhuge/repl
```

Run `--help` on the script to inspect `--arch` (`auto`, `znver5`, `native`), `--no-bolt`, and staging options.

### Tier 4: Production `systemd` & Multi-Toolchain Co-Hosting (Linux)

Configures `THP=madvise`, a cgroup v2 memory slice (`kimina-lean.slice`), `.olean` page-cache warming, and hardened `systemd` units (`NoNewPrivileges`, `IPAddressDeny=any`, `ReadOnlyPaths` on toolchains and `.olean` caches):

```bash
sudo bash scripts/setup_os.sh
# Python service:
sudo cp deploy/systemd/kimina-lean.slice deploy/systemd/kimina-lean-server.service /etc/systemd/system/
sudo systemctl daemon-reload && sudo systemctl enable --now kimina-lean-server
# Or native Rust service:
sudo cp deploy/systemd/kimina-lean.slice deploy/systemd/kimina-lean-server-rs.service /etc/systemd/system/
sudo systemctl daemon-reload && sudo systemctl enable --now kimina-lean-server-rs
```

To co-host multiple Lean/Mathlib versions on one machine with zero CPU interference, assign disjoint `LEAN_SERVER_CPU_LIST` slices in `/etc/kimina-lean/<name>.env` and launch templated units:

```bash
# Example /etc/kimina-lean/v4_28.env:
#   LEAN_SERVER_LEAN_VERSION=v4.28.1
#   LEAN_SERVER_PORT=8028
#   LEAN_SERVER_CPU_LIST=32-47,80-95
#   LEAN_SERVER_MIN_REPLS=0
sudo cp deploy/systemd/kimina-lean@.service /etc/systemd/system/
sudo systemctl enable --now kimina-lean@v4_28 kimina-lean@v4_34
```

Put Caddy or nginx in front (for example, `handle_path /v4.28/* { reverse_proxy 127.0.0.1:8028 }`) so clients connect over standard URLs.

### Tier 5: Hardened Two-Tier RL Checker (`rl-checker` branch)

If you are scoring untrusted model outputs for reinforcement learning rewards, switch to the [`rl-checker`](https://github.com/Shashi456/max-lean-server/tree/rl-checker) branch. It pairs fast `bubblewrap`-sandboxed Tier-1 elaboration with a 100%-stock upstream Lean C++ Tier-2 kernel replay checker (verifying theorem signatures, axiom allowlists, and `reduceBool`/`reduceNat` bans): **334.3 Mathlib RL proofs/s** on 16 Tier-1 + 8 Tier-2 cores (`19.2 ms` p50, `5.4 ms` Stock Tier-2), **28/28** live adversarial exploits blocked, and **256/256** Stock-vs-Turbo verdict parity.

---

## API Reference

| Endpoint | Purpose |
|---|---|
| `POST /api/check` | Kimina v2 batch verification: `snippets`, `timeout`, `debug`, `reuse`, `infotree`, plus optional `options`, `import_policy` (`"exact"` \| `"promote_mathlib"`), `bypass_cache`, `group_id`, `stop_on_first_pass`, `group_join`, `include_decls`, `target_name`, `allowed_axioms`, `max_heartbeats`, `expected_fingerprint` (or `If-Match` header → HTTP `409`), and `wall_timeout` (or `X-Request-Deadline-Ms`). |
| `POST /verify`, `POST /one_pass_verify_batch` | Kimina v1 compatibility: non-empty `codes` (`[{"custom_id", "proof"\|"code"}]`, returning HTTP `422` when empty or missing a string `proof`/`code`), `timeout`, `infotree_type`, `disable_cache`, plus the same optional controls. |
| `POST /api/groups/{group_id}/cancel` | Client-driven early cancellation of in-flight siblings for `group_id` after verifying a winner on the client side. |
| `GET /health`, `/health/live`, `/health/ready`, `/api/info` | Lifecycle readiness (`503` while starting/unhealthy/draining with `Retry-After: 5` during `SIGTERM` drain), cryptographic version pins (`pins.fingerprint`, `pins.repl.native_tactics_sha`, `pins.repl.patch_id`), probed REPL capabilities, and live pool capacity. |
| `GET /metrics` | Prometheus text exposition (send `Accept: text/plain` or `?format=prometheus`) or JSON telemetry (`?format=json`, default when `Accept` is JSON). |
| `GET /debug/workers`, `GET /debug/requests` | Live worker states and a 16,384-entry in-memory request trace ring (protected by `LEAN_SERVER_API_KEY` when configured). |

Every `/api/check` and `/verify` response includes `X-Leanpool-Fingerprint`, `X-Lean-Version`, `X-Cache-Status` (`HIT` / `COALESCE` / `MISS` / `BYPASS` / `MIXED`), and `Server-Timing`. Every result item carries a machine-readable `outcome_kind` (`valid | sorry | lean_error | lean_timeout | heartbeat_limit | queue_timeout | overloaded | worker_crash | protocol_error | cancelled | shutting_down`) and `retryable` boolean. Setting `"debug": true` on `/api/check` adds deterministic `heartbeats` and `cpu_ms` to each item's `diagnostics`, and setting `"include_decls": true` returns kernel-level `declarations` metadata (names, kinds, types, transitive axioms, and sorry/unsafe/partial flags) on supported REPL builds.

### Common API Examples

**Compact failure-goal extraction for agentic provers (`infotree="failure_goals"`):**

```bash
curl -s http://127.0.0.1:8000/api/check \
  -H 'content-type: application/json' \
  -d '{
    "snippets": [{
      "id": "step_1",
      "code": "import Mathlib\ntheorem bad (n : ℕ) : n + 1 = n := by\n  omega"
    }],
    "timeout": 30,
    "infotree": "failure_goals"
  }' | jq '.results[0].response | {messages, infotree}'
```

**Best-of-N early stopping with `group_id` & `stop_on_first_pass`:**

`stop_on_first_pass` defaults to `false` so unbiased `pass@k` estimators see all `k` outcomes. Set it to `true` (only clean, sorry-free, non-promoted, non-cheat proofs trigger cancellation) or cancel explicitly via `POST /api/groups/{group_id}/cancel`:

```bash
curl -s http://127.0.0.1:8000/api/check \
  -H 'content-type: application/json' \
  -d '{
    "snippets": [
      {"id": "cand_0", "code": "import Mathlib\ntheorem p (a b : ℕ) : a + b = b + a := by omega"},
      {"id": "cand_1", "code": "import Mathlib\ntheorem p (a b : ℕ) : a + b = b + a := by induction a <;> simp_all [Nat.add_assoc]"}
    ],
    "timeout": 30,
    "group_id": "problem-42",
    "stop_on_first_pass": true
  }' | jq '.results[] | {id, cancelled, cancelled_by, time}'
```

**Legacy Kimina v1 (`/verify`) with cache bypass:**

```bash
curl -s http://127.0.0.1:8000/verify \
  -H 'content-type: application/json' \
  -H 'X-Bypass-Cache: 1' \
  -d '{
    "codes": [{"custom_id": "v1_demo", "proof": "import Mathlib\nexample : (2 : ℕ) + 2 = 4 := by norm_num"}],
    "timeout": 60
  }' | jq .
```

**Prometheus & JSON telemetry:**

```bash
curl -s "http://127.0.0.1:8000/metrics?format=prometheus" | grep -E 'kimina_(tier1|snippet_latency|cache)'
curl -s "http://127.0.0.1:8000/metrics?format=json" | jq '{profile, pool_ready, latency: .pool.latency_ms, cache}'
```

> [!TIP]
> Real-world sweep throughput is bounded by client in-flight concurrency (`throughput = in_flight / latency`). Send all `k` candidates for a problem in one `snippets[]` batch or scale client concurrency up to `GET /health` → `capacity.workers.tier1.target`.

---

## Benchmarks & Verification

Host: AMD EPYC 9B45 (48C/96T Zen 5, 366 GiB RAM, Debian 13, Linux 6.12, Lean & Mathlib `v4.34.0-rc1`).
Suite: [`bench/run_bench.py`](bench/run_bench.py), `profile=standard`, `seed=42`, uncached (`X-Bypass-Cache: 1` + per-request theorem name nonces), `100.0%` ground-truth verdict match on every row. Full ledger in [`bench/results.jsonl`](bench/results.jsonl) and [`bench/results.csv`](bench/results.csv).

### Optimization Progression (Steps 0–14)

Step numbers below correspond directly to `bench/results.jsonl` and the 300-DPI progression charts.

| Step | Optimization | Mixed A+B @ c=48 (p/s) | Tier A fast (p/s) | Tier B heavy (p/s) | p50 (ms) | p95 (ms) | p99 (ms) | Peak conc. (p/s @ c) | Batch bs=96 (p/s) | PSS/worker (MiB) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | Unmodified Kimina (`fb2393d`) | 57.1 | 65.2 | 45.6 | 705.6 | 957.1 | 1,041.3 | 58.1 @ 48 | 11.0¹ | 577 |
| 1 | Direct `repl` exec, `LEAN_SYSROOT`, 1 thread/worker | 58.8 | 63.5 | 51.1 | 681.8 | 931.1 | 933.4 | 65.1 @ 48 | 22.0¹ | 581 |
| 2 | `uvloop` + `httptools` + `orjson`, zero-poll IPC | 47.8² | 36.8² | 119.9 | 36.2 | 317.9 | 2,520.5² | 211.6 @ 32 | 182.0¹ | 568 |
| 3 | Pinned pre-warmed pool, exact header router, CCD topology | 344.1 | 1,127.9 | 144.0 | 24.2 | 247.5 | 321.6 | 465.2 @ 96 | 320.3 | 501 |
| 4 | Patched REPL fast path (`--ndjson`, `ephemeral`, `--leak-env`) | 346.4 | 1,126.9 | 145.2 | 25.8 | 247.1 | 317.8 | 554.4 @ 96 | 266.1 | 473 |
| 5 | `THP=madvise` + `mimalloc` tuning, 88 workers, cgroup slice | 346.4 | 1,149.8 | 144.5 | 24.3 | 251.6 | 322.3 | 427.2 @ 128 | 274.5 | **462** |
| 6 | O(1) standby swap, fast lane, `rid` anti-spoof, closure routing | 346.1 | 1,168.3 | 143.8 | 23.6 | 257.8 | 321.9 | 420.0 @ 96 | 331.4 | 477 |
| 7 | L1 cache + singleflight³, telemetry, hardened `systemd` | 343.6 | 1,104.2 | 144.5 | 27.6 | 248.4 | 320.7 | 432.7 @ 96 | 332.5 | 474 |
| 8 | `failure_goals`, `cancel_fd` soft-cancel, `group_id`, elastic pool | 353.4 | 1,116.7 | 149.3 | 26.4 | 230.4 | 315.0 | 487.0 @ 96 | 370.8 | 473 |
| 9 | Native Zen 5 Mathlib tactics (`984`-mod `-O3 -march=znver5`) | 466.3 | 1,293.6 | 204.6 | 22.6 | 189.6 | 220.6 | 561.4 @ 96 | 426.2 | 474 |
| 10 | Codebase simplification (`-52.4%` prod / `-54.1%` total LoC) | 489.7 | 1,463.1 | 210.1 | 17.8 | 182.2 | 217.9 | 593.0 @ 96 | 428.7 | 471 |
| 11 | Sync REPL + `llvm-bolt` + 2 MiB HugeText + Bounded-LPT | 598.7 | 1,652.6 | 263.1 | 16.1 | 146.2 | 168.0 | 777.8 @ 96 | 591.7 | 469 |
| 12 | Lean C++ SIMD SwissTable `flat_hash` + `fast_rc` + Zen 5 | **621.9** | **1,684.4** | **275.0** | 16.0 | **137.2** | 162.6 | 896.6 @ 96 | **623.1** | 470 |
| 13 | Incremental `CommandParsedSnapshot` prefix cache + `sorryAx` scan | 578.4 | 1,544.3 | 256.9 | 19.7 | 145.9 | 166.6 | 817.6 @ 128 | 496.0 | 462 |
| 14 | **Native Rust orchestrator (`max-lean-server-rs`) + prefix router** | **616.6** | 1,669.1 | 272.7 | **14.5** | 137.5 | **162.2** | **902.2 @ 96** | 456.2 | **460** |

¹ Steps 0–2 peaked at `bs=48` (Step 0 achieved `9.8 p/s` at `bs=96`, vs `456.2–623.1 p/s` on Steps 11–14).
² Step 2 removed Kimina's 100 ms poll quantization, exposing queuing tails in stock Kimina's unpinned pool (fixed in Step 3).
³ On a strictly separate cached/deduplicated workload (`240` requests over `12` proofs), L1 cache + singleflight delivers **5,347–6,066 proofs/s** (bounded by the benchmark's Python HTTP client; the Rust server answers single cached hits in **`0.09 ms` / 90 µs** with `100%` hit rate and `0` accidental hits across `1,367` uncached requests).

### Incremental Prefix Reuse (`pass@32` & `miniCTX`)

Measured via [`bench/bench_prefix_pass32.py`](bench/bench_prefix_pass32.py) ([Rust ledger](bench/prefix_bench_step14_rust.json), [Python ledger](bench/prefix_bench_step13_snapshot.json)):

| Mode | Shared Prefix (p/s) | Control (p/s) | Wall Speedup | Agg. REPL Elapsed Speedup | Shared p50 (ms) | Control p50 (ms) | Match % |
|---|---:|---:|---:|---:|---:|---:|---:|
| `pass@32` Batch (`8×32`) | **159.3** (Python: **202.6**) | 47.0 | **3.39×** (4.15×) | **5.40×** (6.50×) | 467.7 | 1,555.9 | 100.0% |
| `pass@32` Concurrent | **166.9** | 117.4 | **1.42×** | **1.70×** | **47.8** | 311.3 | 100.0% |
| `miniCTX` 3-Depth Tree | **35.8** | 15.3 | **2.35×** | **3.34×** | **35.9** | 514.1 | 100.0% |

Isolation canary: **PASS** (poisoned sibling leaves cannot leak across shared prefix snapshots).

### Failure-Goal Extraction & Native Tactics Micro-Benchmarks

**`infotree="failure_goals"` A/B** ([`bench/step8_infotree_ab.json`](bench/step8_infotree_ab.json), `c=16`, uncached):

| Workload | `infotree="original"` | `infotree="failure_goals"` | Gain |
|---|---:|---:|---:|
| Passing proofs (`24`) | `63.4 p/s` · `51.6 ms` p50 · `7,780 B` mean | **`94.9 p/s` · `41.7 ms` p50 · `118 B` mean** | **`1.50×` throughput · `66.2×` smaller** |
| Failing multi-step (`16`) | `96.5 p/s` · `42.5 ms` p50 · `5,130 B` mean | **`108.2 p/s` · `36.9 ms` p50 · `1,026 B` mean** | **`1.12×` throughput · `5.0×` smaller · `16/16` `goalsBefore`** |

**Native-Compiled Mathlib Tactics A/B** ([`bench/step9_native_ab_result.json`](bench/step9_native_ab_result.json), isolated single core, `110` proofs):
- **Overall**: Mean `28.19 → 23.46 ms` (**`1.20×`**) · p50 `17.25 → 14.18 ms` (**`1.22×`**) · `import Mathlib` `2,293 → 2,188 ms` (**`-105 ms`**) · `Private_Dirty` `439.1 → 431.0 MiB` (**`-8.1 MiB/worker`**).
- **Per-tactic p50 speedup (11/11 faster)**: `aesop` **`2.47×`**, `norm_num` **`1.37×`**, `linarith` **`1.34×`**, `abel` **`1.28×`**, `simp` **`1.26×`**, `gcongr` **`1.24×`**, `omega` **`1.23×`**, `positivity` **`1.22×`**, `nlinarith` **`1.21×`**, `field_simp` **`1.14×`**, `ring` **`1.10×`**.

### Progression Charts (300 DPI)

![Throughput Progression](assets/graphs/01_throughput_progression.png)
![Latency Progression](assets/graphs/02_latency_progression.png)
![Memory Efficiency](assets/graphs/03_memory_efficiency.png)
![Concurrency Scaling](assets/graphs/04_concurrency_scaling.png)
![Dashboard Summary](assets/graphs/05_dashboard_summary.png)
![Prefix Reuse Speedup](assets/graphs/06_prefix_pass32_speedup.png)

### Soundness, Resilience & Differential Kernel Parity

| Check / Stress Scenario | Unmodified Kimina | `max-lean-server` |
|---|---:|---:|
| First call on `import Mathlib` + `import Aesop` (`pass@32` / agents) | 2,527 ms⁴ | **7.5 ms (`337×`)** |
| Mixed adversarial stress (120 requests @ `c=32`) | 4.8 req/s | **635.1 req/s (`132×`)** |
| Fast proofs while `maxHeartbeats 0` infinite loops run | 6,272 ms | **p50 19 ms / p95 20 ms (`315×` tail)** |
| Mixed-header Tier C (strict exact narrow `Mathlib.*` imports) | 3.6 p/s⁴ | **19.7–37.9 p/s** (`p50 52.9 ms`, exact) |
| Core soundness, isolation, cancel & workflow suite (`verify/verify_suite.py`) | 52/58 | **72/72** |
| Cold `lake env lean` differential conformance (`verify/differential_conformance.py`) | — | **72/72 (100.0%)** |
| Adversarial invariants & wire-parity torture suite (`verify/verify_turbo_invariants.py`) | — | **32/32** |
| Live 380-case differential kernel parity prover (`verify/prove_kernel_parity.py`) | — | **0 / 380 False Accepts (`0.00%`)** (`379/380` exact + 1 strictly sounder `#guard_msgs` `sorryAx` catch) |
| Lean C++ SwissTable lockstep equivalence (`ASan` + `UBSan`) | — | **3,427,080 ops** (`0` mismatches, `0` leaks) |
| Independent benchmark & chart audit (`verify/audit_benchmark.py`) | — | **109/109** (`0` warnings) |
| Two-tier RL exploit suite (`rl-checker` branch, `bwrap=ON`) | — | **28/28 exploits blocked** + **256/256 Stock-vs-Turbo parity** |

⁴ Measured under strict exact-import routing (unmodified Kimina silently rewrote narrow imports).

### Reproduce Tests & Benchmarks Locally

```bash
# Unit & ASGI tests (no Mathlib build required)
.venv/bin/pytest

# Live verification suites against a running server on 127.0.0.1:8000
python3 verify/verify_suite.py --base-url http://127.0.0.1:8000
python3 verify/verify_turbo_invariants.py --base-url http://127.0.0.1:8000
python3 verify/prove_kernel_parity.py --server-url http://127.0.0.1:8000 --project-dir ./mathlib4 --lake-bin "$(command -v lake)"

# Run the standard benchmark suite locally (without modifying the committed ledger)
python3 bench/run_bench.py --url http://127.0.0.1:8000 --profile standard --include-cached --no-ledger-write
```

---

## Configuration

Copy [`.env.example`](.env.example) to `.env` to configure either the Python or Rust server. See **[`FLAGS.md`](FLAGS.md)** for the full operator reference organized by task.

| Flag | Default | Purpose |
|---|---|---|
| `LEAN_SERVER_PROFILE` | `throughput` | `repro` pins workers to physical cores only (`SMT=off`) and disables native tactic `.so`, HugeText, and prefix caching for load-invariant paper timing. |
| `LEAN_SERVER_MIN_REPLS` / `LEAN_SERVER_IDLE_TTL_S` | `max` / `300` | Bounded elastic `[min, max]` pool scaling with drain-time scale-up guard and idle worker reaper. |
| `LEAN_SERVER_DRAIN_TIMEOUT_S` | `90` | Graceful `SIGTERM` drain window (flips `/health/ready` to `503` + `Retry-After: 5`, finishes in-flight batches, awaits cleanup tasks, flushes telemetry). |
| `LEAN_SERVER_NATIVE_TACTICS` / `LEAN_SERVER_PRECOMPILED_SO` | `auto` / `""` | Controls native compiled Mathlib tactics `.so` (`auto` discovers `./native_tactics/libmathlib_tactics_*.so`; `0` disables; auto-disabled in `repro`). |
| `LEAN_SERVER_HUGETEXT_DIR` | `/opt/leanhuge` | Content-addressed 2 MiB HugeText BOLT staging root (`/opt/leanhuge/<b2b16>/<fname>`, fail-closed dual-digest `<src_b2b> <bin_b2b>` sidecars); fails soft if absent (`0` disables). |
| `LEAN_SERVER_PREFIX_CACHE` / `LEAN_SERVER_PREFIX_BATCH_K` | `1` / `4` | Toggle `CommandParsedSnapshot` incremental prefix reuse and sticky batch cohort width. |
| `LEAN_SERVER_COOP_CANCEL` / `LEAN_SERVER_CANCEL_GRACE_MS` | `1` / `200` | Best-effort `LEAN_REPL_CANCEL_FD` recovery for pure timeouts/group-cancels (meta/IO and dirty workers hard-kill via PGID `SIGKILL`). |
| `LEAN_SERVER_DEFAULT_OPTIONS` | `""` | Set `from-lakefile` to enforce project `leanOptions` (e.g. `autoImplicit=false`) with zero line shift. |
| `LEAN_SERVER_HEADER_ALIAS` | `mathlib-first-closure` | Set `exact` or `off` to disable `Mathlib`-first transitive closure aliasing. |
| `LEAN_SERVER_CACHE_ENABLED` / `LEAN_SERVER_SINGLEFLIGHT` | `1` / `1` | Independently toggle L1 result caching and in-flight request coalescing (`X-Bypass-Cache: 1` per request). |
| `LEAN_SERVER_API_KEY` | unset | Constant-time Bearer token auth (**required** whenever exposing off `127.0.0.1`). |
| `LEAN_SERVER_USE_BWRAP` | `0` | Set `1` (or `LEAN_SERVER_SANDBOX_MODE=bwrap`) to wrap every worker subprocess in a `bubblewrap` network/filesystem sandbox (supported by both Python and Rust). |

---

## Security, Liveness & Portability

- **Loopback by default**: Both the Python and Rust servers (as well as `.env.example`) bind strictly to `127.0.0.1:8000` by default. Always set `LEAN_SERVER_API_KEY` and terminate TLS (SSH tunnel, Tailscale, Caddy/nginx) before exposing over any network.
- **Untrusted metaprogramming warning**: Lean 4 elaboration executes arbitrary compile-time metaprograms (`#eval`, `run_elab`, `IO.FS`). Never expose an unauthenticated instance, and enable `bubblewrap` sandboxing (`LEAN_SERVER_USE_BWRAP=1`) and/or the hardened `systemd` units (`NoNewPrivileges`, `IPAddressDeny=any`, `ReadOnlyPaths`) on shared hosts.
- **Adversarial RL reward scoring**: Do not rely on a single-tier REPL server alone for adversarial RL rewards. Use the [`rl-checker`](https://github.com/Shashi456/max-lean-server/tree/rl-checker) branch (which replays accepted proof terms through a 100%-stock upstream Lean C++ kernel inside `bwrap`) or pair with an out-of-process verifier such as `LeanstralSafeVerify` / `Comparator`.
- **Protocol & liveness hardening**: Per-request cryptographic `rid` nonces defeat direct-FD `/dev/stdout` frame spoofing; security-sensitive options (`debug.*`, `warn.sorry`, `linter.sorry`, `interpreter.*`) are rejected with HTTP `422`; tainted or non-quiescent workers are killed by process group and swapped for hot standbys in `<0.05 ms` without interrupting sibling traffic.
- **Lean-version portable (`v4.15`–`v4.35+`)**: Every patched REPL capability (`--ndjson`, `ephemeral`, `--leak-env`, `rid`, `heartbeats`, `failure_goals`, `cancel_fd`, `load_dynlib`, `prefix_cache`, `sync_elab`) is behaviorally probed at startup and degrades cleanly to unmodified `leanprover-community/repl`.

---

## Repository Layout

```text
server/          Python FastAPI/uvloop server, exact header parser, Bounded-LPT pool, cache, telemetry
rust_server/     Drop-in native Rust (axum/tokio) orchestrator (max-lean-server-rs)
lean_cpp_opt/    Opt-in Lean C++ SIMD SwissTable (flat_hash) + FastRC runtime overlay & ASan proofs
client/          Bundled kimina_client sync/async Python client and wire models
repl_patches/    Portable REPL fast-path patch (sync elab, prefix snapshot, sorryAx scan, ndjson, cancel_fd, load_dynlib)
scripts/         setup.sh, setup_os.sh, restart_server.sh, build_native_mathlib_tactics.py, build_bolt_repl.sh
deploy/systemd/  Hardened systemd units (kimina-lean.slice, kimina-lean-server.service, kimina-lean-server-rs.service, kimina-lean@.service)
tests/           Unit and ASGI end-to-end tests
bench/           Benchmark suite, pass@32/miniCTX prefix benchmark, experiment ledger, 300-DPI plotting scripts
verify/          Soundness suite, turbo invariants, 380-case differential kernel parity prover, benchmark auditor
assets/graphs/   300-DPI progression & prefix-reuse benchmark charts
FLAGS.md         Task-oriented configuration & flag reference
.env.example     Ready-to-copy environment template
```

---

## License & Acknowledgements

- **Server & tooling**: MIT License ([`LICENSE`](LICENSE), [`NOTICE`](NOTICE)), starting from [Kimina Lean Server](https://github.com/project-numina/kimina-lean-server) (Project Numina, MIT).
- **REPL patches**: Apache-2.0, extending [leanprover-community/repl](https://github.com/leanprover-community/repl) (Scott Morrison & contributors).
- **Verification & security design inspiration**: [Mistral AI LeanstralSafeVerify](https://github.com/mistralai/LeanstralSafeVerify) (Apache-2.0), [SafeVerify](https://github.com/GasStationManager/SafeVerify), and [Comparator](https://github.com/leanprover/comparator).
