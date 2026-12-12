# Configuration & Flag Reference (`FLAGS.md`)

`max-lean-server` loads configuration from environment variables and (by default) a `.env` file in the working directory. Both the Python server (`server/`) and the drop-in Rust orchestrator (`rust_server/`) read the same `LEAN_SERVER_*` configuration surface; where a flag is specific to one runtime or has a minor default difference, it is explicitly noted.

---

## Built-In Defaults (Always Active)

These architectural wins require no configuration and carry zero semantic tradeoffs:

- **Event-driven I/O & zero-copy JSON**: `uvloop` + `httptools` + `orjson.Fragment` byte splicing (Python) or `tokio`/`axum` + zero-copy raw JSON splicing (Rust), eliminating 100 ms poll loops and `/proc` polling storms.
- **Compiler-exact 3-way header parser**: Separates `CACHED_HEADER`, `EMPTY_HEADER`, and `WHOLE_FILE_FRESH` inputs with newline/column alignment so `messages`, `sorries`, and `infotree` source positions remain exact.
- **Topology-pinned worker pools**: Dedicated Tier-1 (`import Mathlib`), Standby, Tier-2a (`Init`), and Tier-2b (exact-header LRU) pools pinned off `CPU 0` across all worker threads, keeping the HTTP orchestrator interference-free.
- **Auto-probed REPL capabilities**: Startup probes `--ndjson`, `ephemeral`, `--leak-env`, cryptographic `rid` anti-spoofing, `heartbeats`, native `failure_goals`, `cancel_fd`, `load_dynlib`, synchronous elaboration, `CommandParsedSnapshot` prefix caching, and `sorryAx` scanning, degrading cleanly to stock `repl` when unpatched.
- **Bounded-LPT scheduling & resilience**: 4-band Bounded-LPT batch dispatch with sibling-core awareness, `<0.05 ms` O(1) standby swap, process-group `SIGKILL` on rogue workers, per-snippet batch fault isolation, and `mimalloc` arena tuning.
- **Observability & provenance pins**: Cryptographic `pins.fingerprint` on `/health`, `/api/info`, and response headers (`X-Leanpool-Fingerprint`, `X-Lean-Version`, `X-Cache-Status`, `Server-Timing`), Prometheus `/metrics`, and a 16,384-entry `/debug/requests` trace ring.

---

## 1. Performance, Profiles & Worker Pool Sizing

| Flag | Default | Description & Operator Guidance |
|---|---|---|
| `LEAN_SERVER_PROFILE` | `throughput` | **`throughput`**: Stripes workers across physical L3/CCD cores first, then spills over to SMT siblings for peak aggregate throughput, with native tactics, HugeText, and prefix caching enabled when available.<br>**`repro`** (aliases: `reproducible`, `physical`): Restricts all workers to physical cores only (`SMT=off`) and disables native tactic `.so`, HugeText staging, and prefix caching so timeout-bounded evaluations have load-invariant wall-clock timing. Reflected in `/health` (`profile`, `pins.fingerprint`) and `/metrics` (`kimina_profile_repro`). |
| `LEAN_SERVER_CPU_LIST` | `""` (auto) | Explicit CPU list/ranges (e.g. `0-23,48-71`) restricting both orchestrator and workers before topology discovery. Use for interference-free multi-toolchain co-hosting on a single host. |
| `LEAN_SERVER_MAX_REPLS` | Auto (`cpu_count - 1`) | Upper cap on total concurrent REPL workers. Override on shared hosts or smaller VMs (e.g. `16` or `32`). |
| `LEAN_SERVER_TIER1_MAX` | Auto (`88` throughput / `47` repro on 48C/96T) | Maximum warm `import Mathlib` Tier-1 workers. |
| `LEAN_SERVER_MIN_REPLS` *(alias: `LEAN_SERVER_TIER1_MIN`)* | `LEAN_SERVER_TIER1_MAX` (fixed) | Minimum warm Tier-1 worker floor (`0 <= min <= max`). Default keeps a fixed pool with zero ramp lag. When `min > 0`, `/health/ready` requires Mathlib Tier-1 availability (Init alone is insufficient). Set `< max` (e.g. `32` for single-toolchain elastic bursts, or `0` for an on-demand idle pool that scales to zero) to enable elastic scaling with drain-time scale-up guard and idle reaping. |
| `LEAN_SERVER_IDLE_TTL_S` | `300` | Idle seconds before the elastic reaper retires surplus burst workers (`rank >= min`, retiring SMT/highest ranks first). |
| `LEAN_SERVER_SCALE_COOLDOWN_S` | `45` | Post-scale-up cooldown (seconds) preventing scale-up/scale-down thrashing. |
| `LEAN_SERVER_SATURATION_WINDOW_S` | `2.0` | Waiter-age threshold (seconds) triggering closed-loop elastic scale-up under sustained queue saturation. |
| `LEAN_SERVER_STANDBY_COUNT` | Auto (`4` throughput / `2` repro; `0` if `MIN_REPLS=0`) | Pre-warmed spare `import Mathlib` workers held ready for `<0.05 ms` O(1) crash/timeout swap and emergency fast-lane burst borrowing (~460 MiB PSS each). |
| `LEAN_SERVER_TIER2A_MAX` / `LEAN_SERVER_TIER2B_MAX` | Auto | Pool caps for empty-header (`Init`) workers and exact-header LRU workers. |
| `LEAN_SERVER_FAST_LANE_RESERVE` | Auto | Workers reserved for short/fast proofs so long proofs cannot cause head-of-line blocking. |
| `LEAN_SERVER_IMPORT_CONCURRENCY` *(Rust alias: `LEAN_SERVER_PREWARM_CONCURRENCY`)* | Auto | Max concurrent worker spawns/imports during startup prewarm. |
| `LEAN_SERVER_RUNTIME_IMPORT_CONCURRENCY` | Auto (`min(8, max(2, phys // 6))`) | Max concurrent steady-state elastic scale-up imports so spawning never starves active proof cores. |
| `LEAN_SERVER_INIT_REPLS` | `{}` | Optional JSON map overriding startup prewarm counts (e.g. `'{"import Mathlib": 8}'` for quick local dev or shadow instances). |
| `LEAN_SERVER_MAX_WAIT` | `60` (s) | Floor queue wait budget (`effective_wait = max(LEAN_SERVER_MAX_WAIT, request.timeout)`), tracked separately from Lean elaboration timeout via `exec_started`. |
| `LEAN_SERVER_DRAIN_TIMEOUT_S` | `90` (s) | Graceful `SIGTERM` drain budget: immediately flips `/health/ready` to `503` (`Retry-After: 5`), rejects new admissions with `503`, drains in-flight requests (Uvicorn `timeout_graceful_shutdown = drain + 5s`, systemd `TimeoutStopSec=120`), awaits worker cleanup tasks, and flushes telemetry before exit. |
| `LEAN_SERVER_RUNTIME` | `python` | Runtime selector (`python` \| `rust`) honored by `scripts/restart_server.sh`. |
| `LEAN_SERVER_MAX_REPL_USES` | `-1` (unlimited) | Recycle a worker after this many requests (`-1` disables count-based recycling). |
| `LEAN_SERVER_MAX_REPL_MEM` | `12G` | Hard per-worker descendant RSS limit (`<N>M` or `<N>G`, enforced across the full worker process tree including `bwrap` children). |
| `LEAN_SERVER_ANON_RSS_MAX_MB` | `2048` | Per-worker private anonymous heap (`RssAnon`, MiB) high-watermark triggering zero-downtime background standby swap after memory-heavy tactics (e.g. `exact?`). Default mimalloc purge is `MIMALLOC_PURGE_DELAY=5000` (`MIMALLOC_PURGE_DECOMMITS=1`) to bound 24/7 RSS drift. |
| `LEAN_SERVER_MAX_QUEUE_DEPTH` / `LEAN_SERVER_MAX_QUEUE_BYTES` | `4096` / `67108864` (64 MiB) | Admission backpressure ceilings; requests exceeding either receive `HTTP 429` with `Retry-After: 1`. *(Rust also accepts `LEAN_SERVER_MAX_QUEUED_SNIPPETS` / `LEAN_SERVER_MAX_QUEUED_BYTES`.)* |
| `LEAN_NUM_THREADS` | `1` | Lean worker thread count. Keep at `1` to avoid thread oversubscription across pinned worker pools. |

### Native Acceleration (Compiled Tactics & HugeText)

| Flag | Default | Description & Operator Guidance |
|---|---|---|
| `LEAN_SERVER_NATIVE_TACTICS` | `auto` | Unified native tactic toggle across Python and Rust: `auto` auto-discovers verified `libmathlib_tactics_*.so` inside `LEAN_SERVER_PRECOMPILED_SO_DIR` (default `native_tactics`) unless `LEAN_SERVER_PRECOMPILED_SO` is explicit; `1` enables; `0` disables even if `.so` exists. Always disabled under `LEAN_SERVER_PROFILE=repro`. |
| `LEAN_SERVER_PRECOMPILED_SO` | `""` (auto) | Explicit path to `libmathlib_tactics_<fp>.so` built via `scripts/build_native_mathlib_tactics.py` (`RTLD_NOW`-verified; `.meta.json` pins `lean_githash`, `mathlib_rev`, and `sha256`). Loaded via `--load-dynlib`, automatically disabled in `repro`, fail-soft if missing, and attested in `/health` (`pins.repl.native_tactics_sha`). |
| `LEAN_SERVER_PRECOMPILED_SO_DIR` | `native_tactics` | Directory scanned automatically when `LEAN_SERVER_NATIVE_TACTICS=auto` and `LEAN_SERVER_PRECOMPILED_SO` is unset. |
| `LEAN_SERVER_HUGETEXT_DIR` | `/opt/leanhuge` | Content-addressed staging root for 2 MiB HugeText tmpfs-staged BOLT binaries (`/opt/leanhuge/<b2b16>/<fname>` for multi-toolchain isolation, plus read-only compatibility with flat sidecar-attested binaries). Sidecar checks are fail-closed (`<src_b2b> <bin_b2b>`). Fails soft when absent; set `0` or `off` to disable. |
| `LEAN_SERVER_HUGETEXT_REPL` | `""` | Explicit path to a HugeText-staged `repl` executable (overrides directory lookup; if a `.src_b2b` sidecar exists beside it, it is verified fail-closed). |
| `LEAN_SERVER_HUGETEXT_AUTO_STAGE` | `1` | When `1` and `LEAN_SERVER_HUGETEXT_DIR` is a writable `tmpfs`, automatically stages verified copies into `/opt/leanhuge/<b2b16>/<fname>`. |

---

## 2. Caching & In-Flight Request Coalescing (Singleflight)

| Flag / Request Control | Default | Description & Operator Guidance |
|---|---|---|
| `LEAN_SERVER_CACHE_ENABLED` | `1` | Toggles the single-lock L1 BLAKE2b-128 content cache (keyed on workspace fingerprint, header, raw header hash when non-canonical, aligned body, `infotree`, `options`, `import_policy`, `include_decls`, `max_heartbeats`, and semantics version). Every cached entry stores `exec_s` and rejects L1 hits where `exec_s > req.timeout` with typed `outcome_kind="lean_timeout"`. Commands with evaluation/IO/meta effects (`#eval`, `run_meta`, `run_tac`, `Task.spawn`, `elab`, `IO.*`, etc.) and header-error/whole-file fallbacks are automatically excluded. Set `0` to force fresh Lean elaboration while optionally keeping singleflight active. |
| `LEAN_SERVER_SINGLEFLIGHT` | `1` | Independently toggles concurrent in-flight request coalescing (64-shard `DashMap` in Rust; refcounted `InflightFlight` with `exec_started` queue-vs-exec split in Python). Combining `CACHE_ENABLED=0` with `SINGLEFLIGHT=1` coalesces identical concurrent bursts without retaining completed entries in RAM. |
| `LEAN_SERVER_CACHE_MAX_MB` / `LEAN_SERVER_CACHE_MAX_ENTRIES` | `256` MiB / `65536` | Upper RAM and entry bounds for the L1 UTF-8 JSON cache (a `2 MiB` per-entry ceiling prevents oversized `infotree="full"` responses from evicting normal proofs). |
| `LEAN_SERVER_HARD_MAX_TIMEOUT` | `300` s | Execution ceiling used for shared singleflight leaders (`max(req.timeout, HARD_MAX_TIMEOUT)`) so an impatient caller with a short timeout cannot abort a shared proof needed by patient waiters, while each caller enforces its own `req.timeout` against actual `exec_s`. Bypassed/non-singleflight calls honor the caller's exact `timeout`. |
| `X-Bypass-Cache: 1` / `Cache-Control: no-cache` / JSON `"bypass_cache": true` | `false` | Per-request bypass supported on `/api/check` and `/verify` that skips **both** L1 cache and singleflight (`X-Cache-Status: BYPASS`). |

---

## 3. Prefix Reuse, Batching, Cancellation & Goal Extraction

| Flag / Request Control | Default | Description & Operator Guidance |
|---|---|---|
| `LEAN_SERVER_PREFIX_CACHE` | `1` (`0` in `repro`) | Enables Lean-side `CommandParsedSnapshot` incremental prefix caching across proofs sharing a common preamble (`pass@k`, `miniCTX`). |
| `LEAN_SERVER_PREFIX_AFFINITY` | `auto` (Python) / `0` (Rust) | Enables 2-level prefix-sticky worker routing (`auto` activates automatically whenever the REPL reports `prefix_cache=true`; Rust also activates prefix routing whenever `LEAN_SERVER_PREFIX_CACHE=1` and the REPL supports it). |
| `LEAN_SERVER_PREFIX_BATCH_K` | `4` | Maximum concurrent workers assigned per shared-prefix cohort within a batch, balancing prefix-cache hit rate against multi-core parallelism. |
| `LEAN_REPL_PREFIX_CACHE_DOCS` / `LEAN_REPL_PREFIX_CACHE_RSS_MB` | REPL defaults | Passed through to patched `repl` workers to tune in-worker prefix LRU capacity and RSS ceiling (`0` disables in-worker prefix caching). |
| `LEAN_SERVER_COOP_CANCEL` / `LEAN_SERVER_CANCEL_GRACE_MS` | `1` / `200` ms | Best-effort `LEAN_REPL_CANCEL_FD` cooperative cancellation for pure timed-out or group-cancelled proofs (verified by `/proc` descendant-tree thread quiescence + barrier ping). Meta/IO/eval snippets (`#eval`, `run_elab`, `run_meta`, `run_tac`, `Task.spawn`, `IO.FS`, etc.) and non-quiescent workers escalate immediately to PGID `SIGKILL` + standby swap. |
| `LEAN_SERVER_GROUP_TTL_S` | `15` s | Retention window for completed `group_id` winners across multi-wave streaming requests using `"group_join": true`. |
| `LEAN_SERVER_FAILURE_GOALS_MAX_BYTES` | `65536` (64 KiB) | UTF-8 byte budget for `infotree="failure_goals"` payloads (`"truncated": true` is set if clipped). |
| `LEAN_SERVER_STOCK_FG_TWO_STEP` | `0` *(Python)* | Only applies to unpatched stock `repl`: `0` uses single-pass `"original"` + Python projection (with overrun rescue); `1` runs an initial pass without `infotree` and re-runs only failing snippets. |
| JSON `"infotree"` / `"infotree_type"` | `null` | Accepted values: `"failure_goals"`, `"original"`, `"tactics"`, `"substantive"`, `"full"`. `"failure_goals"` returns `[]` on passing proofs and up to 3 tightest-span failing tactic `goalsBefore` nodes on errors. |
| JSON `"include_decls"`, `"target_name"`, `"allowed_axioms"`, `"max_heartbeats"` | `false` / `null` / `null` / `null` | Opt-in structured Lean kernel declaration metadata (`declarations: [{name, kind, levelParams, typePp, axioms, hasSorryInType, hasSorryInValue, isUnsafe, isPartial, isAux, pos, endPos}]`), per-request heartbeat ceiling, and kernel-backed winner validation for `stop_on_first_pass` (rejecting bare `def`/`structure`, sorries, unsafe/partial decls, and unauthorized axioms). |
| JSON `"expected_fingerprint"` / Header `If-Match` | `null` | Pins the expected server `pins.fingerprint`; mismatches fail fast with HTTP `409 Conflict` before admitting snippets. |
| JSON `"wall_timeout"` / Header `X-Request-Deadline-Ms` | `null` | End-to-end request wall-clock deadline enforced across queue wait, prefix-cohort wait, and Lean execution (queue expiry yields `outcome_kind="queue_timeout", retryable=true`). |
| JSON `"group_id"`, `"stop_on_first_pass"`, `"group_join"` | `null` / `false` / `false` | Tenant-scoped (`Authorization` + `X-Tenant-Id`) Best-of-N early sibling cancellation (plus `POST /api/groups/{group_id}/cancel`). Default `stop_on_first_pass=false` preserves unbiased `pass@k` scoring. When `true`, winners are verified via native REPL `declarations` when available (or tightened `theorem`/`lemma`/`example` anti-cheat fallback). |
| Response `"outcome_kind"` & `"retryable"` | Always set | Machine-readable per-item taxonomy on every `/api/check` and `/verify` result: `valid \| sorry \| lean_error \| lean_timeout \| heartbeat_limit \| queue_timeout \| overloaded \| worker_crash \| protocol_error \| cancelled \| shutting_down` plus `retryable: bool`. |

---

## 4. Header Routing & Lean Compilation Options

| Flag / Request Control | Default | Description & Operator Guidance |
|---|---|---|
| `LEAN_SERVER_HEADER_ALIAS` | `mathlib-first-closure` | Routes `import Mathlib` followed by any subset of Mathlib's kernel-verified `env.header.moduleNames` closure (e.g. `import Mathlib\nimport Aesop`) onto the warm Tier-1 pool while preserving DFS import order and auto-bypassing `#min_imports`. Set `exact`, `off`, `0`, `false`, or `no` to disable aliasing completely (reflected in `pins.fingerprint`). |
| `LEAN_SERVER_DEFAULT_OPTIONS` | `""` | Workspace-wide default `set_option` map. Set `from-lakefile` on project workspaces whose `lakefile` defines `leanOptions` (e.g. `autoImplicit=false`, `pp.unicode.fun=true`; comments ignored) so server checks match `lake build` with zero line shift. Also accepts a strict JSON object such as `'{"autoImplicit":false}'` (invalid configs fail fast at startup). |
| `LEAN_SERVER_WARM_HEADERS` | `""` *(Python)* | Semicolon-separated extra project headers pre-warmed into Tier-2b at startup (e.g. `"import MyProject.Defs;import MyProject.Eval"`). |
| `LEAN_SERVER_WARMUP_ENV0` | `1` *(Python)* | Runs a one-shot ephemeral tactic hydration probe (`ring`, `linarith`, `omega`, `norm_num`, `simp`, `aesop`, etc.) on fresh Tier-1 workers so lazy Mathlib caches are warm before live traffic arrives. |
| `LEAN_SERVER_TIER1_CLOSURE_MODULES` | `""` *(Python)* | Optional comma-separated allowlist filter restricting the kernel-verified Tier-1 Mathlib closure set (never adds unverified modules). |
| JSON `"import_policy"` | `"exact"` | Per-request opt-in on `/api/check` and `/verify`. `"exact"` evaluates narrow imports (e.g. `import Mathlib.Data.Real.Basic`) in exact Tier-2b environments. `"promote_mathlib"` promotes subsets of `closure(Mathlib)` onto warm Tier-1 workers and tags responses with `"header_promoted": true`. |
| JSON `"options"` | `null` | Per-request validated `set_option` overrides merged atop `LEAN_SERVER_DEFAULT_OPTIONS` (included in cache keys; zero line shift on multi-line headers). Security-sensitive options (`debug`, `debug.*`, `warn.sorry`, `linter.sorry`, `interpreter`, `interpreter.*`) are rejected with `HTTP 422`. |

---

## 5. Network, Security, Sandboxing & Telemetry

| Flag | Default | Description & Operator Guidance |
|---|---|---|
| `LEAN_SERVER_HOST` / `LEAN_SERVER_PORT` | `127.0.0.1` / `8000` | Bind address for both Python and Rust servers (loopback by default). Always set `LEAN_SERVER_API_KEY` and terminate TLS before exposing off localhost. |
| `LEAN_SERVER_API_KEY` | Unset | Constant-time `Authorization: Bearer <key>` auth enforced on `/api/check`, `/verify`, `/one_pass_verify_batch`, `/api/groups/{group_id}/cancel`, and `/debug/*`. **Required whenever exposing off loopback.** |
| `LEAN_SERVER_USE_BWRAP` *(Rust also accepts `LEAN_SERVER_SANDBOX_MODE`)* | `0` (`off`) | Wraps every worker subprocess in `bubblewrap` (`--unshare-net --unshare-pid --die-with-parent --new-session --cap-drop ALL --size 268435456 --tmpfs /tmp`, read-only toolchain/project mounts), while preserving `cancel_fd` and walking descendant PIDs for RSS/CPU/quiescence. Set `LEAN_SERVER_USE_BWRAP=1` on either Python or Rust (plus optional colon-separated `LEAN_SERVER_SANDBOX_EXTRA_RO`). |
| `LEAN_SERVER_USE_RESULT_FD` | `0` (`off`) | Set `1` to isolate REPL protocol JSON frames onto a dedicated inherited pipe (`LEAN_REPL_RESULT_FD`) separate from user stdout (when supported by the REPL binary). |
| `LEAN_SERVER_TELEMETRY_LOG` *(Rust alias: `LEAN_SERVER_TELEMETRY_JSONL_PATH`)* / `LEAN_SERVER_TELEMETRY_MAX_MB` | `""` (off) / `256` MiB | Path and size-rotation cap for the non-blocking background JSONL request trace writer (flushed on graceful drain; complements the always-on 16,384-entry `/debug/requests` memory ring). |
| `LEAN_SERVER_LOG_LEVEL` / `LEAN_SERVER_ENVIRONMENT` | `INFO` / `prod` *(Python)* | Logging verbosity (`DEBUG`, `INFO`, `WARNING`, `ERROR`) and Python environment tag (`dev` / `prod`). |
| `LEAN_SERVER_PROJECT_DIR` / `LEAN_SERVER_REPL_PATH` | `./mathlib4` / `./repl/.lake/build/bin/repl` | Explicit paths to the Lean project workspace and `repl` binary. |
| `LEAN_SERVER_LEAN_VERSION` | `v4.34.0-rc1` | Toolchain version used by `scripts/setup.sh` and as fallback when `lean-toolchain` is absent. |
| `LEAN_SERVER_ALLOW_LEGACY_REPL` | `0` *(Rust)* | Set `1` to allow `max-lean-server-rs` to start against an unpatched stock `repl` lacking `--ndjson`, `rid`, and `ephemeral` support (Python degrades automatically). |

---

## Common Configuration Recipes

### Peak Throughput (Single-Toolchain Server)

```dotenv
LEAN_SERVER_HOST=127.0.0.1
LEAN_SERVER_PORT=8000
LEAN_SERVER_PROFILE=throughput
LEAN_SERVER_PRECOMPILED_SO=./native_tactics/libmathlib_tactics_<fp>.so
LEAN_SERVER_HUGETEXT_DIR=/opt/leanhuge
LEAN_SERVER_PREFIX_CACHE=1
LEAN_SERVER_PREFIX_BATCH_K=4
```

### Reproducible, Load-Invariant Paper Evaluation

```dotenv
LEAN_SERVER_HOST=127.0.0.1
LEAN_SERVER_PORT=8000
LEAN_SERVER_PROFILE=repro          # physical cores only (SMT=off); auto-disables native tactics, HugeText & prefix cache
LEAN_SERVER_CACHE_ENABLED=0
LEAN_SERVER_SINGLEFLIGHT=0
```

### Multi-Toolchain Co-Hosting (Secondary Instance)

```dotenv
LEAN_SERVER_LEAN_VERSION=v4.28.1
LEAN_SERVER_PORT=8028
LEAN_SERVER_PROJECT_DIR=/opt/workspaces/mathlib-v4.28.1
LEAN_SERVER_REPL_PATH=/opt/workspaces/repl-v4.28.1/.lake/build/bin/repl
LEAN_SERVER_CPU_LIST=32-47,80-95
LEAN_SERVER_MIN_REPLS=0            # scales to 0 workers when idle; bursts up on demand
LEAN_SERVER_IDLE_TTL_S=300
```

### Strict Lake Project Workspace (`autoImplicit=false`)

```dotenv
LEAN_SERVER_PROJECT_DIR=/path/to/my-lean-project
LEAN_SERVER_DEFAULT_OPTIONS=from-lakefile
LEAN_SERVER_WARM_HEADERS=import MyProject.Defs;import MyProject.Basic
```
