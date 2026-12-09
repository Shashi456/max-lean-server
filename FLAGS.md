# Server & Runtime Configuration Reference (`FLAGS.md`)

This document separates **Pure Architectural & Runtime Wins** (always enabled by default with zero semantic or reproducibility downsides) from **Operator & Research Tradeoff Flags** (explicitly tunable across throughput vs. paper-reproduction timing, caching/deduplication, project options, multi-toolchain co-hosting, and sandboxing).

---

## 1. Pure Wins (Always Active by Default — Zero Semantic Tradeoffs)

| Layer | Optimization | Default | Why It Is a Pure Win |
|---|---|---|---|
| **ASGI & Wire IPC (`S1`)** | Single-process `uvloop` + `httptools` + `orjson` + `orjson.Fragment` raw byte splicing + event-driven `StreamReader` (`16 MiB` bounded) + zero `sleep(0.1)` / zero `psutil` polling | **On** | Eliminates stock Kimina's 100 ms quantization floor, 97k `/proc` opens/s polling storm, and multi-MB `infotree` JSON re-parse/re-dump overhead on `CPU 0`. |
| **Compiler-Exact Splitter (`S2`)** | Three-way lexer (`CACHED_HEADER`, `EMPTY_HEADER`, `WHOLE_FILE_FRESH`) + `line_aligned_body` newline/column padding + `_is_prep_error()` zero-error base guard | **On** | Fixes all 6 stock Kimina soundness/isolation defects (`iso_9` empty-header leakage, `superset_s1..s4` false-passes/collisions, comment/tab/guillemet bugs) while keeping `messages`/`sorries`/`infotree` line & column positions 100% source-exact. |
| **Partitioned Pool & Non-`CPU 0` Affinity (`S3`)** | Dedicated `Tier-1` (`import Mathlib`), `Tier-2a` (server-owned `Init`), and `Tier-2b` (exact-header LRU) pools; supervisor pinned to `CPU 0`, all ranked & unranked workers pinned strictly off `CPU 0` across all TIDs | **On** | Prevents narrow/exotic imports from evicting warm `Mathlib` workers and prevents `standby`/`Tier-2`/`oneshot` workers from competing with the HTTP event loop on `CPU 0`. |
| **REPL Fast Path (`R1`–`R5`)** | Once-at-startup `LEAN_SYSROOT` & `lake env` resolution + capability-probed `--ndjson`, `"ephemeral": true` (`cmdStates == 1`), `--leak-env` (Tier-1), `rid` nonce echo, and `IO.getNumHeartbeats` delta (with automatic stock-`repl` fallback) | **Auto-probed** | Eliminates per-proof `lean --print-prefix` spawns (`-79 ms/proof`), eliminates `+272 KiB/proof` state leaks, blocks `/dev/stdout` frame-forgery desyncs, and stays 100% portable across Lean `v4.15`–`v4.35+`. |
| **OS, Allocator & Standby Resilience (`R6`, `S4`, `S5`)** | `THP=madvise` + `mimalloc` (`ALLOW_THP=1`, `LARGE_OS_PAGES=0`, `PURGE_DECOMMITS=1`, `PURGE_DELAY=1000`), `<0.05 ms` O(1) pre-warmed standby swap, `RssAnon` high-watermark recycling, PGID `SIGKILL`, work-conserving Fast-Lane HoL guard, per-snippet batch fault isolation, and queue wait `max(max_wait, request.timeout)` | **On** | Cuts per-worker `Private_Dirty` by ~100 MiB, hides 2.5s worker respawns behind warm standbys, isolates rogue infinite loops/crashes to their single batch item, and prevents spurious 60s `HTTP 429`s on 120–240s `pass@32`/`BoN` runs. |
| **Observability & Service Hardening (`S7`)** | Enriched `GET /health` v1 (`pins.fingerprint`, `/health/live`, `/health/ready`, `/api/info`), `X-Leanpool-Fingerprint` + `X-Lean-Version` + `Server-Timing` headers, zero-lock cumulative Prometheus histograms (`/metrics`), 16k request trace ring (`/debug/*`), and `systemd` `kimina-lean.slice` + `ReadOnlyPaths` + `IPAddressDeny=any`/`IPAddressAllow=localhost` | **On** | Prevents cross-toolchain verdict-cache pollution in `atp/harness/pins.py`, protects `.olean` integrity against `run_elab` writes, and blocks worker access to `169.254.169.254` / `~/.ssh` / co-tenant services. |

---

## 2. Operator & Research Tradeoff Flags (Environment & Per-Request Controls)

### 2.1 Concurrency vs. Deterministic Timing Reproducibility

| Flag / Field | Values (Default) | Tradeoff & When to Use |
|---|---|---|
| `LEAN_SERVER_PROFILE` | `throughput` (**default**) \| `repro` | **`throughput`**: CCD-striped physical cores first (`0..46`) + SMT spillover (`47..87`, `88w` on 48C/96T Zen 5) for **`+30%` peak aggregate throughput** (`2,384 p/s` runtime / `554+ p/s` HTTP).<br>**`repro`**: **Physical cores only (`47w`, `SMT=off`)** across all ranked & unranked workers. Eliminates 1.3–1.8× SMT sibling wall-clock inflation so `timeout`-bounded paper evaluations (`Paper 1` / `atp`) are load-invariant. Exposed in `/health` (`profile`, `pins.fingerprint`) and `/metrics` (`kimina_profile_repro`). |
| `LEAN_SERVER_CPU_LIST` | `""` (**default**: auto) \| e.g. `"0-23,48-71"` | Restricts supervisor + workers to an explicit CPU slice before topology discovery, enabling interference-free **multi-toolchain co-hosting** (`kimina-lean@.service`) on one host. |
| `LEAN_SERVER_MAX_REPLS` / `LEAN_SERVER_TIER1_MAX` | Auto (`88` in `throughput`, `47` in `repro`) | Override total or Tier-1 `import Mathlib` worker cap per instance (e.g. `16` or `32` on smaller VMs or secondary co-hosted toolchains). |
| `LEAN_SERVER_STANDBY_COUNT` | `4` (`throughput`) \| `2` (`repro`) | Number of pre-warmed standby `import Mathlib` workers held ready for O(1) crash/timeout swap and emergency Fast-Lane burst borrowing (`~470 MiB` PSS per standby). |
| `LEAN_SERVER_MAX_WAIT` | `60` (seconds) | Floor queue wait budget (`effective_wait = max(LEAN_SERVER_MAX_WAIT, request.timeout)`). Raise if clients send short execution timeouts during massive bursts. |
| `LEAN_SERVER_ANON_RSS_MAX_MB` | `2048` (MiB) | Per-worker private anonymous heap (`RssAnon`) watermark triggering zero-downtime background standby swap after heavy tactics (e.g. `exact?` `LazyDiscrTree`). |

### 2.2 Caching & In-Flight Request Coalescing (Singleflight)

| Flag / Field | Values (Default) | Tradeoff & When to Use |
|---|---|---|
| `LEAN_SERVER_CACHE_ENABLED` | `1` (**default**) \| `0` | Toggles the L1 BLAKE2b-128 byte-bounded content cache (`256 MiB` default, keyed on `workspace_fingerprint`, header, aligned body, `infotree`, `options`, `import_policy`, and `semantics_version`). Set `0` to force fresh Lean elaboration on every completed proof while optionally keeping Singleflight active. |
| `LEAN_SERVER_SINGLEFLIGHT` | `1` (**default**) \| `0` | Independently toggles in-flight concurrent request coalescing (and Step 6 in-batch deduplication). `CACHE_ENABLED=0` + `SINGLEFLIGHT=1` deduplicates identical concurrent bursts without retaining cached results in RAM; `CACHE_ENABLED=1` + `SINGLEFLIGHT=0` caches completed results without coalescing active flights. |
| Header `X-Bypass-Cache: 1` or JSON `"bypass_cache": true` | `false` (**default**) \| `true` | Per-request override on `/api/check` and `/verify` that bypasses **both** L1 cache and Singleflight (`X-Cache-Status: BYPASS`) to measure true uncached Lean throughput. |
| `LEAN_SERVER_CACHE_MAX_MB` / `LEAN_SERVER_CACHE_MAX_ENTRIES` | `256` (MiB) / `65536` | Upper memory and entry bounds for the L1 UTF-8 JSON byte cache (`2 MiB` per-entry cap protects cache from oversized `infotree="full"` blobs). |

### 2.3 Header Routing & Project Compilation Semantics

| Flag / Field | Values (Default) | Tradeoff & When to Use |
|---|---|---|
| `LEAN_SERVER_HEADER_ALIAS` | `mathlib-first-closure` (**default**) \| `off` | **`mathlib-first-closure`**: Routes `import Mathlib` followed by any subset of `Mathlib`'s live kernel-verified `env.header.moduleNames` closure (e.g. `import Mathlib\nimport Aesop` in `agent-prover` & `atp` `pass@32`) to the 88-worker Tier-1 pool (`0% -> 100%` hit rate, preserving exact `importModulesCore` DFS order and auto-bypassing `#min_imports`). Set **`off`** if custom metaprograms inspect `env.header.imports` directly without `#min_imports`. |
| JSON `"import_policy"` | `"exact"` (**default**) \| `"promote_mathlib"` | Per-request opt-in on `/api/check` & `/verify`. `"exact"` runs narrow imports (`import Mathlib.Data.Real.Basic`) in exact `Tier-2b` environments (`superset_s2`/`s4` sound). `"promote_mathlib"` promotes narrow subsets of `closure(Mathlib)` onto warm Tier-1 workers (`3.8 -> 1,100+ p/s` for statement-compile sweeps) and tags `"header_promoted": true`. |
| `LEAN_SERVER_DEFAULT_OPTIONS` | `""` (**default**) \| `from-lakefile` \| `'{"autoImplicit":false}'` | Workspace-wide default `set_option` map. Use **`from-lakefile`** on project workspaces like `af_dataset` (`Dataset/`) so `autoImplicit=false` & `pp.unicode.fun=true` match `lake build` (injected into blank header-padding lines or baked into `Tier-2a` `env: 0` with **zero line shift**!). Keep `""` on bare Mathlib scratch servers where callers expect stock `autoImplicit=true`. |
| JSON `"options"` | `null` (**default**) \| e.g. `{"autoImplicit": false}` | Per-request validated `set_option` overrides merged atop `LEAN_SERVER_DEFAULT_OPTIONS` (included in `S6` cache key; zero line/column shift on multi-line headers). |
| `LEAN_SERVER_WARM_HEADERS` | `""` (**default**) \| `"import Dataset.Algebra.Defs;..."` | Semicolon-separated extra project headers pre-warmed into `Tier-2b` at startup for custom Lean repositories (`af_dataset`, `miniCTX-v3`). |
| `LEAN_SERVER_WARMUP_ENV0` | `1` (**default**) \| `0` | Runs a 1-shot ephemeral tactic hydration probe (`ring`, `linarith`, `omega`, `norm_num`, `simp`, `aesop`) on each fresh Tier-1 worker so lazy Mathlib tactic caches warm before live traffic (`0` snapshot retention). |

### 2.4 Network, Security & Telemetry

| Flag / Field | Values (Default) | Tradeoff & When to Use |
|---|---|---|
| `LEAN_SERVER_HOST` / `LEAN_SERVER_PORT` | `127.0.0.1` (**default**) / `8000` | Loopback-only default prevents unauthenticated WAN RCE (`run_elab`). Access remotely via SSH tunnel (`-L 8000:127.0.0.1:8000`), Tailscale, or Caddy TLS + `LEAN_SERVER_API_KEY`. |
| `LEAN_SERVER_API_KEY` | `None` (**default** on loopback) | Enables constant-time (`hmac.compare_digest`) `Authorization: Bearer <key>` enforcement on `/api/check`, `/verify`, and `/debug/*`. Required whenever exposing beyond localhost. |
| `LEAN_SERVER_USE_BWRAP` | `0` (**default**: `systemd` slice sandbox) \| `1` | Wraps every worker subprocess in `bwrap --unshare-net --die-with-parent --ro-bind ...` (`~2 ms/spawn`) for shared-lab defense-in-depth when `bubblewrap` is installed. |
| `LEAN_SERVER_TELEMETRY_LOG` | `""` (**default**: off, `0 ns` cost) \| `/path/to/trace.jsonl` | Enables the non-blocking background micro-batched JSONL flight-recorder sink (on top of the always-on 16k in-memory `/debug/requests` trace ring). |
| `LEAN_SERVER_ZYGOTE_SOCKET` | `""` (**default**: off) | Experimental opt-in Unix socket path for `R7` CoW Zygote fork-server (kept off by default in v1.0 in favor of portable direct `exec` + standby swap). |
