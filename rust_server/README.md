# max-lean-server-rs

Drop-in, wire-compatible Rust HTTP orchestrator for `max-lean-server`. Implements the same HTTP API, JSON schemas, headers (`X-Leanpool-Fingerprint`, `X-Lean-Version`, `X-Cache-Status`, `Server-Timing`), scheduler, and soundness guarantees as the Python server with minimal orchestrator overhead.

## Quickstart (30 seconds)

Requires Rust `1.85+` and a built Lean project + patched REPL binary (default relative paths: `./mathlib4` and `./repl/.lake/build/bin/repl`).

### 1. Build & Test

```bash
cd rust_server
RUSTFLAGS="-C target-cpu=native" cargo build --release
cargo test --release
```

On AMD Zen 5 hosts, use `RUSTFLAGS="-C target-cpu=znver5"`.

### 2. Run

Launch from the repository root so `.env`, `./mathlib4`, and `./repl/.lake/build/bin/repl` resolve automatically (defaults to `127.0.0.1:8000`):

```bash
cd ..
./rust_server/target/release/max-lean-server-rs
```

Or pass paths and pool sizing explicitly:

```bash
LEAN_SERVER_HOST=127.0.0.1 \
LEAN_SERVER_PORT=8000 \
LEAN_SERVER_PROJECT_DIR=/path/to/mathlib4 \
LEAN_SERVER_REPL_PATH=/path/to/repl/.lake/build/bin/repl \
LEAN_SERVER_INIT_REPLS='{"import Mathlib": 8}' \
LEAN_SERVER_TIER1_MAX=16 \
./rust_server/target/release/max-lean-server-rs
```

### 3. Verify

```bash
curl -s http://127.0.0.1:8000/health | jq '{status, state, fingerprint, lean_version}'

curl -s -X POST http://127.0.0.1:8000/api/check \
  -H 'Content-Type: application/json' \
  -d '{"snippets":[{"id":"ok","code":"import Mathlib\ntheorem t : 1 + 1 = 2 := rfl\n"}]}' | jq .
```

## Key Configuration Flags

All flags can be set in `.env` or the process environment:

| Variable | Default | Purpose |
|---|---|---|
| `LEAN_SERVER_HOST` / `LEAN_SERVER_PORT` | `127.0.0.1` / `8000` | Bind address (loopback by default) |
| `LEAN_SERVER_API_KEY` | unset | Enables constant-time `Authorization: Bearer` auth |
| `LEAN_SERVER_PROJECT_DIR` / `LEAN_SERVER_REPL_PATH` | `mathlib4` / `repl/.lake/build/bin/repl` | Lean workspace and REPL executable |
| `LEAN_SERVER_TIER1_MIN` / `LEAN_SERVER_TIER1_MAX` | auto | Pre-warmed Mathlib pool bounds |
| `LEAN_SERVER_PROFILE` | `throughput` | `throughput` or `repro` (disables SMT, prefix cache, dynlibs, hugetext) |
| `LEAN_SERVER_HEADER_ALIAS` | `mathlib-first-closure` | Set to `exact` to disable Mathlib closure header aliasing |
| `LEAN_SERVER_USE_BWRAP` / `LEAN_SERVER_SANDBOX_MODE` | `0` / `off` | Set `LEAN_SERVER_USE_BWRAP=1` or `LEAN_SERVER_SANDBOX_MODE=bwrap` for Bubblewrap sandboxing |
| `LEAN_SERVER_HUGETEXT_DIR` | `/opt/leanhuge` | Optional hugetlbfs staging dir (`off` to disable) |
| `LEAN_SERVER_PRECOMPILED_SO_DIR` | `native_tactics` | Native-compiled Mathlib tactic `.so` directory |
| `LEAN_SERVER_PREFIX_BATCH_K` | `4` | Max concurrent proofs per shared prefix cohort |

## Endpoints

- `POST /api/check`, `POST /verify`, `POST /one_pass_verify_batch` — batch verification (singleflight + L1 LRU, Bounded-LPT / BoN SPT scheduling, `group_id` / `stop_on_first_pass`)
- `POST /api/groups/:group_id/cancel` — cancel an active sibling group
- `GET /health`, `GET /health/live`, `GET /health/ready`, `GET /api/info` — `leanpool.health/1` and `leanpool.info/1` metadata & capacity
- `GET /metrics`, `GET /api/metrics` — JSON or Prometheus (`?format=prometheus` or `Accept: text/plain`)
- `GET /debug/workers`, `GET /debug/requests`, `GET /openapi.json` — worker inspection, trace ring, and OpenAPI schema

## Module Layout

- `src/main.rs` — `RLIMIT_NOFILE`, orchestrator CPU affinity, Tokio runtime, graceful shutdown.
- `src/env_probe.rs` — `.env` / `LEAN_SERVER_*` settings, RFC 7693 `BLAKE2b`, CPU/CCD topology, `lake env`, dynlib/hugetext/`bwrap` setup, `b2b128:` pin fingerprinting.
- `src/lexer.rs` — Lean 4 header lexer with 2D `(line, col)` alignment, option validation & injection, comment/string stripper, cost predictor, and 2-level `blake3` preamble hashing.
- `src/cache.rs` — `BLAKE2b-128` cache keys (`SEMANTICS_VERSION = 3`), byte-bounded L1 LRU, refcounted singleflight, `ryu` zero-reparse `"time"` splicing, and request trace ring.
- `src/repl.rs` — REPL subprocess lifecycle, FD-3 cooperative cancel & quiescence drain, bounded NDJSON/`\n\n` framing, `rid` verification, and `failure_goals` projection.
- `src/pool.rs` — Tier-1 Mathlib pool (CCD min-rank + Ski-Rental HRW prefix router), standby swap/fast-lane burst, Tier-2a Init, Tier-2b LRU, oneshot fresh pool, reaper, and group cancellation state.
- `src/routes.rs` — HTTP router, auth, validation, 3-modal batch scheduler, anti-cheat `stop_on_first_pass` filter, taint retirement, and JSON/Prometheus encoders.
