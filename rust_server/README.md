# max-lean-server-rs

Drop-in, wire-compatible, zero-copy Rust HTTP orchestrator for `max-lean-server` (`leanpool.health/1`, `leanpool.info/1`, `/api/check`, `/verify`, `/one_pass_verify_batch`, `/api/groups/:group_id/cancel`, `/metrics` JSON + Prometheus, `/debug/workers`, `/debug/requests`).

## Architecture

- `src/main.rs`: Raises `RLIMIT_NOFILE` to `65536`, pins the Rust orchestrator to reserved non-worker CPUs (`{orchestrator_cpu, housekeeping_cpu}`, e.g. `{CPU 0, CPU 48}`), boots a 2-thread Tokio runtime, kicks off Wave-1/Wave-2 prewarm, and serves Axum / Hyper 1.x with graceful `SIGTERM`/`SIGINT` worker cleanup.
- `src/env_probe.rs`: `.env` + `LEAN_SERVER_*` configuration, RFC 7693 `BLAKE2b` (byte-identical to Python `hashlib.blake2b`), CCD-striped physical-first CPU topology discovery, `lake env` resolution, `mimalloc` turbo defaults, fail-soft `LEAN_SERVER_HUGETEXT_DIR` (`/opt/leanhuge`) staging, `--capabilities` probing, `bwrap` prefix builder, and byte-identical `b2b128:` `pins.fingerprint`.
- `src/lexer.rs`: SIMD Lean 4 header lexer (`memchr`/`aho-corasick`/`regex`) with exact 2D `(line, col)` alignment, zero-shift option injection, `Mathlib`-first transitive closure routing, comment/string/char stripper, calibrated `<1 µs` cost predictor (`predict_lean_cost_ms`), and 2-level `(H_root_anchor, H_full_prefix)` preamble hash extraction (`blake3`).
- `src/cache.rs`: Length-prefixed `BLAKE2b-128` cache key (`SEMANTICS_VERSION = 2`), byte-bounded L1 LRU (`65536` entries / `256 MiB`), refcounted singleflight coalescer (impatient-leader / patient-waiter safe), zero-copy JSON `"time"` splicing (`splice_json_object_field_f64`), and 16k request trace ring + optional JSONL sink.
- `src/repl.rs`: Subprocess lifecycle (`process_group(0)`, `256 KiB` `F_SETPIPE_SZ`, `oom_score_adj=500`, `taskset` / `bwrap`), POSIX FD-3 `LEAN_REPL_CANCEL_FD` pipe + `/proc/<pid>/task/*/stat` 40ms quiescence + barrier ping, `16 MiB` bounded NDJSON/`\n\n` reader, per-worker cryptographic `rid` forgery protection with zero-copy top-level `"rid"` stripping, and Python-compatible `failure_goals` fallback + overrun rescue.
- `src/pool.rs`: Tier-1 CCD-striped min-rank + Ski-Rental K-Rendezvous (`HRW`) prefix-affinity router, Standby `O(1)` swap & fast-lane burst, Tier-2a Init, Tier-2b 40ms-coalesced LRU, oneshot whole-file fresh pool, elastic idle/memory-pressure reaper, domain-complete ephemeral `env:0` hydration probe, live `KIMINA_CLOSURE:` probe, and tenant-scoped `GroupFlightState`.
- `src/routes.rs`: All 14 wire routes, constant-time `Authorization` check (`401`), strict `400`/`422`/`429` validation, 3-modal batch dispatcher (`BoN` SPT / 4-Band Bounded-LPT indexed strictly by `orig_idx: usize` / zero-spawn `n == 1` fast path), anti-cheat `BoN` winner filter, and Tokio drop-guard client-disconnect cancellation.

## Build on GCP VM (Zen 5 / `rustc 1.85.1`)

```bash
cd /home/paws/kimina-lean-server/rust_server
RUSTFLAGS="-C target-cpu=znver5" cargo build --release
cargo test --release
```

## Shadow Launch on `:8001` (Without Touching `:8000`)

```bash
LEAN_SERVER_PORT=8001 \
LEAN_SERVER_PROJECT_DIR=/home/paws/kimina-lean-server/mathlib4 \
LEAN_SERVER_REPL_PATH=/home/paws/kimina-lean-server/repl/.lake/build/bin/repl \
LEAN_SERVER_HUGETEXT_DIR=/opt/leanhuge \
LEAN_SERVER_PRECOMPILED_SO_DIR=/home/paws/kimina-lean-server/native_tactics \
LEAN_SERVER_INIT_REPLS='{"import Mathlib": 8}' \
LEAN_SERVER_TIER1_MAX=16 \
./target/release/max-lean-server-rs
```

## Shadow Differential Verification (`:8001` vs `:8000`)

```bash
python3 verify_turbo_invariants.py \
  --base-url http://127.0.0.1:8001 \
  --compare-url http://127.0.0.1:8000
```
