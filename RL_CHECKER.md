# Warm Two-Tier RL Checker (`rl-checker`)

Isolated warm two-tier RL verification service for `max-lean-server`, inspired by `LeanstralSafeVerify` and Lean `v4.35` `lake comparator`.

## Architecture

1. **`TargetRegistry` (`server/rl_registry.py` + `leancheck_register`)**
   - Compiles trusted challenge specs once via `leancheck_register` against pinned base imports (`autoImplicit = false`, `Elab.async = false`).
   - Extracts canonical target `(name, kind, levelParams, Expr type)` and locked helper declarations (`def`/`inductive`/`constructor`), computing a `b2b128` `spec_digest`.
   - Stored strictly outside Tier-2's replay `Kernel.Environment` and rejects base-name collisions at registration (preventing `Lean.Replay` duplicate-theorem skips).

2. **Tier-1 Warm Delta Exporter (`lean_rl/LeanRL/Tier1.lean`, `leancheck_tier1`)**
   - Persistent NDJSON process loading base imports once (`--leak-env`), elaborating candidates ephemerally (`Elab.async = false`) inside `IO.FS.withIsolatedStreams`.
   - Writes framed responses on a private pipe (`--result-fd`) with per-request cryptographic `rid` nonces; child stdout/stderr are drained and discarded.
   - Fast-rejects elaboration errors, `sorry`, and missing targets without invoking Tier-2.
   - On pass, exports only new constants (`env.checked.get.constants.map₂ \ base`) plus compiler attribute deltas (`implemented_by`, `extern`, `csimp`) as a bounded, pointer-free, topologically-ordered DAG JSON AST (`lean_rl_delta/1`).
   - Hard limits: `16 MiB` export, `250k` `Expr` nodes, `4,096` declarations, depth `512`, `65,536` `Level` nodes.
   - Tainted candidates (`#eval`, `run_elab`, `IO.`, `debug.skipKernelTC`, `unsafe`, `/dev/`, etc.) retire their Tier-1 worker immediately. Heavy/bomb candidates are isolated from a reserved fast lane and guarded by per-item timeout + RSS watchdog.

3. **Tier-2 Trusted Warm Kernel Replay Daemon (`lean_rl/LeanRL/Tier2.lean`, `leancheck_tier2`)**
   - Built with `supportInterpreter = false`; never calls `enableInitializersExecution`; loads pinned base imports once with `loadExts := false`, `plugins := #[]`, `trustLevel := 0`.
   - Zero user parsers, elaborators, tactics, or `.olean` reads per request.
   - Pre-scans raw lines iteratively for byte cap (`16 MiB + 64 KiB`) and JSON nesting (`<= 64`) before `Json.parse`.
   - Enforces strict check sequence on every candidate delta:
     - **(a)** Reject base-name collisions, duplicate declarations, and key/name mismatches before map construction.
     - **(b)** Enforce declaration bans (`axiom`, `quot`, `unsafe`, `partial`, `opaque`, `forbidden_attrs`) and inductive/ctor/recursor family completeness before replay.
     - **(c)** Replay onto a fresh branch of immutable `baseKEnv` via `Kernel.Environment.addDeclCore` with bounded heartbeats and recursion depth (`debug.skipKernelTC` unreachable; never skips duplicate theorems or unsafe/partial decls).
     - **(d)** Match target qualified name, kind, `levelParams`, and exact structural `Expr` equality (`exprStructEq`, preserving `BinderInfo`) plus locked helper `def` bodies against `TargetRegistry`.
     - **(e)** Independently traverse full reachable type+value closure (including inductive constructors and recursor rules) verifying every constant resolves in `base ∪ delta` (memoized lazily for immutable `baseKEnv`) and every terminal axiom matches the pinned base identity in `{propext, Quot.sound, Classical.choice}`.

## HTTP API

- `POST /rl/register` — Register problem spec from `challenge_code` (or pre-compiled `spec`), returning `spec_digest`, resolved targets, locked defs, and allowed axioms.
- `GET /rl/targets`, `GET /rl/targets/{problem_id}`, `DELETE /rl/targets/{problem_id}` — Inspect or remove registered problems.
- `POST /rl/check` — Evaluate candidate `code` (or crafted `raw_export` AST) batch with per-item fault isolation.

### Per-Item Outcome Taxonomy (`status`)

| `status` | `verified` | `reward` | Meaning |
|---|---:|---:|---|
| `accepted` | `true` | `1.0` | Passed Tier-2 kernel replay, target/locked-def match, complete closure, and identity axiom allowlist |
| `rejected` | `false` | `0.0` | Mathematical or policy rejection (elab error, `sorry`, mismatch, disallowed axiom/decl/attr/import) |
| `invalid_export` | `false` | `0.0` | Malformed, oversized, deep, cyclic, truncated, duplicate, base-colliding, or unresolved AST export / frame violation |
| `resource_limit` | `false` | `0.0` | Timeout, heartbeat limit, recursion limit, or RSS/OOM cap |
| `cancelled` | `false` | `0.0` | Request cancelled or client disconnected |
| `infra_error` | `false` | `0.0` | Tier-2 worker unavailable after bounded retry (fail-closed) |

### Metrics

Exposed on `GET /metrics` (JSON & Prometheus):
- `tier1_accepted_tier2_rejected_total`: reward-hacking alarm counter incremented whenever a Tier-1 pass is rejected by Tier-2.
- `kimina_rl_checks_total{status="..."}`, `kimina_rl_tier1_fast_rejects_total`, `kimina_rl_tier2_checks_total`, `kimina_rl_registered_targets`, `kimina_rl_tier1_ready`, `kimina_rl_tier2_ready`.

## Building `lean_rl`

```bash
./lean_rl/build.sh
```

On Linux this runs `lake build leancheck_tier1 leancheck_tier2 leancheck_register`; on macOS it compiles and links directly via the pinned Lean `v4.34.0-rc1` toolchain.
