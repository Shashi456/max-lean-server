# Warm Two-Tier RL Checker (`rl-checker`)

Isolated warm two-tier RL verification service for `max-lean-server`, inspired by `LeanstralSafeVerify` and Lean `v4.35` `lake comparator`.

## Architecture

1. **`TargetRegistry` (`server/rl_registry.py` + `leancheck_register`)**
   - Compiles trusted challenge specs once via `leancheck_register` against pinned base imports (`autoImplicit = false`, `Elab.async = false`).
   - Locks the full transitive closure of user-facing challenge declarations and target-type dependencies (including `private def`, `inductive`, constructors, recursors, and statement-referenced `.match_*`), without over-locking internal proof-sketch or open-hole auxiliaries. Both `leancheck_register` and `leancheck_tier2` validate spec dependency closure and reject unsatisfiable locked declarations (`axiom`, `unsafe`, `partial`, `sorryAx`, disallowed `opaque`), target/lock overlaps, and `allow_negation` with `open_holes`.
   - Direct `def := sorry` holes are rejected by default (`422 def_holes_not_allowed`, including on precompiled `spec`); opt-in `allow_def_holes=true` tracks only direct `sorry`-bodied definitions in `open_holes` while keeping fixed verifier predicates strictly body-locked (comparing `ReducibilityHints` class so legitimate hole fills do not trip `.regular` height drift).
   - Stored strictly outside Tier-2's replay `Kernel.Environment`; carries lossless structured `name_parts` alongside `formatNameStrict` display names (supporting `«#a.b»` and large numeric `Name.num`), rejects base-name collisions and never-allowed axioms (`sorryAx`, `Lean.ofReduceBool`, `Lean.ofReduceNat`, `Lean.trustCompiler`), and rejects conflicting overwrites (`409`) unless `overwrite=true`.

2. **Tier-1 Warm Delta Exporter (`lean_rl/LeanRL/Tier1.lean`, `leancheck_tier1`)**
   - Persistent NDJSON process loading base imports once (`--leak-env`), elaborating candidates ephemerally (`Elab.async = false`) inside `IO.FS.withIsolatedStreams`.
   - Writes framed responses on a private pipe (`--result-fd`, fail-fast if unavailable) with per-request cryptographic `rid` nonces; child stdout/stderr are drained and discarded.
   - Broker sanitizes candidate options via allowlist and Tier-1 unconditionally clamps `maxHeartbeats` and forces `warn.sorry = true`, `debug.skipKernelTC = false`, `Elab.async = false` after candidate options.
   - Fast-rejects elaboration errors, `sorry`, and missing targets without invoking Tier-2.
   - On pass, exports only new constants (`env.checked.get.constants.map₂ \ base`) as a bounded, pointer-free, topologically-ordered DAG JSON AST (`lean_rl_delta/1`) keyed on `Lean.ExprStructEq` (preserving `BinderInfo` and `letE` `nonDep`).
   - Hard limits: `16 MiB` export, `250k` `Expr` nodes, `4,096` declarations, depth `512`, `65,536` `Level` nodes.
   - Compiler attribute scans (`implemented_by`, `extern`, `csimp`, `init`/`builtin_init`) in Tier-1 are defense-in-depth; Tier-2 kernel replay + complete closure + identity axiom allowlist is the authoritative soundness boundary.
   - Tainted candidates retire their Tier-1 worker immediately and are scheduled through the bounded heavy semaphore; heavy/bomb candidates are isolated away from reserved fast-lane workers and guarded by separate queue timeout (`infra_error`) vs execution timeout / RSS watchdog (`resource_limit`).
   - **Deployment Isolation**: Untrusted multi-tenant Tier-1 deployments MUST enable `LEAN_SERVER_USE_BWRAP=1` (read-only toolchain, `.olean`s, and checker binaries; no network) or run Tier-1 under a dedicated unprivileged OS user/container so candidate `#eval`/`run_cmd` code cannot modify host files or Tier-2 binaries.

3. **Tier-2 Trusted Warm Kernel Replay Daemon (`lean_rl/LeanRL/Tier2.lean`, `leancheck_tier2`)**
   - Built with `supportInterpreter = false`; never calls `enableInitializersExecution`; loads pinned base imports once with `loadExts := false`, `plugins := #[]`, `trustLevel := 0`.
   - Zero user parsers, elaborators, tactics, or `.olean` reads per request.
   - Untrusted `raw_export` payloads are transported as JSON-escaped `raw_export_str` (never spliced into outer RPC JSON) and pre-scanned iteratively for byte cap, nesting (`<= 64`), and numeric token length before `Json.parse`.
   - Enforces strict check sequence on every candidate delta:
     - **(a)** Reject base-name collisions, duplicate declarations, and key/name mismatches before map construction.
     - **(b)** Enforce declaration bans (`axiom`, `quot`, `unsafe`, `partial`, `opaque`, `forbidden_attrs`) and two-way inductive/ctor/recursor family completeness before replay.
     - **(c)** Replay onto a fresh branch of immutable `baseKEnv` via order-independent mutual-inductive `Kernel.Environment.addDeclCore` with clamped heartbeats (`1..10M`) and recursion depth (`64..4096`).
     - **(d)** Match target qualified name, kind, `levelParams`, and exact structural `Expr` equality (`exprStructEq`) plus locked declarations (bodies, hints, opaque values, constructors, recursor rules) and `open_holes` against `TargetRegistry`.
     - **(e)** Independently traverse full reachable type+value closure verifying every constant resolves in `base ∪ delta` (memoized lazily for immutable `baseKEnv`) and every terminal axiom matches the pinned base identity in `{propext, Quot.sound, Classical.choice}`.

## HTTP API & Auth

- `POST /rl/register` — Register problem spec from `challenge_code` (or pre-compiled `spec`). Protected by `LEAN_RL_ADMIN_KEY` (`X-RL-Admin-Key` or `Authorization: Bearer ...`, falling back to `LEAN_SERVER_API_KEY`). Defaults to `overwrite=false` (`409` on differing spec) and `allow_def_holes=false`.
- `GET /rl/targets`, `GET /rl/targets/{problem_id}`, `DELETE /rl/targets/{problem_id}` — Inspect or remove registered problems (`DELETE` requires `LEAN_RL_ADMIN_KEY` and propagates `unregister_target` to Tier-2 workers).
- `POST /rl/check` — Evaluate candidate `code` (or crafted `raw_export` when `LEAN_RL_ALLOW_RAW_EXPORT=1`) batch with per-item fault isolation. Optional `expected_spec_digest` (enforced globally when `LEAN_RL_REQUIRE_SPEC_DIGEST=1`) returns `409` on mismatch.

### Per-Item Outcome Taxonomy (`status`)

| `status` | `verified` | `reward` | Meaning |
|---|---:|---:|---|
| `accepted` | `true` | `1.0` | Passed Tier-2 kernel replay, target/locked-def match, complete closure, and identity axiom allowlist |
| `rejected` | `false` | `0.0` | Mathematical or policy rejection (elab error, `sorry`, mismatch, disallowed axiom/decl/attr/import/option) |
| `invalid_export` | `false` | `0.0` | Malformed, oversized, deep, cyclic, truncated, duplicate, base-colliding, or unresolved AST export / frame violation |
| `resource_limit` | `false` | `0.0` | Execution timeout, heartbeat limit, recursion limit, or RSS/OOM cap |
| `cancelled` | `false` | `0.0` | Request cancelled or client disconnected |
| `infra_error` | `false` | `0.0` | Queue timeout, worker spawn failure, or Tier-2 unavailable after bounded retry (fail-closed) |

### Metrics

Exposed on `GET /metrics` (JSON & Prometheus):
- `tier1_accepted_tier2_rejected_total`: reward-hacking alarm counter incremented whenever a Tier-1 pass is rejected by Tier-2.
- `kimina_rl_checks_total{status="..."}`, `kimina_rl_tier1_fast_rejects_total`, `kimina_rl_tier2_checks_total`, `kimina_rl_tier2_respawns_total`, `kimina_rl_protocol_violations_total`, `kimina_rl_registered_targets`, `kimina_rl_tier1_ready`, `kimina_rl_tier2_ready`.

## Building `lean_rl`

```bash
./lean_rl/build.sh
```

On Linux this runs `lake build leancheck_tier1 leancheck_tier2 leancheck_register`; on macOS it compiles and links directly via the pinned Lean `v4.34.0-rc1` toolchain.
