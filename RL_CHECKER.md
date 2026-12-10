# Warm Two-Tier RL Checker (`rl-checker`)

Isolated warm two-tier RL verification service for `max-lean-server`, inspired by `LeanstralSafeVerify` and Lean `v4.35` `lake comparator`.

## Architecture

1. **`TargetRegistry` (`server/rl_registry.py` + `leancheck_register`)**
   - Compiles trusted challenge specs once via stock `leancheck_register` against pinned base imports (`autoImplicit = false`, `Elab.async = false`) and persists effective problem `options` (including `autoImplicit = false`) into `RegisteredProblem` and `compute_spec_digest` (alongside `problem_id`).
   - Locks the full transitive closure of user-facing challenge declarations and target-type dependencies (including `private def`, `inductive`, constructors, recursors + nested auxiliary recursors like `Rose.rec_1`, and statement-referenced `.match_*`), without dropping top-level user `_aux*` or proved sub-theorems. Both `leancheck_register` and `leancheck_tier2` validate spec dependency closure and reject unsatisfiable locked declarations (`axiom`, `unsafe`, `partial`, `sorryAx`, disallowed `opaque`), target/lock overlaps, and `allow_negation` with `open_holes`.
   - Direct `def := sorry` holes (outer lambdas/mdata wrapping direct `sorryAx` only; composite `def := Nat.succ (by sorry)` is rejected!) are rejected by default (`422 def_holes_not_allowed`, including on precompiled `spec`); opt-in `allow_def_holes=true` tracks only direct `sorry`-bodied definitions in `open_holes` while keeping fixed verifier predicates strictly body-locked.
   - Stored strictly outside Tier-2's replay `Kernel.Environment`; encodes `Name.num` losslessly as decimal strings (eliminating `orjson` `>2^53` float corruption), rejects base-name collisions and never-allowed axioms (`sorryAx`, `Lean.ofReduceBool`, `Lean.ofReduceNat`, `Lean.trustCompiler`), and rejects conflicting overwrites (`409`) unless `overwrite=true`.

2. **Tier-1 Warm Turbo Delta Exporter (`lean_rl/LeanRL/Tier1.lean`, `leancheck_tier1`)**
   - Persistent NDJSON process loading base imports once (`--leak-env`), running synchronous main-thread elaboration (`processCommandsTier1Sync`, `Elab.async = false`, `infoState.enabled := false` unless `linter.*` set, draining `snapshotTasks` if candidate enables `Elab.async`), with local ST `deferredDropRef` RC teardown after `out.flush`.
   - Supports Step 11–13 turbo acceleration strictly on sandboxed Tier-1: `--load-dynlib` native Mathlib tactics `.so`, sound `stx.eqWithInfo` command-level prefix reuse (`--prefix-cache-docs`, NO 2-cmd blind lookahead; `exportDeltaJsonString` & `detectForbiddenAttrs` ALWAYS diff against the original immutable `baseEnv`/`baseKEnv`!), optional Step 12 `flat_hash` + Step 12b `fast_rc_del` + `llvm-bolt-19` (`-icf=safe`) via `lean_rl/build_turbo_rl.sh`, and `spec_digest`-sticky Tier-1 HRW worker affinity + 4-band Bounded-LPT batch ordering.
   - Writes single-pass framed responses on a private pipe (`--result-fd`, FD-4) with 128-bit cryptographic `rid` nonces and NDJSON newline injection guard, plus distinct cooperative cancel pipe (`--cancel-fd`, FD-3); child stdout/stderr are drained and discarded.
   - Broker sanitizes candidate options via allowlist, rejects malformed/tabbed/unsupported headers (`malformed_or_unsupported_header`), applies expanded `_TAINT_RE` plus Tier-1 AST syntax-taint retirement, and enforces fail-closed `bwrap` (`unshare_pid=True`) with private-anonymous child-tree RSS watchdog.

3. **Tier-2 Trusted Stock Warm Kernel Replay Daemon (`lean_rl/LeanRL/Tier2.lean`, `leancheck_tier2`)**
   - **Strict TCB Split**: Built **exclusively from 100% unmodified stock upstream Lean `v4.34.0-rc1` C++** (`supportInterpreter = false`, NO Step 12/12b patches, NO BOLT, NO `-rdynamic`, stripped `LD_PRELOAD`/`LD_LIBRARY_PATH`; Linux 2 MiB ELF page alignment `-Wl,-z,max-page-size=0x200000` only).
   - Never calls `enableInitializersExecution`; loads pinned base imports once with `loadExts := false`, `plugins := #[]`, `trustLevel := 0`; reads stdin via O(1)-attack-memory `readLineBounded` and rejects JSON scientific-notation/float bombs before `Json.parse`.
   - Enforces strict check sequence on every candidate delta:
     - **(a)** Require non-empty matching `spec_digest`; reject base-name collisions, duplicate declarations, and key/name mismatches before map construction.
     - **(b)** Enforce declaration bans (`axiom`, `quot`, `unsafe`, `partial`, `opaque`, `forbidden_attrs`), pre-replay screening of `Lean.reduceBool`/`Lean.reduceNat`/`Lean.ofReduceBool`/`Lean.ofReduceNat`/`Lean.trustCompiler`/`sorryAx` (direct & base-transitive, BEFORE `addDeclCore` can enter `ir::run_boxed_kernel`), and inductive family prevalidation.
     - **(c)** Reset C++ kernel thread-local heartbeat counter (`lean::reset_heartbeat()` via `c/kernel_hb_reset.c` + `c/kernel_hb_reset_cpp.cpp`) and replay onto a fresh branch of immutable `baseKEnv` via `Kernel.Environment.addDeclCore`, enforcing exact two-way set equality on ALL kernel-generated constants (including nested auxiliary recursors like `Rose.rec_1`) with `exprStructEq`-based `ctorValStructEq` / `recValStructEq` / `inductValStructEq`.
     - **(d)** Match target qualified name, kind, `levelParams`, and exact structural `Expr` equality (`exprStructEq`) plus locked declarations (including `isRec`/`isReflexive` and `axiomValStructEq`) and `open_holes` against `TargetRegistry`.
     - **(e)** Independently traverse full reachable type+value closure verifying every constant resolves in `base ∪ delta` (RC=1 linear `baseCacheRef` Tarjan SCC memoization) and every terminal axiom matches the pinned base identity in `{propext, Quot.sound, Classical.choice}`.

## HTTP API & Auth

- `POST /rl/register` — Register problem spec from `challenge_code` (or pre-compiled `spec`). Protected by `LEAN_RL_ADMIN_KEY` (`X-RL-Admin-Key` or `Authorization: Bearer ...`, falling back to `LEAN_SERVER_API_KEY`). Defaults to `overwrite=false` (`409` on differing spec) and `allow_def_holes=false`.
- `GET /rl/targets`, `GET /rl/targets/{problem_id}`, `DELETE /rl/targets/{problem_id}` — Inspect or remove registered problems (`DELETE` requires `LEAN_RL_ADMIN_KEY` and propagates `unregister_target` to Tier-2 workers).
- `POST /rl/check` — Evaluate candidate `code` (or crafted `raw_export` only when explicitly opted in via `LEAN_RL_ALLOW_RAW_EXPORT=1`; defaults to OFF) batch with per-item fault isolation. Optional `expected_spec_digest` (enforced globally when `LEAN_RL_REQUIRE_SPEC_DIGEST=1`) returns `409` on mismatch.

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

On Linux production hosts with strict TCB split + optional Step 12/12b overlay and BOLT for Tier-1 ONLY:

```bash
./lean_rl/build_turbo_rl.sh --stock-sysroot <stock-v4.34.0-rc1> [--step12-overlay <zen5-sysroot>] [--bolt]
```
