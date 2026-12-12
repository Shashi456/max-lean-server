# Warm Two-Tier RL Checker (`rl-checker`)

Isolated, warm two-tier Lean 4 proof verification service for RL training on `max-lean-server`, inspired by [LeanstralSafeVerify](https://github.com/mistralai/LeanstralSafeVerify) and Lean `v4.35` `lake comparator`.

Candidate proof code is elaborated in sandboxed **Tier-1** workers and exported as a compact kernel-constant delta (`lean_rl_delta/1`). Only a separate **Tier-2** stock Lean kernel daemon—running without an interpreter, without environment extensions, and without candidate metaprogramming—can issue `accepted` (`reward = 1.0`).

---

## Architecture & Strict TCB Split

```text
Admin ──▶ POST /rl/register ──▶ leancheck_register (100% stock Lean)
                                        │ compiles spec once (autoImplicit=false)
                                        ▼
                                 TargetRegistry  (stored strictly outside Tier-2 baseKEnv)
                                        │ syncs spec_digest + locked_defs + targets
                                        ▼
RL    ──▶ POST /rl/check ──▶ Broker (server/rl_workers.py: spec_digest-sticky + 4-band Bounded-LPT)
                                  │
                    ┌─────────────┴─────────────┐
                    ▼                           ▼
         Tier-1: leancheck_tier1      Tier-2: leancheck_tier2
         (UNTRUSTED, sandboxed)       (TRUSTED TCB: 100% stock Lean C++)
         • fail-closed bwrap          • supportInterpreter=false, loadExts=false
         • dedicated result/cancel pipes • trustLevel=0, initializers OFF
         • prefix reuse + native .so  • no C++ runtime patches, no BOLT
         • optional C++ overlay/BOLT  • replays delta onto immutable baseKEnv
                    │                           │
                    └─── lean_rl_delta/1 ──────▶│──▶ accepted (1.0) | rejected (0.0)
```

### 1. Target Registry (`server/rl_registry.py` + `leancheck_register`)
- Compiles each trusted challenge once against pinned base imports (`autoImplicit = false`, `Elab.async = false`) and binds effective problem options and `problem_id` into a canonical `spec_digest` (`b2b128:...`).
- Locks the full transitive closure of challenge declarations and target-type dependencies (`private def`, `inductive`, constructors, recursors including nested auxiliary recursors, and statement-referenced `.match_*`).
- Rejects unsatisfiable locked declarations (`axiom`, `unsafe`, `partial`, `sorryAx`, disallowed `opaque`), base-name collisions, never-allowed axioms (`sorryAx`, `Lean.ofReduceBool`, `Lean.ofReduceNat`, `Lean.trustCompiler`), and conflicting overwrites (`409`) unless `overwrite=true`.
- Rejects `def := sorry` holes by default (`422 def_holes_not_allowed`); opt-in `allow_def_holes=true` tracks only direct `sorry`-bodied definitions in `open_holes` while keeping fixed verifier predicates strictly body-locked.

### 2. Tier 1 — Sandboxed Warm Elaborator (`lean_rl/LeanRL/Tier1.lean`, `leancheck_tier1`)
- Warm NDJSON worker that loads base imports once (`--leak-env`), runs synchronous elaboration with deferred single-threaded RC teardown after response flush, and communicates over a dedicated OS-allocated result pipe (`--result-fd`) with 128-bit cryptographic `rid` nonces plus a separate cooperative cancel pipe (`--cancel-fd`).
- Isolated inside fail-closed Linux `bwrap` (`--unshare-net --unshare-pid`), pinned to dedicated worker CPUs off CPU 0, and guarded by a private-anonymous child-tree RSS watchdog.
- Supports Tier-1-only throughput accelerations: native tactics dynlibs (`--load-dynlib`), sound `stx.eqWithInfo` command-level prefix reuse (always exporting the delta against the original immutable `baseEnv`), optional custom Lean C++ runtime overlay (`flat_hash` + `fast_rc`) and `llvm-bolt` (`-icf=0`, `-split-eh`), plus `spec_digest`-sticky worker affinity and 4-band Bounded-LPT batch scheduling.
- Any candidate matching regex or AST taint patterns (metaprogramming, IO, compiler attributes, environment mutation) retires its Tier-1 worker immediately after completion.

### 3. Tier 2 — Trusted Stock Kernel Replay Daemon (`lean_rl/LeanRL/Tier2.lean`, `leancheck_tier2`)
- **Strict TCB Split**: Built **exclusively from 100% unmodified stock upstream Lean C++** (`supportInterpreter = false`, zero C++ runtime patches, zero BOLT, no `-rdynamic`, stripped `LD_PRELOAD`/`LD_LIBRARY_PATH`, Linux 2 MiB ELF alignment only).
- Never calls `enableInitializersExecution`; loads pinned base imports once with `loadExts := false`, `plugins := #[]`, `trustLevel := 0`; reads stdin via cap-bounded `readLineBounded` (storage proportional to line length up to `maxFrameBytes`) and prechecks JSON size, nesting depth, and numeric literals before parsing.
- Enforces five checks in sequence on every candidate delta:
  1. **Structural prevalidation (fail-fast)**: Validate JSON/DAG bounds, reject key mismatches, duplicate declarations, base-name collisions, malformed inductive families, and non-inductive dependency cycles before target lookup.
  2. **Policy & pre-replay screening**: Verify matching `spec_digest`; reject forbidden compiler attributes (`implemented_by`, `extern`, `csimp`, `init`, `builtin_init`, `export`), `axiom`, `quot`, `unsafe`, `partial`, disallowed `opaque`, and direct or base-transitive references to `Lean.reduceBool`, `Lean.reduceNat`, `Lean.ofReduceBool`, `Lean.ofReduceNat`, `Lean.trustCompiler`, or `sorryAx` before `addDeclCore` executes.
  3. **Kernel replay**: Reset the C++ kernel thread-local heartbeat counter (`lean::reset_heartbeat()`) and replay all delta declarations onto a fresh branch of immutable `baseKEnv` via `Kernel.Environment.addDeclCore`, verifying exact two-way set and structural equality on every kernel-generated constant (including nested auxiliary recursors).
  4. **Specification matching**: Check exact name, kind, `levelParams`, and structural `Expr` equality (`exprStructEq`) for all targets, `open_holes`, and locked declarations against `TargetRegistry`.
  5. **Complete closure & axiom allowlist**: Traverse the full reachable type + value dependency graph (with an in-place Tarjan SCC cache for base constants) and confirm every terminal axiom matches its pinned base identity in the allowlist (default: `{propext, Quot.sound, Classical.choice}`).

---

## Quickstart

### Build the RL Binaries

Local build (macOS or Linux):

```bash
./lean_rl/build.sh
```

Linux production build with strict TCB split (100% stock Tier 2 & Register, optional custom C++ overlay and BOLT on Tier 1 only, gated by stock-vs-turbo export byte parity):

```bash
./lean_rl/build_turbo_rl.sh \
  --stock-sysroot <stock-lean-sysroot> \
  [--tier1-sysroot <overlay-sysroot>] \
  [--bolt] [--mathlib-dir <path/to/mathlib4>] [--dynlib-so <path/to/tactics.so>]
```

### Register a Problem & Check Candidates

```bash
# 1. Start the server (set LEAN_RL_ADMIN_KEY in production)
LEAN_RL_ADMIN_KEY=secret-admin-key LEAN_RL_BASE_IMPORTS=Init \
  python3 -m server

# 2. Register a challenge problem
curl -sS -X POST http://127.0.0.1:8000/rl/register \
  -H 'Content-Type: application/json' \
  -H 'X-RL-Admin-Key: secret-admin-key' \
  -d '{
    "problem_id": "add_comm_demo",
    "challenge_code": "theorem add_comm_demo (a b : Nat) : a + b = b + a := by sorry"
  }'

# 3. Check candidate proofs
curl -sS -X POST http://127.0.0.1:8000/rl/check \
  -H 'Content-Type: application/json' \
  -d '{
    "problem_id": "add_comm_demo",
    "candidates": [
      {"id": "c1", "code": "theorem add_comm_demo (a b : Nat) : a + b = b + a := Nat.add_comm a b"},
      {"id": "c2", "code": "theorem add_comm_demo (a b : Nat) : a + b = b + a := by sorry"}
    ]
  }'
```

---

## HTTP API & Outcomes

| Endpoint | Auth | Purpose |
|---|---|---|
| `POST /rl/register` | `LEAN_RL_ADMIN_KEY` | Compile and register a problem from `challenge_code` or precompiled `spec` (`overwrite=false`, `allow_def_holes=false` by default). |
| `GET /rl/targets` | `LEAN_SERVER_API_KEY` | List summaries of registered problems. |
| `GET /rl/targets/{problem_id}` | `LEAN_SERVER_API_KEY` | Fetch summary and `spec_digest` for one problem. |
| `DELETE /rl/targets/{problem_id}` | `LEAN_RL_ADMIN_KEY` | Delete a problem and propagate `unregister_target` to Tier-2 workers. |
| `POST /rl/check` | `LEAN_SERVER_API_KEY` | Evaluate a batch of candidates (`1..512`) with per-item fault isolation. Optional `expected_spec_digest` returns `409` on mismatch. |

`LEAN_RL_ADMIN_KEY` is accepted via `X-RL-Admin-Key` or `Authorization: Bearer ...` and falls back to `LEAN_SERVER_API_KEY` if unset.

### Per-Item Outcome Taxonomy (`status`)

| `status` | `verified` | `reward` | Meaning |
|---|---:|---:|---|
| `accepted` | `true` | `1.0` | Passed Tier-2 kernel replay, target/locked-def match, complete closure, and identity axiom allowlist. |
| `rejected` | `false` | `0.0` | Mathematical or policy rejection (elaboration error, `sorry`, type/body mismatch, disallowed axiom/decl/attr/import/option). |
| `invalid_export` | `false` | `0.0` | Malformed, oversized, deep, cyclic, truncated, duplicate, base-colliding, or unresolved export / wire-frame violation. |
| `resource_limit` | `false` | `0.0` | Timeout, heartbeat limit, recursion-depth limit, or RSS/OOM cap. |
| `cancelled` | `false` | `0.0` | Request cancelled or client disconnected. |
| `infra_error` | `false` | `0.0` | Queue timeout, worker spawn failure, or Tier-2 unavailable after bounded retry (fail-closed). |

---

## Deployment Flags & Metrics

### Key Environment Variables

| Variable | Default | Description |
|---|---|---|
| `LEAN_RL_ENABLED` | `1` | Enable or disable `/rl/*` endpoints and worker pools (`0` disables). |
| `LEAN_RL_ADMIN_KEY` | unset | Admin key protecting `POST /rl/register` and `DELETE /rl/targets/{id}` (falls back to `LEAN_SERVER_API_KEY`). |
| `LEAN_RL_BASE_IMPORTS` | `Mathlib` if present else `Init` | Comma-separated pinned base imports loaded once by all RL workers. |
| `LEAN_RL_BWRAP` | auto (`1` on Linux if `bwrap` installed) | Fail-closed `bwrap` sandbox for Tier 1 (`1` requires `bwrap`, `0` disables). Also honors `LEAN_RL_REQUIRE_BWRAP=1`. |
| `LEAN_RL_ALLOW_RAW_EXPORT` | `0` | Allow direct `raw_export` submissions to Tier 2 (keep `0` in production; enable only for testing/auditing). |
| `LEAN_RL_REQUIRE_SPEC_DIGEST` | `0` | When `1`, every `POST /rl/check` must supply a matching `expected_spec_digest`. |
| `LEAN_RL_TIER1_WORKERS` / `LEAN_RL_TIER2_WORKERS` | `4..8` / `2..4` | Maximum warm worker counts per tier (prewarm controlled by `LEAN_RL_PREWARM_TIER1` / `LEAN_RL_PREWARM_TIER2`, default `2`). |
| `LEAN_RL_TIER1_ONE_SHOT` | `0` | Retire every Tier-1 worker after a single check when `1`. |
| `LEAN_RL_TIER1_MAX_RSS_MB` | `4096` (Mathlib) / `1536` (Init) | Per-worker private-anonymous RSS cap (MiB) enforced by the Tier-1 watchdog. |
| `LEAN_RL_QUEUE_TIMEOUT_S` / `LEAN_RL_STARTUP_TIMEOUT_S` | `20.0` / `90` | Pool queue wait timeout and worker startup timeout (seconds). |
| `LEAN_RL_STOCK_SYSROOT` | pinned stock toolchain | Stock Lean sysroot used for Tier 2 and Register (and mounted read-only inside `bwrap`). |
| `LEAN_RL_TIER1_SYSROOT` / `LEAN_RL_TIER1_LD_PRELOAD` | unset | Optional isolated Lean C++ overlay sysroot / `LD_PRELOAD` applied to Tier 1 only. |
| `LEAN_RL_PRECOMPILED_SO` | unset | Colon-separated native tactics `.so` paths loaded into Tier 1 via `--load-dynlib`. |
| `LEAN_RL_PREFIX_CACHE_DOCS` / `LEAN_RL_PREFIX_CACHE_RSS_MB` | `8` / `1400` | Tier-1 sound prefix-cache capacity and RSS trim threshold (`LEAN_RL_PROFILE=strict` forces `0`). |
| `LEAN_RL_USE_HUGETEXT` / `LEAN_RL_HUGETEXT_DIR` | `1` / `/opt/leanhuge` | Auto-discover verified staged binaries (`leancheck_*` + `.src_b2b`); override individually via `LEAN_RL_{TIER1,TIER2,REGISTER}_BIN`. |

### Observability (`GET /metrics`)

Exposed in both JSON and Prometheus formats:
- `tier1_accepted_tier2_rejected_total` — **reward-hacking alarm** incremented whenever a Tier-1 pass is rejected by Tier 2.
- `kimina_rl_checks_total{status="..."}`, `kimina_rl_tier1_fast_rejects_total`, `kimina_rl_tier2_checks_total`, `kimina_rl_tier2_respawns_total`, `kimina_rl_protocol_violations_total`, `kimina_rl_registered_targets`, `kimina_rl_tier1_ready`, `kimina_rl_tier2_ready`.

---

## Verification

Run unit tests and the 28-case adversarial exploit suite locally (`LEAN_RL_ALLOW_RAW_EXPORT=1` lets the suite's crafted raw-export attacks exercise Tier 2 directly; keep `0` in production):

```bash
PYTHONPATH=tests:. python3 -m unittest tests/test_rl_checker.py tests/test_header_parser.py -v

LEAN_RL_ALLOW_RAW_EXPORT=1 LEAN_RL_BWRAP=0 LEAN_RL_BASE_IMPORTS=Init \
  python3 verify/rl_exploit_suite.py \
  --asgi server.main:app \
  --repo-dir . \
  --header-mode init
```
