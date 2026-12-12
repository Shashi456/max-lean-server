# Warm Two-Tier RL Checker (`rl-checker`)

Isolated, warm two-tier Lean 4 proof verification service for RL training on `max-lean-server`, inspired by [LeanstralSafeVerify](https://github.com/mistralai/LeanstralSafeVerify) and Lean `v4.35` `lake comparator`.

Candidate proof code is elaborated in sandboxed **Tier-1** workers and exported as a compact kernel-constant delta (`lean_rl_delta/1`). Only a separate **Tier-2** stock Lean kernel daemon—running without an interpreter, without environment extensions, and without candidate metaprogramming—can issue `accepted` (`reward = 1.0`). Infrastructure faults, cancellations, and stale-spec races return `reward = null` (`reward_eligible = false`) so RL advantage estimators never confuse verifier infrastructure noise with a failed proof.

---

## Architecture & Strict TCB Split

```text
Admin ──▶ POST /rl/register ──▶ leancheck_register (100% stock Lean)
                                        │ compiles spec once (autoImplicit=false)
                                        ▼
                                 TargetRegistry  (version-fenced + optional disk store)
                                        │ syncs spec_digest + revision + locked_defs + targets
                                        ▼
RL    ──▶ POST /rl/check ──▶ Broker (server/rl_workers.py: admission cap + Bounded-LPT)
                                  │
                    ┌─────────────┴─────────────┐
                    ▼                           ▼
         Tier-1: leancheck_tier1      Tier-2: leancheck_tier2
         (UNTRUSTED, sandboxed)       (TRUSTED TCB: 100% stock Lean C++)
         • fail-closed Linux bwrap    • supportInterpreter=false, loadExts=false
         • dedicated result/cancel pipes • trustLevel=0, initializers OFF
         • prefix reuse + native .so  • no C++ runtime patches, no BOLT
         • optional C++ overlay/BOLT  • replays delta onto immutable baseKEnv
                    │                           │
                    └─── lean_rl_delta/1 ──────▶│──▶ accepted (1.0) | rejected (0.0) | infra_error (null)
```

### 1. Phased TCB Startup & Version-Fenced Target Registry (`server/rl_registry.py` + `leancheck_register`)
- **Phased boot (`RLServiceState`)**: `UNSTARTED -> BOOTING_TCB -> BOOTING_POOLS -> READY -> DRAINING -> STOPPED`. Stock `leancheck_register` and an anchor `leancheck_tier2` boot first to freeze the verified `env_id` (`lean_version`, `lean_githash`, binary SHA-256s, and `.olean`/`.olean.private`/`.olean.server` closure digest) before any Tier-1 worker launches.
- Compiles each trusted challenge once against pinned base imports (`autoImplicit = false`, `Elab.async = false`, `debug.skipKernelTC = false`) with strict option value typing and canonicalized `allowed_axioms` sorted into `spec_digest` (`b2b128:...`).
- Guards `register_problem`, `delete_problem`, cold-miss disk hydration, and shutdown under a single `_reg_lock` with monotonic `revision` and `ProblemState (ACTIVE | SUPERSEDED | DELETED)` so deleted or overwritten problems can never be re-installed onto Tier-2 by in-flight checks.
- Locks the full transitive closure of challenge declarations and target-type dependencies (`private def`, `inductive`, constructors, recursors including nested auxiliary recursors, and statement-referenced `.match_*`).
- Optional atomic persistence via `LEAN_RL_REGISTRY_DIR` (`<problem_id>.json` and content-addressed `<spec_digest>.json`) hydrated automatically on boot and via cold-miss pull-through.

### 2. Tier 1 — Sandboxed Warm Elaborator (`lean_rl/LeanRL/Tier1.lean`, `leancheck_tier1`)
- Warm NDJSON worker that loads base imports once (`--leak-env`), resets both `IO.setNumHeartbeats 0` and C++ `lean::reset_heartbeat()` before every check, runs synchronous elaboration with deferred single-threaded RC teardown after response flush, and communicates over a dedicated OS-allocated result pipe (`--result-fd`) plus a non-blocking cooperative cancel pipe (`--cancel-fd`) backed by a bounded pending-cancel ring.
- Isolated inside fail-closed Linux `bwrap` (`--unshare-net --unshare-pid`), pinned to explicit worker CPUs captured before orchestrator CPU-0 pinning (`CpuPlan`), assigned elevated `oom_score_adj` (`+800` vs `+300` on Tier-2/Register), and guarded by an off-loop `RssAnon` child-tree RSS watchdog.
- Worker taint retirement is driven strictly by Lean's monotonic AST `tainted` and `dirty` flags (never by comment text), and expected policy violations (forbidden compiler attributes, candidate `axiom`/`unsafe`/`partial`/disallowed `opaque`/`Lean.ofReduceBool`) are fast-rejected at Tier 1.

### 3. Tier 2 — Trusted Stock Kernel Replay Daemon (`lean_rl/LeanRL/Tier2.lean`, `leancheck_tier2`)
- **Strict TCB Split**: Built **exclusively from 100% unmodified stock upstream Lean C++** (`supportInterpreter = false`, zero C++ runtime patches, zero BOLT, no `-rdynamic`, stripped `LD_PRELOAD`/`LD_LIBRARY_PATH`, verified sidecar `.src_b2b` required for any HugeText binary).
- Enforces five checks in sequence on every candidate delta:
  1. **Structural prevalidation (fail-fast)**: Validate JSON/DAG bounds (`maxDepth = 2048` with explicit `depth_limit_exceeded` reasons, non-empty `decls`, strict option typing, truncated-EOF `'T'` detection), reject key mismatches, duplicate declarations, base-name collisions, malformed inductive families, and non-inductive dependency cycles.
  2. **Policy & transitive pre-replay screening**: Verify matching `spec_digest`; reject forbidden compiler attributes, `axiom`, `quot`, `unsafe`, `partial`, disallowed `opaque`, and direct or **base-transitive** references to non-axiom `Lean.reduceBool` / `Lean.reduceNat` as well as `Lean.ofReduceBool`, `Lean.ofReduceNat`, `Lean.trustCompiler`, and `sorryAx` before `addDeclCore` executes (using a bounded 65,536-entry Tarjan base reachability cache).
  3. **Kernel replay**: Reset C++ `lean::reset_heartbeat()` and replay all delta declarations onto immutable `baseKEnv` via `Kernel.Environment.addDeclCore`, verifying exact two-way set and structural equality on every kernel-generated constant.
  4. **Specification & polarity matching**: Check exact name, kind, `levelParams`, and structural `Expr` equality (`ComparisonResult`: `eq | neq | budgetExceeded`) for all targets, `open_holes`, and locked declarations; when `allow_negation = true`, accepts both `Not P` and `P → False` and reports `matched_polarities` (`"positive"` vs `"negative"`).
  5. **Complete closure & axiom allowlist**: Verify every reachable axiom matches its pinned base identity in `allowed_axioms` and emit `tier2_heartbeats`.

---

## Quickstart

### Build the RL Binaries

Local build (macOS or Linux, including `-Wall -Wextra -Werror` C ABI verification):

```bash
./lean_rl/build.sh
```

Linux production build with strict TCB split (stock githash verification, positive + forged-proof negative Tier-2 gates, and content-addressed `/opt/leanhuge/<b2b16>/<name>` staging):

```bash
./lean_rl/build_turbo_rl.sh \
  --stock-sysroot <stock-lean-sysroot> \
  [--tier1-sysroot <overlay-sysroot>] \
  [--bolt] [--mathlib-dir <path/to/mathlib4>] [--dynlib-so <path/to/tactics.so>]
```

---

## HTTP API & Scoring Contract

| Endpoint | Auth | Purpose |
|---|---|---|
| `POST /rl/register` | `LEAN_RL_ADMIN_KEY` | Compile and register a problem from `challenge_code` or precompiled `spec` (`overwrite=false`, `allow_def_holes=false` by default). |
| `GET /rl/targets` | `LEAN_SERVER_API_KEY` | List summaries of active registered problems. |
| `GET /rl/targets/{problem_id}` | `LEAN_SERVER_API_KEY` | Fetch summary, `revision`, and `spec_digest` for one problem (pulling through `LEAN_RL_REGISTRY_DIR` on cold miss). |
| `DELETE /rl/targets/{problem_id}` | `LEAN_RL_ADMIN_KEY` | Tombstone a problem (`DELETED`), remove from disk persistence, and flush `unregister_target` across Tier-2 workers. |
| `POST /rl/check` | `LEAN_SERVER_API_KEY` | Evaluate a batch of candidates (`1..2048`) with per-item fault isolation, optional `X-Idempotency-Key` replay cache, HTTP `429` + `Retry-After` queue backpressure, and HTTP `503` during graceful drain. |

### Per-Item Outcome Taxonomy (`RLCheckItemResult`)

| `status` | `verified` | `reward` | `reward_eligible` | `retryable` | `limit_kind` | Meaning |
|---|---:|---:|---:|---:|---|---|
| `accepted` | `true` | `1.0` | `true` | `false` | `null` | Passed Tier-2 kernel replay, target/locked-def match, complete closure, and identity axiom allowlist. |
| `rejected` | `false` | `0.0` | `true` | `false` | `null` | Mathematical or policy rejection (elaboration error, `sorry`, type/body mismatch, disallowed axiom/decl/attr/import/option). |
| `invalid_export` | `false` | `0.0` | `true` | `false` | `null` | Malformed, empty, oversized, deep, cyclic, truncated, duplicate, base-colliding, or unresolved delta export. |
| `resource_limit` | `false` | `0.0` | `true` | `false` | `"heartbeats" \| "rec_depth" \| "wall_clock" \| "memory"` | Candidate exhausted heartbeats, recursion depth, replay/elaboration wall-clock timeout, or RSS/OOM cap. |
| `infra_error` | `false` | `null` | `false` | `true` | `null` | Worker crash (`SIGSEGV`/`SIGTERM`/unexpected EOF), queue timeout, Tier-2 spec-sync timeout, or spawn failure. Must be dropped/retried, never scored as `0.0`. |
| `cancelled` | `false` | `null` | `false` | `true` | `null` | Request cancelled or client disconnected. |
| `stale_spec` | `false` | `null` | `false` | `false` | `null` | Target problem was concurrently overwritten or deleted while the candidate was in flight. |

Each item also includes cryptographic attribution fields (`source_sha256`, `delta_sha256`, `matched_polarities`, `tier1_actual_heartbeats`, `tier1_reused_heartbeats`, `tier2_heartbeats`, and optional HMAC-SHA256 `receipt` when `LEAN_RL_RECEIPT_KEY` is set).

---

## Deployment Flags & Metrics

### Key Environment Variables

| Variable | Default | Description |
|---|---|---|
| `LEAN_RL_ENABLED` | `1` | Enable or disable `/rl/*` endpoints and worker pools (`0` disables). |
| `LEAN_RL_ADMIN_KEY` | unset | Admin key protecting `POST /rl/register` and `DELETE /rl/targets/{id}` (falls back to `LEAN_SERVER_API_KEY`). |
| `LEAN_RL_BASE_IMPORTS` | `Mathlib` if present else `Init` | Comma-separated pinned base imports loaded once by all RL workers. |
| `LEAN_RL_BWRAP` | fail-closed on Linux | Linux requires `bwrap` unless `LEAN_RL_INSECURE_NO_SANDBOX=1` or `LEAN_RL_BWRAP=0` is explicitly set. Reported via `sandbox_active` in `/health` and `/health/ready`. |
| `LEAN_RL_INSECURE_NO_SANDBOX` | `0` | Explicit opt-out required on Linux hosts without `bwrap` when `LEAN_RL_BWRAP` is unset. |
| `LEAN_RL_REGISTRY_DIR` | unset | Directory for atomic content-addressed problem persistence (`<problem_id>.json` & `<spec_digest>.json`) hydrated on boot and cold miss. |
| `LEAN_RL_RECEIPT_KEY` | unset | HMAC-SHA256 secret key enabling signed per-candidate `receipt` objects (`verify_rl_receipt`). |
| `LEAN_RL_QUARANTINE_DIR` | unset | Directory for bounded forensic JSON bundles written on genuine Tier-1/Tier-2 soundness disagreements (alongside retiring the originating Tier-1 worker). |
| `LEAN_RL_MAX_QUEUED_CANDIDATES` / `LEAN_RL_MAX_QUEUED_BYTES` | `4096` / `268435456` | Global in-flight admission limits; excess requests receive HTTP `429` with `Retry-After`. |
| `LEAN_RL_DRAIN_TIMEOUT_S` | `30.0` | Maximum seconds `begin_drain()` waits for active batches before worker teardown on shutdown. |
| `LEAN_RL_TIER1_WORKERS` / `LEAN_RL_TIER2_WORKERS` | `4..8` / `2..4` | Maximum warm worker counts per tier (`LEAN_RL_PREWARM_TIER1` / `LEAN_RL_PREWARM_TIER2`, default `2`). |
| `LEAN_RL_TIER1_MAX_RSS_MB` / `LEAN_RL_TIER2_MAX_RSS_MB` | `4096` (Mathlib) / `1536` (Init) | Per-worker private-anonymous RSS caps (MiB) enforced off-loop by the child-tree RSS watchdog. |
| `LEAN_RL_ALLOW_RAW_EXPORT` | `0` | Allow direct `raw_export` submissions to Tier 2 (keep `0` in production; enable only for testing/auditing). |
| `LEAN_RL_USE_HUGETEXT` / `LEAN_RL_HUGETEXT_DIR` | `1` / `/opt/leanhuge` | Auto-discover verified content-addressed (`/opt/leanhuge/<b2b16>/<name>`) or flat binaries requiring a valid two-digest `.src_b2b` sidecar. |

### Observability (`GET /metrics`)

Exposed in both JSON and Prometheus formats:
- `tier1_accepted_tier2_rejected_total` / `kimina_rl_tier1_tier2_soundness_disagreements_total` — **soundness disagreement alarm** incremented only on genuine kernel/exporter disagreements (separate from `kimina_rl_tier2_policy_rejects_total`).
- `kimina_rl_sandbox_active`, `kimina_rl_queued_candidates`, `kimina_rl_backpressure_rejects_total`, `kimina_rl_quarantined_total`, `kimina_rl_checks_total{status="..."}`, `kimina_rl_tier1_fast_rejects_total`, `kimina_rl_tier2_checks_total`, `kimina_rl_tier2_respawns_total`, `kimina_rl_protocol_violations_total`, `kimina_rl_registered_targets`, `kimina_rl_tier1_ready`, `kimina_rl_tier2_ready`.

---

## Verification

Run build, unit tests, and the 28-case adversarial exploit suite locally:

```bash
./lean_rl/build.sh

python3 -m unittest discover -s tests -v

LEAN_RL_ALLOW_RAW_EXPORT=1 LEAN_RL_BWRAP=0 LEAN_RL_BASE_IMPORTS=Init \
  python3 verify/rl_exploit_suite.py \
  --asgi server.main:app \
  --repo-dir . \
  --header-mode init
```
