# max-lean-server

> **Starts from [Kimina Lean Server](https://github.com/project-numina/kimina-lean-server)** (`project-numina/kimina-lean-server`, MIT) and keeps full wire compatibility with `kimina-client` (`/api/check`, `/verify`, `/health`).
> **Takes architectural and verification-security inspiration from Mistral AI's [LeanstralSafeVerify](https://github.com/mistralai/LeanstralSafeVerify)** (`mistralai/LeanstralSafeVerify`, Apache-2.0) and [SafeVerify](https://github.com/GasStationManager/SafeVerify).

`max-lean-server` is a high-throughput, liveness-first Lean 4 + Mathlib verification server for `pass@k` evaluation, agentic provers, autoformalization sweeps, and RL rollouts. It runs a compiler-exact header router and content cache over a pre-warmed, topology-pinned pool of patched (or stock) Lean `repl` workers.

**Measured against unmodified Kimina (`fb2393d`) on a 48-core / 96-thread AMD EPYC 9B45 (Zen 5, 366 GiB RAM, Lean `v4.34.0-rc1`):**
- **17.9×** fast-proof throughput (65 → 1,168 proofs/s) and **34.0×** peak batch throughput (`bs=96`: 9.8 → 332.5 proofs/s)
- **29.9×** lower median latency (706 → 23.6 ms) and **62.2×** cached/deduped throughput (**3,551 proofs/s** via L1 cache + singleflight)
- **161×** faster first call on `import Mathlib` + `import Aesop` (2,527 → 15.7 ms)
- **200×** throughput under mixed adversarial load (4.8 → 965 req/s)
- **68/68** soundness, isolation, resilience, security & cache gates passing + **72/72 (100.0%)** exact differential conformance against cold `lake env lean`

---

## Quickstart

### Single toolchain

```bash
git clone https://github.com/Shashi456/max-lean-server.git && cd max-lean-server
cp .env.example .env                        # set LEAN_SERVER_LEAN_VERSION (e.g. v4.34.0-rc1)
bash scripts/setup.sh                       # elan + repl + fast-path patch + Mathlib cache + .venv
.venv/bin/python -m server                  # listens on 127.0.0.1:8000; /health returns 200 once warm

curl -s localhost:8000/health | jq .status  # "ok"
curl -s localhost:8000/api/check -H 'content-type: application/json' -d '{
  "snippets": [{"id": "t1", "code": "import Mathlib\ntheorem t (n : ℕ) : n + 0 = n := by simp"}],
  "timeout": 60
}'
```

### Production (`systemd`)

```bash
sudo bash scripts/setup_os.sh               # THP=madvise, kimina-lean.slice (MemoryMax), page-cache warm
sudo cp deploy/systemd/kimina-lean.slice deploy/systemd/kimina-lean-server.service /etc/systemd/system/
sudo systemctl daemon-reload && sudo systemctl enable --now kimina-lean-server
```

### Multi-toolchain hosting on one machine

```bash
# Example /etc/kimina-lean/v4_28.env:
#   LEAN_SERVER_LEAN_VERSION=v4.28.1
#   LEAN_SERVER_PORT=8028
#   LEAN_SERVER_CPU_LIST=32-47,80-95
sudo cp deploy/systemd/kimina-lean@.service /etc/systemd/system/
sudo systemctl enable --now kimina-lean@v4_28 kimina-lean@v4_34
```

Place Caddy or nginx in front (e.g. `handle_path /v4.28/* { reverse_proxy 127.0.0.1:8028 }`) so each client uses a standard base URL.

---

## Benchmarks

Host: AMD EPYC 9B45 (48C/96T Zen 5, 366 GiB RAM, Debian 13, Linux 6.12, Lean/Mathlib `v4.34.0-rc1`).
Suite: `bench/run_bench.py`, `profile=standard`, `seed=42`, uncached (`X-Bypass-Cache: 1`), 100% ground-truth verdict match on every step.

| Step | Optimization | Headline A+B @ c=48 (p/s) | Tier A fast (p/s) | p50 (ms) | p99 (ms) | Peak conc. (p/s @ c) | Batch bs=96 (p/s) | PSS/worker (MiB) |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| 0 | Unmodified Kimina (`fb2393d`) | 57.1 | 65.2 | 705.6 | 1,041.3 | 58.1 @ 48 | 11.0 | 577 |
| 1 | Direct `repl` exec, `LEAN_SYSROOT`, 1 Lean thread | 58.8 | 63.5 | 681.8 | 933.4 | 65.1 @ 48 | 22.0 | 581 |
| 2 | `uvloop` + `httptools` + `orjson`, zero-poll IPC | 47.8¹ | 36.8¹ | 36.2 | 2,520.5¹ | 211.6 @ 32 | 182.0 | 568 |
| 3 | Pinned pre-warmed pool, exact header router, Zen 5 topology | 344.1 | 1,127.9 | 24.2 | 321.6 | 465.2 @ 96 | 320.3 | 501 |
| 4 | REPL fast path (`ndjson`, `ephemeral`, `leak-env`) | 346.4 | 1,126.9 | 25.8 | 317.8 | **554.4 @ 96** | 266.1 | 473 |
| 5 | THP `madvise` + mimalloc tuning, 88 workers, cgroup slice | 346.4 | 1,149.8 | 24.3 | 322.3 | 427.2 @ 128 | 274.5 | **462** |
| 6 | O(1) standby swap, fast lane, `rid` anti-spoof, closure routing | 346.1 | **1,168.3** | **23.6** | 321.9 | 420.0 @ 96 | 331.4 | 477 |
| 7 | L1 cache + singleflight, telemetry, production `systemd` | 343.6 | 1,104.2 | 27.6 | 320.7 | 432.7 @ 96 | **332.5** | 474 |

¹ Step 2 removed Kimina's 100 ms poll quantization, exposing queuing tails in stock Kimina's unpinned pool (fixed in Step 3).
² On a strictly separate cached/deduplicated workload (`tier_cached`: 240 requests over 12 proofs), Step 7 reaches **3,551.1 proofs/s (62.2× vs Step 0)** at `p50=11.9 ms`, `p95=15.9 ms` (`100%` hit rate; `0` accidental hits across `1,367` uncached requests).

**Real-workflow, security & differential verification (`verify/verify_suite.py`, `verify/differential_conformance.py`):**

| Scenario | Stock Kimina | max-lean-server |
|---|---:|---:|
| First call on `import Mathlib` + `import Aesop` (`pass@32` / agents) | 2,527 ms³ | **15.7 ms** |
| Mixed adversarial stress (120 requests @ c=32) | 4.8 req/s | **961–965 req/s** |
| Fast proofs while `maxHeartbeats 0` infinite loops run | 6,272 ms | **p50 23–25 ms** |
| Mixed-header Tier C (strict exact narrow `Mathlib.*` imports) | 3.6 p/s³ | **31.0 p/s** (exact) |
| Soundness, isolation, resilience, workflow, security & cache suite | 52/58 | **68/68** (`58/58` core + `10/10` workflow/cache) |
| Cold `lake env lean` differential oracle (72 diverse & graduate proofs) | — | **72/72 (100.0%)** verdict, severity & line parity (`8.6×` uncached / `392×` cached) |

³ Measured under strict exact-import routing (stock Kimina silently rewrote narrow imports).

![Throughput](assets/graphs/01_throughput_progression.png)
![Latency](assets/graphs/02_latency_progression.png)
![Memory](assets/graphs/03_memory_efficiency.png)
![Concurrency](assets/graphs/04_concurrency_scaling.png)
![Summary](assets/graphs/05_dashboard_summary.png)

> [!TIP]
> Real-world sweep speed is bounded by client in-flight concurrency (`throughput = in_flight / latency`). Send all `k` candidates for a theorem in one `snippets[]` batch or scale client concurrency up to `GET /health` → `capacity.workers.tier1.target`.

---

## API

| Endpoint | Description |
|---|---|
| `POST /api/check` | Kimina v2: `{"snippets": [{"id", "code"}], "timeout", "debug", "reuse", "infotree"}` plus optional `options`, `import_policy` (`"exact"` \| `"promote_mathlib"`), `bypass_cache`. |
| `POST /verify`, `POST /one_pass_verify_batch` | Kimina v1: `{"codes": [{"custom_id", "proof"\|"code"}], "timeout", "infotree_type", "disable_cache"}`. |
| `GET /health`, `/health/live`, `/health/ready`, `/api/info` | Readiness (503 while starting/draining), version pins (`pins.fingerprint`), probed REPL capabilities, and pool capacity. |
| `GET /metrics` | Prometheus metrics (cumulative latency histograms, pool, cache, exit reasons, build info); `?format=json` for JSON. |
| `GET /debug/workers`, `GET /debug/requests` | Live worker states and 16k in-memory request trace ring (auth required off loopback). |

Every check response carries `X-Leanpool-Fingerprint`, `X-Lean-Version`, `X-Cache-Status` (`HIT`/`MISS`/`BYPASS`), and `Server-Timing`. With `debug: true`, `diagnostics` includes deterministic `heartbeats` and `cpu_ms`.

---

## Configuration

See **[`FLAGS.md`](FLAGS.md)** for the full table of always-on wins and operator tradeoff flags. Key knobs:

| Flag | Default | Purpose |
|---|---|---|
| `LEAN_SERVER_PROFILE` | `throughput` | `repro` clamps all workers to physical cores only (`SMT=off`) for load-invariant paper timing |
| `LEAN_SERVER_DEFAULT_OPTIONS` | `""` | `from-lakefile` applies project `leanOptions` (e.g. `autoImplicit=false`) with zero line shift |
| `LEAN_SERVER_HEADER_ALIAS` | `mathlib-first-closure` | `off` disables Tier-1 `Mathlib`-first closure aliasing |
| `LEAN_SERVER_CACHE_ENABLED` / `LEAN_SERVER_SINGLEFLIGHT` | `1` / `1` | Independently toggle L1 result cache and in-flight coalescing (`X-Bypass-Cache: 1` per request) |
| `LEAN_SERVER_API_KEY` | unset | Constant-time Bearer auth (required whenever exposing off `127.0.0.1`) |
| `LEAN_SERVER_USE_BWRAP` | `0` | `1` runs workers inside a `bubblewrap` network/filesystem sandbox |

---

## Portability & Security

- **Lean-version portable**: Every REPL fast path (`--ndjson`, `ephemeral`, `--leak-env`, `rid` anti-spoofing, `heartbeats`) is behaviorally probed at startup and degrades cleanly to unmodified `leanprover-community/repl` across Lean `v4.15`–`v4.35+`.
- **Liveness first**: One crashing or timed-out proof is isolated to its snippet and PGID-killed with O(1) standby replacement; healthy sibling proofs in a batch continue uninterrupted.
- **Security**: Binds to `127.0.0.1` by default, blocks direct-FD `/dev/stdout` frame forging via per-request `rid` nonces, and ships hardened `systemd` units (`NoNewPrivileges`, `IPAddressDeny=any`, `ReadOnlyPaths` on toolchains/`.olean`s). Lean elaboration executes arbitrary metaprograms (`#eval`, `run_elab`); never expose unauthenticated, and pair with an out-of-process kernel replay checker (e.g. `LeanstralSafeVerify` / `lake comparator`) for adversarial RL reward scoring.

---

## Repository Layout

```text
server/          FastAPI/uvloop server, header parser, pool manager, cache, telemetry, runtime helpers
client/          Bundled kimina_client models for standalone installs
repl_patches/    Combined portable REPL patch (ndjson, ephemeral, leak-env, rid, heartbeats) + apply script
scripts/         setup.sh, setup_os.sh, restart_server.sh
deploy/systemd/  kimina-lean.slice, kimina-lean-server.service, kimina-lean@.service
tests/           Unit and E2E server/runtime tests
bench/           Benchmark harness, workloads, results ledger, plotting
verify/          Soundness, isolation, resilience, workflow & differential verification suite
assets/graphs/   Step 0 -> Step 7 progression charts
FLAGS.md         Pure wins vs. operator/research tradeoff flags
```

---

## License & Acknowledgements

- **Server & tooling**: MIT License ([`LICENSE`](LICENSE)), starting from [Kimina Lean Server](https://github.com/project-numina/kimina-lean-server) (Project Numina, MIT).
- **REPL patches**: Apache-2.0, extending [leanprover-community/repl](https://github.com/leanprover-community/repl) (Scott Morrison & contributors).
- **Verification design inspiration**: [Mistral AI LeanstralSafeVerify](https://github.com/mistralai/LeanstralSafeVerify), [SafeVerify](https://github.com/GasStationManager/SafeVerify), and [Comparator](https://github.com/leanprover/comparator).
