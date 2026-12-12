"""Comprehensive sandboxed unit & E2E test suite for `max-lean-server` (`server/`)."""

from __future__ import annotations

import ast
import asyncio
import hashlib
import io
import json
import os
from pathlib import Path
import py_compile
import re
import stat
import statistics
import sys
import tempfile
import time
import tokenize
from typing import Any
import unittest

import _shims
_shims.bootstrap_paths_and_shims()

REPO_ROOT = _shims.REPO_ROOT

import httpx  # noqa: E402
from kimina_client import Snippet  # noqa: E402
from server.lean_env import (  # noqa: E402
    CpuTopologyPlan,
    DEFAULT_MIMALLOC_ENV,
    ReplCapabilities,
    ReplLaunchSpec,
    compute_workspace_fingerprint,
    get_repl_launch_spec,
    resolve_hugetext_path,
)
from server.main import create_app, resolve_static_health_pins  # noqa: E402
from server.manager import (  # noqa: E402
    _ENV0_HYDRATION_PROBE,
    Manager,
    extract_prefix_hashes,
    predict_snippet_cost,
)
from server.repl import Repl  # noqa: E402
from server.routers.check import _await_with_disconnect  # noqa: E402
from server.settings import Environment, Settings  # noqa: E402

MOCK_REPL = """#!{python}
import json, os, sys, threading, time

args = sys.argv[1:]
ndjson = "--ndjson" in args
loaded = [os.path.realpath(args[i + 1]) for i in range(len(args) - 1) if args[i] == "--load-dynlib"]
if "--capabilities" in args:
    print(json.dumps({{
        "repl_capabilities": True, "ndjson": True, "ephemeral": True, "leak_env": True,
        "stats": True, "rid": True, "rid_echo": True, "heartbeats": True,
        "failure_goals": True, "cancel_fd": True, "load_dynlib": True,
        "lean_githash": "deadbeef1234", "loaded_dynlibs": loaded, "failed_dynlibs": [],
        "prefix_cache": os.environ.get("MOCK_PREFIX_CACHE") == "1",
    }}), flush=True)
    sys.exit(0)

cancel_lock = threading.Lock()
cancelled_rids = set()
cfd_raw = os.environ.get("LEAN_REPL_CANCEL_FD", "")
if cfd_raw.isdigit():
    cfd = int(cfd_raw)
    def _watch():
        buf = b""
        while True:
            try:
                ch = os.read(cfd, 4096)
            except OSError:
                break
            if not ch:
                break
            buf += ch
            while b"\\n" in buf:
                ln, buf = buf.split(b"\\n", 1)
                if ln.strip():
                    try:
                        r = json.loads(ln.decode()).get("rid")
                        if r:
                            with cancel_lock:
                                cancelled_rids.add(r)
                    except Exception:
                        pass
    threading.Thread(target=_watch, daemon=True).start()

log_file = os.environ.get("MOCK_LOG_FILE", "")
seen_prefixes = set()
next_env = 0
for ln in sys.stdin:
    if not ln.strip():
        continue
    req = json.loads(ln)
    cmd, rid, base_env = req.get("cmd", ""), req.get("rid"), req.get("env")
    if req.get("stats"):
        out = {{"cmdStatesSize": next_env, "proofStatesSize": 0}}
        if rid:
            out["rid"] = rid
        print(json.dumps(out), flush=True)
        continue
    if log_file:
        with open(log_file, "a", encoding="utf-8") as f:
            f.write(json.dumps({{"pid": os.getpid(), "env": base_env, "ephemeral": bool(req.get("ephemeral")), "cmd_head": cmd[:160]}}) + "\\n")

    if "MOCK_EMPTY_FRAME" in cmd:
        bad = {{"rid": rid}} if rid else {{}}
        print(json.dumps(bad), flush=True)
        continue
    if "MOCK_MESSAGE_ERR" in cmd:
        merr = {{"message": "uncaught exception: empty command scope stack"}}
        if rid:
            merr["rid"] = rid
        print(json.dumps(merr), flush=True)
        continue

    was_cancelled = False
    if "COOP_SLEEP_2S" in cmd:
        dl = time.monotonic() + 2.0
        while time.monotonic() < dl:
            with cancel_lock:
                if rid and rid in cancelled_rids:
                    was_cancelled = True
                    break
            time.sleep(0.005)
    elif "MOCK_PREFIX_WORK" in cmd:
        pfx = cmd.split("theorem ")[0]
        if pfx in seen_prefixes:
            time.sleep(0.003)
        else:
            seen_prefixes.add(pfx)
            time.sleep(0.05)
    elif "SLEEP_80MS" in cmd:
        time.sleep(0.08)
    elif "SLEEP_40MS" in cmd:
        time.sleep(0.04)

    msgs, sorries = [], []
    if "KIMINA_CLOSURE:" in cmd:
        msgs.append({{"severity": "info", "pos": {{"line": 1, "column": 0}}, "data": "KIMINA_CLOSURE:Init,Std,Batteries,Aesop,Mathlib"}})
    elif "MAKE_ERROR_" in cmd:
        tag = [w for w in cmd.split() if w.startswith("MAKE_ERROR_")][0]
        msgs.append({{"severity": "error", "pos": {{"line": 2, "column": 0}}, "data": f"err:{{tag}}"}})
    elif "MAKE_SORRY_" in cmd:
        sorries.append({{"pos": {{"line": 2, "column": 0}}, "endPos": {{"line": 2, "column": 5}}, "goal": "⊢ True"}})

    if base_env is not None and req.get("ephemeral"):
        assigned = base_env
    else:
        assigned = next_env
        next_env += 1
    resp = {{"env": assigned, "messages": msgs, "heartbeats": 500}}
    if sorries:
        resp["sorries"] = sorries
    if rid:
        resp["rid"] = rid
    if was_cancelled:
        resp["cancelled"] = True
    print(json.dumps(resp, separators=(",", ":")), flush=True)
"""


def _write_mock_repl(path: Path) -> Path:
    path.write_text(MOCK_REPL.format(python=sys.executable), encoding="utf-8")
    os.chmod(path, 0o755)
    return path


class TestStep11ServerUpgrades(unittest.IsolatedAsyncioTestCase):
    def setUp(self) -> None:
        self._saved_env = dict(os.environ)
        os.environ.update({"LEAN_SERVER_PIN_ORCHESTRATOR": "0", "LEAN_SERVER_PIN_WORKERS": "0", "LEAN_SERVER_STANDBY_COUNT": "0"})

    def tearDown(self) -> None:
        os.environ.clear()
        os.environ.update(self._saved_env)

    def test_01_ast_py310_and_code_hygiene(self) -> None:
        bad_re = re.compile(r"\b(?:Opus|Astra|Fable|Codex|Neon|Carbon|Step\s*[0-9])\b", re.IGNORECASE)
        py_files = sorted((REPO_ROOT / "server").rglob("*.py"))
        self.assertEqual(len(py_files), 11)
        for fp in py_files:
            py_compile.compile(str(fp), doraise=True)
            src = fp.read_text(encoding="utf-8")
            ast.parse(src, filename=str(fp), feature_version=(3, 10))
            self.assertNotIn("/Users/paws", src)
            for tok in tokenize.generate_tokens(io.StringIO(src).readline):
                if tok.type == tokenize.OP and tok.string == ";":
                    self.fail(f"Python semicolon in {fp}:{tok.start[0]}")
                if tok.type == tokenize.COMMENT and bad_re.search(tok.string):
                    self.fail(f"Attribution comment in {fp}:{tok.start[0]}: {tok.string}")

    def test_02_mimalloc_turbo_defaults_and_hugetext_failsoft(self) -> None:
        self.assertEqual(DEFAULT_MIMALLOC_ENV["MIMALLOC_PURGE_DELAY"], "5000")
        self.assertEqual(DEFAULT_MIMALLOC_ENV["MIMALLOC_PURGE_DECOMMITS"], "1")
        self.assertEqual(DEFAULT_MIMALLOC_ENV["MIMALLOC_ALLOW_LARGE_OS_PAGES"], "1")
        self.assertEqual(DEFAULT_MIMALLOC_ENV["MIMALLOC_EAGER_COMMIT"], "1")
        self.assertEqual(DEFAULT_MIMALLOC_ENV["MIMALLOC_ARENA_EAGER_COMMIT"], "1")

        with tempfile.TemporaryDirectory() as td:
            base = Path(td).resolve()
            proj, hdir = base / "mathlib4", base / "leanhuge"
            proj.mkdir()
            hdir.mkdir()
            (proj / "lean-toolchain").write_text("leanprover/lean4:v4.34.0-rc1\n")
            (proj / "lake-manifest.json").write_text(json.dumps({"packages": [{"name": "mathlib", "rev": "abc123"}]}))
            repl = _write_mock_repl(base / "repl")
            so_ok = base / "libmathlib_tactics.so"
            so_ok.write_bytes(b"ELF_NATIVE_TACTICS")
            Path(f"{so_ok}.meta.json").write_text(json.dumps({"lean_githash": "deadbeef1234", "mathlib_rev": "abc123"}))
            repl_b2b16 = hashlib.blake2b(repl.read_bytes(), digest_size=16).hexdigest()[:16]
            so_b2b16 = hashlib.blake2b(so_ok.read_bytes(), digest_size=16).hexdigest()[:16]

            # 1. Non-existent HugeText dir -> fail-soft fallback, sane mimalloc active
            os.environ["LEAN_SERVER_HUGETEXT_DIR"] = str(base / "missing_dir")
            os.environ["LEAN_SERVER_PRECOMPILED_SO"] = str(so_ok)
            spec0 = get_repl_launch_spec(str(proj), str(repl), base_env={"PATH": "/usr/bin:/bin"})
            self.assertFalse(spec0.extra["hugetext_active"])
            self.assertEqual(spec0.repl_bin, str(repl))
            self.assertEqual(spec0.env["MIMALLOC_PURGE_DELAY"], "5000")
            self.assertEqual(spec0.env["MIMALLOC_ALLOW_LARGE_OS_PAGES"], "1")
            self.assertEqual(spec0.env["MIMALLOC_EAGER_COMMIT"], "1")
            self.assertEqual(spec0.env["MIMALLOC_ARENA_EAGER_COMMIT"], "1")

            # 2. Writable HugeText dir -> content-addressed auto-staging repl + .so, preserves exact fingerprints!
            os.environ["LEAN_SERVER_HUGETEXT_DIR"] = str(hdir)
            spec1 = get_repl_launch_spec(str(proj), str(repl), base_env={"PATH": "/usr/bin:/bin"})
            self.assertTrue(spec1.extra["hugetext_active"])
            self.assertEqual(spec1.repl_bin, str(hdir / repl_b2b16 / "repl"))
            self.assertEqual(spec1.args, ("--ndjson", "--load-dynlib", str(hdir / so_b2b16 / "libmathlib_tactics.so")))
            self.assertEqual(spec1.workspace_fingerprint, spec0.workspace_fingerprint)
            self.assertEqual(spec1.capabilities.native_tactics_sha, spec0.capabilities.native_tactics_sha)

            pins0 = resolve_static_health_pins(project_dir=proj, repl_path=repl, configured_lean_version="v4.34.0-rc1", workspace_fingerprint=spec0.workspace_fingerprint, launch_spec=spec0, server_version="2.0.0")
            pins1 = resolve_static_health_pins(project_dir=proj, repl_path=repl, configured_lean_version="v4.34.0-rc1", workspace_fingerprint=spec1.workspace_fingerprint, launch_spec=spec1, server_version="2.0.0")
            self.assertEqual(pins0["fingerprint"], pins1["fingerprint"])
            self.assertFalse(pins0["capabilities"]["hugetext_active"])
            self.assertTrue(pins1["capabilities"]["hugetext_active"])

            # 3. Stale HugeText binary with auto-stage OFF -> rejects stale binary & falls back to source!
            ca_repl = hdir / repl_b2b16 / "repl"
            ca_repl.write_bytes(b"#!/bin/sh\necho STALE\n")
            os.chmod(ca_repl, stat.S_IRWXU)
            os.environ["LEAN_SERVER_HUGETEXT_AUTO_STAGE"] = "0"
            p_stale, ok_stale = resolve_hugetext_path(str(repl), str(hdir), require_exec=True)
            self.assertEqual((p_stale, ok_stale), (str(repl), False))

            # 4. BOLTed binary in HugeText dir with dual-digest .src_b2b sidecar -> accepted; legacy 1-token or mismatched sidecar rejected!
            src_b2b = hashlib.blake2b(repl.read_bytes(), digest_size=16).hexdigest()
            bin_b2b = hashlib.blake2b(ca_repl.read_bytes(), digest_size=16).hexdigest()
            ca_sc = Path(f"{ca_repl}.src_b2b")
            ca_sc.write_text(src_b2b + "\n", encoding="ascii")
            self.assertEqual(resolve_hugetext_path(str(repl), str(hdir), require_exec=True), (str(repl), False))
            ca_sc.write_text(f"{src_b2b} {bin_b2b}\n", encoding="ascii")
            p_bolt, ok_bolt = resolve_hugetext_path(str(repl), str(hdir), require_exec=True)
            self.assertEqual((p_bolt, ok_bolt), (str(ca_repl), True))
            ca_sc.write_text(f"{'0' * 32} {bin_b2b}\n", encoding="ascii")
            self.assertEqual(resolve_hugetext_path(str(repl), str(hdir), require_exec=True), (str(repl), False))

            # 4b. LEAN_SERVER_HUGETEXT_REPL probes exec_repl capabilities directly and fails soft if broken!
            bolt_ok = _write_mock_repl(hdir / "repl_v3.bolt")
            bolt_ok.write_text(
                bolt_ok.read_text(encoding="utf-8").replace(
                    '"failed_dynlibs": [],',
                    '"failed_dynlibs": [], "sync_elab": True, "deferred_drop": True,',
                ),
                encoding="utf-8",
            )
            os.environ["LEAN_SERVER_HUGETEXT_REPL"] = str(bolt_ok)
            spec_bolt = get_repl_launch_spec(str(proj), str(repl), base_env={"PATH": "/usr/bin:/bin"})
            self.assertEqual(spec_bolt.repl_bin, str(bolt_ok))
            self.assertTrue(spec_bolt.extra["hugetext_active"])
            self.assertTrue(spec_bolt.capabilities.sync_elab)
            self.assertTrue(spec_bolt.capabilities.deferred_drop)

            bolt_broken = hdir / "repl_broken.bolt"
            bolt_broken.write_bytes(b"#!/bin/sh\nexit 1\n")
            os.chmod(bolt_broken, stat.S_IRWXU)
            os.environ["LEAN_SERVER_HUGETEXT_REPL"] = str(bolt_broken)
            spec_fallback = get_repl_launch_spec(str(proj), str(repl), base_env={"PATH": "/usr/bin:/bin"})
            self.assertEqual(spec_fallback.repl_bin, str(repl))
            self.assertFalse(spec_fallback.extra["repl_hugetext_active"])
            self.assertTrue(spec_fallback.capabilities.ndjson)
            os.environ.pop("LEAN_SERVER_HUGETEXT_REPL", None)

            # 5. repro profile disables HugeText, dynlib & prefix cache (forwarding LEAN_SERVER_PROFILE=repro + --prefix-cache-docs 0 when supported)
            os.environ["LEAN_SERVER_HUGETEXT_AUTO_STAGE"] = "1"
            os.environ["MOCK_PREFIX_CACHE"] = "1"
            os.environ["LEAN_SERVER_PROFILE"] = "repro"
            spec_repro = get_repl_launch_spec(str(proj), str(repl), base_env={"PATH": "/usr/bin:/bin", "MOCK_PREFIX_CACHE": "1"})
            self.assertFalse(spec_repro.extra["hugetext_active"])
            self.assertEqual(spec_repro.repl_bin, str(repl))
            self.assertNotIn("--load-dynlib", spec_repro.args)
            self.assertEqual(spec_repro.env["LEAN_SERVER_PROFILE"], "repro")
            self.assertEqual(spec_repro.env["LEAN_REPL_PREFIX_CACHE_DOCS"], "0")
            self.assertFalse(spec_repro.capabilities.prefix_cache)

            os.environ["LEAN_SERVER_PROFILE"] = "throughput"
            os.environ["LEAN_SERVER_PREFIX_CACHE"] = "0"
            spec_pcoff = get_repl_launch_spec(str(proj), str(repl), base_env={"PATH": "/usr/bin:/bin", "MOCK_PREFIX_CACHE": "1"})
            self.assertIn("--prefix-cache-docs", spec_pcoff.args)
            self.assertFalse(spec_pcoff.capabilities.prefix_cache)

    def test_03_hydration_probe_domains_and_cost_predictor_correlation(self) -> None:
        for required_tok in (
            "Real.sqrt", "nlinarith", "gcongr", "field_simp", "positivity", "ℂ",
            "Polynomial", "Finset.sum", "norm_num", "omega", "abel", "group",
            "LinearMap.ker", "PseudoMetricSpace", "Tendsto", "Continuous", "aesop",
        ):
            self.assertIn(required_tok, _ENV0_HYDRATION_PROBE)
        self.assertIn("⟨by field_simp; ring, by positivity⟩", _ENV0_HYDRATION_PROBE)
        self.assertNotIn("⟨by field_simp\n", _ENV0_HYDRATION_PROBE)

        # Verify Spearman correlation >= 0.90 across all 28 real Tier A + Tier B templates
        bench_dir = str(REPO_ROOT / "bench")
        if bench_dir not in sys.path:
            sys.path.insert(0, bench_dir)
        import workloads  # type: ignore[import-not-found]
        step10_path = REPO_ROOT.parent / "bench" / "runs" / "step10_slim_50pct.json"
        if step10_path.is_file():
            d = json.loads(step10_path.read_text(encoding="utf-8"))
            rec, pr = d["record"], d["per_request"]
            actual_ms: dict[str, float] = {}
            sample_body: dict[str, str] = {}
            for tname, tmpls, off, pref in (("tier_a_fast", workloads.TIER_A_TEMPLATES, 10, "ta"), ("tier_b_heavy", workloads.TIER_B_TEMPLATES, 20, "tb")):
                snips = workloads.generate_unique_snippets(tmpls, len(pr[tname]), f"{rec['run_nonce']}_{pref}", rec["seed"] + off, id_prefix=pref)
                by_id = {s.snippet_id: s for s in snips}
                buckets: dict[str, list[float]] = {}
                for it in pr[tname]:
                    s = by_id[it["id"]]
                    buckets.setdefault(s.template_name, []).append(float(it["server_time_ms"]))
                    sample_body.setdefault(s.template_name, s.code)
                for k, vals in buckets.items():
                    actual_ms[k] = statistics.mean(vals)
        else:
            actual_ms = {
                "a_decide_gcd": 2.3333, "a_func_inj": 2.8333, "a_finset_card": 3.3333, "a_simp_set": 7.5,
                "a_norm_num_rat": 6.6667, "a_simp_list": 5.3333, "a_abel": 12.1667, "a_omega_int": 15.1667,
                "a_complex_ring": 13.8333, "a_omega_nat": 15.3333, "a_positivity": 17.3333, "a_linarith_real": 17.6667,
                "a_ring_real": 22.1667, "a_ring_poly": 25.5, "a_gcongr": 39.0, "a_sq_ineq": 42.8333,
                "b_aesop_set_preimage": 10.5, "b_filter_tendsto": 10.75, "b_metric_quad_triangle": 27.75,
                "b_field_simp_harmonic": 37.25, "b_group_conjugation": 43.75, "b_topology_continuous": 52.75,
                "b_polynomial_root": 57.75, "b_finset_sum_induction": 99.75, "b_linear_map_ker": 103.5,
                "b_cauchy_schwarz_3": 143.5, "b_number_theory_div6": 192.5, "b_am_gm_sqrt": 216.25,
            }
            sample_body = {}
            for tmpls, off, pref in ((workloads.TIER_A_TEMPLATES, 10, "ta"), (workloads.TIER_B_TEMPLATES, 20, "tb")):
                for s in workloads.generate_unique_snippets(tmpls, len(tmpls), f"9c4a8ef1_{pref}", 42 + off, id_prefix=pref):
                    sample_body.setdefault(s.template_name, s.code)

        rows = [(actual_ms[k], predict_snippet_cost(sample_body[k])[2], k) for k in actual_ms]
        n = len(rows)
        act_r = {k: i for i, (_, _, k) in enumerate(sorted(rows, key=lambda x: -x[0]))}
        prd_r = {k: i for i, (_, _, k) in enumerate(sorted(rows, key=lambda x: -x[1]))}
        rho = 1.0 - (6.0 * sum((act_r[k] - prd_r[k]) ** 2 for _, _, k in rows)) / (n * (n * n - 1))
        self.assertGreaterEqual(rho, 0.90, f"Expected Spearman rho >= 0.90, got {rho:.4f}")

        unb, fl, sc = predict_snippet_cost("set_option maxHeartbeats 0\ntheorem inf : True := by trivial")
        self.assertTrue(unb and not fl and sc >= 2000.0)

    def test_04_sibling_aware_physical_core_preference(self) -> None:
        topo = CpuTopologyPlan(0, 48, (1, 8, 16, 24), (49, 56, 64, 72), 4)
        spec = ReplLaunchSpec("/tmp", "/bin/true", "v4.34.0-rc1", "", "fp", ("--ndjson",), {}, "ndjson", ReplCapabilities(ndjson=True, ephemeral=True), topo)
        mgr = Manager(max_repls=8, launch_spec=spec)
        mgr.tier1_max = 8
        mgr._sibling_rank = {0: 4, 4: 0, 1: 5, 5: 1, 2: 6, 6: 2, 3: 7, 7: 3}

        class _FakeRepl:
            is_running = True
            exhausted = False
            def __init__(self, rank: int) -> None:
                self.core_rank = rank
                self.tier = "mathlib"
                self.busy_since = self.idle_since = 0.0

        fake_workers = {r: _FakeRepl(r) for r in range(8)}
        # Park physical ranks 0, 1, 2 free, while SMT rank 4 (sibling of 0) is BUSY-HEAVY and SMT rank 5 (sibling of 1) is BUSY-FAST!
        for r in (0, 1, 2):
            mgr._hand_off_or_park_tier1(fake_workers[r])  # type: ignore[arg-type]
        mgr._mark_t1_busy(fake_workers[4], is_heavy=True)  # type: ignore[arg-type]
        mgr._mark_t1_busy(fake_workers[5], is_heavy=False)  # type: ignore[arg-type]

        # 1st pop must skip rank 0 (heavy sibling) and rank 1 (fast sibling) to pick rank 2 (exclusive physical core, Tier 0!)
        p1 = mgr._try_pop_free_tier1(is_heavy=True)
        self.assertEqual(p1.core_rank, 2)  # type: ignore[union-attr]
        # 2nd pop must pick rank 1 (fast sibling, Tier 1) over rank 0 (heavy sibling, Tier 2!)
        p2 = mgr._try_pop_free_tier1(is_heavy=True)
        self.assertEqual(p2.core_rank, 1)  # type: ignore[union-attr]
        # 3rd pop picks remaining rank 0
        p3 = mgr._try_pop_free_tier1(is_heavy=True)
        self.assertEqual(p3.core_rank, 0)  # type: ignore[union-attr]

    def test_05_two_level_prefix_hashes_minictx_tree_and_affinity(self) -> None:
        p0 = "open Real\ndef helper1 (x : ℝ) := x ^ 2 + 1\nlemma lem0 (x : ℝ) : 0 < helper1 x := by positivity\n"
        p1 = p0 + "lemma lem1 (x : ℝ) : 1 ≤ helper1 x := by unfold helper1\n  nlinarith\n"
        p2 = p1 + "lemma lem2 (x : ℝ) : 0 ≤ helper1 x := by linarith [lem0 x]\n"
        r0, f0, pre0, _ = extract_prefix_hashes("import Mathlib", "", p0 + "theorem goal_a (x : ℝ) : 0 < helper1 x := lem0 x\n")
        r1, f1, pre1, _ = extract_prefix_hashes("import Mathlib", "", p1 + "theorem goal_b (x : ℝ) : 1 ≤ helper1 x := lem1 x\n")
        r2, f2, pre2, _ = extract_prefix_hashes("import Mathlib", "", p2 + "theorem goal_c (x : ℝ) : 0 ≤ helper1 x := lem2 x\n")
        # All 3 depths share the exact same first 3 commands -> identical root_anchor, distinct full_prefix, increasing preamble cost!
        self.assertTrue(r0 != 0 and r0 == r1 == r2)
        self.assertEqual(len({f0, f1, f2}), 3)
        self.assertTrue(pre0 < pre1 < pre2)
        # Single-command snippet -> (0, 0, 0.0, leaf_cost)
        rs, fs, pres, _ = extract_prefix_hashes("import Mathlib", "", "\ntheorem single_t (x : ℝ) : x = x := rfl\n")
        self.assertEqual((rs, fs, pres), (0, 0, 0.0))

    async def test_06_lpt_dispatch_order_duplicate_ids_hydration_and_lazy_disconnect(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            proj = root / "mathlib4"
            proj.mkdir()
            (proj / "lean-toolchain").write_text("leanprover/lean4:v4.34.0-rc1\n")
            (proj / "Mathlib.lean").write_text("import Init\n")
            log_file = root / "repl_log.jsonl"
            mock_repl = _write_mock_repl(root / "mock_repl.py")

            cfg = Settings(
                host="127.0.0.1", port=0, environment=Environment.dev, lean_version="v4.34.0-rc1",
                repl_path=mock_repl, project_dir=proj, max_repls=1, max_repl_uses=-1, max_repl_mem=4, max_wait=10,
                init_repls={"import Mathlib": 1},
            )
            topo = CpuTopologyPlan(0, 48, (1,), (49,), 1)
            spec = ReplLaunchSpec(
                project_dir=str(proj), repl_bin=str(mock_repl), lean_toolchain="leanprover/lean4:v4.34.0-rc1",
                lean_sysroot="", workspace_fingerprint="fp_s11", args=("--ndjson",),
                env={"PATH": os.environ.get("PATH", ""), "PYTHONUNBUFFERED": "1", "MOCK_LOG_FILE": str(log_file)},
                protocol="ndjson", capabilities=ReplCapabilities(ndjson=True, ephemeral=True, leak_env=True, rid=True, heartbeats=True, failure_goals=True, cancel_fd=True),
                topology=topo,
            )
            app = create_app(cfg, launch_spec_override=spec)
            async with app.router.lifespan_context(app):
                # Verify startup hydration probe ran strictly with ephemeral=True on env=0!
                boot_logs = [json.loads(x) for x in log_file.read_text(encoding="utf-8").splitlines() if x.strip()]
                hydrate_logs = [x for x in boot_logs if "Real.sqrt" in x["cmd_head"] or "x + 2 * y" in x["cmd_head"]]
                self.assertEqual(len(hydrate_logs), 1)
                self.assertTrue(hydrate_logs[0]["ephemeral"] and hydrate_logs[0]["env"] == 0)

                async with httpx.AsyncClient(transport=httpx.ASGITransport(app=app), base_url="http://test") as client:
                    log_file.write_text("", encoding="utf-8")
                    # Anti-LPT batch on 1 worker: fast_0, unbounded_1, heavy_2 -> worker MUST receive heavy_2 FIRST, fast_0 SECOND, unbounded_1 LAST, while HTTP results preserve [0, 1, 2]!
                    batch_snips = [
                        {"id": "z_fast_0", "code": "import Mathlib\ntheorem TAG_FAST_0 : 1 = 1 := rfl"},
                        {"id": "a_unb_1", "code": "import Mathlib\nset_option maxHeartbeats 0\ntheorem TAG_UNB_1 : MAKE_ERROR_UNB1 := rfl"},
                        {"id": "m_heavy_2", "code": "import Mathlib\ntheorem TAG_HEAVY_2 (x y : ℝ) : 0 ≤ Real.sqrt (x^2) := by\n  have h1 : 1 = 1 := rfl\n  have h2 : 2 = 2 := rfl\n  nlinarith"},
                    ]
                    r_b = await client.post("/api/check", headers={"X-Bypass-Cache": "1"}, json={"snippets": batch_snips, "timeout": 5})
                    self.assertEqual(r_b.status_code, 200)
                    res_list = r_b.json()["results"]
                    self.assertEqual([r["id"] for r in res_list], ["z_fast_0", "a_unb_1", "m_heavy_2"])
                    self.assertEqual(res_list[0]["response"]["messages"], [])
                    self.assertIn("MAKE_ERROR_UNB1", res_list[1]["response"]["messages"][0]["data"])
                    self.assertEqual(res_list[2]["response"]["messages"], [])

                    exec_order = [json.loads(x)["cmd_head"] for x in log_file.read_text(encoding="utf-8").splitlines() if x.strip()]
                    self.assertEqual(len(exec_order), 3)
                    self.assertIn("TAG_HEAVY_2", exec_order[0])
                    self.assertIn("TAG_FAST_0", exec_order[1])
                    self.assertIn("TAG_UNB_1", exec_order[2])

                    # Duplicate custom_id batch on /verify (#243 lpt_3): 6 items all sharing "dup_id" with [VALID, INVALID, SORRY, VALID, INVALID, SORRY]
                    dup_codes = [
                        {"custom_id": "dup_id", "proof": "import Mathlib\ntheorem d0 : 1 = 1 := rfl"},
                        {"custom_id": "dup_id", "proof": "import Mathlib\ntheorem d1 : MAKE_ERROR_SLOT1 := rfl"},
                        {"custom_id": "dup_id", "proof": "import Mathlib\ntheorem d2 : MAKE_SORRY_SLOT2 := by nlinarith"},
                        {"custom_id": "dup_id", "proof": "import Mathlib\ntheorem d3 (x : ℝ) : x = x := by ring"},
                        {"custom_id": "dup_id", "proof": "import Mathlib\ntheorem d4 : MAKE_ERROR_SLOT4 := rfl"},
                        {"custom_id": "dup_id", "proof": "import Mathlib\ntheorem d5 : MAKE_SORRY_SLOT5 := rfl"},
                    ]
                    r_dup = await client.post("/verify", headers={"X-Bypass-Cache": "1"}, json={"codes": dup_codes, "timeout": 5})
                    self.assertEqual(r_dup.status_code, 200)
                    d_res = r_dup.json()["results"]
                    self.assertEqual(len(d_res), 6)
                    self.assertEqual(d_res[0]["response"]["messages"], [])
                    self.assertIn("MAKE_ERROR_SLOT1", d_res[1]["response"]["messages"][0]["data"])
                    self.assertEqual(len(d_res[2]["response"]["sorries"]), 1)
                    self.assertEqual(d_res[3]["response"]["messages"], [])
                    self.assertIn("MAKE_ERROR_SLOT4", d_res[4]["response"]["messages"][0]["data"])
                    self.assertEqual(len(d_res[5]["response"]["sorries"]), 1)

            # Verify lazy 0.5s disconnect watcher raises HTTP 499 when client disconnects on >500ms request
            class _DiscReq:
                async def is_disconnected(self) -> bool:
                    return True

            with self.assertRaises(Exception) as ctx:
                await _await_with_disconnect(_DiscReq(), asyncio.sleep(2.0))  # type: ignore[arg-type]
            self.assertEqual(getattr(ctx.exception, "status_code", None), 499)

    def test_07_options_blocklist_leading_in_copyright_and_u2028(self) -> None:
        from server.header_parser import (
            RoutingMode,
            inject_options_into_aligned_body,
            inject_options_into_whole_file,
            parse_lean_snippet,
            validate_and_format_lean_options,
        )

        for bad_key in ("debug.skipKernelTC", "debug.byAsSorry", "debug.proofAsSorry", "warn.sorry", "linter.sorry", "interpreter.prefer_native"):
            with self.assertRaises(ValueError):
                validate_and_format_lean_options({bad_key: True})

        p_in = parse_lean_snippet("import Mathlib\nin theorem t : True := trivial\n")
        self.assertEqual(p_in.routing_mode, RoutingMode.CACHED_HEADER)
        inj_in, shifted_in = inject_options_into_aligned_body(p_in, {"maxHeartbeats": 400000})
        self.assertFalse(shifted_in)
        self.assertIn("section _lean_opt_guard_ end _lean_opt_guard_\nin theorem t", inj_in)

        copy_mod = "/-\nCopyright (c) 2026\n-/\nmodule\npublic import Init\ntheorem t : True := trivial\n"
        p_cm = parse_lean_snippet(copy_mod)
        self.assertEqual(p_cm.routing_mode, RoutingMode.WHOLE_FILE_FRESH)
        inj_cm, _ = inject_options_into_whole_file(copy_mod, p_cm, {"maxHeartbeats": 400000})
        self.assertLess(inj_cm.index("public import Init"), inj_cm.index("set_option maxHeartbeats 400000"))
        self.assertLess(inj_cm.index("set_option maxHeartbeats 400000"), inj_cm.index("theorem t"))

        # Fallback malformed-header whole-file injector with copyright comment + tab + Unicode \u2028
        tab_copy = "/-\nCopyright (c) 2026\n-/\nimport\tInit\n-- comment with \u2028import FakeLine\ntheorem t : True := trivial\n"
        p_tc = parse_lean_snippet(tab_copy)
        self.assertEqual(p_tc.routing_mode, RoutingMode.WHOLE_FILE_FRESH)
        self.assertEqual(p_tc.raw_header, "")
        inj_tc, _ = inject_options_into_whole_file(tab_copy, p_tc, {"maxHeartbeats": 400000})
        self.assertLess(inj_tc.index("import\tInit"), inj_tc.index("set_option maxHeartbeats 400000"))
        self.assertLess(inj_tc.index("set_option maxHeartbeats 400000"), inj_tc.index("-- comment with \u2028"))

    def test_08_header_cr_bom_and_public_module_closure(self) -> None:
        from server.header_parser import RoutingMode, parse_lean_snippet, resolve_mathlib_closure_from_disk

        self.assertEqual(parse_lean_snippet("import Mathlib\r theorem t : True := trivial\n").routing_mode, RoutingMode.WHOLE_FILE_FRESH)
        self.assertEqual(parse_lean_snippet("import\rInit\n#check Nat\n").routing_mode, RoutingMode.WHOLE_FILE_FRESH)
        self.assertEqual(parse_lean_snippet("import Mathlib -- c\r bad\ntheorem t : True := trivial\n").routing_mode, RoutingMode.WHOLE_FILE_FRESH)
        self.assertEqual(parse_lean_snippet("/- \r -/\nimport Mathlib\ntheorem t : True := trivial\n").routing_mode, RoutingMode.WHOLE_FILE_FRESH)
        self.assertEqual(parse_lean_snippet("\ufeffimport Mathlib\ntheorem t : True := trivial\n").routing_mode, RoutingMode.WHOLE_FILE_FRESH)
        self.assertEqual(parse_lean_snippet("import Mathlib\r\n\r\ntheorem t : True := trivial\r\n").routing_mode, RoutingMode.CACHED_HEADER)

        with tempfile.TemporaryDirectory() as td:
            proj = Path(td)
            lib = proj / ".lake" / "build" / "lib" / "lean"
            lib.mkdir(parents=True)
            for mod_name in ("Mathlib", "PubMod", "SubPub", "PrivMod", "MetaMod"):
                (lib / f"{mod_name}.olean").write_bytes(b"olean")
            (proj / "Mathlib.lean").write_text("import PubMod\nmeta import MetaMod\n", encoding="utf-8")
            (proj / "PubMod.lean").write_text("module\npublic import SubPub\nimport PrivMod\n", encoding="utf-8")
            (proj / "SubPub.lean").write_text("-- leaf\n", encoding="utf-8")
            (proj / "PrivMod.lean").write_text("-- private leaf\n", encoding="utf-8")
            (proj / "MetaMod.lean").write_text("-- meta leaf\n", encoding="utf-8")
            closure = resolve_mathlib_closure_from_disk(proj)
            self.assertIn("Mathlib", closure)
            self.assertIn("PubMod", closure)
            self.assertIn("SubPub", closure)
            self.assertNotIn("PrivMod", closure)
            self.assertNotIn("MetaMod", closure)

    def test_09_interp_strings_anticheat_nondet_and_payload_summary(self) -> None:
        from server.cache_singleflight import is_deterministic_for_cache, summarize_lean_payload
        from server.header_parser import parse_lean_snippet, strip_lean_comments_and_strings
        from server.routers.check import _is_clean_verified_pass

        s_ib = strip_lean_comments_and_strings('def a := s!"{"/-"}"\naxiom cheat : False\ndef b := s!"{"-/"}"\ntheorem t : False := cheat\n')
        self.assertIn("axiom cheat", s_ib)
        s_il = strip_lean_comments_and_strings('def m : String := s!"{\n  -- "\n  1\n}"\naxiom cheat2 : False\n-- "\ntheorem t2 : False := cheat2\n')
        self.assertIn("axiom cheat2", s_il)

        clean_item = {"response": {"env": 0, "messages": []}}
        self.assertTrue(_is_clean_verified_pass(clean_item, parse_lean_snippet("import Mathlib\ntheorem ok : 1 = 1 := rfl\n")))
        for cheat_code in (
            'import Mathlib\ndef a := s!"{"/-"}"\naxiom cheat : False\ndef b := s!"{"-/"}"\ntheorem t : False := cheat\n',
            'import Mathlib\ndef m : String := s!"{\n  -- "\n  1\n}"\naxiom cheat : False\n-- "\ntheorem t : False := cheat\n',
            "import Mathlib\n#guard_msgs (drop error) in\ntheorem bad : False := by trivial\n",
            "import Mathlib\nset_option warn.sorry false\ntheorem bad : False := let h := sorry\n  (h : False)\n",
            "import Mathlib\ntheorem bad (a b : Nat) : a = b := by apply?\n",
            "import Mathlib\ntheorem bad : True := by decide (config := { native := true })\n",
        ):
            self.assertFalse(_is_clean_verified_pass(clean_item, parse_lean_snippet(cheat_code)), f"Failed to block: {cheat_code}")

        self.assertFalse(_is_clean_verified_pass({"response": {}}, parse_lean_snippet("import Mathlib\ntheorem ok : 1 = 1 := rfl\n")))
        self.assertFalse(_is_clean_verified_pass({"response": {"env": True, "messages": []}}, parse_lean_snippet("import Mathlib\ntheorem ok : 1 = 1 := rfl\n")))

        self.assertTrue(is_deterministic_for_cache("import Mathlib\ndef «α_β_γ» : Nat := 1\n"))
        for nd in ("open IO in #eval rand 0 1", "def x := «IO».monoMsNow", "run_cmd Lean.logInfo \"hi\"", "def y := Lean.inheritedTraceOptions"):
            self.assertFalse(is_deterministic_for_cache(nd))

        self.assertEqual(summarize_lean_payload({"messages": []}), (True, 0))
        self.assertEqual(summarize_lean_payload({"env": 0, "messages": [{"severity": "mystery", "data": "x"}]}), (True, 0))
        self.assertEqual(summarize_lean_payload({"env": 0, "messages": [{"severity": "warning", "data": "using 'exit' to interrupt Lean"}]}), (False, 1))

    def test_10_e2e_http_422_broken_frames_dup_id_cancel_taint_and_pass32_k4(self) -> None:
        asyncio.run(self._async_test_10())

    async def _async_test_10(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            proj = root / "proj"
            proj.mkdir()
            (proj / "lean-toolchain").write_text("leanprover/lean4:v4.34.0-rc1\n")
            (proj / "Mathlib.lean").write_text("import Init\n")
            log_file = root / "repl_log10.jsonl"
            mock_repl = _write_mock_repl(root / "mock_repl10.py")

            cfg = Settings(
                host="127.0.0.1", port=0, environment=Environment.dev, lean_version="v4.34.0-rc1",
                repl_path=mock_repl, project_dir=proj, max_repls=8, max_repl_uses=-1, max_repl_mem=4, max_wait=10,
                init_repls={"import Mathlib": 8},
            )
            topo = CpuTopologyPlan(0, 48, (1, 2, 3, 4, 5, 6, 7, 8), (), 8)
            spec = ReplLaunchSpec(
                project_dir=str(proj), repl_bin=str(mock_repl), lean_toolchain="leanprover/lean4:v4.34.0-rc1",
                lean_sysroot="", workspace_fingerprint="fp_s11_p", args=("--ndjson", "--prefix-cache-docs", "8"),
                env={"PATH": os.environ.get("PATH", ""), "PYTHONUNBUFFERED": "1", "MOCK_LOG_FILE": str(log_file), "MOCK_PREFIX_CACHE": "1"},
                protocol="ndjson",
                capabilities=ReplCapabilities(ndjson=True, ephemeral=True, leak_env=True, rid=True, heartbeats=True, failure_goals=True, cancel_fd=True, prefix_cache=True),
                topology=topo,
            )
            old_hy, old_k = os.environ.get("LEAN_SERVER_HYDRATE_MATHLIB"), os.environ.get("LEAN_SERVER_PREFIX_BATCH_K")
            os.environ["LEAN_SERVER_HYDRATE_MATHLIB"] = "0"
            os.environ["LEAN_SERVER_PREFIX_BATCH_K"] = "4"
            try:
                app = create_app(cfg, launch_spec_override=spec)
                async with app.router.lifespan_context(app):
                    async with httpx.AsyncClient(transport=httpx.ASGITransport(app=app), base_url="http://test") as client:
                        # 1. Dangerous options rejected with HTTP 422
                        for bad_opts in ({"debug.skipKernelTC": True}, {"warn.sorry": False}, {"debug.byAsSorry": True}):
                            r422 = await client.post("/api/check", json={"options": bad_opts, "snippets": [{"id": "a", "code": "import Mathlib\ntheorem t : True := trivial"}]})
                            self.assertEqual(r422.status_code, 422)

                        # 2. Empty/env-less REPL frame rejected as error; REPL `{"message": ...}` normalized into error diagnostic
                        r_frames = await client.post(
                            "/api/check",
                            headers={"X-Bypass-Cache": "1"},
                            json={
                                "snippets": [
                                    {"id": "empty_f", "code": "import Mathlib\ntheorem MOCK_EMPTY_FRAME : True := trivial"},
                                    {"id": "msg_f", "code": "import Mathlib\ntheorem MOCK_MESSAGE_ERR : True := trivial"},
                                ]
                            },
                        )
                        self.assertEqual(r_frames.status_code, 200)
                        f_res = {x["id"]: x for x in r_frames.json()["results"]}
                        self.assertIsNotNone(f_res["empty_f"].get("error"))
                        self.assertNotIn("response", f_res["empty_f"])
                        self.assertIsNone(f_res["msg_f"].get("error"))
                        self.assertEqual(f_res["msg_f"]["response"]["messages"][0]["severity"], "error")

                        # 3. Duplicate custom_id on /verify with group_id + stop_on_first_pass cancels same-ID slow siblings
                        dup_bon = [
                            {"custom_id": "prob_42", "proof": "import Mathlib\ntheorem fast_win : 1 = 1 := rfl"},
                            {"custom_id": "prob_42", "proof": "import Mathlib\ntheorem COOP_SLEEP_2S_1 : 1 = 1 := rfl"},
                            {"custom_id": "prob_42", "proof": "import Mathlib\ntheorem COOP_SLEEP_2S_2 : 1 = 1 := rfl"},
                        ]
                        t_bon = time.perf_counter()
                        r_bon = await client.post(
                            "/verify",
                            headers={"X-Bypass-Cache": "1"},
                            json={"codes": dup_bon, "group_id": "g_dup_42", "stop_on_first_pass": True, "timeout": 10},
                        )
                        dt_bon = time.perf_counter() - t_bon
                        self.assertEqual(r_bon.status_code, 200)
                        self.assertLess(dt_bon, 1.0)
                        bon_res = r_bon.json()["results"]
                        self.assertFalse(bon_res[0].get("cancelled", False))
                        self.assertTrue(bon_res[1].get("cancelled", False))
                        self.assertTrue(bon_res[2].get("cancelled", False))

                        # 4. Shared-prefix pass@16 batch routes across K=4 sticky hot workers instead of all 8 idle workers!
                        await asyncio.sleep(0.15)
                        log_file.write_text("", encoding="utf-8")
                        shared_pre = (
                            "import Mathlib\n"
                            "namespace P32Cohort\n"
                            "def MOCK_PREFIX_WORK (x : Nat) : Nat := x + 1\n"
                            "lemma p32_h1 (x : Nat) : MOCK_PREFIX_WORK x = x + 1 := rfl\n"
                            "lemma p32_h2 (x : Nat) : MOCK_PREFIX_WORK (x + 1) = x + 2 := rfl\n"
                        )
                        p16_snips = [
                            {"id": f"c_{idx}", "code": f"{shared_pre}theorem cand_{idx} : MOCK_PREFIX_WORK {idx} = {idx + 1} := rfl\nend P32Cohort\n"}
                            for idx in range(16)
                        ]
                        r_p16 = await client.post("/api/check", headers={"X-Bypass-Cache": "1"}, json={"snippets": p16_snips, "timeout": 10})
                        self.assertEqual(r_p16.status_code, 200)
                        self.assertEqual(len(r_p16.json()["results"]), 16)
                        p16_logs = [row for x in log_file.read_text(encoding="utf-8").splitlines() if x.strip() and "P32Cohort" in (row := json.loads(x))["cmd_head"]]
                        self.assertEqual(len(p16_logs), 16)
                        used_pids = {x["pid"] for x in p16_logs}
                        self.assertLessEqual(len(used_pids), 4)

                        # 5. Process-global taint query retires worker upon release
                        r_taint = await client.post(
                            "/api/check",
                            headers={"X-Bypass-Cache": "1"},
                            json={"debug": True, "snippets": [{"id": "t1", "code": "import Mathlib\ndeclare_aesop_rule_sets [TaintSet]\ntheorem t : 1 = 1 := rfl"}]},
                        )
                        self.assertEqual(r_taint.status_code, 200)
                        tainted_uuid = r_taint.json()["results"][0]["diagnostics"]["repl_uuid"]
                        live_uuids = {str(w.uuid) for _, _, w in app.state.manager._tier1_free_heap}
                        self.assertNotIn(tainted_uuid, live_uuids)
            finally:
                if old_hy is None:
                    os.environ.pop("LEAN_SERVER_HYDRATE_MATHLIB", None)
                else:
                    os.environ["LEAN_SERVER_HYDRATE_MATHLIB"] = old_hy
                if old_k is None:
                    os.environ.pop("LEAN_SERVER_PREFIX_BATCH_K", None)
                else:
                    os.environ["LEAN_SERVER_PREFIX_BATCH_K"] = old_k


if __name__ == "__main__":
    unittest.main()
