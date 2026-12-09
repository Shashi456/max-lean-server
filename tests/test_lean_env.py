"""Unit tests for `server/lean_env.py` and `scripts/build_native_mathlib_tactics.py`."""

from __future__ import annotations

import json
import os
from pathlib import Path
import stat
import sys
import tempfile
import time
import unittest

import _shims
_shims.bootstrap_paths_and_shims()

from server.lean_env import (
    DEFAULT_STREAM_READER_LIMIT,
    build_bwrap_prefix,
    compute_workspace_fingerprint,
    discover_cpu_topology,
    get_repl_launch_spec,
    is_repro_profile,
    parse_cpu_list,
    probe_repl_capabilities,
    resolve_dynlib_paths,
)


class TestLeanEnvAndNativeBuilder(unittest.TestCase):
    def test_parse_cpu_list_and_epyc_topology_striping(self) -> None:
        self.assertEqual(parse_cpu_list("0-3,48-51"), [0, 1, 2, 3, 48, 49, 50, 51])
        self.assertEqual(parse_cpu_list("7, 55"), [7, 55])
        self.assertEqual(DEFAULT_STREAM_READER_LIMIT, 16 * 1024 * 1024)

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "online").write_text("0-95\n")
            for c in range(48):
                l3_lo = (c // 8) * 8
                l3_spec = f"{l3_lo}-{l3_lo + 7},{l3_lo + 48}-{l3_lo + 55}\n"
                for cpu in (c, c + 48):
                    topo, cache = root / f"cpu{cpu}" / "topology", root / f"cpu{cpu}" / "cache" / "index3"
                    topo.mkdir(parents=True)
                    cache.mkdir(parents=True)
                    (topo / "thread_siblings_list").write_text(f"{c},{c + 48}\n")
                    (cache / "shared_cpu_list").write_text(l3_spec)

            plan = discover_cpu_topology(str(root))
            self.assertEqual((plan.orchestrator_cpu, plan.housekeeping_cpu, plan.ccd_count), (0, 48, 6))
            self.assertEqual(set(plan.physical_worker_cpus), set(range(1, 48)))
            self.assertEqual(set(plan.smt_worker_cpus), set(range(49, 96)))
            self.assertEqual({cpu // 8 for cpu in plan.physical_worker_cpus[:6]}, {0, 1, 2, 3, 4, 5})
            self.assertEqual(plan.cpu_pool_order, plan.physical_worker_cpus + plan.smt_worker_cpus)

            sub = discover_cpu_topology(str(root), allowed_cpus=set(range(8, 16)) | set(range(56, 64)))
            self.assertEqual((sub.orchestrator_cpu, sub.housekeeping_cpu, len(sub.physical_worker_cpus)), (8, 56, 7))

            disjoint = discover_cpu_topology(str(root), allowed_cpus={200, 201})
            self.assertLessEqual(set(disjoint.cpu_pool_order) | {disjoint.orchestrator_cpu}, {200, 201})

    def test_workspace_fingerprint_changes_with_toolchain(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            proj, repl = Path(td) / "proj", Path(td) / "repl"
            proj.mkdir()
            (proj / "lean-toolchain").write_text("leanprover/lean4:v4.34.0-rc1\n")
            repl.write_bytes(b"ELF")
            fp1 = compute_workspace_fingerprint(str(proj), str(repl))
            (proj / "lean-toolchain").write_text("leanprover/lean4:v4.35.0\n")
            self.assertNotEqual(compute_workspace_fingerprint(str(proj), str(repl)), fp1)

    def test_probe_stock_nonhang_and_liar_rejection(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            stock = Path(td) / "stock.sh"
            stock.write_text("#!/bin/sh\ncat >/dev/null\nexit 0\n")
            os.chmod(stock, stat.S_IRWXU)
            t0 = time.perf_counter()
            caps = probe_repl_capabilities(str(stock), {"PATH": "/usr/bin:/bin"}, td)
            self.assertLess(time.perf_counter() - t0, 2.0)
            self.assertFalse(caps.ndjson or caps.ephemeral or caps.leak_env)

            liar = Path(td) / "liar.py"
            liar.write_text(
                f"#!{sys.executable}\nimport json, sys\n"
                "if '--capabilities' in sys.argv:\n"
                "    print(json.dumps({'repl_capabilities': True, 'ndjson': True, 'ephemeral': True, 'rid': True, 'heartbeats': True, 'failure_goals': True}), flush=True)\n"
                "    sys.exit(0)\n"
                "for idx, ln in enumerate(sys.stdin):\n"
                "    if not ln.strip(): continue\n"
                "    req = json.loads(ln)\n"
                "    out = {'env': idx, 'heartbeats': True}\n"
                "    if req.get('infotree') == 'failure_goals': out['infotree'] = []\n"
                "    print(json.dumps(out), flush=True)\n"
            )
            os.chmod(liar, stat.S_IRWXU)
            c_liar = probe_repl_capabilities(str(liar), {"PATH": "/usr/bin:/bin"}, td)
            self.assertTrue(c_liar.ndjson)
            self.assertFalse(c_liar.ephemeral or c_liar.rid or c_liar.rid_echo or c_liar.heartbeats or c_liar.failure_goals)

    def test_probe_verified_dynlib_repro_aliases_and_relative_dedup(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            base = Path(td).resolve()
            (base / "lean-toolchain").write_text("leanprover/lean4:v4.34.0-rc1\n")
            (base / "lake-manifest.json").write_text(json.dumps({"packages": [{"name": "mathlib", "rev": "abc123"}]}))
            repl = _shims.write_mock_repl(base / "mock_repl.py")

            so_ok = base / "libs" / "t.so"
            so_ok.parent.mkdir()
            so_ok.write_bytes(b"ELF_OK")
            Path(f"{so_ok}.meta.json").write_text(json.dumps({"lean_githash": "deadbeef1234", "mathlib_rev": "abc123"}))
            so_bad = base / "bad.so"
            so_bad.write_bytes(b"BAD_ELF")
            so_stale = base / "stale.so"
            so_stale.write_bytes(b"ELF_OK")
            Path(f"{so_stale}.meta.json").write_text(json.dumps({"lean_githash": "oldhash", "mathlib_rev": "abc123"}))

            paths, ok = resolve_dynlib_paths(f"libs/t.so:{so_ok}", str(base))
            self.assertTrue(ok and paths == [str(so_ok)])
            paths_m, ok_m = resolve_dynlib_paths("libs/t.so:libs/missing.so", str(base))
            self.assertFalse(ok_m)
            self.assertEqual(paths_m, [str(so_ok)])

            saved = {k: os.environ.get(k) for k in ("LEAN_SERVER_PROFILE", "LEAN_SERVER_PRECOMPILED_SO")}
            try:
                os.environ["LEAN_SERVER_PROFILE"] = "throughput"
                os.environ["LEAN_SERVER_PRECOMPILED_SO"] = f"{so_ok}:{so_ok}"
                spec = get_repl_launch_spec(str(base), str(repl), base_env={"PATH": "/usr/bin:/bin", "LEAN_REPL_CANCEL_FD": "99"})
                spec.extra["lock"] = __import__("threading").Lock()
                self.assertEqual(spec.to_dict()["args"], ["--ndjson", "--load-dynlib", str(so_ok)])
                self.assertTrue(all((spec.capabilities.ndjson, spec.capabilities.ephemeral, spec.capabilities.rid, spec.capabilities.heartbeats, spec.capabilities.failure_goals, spec.capabilities.cancel_fd, spec.capabilities.native_tactics)))
                self.assertEqual(len(spec.capabilities.native_tactics_sha or ""), 24)
                self.assertEqual(spec.args, ("--ndjson", "--load-dynlib", str(so_ok)))
                self.assertNotIn("LEAN_SERVER_PRECOMPILED_SO", spec.env)
                self.assertNotIn("LEAN_REPL_CANCEL_FD", spec.env)

                for bad_spec in (str(so_bad), str(so_stale)):
                    c_bad = probe_repl_capabilities(str(repl), {"PATH": "/usr/bin:/bin"}, str(base), dynlib_spec=bad_spec)
                    self.assertFalse(c_bad.native_tactics)
                    self.assertIsNone(c_bad.native_tactics_sha)

                for alias in ("repro", "reproducible", "physical", "REPRO"):
                    os.environ["LEAN_SERVER_PROFILE"] = alias
                    self.assertTrue(is_repro_profile())
                    spec_r = get_repl_launch_spec(str(base), str(repl), base_env={"PATH": "/usr/bin:/bin"})
                    self.assertFalse(spec_r.capabilities.native_tactics)
                    self.assertNotIn("--load-dynlib", spec_r.args)
            finally:
                for k, v in saved.items():
                    os.environ.pop(k, None) if v is None else os.environ.__setitem__(k, v)

    def test_build_bwrap_prefix(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            base = Path(td).resolve()
            proj, sysroot, rdir, lp1, ld1 = [base / n for n in ("proj", "sysroot", "rdir", "lp1", "ld1")]
            for d in (proj, sysroot, rdir, lp1, ld1):
                d.mkdir()
            rbin, so = rdir / "repl", base / "t.so"
            rbin.write_bytes(b"ELF")
            so.write_bytes(b"SO")
            cmd = build_bwrap_prefix(str(proj), str(rbin), str(sysroot), lean_path=f"{lp1}:{lp1}", ld_library_path=str(ld1), extra_ro_paths=[str(so)], bwrap_bin="/usr/bin/bwrap")
            assert cmd is not None
            self.assertEqual(cmd[0], "/usr/bin/bwrap")
            self.assertIn("--unshare-pid", cmd)
            self.assertEqual(cmd[-3:], ["--chdir", str(proj), "--"])
            self.assertEqual(cmd.count(str(lp1)), 2)
            cmd_np = build_bwrap_prefix(str(proj), str(rbin), str(sysroot), unshare_pid=False, bwrap_bin="/usr/bin/bwrap")
            assert cmd_np is not None
            self.assertNotIn("--unshare-pid", cmd_np)

    def test_native_tactics_c_level_closure_and_march_native(self) -> None:
        sys.path.insert(0, str(_shims.REPO_ROOT / "scripts"))
        import build_native_mathlib_tactics as bnt

        with tempfile.TemporaryDirectory() as td:
            proj = Path(td)
            ir = proj / ".lake" / "build" / "ir" / "Mathlib"
            pkg_ir = proj / ".lake" / "packages" / "aesop" / ".lake" / "build" / "ir"
            ir.mkdir(parents=True)
            pkg_ir.mkdir(parents=True)
            (ir / "Root.c").write_text("lean_object* initialize_Aesop(uint8_t builtin);\nLEAN_EXPORT lean_object* initialize_Mathlib_Root(uint8_t b) {}\n")
            (pkg_ir / "Aesop.c").write_text("LEAN_EXPORT lean_object* initialize_Aesop(uint8_t b) {}\n")
            (ir / "Unused.c").write_text("LEAN_EXPORT lean_object* initialize_Mathlib_Unused(uint8_t b) {}\n")
            closure, missing = bnt.compute_c_level_closure(proj, ["Mathlib.Root"])
            self.assertEqual(missing, [])
            self.assertEqual([s for s, _ in closure], ["Mathlib_Root", "Aesop"])
            self.assertIn("-march=native", Path(bnt.__file__).read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
