"""Local unit tests for lean_env.py and OS setup script."""

from __future__ import annotations

import hashlib
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile
import time
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "server"))

from lean_env import (
    DEFAULT_STREAM_READER_LIMIT,
    build_bwrap_prefix,
    build_cpu_plan,
    capture_initial_allowed_cpus,
    compute_workspace_fingerprint,
    discover_cpu_topology,
    parse_cpu_list,
    probe_repl_capabilities,
    resolve_hugetext_path,
    verify_hugetext_binary,
)


def test_parse_cpu_list() -> None:
    assert parse_cpu_list("0-3,48-51") == [0, 1, 2, 3, 48, 49, 50, 51]
    assert parse_cpu_list("7, 55") == [7, 55]


def test_epyc_9b45_topology_striping() -> None:
    """Simulate exact EPYC 9B45 sysfs (48C/96T, 6 CCDs x 8 phys cores, i & i+48 SMT)."""
    with tempfile.TemporaryDirectory() as td:
        root = Path(td)
        (root / "online").write_text("0-95\n")
        for c in range(48):
            ccd = c // 8
            l3_lo = ccd * 8
            l3_hi = l3_lo + 7
            l3_spec = f"{l3_lo}-{l3_hi},{l3_lo + 48}-{l3_hi + 48}\n"
            for cpu in (c, c + 48):
                topo = root / f"cpu{cpu}" / "topology"
                cache = root / f"cpu{cpu}" / "cache" / "index3"
                topo.mkdir(parents=True)
                cache.mkdir(parents=True)
                (topo / "thread_siblings_list").write_text(f"{c},{c + 48}\n")
                (cache / "shared_cpu_list").write_text(l3_spec)

        plan = discover_cpu_topology(str(root))
        assert plan.orchestrator_cpu == 0
        assert plan.housekeeping_cpu == 48
        assert plan.ccd_count == 6
        assert len(plan.physical_worker_cpus) == 47
        assert len(plan.smt_worker_cpus) == 47
        assert set(plan.physical_worker_cpus) == set(range(1, 48))
        assert set(plan.smt_worker_cpus) == set(range(49, 96))
        first_six_ccds = {cpu // 8 for cpu in plan.physical_worker_cpus[:6]}
        assert first_six_ccds == {0, 1, 2, 3, 4, 5}
        assert plan.cpu_pool_order[:47] == plan.physical_worker_cpus
        assert plan.cpu_pool_order[47:] == plan.smt_worker_cpus

        sub_plan = discover_cpu_topology(str(root), allowed_cpus=set(range(8, 16)) | set(range(56, 64)))
        assert sub_plan.orchestrator_cpu == 8
        assert sub_plan.housekeeping_cpu == 56
        assert len(sub_plan.physical_worker_cpus) == 7
        assert len(sub_plan.smt_worker_cpus) == 7


def test_cpu_plan_preserves_workers_before_orchestrator_pin() -> None:
    with patch("lean_env.os.sched_getaffinity", create=True, return_value={0, 1, 2, 3, 4, 5}):
        allowed = capture_initial_allowed_cpus("")
    assert allowed == (0, 1, 2, 3, 4, 5)
    cplan = build_cpu_plan(allowed, None, profile="throughput")
    assert cplan.orchestrator_cpu == 0
    assert 0 not in cplan.worker_cpus
    assert set(cplan.worker_cpus).issubset({1, 2, 3, 4, 5})
    assert len(cplan.worker_cpus) >= 1


def test_workspace_fingerprint_tracks_toolchain_and_artifacts() -> None:
    with tempfile.TemporaryDirectory() as td:
        base = Path(td)
        proj = base / "mathlib4"
        proj.mkdir()
        (proj / "lean-toolchain").write_text("leanprover/lean4:v4.34.0-rc1\n")
        (proj / "lake-manifest.json").write_text('{"version": 1}\n')
        repl = base / "repl"
        repl.write_bytes(b"ELF")

        fp1 = compute_workspace_fingerprint(str(proj), str(repl))
        (proj / "lean-toolchain").write_text("leanprover/lean4:v4.35.0\n")
        fp2 = compute_workspace_fingerprint(str(proj), str(repl))
        assert fp2 != fp1


def test_hugetext_sidecar_binds_src_and_bin_digests() -> None:
    with tempfile.TemporaryDirectory() as td:
        base = Path(td).resolve()
        src = base / "repl"
        hdir = base / "huge"
        hdir.mkdir()
        staged = hdir / "repl"
        sidecar = hdir / "repl.src_b2b"

        src.write_bytes(b"SOURCE_V1")
        staged.write_bytes(b"BOLTED_V1")
        os.chmod(src, 0o755)
        os.chmod(staged, 0o755)
        src_b2b = hashlib.blake2b(src.read_bytes(), digest_size=16).hexdigest()
        bin_b2b = hashlib.blake2b(staged.read_bytes(), digest_size=16).hexdigest()

        # Fail-closed when .src_b2b sidecar is missing (both with and without src_path)
        assert not sidecar.exists()
        assert verify_hugetext_binary(staged, src_path=src) is False
        assert verify_hugetext_binary(staged, src_path=None) is False

        old_auto = os.environ.get("LEAN_SERVER_HUGETEXT_AUTO_STAGE")
        os.environ["LEAN_SERVER_HUGETEXT_AUTO_STAGE"] = "0"
        try:
            # Legacy single-token sidecar is rejected
            sidecar.write_text(f"{src_b2b}\n", encoding="ascii")
            assert verify_hugetext_binary(staged, src_path=src) is False
            _, ok_legacy = resolve_hugetext_path(str(src), str(hdir), require_exec=True)
            assert ok_legacy is False

            # Valid (src_b2b, bin_b2b) pair is accepted
            sidecar.write_text(f"{src_b2b} {bin_b2b}\n", encoding="ascii")
            assert verify_hugetext_binary(staged, src_path=src) is True
            assert verify_hugetext_binary(staged, src_path=None) is True
            resolved_ok, ok_pair = resolve_hugetext_path(str(src), str(hdir), require_exec=True)
            assert ok_pair is True
            assert Path(resolved_ok).resolve() == staged

            # Tampering staged binary invalidates sidecar
            staged.write_bytes(b"BOLTED_V2_MISMATCH")
            assert verify_hugetext_binary(staged, src_path=src) is False
            _, ok_bad_bin = resolve_hugetext_path(str(src), str(hdir), require_exec=True)
            assert ok_bad_bin is False

            # Changing source invalidates sidecar even when bin_b2b matches
            staged.write_bytes(b"BOLTED_V1")
            src.write_bytes(b"SOURCE_V2")
            assert verify_hugetext_binary(staged, src_path=src) is False
            _, ok_bad_src = resolve_hugetext_path(str(src), str(hdir), require_exec=True)
            assert ok_bad_src is False

            # Multi-toolchain content-addressed staging (<hdir>/<b2b16>/<fname>) does not clobber
            os.environ["LEAN_SERVER_HUGETEXT_AUTO_STAGE"] = "1"
            src_a = base / "tc_a" / "repl"
            src_b = base / "tc_b" / "repl"
            src_a.parent.mkdir()
            src_b.parent.mkdir()
            src_a.write_bytes(b"TOOLCHAIN_434_BIN")
            src_b.write_bytes(b"TOOLCHAIN_435_BIN")
            os.chmod(src_a, 0o755)
            os.chmod(src_b, 0o755)
            res_a, ok_a = resolve_hugetext_path(str(src_a), str(hdir), require_exec=True)
            res_b, ok_b = resolve_hugetext_path(str(src_b), str(hdir), require_exec=True)
            assert ok_a is True and ok_b is True
            assert res_a != res_b
            assert Path(res_a).read_bytes() == b"TOOLCHAIN_434_BIN"
            assert Path(res_b).read_bytes() == b"TOOLCHAIN_435_BIN"
            assert verify_hugetext_binary(Path(res_a), src_path=src_a) is True
            assert verify_hugetext_binary(Path(res_b), src_path=src_b) is True
        finally:
            if old_auto is None:
                os.environ.pop("LEAN_SERVER_HUGETEXT_AUTO_STAGE", None)
            else:
                os.environ["LEAN_SERVER_HUGETEXT_AUTO_STAGE"] = old_auto


def test_probe_does_not_hang_stock_repl() -> None:
    """Stock repl ignores CLI args and reads stdin until EOF; probe must return fast & false."""
    with tempfile.TemporaryDirectory() as td:
        fake_stock = Path(td) / "stock_repl.sh"
        fake_stock.write_text("#!/bin/sh\ncat >/dev/null\nexit 0\n")
        os.chmod(fake_stock, stat.S_IRWXU)

        t0 = time.perf_counter()
        caps = probe_repl_capabilities(str(fake_stock), {"PATH": "/usr/bin:/bin"}, td)
        elapsed = time.perf_counter() - t0
        assert elapsed < 2.0, f"Probe hung on stock repl ({elapsed:.2f}s)"
        assert caps.ndjson is False
        assert caps.ephemeral is False
        assert caps.leak_env is False


def test_probe_detects_patched_ndjson_two_exchange() -> None:
    """Patched repl advertising --capabilities + passing 2-exchange NDJSON + ephemeral env==0 is detected."""
    with tempfile.TemporaryDirectory() as td:
        fake_patched = Path(td) / "patched_repl.py"
        fake_patched.write_text(
            f"#!{sys.executable}\n"
            "import json, sys\n"
            "if '--capabilities' in sys.argv:\n"
            "    print(json.dumps({'repl_capabilities': True, 'ndjson': True, 'ephemeral': True, 'leak_env': True}))\n"
            "    sys.exit(0)\n"
            "if '--ndjson' in sys.argv:\n"
            "    idx = 0\n"
            "    for line in sys.stdin:\n"
            "        if not line.strip():\n"
            "            continue\n"
            "        req = json.loads(line)\n"
            "        if req.get('ephemeral') and 'env' in req:\n"
            "            print(json.dumps({'env': req['env']}), flush=True)\n"
            "        else:\n"
            "            print(json.dumps({'env': idx}), flush=True)\n"
            "            idx += 1\n"
            "    sys.exit(0)\n"
        )
        os.chmod(fake_patched, stat.S_IRWXU)

        caps = probe_repl_capabilities(str(fake_patched), {"PATH": "/usr/bin:/bin"}, td)
        assert caps.ndjson is True
        assert caps.ephemeral is True
        assert caps.leak_env is True


def test_stream_limit_and_setup_os_script_hygiene() -> None:
    assert DEFAULT_STREAM_READER_LIMIT == 16 * 1024 * 1024
    setup_os = Path(__file__).resolve().parent.parent / "scripts" / "setup_os.sh"
    text = setup_os.read_text(encoding="utf-8")
    assert "stage_oleans_tmpfs" not in text
    res = subprocess.run(["bash", "-n", str(setup_os)], capture_output=True, text=True)
    assert res.returncode == 0, res.stderr


def test_probe_detects_rid_and_heartbeats_and_rejects_liar() -> None:
    """Live 2-exchange probe verifies `ephemeral`, `rid` echo & `heartbeats` rather than trusting `--capabilities`."""
    with tempfile.TemporaryDirectory() as td:
        honest = Path(td) / "honest_repl.py"
        honest.write_text(
            f"#!{sys.executable}\n"
            "import json, sys\n"
            "if '--capabilities' in sys.argv:\n"
            "    print(json.dumps({'repl_capabilities': True, 'ndjson': True, 'ephemeral': True, 'leak_env': True, 'rid': True, 'rid_echo': True, 'heartbeats': True}))\n"
            "    sys.exit(0)\n"
            "if '--ndjson' in sys.argv:\n"
            "    idx = 0\n"
            "    for line in sys.stdin:\n"
            "        if not line.strip(): continue\n"
            "        req = json.loads(line)\n"
            "        env_out = req['env'] if (req.get('ephemeral') and 'env' in req) else idx\n"
            "        if not (req.get('ephemeral') and 'env' in req): idx += 1\n"
            "        out = {'env': env_out, 'heartbeats': 1234 + idx}\n"
            "        if 'rid' in req: out['rid'] = req['rid']\n"
            "        print(json.dumps(out), flush=True)\n"
            "    sys.exit(0)\n"
        )
        os.chmod(honest, stat.S_IRWXU)
        caps = probe_repl_capabilities(str(honest), {"PATH": "/usr/bin:/bin"}, td)
        assert caps.ndjson is True
        assert caps.ephemeral is True
        assert caps.rid is True
        assert caps.rid_echo is True
        assert caps.heartbeats is True

        liar = Path(td) / "liar_repl.py"
        liar.write_text(
            f"#!{sys.executable}\n"
            "import json, sys\n"
            "if '--capabilities' in sys.argv:\n"
            "    print(json.dumps({'repl_capabilities': True, 'ndjson': True, 'ephemeral': True, 'rid': True, 'heartbeats': True}))\n"
            "    sys.exit(0)\n"
            "if '--ndjson' in sys.argv:\n"
            "    idx = 0\n"
            "    for line in sys.stdin:\n"
            "        if not line.strip(): continue\n"
            "        json.loads(line)\n"
            "        print(json.dumps({'env': idx}), flush=True)\n"
            "        idx += 1\n"
            "    sys.exit(0)\n"
        )
        os.chmod(liar, stat.S_IRWXU)
        caps_liar = probe_repl_capabilities(str(liar), {"PATH": "/usr/bin:/bin"}, td)
        assert caps_liar.ndjson is True
        assert caps_liar.ephemeral is False
        assert caps_liar.rid is False
        assert caps_liar.rid_echo is False
        assert caps_liar.heartbeats is False


def test_build_bwrap_prefix() -> None:
    """Verify bwrap prefix includes network/PID isolation and deduplicated read-only binds."""
    with tempfile.TemporaryDirectory() as td:
        base = Path(td).resolve()
        proj = base / "proj"
        sysroot = base / "sysroot"
        repl_dir = base / "repl_bin"
        lp1 = base / "lp1"
        ld1 = base / "ld1"
        for d in (proj, sysroot, repl_dir, lp1, ld1):
            d.mkdir()
        repl_bin = repl_dir / "repl"
        repl_bin.write_bytes(b"ELF")

        cmd = build_bwrap_prefix(
            str(proj),
            str(repl_bin),
            str(sysroot),
            lean_path=f"{lp1}:{lp1}",
            ld_library_path=str(ld1),
            unshare_pid=True,
            bwrap_bin="/usr/bin/bwrap",
        )
        assert cmd is not None
        assert cmd[0] == "/usr/bin/bwrap"
        assert "--unshare-net" in cmd
        assert "--unshare-pid" in cmd
        assert "--die-with-parent" in cmd
        assert cmd[-3:] == ["--chdir", str(proj), "--"]
        for expected in (str(sysroot), str(repl_dir), str(proj), str(lp1), str(ld1)):
            assert cmd.count(expected) == 2 or expected == str(proj)
        assert cmd.count(str(lp1)) == 2

        cmd_nopid = build_bwrap_prefix(
            str(proj),
            str(repl_bin),
            str(sysroot),
            unshare_pid=False,
            bwrap_bin="/usr/bin/bwrap",
        )
        assert cmd_nopid is not None
        assert "--unshare-net" in cmd_nopid
        assert "--unshare-pid" not in cmd_nopid


class TestLeanEnv(unittest.TestCase):
    def test_all_lean_env_invariants(self) -> None:
        test_parse_cpu_list()
        test_epyc_9b45_topology_striping()
        test_cpu_plan_preserves_workers_before_orchestrator_pin()
        test_workspace_fingerprint_tracks_toolchain_and_artifacts()
        test_hugetext_sidecar_binds_src_and_bin_digests()
        test_probe_does_not_hang_stock_repl()
        test_probe_detects_patched_ndjson_two_exchange()
        test_stream_limit_and_setup_os_script_hygiene()
        test_probe_detects_rid_and_heartbeats_and_rejects_liar()
        test_build_bwrap_prefix()


if __name__ == "__main__":
    unittest.main()
