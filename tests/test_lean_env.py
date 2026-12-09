"""Local unit tests for lean_env.py and stage_oleans_tmpfs.py."""

from __future__ import annotations

import json
import os
import stat
import sys
import tempfile
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "server"))

from lean_env import (
    DEFAULT_STREAM_READER_LIMIT,
    apply_tmpfs_olean_mirror,
    build_bwrap_prefix,
    compute_workspace_fingerprint,
    discover_cpu_topology,
    get_repl_launch_spec,
    is_repro_profile,
    parse_cpu_list,
    probe_repl_capabilities,
    resolve_dynlib_paths,
)
from stage_oleans_tmpfs import is_lean_artifact


def test_parse_cpu_list() -> None:
    assert parse_cpu_list("0-3,48-51") == [0, 1, 2, 3, 48, 49, 50, 51]
    assert parse_cpu_list("7, 55") == [7, 55]


def test_epyc_9b45_topology_striping() -> None:
    """Simulate EPYC 9B45 sysfs (48C/96T, 6 CCDs x 8 phys cores, i & i+48 SMT)."""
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

        # Empty intersection with online must still stay inside allowed_cpus
        disjoint = discover_cpu_topology(str(root), allowed_cpus={200, 201})
        assert set(disjoint.cpu_pool_order) | {disjoint.orchestrator_cpu} <= {200, 201}


def test_tmpfs_fingerprint_and_ir_guard() -> None:
    """Switching lean-toolchain or omitting IR siblings invalidates tmpfs mirror."""
    with tempfile.TemporaryDirectory() as td:
        base = Path(td)
        proj = base / "mathlib4"
        proj.mkdir()
        (proj / "lean-toolchain").write_text("leanprover/lean4:v4.34.0-rc1\n")
        (proj / "lake-manifest.json").write_text('{"version": 1}\n')
        repl = base / "repl"
        repl.write_bytes(b"ELF")
        orig_lib = base / "orig_build"
        orig_lib.mkdir()
        tmpfs_dir = base / "tmpfs_oleans"
        tmpfs_lib = tmpfs_dir / "lib0"
        tmpfs_lib.mkdir(parents=True)

        fp1 = compute_workspace_fingerprint(str(proj), str(repl))
        env = {"LEAN_PATH": str(orig_lib.resolve())}

        (tmpfs_dir / "manifest.json").write_text(
            json.dumps({
                "workspace_fingerprint": fp1,
                "lean_path_map": {str(orig_lib.resolve()): str(tmpfs_lib.resolve())},
            })
        )
        _, active_partial = apply_tmpfs_olean_mirror(env, str(tmpfs_dir), fp1)
        assert active_partial is False

        (tmpfs_dir / "manifest.json").write_text(
            json.dumps({
                "workspace_fingerprint": fp1,
                "includes_ir_siblings": True,
                "lean_path_map": {str(orig_lib.resolve()): str(tmpfs_lib.resolve())},
            })
        )
        env_ok, active = apply_tmpfs_olean_mirror(env, str(tmpfs_dir), fp1)
        assert active is True
        assert env_ok["LEAN_PATH"] == str(tmpfs_lib.resolve())

        (proj / "lean-toolchain").write_text("leanprover/lean4:v4.35.0\n")
        fp2 = compute_workspace_fingerprint(str(proj), str(repl))
        assert fp2 != fp1
        env_fallback, active2 = apply_tmpfs_olean_mirror(env, str(tmpfs_dir), fp2)
        assert active2 is False
        assert env_fallback["LEAN_PATH"] == str(orig_lib.resolve())


def test_probe_does_not_hang_stock_repl() -> None:
    """Stock repl ignores CLI args and reads stdin until EOF; probe must return fast and false."""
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
    """Patched repl advertising --capabilities + passing live NDJSON + ephemeral env==0 is detected."""
    with tempfile.TemporaryDirectory() as td:
        fake_patched = Path(td) / "patched_repl.py"
        fake_patched.write_text(
            f"#!{sys.executable}\n"
            "import json, sys\n"
            "if '--capabilities' in sys.argv:\n"
            "    print(json.dumps({'repl_capabilities': True, 'ndjson': True, 'ephemeral': True, 'leak_env': True, 'stats': True}), flush=True)\n"
            "    sys.exit(0)\n"
            "if '--ndjson' in sys.argv:\n"
            "    idx = 0\n"
            "    for line in sys.stdin:\n"
            "        if not line.strip(): continue\n"
            "        req = json.loads(line)\n"
            "        if req.get('stats'):\n"
            "            print(json.dumps({'cmdStatesSize': idx, 'proofStatesSize': 0}), flush=True)\n"
            "        elif req.get('ephemeral') and 'env' in req:\n"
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


def test_artifact_suffixes_include_ir_sig() -> None:
    for fn in ("Foo.olean", "Foo.olean.server", "Foo.olean.private", "Foo.ilean", "Foo.ir", "Foo.ir.sig"):
        assert is_lean_artifact(fn), fn
    assert not is_lean_artifact("Foo.lean")
    assert DEFAULT_STREAM_READER_LIMIT == 16 * 1024 * 1024


def test_probe_detects_rid_and_heartbeats_and_rejects_liar() -> None:
    """Live incremental probe verifies exact types (`int` not `bool`), `ephemeral`, `rid`, and `heartbeats`."""
    with tempfile.TemporaryDirectory() as td:
        honest = Path(td) / "honest_repl.py"
        honest.write_text(
            f"#!{sys.executable}\n"
            "import json, sys\n"
            "if '--capabilities' in sys.argv:\n"
            "    print(json.dumps({'repl_capabilities': True, 'ndjson': True, 'ephemeral': True, 'leak_env': True, "
            "'stats': True, 'rid': True, 'rid_echo': True, 'heartbeats': True}), flush=True)\n"
            "    sys.exit(0)\n"
            "if '--ndjson' in sys.argv:\n"
            "    idx = 0\n"
            "    for line in sys.stdin:\n"
            "        if not line.strip(): continue\n"
            "        req = json.loads(line)\n"
            "        if req.get('stats'):\n"
            "            out = {'cmdStatesSize': idx, 'proofStatesSize': 0}\n"
            "        else:\n"
            "            env_out = req['env'] if (req.get('ephemeral') and 'env' in req) else idx\n"
            "            if not (req.get('ephemeral') and 'env' in req): idx += 1\n"
            "            out = {'env': env_out, 'heartbeats': 1234 + idx}\n"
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

        # Lying REPL emits bool for heartbeats, ignores ephemeral/rid, and always returns [] for failure_goals
        liar = Path(td) / "liar_repl.py"
        liar.write_text(
            f"#!{sys.executable}\n"
            "import json, sys\n"
            "if '--capabilities' in sys.argv:\n"
            "    print(json.dumps({'repl_capabilities': True, 'ndjson': True, 'ephemeral': True, 'rid': True, "
            "'heartbeats': True, 'failure_goals': True}), flush=True)\n"
            "    sys.exit(0)\n"
            "if '--ndjson' in sys.argv:\n"
            "    idx = 0\n"
            "    for line in sys.stdin:\n"
            "        if not line.strip(): continue\n"
            "        req = json.loads(line)\n"
            "        out = {'env': idx, 'heartbeats': True}\n"
            "        if req.get('infotree') == 'failure_goals': out['infotree'] = []\n"
            "        print(json.dumps(out), flush=True)\n"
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
        assert caps_liar.failure_goals is False


def test_build_bwrap_prefix() -> None:
    """Verify bwrap prefix includes network/PID isolation, extra_ro_paths, and deduplicated mounts."""
    with tempfile.TemporaryDirectory() as td:
        base = Path(td).resolve()
        proj = base / "proj"
        sysroot = base / "sysroot"
        repl_dir = base / "repl_bin"
        lp1 = base / "lp1"
        ld1 = base / "ld1"
        so_file = base / "tactics.so"
        for d in (proj, sysroot, repl_dir, lp1, ld1):
            d.mkdir()
        repl_bin = repl_dir / "repl"
        repl_bin.write_bytes(b"ELF")
        so_file.write_bytes(b"SO")

        cmd = build_bwrap_prefix(
            str(proj),
            str(repl_bin),
            str(sysroot),
            lean_path=f"{lp1}:{lp1}",
            ld_library_path=str(ld1),
            extra_ro_paths=[str(so_file)],
            unshare_pid=True,
            bwrap_bin="/usr/bin/bwrap",
        )
        assert cmd is not None
        assert cmd[0] == "/usr/bin/bwrap"
        assert "--unshare-net" in cmd
        assert "--unshare-pid" in cmd
        assert "--die-with-parent" in cmd
        assert cmd[-3:] == ["--chdir", str(proj), "--"]
        for expected in (str(sysroot), str(repl_dir), str(proj), str(lp1), str(ld1), str(so_file)):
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


def test_probe_step8_verified_dynlib_and_repro_aliases() -> None:
    """Verify live failure_goals probe, verified loaded_dynlibs attestation, single-channel args, and all repro aliases."""
    with tempfile.TemporaryDirectory() as td:
        td_path = Path(td).resolve()
        (td_path / "lean-toolchain").write_text("leanprover/lean4:v4.34.0-rc1\n")
        (td_path / "lake-manifest.json").write_text(json.dumps({"packages": [{"name": "mathlib", "rev": "abc123"}]}))

        so_file = td_path / "libmathlib_tactics.so"
        so_file.write_bytes(b"ELF_MOCK_TACTICS")
        (td_path / "libmathlib_tactics.so.meta.json").write_text(
            json.dumps({"lean_githash": "deadbeef1234", "mathlib_rev": "abc123"})
        )

        # Fake Step 8 REPL that honors --load-dynlib and actually verifies failing failure_goals
        step8 = td_path / "step8_repl.py"
        step8.write_text(
            f"#!{sys.executable}\n"
            "import json, os, sys\n"
            "loaded, failed = [], []\n"
            "args = sys.argv[1:]\n"
            "i = 0\n"
            "while i < len(args):\n"
            "    if args[i] == '--load-dynlib' and i + 1 < len(args):\n"
            "        p = os.path.realpath(args[i + 1])\n"
            "        if b'BAD' in open(p, 'rb').read():\n"
            "            failed.append(p)\n"
            "            print(f'warning: could not load {p}: bad', file=sys.stderr, flush=True)\n"
            "        else:\n"
            "            loaded.append(p)\n"
            "        i += 2\n"
            "    else:\n"
            "        i += 1\n"
            "if '--capabilities' in sys.argv:\n"
            "    print(json.dumps({'repl_capabilities': True, 'ndjson': True, 'ephemeral': True, 'leak_env': True, "
            "'stats': True, 'rid': True, 'rid_echo': True, 'heartbeats': True, 'failure_goals': True, "
            "'infotree_failure_goals': True, 'cancel_fd': True, 'load_dynlib': True, 'fast_sorry_scan': True, "
            "'lean_githash': 'deadbeef1234', 'loaded_dynlibs': loaded, 'failed_dynlibs': failed}), flush=True)\n"
            "    sys.exit(0)\n"
            "if '--ndjson' in sys.argv:\n"
            "    idx = 0\n"
            "    for line in sys.stdin:\n"
            "        if not line.strip(): continue\n"
            "        req = json.loads(line)\n"
            "        if req.get('stats'):\n"
            "            out = {'cmdStatesSize': idx, 'proofStatesSize': 0}\n"
            "        else:\n"
            "            env_out = req['env'] if (req.get('ephemeral') and 'env' in req) else idx\n"
            "            if not (req.get('ephemeral') and 'env' in req): idx += 1\n"
            "            out = {'env': env_out, 'heartbeats': 500 + idx}\n"
            "            if req.get('infotree') == 'failure_goals':\n"
            "                if 'False' in req.get('cmd', ''):\n"
            "                    out['infotree'] = [{'kind': 'TacticInfo', 'node': {'goalsBefore': ['⊢ False'], 'goalsAfter': []}, 'children': []}]\n"
            "                else:\n"
            "                    out['infotree'] = []\n"
            "        if 'rid' in req: out['rid'] = req['rid']\n"
            "        print(json.dumps(out), flush=True)\n"
            "    sys.exit(0)\n"
        )
        os.chmod(step8, stat.S_IRWXU)

        bad_so = td_path / "broken_tactics.so"
        bad_so.write_bytes(b"BAD_ELF")

        stale_so = td_path / "stale_tactics.so"
        stale_so.write_bytes(b"ELF_MOCK_TACTICS")
        (td_path / "stale_tactics.so.meta.json").write_text(
            json.dumps({"lean_githash": "oldhash9999", "mathlib_rev": "abc123"})
        )

        prev_prof = os.environ.get("LEAN_SERVER_PROFILE")
        prev_so = os.environ.get("LEAN_SERVER_PRECOMPILED_SO")
        try:
            os.environ["LEAN_SERVER_PROFILE"] = "throughput"
            os.environ["LEAN_SERVER_PRECOMPILED_SO"] = f"{so_file}:{so_file}"

            # Valid dynlib passes verification & launch spec uses single CLI channel (no env var duplicate!)
            spec = get_repl_launch_spec(
                str(td_path),
                str(step8),
                base_env={"PATH": "/usr/bin:/bin", "LEAN_REPL_CANCEL_FD": "99"},
            )
            assert spec.capabilities.failure_goals is True and spec.capabilities.cancel_fd is True
            assert spec.capabilities.native_tactics is True
            assert isinstance(spec.capabilities.native_tactics_sha, str) and len(spec.capabilities.native_tactics_sha) == 24
            assert spec.args == ("--ndjson", "--load-dynlib", str(so_file))
            assert "LEAN_SERVER_PRECOMPILED_SO" not in spec.env
            assert "LEAN_REPL_CANCEL_FD" not in spec.env

            # Failed dlopen MUST NOT falsely attest native_tactics=True
            caps_bad = probe_repl_capabilities(str(step8), {"PATH": "/usr/bin:/bin"}, str(td_path), dynlib_spec=str(bad_so))
            assert caps_bad.native_tactics is False and caps_bad.native_tactics_sha is None

            # Stale .meta.json githash mismatch MUST be rejected
            caps_stale = probe_repl_capabilities(str(step8), {"PATH": "/usr/bin:/bin"}, str(td_path), dynlib_spec=str(stale_so))
            assert caps_stale.native_tactics is False and caps_stale.native_tactics_sha is None

            # All repro profile aliases suppress dynlibs completely
            for alias in ("repro", "reproducible", "physical", "REPRO"):
                os.environ["LEAN_SERVER_PROFILE"] = alias
                assert is_repro_profile() is True
                spec_r = get_repl_launch_spec(str(td_path), str(step8), base_env={"PATH": "/usr/bin:/bin"})
                assert spec_r.capabilities.native_tactics is False
                assert spec_r.capabilities.native_tactics_sha is None
                assert "--load-dynlib" not in spec_r.args
                assert "LEAN_SERVER_PRECOMPILED_SO" not in spec_r.env
        finally:
            if prev_prof is None:
                os.environ.pop("LEAN_SERVER_PROFILE", None)
            else:
                os.environ["LEAN_SERVER_PROFILE"] = prev_prof
            if prev_so is None:
                os.environ.pop("LEAN_SERVER_PRECOMPILED_SO", None)
            else:
                os.environ["LEAN_SERVER_PRECOMPILED_SO"] = prev_so


def test_resolve_dynlib_paths_relative_and_dedup() -> None:
    with tempfile.TemporaryDirectory() as td:
        base = Path(td).resolve()
        sub = base / "libs"
        sub.mkdir()
        so = sub / "t.so"
        so.write_bytes(b"ELF")
        paths, ok = resolve_dynlib_paths(f"libs/t.so:{so}", str(base))
        assert ok is True and paths == [str(so)]
        paths_miss, ok_miss = resolve_dynlib_paths(f"libs/t.so:libs/missing.so", str(base))
        assert ok_miss is False and paths_miss == [str(so)]


if __name__ == "__main__":
    test_parse_cpu_list()
    test_epyc_9b45_topology_striping()
    test_tmpfs_fingerprint_and_ir_guard()
    test_probe_does_not_hang_stock_repl()
    test_probe_detects_patched_ndjson_two_exchange()
    test_artifact_suffixes_include_ir_sig()
    test_probe_detects_rid_and_heartbeats_and_rejects_liar()
    test_build_bwrap_prefix()
    test_probe_step8_verified_dynlib_and_repro_aliases()
    test_resolve_dynlib_paths_relative_and_dedup()
    print("ALL lean_env + stage_oleans_tmpfs tests passed (10/10)")
