#!/usr/bin/env python3
"""Build a self-contained curated native Mathlib tactics `.so` (`Lean.loadDynlib`) + optional A/B check."""

from __future__ import annotations

import argparse
import concurrent.futures
import ctypes
import hashlib
import json
import os
import re
import shlex
import statistics
import subprocess
import sys
import tempfile
import time
from collections import deque
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "server"))

DEFAULT_TACTIC_ROOTS = (
    "Mathlib.Tactic.Ring", "Mathlib.Tactic.Linarith", "Mathlib.Tactic.FieldSimp",
    "Mathlib.Tactic.GCongr", "Mathlib.Tactic.Positivity", "Mathlib.Tactic.NormNum",
    "Mathlib.Tactic.Abel", "Mathlib.Tactic.LinearCombination", "Mathlib.Tactic.Group",
    "Mathlib.Tactic.Tauto", "Mathlib.Tactic.Zify", "Mathlib.Tactic.Qify",
    "Mathlib.Tactic.Rify", "Mathlib.Tactic.CancelDenoms", "Aesop",
)
_EXPORT_INIT_RE = re.compile(rb"LEAN_EXPORT\s+lean_object\*\s+initialize_([A-Za-z0-9_]+)\(")
_DEP_INIT_RE = re.compile(rb"lean_object\*\s+(?:runtime_|meta_)?initialize_([A-Za-z0-9_]+)\(uint8_t")
AB_WORKLOAD = (
    ("nlinarith", "theorem _nt_nlin_{i} (x y : ℝ) (h1 : x ≥ {k}) (h2 : y ≥ {k}) : x * y + x + y ≥ {k} * {k} + 2 * {k} := by nlinarith"),
    ("field_simp", "theorem _nt_fsimp_{i} (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) : ({k} : ℝ) / a + 1 / b = ({k} * b + a) / (a * b) := by field_simp"),
    ("ring", "theorem _nt_ring_{i} (a b c : ℝ) : (a + b + {k} * c)^3 = a^3 + 3*a^2*b + 3*a*b^2 + b^3 + 3*{k}*a^2*c + 6*{k}*a*b*c + 3*{k}*b^2*c + 3*{k}^2*a*c^2 + 6*{k}^2*b*c^2 - 3*{k}^2*b*c^2 + {k}^3*c^3 := by ring"),
    ("gcongr", "theorem _nt_gcongr_{i} (a b c d : ℝ) (h1 : a ≤ b) (h2 : c ≤ d) : a + {k} * c ≤ b + {k} * d := by gcongr"),
    ("positivity", "theorem _nt_pos_{i} (x y : ℝ) : (0 : ℝ) ≤ x^2 + {k} * y^2 + {k} := by positivity"),
    ("linarith", "theorem _nt_lin_{i} (a b c : ℝ) (h1 : a + b ≤ {k}) (h2 : b + c ≤ {k} + 1) (h3 : a + c ≤ {k} + 2) : 2 * a + 2 * b + 2 * c ≤ 3 * {k} + 3 := by linarith"),
    ("norm_num", "theorem _nt_nnum_{i} : ({k} : ℚ)^3 + 7 * {k} - 1 = {k} * {k} * {k} + 7 * {k} - 1 := by norm_num"),
    ("abel", "theorem _nt_abel_{i} (a b c : ℤ) : (a + {k} • b) + (c - a) = c + {k} • b := by abel"),
    ("aesop", "theorem _nt_aesop_{i} (P Q R : Prop) (h1 : P → Q) (h2 : Q → R) (hp : P ∧ True) : R ∧ ({k} = {k}) := by aesop"),
    ("omega", "theorem _nt_omega_{i} (x y : ℕ) (h1 : x + y = {k} + 10) (h2 : x ≤ {k}) : y ≥ 10 := by omega"),
    ("simp", "theorem _nt_simp_{i} (xs : List ℕ) : (xs ++ [{k}]).length = xs.length + 1 := by simp"),
)


def _read_exported_init_sym(c_file: Path) -> tuple[str | None, Path]:
    try:
        sz = c_file.stat().st_size
        with open(c_file, "rb") as f:
            if sz > 16384:
                f.seek(sz - 16384)
            m = _EXPORT_INIT_RE.search(f.read())
        if not m and sz > 16384:
            m = _EXPORT_INIT_RE.search(c_file.read_bytes())
        return (m.group(1).decode("ascii"), c_file) if m else (None, c_file)
    except OSError:
        return None, c_file


def compute_c_level_closure(project_dir: Path, roots: list[str], *, jobs: int = 16) -> tuple[list[tuple[str, Path]], list[str]]:
    bases = [b for b in (project_dir / ".lake/build/ir",) if b.is_dir()]
    if (pkgs := project_dir / ".lake/packages").is_dir():
        bases.extend(p / ".lake/build/ir" for p in sorted(pkgs.iterdir()) if (p / ".lake/build/ir").is_dir())
    mod_to_c: dict[str, Path] = {}
    all_c: list[Path] = []
    for base in bases:
        for cf in base.rglob("*.c"):
            mod_to_c.setdefault(".".join(cf.relative_to(base).with_suffix("").parts), cf)
            all_c.append(cf)

    sym_to_c: dict[str, Path] = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=min(32, max(4, jobs))) as pool:
        for sym, cf in pool.map(_read_exported_init_sym, all_c):
            if sym:
                sym_to_c.setdefault(sym, cf)
    c_to_sym = {cf: sym for sym, cf in sym_to_c.items()}

    missing, visited, ordered, q = [], set(), [], deque()
    for r in roots:
        if (cf := mod_to_c.get(r)) is None or cf not in c_to_sym:
            missing.append(r)
        elif (s := c_to_sym[cf]) not in visited:
            q.append(s)
    while q:
        if (sym := q.popleft()) in visited or sym not in sym_to_c:
            continue
        visited.add(sym)
        ordered.append((sym, cf := sym_to_c[sym]))
        try:
            data = cf.read_bytes()
        except OSError:
            continue
        q.extend(d for m in _DEP_INIT_RE.finditer(data) if (d := m.group(1).decode("ascii")) not in visited and d in sym_to_c)
    return ordered, missing


def probe_supported_opt_flags(leanc: Path, env: dict[str, str], requested_flags: list[str]) -> list[str]:
    with tempfile.TemporaryDirectory(prefix="leanc_probe_") as td:
        c_file, o_file = Path(td) / "probe.c", Path(td) / "probe.o"
        c_file.write_text("int _probe_opt(int x) { return x + 1; }\n", encoding="utf-8")
        r = subprocess.run([str(leanc), "-c", "-fPIC", *requested_flags, str(c_file), "-o", str(o_file)], env=env, capture_output=True)
        return list(requested_flags) if r.returncode == 0 and o_file.is_file() else ["-O3"]


def verify_rtld_now(so_path: Path, lean_sysroot: Path) -> tuple[bool, str]:
    lib_dir = lean_sysroot / "lib/lean"
    try:
        for name in ("libInit_shared.so", "libleanshared_1.so", "libleanshared_2.so", "libleanshared.so", "libLake_shared.so", "libInit_shared.dylib", "libleanshared.dylib"):
            if (cand := lib_dir / name).is_file():
                ctypes.CDLL(str(cand), mode=ctypes.RTLD_GLOBAL)
        ctypes.CDLL(str(so_path), mode=getattr(os, "RTLD_NOW", 2) | ctypes.RTLD_GLOBAL)
        return True, "ok"
    except OSError as exc:
        return False, str(exc)


def _git_head(project_dir: Path) -> str:
    try:
        r = subprocess.run(["git", "rev-parse", "HEAD"], cwd=project_dir, capture_output=True, text=True, timeout=5)
        return r.stdout.strip() if r.returncode == 0 else ""
    except (OSError, subprocess.SubprocessError):
        return ""


def build_shared_library(
    project_dir: Path, repl_bin: Path, roots: list[str], output_dir: Path,
    *, opt_flags: list[str], jobs: int = 32, dry_run: bool = False,
) -> dict[str, Any]:
    t0 = time.monotonic()
    project_dir, repl_bin, output_dir = project_dir.resolve(), repl_bin.resolve(), output_dir.resolve()
    closure, missing = compute_c_level_closure(project_dir, roots, jobs=jobs)
    if missing:
        raise RuntimeError(f"Missing root .c files: {missing}")
    if dry_run:
        return {"dry_run": True, "roots": roots, "closure_count": len(closure), "sample_syms": [s for s, _ in closure[:15]]}

    from lean_env import compute_workspace_fingerprint, read_manifest_mathlib_rev, resolve_lake_env_once

    env = resolve_lake_env_once(str(project_dir))
    sysroot = Path(env["LEAN_SYSROOT"])
    leanc = sysroot / "bin/leanc"
    effective_flags = probe_supported_opt_flags(leanc, env, opt_flags)
    obj_root = output_dir / "obj"
    obj_root.mkdir(parents=True, exist_ok=True)
    t_c0 = time.monotonic()

    def compile_one(item: tuple[str, Path]) -> Path:
        sym, cf = item
        out_o = obj_root / f"{sym}.o"
        if out_o.is_file() and out_o.stat().st_mtime >= cf.stat().st_mtime:
            return out_o
        r = subprocess.run([str(leanc), "-c", "-fPIC", "-DLEAN_EXPORTING", *effective_flags, str(cf), "-o", str(out_o)], cwd=project_dir, env=env, capture_output=True, text=True)
        if r.returncode != 0:
            raise RuntimeError(f"leanc failed on {sym}: {r.stderr[:400]}")
        return out_o

    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, jobs)) as pool:
        objs = list(pool.map(compile_one, closure))
    compile_s = time.monotonic() - t_c0

    fp = compute_workspace_fingerprint(str(project_dir), str(repl_bin))
    so_path, rsp_path = output_dir / f"libmathlib_tactics_{fp}.so", output_dir / f".link_{fp}.rsp"
    t_l0 = time.monotonic()
    try:
        rsp_path.write_text("\n".join(str(o) for o in objs) + "\n", encoding="utf-8")
        subprocess.run([str(leanc), "-shared", "-o", str(so_path), f"@{rsp_path}", f"-Wl,-rpath,{sysroot / 'lib/lean'}"], cwd=project_dir, env=env, check=True)
    finally:
        rsp_path.unlink(missing_ok=True)
    link_s = time.monotonic() - t_l0

    ok, msg = verify_rtld_now(so_path, sysroot)
    if not ok:
        raise RuntimeError(f"RTLD_NOW failed on {so_path}: {msg}")

    caps = json.loads(subprocess.run([str(repl_bin), "--load-dynlib", str(so_path), "--capabilities"], cwd=project_dir, env=env, input="", capture_output=True, text=True, timeout=15, check=True).stdout.strip())
    if str(so_path.resolve()) not in (caps.get("loaded_dynlibs") or []) or caps.get("failed_dynlibs"):
        raise RuntimeError(f"REPL --capabilities failed to attest {so_path}: {caps}")

    with open(so_path, "rb") as f:
        so_sha = hashlib.file_digest(f, "sha256").hexdigest()
    meta = {
        "lean_githash": str(caps.get("lean_githash") or ""),
        "mathlib_rev": read_manifest_mathlib_rev(str(project_dir)) or _git_head(project_dir),
        "workspace_fingerprint": fp, "opt_flags": effective_flags, "roots": roots,
        "modules_count": len(closure), "so_bytes": so_path.stat().st_size,
        "sha256": so_sha, "rtld_now_verified": True,
        "compile_s": round(compile_s, 2), "link_s": round(link_s, 2), "total_s": round(time.monotonic() - t0, 2),
    }
    meta_path = Path(f"{so_path}.meta.json")
    meta_path.write_text(json.dumps(meta, indent=2) + "\n", encoding="utf-8")
    return {"so_path": str(so_path), "meta_path": str(meta_path), "meta": meta}


def run_ab_benchmark(project_dir: Path, repl_bin: Path, so_path: Path, *, iters_per_tactic: int = 8, cpu_core: int | None = None) -> dict[str, Any]:
    from lean_env import read_proc_smaps_kb, resolve_lake_env_once

    project_dir, repl_bin, so_path = project_dir.resolve(), repl_bin.resolve(), so_path.resolve()
    env = {k: v for k, v in resolve_lake_env_once(str(project_dir)).items() if k not in ("LEAN_REPL_CANCEL_FD", "LEAN_SERVER_PRECOMPILED_SO")}
    env["LEAN_NUM_THREADS"] = "1"
    pin = ["taskset", "-c", str(cpu_core)] if cpu_core is not None and sys.platform.startswith("linux") else []

    def run_mode(label: str, extra_args: list[str]) -> dict[str, Any]:
        p = subprocess.Popen([*pin, str(repl_bin), "--ndjson", "--leak-env", *extra_args], cwd=project_dir, env=env, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, bufsize=1)
        assert p.stdin and p.stdout
        try:
            def call(obj: dict[str, Any]) -> tuple[dict[str, Any], float]:
                t0 = time.perf_counter()
                p.stdin.write(json.dumps(obj) + "\n")
                p.stdin.flush()
                ln = p.stdout.readline()
                assert ln, f"{label} EOF: {p.stderr.read() if p.stderr else ''}"
                return json.loads(ln), (time.perf_counter() - t0) * 1000.0

            r0, import_ms = call({"cmd": "import Mathlib", "rid": f"{label}-hdr"})
            assert r0.get("env") == 0 and not r0.get("messages"), r0
            per_tactic: dict[str, list[float]] = {n: [] for n, _ in AB_WORKLOAD}
            for it in range(-1, iters_per_tactic):
                for name, tmpl in AB_WORKLOAD:
                    r, ms = call({"cmd": tmpl.format(i=999 if it < 0 else it, k=2 if it < 0 else it + 3), "env": 0, "ephemeral": True, "rid": f"{label}-{name}-{it}"})
                    assert r.get("env") == 0 and not r.get("messages"), (label, name, it, r)
                    if it >= 0:
                        per_tactic[name].append(ms)
            all_ms, smaps = [x for xs in per_tactic.values() for x in xs], read_proc_smaps_kb(p.pid)
            return {
                "label": label, "import_ms": round(import_ms, 1),
                "overall_mean_ms": round(statistics.mean(all_ms), 2), "overall_p50_ms": round(statistics.median(all_ms), 2),
                "private_dirty_mib": round(smaps.get("Private_Dirty", 0) / 1024.0, 1), "pss_mib": round(smaps.get("Pss", 0) / 1024.0, 1),
                "per_tactic_p50_ms": {k: round(statistics.median(v), 2) for k, v in per_tactic.items()},
            }
        finally:
            try:
                p.stdin.close()
            except OSError:
                pass
            try:
                p.wait(timeout=5)
            except subprocess.TimeoutExpired:
                p.kill()
                p.wait(timeout=2)
            for s in (p.stdout, p.stderr):
                if s is not None:
                    try:
                        s.close()
                    except OSError:
                        pass

    interp, native = run_mode("interpreted", []), run_mode("native_so", ["--load-dynlib", str(so_path)])
    return {
        "interpreted": interp, "native_so": native,
        "overall_mean_speedup": round(interp["overall_mean_ms"] / max(0.01, native["overall_mean_ms"]), 3),
        "overall_p50_speedup": round(interp["overall_p50_ms"] / max(0.01, native["overall_p50_ms"]), 3),
        "per_tactic_speedup": {k: round(interp["per_tactic_p50_ms"][k] / max(0.01, native["per_tactic_p50_ms"][k]), 3) for k in interp["per_tactic_p50_ms"]},
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Build curated native Mathlib tactics .so and optional A/B benchmark")
    for flag, kw in (
        ("--project-dir", {"default": str(REPO_ROOT / "mathlib4")}), ("--repl-bin", {"default": str(REPO_ROOT / "repl/.lake/build/bin/repl")}),
        ("--output-dir", {"default": str(REPO_ROOT / "native_tactics")}), ("--roots", {"nargs": "*", "default": list(DEFAULT_TACTIC_ROOTS)}),
        ("--opt-flags", {"default": "-O3 -march=native"}), ("--jobs", {"type": int, "default": 32}),
        ("--dry-run", {"action": "store_true"}), ("--benchmark-ab", {"action": "store_true"}),
        ("--so-path", {"default": ""}), ("--iters", {"type": int, "default": 8}),
        ("--cpu-core", {"type": int, "default": None}), ("--out-json", {"default": ""}),
    ):
        ap.add_argument(flag, **kw)
    args = ap.parse_args()

    project_dir, repl_bin, result = Path(args.project_dir), Path(args.repl_bin), {}
    if args.so_path:
        so_path: Path | None = Path(args.so_path)
    else:
        result["build"] = build_shared_library(project_dir, repl_bin, list(args.roots), Path(args.output_dir), opt_flags=shlex.split(args.opt_flags), jobs=args.jobs, dry_run=args.dry_run)
        so_path = None if args.dry_run else Path(result["build"]["so_path"])
    if args.benchmark_ab and so_path is not None:
        result["ab_benchmark"] = run_ab_benchmark(project_dir, repl_bin, so_path, iters_per_tactic=args.iters, cpu_core=args.cpu_core)
    payload = json.dumps(result, indent=2)
    if args.out_json:
        Path(args.out_json).write_text(payload + "\n", encoding="utf-8")
    print(payload)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
