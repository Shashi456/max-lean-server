#!/usr/bin/env python3
"""Build a self-contained curated native Mathlib tactics `.so` (`Lean.loadDynlib`) + isolated A/B benchmark.

Zero mutations to `mathlib4/.lake/build/`:
1. Indexes all `.c` files across `mathlib4/.lake/build/ir` and `.lake/packages/*/.lake/build/ir`
   by their exported `initialize_<sym>` function and runs an exact C-level BFS closure from the
   curated Mathlib tactic roots (guarantees 100% of transitive `public`/`private`/`meta`/package
   C dependencies are included, leaving only Lean core symbols provided by `libleanshared`).
2. Compiles each closure `.c` file into `<output-dir>/obj/` in parallel using
   `leanc -c -fPIC -DLEAN_EXPORTING -O3 -march=znver5` (configurable via `--opt-flags`).
3. Links all closure `.o` files into `libmathlib_tactics_<fp>.so` via `leanc -shared`,
   verifies zero unresolved symbols (`RTLD_NOW` against Lean's shared libraries), and attests
   via `repl --load-dynlib <so> --capabilities` (`loaded_dynlibs`).
4. Writes `<so>.meta.json` (`lean_githash`, `mathlib_rev`, `workspace_fingerprint`, `opt_flags`,
   `roots`, `sha256`) validated by `lean_env.py::resolve_dynlib_paths`.
5. Optionally runs a controlled side-by-side interpreted vs native A/B latency, memory, and
   verdict-parity benchmark across all 11 Mathlib tactics on a single isolated `repl` worker.
"""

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

DEFAULT_TACTIC_ROOTS: tuple[str, ...] = (
    "Mathlib.Tactic.Ring",
    "Mathlib.Tactic.Linarith",
    "Mathlib.Tactic.FieldSimp",
    "Mathlib.Tactic.GCongr",
    "Mathlib.Tactic.Positivity",
    "Mathlib.Tactic.NormNum",
    "Mathlib.Tactic.Abel",
    "Mathlib.Tactic.LinearCombination",
    "Mathlib.Tactic.Group",
    "Mathlib.Tactic.Tauto",
    "Mathlib.Tactic.Zify",
    "Mathlib.Tactic.Qify",
    "Mathlib.Tactic.Rify",
    "Mathlib.Tactic.CancelDenoms",
    "Aesop",
)

_EXPORT_INIT_RE = re.compile(rb"LEAN_EXPORT\s+lean_object\*\s+initialize_([A-Za-z0-9_]+)\(")
_DEP_INIT_RE = re.compile(rb"lean_object\*\s+(?:runtime_|meta_)?initialize_([A-Za-z0-9_]+)\(uint8_t")

AB_WORKLOAD: list[tuple[str, str]] = [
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
]


def _ir_search_bases(project_dir: Path) -> list[Path]:
    bases: list[Path] = []
    main_ir = project_dir / ".lake" / "build" / "ir"
    if main_ir.is_dir():
        bases.append(main_ir)
    pkgs = project_dir / ".lake" / "packages"
    if pkgs.is_dir():
        for pkg in sorted(pkgs.iterdir()):
            ir_dir = pkg / ".lake" / "build" / "ir"
            if ir_dir.is_dir():
                bases.append(ir_dir)
    return bases


def _read_exported_init_sym(c_file: Path) -> tuple[str | None, Path]:
    try:
        sz = c_file.stat().st_size
        with open(c_file, "rb") as f:
            if sz > 16384:
                f.seek(sz - 16384)
            tail = f.read()
        m = _EXPORT_INIT_RE.search(tail)
        if m:
            return m.group(1).decode("ascii"), c_file
        if sz > 16384:
            full = c_file.read_bytes()
            m2 = _EXPORT_INIT_RE.search(full)
            if m2:
                return m2.group(1).decode("ascii"), c_file
    except OSError:
        pass
    return None, c_file


def index_workspace_c_files(project_dir: Path, *, jobs: int = 16) -> tuple[dict[str, Path], dict[str, Path]]:
    """Index all workspace & package `.c` files by exported `initialize_<sym>` and module name."""
    all_c: list[tuple[str, Path]] = []
    for base in _ir_search_bases(project_dir):
        for root, _, files in os.walk(base):
            for fn in files:
                if fn.endswith(".c"):
                    cf = Path(root) / fn
                    rel = cf.relative_to(base).with_suffix("")
                    mod_name = ".".join(rel.parts)
                    all_c.append((mod_name, cf))

    mod_to_c: dict[str, Path] = {}
    for mod_name, cf in all_c:
        mod_to_c.setdefault(mod_name, cf)

    sym_to_c: dict[str, Path] = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=min(32, max(4, jobs))) as pool:
        for sym, cf in pool.map(_read_exported_init_sym, [cf for _, cf in all_c]):
            if sym and sym not in sym_to_c:
                sym_to_c[sym] = cf
    return sym_to_c, mod_to_c


def compute_c_level_closure(
    project_dir: Path,
    roots: list[str],
    *,
    jobs: int = 16,
) -> tuple[list[tuple[str, Path]], list[str]]:
    """Compute exact C-level transitive closure of `initialize_*` dependencies starting from `roots`."""
    sym_to_c, mod_to_c = index_workspace_c_files(project_dir, jobs=jobs)
    c_to_sym: dict[Path, str] = {cf: sym for sym, cf in sym_to_c.items()}

    missing_roots: list[str] = []
    visited: set[str] = set()
    ordered: list[tuple[str, Path]] = []
    q: deque[str] = deque()

    for root in roots:
        cf = mod_to_c.get(root)
        if cf is None or cf not in c_to_sym:
            missing_roots.append(root)
            continue
        sym = c_to_sym[cf]
        if sym not in visited:
            q.append(sym)

    while q:
        sym = q.popleft()
        if sym in visited:
            continue
        cf = sym_to_c.get(sym)
        if cf is None:
            continue
        visited.add(sym)
        ordered.append((sym, cf))
        try:
            data = cf.read_bytes()
        except OSError:
            continue
        for m in _DEP_INIT_RE.finditer(data):
            dep = m.group(1).decode("ascii")
            if dep not in visited and dep in sym_to_c:
                q.append(dep)

    return ordered, missing_roots


def probe_supported_opt_flags(leanc: Path, env: dict[str, str], requested_flags: list[str]) -> list[str]:
    """Verify requested C opt flags (e.g. `-O3 -march=znver5`) work with `leanc`, else fall back to `-O3`."""
    with tempfile.TemporaryDirectory(prefix="leanc_probe_") as td:
        c_file = Path(td) / "probe.c"
        o_file = Path(td) / "probe.o"
        c_file.write_text("int _probe_znver5(int x) { return x + 1; }\n", encoding="utf-8")
        r = subprocess.run(
            [str(leanc), "-c", "-fPIC", *requested_flags, str(c_file), "-o", str(o_file)],
            env=env,
            capture_output=True,
            text=True,
        )
        if r.returncode == 0 and o_file.is_file():
            return list(requested_flags)
        return ["-O3"]


def verify_rtld_now(so_path: Path, lean_sysroot: Path) -> tuple[bool, str]:
    """Load Lean's shared runtime globally and verify `so_path` with `RTLD_NOW` (zero unresolved symbols)."""
    lib_dir = lean_sysroot / "lib" / "lean"
    preload_names = (
        "libInit_shared.so",
        "libleanshared_1.so",
        "libleanshared_2.so",
        "libleanshared.so",
        "libLake_shared.so",
        "libInit_shared.dylib",
        "libleanshared.dylib",
    )
    try:
        for name in preload_names:
            cand = lib_dir / name
            if cand.is_file():
                ctypes.CDLL(str(cand), mode=ctypes.RTLD_GLOBAL)
        rtld_now = getattr(os, "RTLD_NOW", 2)
        ctypes.CDLL(str(so_path), mode=rtld_now | ctypes.RTLD_GLOBAL)
        return True, "ok"
    except OSError as exc:
        return False, str(exc)


def read_mathlib_rev(project_dir: Path) -> str:
    manifest = project_dir / "lake-manifest.json"
    if manifest.is_file():
        data = json.loads(manifest.read_text(encoding="utf-8"))
        for pkg in data.get("packages") or []:
            if isinstance(pkg, dict) and pkg.get("name") == "mathlib":
                rev = str(pkg.get("rev") or "")
                if rev:
                    return rev
    try:
        r = subprocess.run(["git", "rev-parse", "HEAD"], cwd=project_dir, capture_output=True, text=True, timeout=5)
        if r.returncode == 0:
            return r.stdout.strip()
    except (OSError, subprocess.SubprocessError):
        pass
    return ""


def build_shared_library(
    project_dir: Path,
    repl_bin: Path,
    roots: list[str],
    output_dir: Path,
    *,
    opt_flags: list[str],
    jobs: int = 32,
    dry_run: bool = False,
) -> dict[str, Any]:
    t0 = time.monotonic()
    closure, missing_roots = compute_c_level_closure(project_dir, roots, jobs=jobs)
    print(f"[closure] roots={len(roots)} -> {len(closure)} C-level modules ({len(missing_roots)} missing roots) in {time.monotonic() - t0:.2f}s")
    if missing_roots:
        raise RuntimeError(f"Missing root .c files: {missing_roots}")
    if dry_run:
        return {
            "dry_run": True,
            "roots": roots,
            "closure_count": len(closure),
            "sample_syms": [s for s, _ in closure[:15]],
        }

    sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "server"))
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    from lean_env import compute_workspace_fingerprint, resolve_lake_env_once

    env = resolve_lake_env_once(str(project_dir))
    sysroot = Path(env["LEAN_SYSROOT"])
    leanc = sysroot / "bin" / "leanc"
    assert leanc.is_file(), f"leanc not found at {leanc}"

    effective_flags = probe_supported_opt_flags(leanc, env, opt_flags)
    print(f"[leanc] effective opt flags: {' '.join(effective_flags)}")

    obj_root = output_dir / "obj"
    obj_root.mkdir(parents=True, exist_ok=True)

    t_compile0 = time.monotonic()
    objs: list[Path] = []

    def compile_one(item: tuple[str, Path]) -> Path:
        sym, c_file = item
        out_o = obj_root / f"{sym}.o"
        if out_o.is_file() and out_o.stat().st_mtime >= c_file.stat().st_mtime:
            return out_o
        cmd = [
            str(leanc),
            "-c",
            "-fPIC",
            "-DLEAN_EXPORTING",
            *effective_flags,
            str(c_file),
            "-o",
            str(out_o),
        ]
        r = subprocess.run(cmd, cwd=project_dir, env=env, capture_output=True, text=True)
        if r.returncode != 0:
            raise RuntimeError(f"leanc failed on {sym} ({c_file}): {r.stderr[:400]}")
        return out_o

    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, jobs)) as pool:
        for idx, obj in enumerate(pool.map(compile_one, closure), 1):
            objs.append(obj)
            if idx % 200 == 0 or idx == len(closure):
                print(f"[compile] {idx}/{len(closure)} objects ({time.monotonic() - t_compile0:.1f}s)")
    compile_s = time.monotonic() - t_compile0

    fp = compute_workspace_fingerprint(str(project_dir), str(repl_bin))
    output_dir.mkdir(parents=True, exist_ok=True)
    so_path = output_dir / f"libmathlib_tactics_{fp}.so"

    t_link0 = time.monotonic()
    with tempfile.NamedTemporaryFile("w", suffix=".rsp", delete=False, encoding="utf-8") as rsp:
        for obj in objs:
            rsp.write(f"{obj}\n")
        rsp_path = Path(rsp.name)
    try:
        link_cmd = [
            str(leanc),
            "-shared",
            "-o",
            str(so_path),
            f"@{rsp_path}",
            f"-Wl,-rpath,{sysroot / 'lib' / 'lean'}",
        ]
        print(f"[link] linking {len(objs)} objects -> {so_path.name}")
        subprocess.run(link_cmd, cwd=project_dir, env=env, check=True)
    finally:
        rsp_path.unlink(missing_ok=True)
    link_s = time.monotonic() - t_link0

    rtld_ok, rtld_msg = verify_rtld_now(so_path, sysroot)
    if not rtld_ok:
        raise RuntimeError(f"RTLD_NOW verification failed on {so_path}: {rtld_msg}")
    print(f"[verify] RTLD_NOW zero-unresolved-symbol check PASS")

    p_cap = subprocess.run(
        [str(repl_bin), "--load-dynlib", str(so_path), "--capabilities"],
        cwd=project_dir,
        env=env,
        input="",
        capture_output=True,
        text=True,
        timeout=15,
        check=True,
    )
    caps = json.loads(p_cap.stdout.strip())
    canon_so = str(so_path.resolve())
    if canon_so not in (caps.get("loaded_dynlibs") or []) or (caps.get("failed_dynlibs") or []):
        raise RuntimeError(f"REPL --capabilities failed to attest {canon_so}: {caps} stderr={p_cap.stderr}")

    h = hashlib.sha256()
    with open(so_path, "rb") as f:
        while chunk := f.read(1024 * 1024):
            h.update(chunk)
    meta = {
        "lean_githash": str(caps.get("lean_githash") or ""),
        "mathlib_rev": read_mathlib_rev(project_dir),
        "workspace_fingerprint": fp,
        "opt_flags": effective_flags,
        "roots": roots,
        "modules_count": len(closure),
        "so_bytes": so_path.stat().st_size,
        "sha256": h.hexdigest(),
        "rtld_now_verified": True,
        "compile_s": round(compile_s, 2),
        "link_s": round(link_s, 2),
        "total_s": round(time.monotonic() - t0, 2),
    }
    meta_path = Path(str(so_path) + ".meta.json")
    meta_path.write_text(json.dumps(meta, indent=2) + "\n", encoding="utf-8")
    print(f"[done] {so_path} ({meta['so_bytes'] / (1024 * 1024):.1f} MiB), meta={meta_path}")
    return {"so_path": str(so_path), "meta_path": str(meta_path), "meta": meta}


def run_ab_benchmark(
    project_dir: Path,
    repl_bin: Path,
    so_path: Path,
    *,
    iters_per_tactic: int = 8,
    cpu_core: int | None = None,
) -> dict[str, Any]:
    """Controlled side-by-side interpreted vs native `.so` benchmark + exact verdict parity check."""
    sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "server"))
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    from lean_env import read_proc_smaps_kb, resolve_lake_env_once

    env = resolve_lake_env_once(str(project_dir))
    env["LEAN_NUM_THREADS"] = "1"
    env.pop("LEAN_REPL_CANCEL_FD", None)
    env.pop("LEAN_SERVER_PRECOMPILED_SO", None)

    def run_mode(label: str, extra_args: list[str]) -> dict[str, Any]:
        cmd = [str(repl_bin), "--ndjson", "--leak-env", *extra_args]
        if cpu_core is not None and sys.platform.startswith("linux"):
            cmd = ["taskset", "-c", str(cpu_core), *cmd]
        p = subprocess.Popen(
            cmd,
            cwd=project_dir,
            env=env,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            bufsize=1,
        )
        assert p.stdin and p.stdout
        try:
            def call(obj: dict[str, Any]) -> tuple[dict[str, Any], float]:
                t0 = time.perf_counter()
                p.stdin.write(json.dumps(obj) + "\n")
                p.stdin.flush()
                ln = p.stdout.readline()
                assert ln, f"{label} EOF! stderr={p.stderr.read() if p.stderr else ''}"
                return json.loads(ln), (time.perf_counter() - t0) * 1000.0

            r0, import_ms = call({"cmd": "import Mathlib", "rid": f"{label}-hdr"})
            assert r0.get("env") == 0 and not r0.get("messages"), r0

            for name, tmpl in AB_WORKLOAD:
                rw, _ = call({"cmd": tmpl.format(i=999, k=2), "env": 0, "ephemeral": True, "rid": f"{label}-w-{name}"})
                assert rw.get("env") == 0 and not rw.get("messages"), (label, name, rw)

            per_tactic: dict[str, list[float]] = {name: [] for name, _ in AB_WORKLOAD}
            per_hb: dict[str, list[int]] = {name: [] for name, _ in AB_WORKLOAD}
            for it in range(iters_per_tactic):
                for name, tmpl in AB_WORKLOAD:
                    k = it + 3
                    r, ms = call({"cmd": tmpl.format(i=it, k=k), "env": 0, "ephemeral": True, "rid": f"{label}-{name}-{it}"})
                    assert r.get("env") == 0 and not r.get("messages"), (label, name, it, r)
                    per_tactic[name].append(ms)
                    if isinstance(r.get("heartbeats"), int):
                        per_hb[name].append(r["heartbeats"])

            all_ms = [x for xs in per_tactic.values() for x in xs]
            smaps = read_proc_smaps_kb(p.pid)
            return {
                "label": label,
                "import_ms": round(import_ms, 1),
                "overall_mean_ms": round(statistics.mean(all_ms), 2),
                "overall_p50_ms": round(statistics.median(all_ms), 2),
                "private_dirty_mib": round(smaps.get("Private_Dirty", 0) / 1024.0, 1),
                "pss_mib": round(smaps.get("Pss", 0) / 1024.0, 1),
                "per_tactic_p50_ms": {k: round(statistics.median(v), 2) for k, v in per_tactic.items()},
                "per_tactic_p50_hb": {k: int(statistics.median(v)) if v else 0 for k, v in per_hb.items()},
            }
        finally:
            try:
                p.stdin.close()
            except OSError:
                pass
            p.wait(timeout=5)

    interp = run_mode("interpreted", [])
    native = run_mode("native_so", ["--load-dynlib", str(so_path)])
    speedups = {
        k: round(interp["per_tactic_p50_ms"][k] / max(0.01, native["per_tactic_p50_ms"][k]), 3)
        for k in interp["per_tactic_p50_ms"]
    }
    return {
        "interpreted": interp,
        "native_so": native,
        "overall_mean_speedup": round(interp["overall_mean_ms"] / max(0.01, native["overall_mean_ms"]), 3),
        "overall_p50_speedup": round(interp["overall_p50_ms"] / max(0.01, native["overall_p50_ms"]), 3),
        "per_tactic_speedup": speedups,
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Build curated native Mathlib tactics .so and run A/B benchmark")
    ap.add_argument("--project-dir", default="/home/paws/kimina-lean-server/mathlib4")
    ap.add_argument("--repl-bin", default="/home/paws/kimina-lean-server/repl/.lake/build/bin/repl")
    ap.add_argument("--output-dir", default="/home/paws/kimina-lean-server/native_tactics")
    ap.add_argument("--roots", nargs="*", default=list(DEFAULT_TACTIC_ROOTS))
    ap.add_argument("--opt-flags", default="-O3 -march=znver5")
    ap.add_argument("--jobs", type=int, default=32)
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--benchmark-ab", action="store_true")
    ap.add_argument("--so-path", default="", help="Skip build and benchmark an existing .so")
    ap.add_argument("--iters", type=int, default=8)
    ap.add_argument("--cpu-core", type=int, default=None)
    ap.add_argument("--out-json", default="")
    args = ap.parse_args()

    project_dir = Path(args.project_dir)
    repl_bin = Path(args.repl_bin)

    result: dict[str, Any] = {}
    if args.so_path:
        so_path = Path(args.so_path)
    else:
        build_res = build_shared_library(
            project_dir,
            repl_bin,
            list(args.roots),
            Path(args.output_dir),
            opt_flags=shlex.split(args.opt_flags),
            jobs=args.jobs,
            dry_run=args.dry_run,
        )
        result["build"] = build_res
        if args.dry_run:
            payload = json.dumps(result, indent=2)
            if args.out_json:
                Path(args.out_json).write_text(payload + "\n", encoding="utf-8")
            print(payload)
            return 0
        so_path = Path(build_res["so_path"])

    if args.benchmark_ab:
        result["ab_benchmark"] = run_ab_benchmark(
            project_dir, repl_bin, so_path, iters_per_tactic=args.iters, cpu_core=args.cpu_core
        )

    payload = json.dumps(result, indent=2)
    if args.out_json:
        Path(args.out_json).write_text(payload + "\n", encoding="utf-8")
    print(payload)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
