#!/usr/bin/env bash
set -euo pipefail

REPO_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
PY_BIN="${KIMINA_VENV_PY:-$REPO_DIR/.venv/bin/python}"
[ -x "$PY_BIN" ] || PY_BIN="$(command -v python3)"

REPL_DIR="${REPL_DIR:-}"; MATHLIB_DIR="${MATHLIB_DIR:-}"; DYNLIB_SO="${DYNLIB_SO:-}"
STAGE_DIR="${STAGE_DIR:-}"; BODIES_FILE="${BODIES_FILE:-}"; BOLT_BIN="${BOLT_BIN:-}"; MOUNT_TMPFS="${MOUNT_TMPFS:-1}"

usage() {
  cat <<'EOF'
Usage: scripts/build_bolt_repl.sh [options]

Build the Lean REPL with relocations + 2 MiB alignment, PGO-optimize it with
llvm-bolt on a Mathlib proof corpus, verify capabilities, and stage for HugeText.

Options:
  --repl-dir DIR      REPL checkout directory (default: $REPO_DIR/repl)
  --mathlib-dir DIR   Mathlib workspace (default: $LEAN_SERVER_PROJECT_DIR or $REPO_DIR/mathlib4)
  --dynlib-so FILE    Optional native tactics .so (default: $LEAN_SERVER_PRECOMPILED_SO or auto-detect)
  --stage-dir DIR     HugeText staging directory (default: $LEAN_SERVER_HUGETEXT_DIR or /opt/leanhuge)
  --bodies FILE       Optional JSON corpus of training proof bodies (default: built-in Mathlib corpus)
  --bolt-bin FILE     llvm-bolt executable (auto-detected from PATH or /usr/lib/llvm-*)
  --no-mount          Stage into --stage-dir without mounting huge=always tmpfs
  -h, --help          Show this help message
EOF
}

while [ $# -gt 0 ]; do
  case "$1" in
    --repl-dir) REPL_DIR="$2"; shift 2 ;;     --repl-dir=*) REPL_DIR="${1#*=}"; shift ;;
    --mathlib-dir) MATHLIB_DIR="$2"; shift 2 ;; --mathlib-dir=*) MATHLIB_DIR="${1#*=}"; shift ;;
    --dynlib-so) DYNLIB_SO="$2"; shift 2 ;;   --dynlib-so=*) DYNLIB_SO="${1#*=}"; shift ;;
    --stage-dir) STAGE_DIR="$2"; shift 2 ;;   --stage-dir=*) STAGE_DIR="${1#*=}"; shift ;;
    --bodies) BODIES_FILE="$2"; shift 2 ;;    --bodies=*) BODIES_FILE="${1#*=}"; shift ;;
    --bolt-bin) BOLT_BIN="$2"; shift 2 ;;     --bolt-bin=*) BOLT_BIN="${1#*=}"; shift ;;
    --no-mount) MOUNT_TMPFS=0; shift ;;
    -h|--help) usage; exit 0 ;;
    *) echo "Unknown option: $1" >&2; usage >&2; exit 2 ;;
  esac
done

if [ -f "$REPO_DIR/.env" ]; then
  _r="$REPL_DIR"; _m="$MATHLIB_DIR"; _d="$DYNLIB_SO"; _s="$STAGE_DIR"
  set -a; . "$REPO_DIR/.env"; set +a
  REPL_DIR="${_r:-${REPL_DIR:-}}"; MATHLIB_DIR="${_m:-${MATHLIB_DIR:-}}"
  DYNLIB_SO="${_d:-${DYNLIB_SO:-}}"; STAGE_DIR="${_s:-${STAGE_DIR:-}}"
fi

REPL_DIR="${REPL_DIR:-$REPO_DIR/repl}"
MATHLIB_DIR="${MATHLIB_DIR:-${LEAN_SERVER_PROJECT_DIR:-$REPO_DIR/mathlib4}}"
STAGE_DIR="${STAGE_DIR:-${LEAN_SERVER_HUGETEXT_DIR:-/opt/leanhuge}}"
DYNLIB_SO="${DYNLIB_SO:-${LEAN_SERVER_PRECOMPILED_SO:-}}"
DYNLIB_SO="${DYNLIB_SO%%:*}"
if [ -z "$DYNLIB_SO" ] && [ -d "$REPO_DIR/native_tactics" ]; then
  DYNLIB_SO="$(ls -1t "$REPO_DIR/native_tactics"/libmathlib_tactics_*.so 2>/dev/null | head -n 1 || true)"
fi
if [ -z "$BOLT_BIN" ]; then
  for cand in llvm-bolt llvm-bolt-19 llvm-bolt-18 /usr/lib/llvm-19/bin/llvm-bolt /usr/lib/llvm-18/bin/llvm-bolt; do
    if command -v "$cand" >/dev/null 2>&1; then BOLT_BIN="$(command -v "$cand")"; break; fi
  done
fi

[ -d "$REPL_DIR" ] || { echo "ERROR: REPL directory not found: $REPL_DIR" >&2; exit 1; }
[ -d "$MATHLIB_DIR" ] || { echo "ERROR: Mathlib directory not found: $MATHLIB_DIR" >&2; exit 1; }
[ -n "$BOLT_BIN" ] && [ -x "$BOLT_BIN" ] || { echo "ERROR: llvm-bolt not found (install llvm-bolt or pass --bolt-bin)" >&2; exit 1; }
[ -z "$BODIES_FILE" ] || [ -f "$BODIES_FILE" ] || { echo "ERROR: --bodies file not found: $BODIES_FILE" >&2; exit 1; }
[ -z "$DYNLIB_SO" ] || [ -f "$DYNLIB_SO" ] || { echo "ERROR: --dynlib-so file not found: $DYNLIB_SO" >&2; exit 1; }

SUDO=""
[ "$(id -u)" -eq 0 ] || SUDO="sudo"
WORK_DIR="$(mktemp -d "${TMPDIR:-/tmp}/bolt_repl.XXXXXX")"
trap 'rm -rf "$WORK_DIR"' EXIT

stage_install() {
  if [ -w "$STAGE_DIR" ]; then install -m "$1" "$2" "${3}.tmp" && mv -f "${3}.tmp" "$3"
  else $SUDO install -m "$1" "$2" "${3}.tmp" && $SUDO mv -f "${3}.tmp" "$3"; fi
}

stage_rm() {
  if [ -w "$STAGE_DIR" ]; then rm -f "$1"
  else $SUDO rm -f "$1"; fi
}

echo "=== [1/3] Preparing staging directory ($STAGE_DIR) ==="
if [ "$MOUNT_TMPFS" = "1" ] && [ "$(uname -s)" = "Linux" ]; then
  $SUDO mkdir -p "$STAGE_DIR"
  if command -v mountpoint >/dev/null 2>&1 && mountpoint -q "$STAGE_DIR"; then
    $SUDO mount -o remount,huge=always,size=2G,mode=0755 "$STAGE_DIR"
  else
    $SUDO mount -t tmpfs -o huge=always,size=2G,mode=0755 tmpfs "$STAGE_DIR"
  fi
else
  mkdir -p "$STAGE_DIR" 2>/dev/null || $SUDO mkdir -p "$STAGE_DIR"
fi

echo "=== [2/3] Patching and building REPL ($REPL_DIR) with --emit-relocs + 2 MiB alignment ==="
"$PY_BIN" "$REPO_DIR/repl_patches/apply_repl_patch.py" "$REPL_DIR"
"$PY_BIN" - "$REPL_DIR" <<'PY'
import json, re, sys
from pathlib import Path

try:
    import tomllib
except ImportError:
    tomllib = None

REQUIRED = ["-Wl,--emit-relocs", "-Wl,-z,max-page-size=0x200000"]
rdir = Path(sys.argv[1])
toml_p, lean_p = rdir / "lakefile.toml", rdir / "lakefile.lean"
if toml_p.is_file():
    txt = toml_p.read_text(encoding="utf-8")
    if tomllib is not None:
        tomllib.loads(txt)
    if not all(flag in txt for flag in REQUIRED):
        m_sec = re.search(r'(?ms)(^\[\[lean_exe\]\][^\[]*?)(?=^\[|\Z)', txt)
        matches = list(re.finditer(r'(?ms)^\[\[lean_exe\]\][^\[]*?(?=^\[|\Z)', txt))
        target = next((m for m in matches if 'name = "repl"' in m.group(0) or 'root = "REPL.Main"' in m.group(0)), matches[0] if matches else None)
        if target is None:
            raise RuntimeError(f"Could not locate [[lean_exe]] section in {toml_p}")
        sec = target.group(0)
        m_args = re.search(r'(?m)^(\s*moreLinkArgs\s*=\s*)\[([^\]]*)\]', sec)
        if m_args:
            existing = re.findall(r'"([^"]*)"', m_args.group(2))
            merged = existing + [f for f in REQUIRED if f not in existing]
            new_sec = sec[:m_args.start()] + m_args.group(1) + json.dumps(merged) + sec[m_args.end():]
        else:
            anchor = "supportInterpreter = true" if "supportInterpreter = true" in sec else 'root = "REPL.Main"'
            if anchor not in sec:
                raise RuntimeError(f"Could not locate {anchor!r} in {toml_p}")
            new_sec = sec.replace(anchor, f"{anchor}\nmoreLinkArgs = {json.dumps(REQUIRED)}", 1)
        txt2 = txt[:target.start()] + new_sec + txt[target.end():]
        if tomllib is not None:
            tomllib.loads(txt2)
        toml_p.write_text(txt2, encoding="utf-8")
elif lean_p.is_file():
    txt = lean_p.read_text(encoding="utf-8")
    if not all(flag in txt for flag in REQUIRED):
        m_args = re.search(r'(moreLinkArgs\s*:=\s*#\[)([^\]]*)(\])', txt)
        if m_args:
            existing = re.findall(r'"([^"]*)"', m_args.group(2))
            merged = existing + [f for f in REQUIRED if f not in existing]
            txt2 = txt[:m_args.start()] + m_args.group(1) + ", ".join(json.dumps(f) for f in merged) + m_args.group(3) + txt[m_args.end():]
        else:
            flags_lit = ", ".join(json.dumps(f) for f in REQUIRED)
            txt2, n = re.subn(r"(supportInterpreter\s*:=\s*true)", rf"\1\n  moreLinkArgs := #[{flags_lit}]", txt, count=1)
            if n != 1:
                raise RuntimeError(f"Could not patch {lean_p}")
        lean_p.write_text(txt2, encoding="utf-8")
PY

(cd "$REPL_DIR" && lake build repl)
CANON_REPL="$REPL_DIR/.lake/build/bin/repl"
SO_STAGE=""
if [ -n "$DYNLIB_SO" ]; then
  SO_STAGE="$STAGE_DIR/$(basename "$DYNLIB_SO")"
  [ -f "$SO_STAGE" ] && cmp -s "$DYNLIB_SO" "$SO_STAGE" || stage_install 0755 "$DYNLIB_SO" "$SO_STAGE"
fi

echo "=== [3/3] BOLT PGO instrumentation, training, optimization, and verification ==="
PYTHONPATH="$REPO_DIR" "$PY_BIN" - "$MATHLIB_DIR" "$CANON_REPL" "$BOLT_BIN" "$WORK_DIR" "$BODIES_FILE" "$SO_STAGE" <<'PY'
import hashlib, json, os, select, subprocess, sys, time
from pathlib import Path
from server.lean_env import DEFAULT_MIMALLOC_ENV, resolve_lake_env_once

mathlib_dir, canon_repl, bolt_bin, work_dir, bodies_path, so_path = sys.argv[1:7]
work = Path(work_dir)
inst_bin, fdata, bolt_out, b2b_out = work / "repl.inst", work / "repl.fdata", work / "repl.bolt", work / "repl.src_b2b"
dyn_args = ["--load-dynlib", so_path] if so_path else []
BUILTIN_CORPUS = [
    "example (x y : ℝ) : (x + 2 * y) ^ 2 = x ^ 2 + 4 * x * y + 4 * y ^ 2 ∧ 4 * x * y ≤ (x + y) ^ 2 := ⟨by ring, by nlinarith [sq_nonneg (x - y)]⟩",
    "example (x : ℝ) (hx : 0 ≤ x) : Real.sqrt x ^ 2 = x ∧ 0 ≤ Real.sqrt x := ⟨Real.sq_sqrt hx, Real.sqrt_nonneg x⟩",
    "example (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) (hcd : c ≤ d) : a * c ≤ b * d := by gcongr",
    "example (x : ℝ) (hx : x ≠ 0) : (1 : ℝ) / x + 1 / x = 2 / x ∧ (0 : ℝ) < x ^ 2 + 1 := ⟨by field_simp <;> ring, by positivity⟩",
    "open Polynomial in example (a : ℝ) (p : ℝ[X]) : (p * (X - C a)).eval a = 0 := by simp [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]",
    "example : Finset.sum (Finset.range 5) (fun i => i) = 10 ∧ (17 : ℚ) / 3 + 25 / 3 = 14 := ⟨by simp [Finset.sum_range_succ], by norm_num⟩",
    "example (n m : ℕ) (h : n < m) (a b : ℤ) : n + 1 ≤ m ∧ (3 • a + b) - (a + b) = 2 • a := ⟨by omega, by abel⟩",
    "example {G : Type*} [Group G] (g a : G) : (g * a * g⁻¹)⁻¹ = g * a⁻¹ * g⁻¹ := by group",
    "example {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (a : R) (x : M) (hx : x ∈ LinearMap.ker f) : a • x ∈ LinearMap.ker f := by\n  rw [LinearMap.mem_ker] at hx ⊢\n  simp [map_smul, hx]",
    "open Filter in open scoped Topology in example {α : Type*} [PseudoMetricSpace α] (u v w : α) {l : Filter α} {f : α → ℝ} {r : ℝ} (hf : Tendsto f l (𝓝 r)) : dist u w ≤ dist u v + dist v w ∧ Continuous (fun x : ℝ => x ^ 2 + 1) ∧ Tendsto f l (𝓝 r) := ⟨dist_triangle u v w, (continuous_pow 2).add continuous_const, hf⟩",
    "example (P Q R : Prop) (h1 : P → Q) (h2 : Q → R) (hp : P) : Q ∧ R := by aesop",
]
caps = json.loads(subprocess.check_output([canon_repl, "--capabilities"], text=True, timeout=30))
for k in ("repl_capabilities", "ndjson", "ephemeral", "leak_env", "rid", "heartbeats", "failure_goals", "cancel_fd", "load_dynlib"):
    if caps.get(k) is not True:
        raise RuntimeError(f"Missing capability {k!r}: {caps}")
raw = json.loads(Path(bodies_path).read_text(encoding="utf-8")) if bodies_path else None
seq = ((raw.get("tier_a", []) + raw.get("tier_b", [])) if isinstance(raw, dict) else raw) if raw is not None else (BUILTIN_CORPUS * 3)
bodies = [it["body"] if isinstance(it, dict) else str(it) for it in seq]

subprocess.run([bolt_bin, canon_repl, "-instrument", f"--instrumentation-file={fdata}", "-o", str(inst_bin)], check=True)
env = {k: v for k, v in {**resolve_lake_env_once(mathlib_dir), **DEFAULT_MIMALLOC_ENV, "LEAN_NUM_THREADS": "1"}.items() if k != "LEAN_REPL_CANCEL_FD"}

def run_session(binary: str, proofs: list[str], *, with_cancel_fd: bool = False) -> None:
    s_env, pass_fds, c_r, c_w = dict(env), (), None, None
    err_path = work / f"stderr_{os.path.basename(binary)}_{int(with_cancel_fd)}.log"
    if with_cancel_fd:
        c_r, c_w = os.pipe()
        os.set_inheritable(c_r, True)
        s_env["LEAN_REPL_CANCEL_FD"], pass_fds = str(c_r), (c_r,)
    with err_path.open("w+", encoding="utf-8", errors="replace") as err_f:
        proc = subprocess.Popen([binary, "--ndjson", *dyn_args], cwd=mathlib_dir, env=s_env, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=err_f, text=True, bufsize=1, pass_fds=pass_fds)
        if c_r is not None:
            os.close(c_r)
        if proc.stdin is None or proc.stdout is None:
            raise RuntimeError("Failed to open REPL stdio pipes")
        try:
            def exch(obj, timeout_s: float = 180.0):
                proc.stdin.write(json.dumps(obj) + "\n")
                proc.stdin.flush()
                if not select.select([proc.stdout.fileno()], [], [], timeout_s)[0]:
                    raise RuntimeError(f"REPL timed out waiting for response to rid={obj.get('rid')}")
                ln = proc.stdout.readline()
                if not ln:
                    raise RuntimeError(f"REPL EOF waiting for response to rid={obj.get('rid')}")
                return json.loads(ln)

            if exch({"cmd": "import Mathlib", "rid": "hdr"}).get("env") != 0:
                raise RuntimeError("Header import Mathlib did not return env=0")
            for i, body in enumerate(proofs):
                r = exch({"cmd": body, "env": 0, "ephemeral": True, "rid": f"t-{i}"})
                if r.get("env") != 0 or r.get("messages") or r.get("sorries"):
                    raise RuntimeError(f"Proof {i} failed: {r}")
            fg_resp = exch({"cmd": "example : False := by trivial", "env": 0, "ephemeral": True, "infotree": "failure_goals", "rid": "fg"})
            if len(fg_resp.get("infotree") or []) != 1:
                raise RuntimeError(f"Unexpected failure_goals payload: {fg_resp}")
            if with_cancel_fd:
                st_resp = exch({"stats": True, "rid": "st"})
                if st_resp.get("cmdStatesSize") != 1:
                    raise RuntimeError(f"Unexpected cmdStatesSize: {st_resp}")
        finally:
            try:
                proc.stdin.close()
            except OSError:
                pass
            if c_w is not None:
                try:
                    os.close(c_w)
                except OSError:
                    pass
            try:
                rc = proc.wait(timeout=180)
            except subprocess.TimeoutExpired:
                proc.kill()
                rc = proc.wait(timeout=5)
        err_f.seek(0)
        err = err_f.read()
    if rc != 0 or "warning: cancel fd" in err or "warning: could not load" in err:
        raise RuntimeError(f"REPL session failed: rc={rc}, stderr={err[:500]}")

t0 = time.perf_counter()
run_session(str(inst_bin), bodies, with_cancel_fd=False)
if not (fdata.is_file() and fdata.stat().st_size > 0):
    raise RuntimeError("Empty BOLT profile data")
print(f"BOLT training finished ({len(bodies)} proofs in {time.perf_counter() - t0:.2f}s)")

subprocess.run([bolt_bin, canon_repl, "-o", str(bolt_out), f"-data={fdata}", "-reorder-blocks=ext-tsp", "-reorder-functions=cdsort", "-split-functions", "-split-all-cold", "-split-eh", "-icf=0", "-use-gnu-stack", "-dyno-stats"], check=True)
bolt_caps = json.loads(subprocess.check_output([str(bolt_out), "--capabilities", *dyn_args], cwd=mathlib_dir, text=True, timeout=30))
if so_path and os.path.realpath(so_path) not in [os.path.realpath(p) for p in (bolt_caps.get("loaded_dynlibs") or [])]:
    raise RuntimeError(f"BOLT REPL failed to load dynlib {so_path}: {bolt_caps}")
run_session(str(bolt_out), ["theorem _bolt_smoke : (2 : Nat) + 2 = 4 := by omega"], with_cancel_fd=True)

src_digest = hashlib.blake2b(Path(canon_repl).read_bytes(), digest_size=16).hexdigest()
bin_digest = hashlib.blake2b(bolt_out.read_bytes(), digest_size=16).hexdigest()
b2b_out.write_text(f"{src_digest} {bin_digest}\n", encoding="ascii")
print(f"BOLT verification passed (src={src_digest} bin={bin_digest})")
PY

stage_rm "$STAGE_DIR/repl.src_b2b"
stage_install 0755 "$WORK_DIR/repl.bolt" "$STAGE_DIR/repl"
stage_install 0644 "$WORK_DIR/repl.src_b2b" "$STAGE_DIR/repl.src_b2b"
ls -lh "$STAGE_DIR/repl" "$STAGE_DIR/repl.src_b2b" ${SO_STAGE:+"$SO_STAGE"}
echo "=== BOLT REPL staged at $STAGE_DIR/repl ==="
