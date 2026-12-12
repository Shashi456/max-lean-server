#!/usr/bin/env bash
# Strict TCB-split Linux builder for RL-Checker:
#   - `leancheck_tier2` & `leancheck_register`: 100% unmodified STOCK upstream Lean v4.34.0-rc1 C++
#     (2 MiB ELF alignment `-Wl,-z,max-page-size=0x200000` only; zero C++ runtime patches, zero BOLT).
#   - `leancheck_tier1`: isolated build with optional custom Lean C++ overlay (`flat_hash` + `fast_rc`)
#     and optional `llvm-bolt` (`-icf=0`, `-split-eh`), gated by stock-vs-turbo export byte parity + Tier-2 acceptance.
set -euo pipefail

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
STOCK_SYS="${LEAN_RL_STOCK_SYSROOT:-$HOME/.elan/toolchains/leanprover--lean4---v4.34.0-rc1}"
TIER1_SYS="${LEAN_RL_TIER1_SYSROOT:-}"
STAGE_DIR="${LEAN_RL_STAGE_DIR:-/opt/leanhuge}"
WORK_ROOT="${LEAN_RL_BUILD_WORK:-/tmp/lean_rl_turbo_build}"
USE_BOLT=0
BOLT_BIN="${LLVM_BOLT_BIN:-/usr/lib/llvm-19/bin/llvm-bolt}"
if [ ! -x "$BOLT_BIN" ]; then
  BOLT_BIN="$(command -v llvm-bolt-19 || command -v llvm-bolt || echo llvm-bolt)"
fi
MATHLIB_DIR="${LEAN_RL_MATHLIB_DIR:-}"
DYNLIB_SO="${LEAN_RL_DYNLIB_SO:-}"

usage() {
  cat <<'EOF'
Usage: build_turbo_rl.sh [options]
  --stock-sysroot <dir>   Pinned stock upstream Lean v4.34.0-rc1 sysroot (Tier 2 & Register)
  --tier1-sysroot <dir>   Optional custom Lean C++ overlay sysroot for Tier 1 ONLY (alias: --step12-overlay)
  --stage-dir <dir>       HugeText output dir (default: /opt/leanhuge)
  --bolt                  Run llvm-bolt PGO on leancheck_tier1 ONLY (instrumentation, -icf=0)
  --mathlib-dir <dir>     Optional Mathlib project dir for Mathlib-representative BOLT training
  --dynlib-so <path>      Optional native tactics .so passed to --load-dynlib during BOLT training
  --work-dir <dir>        Isolated build staging root (default: /tmp/lean_rl_turbo_build)
EOF
}

while [ $# -gt 0 ]; do
  case "$1" in
    --stock-sysroot) STOCK_SYS="$2"; shift 2 ;;
    --tier1-sysroot|--step12-overlay) TIER1_SYS="$2"; shift 2 ;;
    --stage-dir) STAGE_DIR="$2"; shift 2 ;;
    --bolt) USE_BOLT=1; shift ;;
    --mathlib-dir) MATHLIB_DIR="$2"; shift 2 ;;
    --dynlib-so) DYNLIB_SO="$2"; shift 2 ;;
    --work-dir) WORK_ROOT="$2"; shift 2 ;;
    -h|--help) usage; exit 0 ;;
    *) echo "Unknown arg: $1" >&2; usage; exit 2 ;;
  esac
done

if [ -z "$TIER1_SYS" ]; then
  TIER1_SYS="$STOCK_SYS"
fi

[ -x "$STOCK_SYS/bin/lake" ] || { echo "Missing stock lake at $STOCK_SYS/bin/lake" >&2; exit 1; }
[ -x "$TIER1_SYS/bin/lake" ] || { echo "Missing Tier-1 lake at $TIER1_SYS/bin/lake" >&2; exit 1; }

STOCK_GITHASH="$("$STOCK_SYS/bin/lean" --githash | tr -d '[:space:]')"
TIER1_GITHASH="$("$TIER1_SYS/bin/lean" --githash | tr -d '[:space:]')"
[ -n "$STOCK_GITHASH" ] || { echo "Empty stock lean --githash from $STOCK_SYS/bin/lean" >&2; exit 1; }
if [ -n "${LEAN_RL_EXPECTED_STOCK_GITHASH:-}" ] && [ "$STOCK_GITHASH" != "$LEAN_RL_EXPECTED_STOCK_GITHASH" ]; then
  echo "Stock githash mismatch: expected=$LEAN_RL_EXPECTED_STOCK_GITHASH got=$STOCK_GITHASH" >&2
  exit 1
fi
if [ "$TIER1_GITHASH" != "$STOCK_GITHASH" ] && [ "${LEAN_RL_ALLOW_TIER1_GITHASH_DRIFT:-0}" != "1" ]; then
  echo "Tier-1 githash ($TIER1_GITHASH) differs from stock githash ($STOCK_GITHASH); set LEAN_RL_ALLOW_TIER1_GITHASH_DRIFT=1 only if intentional" >&2
  exit 1
fi
echo "[build_turbo_rl] stock_sysroot=$STOCK_SYS (githash=$STOCK_GITHASH)"
echo "[build_turbo_rl] tier1_sysroot=$TIER1_SYS (githash=$TIER1_GITHASH)"

rm -rf "$WORK_ROOT/stock_tree" "$WORK_ROOT/tier1_tree"
mkdir -p "$WORK_ROOT/stock_tree" "$WORK_ROOT/tier1_tree"

copy_src() {
  local dst="$1"
  cp -R "$DIR/LeanRL" "$DIR/c" "$DIR/LeanRL.lean" "$DIR/lakefile.lean" "$DIR/lean-toolchain" "$DIR/lake-manifest.json" "$dst/"
}

copy_src "$WORK_ROOT/stock_tree"
copy_src "$WORK_ROOT/tier1_tree"

echo "=== [1/4] Build 100% STOCK leancheck_tier2, leancheck_register, and reference stock leancheck_tier1 ==="
(
  cd "$WORK_ROOT/stock_tree"
  env -u LD_PRELOAD -u LD_LIBRARY_PATH LEAN_SYSROOT="$STOCK_SYS" PATH="$STOCK_SYS/bin:$PATH" \
    "$STOCK_SYS/bin/lake" build leancheck_tier2 leancheck_register leancheck_tier1
)

STOCK_T1="$WORK_ROOT/stock_tree/.lake/build/bin/leancheck_tier1"
STOCK_T2="$WORK_ROOT/stock_tree/.lake/build/bin/leancheck_tier2"
STOCK_REG="$WORK_ROOT/stock_tree/.lake/build/bin/leancheck_register"

echo "=== [2/4] Build isolated TURBO leancheck_tier1 (separate tree; NEVER touches Tier 2/Register) ==="
(
  cd "$WORK_ROOT/tier1_tree"
  env LEAN_SYSROOT="$TIER1_SYS" PATH="$TIER1_SYS/bin:$PATH" \
    "$TIER1_SYS/bin/lake" build leancheck_tier1
)
TURBO_T1="$WORK_ROOT/tier1_tree/.lake/build/bin/leancheck_tier1"
TURBO_T1_SRC="$TURBO_T1"

if [ "$USE_BOLT" -eq 1 ]; then
  echo "=== [2b/4] BOLT-optimizing leancheck_tier1 ONLY (instrumentation, -icf=0, -split-eh) ==="
  [ -x "$BOLT_BIN" ] || command -v "$BOLT_BIN" >/dev/null 2>&1 || { echo "Missing $BOLT_BIN" >&2; exit 1; }
  rm -f "$WORK_ROOT/t1.fdata" "$WORK_ROOT/leancheck_tier1.inst" "$WORK_ROOT/leancheck_tier1.bolt"
  "$BOLT_BIN" "$TURBO_T1" \
    -instrument \
    --instrumentation-file="$WORK_ROOT/t1.fdata" \
    -o "$WORK_ROOT/leancheck_tier1.inst"
  PROF_INPUT="$WORK_ROOT/bolt_tier1_corpus.ndjson"
  python3 - "$PROF_INPUT" "$MATHLIB_DIR" <<'PY'
import json, sys
out, mathlib_dir = sys.argv[1], sys.argv[2]
with open(out, "w", encoding="utf-8") as f:
    if mathlib_dir:
        samples = [
            ("t_ring", "theorem t_ring (x y : ℤ) : (x + y)^2 = x^2 + 2*x*y + y^2 := by ring\n"),
            ("t_linarith", "theorem t_linarith (a b c : ℝ) (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by linarith\n"),
            ("t_omega", "theorem t_omega (n m : ℕ) (h : n + 2 ≤ m) : n < m := by omega\n"),
            ("t_norm", "theorem t_norm : (1234 : ℕ) + 5678 = 6912 := by norm_num\n"),
            ("t_simp", "theorem t_simp (xs ys : List ℕ) : (xs ++ ys).length = xs.length + ys.length := by simp\n"),
            ("t_field", "theorem t_field (x : ℚ) (hx : x ≠ 0) : x / x = 1 := by field_simp\n"),
        ]
        for r in range(8):
            for name, body in samples:
                f.write(json.dumps({
                    "rid": f"m{r}_{name}", "op": "elab_export",
                    "code": f"def h_{r}_{name} (n : ℕ) : ℕ := n + {r}\n" + body,
                    "target_names": [name], "scope_key": f"bolt:{name}",
                }) + "\n")
    else:
        for i in range(40):
            code = (
                "def helper (n : Nat) : Nat := n + 1\n"
                f"theorem goal_{i} (n : Nat) : helper n = n + 1 := rfl\n"
            )
            f.write(json.dumps({
                "rid": f"b{i}", "op": "elab_export", "code": code,
                "target_names": [f"goal_{i}"], "scope_key": "bolt:smoke",
            }) + "\n")
    # Include failing + kernel-rejection path so EH cold paths are exercised
    f.write(json.dumps({
        "rid": "berr", "op": "elab_export",
        "code": "theorem bad : (1 : Nat) = 2 := rfl\n",
        "target_names": ["bad"],
    }) + "\n")
PY
  if [ -n "$MATHLIB_DIR" ]; then
    TRAIN_ARGS=(--imports Mathlib)
    if [ -n "$DYNLIB_SO" ]; then
      TRAIN_ARGS+=(--load-dynlib "$DYNLIB_SO")
    fi
    (
      cd "$MATHLIB_DIR"
      LEAN_NUM_THREADS=1 "$STOCK_SYS/bin/lake" env "$WORK_ROOT/leancheck_tier1.inst" "${TRAIN_ARGS[@]}" < "$PROF_INPUT" >/dev/null
    )
  else
    LEAN_NUM_THREADS=1 "$WORK_ROOT/leancheck_tier1.inst" --imports Init < "$PROF_INPUT" >/dev/null
  fi
  test -s "$WORK_ROOT/t1.fdata"
  "$BOLT_BIN" "$TURBO_T1" \
    -o "$WORK_ROOT/leancheck_tier1.bolt" \
    -data="$WORK_ROOT/t1.fdata" \
    -reorder-blocks=ext-tsp \
    -reorder-functions=cdsort \
    -split-functions \
    -split-all-cold \
    -split-eh \
    -icf=0 \
    -use-gnu-stack \
    -dyno-stats
  TURBO_T1="$WORK_ROOT/leancheck_tier1.bolt"
fi

echo "=== [3/4] Mandatory Stock-vs-Turbo Tier-1 export byte-parity & Stock Tier-2 positive/negative gate ==="
python3 - "$DIR" "$STOCK_T1" "$TURBO_T1" "$STOCK_T2" "$STOCK_REG" "$STOCK_GITHASH" <<'PY'
import json, pathlib, select, subprocess, sys, time

repo_root = pathlib.Path(sys.argv[1]).resolve().parent
sys.path.insert(0, str(repo_root))
from server.rl_registry import compute_spec_digest, normalize_effective_options

stock_t1, turbo_t1, stock_t2, stock_reg, expected_githash = sys.argv[2:7]

def fail(msg):
    sys.stderr.write(f"PARITY GATE FAILED: {msg}\n")
    sys.exit(1)

t2_caps_raw = subprocess.check_output([stock_t2, "--capabilities"], text=True, timeout=10).strip()
t2_caps = json.loads(t2_caps_raw)
if t2_caps.get("support_interpreter") is not False or t2_caps.get("initializers_off") is not True or t2_caps.get("load_exts") is not False:
    fail(f"Tier-2 TCB capabilities violated: {t2_caps}")

def rpc(bin_path, reqs, timeout_s=30.0):
    p = subprocess.Popen(
        [bin_path, "--imports", "Init"],
        stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
    )
    if p.stdin is None or p.stdout is None:
        fail(f"{bin_path} missing pipes")
    out = []
    try:
        for r in reqs:
            p.stdin.write(json.dumps(r, separators=(",", ":")) + "\n")
            p.stdin.flush()
            deadline = time.monotonic() + timeout_s
            ready, _, _ = select.select([p.stdout.fileno()], [], [], max(0.1, deadline - time.monotonic()))
            if not ready:
                fail(f"{bin_path} timed out reading response for rid={r.get('rid')}")
            line = p.stdout.readline()
            if not line:
                err_txt = p.stderr.read() if p.stderr else ""
                fail(f"{bin_path} EOF for rid={r.get('rid')}; stderr={err_txt}")
            out.append(json.loads(line))
        p.stdin.close()
        p.wait(timeout=10)
    finally:
        if p.poll() is None:
            p.kill()
            p.wait(timeout=5)
    return out

challenge = (
    "inductive ReviewRose where\n"
    "  | node : List ReviewRose → ReviewRose\n"
    "def helper (n : Nat) : Nat := n + 1\n"
    "theorem g (n : Nat) : helper n = n + 1 := by sorry\n"
)
reg_out = rpc(stock_reg, [{"rid": "r1", "op": "compile_target", "problem_id": "gate", "code": challenge, "targets": [{"name": "g", "kind": "thm"}]}])[0]
if not reg_out.get("ok"):
    fail(f"compile_target failed: {reg_out}")
spec = dict(reg_out["spec"])
eff_opts = normalize_effective_options(reg_out.get("effective_options"))
spec["options"] = eff_opts
digest = compute_spec_digest(base_imports=["Init"], spec_json=spec, problem_id="gate", options=eff_opts)
spec["spec_digest"] = digest

cand_ok = (
    "inductive ReviewRose where\n"
    "  | node : List ReviewRose → ReviewRose\n"
    "def helper (n : Nat) : Nat := n + 1\n"
    "theorem g (n : Nat) : helper n = n + 1 := rfl\n"
)
cand_bad = "theorem g (n : Nat) : n = n + 1 := rfl\n"
reqs = [
    {"rid": "c1", "op": "elab_export", "code": cand_ok, "target_names": ["g"], "options": eff_opts, "scope_key": f"gate:{digest}"},
    {"rid": "c2", "op": "elab_export", "code": cand_ok, "target_names": ["g"], "options": eff_opts, "scope_key": f"gate:{digest}"},
    {"rid": "c3", "op": "elab_export", "code": cand_bad, "target_names": ["g"], "options": eff_opts, "scope_key": f"gate:{digest}"},
    {"rid": "s1", "op": "stats"},
]
s_res = rpc(stock_t1, reqs)
t_res = rpc(turbo_t1, reqs)
for idx in range(3):
    if s_res[idx].get("tier1_passed") != t_res[idx].get("tier1_passed"):
        fail(f"tier1_passed mismatch on req {idx}: stock={s_res[idx]} turbo={t_res[idx]}")
    if s_res[idx].get("tier1_passed"):
        s_exp = json.dumps(s_res[idx]["export"], sort_keys=True, separators=(",", ":"))
        t_exp = json.dumps(t_res[idx]["export"], sort_keys=True, separators=(",", ":"))
        if s_exp != t_exp:
            fail(f"Tier-1 export parity mismatch on req {idx}")
if t_res[3].get("prefix_cache_hits", 0) < 1:
    fail(f"Expected >= 1 prefix cache hit on repeated candidate, got {t_res[3]}")

for role_name, role_bin in (("stock_tier2", stock_t2), ("stock_register", stock_reg)):
    ping_out = rpc(role_bin, [{"rid": "p0", "op": "ping"}])[0]
    if not ping_out.get("ok") or ping_out.get("lean_githash") != expected_githash:
        fail(f"{role_name} githash verification failed: expected={expected_githash} got={ping_out}")

forged_kernel_export = {
    "protocol": "lean_rl_delta/1",
    "names": [["a"], ["s", 0, "g"], ["s", 0, "False"], ["s", 0, "True"], ["s", 3, "intro"]],
    "levels": [],
    "exprs": [["co", 2, []], ["co", 4, []]],
    "decls": [{"key": 1, "name": 1, "kind": "thm", "lparams": [], "type": 0, "value": 1, "all": [1]}],
}
malformed_cyclic_export = {
    "protocol": "lean_rl_delta/1",
    "names": [["a"]],
    "levels": [],
    "exprs": [["ap", 0, 0]],
    "decls": [{"key": 0, "name": 0, "kind": "thm", "lparams": [], "type": 0, "value": 0, "all": [0]}],
}

t2_res = rpc(stock_t2, [
    {"rid": "t0", "op": "register_target", "spec": spec, "replace": True},
    {"rid": "t1", "op": "check_delta", "problem_id": "gate", "spec_digest": digest, "export": t_res[0]["export"]},
    {"rid": "t_neg_forged", "op": "check_delta", "problem_id": "gate", "spec_digest": digest, "export": forged_kernel_export},
    {"rid": "t_neg_cyclic", "op": "check_delta", "problem_id": "gate", "spec_digest": digest, "export": malformed_cyclic_export},
    {"rid": "t2", "op": "check_delta", "problem_id": "gate", "spec_digest": digest, "export": t_res[1]["export"]},
])
if not t2_res[0].get("ok"):
    fail(f"Tier-2 register_target failed: {t2_res[0]}")
if t2_res[1].get("status") != "accepted" or t2_res[4].get("status") != "accepted":
    fail(f"Tier-2 positive acceptance failed: {t2_res}")
if t2_res[2].get("ok") is not False or t2_res[2].get("status") != "rejected":
    fail(f"Tier-2 negative forged-proof gate failed (MUST reject!): {t2_res[2]}")
if t2_res[3].get("ok") is not False or t2_res[3].get("status") != "invalid_export":
    fail(f"Tier-2 negative malformed-export gate failed (MUST invalid_export!): {t2_res[3]}")
print("PARITY GATE PASSED: stock githash verified, stock Tier-1 == turbo Tier-1, forged exports rejected, valid exports accepted")
PY

echo "=== [4/4] Atomically stage binaries + .src_b2b / .sha256 manifests into $STAGE_DIR ==="
SUDO_STAGE=""
if [ ! -d "$STAGE_DIR" ]; then
  mkdir -p "$STAGE_DIR" 2>/dev/null || { SUDO_STAGE="sudo"; sudo mkdir -p "$STAGE_DIR"; }
elif [ ! -w "$STAGE_DIR" ]; then
  SUDO_STAGE="sudo"
fi
stage_into_dir() {
  local target_dir="$1" bin_src="$2" name="$3" src_b2b="$4"
  local tmp="$target_dir/${name}.tmp.$$"
  if [ -n "$SUDO_STAGE" ]; then
    sudo mkdir -p "$target_dir"
    sudo install -o root -g root -m 0555 "$bin_src" "$tmp"
    sudo mv -f "$tmp" "$target_dir/$name"
  else
    mkdir -p "$target_dir"
    cp "$bin_src" "$tmp"
    chmod 0555 "$tmp"
    mv -f "$tmp" "$target_dir/$name"
  fi
  local bin_b2b sha_val
  bin_b2b="$(python3 -c 'import hashlib,pathlib,sys; print(hashlib.blake2b(pathlib.Path(sys.argv[1]).read_bytes(), digest_size=16).hexdigest())' "$target_dir/$name")"
  sha_val="$(python3 -c 'import hashlib,pathlib,sys; print(hashlib.sha256(pathlib.Path(sys.argv[1]).read_bytes()).hexdigest())' "$target_dir/$name")"
  if [ -n "$SUDO_STAGE" ]; then
    printf '%s %s\n' "$src_b2b" "$bin_b2b" | sudo tee "$target_dir/${name}.src_b2b.tmp.$$" >/dev/null
    printf '%s  %s\n' "$sha_val" "$target_dir/$name" | sudo tee "$target_dir/${name}.sha256.tmp.$$" >/dev/null
    sudo chown root:root "$target_dir/${name}.src_b2b.tmp.$$" "$target_dir/${name}.sha256.tmp.$$"
    sudo chmod 0644 "$target_dir/${name}.src_b2b.tmp.$$" "$target_dir/${name}.sha256.tmp.$$"
    sudo mv -f "$target_dir/${name}.src_b2b.tmp.$$" "$target_dir/${name}.src_b2b"
    sudo mv -f "$target_dir/${name}.sha256.tmp.$$" "$target_dir/${name}.sha256"
  else
    printf '%s %s\n' "$src_b2b" "$bin_b2b" > "$target_dir/${name}.src_b2b.tmp.$$"
    printf '%s  %s\n' "$sha_val" "$target_dir/$name" > "$target_dir/${name}.sha256.tmp.$$"
    mv -f "$target_dir/${name}.src_b2b.tmp.$$" "$target_dir/${name}.src_b2b"
    mv -f "$target_dir/${name}.sha256.tmp.$$" "$target_dir/${name}.sha256"
  fi
}

stage_one() {
  local bin_src="$1" name="$2" orig_src="$3"
  local src_b2b b2b16
  src_b2b="$(python3 -c 'import hashlib,pathlib,sys; print(hashlib.blake2b(pathlib.Path(sys.argv[1]).read_bytes(), digest_size=16).hexdigest())' "$orig_src")"
  b2b16="${src_b2b:0:16}"
  stage_into_dir "$STAGE_DIR/$b2b16" "$bin_src" "$name" "$src_b2b"
  stage_into_dir "$STAGE_DIR" "$bin_src" "$name" "$src_b2b"
}

stage_one "$TURBO_T1" "leancheck_tier1" "$TURBO_T1_SRC"
stage_one "$STOCK_T2" "leancheck_tier2" "$STOCK_T2"
stage_one "$STOCK_REG" "leancheck_register" "$STOCK_REG"

# Also update local .lake/build/bin/ with un-BOLTed Tier-1 source (matching .src_b2b) and stock Tier-2/Register
mkdir -p "$DIR/.lake/build/bin"
cp -f "$TURBO_T1_SRC" "$DIR/.lake/build/bin/leancheck_tier1"
cp -f "$STOCK_T2" "$DIR/.lake/build/bin/leancheck_tier2"
cp -f "$STOCK_REG" "$DIR/.lake/build/bin/leancheck_register"
chmod 0755 "$DIR/.lake/build/bin/leancheck_tier1" "$DIR/.lake/build/bin/leancheck_tier2" "$DIR/.lake/build/bin/leancheck_register"

ls -lh "$STAGE_DIR"/leancheck_*
