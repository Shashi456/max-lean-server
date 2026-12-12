#!/usr/bin/env bash
# Build an optimized Lean 4 v4.34.0-rc1 C++ runtime/kernel overlay (SIMD SwissTable flat_hash,
# optional ST fast RC teardown, target -march tuning, and optional llvm-bolt 2 MiB HugeText
# layout) and relink + verify an isolated `repl` binary. Never mutates ~/.elan or inputs.

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
FAST_RC_DIR="$(cd "$SCRIPT_DIR/.." && pwd)/step12b_fast_rc"
EXPECTED_GITHASH="3447a668783dbce1a8fdb97101dd067687b2b418"
LEAN_TAG="v4.34.0-rc1"

MODE="fast-cpp" TIER="core" ARCH="auto" BUILD_ROOT="/tmp/lean4_cpp_opt"
SYSROOT="${LEAN_SYSROOT:-$HOME/.elan/toolchains/leanprover--lean4---v4.34.0-rc1}"
REPL_DIR="" MATHLIB_DIR="" DYNLIB_SO="" BODIES_JSON="" OUT_BIN="" TRAIN_SCRIPT=""
LEAN_SRC_OVERRIDE="" HOST_CC="" HOST_CXX="" HOST_LIBCXX_INC=""
JOBS="$(nproc 2>/dev/null || getconf _NPROCESSORS_ONLN || echo 16)"
RUN_BOLT=1 SKIP_GATE0=0 WITH_FAST_RC=0

usage() {
    cat <<EOF
Usage: $(basename "$0") [options]

Build options:
  --mode fast-cpp               C++ runtime/kernel overlay mode (default: fast-cpp)
  --tier core|sharecommon|all   flat_hash patch tier (default: core)
  --with-fast-rc                Patch lean_dec_ref_cold with ST LIFO fast path
  --arch auto|znver5|native|... Target -march value (default: auto -> znver5 on Zen 5 host, else native)
  --build-root DIR              Isolated build/staging workspace (default: $BUILD_ROOT)
  --sysroot DIR                 Stock Lean $LEAN_TAG sysroot (default: ~/.elan/.../$LEAN_TAG)
  --lean-src DIR                Local lean4 git checkout to clone from (never mutated)
  --jobs N                      Parallel build jobs (default: $JOBS)
  --host-cc PATH                Override C compiler
  --host-cxx PATH               Override C++ compiler
  --host-libcxx-inc DIR         Path to matched libc++ c++/v1 headers
  --skip-gate0                  Skip Gate 0 ASan+UBSan tests

REPL relink, BOLT, and install options:
  --repl-dir DIR                REPL checkout to relink in an isolated copy
  --mathlib-dir DIR             Mathlib workspace (required with --repl-dir)
  --dynlib-so PATH              Native tactics .so to verify and use during BOLT training
  --bodies-json PATH            JSON proof corpus for BOLT training (optional)
  --train-script CMD            Custom BOLT training command taking <repl_bin>
  --no-bolt                     Skip llvm-bolt optimization
  --out-bin PATH                Atomically install verified binary after all checks pass
  -h, --help                    Show this help message

Examples:
  $(basename "$0") --mode fast-cpp --tier sharecommon --with-fast-rc
  $(basename "$0") --mode fast-cpp --tier sharecommon --with-fast-rc --arch native \\
    --repl-dir ./repl --mathlib-dir ./mathlib4 --out-bin /opt/leanhuge/repl
EOF
}

while [[ $# -gt 0 ]]; do
    case "$1" in
        --mode) MODE="$2"; shift 2 ;;
        --tier) TIER="$2"; shift 2 ;;
        --arch) ARCH="$2"; shift 2 ;;
        --build-root) BUILD_ROOT="$2"; shift 2 ;;
        --sysroot) SYSROOT="$2"; shift 2 ;;
        --host-cc) HOST_CC="$2"; shift 2 ;;
        --host-cxx) HOST_CXX="$2"; shift 2 ;;
        --host-libcxx-inc) HOST_LIBCXX_INC="$2"; shift 2 ;;
        --repl-dir) REPL_DIR="$2"; shift 2 ;;
        --mathlib-dir) MATHLIB_DIR="$2"; shift 2 ;;
        --dynlib-so) DYNLIB_SO="$2"; shift 2 ;;
        --bodies-json) BODIES_JSON="$2"; shift 2 ;;
        --out-bin) OUT_BIN="$2"; shift 2 ;;
        --jobs) JOBS="$2"; shift 2 ;;
        --lean-src) LEAN_SRC_OVERRIDE="$2"; shift 2 ;;
        --train-script) TRAIN_SCRIPT="$2"; shift 2 ;;
        --no-bolt) RUN_BOLT=0; shift ;;
        --with-fast-rc) WITH_FAST_RC=1; shift ;;
        --skip-gate0) SKIP_GATE0=1; shift ;;
        -h|--help) usage; exit 0 ;;
        *) echo "ERROR: unknown argument: $1" >&2; usage >&2; exit 2 ;;
    esac
done

log() { printf '[lean-cpp-opt %s] %s\n' "$(date +%H:%M:%S)" "$*"; }
die() { echo "ERROR: $*" >&2; exit 2; }
fail() { echo "ERROR: $*" >&2; exit 3; }

sha256_file() {
    if command -v sha256sum >/dev/null 2>&1; then sha256sum "$1" | awk '{print $1}'
    else shasum -a 256 "$1" | awk '{print $1}'; fi
}

find_tool() {
    for cand in "$@"; do
        [[ -x "$cand" ]] && { echo "$cand"; return 0; }
        command -v "$cand" >/dev/null 2>&1 && { command -v "$cand"; return 0; }
    done
    return 1
}

PYTHON_BIN=""
for py_cand in "${PYTHON3:-}" python3 /usr/bin/python3; do
    if [[ -n "$py_cand" ]] && "$py_cand" -I -c 'import sys; raise SystemExit(0 if sys.version_info >= (3, 9) else 1)' >/dev/null 2>&1; then
        PYTHON_BIN="$py_cand"
        break
    fi
done
[[ -n "$PYTHON_BIN" ]] || die "working python3 (>= 3.9) not found"

abs_path() {
    "$PYTHON_BIN" -I -c 'import os, sys; print(os.path.abspath(sys.argv[1]))' "$1"
}

write_src_b2b_sidecar() {
    local src_bin="$1" target_bin="$2" sidecar_out="$3"
    "$PYTHON_BIN" -I - "$src_bin" "$target_bin" "$sidecar_out" <<'PY'
import hashlib, os, sys

def b2b16(path: str) -> str:
    h = hashlib.blake2b(digest_size=16)
    with open(path, "rb") as f:
        while chunk := f.read(1 << 20):
            h.update(chunk)
    return h.hexdigest()

src_hex, bin_hex = b2b16(sys.argv[1]), b2b16(sys.argv[2])
out_path = sys.argv[3]
tmp_path = f"{out_path}.tmp.{os.getpid()}"
try:
    with open(tmp_path, "w", encoding="utf-8") as out:
        out.write(f"{src_hex} {bin_hex}\n")
    os.replace(tmp_path, out_path)
finally:
    if os.path.exists(tmp_path):
        os.unlink(tmp_path)
PY
}

resolve_march() {
    [[ "$ARCH" != "auto" ]] && { echo "-march=$ARCH"; return 0; }
    if [[ -r /proc/cpuinfo ]] && \
       awk '/^vendor_id/{v=$3} /^cpu family/{f=$4} END{exit !(v=="AuthenticAMD" && f=="26")}' /proc/cpuinfo && \
       "$1" -march=znver5 -x c++ -fsyntax-only /dev/null 2>/dev/null; then
        echo "-march=znver5"
    else
        echo "-march=native"
    fi
}

BUILD_ROOT="$(abs_path "$BUILD_ROOT")"
SYSROOT="$(abs_path "$SYSROOT")"
[[ -n "$REPL_DIR" ]] && REPL_DIR="$(abs_path "$REPL_DIR")"
[[ -n "$MATHLIB_DIR" ]] && MATHLIB_DIR="$(abs_path "$MATHLIB_DIR")"
[[ -n "$DYNLIB_SO" ]] && DYNLIB_SO="$(abs_path "$DYNLIB_SO")"
[[ -n "$BODIES_JSON" ]] && BODIES_JSON="$(abs_path "$BODIES_JSON")"
[[ -n "$OUT_BIN" ]] && OUT_BIN="$(abs_path "$OUT_BIN")"
[[ -n "$LEAN_SRC_OVERRIDE" ]] && LEAN_SRC_OVERRIDE="$(abs_path "$LEAN_SRC_OVERRIDE")"
[[ -n "$HOST_LIBCXX_INC" ]] && HOST_LIBCXX_INC="$(abs_path "$HOST_LIBCXX_INC")"
[[ "$HOST_CC" == */* ]] && HOST_CC="$(abs_path "$HOST_CC")"
[[ "$HOST_CXX" == */* ]] && HOST_CXX="$(abs_path "$HOST_CXX")"

"$PYTHON_BIN" -I - "$BUILD_ROOT" "$SCRIPT_DIR" "$FAST_RC_DIR" "$SYSROOT" \
    "${LEAN_SRC_OVERRIDE:-}" "${REPL_DIR:-}" "${MATHLIB_DIR:-}" "${OUT_BIN:-}" <<'PY'
import os, sys

def norm(p: str) -> str:
    return os.path.realpath(os.path.abspath(p))

build_root = norm(sys.argv[1])
if build_root in ("/", ""):
    raise SystemExit(f"ERROR: unsafe --build-root: {build_root}")
for label, raw in zip(
    ("script_dir", "fast_rc_dir", "--sysroot", "--lean-src", "--repl-dir", "--mathlib-dir", "--out-bin"),
    sys.argv[2:],
):
    if not raw:
        continue
    target = norm(raw)
    if target == build_root or target.startswith(build_root + os.sep):
        raise SystemExit(f"ERROR: {label} ({raw}) overlaps --build-root ({sys.argv[1]})")
PY

[[ "$MODE" == "fast-cpp" ]] || die "--mode must be fast-cpp (got: $MODE)"
[[ "$TIER" == "core" || "$TIER" == "sharecommon" || "$TIER" == "all" ]] || die "--tier must be core, sharecommon, or all"
[[ -d "$SYSROOT/include/lean" ]] || die "Lean sysroot not found at $SYSROOT"
[[ -z "$REPL_DIR" || ( -n "$MATHLIB_DIR" && -d "$MATHLIB_DIR" ) ]] || die "--repl-dir requires a valid --mathlib-dir"

if [[ -z "$DYNLIB_SO" ]]; then
    if [[ -n "${LEAN_SERVER_PRECOMPILED_SO:-}" && -f "$LEAN_SERVER_PRECOMPILED_SO" ]]; then
        DYNLIB_SO="$LEAN_SERVER_PRECOMPILED_SO"
    else
        shopt -s nullglob; cands=(/opt/leanhuge/libmathlib_tactics_*.so); shopt -u nullglob
        [[ "${#cands[@]}" -ge 1 ]] && DYNLIB_SO="${cands[0]}"
    fi
fi

LLVM_BOLT="$(find_tool /usr/lib/llvm-19/bin/llvm-bolt llvm-bolt-19 llvm-bolt || true)"
MERGE_FDATA="$(find_tool /usr/lib/llvm-19/bin/merge-fdata merge-fdata-19 merge-fdata || true)"
CLANG19="$(find_tool clang-19 /usr/lib/llvm-19/bin/clang || true)"
CLANGXX19="$(find_tool clang++-19 /usr/lib/llvm-19/bin/clang++ || true)"
LLD19="$(find_tool ld.lld-19 /usr/lib/llvm-19/bin/ld.lld || true)"

if [[ "$RUN_BOLT" -eq 1 && -n "$REPL_DIR" ]]; then
    [[ -n "$LLVM_BOLT" ]] || die "llvm-bolt not found (install bolt-19 or pass --no-bolt)"
    bolt_ver="$("$LLVM_BOLT" --version 2>&1 || true)"
    grep -qE 'LLVM version (19|2[0-9])\.' <<<"$bolt_ver" || die "expected llvm-bolt >= 19 (got: $bolt_ver)"
    log "BOLT verified: $(head -n 1 <<<"$bolt_ver")"
fi
[[ -z "$REPL_DIR" ]] || command -v readelf >/dev/null 2>&1 || die "readelf is required for ELF verification"

mkdir -p "$BUILD_ROOT/logs" "$BUILD_ROOT/tools" "$BUILD_ROOT/candidates"
LOG_DIR="$BUILD_ROOT/logs" CAND_DIR="$BUILD_ROOT/candidates"

grep -qE '^#define[[:space:]]+LEAN_MIMALLOC\b' "$SYSROOT/include/lean/config.h" || die "sysroot config.h lacks LEAN_MIMALLOC"
has_gmp=0
if [[ -f "$SYSROOT/lib/libgmp.a" || -f "$SYSROOT/lib/lean/libgmp.a" ]]; then has_gmp=1
elif [[ -f "$SYSROOT/lib/lean/libleanshared.so" ]] && command -v nm >/dev/null 2>&1; then
    nm -D "$SYSROOT/lib/lean/libleanshared.so" 2>/dev/null | grep -q '__gmpz_' && has_gmp=1
fi
[[ "$has_gmp" -eq 1 ]] || die "could not verify GMP in $SYSROOT"
log "ABI verified: GMP=ON MIMALLOC=ON MULTI_THREAD=ON (tier=$TIER arch=$ARCH fast_rc=$WITH_FAST_RC jobs=$JOBS)"

run_gate0() {
    [[ "$SKIP_GATE0" -eq 1 ]] && { log "Skipping Gate 0 (--skip-gate0)"; return 0; }
    local test_cxx="${CLANGXX19:-$(find_tool clang++ g++ || true)}"
    [[ -n "$test_cxx" ]] || die "no C++ compiler found for Gate 0"
    local march_flag
    march_flag="$(resolve_march "$test_cxx")"

    run_san() {
        local out="$1"; shift
        "$test_cxx" -std=c++20 -O2 -g "$march_flag" -Wall -Wextra -Werror \
            -fsanitize=address,undefined -fno-sanitize-recover=all "$@" -o "$out"
        ASAN_OPTIONS=detect_leaks=1:abort_on_error=1 "$out"
        rm -f "$out"
    }

    log "Gate 0: flat_hash ASan+UBSan (SIMD + scalar) with $test_cxx $march_flag"
    run_san "$BUILD_ROOT/test_fh_simd" "$SCRIPT_DIR/test_flat_hash.cpp"
    run_san "$BUILD_ROOT/test_fh_scalar" -DLEAN_FLAT_HASH_FORCE_SCALAR "$SCRIPT_DIR/test_flat_hash.cpp"

    "$test_cxx" -std=c++20 -O2 "$march_flag" -Wall -Wextra -Werror \
        -I"$SYSROOT/include" -I"$SCRIPT_DIR" -x c++ -c -o "$BUILD_ROOT/test_lean_hdr.o" - <<'CPP'
#include <lean/config.h>
#include "flat_hash.h"
#include <utility>
size_t lean_hdr_probe(void * p, unsigned u) {
    lean::flat_hash_map<std::pair<void *, unsigned>, unsigned, lean::ptr_u32_hash> m;
    m.emplace(std::make_pair(p, u), u + 1u);
    auto it = m.find(std::make_pair(p, u));
    return it == m.end() ? 0u : it->second;
}
CPP
    rm -f "$BUILD_ROOT/test_lean_hdr.o"

    if [[ "$WITH_FAST_RC" -eq 1 ]]; then
        [[ -f "$FAST_RC_DIR/test_fast_rc.cpp" && -f "$FAST_RC_DIR/apply_fast_rc_to_lean.py" ]] || \
            die "--with-fast-rc requested but $FAST_RC_DIR is incomplete"
        log "Gate 0 (--with-fast-rc): test_fast_rc ASan+UBSan (-DLEAN_MIMALLOC & -ULEAN_MIMALLOC)"
        run_san "$BUILD_ROOT/test_frc_mi" -DLEAN_MIMALLOC -pthread "$FAST_RC_DIR/test_fast_rc.cpp"
        run_san "$BUILD_ROOT/test_frc_nomi" -ULEAN_MIMALLOC -pthread "$FAST_RC_DIR/test_fast_rc.cpp"
    fi
}

prepare_lean_source() {
    SRC_DIR="$BUILD_ROOT/lean4"
    rm -rf "$SRC_DIR"
    if [[ -n "$LEAN_SRC_OVERRIDE" ]]; then
        git clone --local --no-hardlinks "$LEAN_SRC_OVERRIDE" "$SRC_DIR"
        git -C "$SRC_DIR" checkout --detach "$EXPECTED_GITHASH"
    else
        git clone --depth 1 --branch "$LEAN_TAG" https://github.com/leanprover/lean4.git "$SRC_DIR"
    fi
    [[ "$(git -C "$SRC_DIR" rev-parse HEAD)" == "$EXPECTED_GITHASH" ]] || die "$SRC_DIR HEAD != $EXPECTED_GITHASH"

    "$PYTHON_BIN" "$SCRIPT_DIR/apply_flathash_to_lean.py" "$SRC_DIR" --tier "$TIER" --emit-patch "$BUILD_ROOT/applied_flathash.patch"
    "$PYTHON_BIN" "$SCRIPT_DIR/apply_flathash_to_lean.py" "$SRC_DIR" --tier "$TIER" --check
    if [[ "$WITH_FAST_RC" -eq 1 ]]; then
        "$PYTHON_BIN" "$FAST_RC_DIR/apply_fast_rc_to_lean.py" "$SRC_DIR" --emit-patch "$BUILD_ROOT/applied_fast_rc.patch"
        "$PYTHON_BIN" "$FAST_RC_DIR/apply_fast_rc_to_lean.py" "$SRC_DIR" --check
    fi
}

verify_stage1_abi() {
    local s1="$1" inc="$1/include/lean"
    [[ -f "$inc/config.h" && -f "$inc/version.h" && -f "$s1/CMakeCache.txt" ]] || fail "missing ABI files in $s1"
    grep -qE '^#define[[:space:]]+LEAN_MIMALLOC\b' "$inc/config.h" || fail "config.h lacks LEAN_MIMALLOC"
    local built_ver stock_ver
    built_ver="$(grep -E 'LEAN_VERSION_STRING|LEAN_SPECIAL_VERSION_DESC' "$inc/version.h" || true)"
    stock_ver="$(grep -E 'LEAN_VERSION_STRING|LEAN_SPECIAL_VERSION_DESC' "$SYSROOT/include/lean/version.h" || true)"
    [[ "$built_ver" == "$stock_ver" ]] || fail "version.h mismatch"
    grep -qE '^USE_GMP:BOOL=ON$' "$s1/CMakeCache.txt" || fail "USE_GMP != ON"
    grep -qE '^USE_MIMALLOC:BOOL=ON$' "$s1/CMakeCache.txt" || fail "USE_MIMALLOC != ON"
    local gmp_hits fp_hits
    gmp_hits="$(grep -rlE --include='flags.make' -- '-D[[:space:]]*LEAN_USE_GMP\b' "$s1" 2>/dev/null | wc -l | tr -d ' ')"
    [[ "$gmp_hits" -ge 1 ]] || fail "-DLEAN_USE_GMP missing from stage1 flags.make"
    fp_hits="$(grep -rlE --include='flags.make' -- '-ffp-contract=off\b' "$s1" 2>/dev/null | wc -l | tr -d ' ')"
    [[ "$fp_hits" -ge 1 ]] || fail "-ffp-contract=off missing from stage1 flags.make"
    log "Stage1 ABI verified (config.h, version.h, USE_GMP=ON in $gmp_hits flags.make, -ffp-contract=off in $fp_hits, USE_MIMALLOC=ON)"
}

build_overlay_sysroot() {
    local stage_lib_dir="$1" overlay_dir="$2"
    rm -rf "$overlay_dir"
    mkdir -p "$overlay_dir/lib/lean"
    for item in "$SYSROOT"/*; do [[ "$(basename "$item")" == "lib" ]] || ln -s "$item" "$overlay_dir/$(basename "$item")"; done
    for item in "$SYSROOT/lib"/*; do [[ "$(basename "$item")" == "lean" ]] || ln -s "$item" "$overlay_dir/lib/$(basename "$item")"; done
    for item in "$SYSROOT/lib/lean"/*; do ln -s "$item" "$overlay_dir/lib/lean/$(basename "$item")"; done
    for lib in libleanrt.a libleanrt_initial-exec.a libleancpp.a; do
        [[ -f "$stage_lib_dir/$lib" ]] || fail "missing rebuilt $stage_lib_dir/$lib"
        rm -f "$overlay_dir/lib/lean/$lib"
        cp -f "$stage_lib_dir/$lib" "$overlay_dir/lib/lean/$lib"
    done
    log "Assembled overlay sysroot at $overlay_dir"
}

relink_repl() {
    local target_sysroot="$1" out_raw_bin="$2" link_work="$BUILD_ROOT/repl_link"
    local link_map="$link_work/relink.map"
    rm -rf "$link_work" && mkdir -p "$link_work"
    cp -a "$REPL_DIR" "$link_work/repl"
    rm -f "$link_work/repl/.lake/build/bin/repl" "$link_work/repl/.lake/build/bin/repl.trace"

    "$PYTHON_BIN" - "$link_work/repl/lakefile.toml" "$link_map" <<'PY'
import re, sys
from pathlib import Path

p, link_map = Path(sys.argv[1]), sys.argv[2]
req = ["-Wl,--emit-relocs", "-Wl,-z,max-page-size=0x200000", f"-Wl,-Map={link_map}"]
sections, hdr, body = [], "", []
for ln in p.read_text(encoding="utf-8").splitlines(keepends=True):
    if re.match(r"^\s*\[", ln):
        sections.append((hdr, body)); hdr, body = ln, []
    else:
        body.append(ln)
sections.append((hdr, body))

for i, (h, b) in enumerate(sections):
    txt = "".join(b)
    if h.strip() == "[[lean_exe]]" and re.search(r'^\s*name\s*=\s*"repl"\s*$', txt, re.M):
        assert re.search(r'^\s*supportInterpreter\s*=\s*true\s*$', txt, re.M), f"supportInterpreter missing in {p}"
        m = re.search(r'^(\s*moreLinkArgs\s*=\s*\[)(.*?)(\]\s*)$', txt, re.M | re.S)
        if m:
            merged = [a for a in re.findall(r'"([^"]*)"', m.group(2)) if not a.startswith("-Wl,-Map=")]
            merged += [f for f in req if f not in merged]
            rendered = ", ".join(f'"{a}"' for a in merged)
            txt = txt[: m.start()] + f"moreLinkArgs = [{rendered}]\n" + txt[m.end() :]
        else:
            rendered = ", ".join(f'"{a}"' for a in req)
            txt = re.sub(r'^(\s*supportInterpreter\s*=\s*true\s*\n)', rf'\1moreLinkArgs = [{rendered}]\n', txt, count=1, flags=re.M)
        sections[i] = (h, [txt])
        p.write_text("".join(sh + "".join(sb) for sh, sb in sections), encoding="utf-8")
        raise SystemExit(0)
raise SystemExit(f'[[lean_exe]] name="repl" not found in {p}')
PY

    (cd "$link_work/repl" && env "LEAN_SYSROOT=$target_sysroot" "LAKE_OVERRIDE_LEAN=true" "PATH=$target_sysroot/bin:$PATH" \
        lake build repl -v >"$LOG_DIR/repl_relink.log" 2>&1)
    local lib_dir="$target_sysroot/lib/lean"
    [[ -s "$link_map" ]] || fail "link map missing (see $LOG_DIR/repl_relink.log)"
    grep -Fq "$lib_dir/libleancpp.a" "$link_map" || fail "link map missing rebuilt libleancpp.a"
    grep -Fq "$lib_dir/libleanrt.a" "$link_map" || fail "link map missing rebuilt libleanrt.a"

    cp -f "$link_work/repl/.lake/build/bin/repl" "${out_raw_bin}.tmp.$$"
    chmod 0755 "${out_raw_bin}.tmp.$$"
    mv -f "${out_raw_bin}.tmp.$$" "$out_raw_bin"
    if [[ -f "$REPL_DIR/.lake/build/bin/repl" ]]; then
        write_src_b2b_sidecar "$REPL_DIR/.lake/build/bin/repl" "$out_raw_bin" "${out_raw_bin}.src_b2b"
    else
        rm -f "${out_raw_bin}.src_b2b"
    fi
    log "Linked raw repl -> $out_raw_bin ($(du -h "$out_raw_bin" | awk '{print $1}'))"
}

# Shared live REPL driver: mode=verify (caps, dynlib, C++ kernel-throw unwind, FD-3 cancel, recovery)
# or mode=train (clean-exit BOLT training over --bodies-json or built-in Mathlib proofs).
run_repl_driver() {
    "$PYTHON_BIN" -I - "$1" "$2" "$EXPECTED_GITHASH" "$MATHLIB_DIR" "${DYNLIB_SO:-}" "${BODIES_JSON:-}" <<'PY'
import json, os, select, subprocess, sys, threading, time

mode, bin_path, expected_hash, mathlib_dir, so_path, bodies_path = sys.argv[1:7]

def check(cond, msg):
    if not cond:
        raise RuntimeError(str(msg))

if mode == "verify":
    caps_cmd = [bin_path, "--capabilities"] + (["--load-dynlib", so_path] if so_path else [])
    caps = json.loads(subprocess.check_output(caps_cmd, cwd=mathlib_dir, text=True, timeout=30))
    check(caps.get("lean_githash") == expected_hash, f"githash mismatch: {caps}")
    for req in ("repl_capabilities", "ndjson", "ephemeral", "cancel_fd", "load_dynlib"):
        check(caps.get(req) is True, f"missing capability {req}: {caps}")
    if so_path:
        check(not (caps.get("failed_dynlibs") or []), f"failed_dynlibs non-empty: {caps}")
        check(os.path.realpath(so_path) in [os.path.realpath(p) for p in (caps.get("loaded_dynlibs") or [])], caps)

raw = subprocess.check_output(["lake", "env", "env", "-0"], cwd=mathlib_dir)
env = {k.decode("utf-8", "surrogateescape"): v.decode("utf-8", "surrogateescape")
       for item in raw.split(b"\0") if b"=" in item for k, v in [item.split(b"=", 1)]}
env["LEAN_NUM_THREADS"] = "1"
c_r = c_w = None
pass_fds = ()
if mode == "verify":
    c_r, c_w = os.pipe()
    os.set_inheritable(c_r, True)
    env["LEAN_REPL_CANCEL_FD"] = str(c_r)
    pass_fds = (c_r,)
else:
    env.pop("LEAN_REPL_CANCEL_FD", None)
    env.update({
        "LEAN_SERVER_COOP_CANCEL": "0", "MIMALLOC_ALLOW_THP": "1",
        "MIMALLOC_ALLOW_LARGE_OS_PAGES": "1", "MIMALLOC_EAGER_COMMIT": "1",
        "MIMALLOC_ARENA_EAGER_COMMIT": "1", "MIMALLOC_PURGE_DELAY": "-1", "MIMALLOC_PURGE_DECOMMITS": "0",
    })

cmd = [bin_path, "--ndjson", "--leak-env"] + (["--load-dynlib", so_path] if so_path else [])
t0 = time.perf_counter()
proc = subprocess.Popen(cmd, cwd=mathlib_dir, env=env, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                        stderr=subprocess.PIPE, bufsize=0, pass_fds=pass_fds)
if c_r is not None:
    os.close(c_r)
err_chunks = []

def _drain_stderr():
    try:
        while chunk := proc.stderr.read(65536):
            err_chunks.append(chunk)
    except OSError:
        pass

err_thread = threading.Thread(target=_drain_stderr, daemon=True)
err_thread.start()
buf = bytearray()

def send(obj):
    proc.stdin.write((json.dumps(obj) + "\n").encode("utf-8"))
    proc.stdin.flush()

def recv(timeout_s: float):
    deadline, fd = time.monotonic() + timeout_s, proc.stdout.fileno()
    while True:
        nl = buf.find(b"\n")
        if nl != -1:
            line = bytes(buf[:nl]); del buf[: nl + 1]
            return json.loads(line.decode("utf-8"))
        rem = deadline - time.monotonic()
        if rem <= 0 or not select.select([fd], [], [], rem)[0]:
            raise TimeoutError(f"Timed out after {timeout_s}s waiting for REPL reply")
        chunk = os.read(fd, 65536)
        if not chunk:
            raise EOFError("Unexpected EOF from REPL")
        buf.extend(chunk)

ok_done = False
rc = None
try:
    send({"cmd": "import Mathlib", "rid": "hdr"})
    r0 = recv(180.0)
    check(r0.get("env") == 0 and not any(m.get("severity") == "error" for m in (r0.get("messages") or [])), r0)

    if mode == "verify":
        send({"cmd": "theorem ok_ring (a b : Nat) : (a + b)^2 = a^2 + 2*a*b + b^2 := by ring", "env": 0, "ephemeral": True, "rid": "ok1"})
        r1 = recv(30.0)
        check(r1.get("env") == 0 and not r1.get("messages") and not r1.get("sorries"), r1)

        send({"cmd": "example : False := by trivial", "env": 0, "ephemeral": True, "infotree": "failure_goals", "rid": "rej1"})
        r2 = recv(30.0)
        check(any(m.get("severity") == "error" for m in (r2.get("messages") or [])), r2)
        check(isinstance(r2.get("infotree"), list) and len(r2["infotree"]) >= 1, r2)

        # C++ kernel_exception unwind test 1: ill-typed proof term assigned directly to goal.
        send({"cmd": (
            'local elab "assign_raw_ill_typed" : tactic => do\n'
            '  let g ← Lean.Elab.Tactic.getMainGoal\n'
            '  g.assign (Lean.mkConst ``True.intro)\n'
            '  Lean.Elab.Tactic.replaceMainGoal []\n'
            'theorem kthrow_mvar : False := by assign_raw_ill_typed\n'
        ), "env": 0, "ephemeral": True, "rid": "kt1"})
        rk1 = recv(30.0)
        check(any(m.get("severity") == "error" and "(kernel)" in (m.get("data") or "")
                  and "declaration type mismatch" in (m.get("data") or "") for m in (rk1.get("messages") or [])), rk1)

        # C++ kernel_exception unwind test 2: direct addDecl throw across .eh_frame tables.
        send({"cmd": (
            "open Lean Elab Command in\n"
            "run_cmd liftCoreM (addDecl (.thmDecl { name := `kthrow_decl, levelParams := [], "
            "type := mkConst ``False, value := mkConst ``True.intro }))\n"
        ), "env": 0, "ephemeral": True, "rid": "kt2"})
        rk2 = recv(30.0)
        check(any(m.get("severity") == "error" and "(kernel)" in (m.get("data") or "") for m in (rk2.get("messages") or [])), rk2)

        send({"cmd": "theorem post_kthrow_ok (a b : Nat) : (a + b) * (a + b) = a*a + 2*a*b + b*b := by ring", "env": 0, "ephemeral": True, "rid": "krec"})
        rkrec = recv(30.0)
        check(rkrec.get("env") == 0 and not rkrec.get("messages") and not rkrec.get("sorries"), rkrec)

        send({"cmd": "set_option maxHeartbeats 100000000 in\ntheorem slow_cancel : True := by\n  repeat' (have _ : 1 + 1 = 2 := rfl)\n",
              "env": 0, "ephemeral": True, "rid": "can1"})
        time.sleep(0.08)
        os.write(c_w, (json.dumps({"op": "cancel", "rid": "can1"}) + "\n").encode("utf-8"))
        rcan = recv(15.0)
        check(rcan.get("rid") == "can1" and rcan.get("cancelled") is True and not rcan.get("dirty"), rcan)

        send({"cmd": "theorem post_cancel_ok : (2 : Nat) + 2 = 4 := by omega", "env": 0, "ephemeral": True, "rid": "rec1"})
        rrec = recv(30.0)
        check(rrec.get("env") == 0 and not rrec.get("messages") and not rrec.get("sorries"), rrec)

        send({"stats": True, "rid": "st1"})
        check(recv(10.0).get("cmdStatesSize") == 1, "ephemeral cmdStatesSize leak")
    else:
        if bodies_path and os.path.isfile(bodies_path):
            data = json.load(open(bodies_path, encoding="utf-8"))
            bodies = [it["body"] for it in ((data["tier_a"] + data["tier_b"]) if isinstance(data, dict) else data)]
        else:
            bodies = [
                "theorem t1 (a b c : ℤ) : (a + b + c)^2 = a^2 + b^2 + c^2 + 2*a*b + 2*b*c + 2*c*a := by ring",
                "theorem t2 (n : ℕ) : ∑ i ∈ Finset.range (n + 1), i * 2 = n * (n + 1) := by induction n with | zero => simp | succ k ih => rw [Finset.sum_range_succ, ih]; ring",
                "theorem t3 (x y : ℝ) (h : x ≤ y) : 2 * x + 1 ≤ 2 * y + 1 := by linarith",
                "theorem t4 (p q r : Prop) : (p ∧ q → r) ↔ (p → q → r) := by tauto",
                "theorem t5 (a b : ℕ) (h : a + b = 10) : b + a = 10 := by omega",
                "theorem t6 (x : ℝ) (hx : 0 < x) : 0 < x^2 + 1 := by positivity",
                "theorem t7 (a b : ℚ) (hb : b ≠ 0) : (a / b) * b = a := by field_simp",
            ]
        for idx, body in enumerate(bodies):
            send({"cmd": body, "env": 0, "ephemeral": True, "rid": f"tr-{idx}"})
            r = recv(120.0)
            errs = [m for m in (r.get("messages") or []) if m.get("severity") == "error"]
            check(r.get("env") == 0 and not errs and "message" not in r, f"training proof rejected at {idx}: {r}")
        send({"cmd": "example : False := by trivial", "env": 0, "ephemeral": True, "infotree": "failure_goals", "rid": "fg"})
        rfg = recv(30.0)
        check(isinstance(rfg.get("infotree"), list) and len(rfg["infotree"]) >= 1, rfg)
    ok_done = True
finally:
    try: proc.stdin.close()
    except OSError: pass
    if c_w is not None:
        try: os.close(c_w)
        except OSError: pass
    if not ok_done:
        try: proc.kill()
        except OSError: pass
        try: proc.wait(timeout=10)
        except subprocess.SubprocessError: pass
    else:
        try:
            rc = proc.wait(timeout=300)
        except subprocess.TimeoutExpired:
            try: proc.kill()
            except OSError: pass
            proc.wait()
            raise
    err_thread.join(timeout=5.0)
    try: proc.stdout.close()
    except OSError: pass
    try: proc.stderr.close()
    except OSError: pass

err = b"".join(err_chunks).decode("utf-8", "replace")
check(rc == 0, f"REPL ({mode}) exited rc={rc}: {err[:500]}")
if mode == "verify":
    check("warning: cancel fd" not in err and "warning: could not load" not in err, err)
    print(f"LIVE VERIFY PASSED (caps+dynlib+kernel-throw-unwind+FD3-cancel+recovery): {bin_path}")
else:
    print(f"BOLT training completed in {time.perf_counter() - t0:.2f}s (rc=0)")
PY
}

verify_repl_binary() {
    local bin="$1" expect_relocs="$2" audit_dir="$BUILD_ROOT/audit"
    mkdir -p "$audit_dir"
    nm -C "$bin" >"$audit_dir/nm.txt" 2>/dev/null || true
    local fh_count old_rec
    fh_count="$(grep -c 'lean::flat_hash_detail::flat_hash_table' "$audit_dir/nm.txt" || true)"
    old_rec="$(grep -cE 'replace_rec_fn::key_hasher.*__hash_table|__hash_table.*replace_rec_fn::key_hasher' "$audit_dir/nm.txt" || true)"
    [[ "$fh_count" -ge 4 ]] || fail "expected >=4 flat_hash_table symbols in $bin (found $fh_count)"
    [[ "$old_rec" -eq 0 ]] || fail "legacy replace_rec_fn __hash_table still present ($old_rec)"
    if [[ "$WITH_FAST_RC" -eq 1 ]]; then
        [[ "$(grep -c 'lean_dec_ref_cold_stock' "$audit_dir/nm.txt" || true)" -ge 1 ]] || fail "lean_dec_ref_cold_stock missing"
    fi

    readelf -lW "$bin" >"$audit_dir/phdrs.txt"
    readelf -SW "$bin" >"$audit_dir/shdrs.txt"
    readelf -dW "$bin" >"$audit_dir/dyn.txt" 2>/dev/null || true
    readelf --version-info "$bin" >"$audit_dir/versions.txt" 2>/dev/null || true
    local exec_loads bad_aligns
    exec_loads="$(awk '$1=="LOAD" && $0 ~ /R E|RWE/ {print $NF}' "$audit_dir/phdrs.txt")"
    bad_aligns="$(awk '$1=="LOAD" && $0 ~ /R E|RWE/ && $NF != "0x200000" {print $NF}' "$audit_dir/phdrs.txt")"
    [[ -n "$exec_loads" && -z "$bad_aligns" ]] || fail "exec PT_LOAD alignment != 0x200000 in $bin"
    [[ "$expect_relocs" -ne 1 ]] || grep -q '\.rela\.text' "$audit_dir/shdrs.txt" || fail "raw binary missing .rela.text"
    ! grep -q 'libleanshared\.so' "$audit_dir/dyn.txt" || fail "$bin unexpectedly links dynamic libleanshared.so"

    run_repl_driver verify "$bin"
}

run_bolt() {
    local raw_bin="$1" bolt_bin="$2" bolt_dir="$BUILD_ROOT/bolt"
    rm -rf "$bolt_dir" && mkdir -p "$bolt_dir"
    log "BOLT: instrumenting $raw_bin"
    "$LLVM_BOLT" "$raw_bin" -o "$bolt_dir/repl.inst" -instrument \
        --instrumentation-file="$bolt_dir/repl.fdata" --instrumentation-file-append-pid \
        >"$LOG_DIR/bolt_instrument.log" 2>&1

    if [[ -n "$TRAIN_SCRIPT" ]]; then
        LEAN_SERVER_COOP_CANCEL=0 bash -c "$TRAIN_SCRIPT \"\$1\"" _ "$bolt_dir/repl.inst"
    else
        run_repl_driver train "$bolt_dir/repl.inst"
    fi

    shopt -s nullglob; local fdata_files=("$bolt_dir"/repl.fdata*); shopt -u nullglob
    [[ "${#fdata_files[@]}" -gt 0 ]] || fail "BOLT produced 0 .fdata files"
    local merged="$bolt_dir/merged.fdata"
    if [[ "${#fdata_files[@]}" -eq 1 ]]; then cp "${fdata_files[0]}" "$merged"
    elif [[ -n "$MERGE_FDATA" ]]; then "$MERGE_FDATA" "${fdata_files[@]}" -o "$merged" >"$LOG_DIR/bolt_merge.log" 2>&1
    else cat "${fdata_files[@]}" >"$merged"; fi
    test -s "$merged"

    log "BOLT: optimizing layout (-icf=0 -split-eh) -> $bolt_bin"
    "$LLVM_BOLT" "$raw_bin" -o "$bolt_bin" -data="$merged" \
        -reorder-blocks=ext-tsp -reorder-functions=cdsort -split-functions -split-all-cold \
        -split-eh -icf=0 -use-gnu-stack -dyno-stats >"$LOG_DIR/bolt_opt.log" 2>&1
    tail -n 20 "$LOG_DIR/bolt_opt.log"
    chmod 0755 "$bolt_bin"
}

stage_or_install() {
    local bin="$1" suffix="$2" staged="$CAND_DIR/repl.${2}"
    cp -f "$bin" "${staged}.tmp.$$" && chmod 0755 "${staged}.tmp.$$"
    mv -f "${staged}.tmp.$$" "$staged"
    local sha
    sha="$(sha256_file "$staged")"
    printf '%s  %s\n' "$sha" "$(basename "$staged")" >"${staged}.sha256.tmp.$$"
    mv -f "${staged}.sha256.tmp.$$" "${staged}.sha256"
    if [[ -n "$REPL_DIR" && -f "$REPL_DIR/.lake/build/bin/repl" ]]; then
        write_src_b2b_sidecar "$REPL_DIR/.lake/build/bin/repl" "$staged" "${staged}.src_b2b"
    else
        rm -f "${staged}.src_b2b"
    fi
    log "Staged verified binary -> $staged (sha256=$sha)"

    if [[ -n "$OUT_BIN" ]]; then
        local out_dir use_sudo=0
        out_dir="$(dirname "$OUT_BIN")"
        if [[ ! -d "$out_dir" ]]; then mkdir -p "$out_dir" 2>/dev/null || { sudo mkdir -p "$out_dir"; use_sudo=1; }
        elif [[ ! -w "$out_dir" ]]; then use_sudo=1; fi
        run_inst() { if [[ "$use_sudo" -eq 1 ]]; then sudo "$@"; else "$@"; fi; }
        run_inst install -m 0755 "$staged" "${OUT_BIN}.tmp.$$"
        run_inst install -m 0644 "${staged}.sha256" "${OUT_BIN}.sha256.tmp.$$"
        if [[ -f "${staged}.src_b2b" ]]; then
            run_inst install -m 0644 "${staged}.src_b2b" "${OUT_BIN}.src_b2b.tmp.$$"
        fi
        # Publish the executable atomically BEFORE updating sidecar metadata so readers never
        # pair a new .src_b2b sidecar with an older binary.
        run_inst mv -f "${OUT_BIN}.tmp.$$" "$OUT_BIN"
        run_inst mv -f "${OUT_BIN}.sha256.tmp.$$" "${OUT_BIN}.sha256"
        if [[ -f "${staged}.src_b2b" ]]; then
            run_inst mv -f "${OUT_BIN}.src_b2b.tmp.$$" "${OUT_BIN}.src_b2b"
        else
            run_inst rm -f "${OUT_BIN}.src_b2b"
        fi
        log "Installed verified binary -> $OUT_BIN (sha256=$sha)"
    fi
}

run_fast_cpp_mode() {
    local cc="${HOST_CC:-}" cxx="${HOST_CXX:-}" lld="$SYSROOT/bin/ld.lld" libcxx_inc="$HOST_LIBCXX_INC"
    if [[ -z "$cc" && -z "$cxx" && ! -f "$SYSROOT/include/c++/v1/__config" && -n "$CLANG19" && -n "$CLANGXX19" && -f "/usr/lib/llvm-19/include/c++/v1/__config" ]]; then
        cc="$CLANG19"; cxx="$CLANGXX19"
        [[ -n "$LLD19" ]] && lld="$LLD19"
        libcxx_inc="${libcxx_inc:-/usr/lib/llvm-19/include/c++/v1}"
    fi
    cc="${cc:-$SYSROOT/bin/clang}"
    cxx="${cxx:-$SYSROOT/bin/clang++}"
    [[ -x "$cc" ]] || die "C compiler not found at $cc"
    if [[ ! -x "$cxx" ]]; then
        cxx="$BUILD_ROOT/tools/clang++"
        printf '#!/usr/bin/env bash\nexec "%s" --driver-mode=g++ "$@"\n' "$cc" >"$cxx"
        chmod 0755 "$cxx"
    fi

    if [[ -z "$libcxx_inc" ]]; then
        for cand in "$SYSROOT/include/c++/v1" "$(dirname "$cxx")/../include/c++/v1" \
                    "$(dirname "$cxx")/../include/x86_64-unknown-linux-gnu/c++/v1" \
                    "/usr/lib/llvm-19/include/c++/v1" "/usr/include/c++/v1"; do
            [[ -f "$cand/__config" ]] && grep -q '_LIBCPP_VERSION' "$cand/__config" && { libcxx_inc="$cand"; break; }
        done
    fi
    [[ -n "$libcxx_inc" && -f "$libcxx_inc/__config" ]] && grep -q '_LIBCPP_VERSION' "$libcxx_inc/__config" || \
        die "matched libc++ headers not found; pass --host-libcxx-inc DIR"

    local march_flag
    march_flag="$(resolve_march "$cxx")"
    log "Compiler: $("$cxx" --version | head -n 1) ($march_flag, libc++=$libcxx_inc)"

    local build_dir="$BUILD_ROOT/fast_cpp_build"
    rm -rf "$build_dir" && mkdir -p "$build_dir"

    # Mask glibc >=2.38 C23 symbol redirects (__isoc23_strtol/fscanf) when compiling against Lean's sysroot archives.
    local no_isoc23_hdr="$build_dir/no_isoc23.h"
    cat >"$no_isoc23_hdr" <<'HDR'
#pragma once
#include <features.h>
#undef __GLIBC_USE_ISOC23
#define __GLIBC_USE_ISOC23 0
#undef __GLIBC_USE_C23_STRTOL
#define __GLIBC_USE_C23_STRTOL 0
HDR

    local c_flags="-O3 $march_flag -ffp-contract=off -fno-semantic-interposition -DNDEBUG -include $no_isoc23_hdr"
    local cxx_flags="$c_flags -stdlib=libc++ -isystem $libcxx_inc"
    [[ -d "$SYSROOT/include/x86_64-unknown-linux-gnu/c++/v1" ]] && \
        cxx_flags="$cxx_flags -isystem $SYSROOT/include/x86_64-unknown-linux-gnu/c++/v1"

    log "Configuring Lean 4 CMake (STAGE1_PREV_STAGE=$SYSROOT)"
    cmake -S "$SRC_DIR" -B "$build_dir" -G "Unix Makefiles" \
        -DCMAKE_BUILD_TYPE=Release -DCMAKE_C_COMPILER="$cc" -DCMAKE_CXX_COMPILER="$cxx" \
        -DCMAKE_C_FLAGS="-include $no_isoc23_hdr" -DCMAKE_CXX_FLAGS="-include $no_isoc23_hdr" \
        -DCMAKE_C_FLAGS_RELEASE="$c_flags" -DCMAKE_CXX_FLAGS_RELEASE="$cxx_flags" \
        -DLEAN_EXTRA_CXX_FLAGS="$cxx_flags" -DLEAN_EXTRA_LINKER_FLAGS="-fuse-ld=$lld -L$SYSROOT/lib" \
        -DUSE_GMP=ON -DUSE_MIMALLOC=ON -DMULTI_THREAD=ON -DLEAN_SPECIAL_VERSION_DESC=rc1 \
        -DSTAGE1_PREV_STAGE="$SYSROOT" >"$LOG_DIR/cmake.log" 2>&1

    local s1_dir="$build_dir/stage1"
    [[ -f "$s1_dir/Makefile" ]] || make -C "$build_dir" -j"$JOBS" stage1-configure >"$LOG_DIR/stage1_cfg.log" 2>&1
    [[ -f "$s1_dir/Makefile" ]] || fail "stage1/Makefile missing (see $LOG_DIR/stage1_cfg.log)"

    log "Building stage1 C++ archives (leanrt, leanrt_initial-exec, leancpp) with -j$JOBS"
    make -C "$s1_dir" -j"$JOBS" leanrt leanrt_initial-exec leancpp >"$LOG_DIR/stage1_build.log" 2>&1
    verify_stage1_abi "$s1_dir"

    local stage_lib_dir="$BUILD_ROOT/stage1_libs"
    rm -rf "$stage_lib_dir" && mkdir -p "$stage_lib_dir"
    for lib in libleanrt.a libleanrt_initial-exec.a libleancpp.a; do
        local found=""
        for sub in lib/lean runtime .; do
            [[ -f "$s1_dir/$sub/$lib" ]] && { found="$s1_dir/$sub/$lib"; break; }
        done
        [[ -n "$found" ]] || fail "rebuilt $lib not found under $s1_dir"
        cp -f "$found" "$stage_lib_dir/$lib"
    done

    local overlay_dir="$BUILD_ROOT/overlay_sysroot"
    build_overlay_sysroot "$stage_lib_dir" "$overlay_dir"
    if [[ -z "$REPL_DIR" ]]; then
        log "Overlay sysroot ready at $overlay_dir (pass --repl-dir and --mathlib-dir to relink & verify REPL)"
        return 0
    fi

    local raw_bin="$BUILD_ROOT/repl.raw"
    relink_repl "$overlay_dir" "$raw_bin"
    verify_repl_binary "$raw_bin" 1

    if [[ "$RUN_BOLT" -eq 1 ]]; then
        local bolt_bin="$BUILD_ROOT/bolt/repl.bolt"
        run_bolt "$raw_bin" "$bolt_bin"
        if [[ -f "$REPL_DIR/.lake/build/bin/repl" ]]; then
            write_src_b2b_sidecar "$REPL_DIR/.lake/build/bin/repl" "$bolt_bin" "${bolt_bin}.src_b2b"
        fi
        verify_repl_binary "$bolt_bin" 0
        stage_or_install "$bolt_bin" "bolt"
    else
        stage_or_install "$raw_bin" "raw"
    fi
}

run_gate0
prepare_lean_source
run_fast_cpp_mode
