#!/usr/bin/env bash
# Step 12: Build patched Lean 4 v4.34.0-rc1 (SwissTable flat_hash + Zen 5)
# and stage/publish a verified, BOLT-optimized, 2 MiB HugeText-aligned `repl`.
#
# Workflow (enforces 72/72 conformance before any production publish):
#   Phase 1 (default: build & stage candidate strictly under --build-root/candidates/):
#     ./build_lean_zen5.sh --mode fast-cpp --tier core \
#       --repl-dir /home/paws/kimina-lean-server/repl \
#       --mathlib-dir /home/paws/kimina-lean-server/mathlib4 \
#       --dynlib-so /opt/leanhuge/libmathlib_tactics_79e83e23757fa0c5324f9fe1.so \
#       --bodies-json /tmp/tier_ab_bodies.json
#
#   Phase 2 (run frozen 72/72 verify_suite.py + 72/72 cold differential_conformance.py
#     against an isolated loopback server running the staged candidate).
#
#   Phase 3 (atomic publish to production --out-bin ONLY with both 72/72 reports):
#     ./build_lean_zen5.sh --publish-from /tmp/lean4_zen5_step12/candidates/repl.step12.bolt \
#       --repl-dir /home/paws/kimina-lean-server/repl \
#       --verify-report /tmp/step12_verify.json \
#       --diff-report /tmp/step12_diff.json \
#       --out-bin /opt/leanhuge/repl
#
# Isolation guarantees:
#   - NEVER modifies ~/.elan, caller's --lean-src, --repl-dir, or :8000 / :8091 / :443.
#   - Production --out-bin is NEVER written without passing 72/72 verify + 72/72 cold diff.

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
EXPECTED_GITHASH="3447a668783dbce1a8fdb97101dd067687b2b418"
LEAN_TAG="v4.34.0-rc1"

MODE="fast-cpp"
TIER="core"
BUILD_ROOT="/tmp/lean4_zen5_step12"
SYSROOT="${LEAN_SYSROOT:-$HOME/.elan/toolchains/leanprover--lean4---v4.34.0-rc1}"
REPL_DIR=""
MATHLIB_DIR=""
DYNLIB_SO=""
BODIES_JSON=""
OUT_BIN=""
PUBLISH_FROM=""
ATTEST_SHA256=""
JOBS="$(nproc 2>/dev/null || getconf _NPROCESSORS_ONLN || echo 16)"
RUN_BOLT=1
RUN_PGO=1
TRAIN_SCRIPT=""
SKIP_GATE0=0
WITH_FAST_RC=0
FAST_RC_DIR="$(cd "$SCRIPT_DIR/.." && pwd)/step12b_fast_rc"
LEAN_SRC_OVERRIDE=""
HOST_CC=""
HOST_CXX=""
HOST_LIBCXX_INC=""
VERIFY_REPORT=""
DIFF_REPORT=""

usage() {
    cat <<EOF
Usage: $(basename "$0") [options]
  --mode fast-cpp|full-stage1   Build mode (default: fast-cpp)
  --tier core|sharecommon|all   flat_hash manifest tier (default: core)
  --build-root DIR              Isolated build & staging workspace (default: /tmp/lean4_zen5_step12)
  --sysroot DIR                 Stock Lean v4.34.0-rc1 sysroot (default: ~/.elan/.../v4.34.0-rc1)
  --host-cc PATH                Override host C compiler (default: \$SYSROOT/bin/clang)
  --host-cxx PATH               Override host C++ compiler (default: \$SYSROOT/bin/clang++ or wrapper)
  --host-libcxx-inc DIR         Path to matched libc++ c++/v1 headers (required if not in \$SYSROOT)
  --repl-dir DIR                REPL checkout for isolated relink & canonical .src_b2b
  --mathlib-dir DIR             Mathlib workspace (REQUIRED for candidate verification/training)
  --dynlib-so PATH              Native tactics .so to verify --load-dynlib & train BOLT
  --bodies-json PATH            Frozen Tier A+B JSON corpus for BOLT/PGO training
  --jobs N                      Parallel build jobs (default: $JOBS)
  --lean-src DIR                Local lean4 git repo to clone from (never mutated in place)
  --train-script CMD            Custom training driver taking <repl_bin>
  --no-bolt                     Skip llvm-bolt (stages candidates/repl.step12.raw)
  --no-pgo                      Skip IR-PGO in full-stage1 mode (ThinLTO + znver5 only)
  --with-fast-rc                Opt-in Step 12b: patch lean_dec_ref_cold with ST LIFO fast path
  --skip-gate0                  Skip Gate 0 hardware ASan+UBSan + Lean-header compile test

  Publish gate (requires BOTH 72/72 reports + candidate digest attestation):
  --publish-from PATH           Staged candidate binary to atomically publish to --out-bin
  --out-bin PATH                Production destination (e.g. /opt/leanhuge/repl)
  --verify-report JSON          Frozen 72/72 verify_suite.py JSON report (REQUIRED for publish)
  --diff-report JSON            Frozen 72/72 differential_conformance.py JSON report (REQUIRED for publish)
  --attest-sha256 HEX           Optional explicit sha256 to match against --publish-from
EOF
}

while [[ $# -gt 0 ]]; do
    case "$1" in
        --mode) MODE="$2"; shift 2 ;;
        --tier) TIER="$2"; shift 2 ;;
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
        --publish-from) PUBLISH_FROM="$2"; shift 2 ;;
        --attest-sha256) ATTEST_SHA256="$2"; shift 2 ;;
        --jobs) JOBS="$2"; shift 2 ;;
        --lean-src) LEAN_SRC_OVERRIDE="$2"; shift 2 ;;
        --train-script) TRAIN_SCRIPT="$2"; shift 2 ;;
        --verify-report) VERIFY_REPORT="$2"; shift 2 ;;
        --diff-report) DIFF_REPORT="$2"; shift 2 ;;
        --no-bolt) RUN_BOLT=0; shift ;;
        --no-pgo) RUN_PGO=0; shift ;;
        --with-fast-rc) WITH_FAST_RC=1; shift ;;
        --skip-gate0) SKIP_GATE0=1; shift ;;
        -h|--help) usage; exit 0 ;;
        *) echo "ERROR: unknown argument: $1" >&2; usage; exit 2 ;;
    esac
done

log() {
    printf '[step12 %s] %s\n' "$(date +%H:%M:%S)" "$*"
}

sha256_file() {
    if command -v sha256sum >/dev/null 2>&1; then
        sha256sum "$1" | awk '{print $1}'
    else
        shasum -a 256 "$1" | awk '{print $1}'
    fi
}

# ---------------------------------------------------------------------------
# Enforce BOTH 72/72 reports + candidate digest match and publish atomically.
# ---------------------------------------------------------------------------
publish_verified_candidate() {
    local cand_bin="$1"
    if [[ ! -x "$cand_bin" ]]; then
        echo "ERROR: --publish-from binary missing or not executable: $cand_bin" >&2
        exit 2
    fi
    if [[ -z "$OUT_BIN" ]]; then
        echo "ERROR: --publish-from requires --out-bin (e.g. /opt/leanhuge/repl)" >&2
        exit 2
    fi
    if [[ -z "$VERIFY_REPORT" || ! -f "$VERIFY_REPORT" ]]; then
        echo "ERROR: production publish requires --verify-report (72/72 verify_suite.py JSON)" >&2
        exit 2
    fi
    if [[ -z "$DIFF_REPORT" || ! -f "$DIFF_REPORT" ]]; then
        echo "ERROR: production publish requires --diff-report (72/72 differential_conformance.py JSON)" >&2
        exit 2
    fi
    if [[ -z "$REPL_DIR" || ! -f "$REPL_DIR/.lake/build/bin/repl" ]]; then
        echo "ERROR: production publish requires canonical \$REPL_DIR/.lake/build/bin/repl for .src_b2b provenance" >&2
        exit 2
    fi

    local cand_sha
    cand_sha="$(sha256_file "$cand_bin")"
    if [[ -n "$ATTEST_SHA256" && "$cand_sha" != "$ATTEST_SHA256" ]]; then
        echo "ERROR: candidate sha256 ($cand_sha) != --attest-sha256 ($ATTEST_SHA256)" >&2
        exit 3
    fi
    if [[ -f "${cand_bin}.sha256" ]]; then
        local staged_sha
        staged_sha="$(awk '{print $1}' "${cand_bin}.sha256")"
        if [[ "$cand_sha" != "$staged_sha" ]]; then
            echo "ERROR: candidate bytes changed since staging ($cand_sha != $staged_sha)" >&2
            exit 3
        fi
    fi

    # Validate both 72/72 reports + mandatory candidate_sha256 match (immune to PYTHONOPTIMIZE=1).
    python3 -I - "$VERIFY_REPORT" "$DIFF_REPORT" "$cand_sha" <<'PY'
import json, sys

v_path, d_path, cand_sha = sys.argv[1:4]
v = json.load(open(v_path, encoding="utf-8"))
if not (v.get("overall_passed") is True and v.get("total_tests") == 72 and v.get("passed_tests") == 72):
    raise SystemExit(
        f"ERROR: verify_suite report did not pass 72/72: overall={v.get('overall_passed')}, "
        f"passed={v.get('passed_tests')}/{v.get('total_tests')}"
    )
d = json.load(open(d_path, encoding="utf-8"))
if not (
    d.get("overall_passed") is True
    and d.get("total_cases") == 72
    and d.get("uncached_verdict_matches") == 72
    and d.get("cached_verdict_matches") == 72
):
    raise SystemExit(
        f"ERROR: differential_conformance report did not pass 72/72: overall={d.get('overall_passed')}, "
        f"uncached={d.get('uncached_verdict_matches')}/{d.get('total_cases')}, "
        f"cached={d.get('cached_verdict_matches')}/{d.get('total_cases')}"
    )
for label, rep in (("verify_report", v), ("diff_report", d)):
    rec_sha = rep.get("candidate_sha256")
    if not isinstance(rec_sha, str) or len(rec_sha) != 64:
        raise SystemExit(
            f"ERROR: {label} missing mandatory 64-hex candidate_sha256 attestation "
            f"(refusing to publish unattested binary; got {rec_sha!r})"
        )
    if rec_sha.lower() != cand_sha.lower():
        raise SystemExit(f"ERROR: {label} candidate_sha256 ({rec_sha}) != {cand_sha}")
print(f"Conformance reports verified: verify=72/72, differential=72/72 (strict candidate_sha256={cand_sha})")
PY

    local canon_repl="$REPL_DIR/.lake/build/bin/repl"
    local canon_b2b
    canon_b2b="$(python3 -I - "$canon_repl" <<'PY'
import hashlib, sys
h = hashlib.blake2b(digest_size=16)
with open(sys.argv[1], "rb") as f:
    while chunk := f.read(1024 * 1024):
        h.update(chunk)
print(h.hexdigest())
PY
)"
    if [[ -f "${cand_bin}.src_b2b" ]]; then
        local staged_b2b
        staged_b2b="$(tr -d ' \t\r\n' < "${cand_bin}.src_b2b")"
        if [[ "$staged_b2b" != "$canon_b2b" ]]; then
            echo "ERROR: candidate link-time .src_b2b ($staged_b2b) != current canonical REPL ($canon_b2b)" >&2
            exit 3
        fi
    fi

    local out_dir
    out_dir="$(dirname "$OUT_BIN")"
    local use_sudo=0
    if [[ ! -d "$out_dir" ]]; then
        mkdir -p "$out_dir" 2>/dev/null || { sudo mkdir -p "$out_dir"; use_sudo=1; }
    elif [[ ! -w "$out_dir" ]]; then
        use_sudo=1
    fi

    local local_b2b="/tmp/step12_pub_b2b.$$"
    local local_sha="/tmp/step12_pub_sha.$$"
    printf '%s\n' "$canon_b2b" >"$local_b2b"
    printf '%s  %s\n' "$cand_sha" "$(basename "$OUT_BIN")" >"$local_sha"

    local tmp_bin="${OUT_BIN}.tmp.$$"
    local tmp_b2b="${OUT_BIN}.src_b2b.tmp.$$"
    local tmp_sha="${OUT_BIN}.sha256.tmp.$$"

    # Prepare ALL generation artifacts BEFORE committing any rename, and verify post-copy digest.
    if [[ "$use_sudo" -eq 1 ]]; then
        sudo install -o root -g root -m 0755 "$cand_bin" "$tmp_bin"
        sudo install -o root -g root -m 0644 "$local_b2b" "$tmp_b2b"
        sudo install -o root -g root -m 0644 "$local_sha" "$tmp_sha"
    else
        cp -f "$cand_bin" "$tmp_bin"
        chmod 0755 "$tmp_bin"
        cp -f "$local_b2b" "$tmp_b2b"
        cp -f "$local_sha" "$tmp_sha"
        chmod 0644 "$tmp_b2b" "$tmp_sha"
    fi
    rm -f "$local_b2b" "$local_sha"

    local copied_sha
    copied_sha="$(sha256_file "$tmp_bin")"
    if [[ "$copied_sha" != "$cand_sha" ]]; then
        if [[ "$use_sudo" -eq 1 ]]; then
            sudo rm -f "$tmp_bin" "$tmp_b2b" "$tmp_sha"
        else
            rm -f "$tmp_bin" "$tmp_b2b" "$tmp_sha"
        fi
        echo "ERROR: post-copy sha256 mismatch ($copied_sha != $cand_sha)" >&2
        exit 3
    fi

    # Commit provenance sidecar first, then binary atomically (both pre-created in same tmpfs dir).
    if [[ "$use_sudo" -eq 1 ]]; then
        sudo mv -f "$tmp_b2b" "${OUT_BIN}.src_b2b"
        sudo mv -f "$tmp_sha" "${OUT_BIN}.sha256"
        sudo mv -f "$tmp_bin" "$OUT_BIN"
    else
        mv -f "$tmp_b2b" "${OUT_BIN}.src_b2b"
        mv -f "$tmp_sha" "${OUT_BIN}.sha256"
        mv -f "$tmp_bin" "$OUT_BIN"
    fi
    log "PUBLISHED verified 72/72 candidate -> $OUT_BIN (sha256=$cand_sha, sidecar=${OUT_BIN}.src_b2b, sudo=$use_sudo)"
}

# Handle standalone --publish-from mode immediately.
if [[ -n "$PUBLISH_FROM" ]]; then
    publish_verified_candidate "$PUBLISH_FROM"
    exit 0
fi

if [[ "$MODE" != "fast-cpp" && "$MODE" != "full-stage1" ]]; then
    echo "ERROR: --mode must be fast-cpp or full-stage1 (got: $MODE)" >&2
    exit 2
fi
if [[ "$TIER" != "core" && "$TIER" != "sharecommon" && "$TIER" != "all" ]]; then
    echo "ERROR: --tier must be core, sharecommon, or all (got: $TIER)" >&2
    exit 2
fi
if [[ ! -d "$SYSROOT/include/lean" ]]; then
    echo "ERROR: Lean sysroot not found at $SYSROOT" >&2
    exit 2
fi
if [[ -n "$REPL_DIR" && ( -z "$MATHLIB_DIR" || ! -d "$MATHLIB_DIR" ) ]]; then
    echo "ERROR: --repl-dir requires a valid --mathlib-dir so live rejection/FD-3-cancel/recovery gates execute" >&2
    exit 2
fi
if [[ -n "$OUT_BIN" ]]; then
    echo "ERROR: --out-bin is only permitted with --publish-from AFTER testing the staged candidate (omit --out-bin to stage under --build-root/candidates/)" >&2
    exit 2
fi

# Auto-discover native tactics .so if not explicitly provided.
if [[ -z "$DYNLIB_SO" ]]; then
    if [[ -n "${LEAN_SERVER_PRECOMPILED_SO:-}" && -f "${LEAN_SERVER_PRECOMPILED_SO}" ]]; then
        DYNLIB_SO="$LEAN_SERVER_PRECOMPILED_SO"
    else
        shopt -s nullglob
        cands=(/opt/leanhuge/libmathlib_tactics_*.so)
        shopt -u nullglob
        if [[ "${#cands[@]}" -ge 1 ]]; then
            DYNLIB_SO="${cands[0]}"
        fi
    fi
fi

find_tool() {
    for cand in "$@"; do
        if [[ -x "$cand" ]]; then
            echo "$cand"
            return 0
        fi
        if command -v "$cand" >/dev/null 2>&1; then
            command -v "$cand"
            return 0
        fi
    done
    return 1
}

LLVM_BOLT="$(find_tool /usr/lib/llvm-19/bin/llvm-bolt llvm-bolt-19 llvm-bolt || true)"
MERGE_FDATA="$(find_tool /usr/lib/llvm-19/bin/merge-fdata merge-fdata-19 merge-fdata || true)"
CLANG19="$(find_tool clang-19 /usr/lib/llvm-19/bin/clang || true)"
CLANGXX19="$(find_tool clang++-19 /usr/lib/llvm-19/bin/clang++ || true)"
LLD19="$(find_tool ld.lld-19 /usr/lib/llvm-19/bin/ld.lld || true)"
PROFDATA19="$(find_tool llvm-profdata-19 /usr/lib/llvm-19/bin/llvm-profdata || true)"

if [[ "$RUN_BOLT" -eq 1 ]]; then
    if [[ -z "$LLVM_BOLT" ]]; then
        echo "ERROR: BOLT enabled (default) but llvm-bolt not found; install bolt-19 or pass --no-bolt" >&2
        exit 2
    fi
    bolt_ver="$("$LLVM_BOLT" --version 2>&1 || true)"
    if ! grep -qE 'LLVM version (19|2[0-9])\.' <<<"$bolt_ver"; then
        echo "ERROR: expected llvm-bolt >= 19 (got: $bolt_ver)" >&2
        exit 2
    fi
    log "BOLT tool verified: $(head -n 1 <<<"$bolt_ver")"
fi

if [[ -n "$REPL_DIR" ]] && ! command -v readelf >/dev/null 2>&1; then
    echo "ERROR: readelf is required for mandatory ELF PT_LOAD/.rela.text verification" >&2
    exit 2
fi

mkdir -p "$BUILD_ROOT/logs" "$BUILD_ROOT/tools" "$BUILD_ROOT/candidates"
LOG_DIR="$BUILD_ROOT/logs"
CAND_DIR="$BUILD_ROOT/candidates"

# ---------------------------------------------------------------------------
# Hard Release ABI Check: pinned Linux v4.34.0-rc1 requires USE_GMP=ON,
# USE_MIMALLOC=ON, MULTI_THREAD=ON, LEAN_SPECIAL_VERSION_DESC=rc1.
# Never silently downgrade USE_GMP or USE_MIMALLOC to OFF!
# ---------------------------------------------------------------------------
USE_MIMALLOC="ON"
USE_GMP="ON"
MULTI_THREAD="ON"
LEAN_SPECIAL_VERSION_DESC="rc1"

if ! grep -qE '^#define[[:space:]]+LEAN_MIMALLOC\b' "$SYSROOT/include/lean/config.h"; then
    echo "ERROR: stock $SYSROOT/include/lean/config.h lacks LEAN_MIMALLOC (refusing ABI mismatch)" >&2
    exit 2
fi
has_gmp=0
if [[ -f "$SYSROOT/lib/libgmp.a" || -f "$SYSROOT/lib/lean/libgmp.a" ]]; then
    has_gmp=1
elif [[ -f "$SYSROOT/lib/lean/libleanshared.so" ]] && command -v nm >/dev/null 2>&1; then
    shared_syms="$(nm -D "$SYSROOT/lib/lean/libleanshared.so" 2>/dev/null || true)"
    if grep -q '__gmpz_' <<<"$shared_syms"; then
        has_gmp=1
    fi
fi
if [[ "$has_gmp" -ne 1 ]]; then
    echo "ERROR: could not verify GMP in stock sysroot $SYSROOT (refusing silent USE_GMP=OFF ABI corruption)" >&2
    exit 2
fi
log "Verified release ABI requirements: USE_GMP=ON USE_MIMALLOC=ON MULTI_THREAD=ON DESC=rc1 (MODE=$MODE TIER=$TIER JOBS=$JOBS DYNLIB_SO=${DYNLIB_SO:-none})"

# ---------------------------------------------------------------------------
# Gate 0: Hardware Zen 5 SSE2 + scalar ASan/UBSan + real <lean/mimalloc.h> check.
# ---------------------------------------------------------------------------
run_gate0() {
    if [[ "$SKIP_GATE0" -eq 1 ]]; then
        log "Skipping Gate 0 (--skip-gate0)"
        return 0
    fi
    local test_cxx="${CLANGXX19:-$(find_tool clang++ g++ || true)}"
    if [[ -z "$test_cxx" ]]; then
        echo "ERROR: no C++ compiler found for Gate 0 test" >&2
        exit 2
    fi
    local march_flag="-march=znver5"
    if ! "$test_cxx" "$march_flag" -x c++ -fsyntax-only /dev/null 2>/dev/null; then
        march_flag="-march=native"
    fi

    log "Gate 0A: running flat_hash.h ASan+UBSan tests (SSE2 + scalar) with $test_cxx $march_flag"
    "$test_cxx" -std=c++17 -O2 -g "$march_flag" -Wall -Wextra -Werror \
        -fsanitize=address,undefined -fno-sanitize-recover=all \
        "$SCRIPT_DIR/test_flat_hash.cpp" -o "$BUILD_ROOT/test_flat_hash_sse2"
    ASAN_OPTIONS=detect_leaks=1:abort_on_error=1 "$BUILD_ROOT/test_flat_hash_sse2"

    "$test_cxx" -std=c++17 -O2 -g "$march_flag" -Wall -Wextra -Werror \
        -DLEAN_FLAT_HASH_FORCE_SCALAR \
        -fsanitize=address,undefined -fno-sanitize-recover=all \
        "$SCRIPT_DIR/test_flat_hash.cpp" -o "$BUILD_ROOT/test_flat_hash_scalar"
    ASAN_OPTIONS=detect_leaks=1:abort_on_error=1 "$BUILD_ROOT/test_flat_hash_scalar"

    log "Gate 0B: compile check against installed Lean headers (<lean/config.h>, <lean/mimalloc.h>)"
    "$test_cxx" -std=c++20 -O2 "$march_flag" -Wall -Wextra -Werror \
        -I"$SYSROOT/include" -I"$SCRIPT_DIR" \
        -x c++ -c -o "$BUILD_ROOT/test_lean_hdr.o" - <<'CPP'
#include <lean/config.h>
#include "flat_hash.h"
#include <utility>
size_t step12_lean_hdr_probe(void * p, unsigned u) {
    lean::flat_hash_map<std::pair<void *, unsigned>, unsigned, lean::ptr_u32_hash> m;
    m.emplace(std::make_pair(p, u), u + 1u);
    auto it = m.find(std::make_pair(p, u));
    return it == m.end() ? 0u : it->second;
}
CPP

    log "Gate 0C: Zen 5 microbenchmark"
    "$test_cxx" -std=c++17 -O3 "$march_flag" -Wall -Wextra -Werror \
        "$SCRIPT_DIR/test_flat_hash.cpp" -o "$BUILD_ROOT/test_flat_hash_bench"
    "$BUILD_ROOT/test_flat_hash_bench" --bench
    rm -f "$BUILD_ROOT/test_flat_hash_sse2" "$BUILD_ROOT/test_flat_hash_scalar" \
          "$BUILD_ROOT/test_flat_hash_bench" "$BUILD_ROOT/test_lean_hdr.o"

    if [[ "$WITH_FAST_RC" -eq 1 ]]; then
        if [[ ! -f "$FAST_RC_DIR/test_fast_rc.cpp" || ! -f "$FAST_RC_DIR/apply_fast_rc_to_lean.py" ]]; then
            echo "ERROR: --with-fast-rc requested but $FAST_RC_DIR is incomplete" >&2
            exit 2
        fi
        log "Gate 0D (--with-fast-rc): running Step 12b test_fast_rc.cpp ASan+UBSan (LEAN_MIMALLOC + !LEAN_MIMALLOC guard)"
        "$test_cxx" -std=c++17 -O2 -g "$march_flag" -Wall -Wextra -Werror \
            -fsanitize=address,undefined -fno-sanitize-recover=all -pthread \
            "$FAST_RC_DIR/test_fast_rc.cpp" -o "$BUILD_ROOT/test_fast_rc_san"
        ASAN_OPTIONS=detect_leaks=1:abort_on_error=1 "$BUILD_ROOT/test_fast_rc_san"
        "$test_cxx" -std=c++17 -O2 -g "$march_flag" -Wall -Wextra -Werror \
            -DLEAN_FAST_RC_TEST_NO_MIMALLOC \
            -fsanitize=address,undefined -fno-sanitize-recover=all -pthread \
            "$FAST_RC_DIR/test_fast_rc.cpp" -o "$BUILD_ROOT/test_fast_rc_nomi_san"
        ASAN_OPTIONS=detect_leaks=1:abort_on_error=1 "$BUILD_ROOT/test_fast_rc_nomi_san"
        rm -f "$BUILD_ROOT/test_fast_rc_san" "$BUILD_ROOT/test_fast_rc_nomi_san"
    fi
}

# ---------------------------------------------------------------------------
# Step 1: Fresh per-run Lean v4.34.0-rc1 git checkout (never mutates --lean-src).
# ---------------------------------------------------------------------------
prepare_lean_source() {
    SRC_DIR="$BUILD_ROOT/lean4"
    rm -rf "$SRC_DIR"
    if [[ -n "$LEAN_SRC_OVERRIDE" ]]; then
        log "Cloning fresh per-run copy from --lean-src $LEAN_SRC_OVERRIDE -> $SRC_DIR"
        git clone --local --no-hardlinks "$LEAN_SRC_OVERRIDE" "$SRC_DIR"
        git -C "$SRC_DIR" checkout --detach "$EXPECTED_GITHASH"
    else
        log "Cloning leanprover/lean4 at exact tag $LEAN_TAG -> $SRC_DIR"
        git clone --depth 1 --branch "$LEAN_TAG" https://github.com/leanprover/lean4.git "$SRC_DIR"
    fi

    local head_hash
    head_hash="$(git -C "$SRC_DIR" rev-parse HEAD)"
    if [[ "$head_hash" != "$EXPECTED_GITHASH" ]]; then
        echo "ERROR: $SRC_DIR HEAD ($head_hash) != expected $EXPECTED_GITHASH ($LEAN_TAG)" >&2
        exit 2
    fi
    log "Verified exact git HEAD=$head_hash"

    python3 "$SCRIPT_DIR/apply_flathash_to_lean.py" \
        "$SRC_DIR" \
        --tier "$TIER" \
        --emit-patch "$BUILD_ROOT/applied_flathash.patch"
    python3 "$SCRIPT_DIR/apply_flathash_to_lean.py" \
        "$SRC_DIR" \
        --tier "$TIER" \
        --check
    log "Manifest patch verified & saved -> $BUILD_ROOT/applied_flathash.patch"

    if [[ "$WITH_FAST_RC" -eq 1 ]]; then
        python3 "$FAST_RC_DIR/apply_fast_rc_to_lean.py" \
            "$SRC_DIR" \
            --emit-patch "$BUILD_ROOT/applied_fast_rc.patch"
        python3 "$FAST_RC_DIR/apply_fast_rc_to_lean.py" \
            "$SRC_DIR" \
            --check
        log "Step 12b (--with-fast-rc) patch verified & saved -> $BUILD_ROOT/applied_fast_rc.patch"
    fi
}

# ---------------------------------------------------------------------------
# Helper: strictly verify generated stage1 config.h, version.h, and LEAN_USE_GMP flags.
# ---------------------------------------------------------------------------
verify_stage1_abi_artifacts() {
    local s1_dir="$1"
    local gen_inc="$s1_dir/include"
    if [[ ! -f "$gen_inc/lean/config.h" ]]; then
        echo "ERROR: missing generated $gen_inc/lean/config.h" >&2
        exit 3
    fi
    if [[ ! -f "$gen_inc/lean/version.h" ]]; then
        echo "ERROR: missing generated $gen_inc/lean/version.h" >&2
        exit 3
    fi
    if ! grep -qE '^#define[[:space:]]+LEAN_MIMALLOC\b' "$gen_inc/lean/config.h"; then
        echo "ERROR: generated config.h missing LEAN_MIMALLOC!" >&2
        exit 3
    fi

    local built_desc stock_desc
    built_desc="$(grep -E 'LEAN_VERSION_STRING|LEAN_SPECIAL_VERSION_DESC' "$gen_inc/lean/version.h" || true)"
    stock_desc="$(grep -E 'LEAN_VERSION_STRING|LEAN_SPECIAL_VERSION_DESC' "$SYSROOT/include/lean/version.h" || true)"
    if [[ "$built_desc" != "$stock_desc" ]]; then
        echo "ERROR: version.h mismatch! stock=[$stock_desc] built=[$built_desc]" >&2
        exit 3
    fi

    if [[ ! -f "$s1_dir/CMakeCache.txt" ]]; then
        echo "ERROR: missing $s1_dir/CMakeCache.txt for ABI audit" >&2
        exit 3
    fi
    if ! grep -qE '^USE_GMP:BOOL=ON$' "$s1_dir/CMakeCache.txt"; then
        echo "ERROR: stage1 CMakeCache.txt does not have USE_GMP:BOOL=ON!" >&2
        exit 3
    fi
    if ! grep -qE '^USE_MIMALLOC:BOOL=ON$' "$s1_dir/CMakeCache.txt"; then
        echo "ERROR: stage1 CMakeCache.txt does not have USE_MIMALLOC:BOOL=ON!" >&2
        exit 3
    fi
    # Verify LEAN_USE_GMP actually landed in generated C++ compile flags (handles `-DLEAN_USE_GMP` and `-D LEAN_USE_GMP`).
    local gmp_flag_hits
    gmp_flag_hits="$(grep -rlE --include='flags.make' -- '-D[[:space:]]*LEAN_USE_GMP\b' "$s1_dir" 2>/dev/null | wc -l | tr -d ' ')"
    if [[ "$gmp_flag_hits" -lt 1 ]]; then
        echo "ERROR: -DLEAN_USE_GMP not found in any stage1 flags.make!" >&2
        exit 3
    fi
    log "Verified stage1 ABI artifacts: config.h, version.h (rc1), USE_GMP=ON (-DLEAN_USE_GMP in $gmp_flag_hits flags.make), USE_MIMALLOC=ON"
}

# ---------------------------------------------------------------------------
# Helper: strict ELF, symbol, --capabilities/--load-dynlib, --ndjson, and
# airtight bounded FD-3 cancel (cancelled==true, dirty==false) + recovery gate.
# ---------------------------------------------------------------------------
verify_repl_binary() {
    local bin="$1"
    local expect_relocs="$2" # 1 for raw binary, 0 after BOLT
    if [[ ! -x "$bin" ]]; then
        echo "ERROR: repl binary missing or not executable: $bin" >&2
        exit 2
    fi

    local audit_dir="$BUILD_ROOT/audit"
    mkdir -p "$audit_dir"
    nm -C "$bin" >"$audit_dir/nm.txt" 2>/dev/null || true

    local fh_count old_rec
    fh_count="$(grep -c 'lean::flat_hash_detail::flat_hash_table' "$audit_dir/nm.txt" || true)"
    old_rec="$(grep -cE 'replace_rec_fn::key_hasher.*__hash_table|__hash_table.*replace_rec_fn::key_hasher' "$audit_dir/nm.txt" || true)"
    log "Symbol audit ($bin): flat_hash_table=$fh_count legacy_replace_rec_ht=$old_rec"
    if [[ "$fh_count" -lt 4 ]]; then
        echo "ERROR: expected >=4 flat_hash_table symbols in $bin (found $fh_count)" >&2
        exit 3
    fi
    if [[ "$old_rec" -ne 0 ]]; then
        echo "ERROR: legacy replace_rec_fn __hash_table symbols still present ($old_rec) in $bin!" >&2
        exit 3
    fi
    if [[ "$WITH_FAST_RC" -eq 1 ]]; then
        local frc_count
        frc_count="$(grep -c 'lean_dec_ref_cold_stock' "$audit_dir/nm.txt" || true)"
        log "Symbol audit ($bin): fast-rc lean_dec_ref_cold_stock symbols = $frc_count"
        if [[ "$frc_count" -lt 1 ]]; then
            echo "ERROR: --with-fast-rc enabled but lean_dec_ref_cold_stock missing from $bin!" >&2
            exit 3
        fi
    fi

    # Capture complete readelf outputs first (zero SIGPIPE under pipefail).
    readelf -lW "$bin" >"$audit_dir/phdrs.txt"
    readelf -SW "$bin" >"$audit_dir/shdrs.txt"
    readelf -dW "$bin" >"$audit_dir/dyn.txt" 2>/dev/null || true

    # Verify EVERY executable PT_LOAD segment is 2 MiB aligned.
    local bad_aligns exec_loads
    exec_loads="$(awk '$1=="LOAD" && $0 ~ /R E|RWE/ {print $NF}' "$audit_dir/phdrs.txt")"
    if [[ -z "$exec_loads" ]]; then
        echo "ERROR: no executable PT_LOAD segment found in $bin" >&2
        exit 3
    fi
    bad_aligns="$(awk '$1=="LOAD" && $0 ~ /R E|RWE/ && $NF != "0x200000" {print $NF}' "$audit_dir/phdrs.txt")"
    if [[ -n "$bad_aligns" ]]; then
        echo "ERROR: executable PT_LOAD align != 0x200000 in $bin (found: $bad_aligns)" >&2
        exit 3
    fi
    if [[ "$expect_relocs" -eq 1 ]] && ! grep -q '\.rela\.text' "$audit_dir/shdrs.txt"; then
        echo "ERROR: raw binary $bin missing .rela.text (--emit-relocs missing)" >&2
        exit 3
    fi
    # Ensure static repl does not dynamically depend on stock libleanshared.so.
    if grep -q 'libleanshared\.so' "$audit_dir/dyn.txt"; then
        echo "ERROR: $bin unexpectedly links dynamic libleanshared.so (mixed-ABI risk)" >&2
        exit 3
    fi
    log "ELF audit ($bin): all exec PT_LOAD align=0x200000, no libleanshared.so dep"

    # Airtight live --capabilities + --load-dynlib + --ndjson + C++ kernel rejection unwind + bounded FD-3 cancel + recovery.
    python3 -I - "$bin" "$EXPECTED_GITHASH" "$MATHLIB_DIR" "${DYNLIB_SO:-}" <<'PY'
import json, os, select, subprocess, sys, time

def check(cond, msg):
    if not cond:
        raise RuntimeError(str(msg))

bin_path, expected_hash, mathlib_dir, so_path = sys.argv[1:5]
check(os.path.isdir(mathlib_dir), f"valid mathlib_dir required: {mathlib_dir}")

caps_cmd = [bin_path, "--capabilities"]
if so_path:
    caps_cmd += ["--load-dynlib", so_path]
caps = json.loads(subprocess.check_output(caps_cmd, cwd=mathlib_dir, text=True, timeout=30))
check(caps.get("lean_githash") == expected_hash, f"githash mismatch: {caps}")
for req in ("repl_capabilities", "ndjson", "ephemeral", "cancel_fd", "load_dynlib"):
    check(caps.get(req) is True, f"missing capability {req}: {caps}")
if so_path:
    loaded = [os.path.realpath(p) for p in (caps.get("loaded_dynlibs") or [])]
    failed = caps.get("failed_dynlibs") or []
    check(not failed, f"failed_dynlibs non-empty (check -rdynamic): {caps}")
    check(os.path.realpath(so_path) in loaded, f"{so_path} not in loaded_dynlibs: {caps}")

raw = subprocess.check_output(["lake", "env", "env", "-0"], cwd=mathlib_dir)
env = {}
for item in raw.split(b"\0"):
    if b"=" in item:
        k, v = item.split(b"=", 1)
        env[k.decode("utf-8", "surrogateescape")] = v.decode("utf-8", "surrogateescape")
env["LEAN_NUM_THREADS"] = "1"

c_r, c_w = os.pipe()
os.set_inheritable(c_r, True)
env["LEAN_REPL_CANCEL_FD"] = str(c_r)

cmd = [bin_path, "--ndjson", "--leak-env"]
if so_path:
    cmd += ["--load-dynlib", so_path]

proc = subprocess.Popen(
    cmd, cwd=mathlib_dir, env=env, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
    bufsize=0, pass_fds=(c_r,),
)
os.close(c_r)
buf = bytearray()

def send(obj):
    proc.stdin.write((json.dumps(obj) + "\n").encode("utf-8"))
    proc.stdin.flush()

def recv(timeout_s: float):
    deadline = time.monotonic() + timeout_s
    fd = proc.stdout.fileno()
    while True:
        nl = buf.find(b"\n")
        if nl != -1:
            line = bytes(buf[:nl])
            del buf[: nl + 1]
            return json.loads(line.decode("utf-8"))
        rem = deadline - time.monotonic()
        if rem <= 0:
            raise TimeoutError(f"Timed out after {timeout_s}s waiting for REPL reply")
        rlist, _, _ = select.select([fd], [], [], rem)
        if not rlist:
            raise TimeoutError(f"Timed out after {timeout_s}s waiting for REPL reply")
        chunk = os.read(fd, 65536)
        if not chunk:
            raise EOFError("Unexpected EOF from candidate REPL")
        buf.extend(chunk)

try:
    # 1. Import Mathlib
    send({"cmd": "import Mathlib", "rid": "hdr"})
    r0 = recv(180.0)
    check(r0.get("env") == 0 and r0.get("rid") == "hdr" and not r0.get("messages"), r0)

    # 2. Valid theorem (exercises ring + kernel caches)
    send({"cmd": "theorem step12_ok (a b : Nat) : (a + b)^2 = a^2 + 2*a*b + b^2 := by ring", "env": 0, "ephemeral": True, "rid": "ok1"})
    r1 = recv(30.0)
    check(r1.get("env") == 0 and r1.get("rid") == "ok1" and not r1.get("messages") and not r1.get("sorries"), r1)

    # 3. Expected rejection + failure_goals
    send({"cmd": "example : False := by trivial", "env": 0, "ephemeral": True, "infotree": "failure_goals", "rid": "rej1"})
    r2 = recv(30.0)
    check(r2.get("rid") == "rej1" and any(m.get("severity") == "error" for m in (r2.get("messages") or [])), r2)
    check(isinstance(r2.get("infotree"), list) and len(r2["infotree"]) >= 1, r2)

    # 3b. Live C++ kernel rejection unwind test (assign_raw_ill_typed -> `(kernel) declaration type mismatch`)
    #     Exercises C++ `throw lean::kernel_exception` across BOLT `-split-eh` `.eh_frame` tables!
    kthrow_mvar_cmd = (
        "local elab \"step12_assign_raw_ill_typed\" : tactic => do\n"
        "  let g ← Lean.Elab.Tactic.getMainGoal\n"
        "  g.assign (Lean.mkConst ``True.intro)\n"
        "  Lean.Elab.Tactic.replaceMainGoal []\n"
        "theorem step12_kthrow_mvar : False := by step12_assign_raw_ill_typed\n"
    )
    send({"cmd": kthrow_mvar_cmd, "env": 0, "ephemeral": True, "rid": "kthrow1"})
    rk1 = recv(30.0)
    rk1_msgs = rk1.get("messages") or []
    check(
        rk1.get("rid") == "kthrow1"
        and any(
            m.get("severity") == "error"
            and "(kernel)" in (m.get("data") or "")
            and "declaration type mismatch" in (m.get("data") or "")
            for m in rk1_msgs
        ),
        f"assign_raw_ill_typed did NOT trigger `(kernel) declaration type mismatch`: {rk1}",
    )

    # 3c. Direct `addDecl` C++ kernel throw across BOLT `-split-eh`
    kthrow_decl_cmd = (
        "open Lean Elab Command in\n"
        "run_cmd liftCoreM (addDecl (.thmDecl { name := `step12_kthrow_decl, levelParams := [], "
        "type := mkConst ``False, value := mkConst ``True.intro }))\n"
    )
    send({"cmd": kthrow_decl_cmd, "env": 0, "ephemeral": True, "rid": "kthrow2"})
    rk2 = recv(30.0)
    rk2_msgs = rk2.get("messages") or []
    check(
        rk2.get("rid") == "kthrow2"
        and any(m.get("severity") == "error" and "(kernel)" in (m.get("data") or "") for m in rk2_msgs),
        f"direct addDecl did NOT trigger `(kernel)` error: {rk2}",
    )

    # 3d. Immediate post-kernel-exception recovery (verifies clean C++ stack unwind without SIGABRT/corruption)
    send({"cmd": "theorem step12_post_kthrow_ok (a b : Nat) : (a + b) * (a + b) = a*a + 2*a*b + b*b := by ring", "env": 0, "ephemeral": True, "rid": "krec1"})
    rkrec = recv(30.0)
    check(rkrec.get("env") == 0 and rkrec.get("rid") == "krec1" and not rkrec.get("messages") and not rkrec.get("sorries"), rkrec)

    # 4. In-flight cooperative FD-3 cancel: MUST return cancelled==true and dirty==false!
    slow_cmd = (
        "set_option maxHeartbeats 100000000 in\n"
        "theorem step12_slow : True := by\n"
        "  repeat' (have _ : 1 + 1 = 2 := rfl)\n"
    )
    send({"cmd": slow_cmd, "env": 0, "ephemeral": True, "rid": "can1"})
    time.sleep(0.08)
    os.write(c_w, (json.dumps({"op": "cancel", "rid": "can1"}) + "\n").encode("utf-8"))
    rcan = recv(15.0)
    check(rcan.get("rid") == "can1", f"unexpected rid on cancel: {rcan}")
    check(rcan.get("cancelled") is True, f"cancel gate did NOT observe cancelled=true (proof finished/errored instead): {rcan}")
    check(not rcan.get("dirty"), f"cancel gate left worker dirty=true: {rcan}")

    # 5. Same-worker recovery after cooperative cancellation (verifies post-BOLT unwind integrity!)
    send({"cmd": "theorem step12_recover : (2 : Nat) + 2 = 4 := by omega", "env": 0, "ephemeral": True, "rid": "rec1"})
    rrec = recv(30.0)
    check(rrec.get("env") == 0 and rrec.get("rid") == "rec1" and not rrec.get("messages") and not rrec.get("sorries"), rrec)

    # 6. Ephemeral env leak check
    send({"stats": True, "rid": "st1"})
    rst = recv(10.0)
    check(rst.get("rid") == "st1" and rst.get("cmdStatesSize") == 1, rst)
finally:
    try:
        proc.stdin.close()
    except OSError:
        pass
    try:
        os.close(c_w)
    except OSError:
        pass

rc = proc.wait(timeout=30)
err = proc.stderr.read().decode("utf-8", "replace")
check(rc == 0, f"candidate REPL exited non-zero (rc={rc}): {err[:500]}")
check("warning: cancel fd" not in err and "warning: could not load" not in err, err)
print(f"CANDIDATE LIVE VERIFY PASSED (caps+dynlib+proof+rej+kernel-throw-unwind+FD3-cancel+recovery+rc=0): {bin_path}")
PY
}

# ---------------------------------------------------------------------------
# Helper: production-matched clean-exit BOLT/PGO training (--ndjson --leak-env).
# Validates EVERY training reply has ZERO error messages (never profiles errors!).
# ---------------------------------------------------------------------------
run_bolt_training_driver() {
    local inst_bin="$1"
    if [[ -n "$TRAIN_SCRIPT" ]]; then
        LEAN_SERVER_COOP_CANCEL=0 bash -c "$TRAIN_SCRIPT \"\$1\"" _ "$inst_bin"
        return 0
    fi
    python3 - "$inst_bin" "$MATHLIB_DIR" "${DYNLIB_SO:-}" "${BODIES_JSON:-}" <<'PY'
import json, os, subprocess, sys, time

inst_bin, mathlib_dir, so_path, bodies_path = sys.argv[1:5]
assert os.path.isdir(mathlib_dir), f"valid mathlib_dir required for training: {mathlib_dir}"

raw = subprocess.check_output(["lake", "env", "env", "-0"], cwd=mathlib_dir)
env = {}
for item in raw.split(b"\0"):
    if b"=" in item:
        k, v = item.split(b"=", 1)
        env[k.decode("utf-8", "surrogateescape")] = v.decode("utf-8", "surrogateescape")
# NO cancel_fd during training so REPL exits cleanly on EOF and flushes .fdata / .profraw.
env.pop("LEAN_REPL_CANCEL_FD", None)
env["LEAN_SERVER_COOP_CANCEL"] = "0"
env["LEAN_NUM_THREADS"] = "1"
env["MIMALLOC_ALLOW_THP"] = "1"
env["MIMALLOC_ALLOW_LARGE_OS_PAGES"] = "1"
env["MIMALLOC_EAGER_COMMIT"] = "1"
env["MIMALLOC_ARENA_EAGER_COMMIT"] = "1"
env["MIMALLOC_PURGE_DELAY"] = "-1"
env["MIMALLOC_PURGE_DECOMMITS"] = "0"

cmd = [inst_bin, "--ndjson", "--leak-env"]
if so_path:
    cmd += ["--load-dynlib", so_path]

t0 = time.perf_counter()
proc = subprocess.Popen(
    cmd, cwd=mathlib_dir, env=env, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
    text=True, bufsize=1,
)
def exch(obj):
    proc.stdin.write(json.dumps(obj) + "\n")
    proc.stdin.flush()
    line = proc.stdout.readline()
    assert line, "EOF during training"
    return json.loads(line)

r0 = exch({"cmd": "import Mathlib", "rid": "hdr"})
assert r0.get("env") == 0 and not any(m.get("severity") == "error" for m in (r0.get("messages") or [])), r0

if bodies_path and os.path.isfile(bodies_path):
    data = json.load(open(bodies_path, encoding="utf-8"))
    items = (data["tier_a"] + data["tier_b"]) if isinstance(data, dict) else data
    bodies = [it["body"] for it in items]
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
    r = exch({"cmd": body, "env": 0, "ephemeral": True, "rid": f"tr-{idx}"})
    errs = [m for m in (r.get("messages") or []) if m.get("severity") == "error"]
    assert r.get("env") == 0 and r.get("rid") == f"tr-{idx}" and not errs and "message" not in r, (
        f"training proof rejected at idx={idx}: {r}"
    )

rfg = exch({"cmd": "example : False := by trivial", "env": 0, "ephemeral": True, "infotree": "failure_goals", "rid": "fg"})
assert isinstance(rfg.get("infotree"), list) and len(rfg["infotree"]) >= 1, rfg

proc.stdin.close()
rc = proc.wait(timeout=300)
err = proc.stderr.read()
assert rc == 0, f"training rc={rc}, stderr={err[:500]}"
print(f"Clean-exit training completed ({len(bodies)} verified proofs + failure_goals) in {time.perf_counter()-t0:.2f}s (rc=0)")
PY
}

# ---------------------------------------------------------------------------
# Helper: run BOLT into $BUILD_ROOT/bolt/repl.bolt (staged candidate only).
# ---------------------------------------------------------------------------
run_bolt_into_candidate() {
    local raw_bin="$1"
    local cand_bin="$2"

    local bolt_dir="$BUILD_ROOT/bolt"
    rm -rf "$bolt_dir"
    mkdir -p "$bolt_dir"

    log "BOLT Step 1: instrumenting $raw_bin via $LLVM_BOLT"
    "$LLVM_BOLT" "$raw_bin" \
        -o "$bolt_dir/repl.inst" \
        -instrument \
        --instrumentation-file="$bolt_dir/repl.fdata" \
        --instrumentation-file-append-pid \
        >"$LOG_DIR/bolt_instrument.log" 2>&1

    log "BOLT Step 2: clean-exit production-matched training"
    run_bolt_training_driver "$bolt_dir/repl.inst"

    shopt -s nullglob
    local fdata_files=("$bolt_dir"/repl.fdata*)
    shopt -u nullglob
    if [[ "${#fdata_files[@]}" -eq 0 ]]; then
        echo "ERROR: BOLT training produced 0 .fdata files in $bolt_dir" >&2
        exit 3
    fi

    local merged_fdata="$bolt_dir/merged.fdata"
    if [[ "${#fdata_files[@]}" -eq 1 ]]; then
        cp "${fdata_files[0]}" "$merged_fdata"
    elif [[ -n "$MERGE_FDATA" ]]; then
        "$MERGE_FDATA" "${fdata_files[@]}" -o "$merged_fdata" >"$LOG_DIR/bolt_merge.log" 2>&1
    else
        cat "${fdata_files[@]}" >"$merged_fdata"
    fi
    test -s "$merged_fdata"

    log "BOLT Step 3: optimizing layout -> $cand_bin"
    "$LLVM_BOLT" "$raw_bin" \
        -o "$cand_bin" \
        -data="$merged_fdata" \
        -reorder-blocks=ext-tsp \
        -reorder-functions=cdsort \
        -split-functions \
        -split-all-cold \
        -split-eh \
        -icf=0 \
        -use-gnu-stack \
        -dyno-stats \
        >"$LOG_DIR/bolt_opt.log" 2>&1
    tail -n 25 "$LOG_DIR/bolt_opt.log"
    chmod 0755 "$cand_bin"
}

# ---------------------------------------------------------------------------
# Helper: stage verified candidate under $BUILD_ROOT/candidates/ (+ .sha256).
# Only publishes to --out-bin if BOTH --verify-report and --diff-report were passed.
# ---------------------------------------------------------------------------
finalize_candidate() {
    local verified_bin="$1"
    local suffix="$2" # "bolt" or "raw"
    local staged="$CAND_DIR/repl.step12.${suffix}"
    cp -f "$verified_bin" "$staged"
    chmod 0755 "$staged"
    local sha
    sha="$(sha256_file "$staged")"
    printf '%s  %s\n' "$sha" "$(basename "$staged")" >"${staged}.sha256"
    if [[ -f "${verified_bin}.src_b2b" ]]; then
        cp -f "${verified_bin}.src_b2b" "${staged}.src_b2b"
    elif [[ -f "$BUILD_ROOT/repl.link_src_b2b" ]]; then
        cp -f "$BUILD_ROOT/repl.link_src_b2b" "${staged}.src_b2b"
    fi

    log "STAGED verified candidate -> $staged (sha256=$sha)"
    log "Candidate NOT published to production yet (awaiting attested 72/72 verify + 72/72 cold diff)."
    log "Next: run verify_suite.py & differential_conformance.py against an isolated server using $staged,"
    log "record candidate_sha256=$sha in both reports, then publish atomically with:"
    log "  $0 --publish-from $staged --attest-sha256 $sha --repl-dir $REPL_DIR --verify-report <v.json> --diff-report <d.json> --out-bin /opt/leanhuge/repl"
}

# ---------------------------------------------------------------------------
# Helper: relink isolated REPL copy using Lake's native bundled-Clang path
# (NO LEAN_CC override when sysroot/bin/clang exists, preserving all internal
# release flags and @...rsp response files!). Edits ONLY the [[lean_exe]]
# stanza with name = "repl", deletes .lake/build/bin/repl*, and verifies BOTH
# rebuilt libleancpp.a and libleanrt.a appear in the freshly generated link map!
# ---------------------------------------------------------------------------
relink_repl_with_sysroot() {
    local target_sysroot="$1"
    local out_raw_bin="$2"
    local fallback_cc="${3:-}"

    log "Relinking isolated copy of $REPL_DIR using sysroot $target_sysroot"
    local link_work="$BUILD_ROOT/repl_link"
    rm -rf "$link_work"
    mkdir -p "$link_work"
    cp -a "$REPL_DIR" "$link_work/repl"
    rm -f "$link_work/repl/.lake/build/bin/repl" "$link_work/repl/.lake/build/bin/repl.trace"

    local link_map="$link_work/step12.map"
    # Scope TOML edit strictly to the [[lean_exe]] stanza with name = "repl".
    python3 - "$link_work/repl/lakefile.toml" "$link_map" <<'PY'
import re, sys
from pathlib import Path

p = Path(sys.argv[1])
link_map = sys.argv[2]
assert p.is_file(), f"Expected lakefile.toml at {p}"
lines = p.read_text(encoding="utf-8").splitlines(keepends=True)

# Partition into sections headed by [...] or [[...]].
sections = []
cur_hdr = ""
cur_body = []
for ln in lines:
    if re.match(r"^\s*\[", ln):
        sections.append((cur_hdr, cur_body))
        cur_hdr = ln
        cur_body = []
    else:
        cur_body.append(ln)
sections.append((cur_hdr, cur_body))

req_flags = ["-Wl,--emit-relocs", "-Wl,-z,max-page-size=0x200000", f"-Wl,-Map={link_map}"]
patched = False
for idx, (hdr, body) in enumerate(sections):
    if hdr.strip() != "[[lean_exe]]":
        continue
    body_txt = "".join(body)
    if not re.search(r'^\s*name\s*=\s*"repl"\s*$', body_txt, flags=re.M):
        continue
    assert re.search(r'^\s*supportInterpreter\s*=\s*true\s*$', body_txt, flags=re.M), (
        f"supportInterpreter = true missing in [[lean_exe]] repl stanza of {p}"
    )
    # Remove any prior -Wl,-Map=... and merge req_flags cleanly with existing moreLinkArgs.
    m = re.search(r'^(\s*moreLinkArgs\s*=\s*\[)(.*?)(\]\s*)$', body_txt, flags=re.M | re.S)
    if m:
        existing = re.findall(r'"([^"]*)"', m.group(2))
        merged = [a for a in existing if not a.startswith("-Wl,-Map=")]
        for f in req_flags:
            if f not in merged:
                merged.append(f)
        rendered = ", ".join(f'"{a}"' for a in merged)
        new_body_txt = body_txt[: m.start()] + f'moreLinkArgs = [{rendered}]\n' + body_txt[m.end() :]
    else:
        rendered = ", ".join(f'"{a}"' for a in req_flags)
        new_body_txt = re.sub(
            r'^(\s*supportInterpreter\s*=\s*true\s*\n)',
            rf'\1moreLinkArgs = [{rendered}]\n',
            body_txt,
            count=1,
            flags=re.M,
        )
    sections[idx] = (hdr, [new_body_txt])
    patched = True
    break

assert patched, f'Could not find [[lean_exe]] stanza with name = "repl" in {p}'
p.write_text("".join(h + "".join(b) for h, b in sections), encoding="utf-8")
PY

    local lib_dir="$target_sysroot/lib/lean"
    local lake_env=(
        "LEAN_SYSROOT=$target_sysroot"
        "LAKE_OVERRIDE_LEAN=true"
        "PATH=$target_sysroot/bin:$PATH"
    )
    # Only pass LEAN_CC if target_sysroot did NOT bundle bin/clang (e.g. dev full-stage1 build).
    if [[ ! -x "$target_sysroot/bin/clang" && -n "$fallback_cc" ]]; then
        lake_env+=("LEAN_CC=$fallback_cc")
    fi

    (
        cd "$link_work/repl"
        env "${lake_env[@]}" lake build repl -v >"$LOG_DIR/repl_relink.log" 2>&1
    )

    if [[ ! -s "$link_map" ]]; then
        echo "ERROR: link map $link_map was not created — Lake may have skipped relink!" >&2
        tail -n 30 "$LOG_DIR/repl_relink.log" >&2
        exit 3
    fi
    if ! grep -Fq "$lib_dir/libleancpp.a" "$link_map"; then
        echo "ERROR: link map does not reference rebuilt $lib_dir/libleancpp.a!" >&2
        exit 3
    fi
    if ! grep -Fq "$lib_dir/libleanrt.a" "$link_map"; then
        echo "ERROR: link map does not reference rebuilt $lib_dir/libleanrt.a!" >&2
        exit 3
    fi
    log "Link map verified: resolved rebuilt libleancpp.a + libleanrt.a from $lib_dir"

    cp -f "$link_work/repl/.lake/build/bin/repl" "$out_raw_bin"
    chmod 0755 "$out_raw_bin"
    # Record link-time canonical REPL .src_b2b provenance immediately (Opus S12-P1-2).
    if [[ -f "$REPL_DIR/.lake/build/bin/repl" ]]; then
        python3 -I - "$REPL_DIR/.lake/build/bin/repl" "${out_raw_bin}.src_b2b" "$BUILD_ROOT/repl.link_src_b2b" <<'PY'
import hashlib, sys
h = hashlib.blake2b(digest_size=16)
with open(sys.argv[1], "rb") as f:
    while chunk := f.read(1024 * 1024):
        h.update(chunk)
dig = h.hexdigest() + "\n"
for dest in sys.argv[2:]:
    with open(dest, "w", encoding="utf-8") as out:
        out.write(dig)
PY
    fi
    log "Linked raw repl binary -> $out_raw_bin ($(du -h "$out_raw_bin" | awk '{print $1}'))"
}

# ---------------------------------------------------------------------------
# Helper: assemble overlay sysroot requiring ALL 3 exact rebuilt static archives.
# ---------------------------------------------------------------------------
build_overlay_sysroot() {
    local stage_lib_dir="$1"
    local overlay_dir="$2"

    for req in libleanrt.a libleanrt_initial-exec.a libleancpp.a; do
        if [[ ! -f "$stage_lib_dir/$req" ]]; then
            echo "ERROR: missing required rebuilt archive $stage_lib_dir/$req" >&2
            exit 3
        fi
    done

    rm -rf "$overlay_dir"
    mkdir -p "$overlay_dir/lib/lean"
    for item in "$SYSROOT"/*; do
        local base
        base="$(basename "$item")"
        [[ "$base" == "lib" ]] && continue
        ln -s "$item" "$overlay_dir/$base"
    done
    for item in "$SYSROOT/lib"/*; do
        local base
        base="$(basename "$item")"
        [[ "$base" == "lean" ]] && continue
        ln -s "$item" "$overlay_dir/lib/$base"
    done
    for item in "$SYSROOT/lib/lean"/*; do
        local base
        base="$(basename "$item")"
        ln -s "$item" "$overlay_dir/lib/lean/$base"
    done

    for lib in libleanrt.a libleanrt_initial-exec.a libleancpp.a; do
        rm -f "$overlay_dir/lib/lean/$lib"
        cp -f "$stage_lib_dir/$lib" "$overlay_dir/lib/lean/$lib"
        log "Overlay swapped exact $lib <- $stage_lib_dir/$lib"
    done
}

# ---------------------------------------------------------------------------
# MODE 1: fast-cpp (~90s) — ABI-matched C++ rebuild via outer pinned project
# ---------------------------------------------------------------------------
run_fast_cpp_mode() {
    local cc="${HOST_CC:-}"
    local cxx="${HOST_CXX:-}"
    local lld="$SYSROOT/bin/ld.lld"
    local libcxx_inc="$HOST_LIBCXX_INC"
    if [[ -z "$cc" && -z "$cxx" ]]; then
        if [[ -f "$SYSROOT/include/c++/v1/__config" ]]; then
            cc="$SYSROOT/bin/clang"
            cxx="$SYSROOT/bin/clang++"
        elif [[ -n "$CLANG19" && -n "$CLANGXX19" && -f "/usr/lib/llvm-19/include/c++/v1/__config" ]]; then
            cc="$CLANG19"
            cxx="$CLANGXX19"
            [[ -n "$LLD19" ]] && lld="$LLD19"
            libcxx_inc="${libcxx_inc:-/usr/lib/llvm-19/include/c++/v1}"
        else
            cc="$SYSROOT/bin/clang"
            cxx="$SYSROOT/bin/clang++"
        fi
    else
        cc="${cc:-$SYSROOT/bin/clang}"
        cxx="${cxx:-$SYSROOT/bin/clang++}"
    fi
    if [[ ! -x "$cc" ]]; then
        echo "ERROR: C compiler not found at $cc" >&2
        exit 2
    fi
    if [[ ! -x "$cxx" ]]; then
        cxx="$BUILD_ROOT/tools/clang++"
        cat >"$cxx" <<WRAP
#!/usr/bin/env bash
exec "$cc" --driver-mode=g++ "\$@"
WRAP
        chmod 0755 "$cxx"
        log "Created g++ driver wrapper -> $cxx"
    fi
    log "fast-cpp compiler: $("$cxx" --version | head -n 1)"

    # Require genuine matched libc++ headers (_LIBCPP_VERSION present) matching stock libc++.a!
    if [[ -z "$libcxx_inc" ]]; then
        for cand in \
            "$SYSROOT/include/c++/v1" \
            "$(dirname "$cxx")/../include/c++/v1" \
            "$(dirname "$cxx")/../include/x86_64-unknown-linux-gnu/c++/v1" \
            "/usr/lib/llvm-19/include/c++/v1" \
            "/usr/include/c++/v1"; do
            if [[ -f "$cand/__config" ]] && grep -q '_LIBCPP_VERSION' "$cand/__config"; then
                libcxx_inc="$cand"
                break
            fi
        done
    fi
    if [[ -z "$libcxx_inc" || ! -f "$libcxx_inc/__config" ]] || ! grep -q '_LIBCPP_VERSION' "$libcxx_inc/__config"; then
        echo "ERROR: matched libc++ headers (__config with _LIBCPP_VERSION) not found; pass --host-libcxx-inc DIR" >&2
        exit 2
    fi
    log "Verified libc++ headers: $libcxx_inc"

    local march_flag="-march=znver5"
    if ! "$cxx" "$march_flag" -x c++ -fsyntax-only /dev/null 2>/dev/null; then
        march_flag="-march=native"
    fi

    local build_dir="$BUILD_ROOT/fast_cpp_build"
    rm -rf "$build_dir"
    mkdir -p "$build_dir"

    # Disable glibc >=2.38 C23 symbol redirects (__isoc23_strtol/__isoc23_fscanf/__isoc23_strtoull)
    # so compiled C/C++ archives stay 100% ABI-compatible with Lean's bundled glibc 2.27 sysroot.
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
    local cxx_flags="-O3 $march_flag -ffp-contract=off -fno-semantic-interposition -DNDEBUG -include $no_isoc23_hdr -stdlib=libc++ -isystem $libcxx_inc"
    if [[ -d "$SYSROOT/include/x86_64-unknown-linux-gnu/c++/v1" ]]; then
        cxx_flags="$cxx_flags -isystem $SYSROOT/include/x86_64-unknown-linux-gnu/c++/v1"
    fi

    log "Configuring outer Lean 4 CMake (Unix Makefiles, STAGE1_PREV_STAGE=$SYSROOT, GMP=ON, MIMALLOC=ON, MULTI_THREAD=ON, rc1)"
    cmake -S "$SRC_DIR" -B "$build_dir" \
        -G "Unix Makefiles" \
        -DCMAKE_BUILD_TYPE=Release \
        -DCMAKE_C_COMPILER="$cc" \
        -DCMAKE_CXX_COMPILER="$cxx" \
        -DCMAKE_C_FLAGS="-include $no_isoc23_hdr" \
        -DCMAKE_CXX_FLAGS="-include $no_isoc23_hdr" \
        -DCMAKE_C_FLAGS_RELEASE="$c_flags" \
        -DCMAKE_CXX_FLAGS_RELEASE="$cxx_flags" \
        -DLEAN_EXTRA_CXX_FLAGS="$cxx_flags" \
        -DLEAN_EXTRA_LINKER_FLAGS="-fuse-ld=$lld -L$SYSROOT/lib" \
        -DUSE_GMP="$USE_GMP" \
        -DUSE_MIMALLOC="$USE_MIMALLOC" \
        -DMULTI_THREAD="$MULTI_THREAD" \
        -DLEAN_SPECIAL_VERSION_DESC="$LEAN_SPECIAL_VERSION_DESC" \
        -DSTAGE1_PREV_STAGE="$SYSROOT" \
        >"$LOG_DIR/fast_cpp_cmake.log" 2>&1

    local s1_dir="$build_dir/stage1"
    # Always run stage1-configure when stage1/Makefile is absent (CMake creates empty stage1/ dir during outer configure!).
    if [[ ! -f "$s1_dir/Makefile" ]]; then
        log "Running outer stage1-configure to populate mimalloc + stage1/Makefile"
        make -C "$build_dir" -j"$JOBS" stage1-configure >"$LOG_DIR/fast_cpp_s1_cfg.log" 2>&1
    fi
    if [[ ! -f "$s1_dir/Makefile" ]]; then
        echo "ERROR: stage1/Makefile missing after stage1-configure (see $LOG_DIR/fast_cpp_s1_cfg.log)" >&2
        exit 3
    fi

    log "Building stage1 C++ targets (leanrt, leanrt_initial-exec, leancpp) with -j$JOBS"
    make -C "$s1_dir" -j"$JOBS" leanrt leanrt_initial-exec leancpp >"$LOG_DIR/fast_cpp_build.log" 2>&1
    verify_stage1_abi_artifacts "$s1_dir"

    # Collect ALL 3 exact archives from their real stage1 build paths unconditionally.
    local stage_lib_dir="$BUILD_ROOT/stage1_libs"
    rm -rf "$stage_lib_dir"
    mkdir -p "$stage_lib_dir"
    for lib in libleanrt.a libleanrt_initial-exec.a libleancpp.a; do
        if [[ -f "$s1_dir/lib/lean/$lib" ]]; then
            cp -f "$s1_dir/lib/lean/$lib" "$stage_lib_dir/$lib"
        elif [[ -f "$s1_dir/runtime/$lib" ]]; then
            cp -f "$s1_dir/runtime/$lib" "$stage_lib_dir/$lib"
        elif [[ -f "$s1_dir/$lib" ]]; then
            cp -f "$s1_dir/$lib" "$stage_lib_dir/$lib"
        else
            echo "ERROR: expected rebuilt archive $lib not found in $s1_dir/{lib/lean,runtime,.}" >&2
            exit 3
        fi
    done

    local overlay_dir="$BUILD_ROOT/overlay_sysroot"
    build_overlay_sysroot "$stage_lib_dir" "$overlay_dir"

    if [[ -z "$REPL_DIR" ]]; then
        log "SYSROOT BUILT at $overlay_dir (no --repl-dir provided; candidate relink & verification skipped)."
        return 0
    fi

    local raw_bin="$BUILD_ROOT/repl.fast_cpp.raw"
    relink_repl_with_sysroot "$overlay_dir" "$raw_bin"
    verify_repl_binary "$raw_bin" 1

    if [[ "$RUN_BOLT" -eq 1 ]]; then
        local bolt_cand="$BUILD_ROOT/bolt/repl.bolt"
        run_bolt_into_candidate "$raw_bin" "$bolt_cand"
        verify_repl_binary "$bolt_cand" 0
        finalize_candidate "$bolt_cand" "bolt"
    else
        finalize_candidate "$raw_bin" "raw"
    fi
}

# ---------------------------------------------------------------------------
# MODE 2: full-stage1 (~20-30m) — Full Zen 5 ThinLTO + matched clang-19 IR-PGO + BOLT
# ---------------------------------------------------------------------------
run_full_stage1_mode() {
    local cc cxx lld profdata
    if [[ "$RUN_PGO" -eq 1 ]]; then
        if [[ -x "$SYSROOT/bin/llvm-profdata" && -x "$SYSROOT/bin/clang++" ]]; then
            cc="$SYSROOT/bin/clang"
            cxx="$SYSROOT/bin/clang++"
            lld="$SYSROOT/bin/ld.lld"
            profdata="$SYSROOT/bin/llvm-profdata"
        elif [[ -n "$CLANG19" && -n "$CLANGXX19" && -n "$LLD19" && -n "$PROFDATA19" ]]; then
            cc="$CLANG19"
            cxx="$CLANGXX19"
            lld="$LLD19"
            profdata="$PROFDATA19"
        else
            echo "ERROR: matched clang + lld + llvm-profdata required for IR-PGO (or pass --no-pgo)" >&2
            exit 2
        fi
    else
        cc="${CLANG19:-$SYSROOT/bin/clang}"
        cxx="${CLANGXX19:-$SYSROOT/bin/clang++}"
        lld="${LLD19:-$SYSROOT/bin/ld.lld}"
        profdata=""
    fi

    log "full-stage1 toolchain: cc=$cc cxx=$cxx lld=$lld profdata=${profdata:-none}"

    local base_flags="-O3 -march=znver5 -ffp-contract=off -fno-strict-aliasing -fno-semantic-interposition -DNDEBUG"
    local lto_flags="-flto=thin"
    local link_flags="-fuse-ld=$lld -flto=thin -Wl,--emit-relocs -Wl,-z,max-page-size=0x200000"

    local pgo_merged=""
    if [[ "$RUN_PGO" -eq 1 ]]; then
        if [[ -z "$REPL_DIR" ]]; then
            echo "ERROR: --mode full-stage1 with PGO requires --repl-dir and --mathlib-dir for workload training (or pass --no-pgo)" >&2
            exit 2
        fi
        local pgo_build="$BUILD_ROOT/stage1_pgo_gen"
        local pgo_build_prof="$BUILD_ROOT/pgo_build_discard"
        local pgo_train_prof="$BUILD_ROOT/pgo_train_only"
        rm -rf "$pgo_build" "$pgo_build_prof" "$pgo_train_prof"
        mkdir -p "$pgo_build" "$pgo_build_prof" "$pgo_train_prof"

        log "Stage 1A (PGO-gen): configuring full Lean 4 Stage-1 (Unix Makefiles)"
        cmake -S "$SRC_DIR" -B "$pgo_build" \
            -G "Unix Makefiles" \
            -DCMAKE_BUILD_TYPE=Release \
            -DCMAKE_C_COMPILER="$cc" \
            -DCMAKE_CXX_COMPILER="$cxx" \
            -DLEAN_EXTRA_CXX_FLAGS="$base_flags $lto_flags -fprofile-generate=$pgo_build_prof" \
            -DLEANC_EXTRA_CC_FLAGS="$base_flags $lto_flags -fprofile-generate=$pgo_build_prof" \
            -DLEAN_EXTRA_LINKER_FLAGS="$link_flags -fprofile-generate=$pgo_build_prof" \
            -DUSE_GMP="$USE_GMP" \
            -DUSE_MIMALLOC="$USE_MIMALLOC" \
            -DMULTI_THREAD="$MULTI_THREAD" \
            -DLEAN_SPECIAL_VERSION_DESC="$LEAN_SPECIAL_VERSION_DESC" \
            >"$LOG_DIR/stage1_pgo_gen_cmake.log" 2>&1

        log "Stage 1A (PGO-gen): building stage1 with -j$JOBS"
        make -C "$pgo_build" -j"$JOBS" stage1 >"$LOG_DIR/stage1_pgo_gen_build.log" 2>&1
        rm -rf "$pgo_build_prof"

        local gen_sysroot="$pgo_build/stage1"
        verify_stage1_abi_artifacts "$gen_sysroot"
        local gen_githash
        gen_githash="$("$gen_sysroot/bin/lean" --githash)"
        if [[ "$gen_githash" != "$EXPECTED_GITHASH" ]]; then
            echo "ERROR: stage1 lean --githash ($gen_githash) != $EXPECTED_GITHASH" >&2
            exit 3
        fi

        local gen_repl="$BUILD_ROOT/repl.pgo_gen"
        relink_repl_with_sysroot "$gen_sysroot" "$gen_repl" "$cc"

        log "Stage 1A: collecting workload-only IR-PGO profiles in $pgo_train_prof"
        LLVM_PROFILE_FILE="$pgo_train_prof/lean_%p_%m.profraw" \
            run_bolt_training_driver "$gen_repl"

        shopt -s nullglob
        local profraws=("$pgo_train_prof"/*.profraw)
        shopt -u nullglob
        if [[ "${#profraws[@]}" -eq 0 ]]; then
            echo "ERROR: PGO workload training produced 0 .profraw files in $pgo_train_prof" >&2
            exit 3
        fi
        pgo_merged="$BUILD_ROOT/lean_merged.profdata"
        "$profdata" merge -output="$pgo_merged" "${profraws[@]}"
        "$profdata" show --topn=20 "$pgo_merged" >"$LOG_DIR/pgo_topn.txt"
        if ! grep -qE 'lean|l_Lean_' "$LOG_DIR/pgo_topn.txt"; then
            echo "ERROR: merged PGO profile does not show expected Lean hot functions (see $LOG_DIR/pgo_topn.txt)" >&2
            exit 3
        fi
        log "Merged ${#profraws[@]} workload .profraw files -> $pgo_merged ($(du -h "$pgo_merged" | awk '{print $1}'))"
    fi

    local final_build="$BUILD_ROOT/stage1_final"
    rm -rf "$final_build"
    mkdir -p "$final_build"

    local extra_cc="$base_flags $lto_flags"
    local extra_ld="$link_flags"
    if [[ -n "$pgo_merged" ]]; then
        extra_cc="$extra_cc -fprofile-use=$pgo_merged -Wno-profile-instr-unprofiled -Wno-profile-instr-out-of-date"
        extra_ld="$extra_ld -fprofile-use=$pgo_merged"
    fi

    log "Stage 1B (Final Zen 5 ThinLTO${pgo_merged:+ + IR-PGO}): configuring Unix Makefiles"
    cmake -S "$SRC_DIR" -B "$final_build" \
        -G "Unix Makefiles" \
        -DCMAKE_BUILD_TYPE=Release \
        -DCMAKE_C_COMPILER="$cc" \
        -DCMAKE_CXX_COMPILER="$cxx" \
        -DLEAN_EXTRA_CXX_FLAGS="$extra_cc" \
        -DLEANC_EXTRA_CC_FLAGS="$extra_cc" \
        -DLEAN_EXTRA_LINKER_FLAGS="$extra_ld" \
        -DUSE_GMP="$USE_GMP" \
        -DUSE_MIMALLOC="$USE_MIMALLOC" \
        -DMULTI_THREAD="$MULTI_THREAD" \
        -DLEAN_SPECIAL_VERSION_DESC="$LEAN_SPECIAL_VERSION_DESC" \
        >"$LOG_DIR/stage1_final_cmake.log" 2>&1

    log "Stage 1B: building stage1 with -j$JOBS"
    make -C "$final_build" -j"$JOBS" stage1 >"$LOG_DIR/stage1_final_build.log" 2>&1

    local final_sysroot="$final_build/stage1"
    verify_stage1_abi_artifacts "$final_sysroot"
    local final_githash
    final_githash="$("$final_sysroot/bin/lean" --githash)"
    if [[ "$final_githash" != "$EXPECTED_GITHASH" ]]; then
        echo "ERROR: final stage1 lean --githash ($final_githash) != $EXPECTED_GITHASH" >&2
        exit 3
    fi
    log "Verified final Stage-1 sysroot lean --githash == $final_githash"

    if [[ -z "$REPL_DIR" ]]; then
        log "SYSROOT BUILT at $final_sysroot (no --repl-dir provided; candidate relink & verification skipped)."
        return 0
    fi

    local raw_bin="$BUILD_ROOT/repl.stage1.raw"
    relink_repl_with_sysroot "$final_sysroot" "$raw_bin" "$cc"
    verify_repl_binary "$raw_bin" 1

    if [[ "$RUN_BOLT" -eq 1 ]]; then
        local bolt_cand="$BUILD_ROOT/bolt/repl.bolt"
        run_bolt_into_candidate "$raw_bin" "$bolt_cand"
        verify_repl_binary "$bolt_cand" 0
        finalize_candidate "$bolt_cand" "bolt"
    else
        finalize_candidate "$raw_bin" "raw"
    fi
}

run_gate0
prepare_lean_source
if [[ "$MODE" == "fast-cpp" ]]; then
    run_fast_cpp_mode
else
    run_full_stage1_mode
fi
