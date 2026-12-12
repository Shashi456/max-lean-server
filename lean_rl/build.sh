#!/usr/bin/env bash
set -euo pipefail

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$DIR"

if [ -n "${LEAN_SYSROOT:-}" ] && [ -d "$LEAN_SYSROOT" ]; then
  SYS="$LEAN_SYSROOT"
elif [ -d "$HOME/.elan/toolchains/leanprover--lean4---v4.34.0-rc1" ]; then
  SYS="$HOME/.elan/toolchains/leanprover--lean4---v4.34.0-rc1"
elif command -v lean >/dev/null 2>&1; then
  SYS="$(lean --print-prefix)"
else
  echo "Unable to locate Lean sysroot" >&2
  exit 1
fi

resolve_host_cc() {
  if [ "$(uname -s)" = "Darwin" ] && [ -x /usr/bin/clang ]; then
    echo "/usr/bin/clang"
  elif command -v cc >/dev/null 2>&1; then
    echo "cc"
  elif command -v clang >/dev/null 2>&1; then
    echo "clang"
  elif [ -x "$SYS/bin/clang" ]; then
    echo "$SYS/bin/clang"
  else
    echo "gcc"
  fi
}

verify_c_abi_prototypes() {
  local host_cc="$1"
  shift
  local host_flags=("$@")
  local ir_files=()
  for mod in Protocol Tier1 Tier2 Register; do
    if [ -f ".lake/build/ir/LeanRL/${mod}.c" ]; then
      ir_files+=(".lake/build/ir/LeanRL/${mod}.c")
    fi
  done
  if [ "${#ir_files[@]}" -eq 0 ]; then
    echo "Missing generated Lean C IR files under .lake/build/ir/LeanRL/" >&2
    exit 1
  fi
  local protos
  protos="$(grep -h -E '^lean_object\* lean_rl_(reset_kernel_heartbeat|read_stdin_line_bounded)\(' "${ir_files[@]}" | sort -u)"
  if [ -z "$protos" ]; then
    echo "Failed to extract lean_rl_* extern prototypes from generated Lean C IR" >&2
    exit 1
  fi
  "$host_cc" "${host_flags[@]}" -Wall -Wextra -Werror -fsyntax-only -xc - <<EOF
#include <lean/lean.h>
$protos
#include "c/kernel_hb_reset.c"
EOF
}

if [ "$(uname -s)" = "Linux" ] && [ "${LEAN_RL_FORCE_DIRECT_BUILD:-0}" != "1" ]; then
  LINUX_ABI_CC="$(resolve_host_cc)"
  LINUX_ABI_FLAGS=(-I "$SYS/include" -O2 -DNDEBUG)
  "$LINUX_ABI_CC" "${LINUX_ABI_FLAGS[@]}" -Wall -Wextra -Werror -fsyntax-only "c/kernel_hb_reset.c"
  "$SYS/bin/lake" build leancheck_tier1 leancheck_tier2 leancheck_register
  verify_c_abi_prototypes "$LINUX_ABI_CC" "${LINUX_ABI_FLAGS[@]}"
  ls -lh .lake/build/bin/leancheck_tier1 .lake/build/bin/leancheck_tier2 .lake/build/bin/leancheck_register
  exit 0
fi

mkdir -p .lake/build/lib/lean/LeanRL .lake/build/ir/LeanRL .lake/build/obj .lake/build/bin

LEAN="$SYS/bin/lean"
CC="$SYS/bin/clang"
CXX="$SYS/bin/clang++"
if [ ! -x "$CC" ]; then
  CC="clang"
fi
if [ ! -x "$CXX" ]; then
  CXX="clang++"
fi

export LEAN_PATH="$DIR/.lake/build/lib/lean:${LEAN_PATH:-}"
export MACOSX_DEPLOYMENT_TARGET="${MACOSX_DEPLOYMENT_TARGET:-99.0}"

for mod in Protocol Exporter Tier1 Tier2 Register; do
  "$LEAN" -R "$DIR" "LeanRL/${mod}.lean" \
    -o ".lake/build/lib/lean/LeanRL/${mod}.olean" \
    -c ".lake/build/ir/LeanRL/${mod}.c"
done

CFLAGS=(
  -I "$SYS/include"
  -O2
  -DNDEBUG
  -Wno-unused-command-line-argument
)
CXXFLAGS=(
  -I "$SYS/include"
  -O2
  -DNDEBUG
  -Wno-unused-command-line-argument
)
LDFLAGS_COMMON=(
  -L "$SYS/lib/lean"
  -L "$SYS/lib"
  -lleanshared
  -lInit_shared
  "-Wl,-rpath,$SYS/lib/lean"
)
LDFLAGS_INTERP=()
LDFLAGS_TIER1=()
LDFLAGS_STOCK_ONLY=()

HOST_CC="$CC"
C_HOST_FLAGS=(
  -I "$SYS/include"
  -O2
  -DNDEBUG
  -Wno-unused-command-line-argument
)
if [ "$(uname -s)" = "Darwin" ]; then
  SDK="$(xcrun --show-sdk-path 2>/dev/null || echo "")"
  CFLAGS+=(--sysroot "$SYS" -nostdinc -isystem "$SYS/include/clang")
  if [ -x /usr/bin/clang ]; then
    HOST_CC="/usr/bin/clang"
  fi
  if [ -n "$SDK" ]; then
    LDFLAGS_COMMON+=(-fuse-ld=lld -L "$SDK/usr/lib" -lSystem)
    CXXFLAGS+=(-isysroot "$SDK")
    C_HOST_FLAGS+=(-isysroot "$SDK")
  else
    LDFLAGS_COMMON+=(-fuse-ld=lld --sysroot "$SYS" -L "$SYS/lib/libc" -lSystem)
    C_HOST_FLAGS+=(-isystem "$SYS/include/clang")
  fi
  LDFLAGS_INTERP+=(-Wl,-export_dynamic)
else
  LDFLAGS_COMMON+=(-lm -ldl -lpthread)
  LDFLAGS_INTERP+=(-rdynamic)
  LDFLAGS_TIER1+=(-Wl,--emit-relocs -Wl,-z,max-page-size=0x200000)
  LDFLAGS_STOCK_ONLY+=(-Wl,-z,max-page-size=0x200000)
fi

for mod in Protocol Exporter Tier1 Tier2 Register; do
  "$CC" "${CFLAGS[@]}" -c ".lake/build/ir/LeanRL/${mod}.c" -o ".lake/build/obj/${mod}.o"
done

# Verify C shim prototypes match Lean's generated C declarations for this toolchain
verify_c_abi_prototypes "$HOST_CC" "${C_HOST_FLAGS[@]}"

"$HOST_CC" "${C_HOST_FLAGS[@]}" -Wall -Wextra -Werror -c "c/kernel_hb_reset.c" -o ".lake/build/obj/kernel_hb_reset.o"
"$CXX" -O2 -DNDEBUG -Wno-unused-command-line-argument -c "c/kernel_hb_reset_cpp.cpp" -o ".lake/build/obj/kernel_hb_reset_cpp.o"

# Tier 1: interpreter + dynlib + emit-relocs (for optional BOLT on Linux)
"$CC" -o ".lake/build/bin/leancheck_tier1" \
  .lake/build/obj/Protocol.o \
  .lake/build/obj/Exporter.o \
  .lake/build/obj/Tier1.o \
  .lake/build/obj/kernel_hb_reset.o \
  .lake/build/obj/kernel_hb_reset_cpp.o \
  "${LDFLAGS_COMMON[@]}" \
  ${LDFLAGS_INTERP[@]+"${LDFLAGS_INTERP[@]}"} \
  ${LDFLAGS_TIER1[@]+"${LDFLAGS_TIER1[@]}"}

# Tier 2: NO export-dynamic / NO interpreter / NO BOLT relocs; links stock kernel heartbeat reset shim
"$CC" -o ".lake/build/bin/leancheck_tier2" \
  .lake/build/obj/Protocol.o \
  .lake/build/obj/Exporter.o \
  .lake/build/obj/Tier2.o \
  .lake/build/obj/kernel_hb_reset.o \
  .lake/build/obj/kernel_hb_reset_cpp.o \
  "${LDFLAGS_COMMON[@]}" \
  ${LDFLAGS_STOCK_ONLY[@]+"${LDFLAGS_STOCK_ONLY[@]}"}

# Register: stock trusted elaborator (NO BOLT relocs)
"$CC" -o ".lake/build/bin/leancheck_register" \
  .lake/build/obj/Protocol.o \
  .lake/build/obj/Exporter.o \
  .lake/build/obj/Register.o \
  .lake/build/obj/kernel_hb_reset.o \
  .lake/build/obj/kernel_hb_reset_cpp.o \
  "${LDFLAGS_COMMON[@]}" \
  ${LDFLAGS_INTERP[@]+"${LDFLAGS_INTERP[@]}"} \
  ${LDFLAGS_STOCK_ONLY[@]+"${LDFLAGS_STOCK_ONLY[@]}"}

ls -lh .lake/build/bin/leancheck_tier1 .lake/build/bin/leancheck_tier2 .lake/build/bin/leancheck_register
