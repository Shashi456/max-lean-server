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

if [ "$(uname -s)" = "Linux" ] && [ "${LEAN_RL_FORCE_DIRECT_BUILD:-0}" != "1" ]; then
  "$SYS/bin/lake" build leancheck_tier1 leancheck_tier2 leancheck_register
  exit 0
fi

mkdir -p .lake/build/lib/lean/LeanRL .lake/build/ir/LeanRL .lake/build/obj .lake/build/bin

LEAN="$SYS/bin/lean"
CC="$SYS/bin/clang"
if [ ! -x "$CC" ]; then
  CC="clang"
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
LDFLAGS=(
  -L "$SYS/lib/lean"
  -L "$SYS/lib"
  -lleanshared
  -lInit_shared
  "-Wl,-rpath,$SYS/lib/lean"
)

if [ "$(uname -s)" = "Darwin" ]; then
  SDK="$(xcrun --show-sdk-path 2>/dev/null || echo "")"
  CFLAGS+=(--sysroot "$SYS" -nostdinc -isystem "$SYS/include/clang")
  if [ -n "$SDK" ]; then
    LDFLAGS+=(-fuse-ld=lld -L "$SDK/usr/lib" -lSystem -Wl,-export_dynamic)
  else
    LDFLAGS+=(-fuse-ld=lld --sysroot "$SYS" -L "$SYS/lib/libc" -lSystem -Wl,-export_dynamic)
  fi
else
  LDFLAGS+=(-lm -ldl -lpthread -rdynamic)
fi

for mod in Protocol Exporter Tier1 Tier2 Register; do
  "$CC" "${CFLAGS[@]}" -c ".lake/build/ir/LeanRL/${mod}.c" -o ".lake/build/obj/${mod}.o"
done

for entry in "leancheck_tier1:Tier1" "leancheck_tier2:Tier2" "leancheck_register:Register"; do
  bin="${entry%%:*}"
  mod="${entry##*:}"
  "$CC" -o ".lake/build/bin/${bin}" \
    .lake/build/obj/Protocol.o \
    .lake/build/obj/Exporter.o \
    ".lake/build/obj/${mod}.o" \
    "${LDFLAGS[@]}"
done

ls -lh .lake/build/bin/leancheck_tier1 .lake/build/bin/leancheck_tier2 .lake/build/bin/leancheck_register
