#!/usr/bin/env bash
set -euo pipefail

REPO_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
export PATH="$HOME/.elan/bin:$PATH"
PROJ_DIR="${LEAN_SERVER_PROJECT_DIR:-$REPO_DIR/mathlib4}"

if [ -w /sys/kernel/mm/transparent_hugepage/enabled ] || command -v sudo >/dev/null 2>&1; then
  echo madvise | sudo tee /sys/kernel/mm/transparent_hugepage/enabled >/dev/null
fi
if [ "$(stat -fc %T /sys/fs/cgroup)" != "cgroup2fs" ]; then
  echo "ERROR: cgroup v2 required" >&2
  exit 1
fi

[ -f /etc/systemd/system/kimina-lean.slice ] || sudo cp "$REPO_DIR/deploy/systemd/kimina-lean.slice" /etc/systemd/system/kimina-lean.slice
sudo mkdir -p /etc/systemd/system/kimina-lean.slice.d
printf "[Slice]\nMemoryMax=%s\nMemoryHigh=infinity\n" "${KIMINA_MEMORY_MAX:-300G}" | sudo tee /etc/systemd/system/kimina-lean.slice.d/10-memory.conf >/dev/null
sudo systemctl daemon-reload

SYSROOT="$( (cd "$PROJ_DIR" 2>/dev/null && lean --print-prefix 2>/dev/null) || true )"
WARM_DIRS=()
for d in "$PROJ_DIR/.lake/build/lib" "$PROJ_DIR/.lake/packages/"*/.lake/build/lib "${SYSROOT:+$SYSROOT/lib/lean}"; do
  if [ -n "$d" ] && [ -d "$d" ]; then WARM_DIRS+=("$d"); fi
done
if [ "${#WARM_DIRS[@]}" -gt 0 ]; then
  find "${WARM_DIRS[@]}" -type f \( -name '*.olean*' -o -name '*.ir' -o -name '*.ir.sig' \) -print0 | xargs -0 -r -P 16 -n 128 cat >/dev/null
fi
