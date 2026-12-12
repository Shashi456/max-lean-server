#!/usr/bin/env bash
set -euo pipefail

if [ "$(uname -s)" != "Linux" ]; then
  echo "setup_os.sh applies Linux THP, cgroup v2, and page-cache tuning (skipping on $(uname -s))."
  exit 0
fi

REPO_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
if [ -f "$REPO_DIR/.env" ]; then set -a; . "$REPO_DIR/.env"; set +a; fi
export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
PROJ_DIR="${LEAN_SERVER_PROJECT_DIR:-$REPO_DIR/mathlib4}"
case "$PROJ_DIR" in
  /*) ;;
  *) PROJ_DIR="$REPO_DIR/$PROJ_DIR" ;;
esac
SUDO=""
[ "$(id -u)" -eq 0 ] || SUDO="sudo"

if [ -e /sys/kernel/mm/transparent_hugepage/enabled ]; then
  echo madvise | $SUDO tee /sys/kernel/mm/transparent_hugepage/enabled >/dev/null
fi
if [ "$(stat -fc %T /sys/fs/cgroup)" != "cgroup2fs" ]; then
  echo "ERROR: cgroup v2 required on /sys/fs/cgroup" >&2
  exit 1
fi

MEM_TOTAL_KB="$(awk '/^MemTotal:/ {print $2; exit}' /proc/meminfo 2>/dev/null || echo 0)"
if [ "$MEM_TOTAL_KB" -gt 0 ]; then
  CALC_MAX_MIB="$(( (MEM_TOTAL_KB * 85) / 100 / 1024 ))"
  CALC_HIGH_MIB="$(( (MEM_TOTAL_KB * 80) / 100 / 1024 ))"
  [ "$CALC_MAX_MIB" -lt 1024 ] && CALC_MAX_MIB=1024
  [ "$CALC_HIGH_MIB" -lt 768 ] && CALC_HIGH_MIB=768
  DEFAULT_MEM_MAX="${CALC_MAX_MIB}M"
  DEFAULT_MEM_HIGH="${CALC_HIGH_MIB}M"
else
  DEFAULT_MEM_MAX="300G"
  DEFAULT_MEM_HIGH="280G"
fi
EFF_MEM_MAX="${KIMINA_MEMORY_MAX:-$DEFAULT_MEM_MAX}"
EFF_MEM_HIGH="${KIMINA_MEMORY_HIGH:-$DEFAULT_MEM_HIGH}"

[ -f /etc/systemd/system/kimina-lean.slice ] || $SUDO cp "$REPO_DIR/deploy/systemd/kimina-lean.slice" /etc/systemd/system/kimina-lean.slice
$SUDO mkdir -p /etc/systemd/system/kimina-lean.slice.d
printf "[Slice]\nMemoryMax=%s\nMemoryHigh=%s\n" "$EFF_MEM_MAX" "$EFF_MEM_HIGH" | $SUDO tee /etc/systemd/system/kimina-lean.slice.d/10-memory.conf >/dev/null
$SUDO systemctl daemon-reload

SYSROOT="$( (cd "$PROJ_DIR" 2>/dev/null && lean --print-prefix 2>/dev/null) || true )"
WARM_DIRS=()
for d in "$PROJ_DIR/.lake/build/lib" "$PROJ_DIR/.lake/packages/"*/.lake/build/lib "${SYSROOT:+$SYSROOT/lib/lean}"; do
  [ -n "$d" ] && [ -d "$d" ] && WARM_DIRS+=("$d")
done
if [ "${#WARM_DIRS[@]}" -gt 0 ]; then
  find "${WARM_DIRS[@]}" -type f \( -name '*.olean*' -o -name '*.ir' -o -name '*.ir.sig' \) -print0 | xargs -0 -r -P 16 -n 128 cat >/dev/null
fi
