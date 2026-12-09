#!/usr/bin/env bash
set -euo pipefail

REPO_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
export PATH="$HOME/.elan/bin:$PATH"

PROJ_DIR="${LEAN_SERVER_PROJECT_DIR:-$REPO_DIR/mathlib4}"
REPL_BIN="${LEAN_SERVER_REPL_PATH:-$REPO_DIR/repl/.lake/build/bin/repl}"
VENV_PY="${KIMINA_VENV_PY:-$REPO_DIR/.venv/bin/python}"
if [ ! -x "$VENV_PY" ]; then
  VENV_PY="$(command -v python3)"
fi

KIMINA_MEMORY_MAX="${KIMINA_MEMORY_MAX:-300G}"
KIMINA_ENABLE_TMPFS="${KIMINA_ENABLE_TMPFS:-0}"
KIMINA_TMPFS_ROOT="${KIMINA_TMPFS_ROOT:-/mnt/lean_oleans}"
KIMINA_TMPFS_SIZE="${KIMINA_TMPFS_SIZE:-16G}"
KIMINA_TMPFS_SOURCE="kimina-lean-oleans"

if [ -w /sys/kernel/mm/transparent_hugepage/enabled ] || command -v sudo >/dev/null 2>&1; then
  echo madvise | sudo tee /sys/kernel/mm/transparent_hugepage/enabled >/dev/null
fi

if [ "$(stat -fc %T /sys/fs/cgroup)" != "cgroup2fs" ]; then
  echo "ERROR: cgroup v2 required" >&2
  exit 1
fi

if [ ! -f /etc/systemd/system/kimina-lean.slice ]; then
  sudo cp "$REPO_DIR/deploy/systemd/kimina-lean.slice" /etc/systemd/system/kimina-lean.slice
fi
sudo mkdir -p /etc/systemd/system/kimina-lean.slice.d
sudo tee /etc/systemd/system/kimina-lean.slice.d/10-memory.conf >/dev/null <<EOF
[Slice]
MemoryMax=${KIMINA_MEMORY_MAX}
MemoryHigh=infinity
EOF
sudo systemctl daemon-reload

"$VENV_PY" "$REPO_DIR/server/stage_oleans_tmpfs.py" \
  --project-dir "$PROJ_DIR" \
  --repl-bin "$REPL_BIN" \
  --mode warm \
  --workers 24

if [ "$KIMINA_ENABLE_TMPFS" = "1" ]; then
  if mountpoint -q "$KIMINA_TMPFS_ROOT"; then
    MT_TYPE="$(findmnt -n -o FSTYPE --target "$KIMINA_TMPFS_ROOT")"
    MT_SRC="$(findmnt -n -o SOURCE --target "$KIMINA_TMPFS_ROOT")"
    if [ "$MT_TYPE" != "tmpfs" ] || [ "$MT_SRC" != "$KIMINA_TMPFS_SOURCE" ]; then
      echo "ERROR: Unexpected mount at $KIMINA_TMPFS_ROOT ($MT_TYPE / $MT_SRC)" >&2
      exit 1
    fi
    if "$VENV_PY" "$REPO_DIR/server/stage_oleans_tmpfs.py" \
         --project-dir "$PROJ_DIR" \
         --repl-bin "$REPL_BIN" \
         --mode check \
         --tmpfs-root "$KIMINA_TMPFS_ROOT"; then
      exit 0
    fi
    sudo mount -o remount,rw "$KIMINA_TMPFS_ROOT"
  else
    if [ -d "$KIMINA_TMPFS_ROOT" ] && [ -n "$(ls -A "$KIMINA_TMPFS_ROOT")" ]; then
      echo "ERROR: Non-empty directory at $KIMINA_TMPFS_ROOT" >&2
      exit 1
    fi
    sudo mkdir -p "$KIMINA_TMPFS_ROOT"
    sudo mount -t tmpfs -o "size=${KIMINA_TMPFS_SIZE},mode=0755" "$KIMINA_TMPFS_SOURCE" "$KIMINA_TMPFS_ROOT"
  fi

  sudo chown "$USER:$USER" "$KIMINA_TMPFS_ROOT"
  "$VENV_PY" "$REPO_DIR/server/stage_oleans_tmpfs.py" \
    --project-dir "$PROJ_DIR" \
    --repl-bin "$REPL_BIN" \
    --mode stage \
    --tmpfs-root "$KIMINA_TMPFS_ROOT" \
    --workers 24
  sudo mount -o remount,ro "$KIMINA_TMPFS_ROOT"
fi
