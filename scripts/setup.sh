#!/usr/bin/env bash
set -euo pipefail

REPO_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$REPO_DIR"
if [ -f .env ]; then set -a; . ./.env; set +a; fi

LEAN_VER="${LEAN_SERVER_LEAN_VERSION:-v4.34.0-rc1}"
for bin in curl git python3; do
  command -v "$bin" >/dev/null 2>&1 || { echo "ERROR: required tool '$bin' not found in PATH" >&2; exit 1; }
done

export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
if ! command -v elan >/dev/null 2>&1; then
  curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- --default-toolchain "$LEAN_VER" -y
fi
elan toolchain install "$LEAN_VER"
elan default "$LEAN_VER"
lean --version

install_repo() {
  local name="$1" url="$2" branch="$3"
  if [ ! -d "$name" ]; then
    git clone --branch "$branch" --single-branch --depth 1 "$url" "$name"
  else
    git -C "$name" fetch --depth 1 origin "$branch"
    git -C "$name" checkout -B "$branch" FETCH_HEAD
  fi
  (
    cd "$name"
    if [ "$name" = "repl" ] && [ "${APPLY_REPL_PATCH:-1}" = "1" ]; then
      if ! python3 "$REPO_DIR/repl_patches/apply_repl_patch.py" "$PWD"; then
        if [ "${ALLOW_STOCK_REPL:-0}" = "1" ]; then
          echo "WARN: patch skipped (ALLOW_STOCK_REPL=1); building stock repl" >&2
        else
          echo "ERROR: REPL patch failed (set ALLOW_STOCK_REPL=1 to allow stock fallback)" >&2
          exit 1
        fi
      fi
    fi
    if [ "$name" = "mathlib4" ]; then lake exe cache get || true; fi
    lake build
  )
}

install_repo repl "${REPL_REPO_URL:-https://github.com/leanprover-community/repl.git}" "${REPL_BRANCH:-$LEAN_VER}"
install_repo mathlib4 "${MATHLIB_REPO_URL:-https://github.com/leanprover-community/mathlib4.git}" "${MATHLIB_BRANCH:-$LEAN_VER}"

if [ "${SETUP_VENV:-1}" = "1" ]; then
  [ -d "$REPO_DIR/.venv" ] || python3 -m venv "$REPO_DIR/.venv"
  "$REPO_DIR/.venv/bin/pip" install --upgrade pip
  "$REPO_DIR/.venv/bin/pip" install -e "$REPO_DIR"
fi
echo "Setup complete for Lean ${LEAN_VER}."
