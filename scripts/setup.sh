#!/usr/bin/env bash
set -euo pipefail

REPO_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$REPO_DIR"
if [ -f .env ]; then set -a; . ./.env; set +a; fi

LEAN_VER="${LEAN_SERVER_LEAN_VERSION:-v4.34.0-rc1}"
command -v curl >/dev/null 2>&1 && command -v git >/dev/null 2>&1 || { echo >&2 "curl and git are required"; exit 1; }

if ! command -v elan >/dev/null 2>&1; then
  curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- --default-toolchain "$LEAN_VER" -y
fi
export PATH="$HOME/.elan/bin:$PATH"
elan toolchain install "$LEAN_VER"
elan default "$LEAN_VER"
lean --version

install_repo() {
  local name="$1" url="$2" branch="$3"
  [ -d "$name" ] || git clone --branch "$branch" --single-branch --depth 1 "$url" "$name"
  (
    cd "$name"
    git checkout "$branch"
    if [ "$name" = "repl" ] && [ "${APPLY_REPL_PATCH:-1}" = "1" ]; then
      python3 "$REPO_DIR/repl_patches/apply_repl_patch.py" "$PWD" || true
    fi
    if [ "$name" = "mathlib4" ]; then lake exe cache get; fi
    lake build
  )
}

install_repo repl "${REPL_REPO_URL:-https://github.com/leanprover-community/repl.git}" "${REPL_BRANCH:-$LEAN_VER}"
install_repo mathlib4 "${MATHLIB_REPO_URL:-https://github.com/leanprover-community/mathlib4.git}" "${MATHLIB_BRANCH:-$LEAN_VER}"

if [ "${SETUP_VENV:-1}" = "1" ] && [ ! -d "$REPO_DIR/.venv" ]; then
  python3 -m venv "$REPO_DIR/.venv"
  "$REPO_DIR/.venv/bin/pip" install --upgrade pip
  "$REPO_DIR/.venv/bin/pip" install -e "$REPO_DIR"
fi
echo "Setup complete for Lean ${LEAN_VER}."
