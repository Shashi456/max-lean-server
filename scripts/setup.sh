#!/usr/bin/env bash
set -euo pipefail

REPO_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$REPO_DIR"

if [ -f .env ]; then
  set -a
  . ./.env
  set +a
fi

LEAN_SERVER_LEAN_VERSION="${LEAN_SERVER_LEAN_VERSION:-v4.34.0-rc1}"
REPL_REPO_URL="${REPL_REPO_URL:-https://github.com/leanprover-community/repl.git}"
REPL_BRANCH="${REPL_BRANCH:-$LEAN_SERVER_LEAN_VERSION}"
MATHLIB_REPO_URL="${MATHLIB_REPO_URL:-https://github.com/leanprover-community/mathlib4.git}"
MATHLIB_BRANCH="${MATHLIB_BRANCH:-$LEAN_SERVER_LEAN_VERSION}"
APPLY_REPL_PATCH="${APPLY_REPL_PATCH:-1}"

command -v curl >/dev/null 2>&1 || { echo >&2 "curl is required"; exit 1; }
command -v git  >/dev/null 2>&1 || { echo >&2 "git is required"; exit 1; }

if ! command -v elan >/dev/null 2>&1; then
  curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf \
    | sh -s -- --default-toolchain "${LEAN_SERVER_LEAN_VERSION}" -y
fi
export PATH="$HOME/.elan/bin:$PATH"
elan toolchain install "${LEAN_SERVER_LEAN_VERSION}"
elan default "${LEAN_SERVER_LEAN_VERSION}"
lean --version

install_repo() {
  local name="$1" url="$2" branch="$3"
  if [ ! -d "$name" ]; then
    git clone --branch "${branch}" --single-branch --depth 1 "$url" "$name"
  fi
  pushd "$name" >/dev/null
  git checkout "${branch}"
  if [ "$name" = "repl" ] && [ "$APPLY_REPL_PATCH" = "1" ]; then
    python3 "$REPO_DIR/repl_patches/apply_repl_patch.py" "$PWD" || true
  fi
  if [ "$name" = "mathlib4" ]; then
    lake exe cache get
  fi
  lake build
  popd >/dev/null
}

install_repo repl "$REPL_REPO_URL" "$REPL_BRANCH"
install_repo mathlib4 "$MATHLIB_REPO_URL" "$MATHLIB_BRANCH"

if [ "${SETUP_VENV:-1}" = "1" ] && [ ! -d "$REPO_DIR/.venv" ]; then
  python3 -m venv "$REPO_DIR/.venv"
  "$REPO_DIR/.venv/bin/pip" install --upgrade pip
  "$REPO_DIR/.venv/bin/pip" install -e "$REPO_DIR"
fi

echo "Setup complete for Lean ${LEAN_SERVER_LEAN_VERSION}."
