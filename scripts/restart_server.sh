#!/usr/bin/env bash
set -euo pipefail

REPO_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
if [ -f "$REPO_DIR/.env" ]; then set -a; . "$REPO_DIR/.env"; set +a; fi
export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"

VENV_PY="${KIMINA_VENV_PY:-$REPO_DIR/.venv/bin/python}"
[ -x "$VENV_PY" ] || VENV_PY="$(command -v python3)"
LOG_FILE="${KIMINA_LOG_FILE:-/tmp/max_lean_server.log}"
PID_FILE="${KIMINA_PID_FILE:-/tmp/max_lean_server.pid}"
UNIT_NAME="${KIMINA_UNIT_NAME:-kimina-lean-live}"
HOST="${LEAN_SERVER_HOST:-127.0.0.1}"
CHECK_HOST="$HOST"
[ "$CHECK_HOST" = "0.0.0.0" ] || [ "$CHECK_HOST" = "::" ] && CHECK_HOST="127.0.0.1"
PORT="${LEAN_SERVER_PORT:-8000}"
SUDO=""
[ "$(id -u)" -eq 0 ] || SUDO="sudo"

if command -v systemctl >/dev/null 2>&1 && { [ -f /etc/systemd/system/kimina-lean-server.service ] || systemctl is-active --quiet kimina-lean-server.service 2>/dev/null; }; then
  $SUDO systemctl restart kimina-lean-server.service
  systemctl show -p MainPID --value kimina-lean-server.service > "$PID_FILE"
else
  if command -v systemctl >/dev/null 2>&1 && systemctl is-active --quiet "${UNIT_NAME}.service" 2>/dev/null; then
    $SUDO systemctl stop "${UNIT_NAME}.service" 2>/dev/null || true
  fi
  OLD_PID="$(cat "$PID_FILE" 2>/dev/null || true)"
  if [ -n "$OLD_PID" ] && kill -0 "$OLD_PID" 2>/dev/null; then
    kill -TERM "$OLD_PID" 2>/dev/null || true
    for _ in $(seq 1 20); do kill -0 "$OLD_PID" 2>/dev/null || break; sleep 0.25; done
    kill -KILL "$OLD_PID" 2>/dev/null || true
  fi
  pkill -TERM -f "$VENV_PY -m server" 2>/dev/null || true
  sleep 0.4

  cd "$REPO_DIR"
  : > "$LOG_FILE"
  if command -v systemd-run >/dev/null 2>&1 && [ -f /etc/systemd/system/kimina-lean.slice ]; then
    $SUDO systemctl reset-failed "${UNIT_NAME}.service" 2>/dev/null || true
    $SUDO systemd-run --unit="$UNIT_NAME" --slice=kimina-lean.slice \
      --property="User=${USER:-$(id -un)}" --property="Group=$(id -gn)" --property="WorkingDirectory=$REPO_DIR" \
      --property="Environment=HOME=$HOME" --property="Environment=ELAN_HOME=${ELAN_HOME:-$HOME/.elan}" \
      --property="Environment=PATH=${ELAN_HOME:-$HOME/.elan}/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin" \
      --property="EnvironmentFile=-$REPO_DIR/.env" --property="LimitNOFILE=65536" \
      /bin/bash -c 'exec "$1" -m server >> "$2" 2>&1' _ "$VENV_PY" "$LOG_FILE" >/dev/null
    sleep 0.2
    systemctl show -p MainPID --value "${UNIT_NAME}.service" > "$PID_FILE"
  else
    ulimit -n 65536 2>/dev/null || true
    nohup "$VENV_PY" -m server > "$LOG_FILE" 2>&1 < /dev/null &
    echo $! > "$PID_FILE"
  fi
fi

for _ in $(seq 1 60); do
  if curl -sf "http://${CHECK_HOST}:${PORT}/health/live" >/dev/null 2>&1 || curl -sf "http://${CHECK_HOST}:${PORT}/health" >/dev/null 2>&1; then
    echo "Server healthy on ${CHECK_HOST}:${PORT} (PID=$(cat "$PID_FILE"))"
    exit 0
  fi
  sleep 0.25
done
echo "ERROR: Server failed to become healthy on ${CHECK_HOST}:${PORT}." >&2
tail -n 40 "$LOG_FILE" 2>/dev/null || true
exit 1
