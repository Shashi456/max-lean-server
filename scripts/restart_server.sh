#!/usr/bin/env bash
set -euo pipefail

REPO_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
if [ -f "$REPO_DIR/.env" ]; then set -a; . "$REPO_DIR/.env"; set +a; fi
export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"

RUNTIME="$(printf '%s' "${LEAN_SERVER_RUNTIME:-python}" | tr '[:upper:]' '[:lower:]')"
case "$RUNTIME" in
  rust|python) ;;
  *)
    echo "ERROR: LEAN_SERVER_RUNTIME must be 'python' or 'rust' (got '$RUNTIME')" >&2
    exit 1
    ;;
esac

VENV_PY="${KIMINA_VENV_PY:-$REPO_DIR/.venv/bin/python}"
[ -x "$VENV_PY" ] || VENV_PY="$(command -v python3)"
RUST_BIN="${KIMINA_RUST_BIN:-$REPO_DIR/rust_server/target/release/max-lean-server-rs}"
if [ "$RUNTIME" = "rust" ] && [ ! -x "$RUST_BIN" ]; then
  echo "ERROR: Rust binary not found or not executable at '$RUST_BIN'" >&2
  exit 1
fi

HOST="${LEAN_SERVER_HOST:-127.0.0.1}"
CHECK_HOST="$HOST"
[ "$CHECK_HOST" = "0.0.0.0" ] || [ "$CHECK_HOST" = "::" ] && CHECK_HOST="127.0.0.1"
PORT="${LEAN_SERVER_PORT:-8000}"
LOG_FILE="${KIMINA_LOG_FILE:-/tmp/max_lean_server_${PORT}.log}"
PID_FILE="${KIMINA_PID_FILE:-/tmp/max_lean_server_${PORT}.pid}"
UNIT_NAME="${KIMINA_UNIT_NAME:-kimina-lean-${PORT}}"
SYSTEMD_DEFAULT_UNIT="kimina-lean-server.service"
[ "$RUNTIME" = "rust" ] && SYSTEMD_DEFAULT_UNIT="kimina-lean-server-rs.service"
READY_TIMEOUT_S="${KIMINA_READY_TIMEOUT_S:-120}"
STOP_TIMEOUT_S="${KIMINA_STOP_TIMEOUT_S:-105}"
SUDO=""
[ "$(id -u)" -eq 0 ] || SUDO="sudo"

if command -v systemctl >/dev/null 2>&1 && [ "${KIMINA_USE_SYSTEMD_DEFAULT:-0}" = "1" ] && { [ -f "/etc/systemd/system/${SYSTEMD_DEFAULT_UNIT}" ] || systemctl is-active --quiet "${SYSTEMD_DEFAULT_UNIT}" 2>/dev/null; }; then
  $SUDO systemctl restart "${SYSTEMD_DEFAULT_UNIT}"
  systemctl show -p MainPID --value "${SYSTEMD_DEFAULT_UNIT}" > "$PID_FILE"
else
  if [ "$(id -u)" -eq 0 ]; then
    echo "ERROR: Refusing to execute ad-hoc fallback (systemd-run/nohup) as root; run as a non-root user or set KIMINA_USE_SYSTEMD_DEFAULT=1 to restart ${SYSTEMD_DEFAULT_UNIT}." >&2
    exit 1
  fi
  if command -v systemctl >/dev/null 2>&1 && systemctl is-active --quiet "${UNIT_NAME}.service" 2>/dev/null; then
    $SUDO systemctl stop "${UNIT_NAME}.service" 2>/dev/null || true
  fi
  OLD_PID="$(cat "$PID_FILE" 2>/dev/null || true)"
  if [ -n "$OLD_PID" ] && kill -0 "$OLD_PID" 2>/dev/null; then
    OLD_CMD="$(ps -p "$OLD_PID" -o args= 2>/dev/null || true)"
    case "$OLD_CMD" in
      *"-m server"*|*"max-lean-server"*)
        kill -TERM "$OLD_PID" 2>/dev/null || true
        STOP_DEADLINE=$((SECONDS + STOP_TIMEOUT_S))
        while kill -0 "$OLD_PID" 2>/dev/null && [ "$SECONDS" -lt "$STOP_DEADLINE" ]; do
          sleep 0.25
        done
        if kill -0 "$OLD_PID" 2>/dev/null; then
          echo "WARN: PID $OLD_PID did not exit after ${STOP_TIMEOUT_S}s graceful drain; sending SIGKILL" >&2
          kill -KILL "$OLD_PID" 2>/dev/null || true
        fi
        ;;
    esac
  fi
  sleep 0.2

  cd "$REPO_DIR"
  printf '\n=== restart %s (runtime=%s port=%s) ===\n' "$(date -u +%Y-%m-%dT%H:%M:%SZ)" "$RUNTIME" "$PORT" >> "$LOG_FILE"
  LAUNCH_CMD=("$VENV_PY" -m server)
  [ "$RUNTIME" = "rust" ] && LAUNCH_CMD=("$RUST_BIN")
  if command -v systemd-run >/dev/null 2>&1 && [ -f /etc/systemd/system/kimina-lean.slice ]; then
    $SUDO systemctl reset-failed "${UNIT_NAME}.service" 2>/dev/null || true
    COMMON_PROPS=(
      --unit="$UNIT_NAME"
      --slice=kimina-lean.slice
      --property="User=$(id -un)"
      --property="Group=$(id -gn)"
      --property="WorkingDirectory=$REPO_DIR"
      --property="Environment=HOME=$HOME"
      --property="Environment=ELAN_HOME=${ELAN_HOME:-$HOME/.elan}"
      --property="Environment=PATH=${ELAN_HOME:-$HOME/.elan}/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin"
      --property="EnvironmentFile=-$REPO_DIR/.env"
      --property="LimitNOFILE=65536"
      --property="LimitNPROC=65536"
      --property="OOMScoreAdjust=-500"
      --property="NoNewPrivileges=yes"
      --property="IPAddressDeny=any"
      --property="IPAddressAllow=localhost"
      --property="KillMode=control-group"
      --property="KillSignal=SIGTERM"
      --property="TimeoutStopSec=120"
    )
    $SUDO systemd-run "${COMMON_PROPS[@]}" \
      /bin/bash -c 'log="$1"; shift; exec "$@" >> "$log" 2>&1' _ "$LOG_FILE" "${LAUNCH_CMD[@]}" >/dev/null
    sleep 0.2
    systemctl show -p MainPID --value "${UNIT_NAME}.service" > "$PID_FILE"
  else
    ulimit -n 65536 2>/dev/null || true
    nohup "${LAUNCH_CMD[@]}" >> "$LOG_FILE" 2>&1 < /dev/null &
    echo $! > "$PID_FILE"
  fi
fi

DEADLINE=$((SECONDS + READY_TIMEOUT_S))
while [ "$SECONDS" -lt "$DEADLINE" ]; do
  if curl -sf "http://${CHECK_HOST}:${PORT}/health/ready" >/dev/null 2>&1; then
    echo "Server ready on ${CHECK_HOST}:${PORT} (runtime=${RUNTIME}, PID=$(cat "$PID_FILE"))"
    exit 0
  fi
  sleep 0.25
done
echo "ERROR: Server failed to become ready on ${CHECK_HOST}:${PORT} within ${READY_TIMEOUT_S}s." >&2
tail -n 40 "$LOG_FILE" 2>/dev/null || true
exit 1
