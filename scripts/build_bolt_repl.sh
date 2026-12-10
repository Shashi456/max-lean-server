#!/usr/bin/env bash
set -euo pipefail

export PATH="/home/paws/.elan/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin"
REPO="/home/paws/kimina-lean-server"
REPL_DIR="$REPO/repl"
MATHLIB_DIR="$REPO/mathlib4"
PATCH="/tmp/repl_v3_delta_over_step10.patch"
BODIES="/tmp/tier_ab_bodies.json"
SO_SRC="$REPO/native_tactics/libmathlib_tactics_79e83e23757fa0c5324f9fe1.so"
SO_HUGE="/opt/leanhuge/libmathlib_tactics_79e83e23757fa0c5324f9fe1.so"
BOLT_BIN="/usr/lib/llvm-19/bin/llvm-bolt"

echo "=== [1/6] Verify /opt/leanhuge mount and inputs ==="
sudo mkdir -p /opt/leanhuge
if ! mountpoint -q /opt/leanhuge; then
  sudo mount -t tmpfs -o huge=always,size=2G,mode=0755,uid=0,gid=0 tmpfs /opt/leanhuge
else
  sudo mount -o remount,huge=always,size=2G,mode=0755,uid=0,gid=0 /opt/leanhuge
fi
sudo chown root:root /opt/leanhuge
sudo chmod 0755 /opt/leanhuge
mount | grep /opt/leanhuge
test -f "$PATCH"
test -f "$BODIES"
test -f "$SO_SRC"
test -x "$BOLT_BIN"

echo "=== [2/6] Patch & build canonical $REPL_DIR (REPL v3 + 2MiB + emit-relocs) ==="
cd "$REPL_DIR"
if ! grep -q "sync_elab" REPL/Main.lean; then
  git apply --check "$PATCH"
  git apply "$PATCH"
fi
python3 - <<'PY'
from pathlib import Path
p = Path("/home/paws/kimina-lean-server/repl/lakefile.toml")
txt = p.read_text(encoding="utf-8")
if "--emit-relocs" not in txt:
    target = 'root = "REPL.Main"\nsupportInterpreter = true\n'
    repl = 'root = "REPL.Main"\nsupportInterpreter = true\nmoreLinkArgs = ["-Wl,--emit-relocs", "-Wl,-z,max-page-size=0x200000"]\n'
    assert target in txt, f"Unexpected lakefile.toml:\n{txt}"
    p.write_text(txt.replace(target, repl, 1), encoding="utf-8")
print(p.read_text(encoding="utf-8"))
PY

lake build repl
CANON_REPL="$REPL_DIR/.lake/build/bin/repl"
ls -lh "$CANON_REPL"
CAPS_JSON="$("$CANON_REPL" --capabilities)"
echo "Canonical repl capabilities: $CAPS_JSON"
python3 - "$CAPS_JSON" <<'PY'
import json, sys
c = json.loads(sys.argv[1])
for k in ("repl_capabilities", "ndjson", "ephemeral", "leak_env", "rid", "heartbeats", "failure_goals", "cancel_fd", "load_dynlib", "fast_sorry_scan", "sync_elab", "deferred_drop"):
    assert c.get(k) is True, f"Missing capability {k}: {c}"
assert c.get("lean_githash") == "3447a668783dbce1a8fdb97101dd067687b2b418", c
print("ALL canonical repl v3 capabilities verified OK!")
PY

if [ -n "$(git status --porcelain)" ]; then
  git add -A
  git -c user.name="opt-runtime" -c user.email="opt-runtime@local" commit -m "Step 11: REPL v3 (sync elab, deferred drop, 2MiB+emit-relocs)"
fi
git tag -f step-11-repl-v3
git log -n 2 --oneline

echo "=== [3/6] Stage native_tactics .so into /opt/leanhuge (root-owned 0755) ==="
if [ ! -f "$SO_HUGE" ] || ! cmp -s "$SO_SRC" "$SO_HUGE"; then
  sudo install -o root -g root -m 0755 "$SO_SRC" "${SO_HUGE}.tmp"
  sudo mv -f "${SO_HUGE}.tmp" "$SO_HUGE"
else
  sudo chown root:root "$SO_HUGE"
  sudo chmod 0755 "$SO_HUGE"
fi

echo "=== [4/6] BOLT instrument + train on 144 Tier A+B proofs (NO cancel_fd for clean atexit flush) ==="
rm -f /tmp/repl_step11.fdata /tmp/repl_step11.bolt
if [ ! -x /tmp/repl_step11.inst ] || [ "$CANON_REPL" -nt /tmp/repl_step11.inst ]; then
  rm -f /tmp/repl_step11.inst
  "$BOLT_BIN" "$CANON_REPL" \
    -instrument \
    --instrumentation-file=/tmp/repl_step11.fdata \
    -o /tmp/repl_step11.inst
else
  echo "Reusing up-to-date /tmp/repl_step11.inst"
fi

python3 - "$MATHLIB_DIR" "$BODIES" "$SO_HUGE" <<'PY'
import json, os, subprocess, sys, time
mathlib_dir, bodies_path, so_path = sys.argv[1], sys.argv[2], sys.argv[3]
raw = subprocess.check_output(["lake", "env", "env", "-0"], cwd=mathlib_dir)
env = {}
for item in raw.split(b"\0"):
    if b"=" in item:
        k, v = item.split(b"=", 1)
        env[k.decode("utf-8", "surrogateescape")] = v.decode("utf-8", "surrogateescape")
env.pop("LEAN_REPL_CANCEL_FD", None)
env["LEAN_NUM_THREADS"] = "1"
env["MIMALLOC_ALLOW_THP"] = "1"
env["MIMALLOC_ALLOW_LARGE_OS_PAGES"] = "1"
env["MIMALLOC_EAGER_COMMIT"] = "1"
env["MIMALLOC_ARENA_EAGER_COMMIT"] = "1"
env["MIMALLOC_PURGE_DELAY"] = "-1"
env["MIMALLOC_PURGE_DECOMMITS"] = "0"

data = json.load(open(bodies_path))
items = (data["tier_a"] + data["tier_b"]) if isinstance(data, dict) else data
t0 = time.perf_counter()
proc = subprocess.Popen(
    ["taskset", "-c", "2", "/tmp/repl_step11.inst", "--ndjson", "--load-dynlib", so_path],
    cwd=mathlib_dir, env=env, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
    text=True, bufsize=1,
)
assert proc.stdin and proc.stdout
def exch(obj):
    proc.stdin.write(json.dumps(obj) + "\n")
    proc.stdin.flush()
    line = proc.stdout.readline()
    assert line, "EOF from instrumented repl"
    return json.loads(line)

r0 = exch({"cmd": "import Mathlib", "rid": "hdr"})
assert r0.get("env") == 0, r0
ok = 0
for idx, it in enumerate(items):
    r = exch({"cmd": it["body"], "env": 0, "ephemeral": True, "rid": f"t-{idx}"})
    assert r.get("env") == 0 and r.get("rid") == f"t-{idx}", f"bad resp at {idx}: {r}"
    ok += 1
# Also exercise failure_goals path during training so BOLT sees failure_goals hot code
rfg = exch({"cmd": "example : False := by trivial", "env": 0, "ephemeral": True, "infotree": "failure_goals", "rid": "fg"})
assert isinstance(rfg.get("infotree"), list) and len(rfg["infotree"]) == 1, rfg

proc.stdin.close()
rc = proc.wait(timeout=120)
err = proc.stderr.read() if proc.stderr else ""
assert rc == 0, f"instrumented repl rc={rc}, stderr={err[:500]}"
print(f"BOLT training complete: {ok} Tier A+B + failure_goals in {time.perf_counter()-t0:.2f}s (rc=0)")
PY

ls -lh /tmp/repl_step11.fdata
test -s /tmp/repl_step11.fdata

echo "=== [5/6] BOLT optimize -> /tmp/repl_step11.bolt ==="
"$BOLT_BIN" "$CANON_REPL" \
  -o /tmp/repl_step11.bolt \
  -data=/tmp/repl_step11.fdata \
  -reorder-blocks=ext-tsp \
  -reorder-functions=cdsort \
  -split-functions \
  -split-all-cold \
  -split-eh \
  -icf=0 \
  -use-gnu-stack \
  -dyno-stats

echo "=== [6/6] Smoke-test BOLT binary (with cancel_fd + dynlib) & stage /opt/leanhuge/repl + .src_b2b ==="
python3 - "$MATHLIB_DIR" "$SO_HUGE" "$CANON_REPL" <<'PY'
import hashlib, json, os, subprocess, sys
mathlib_dir, so_path, canon_repl = sys.argv[1], sys.argv[2], sys.argv[3]
bolt_path = "/tmp/repl_step11.bolt"

caps = json.loads(subprocess.check_output([bolt_path, "--capabilities", "--load-dynlib", so_path], cwd=mathlib_dir, text=True))
assert caps.get("sync_elab") is True and caps.get("deferred_drop") is True and caps.get("cancel_fd") is True, caps
assert so_path in (caps.get("loaded_dynlibs") or []), caps

raw = subprocess.check_output(["lake", "env", "env", "-0"], cwd=mathlib_dir)
env = {}
for item in raw.split(b"\0"):
    if b"=" in item:
        k, v = item.split(b"=", 1)
        env[k.decode("utf-8", "surrogateescape")] = v.decode("utf-8", "surrogateescape")
env["LEAN_NUM_THREADS"] = "1"
c_r, c_w = os.pipe()
os.set_inheritable(c_r, True)
env["LEAN_REPL_CANCEL_FD"] = str(c_r)
proc = subprocess.Popen(
    [bolt_path, "--ndjson", "--load-dynlib", so_path],
    cwd=mathlib_dir, env=env, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
    text=True, bufsize=1, pass_fds=(c_r,),
)
os.close(c_r)
try:
    def exch(obj):
        proc.stdin.write(json.dumps(obj) + "\n")
        proc.stdin.flush()
        return json.loads(proc.stdout.readline())
    r0 = exch({"cmd": "import Mathlib", "rid": "h0"})
    assert r0.get("env") == 0 and r0.get("rid") == "h0", r0
    r1 = exch({"cmd": "theorem t_smoke : (2 : Nat) + 2 = 4 := by omega", "env": 0, "ephemeral": True, "rid": "s1"})
    assert r1.get("env") == 0 and not r1.get("messages") and not r1.get("sorries"), r1
    r2 = exch({"cmd": "example : False := by trivial", "env": 0, "ephemeral": True, "infotree": "failure_goals", "rid": "s2"})
    assert len(r2.get("infotree") or []) == 1, r2
    rs = exch({"stats": True, "rid": "st"})
    assert rs.get("cmdStatesSize") == 1, rs
finally:
    proc.stdin.close()
    os.close(c_w)
    proc.wait(timeout=10)
err = proc.stderr.read()
assert "warning: cancel fd" not in err and "warning: could not load" not in err, err

h = hashlib.blake2b(digest_size=16)
with open(canon_repl, "rb") as f:
    while chunk := f.read(1024 * 1024):
        h.update(chunk)
digest_hex = h.hexdigest()
open("/tmp/repl_step11.src_b2b", "w").write(digest_hex + "\n")
print(f"BOLT binary smoke-test PASSED! canonical blake2b-16 = {digest_hex}")
PY

# Clean up old prototype files in /opt/leanhuge and atomically stage root-owned /opt/leanhuge/repl + repl.src_b2b
sudo rm -f /opt/leanhuge/repl.bolt /opt/leanhuge/repl_2m_aligned /opt/leanhuge/repl_v3.bolt /opt/leanhuge/repl_v3_nobolt /opt/leanhuge/repl.src_b2b
sudo install -o root -g root -m 0755 /tmp/repl_step11.bolt /opt/leanhuge/repl.tmp
sudo install -o root -g root -m 0644 /tmp/repl_step11.src_b2b /opt/leanhuge/repl.src_b2b.tmp
sudo mv -f /opt/leanhuge/repl.src_b2b.tmp /opt/leanhuge/repl.src_b2b
sudo mv -f /opt/leanhuge/repl.tmp /opt/leanhuge/repl
rm -f /tmp/repl_step11.inst /tmp/repl_step11.fdata /tmp/repl_step11.bolt /tmp/repl_step11.src_b2b

echo "=== /opt/leanhuge final staged contents ==="
ls -lh /opt/leanhuge
df -h /opt/leanhuge
echo "=== STAGE 1 (REPL v3 + BOLT + /opt/leanhuge/repl) COMPLETE ==="
