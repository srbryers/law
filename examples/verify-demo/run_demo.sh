#!/usr/bin/env bash
# 30-second self-contained reproducible verification demo for Law.
# Works on macOS and Linux with zero external dependencies (no Z3 required for abi contract).
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
DEMO_DIR="$REPO_ROOT/examples/verify-demo"
LAW_BIN="${LAW_BIN:-}"

if [ -z "$LAW_BIN" ]; then
  if [ -x "$REPO_ROOT/rust/target/release/law" ]; then
    LAW_BIN="$REPO_ROOT/rust/target/release/law"
  elif command -v law >/dev/null 2>&1; then
    LAW_BIN="$(command -v law)"
  else
    echo "Building native Rust law binary..."
    cargo build --release --manifest-path "$REPO_ROOT/rust/Cargo.toml"
    LAW_BIN="$REPO_ROOT/rust/target/release/law"
  fi
fi

TMP_WORK="$(mktemp -d)"
trap 'rm -rf "$TMP_WORK"' EXIT
cp -R "$DEMO_DIR/app" "$TMP_WORK/app"
cp -R "$DEMO_DIR/artifacts" "$TMP_WORK/artifacts"
touch -t 202601010000 "$TMP_WORK/app/src/ledger.ts"
touch -t 202601010001 "$TMP_WORK/artifacts/metrics.json"

assert_fail_contains() {
  local expected="$1"
  shift
  local out
  if out="$("$@" 2>&1)"; then
    echo "ERROR: expected failure containing '$expected', but command passed:" >&2
    echo "$out" >&2
    exit 1
  fi
  echo "$out"
  if ! printf '%s' "$out" | grep -q "$expected"; then
    echo "ERROR: expected failure output to contain '$expected'" >&2
    exit 1
  fi
}

echo "=== 1. Self-verify Law's own source (0 unsafe, 0 external crates, 0 stubs) ==="
"$LAW_BIN" "$REPO_ROOT/specs/law_self.law" --root "$REPO_ROOT"

echo ""
echo "=== 2. Verify clean codebase + anti-vacuity reject controls (expected: PASS) ==="
"$LAW_BIN" "$DEMO_DIR/contract_v1.law" --root "$TMP_WORK/app" --artifacts "$TMP_WORK/artifacts"

echo ""
echo "=== 3. Inject forbidden shortcut call eval(...) (expected: FAIL no_eval) ==="
printf '\nexport const bypass = (s: string) => eval(s);\n' >> "$TMP_WORK/app/src/ledger.ts"
touch -t 202601010001 "$TMP_WORK/app/src/ledger.ts"
touch -t 202601010002 "$TMP_WORK/artifacts/metrics.json"
assert_fail_contains "no_eval" "$LAW_BIN" "$DEMO_DIR/contract_v1.law" --root "$TMP_WORK/app" --artifacts "$TMP_WORK/artifacts"

echo ""
echo "=== 4. Restore clean source, make receipt stale (expected: FAIL fresh_after) ==="
cp "$DEMO_DIR/app/src/ledger.ts" "$TMP_WORK/app/src/ledger.ts"
touch -t 202601010003 "$TMP_WORK/app/src/ledger.ts"
touch -t 202601010001 "$TMP_WORK/artifacts/metrics.json"
assert_fail_contains "stale artifact" "$LAW_BIN" "$DEMO_DIR/contract_v1.law" --root "$TMP_WORK/app" --artifacts "$TMP_WORK/artifacts"

echo ""
echo "=== 5. Try weakening ratchet (>= 40 -> >= 10) via --against (expected: FAIL monotonic) ==="
touch -t 202601010004 "$TMP_WORK/artifacts/metrics.json"
assert_fail_contains "monotonic tests_passed" "$LAW_BIN" "$DEMO_DIR/contract_v2_weakened.law" --against "$DEMO_DIR/contract_v1.law" --root "$TMP_WORK/app" --artifacts "$TMP_WORK/artifacts"

echo ""
echo "PASS: all 5 verifiable checks behaved exactly as specified."
