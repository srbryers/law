#!/usr/bin/env bash
# Law v2 Stop hook — fails closed if any contract obligation, freshness check, or anti-vacuity reject fails.
set -euo pipefail

ROOT="${LAW_ROOT:-$(git rev-parse --show-toplevel 2>/dev/null || pwd)}"
CONTRACT="${LAW_CONTRACT:-$ROOT/contract.law}"
ARTIFACTS="${LAW_ARTIFACTS:-}"
AGAINST="${LAW_AGAINST:-}"

if [[ ! -f "$CONTRACT" ]]; then
  echo "[law-stop-hook] contract not found: $CONTRACT" >&2
  exit 2
fi

LAW_BIN="${LAW_BIN:-$(command -v law 2>/dev/null || true)}"
if [[ -z "$LAW_BIN" || ! -x "$LAW_BIN" ]]; then
  echo "[law-stop-hook] law binary not found on PATH." >&2
  exit 2
fi

ARGS=("$CONTRACT" --root "$ROOT")
if [[ -n "$ARTIFACTS" ]]; then
  ARGS+=(--artifacts "$ARTIFACTS")
fi
if [[ -n "$AGAINST" ]]; then
  ARGS+=(--against "$AGAINST")
fi

if ! "$LAW_BIN" "${ARGS[@]}"; then
  echo "[law-stop-hook] BLOCKED: contract check failed. Fix the defect before finishing." >&2
  exit 2
fi
