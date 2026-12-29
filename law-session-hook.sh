#!/usr/bin/env bash
# Law v2 SessionStart hook — prints locked contract rules before an agent's first edit.
set -euo pipefail

ROOT="${LAW_ROOT:-$(git rev-parse --show-toplevel 2>/dev/null || pwd)}"
CONTRACT="${LAW_CONTRACT:-$ROOT/contract.law}"
ARTIFACTS="${LAW_ARTIFACTS:-}"

if [[ ! -f "$CONTRACT" ]]; then
  exit 0
fi

LAW_BIN="${LAW_BIN:-$(command -v law 2>/dev/null || true)}"
if [[ -z "$LAW_BIN" || ! -x "$LAW_BIN" ]]; then
  exit 0
fi

ARGS=(brief "$CONTRACT" --root "$ROOT")
if [[ -n "$ARTIFACTS" && -d "$ARTIFACTS" ]]; then
  ARGS+=(--artifacts "$ARTIFACTS")
fi
exec "$LAW_BIN" "${ARGS[@]}"
