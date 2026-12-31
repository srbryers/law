#!/usr/bin/env bash
# Law v2 SessionStart hook — prints locked contract rules before an agent's first edit.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="${LAW_ROOT:-$(git rev-parse --show-toplevel 2>/dev/null || pwd)}"
CONTRACT="${LAW_CONTRACT:-}"
ARTIFACTS="${LAW_ARTIFACTS:-}"

if [[ -z "$CONTRACT" ]]; then
  if compgen -G "$ROOT/specs/*.law" >/dev/null 2>&1; then
    CONTRACT="$ROOT/specs"
  elif [[ -f "$ROOT/contract.law" ]]; then
    CONTRACT="$ROOT/contract.law"
  else
    exit 0
  fi
fi

if [[ ! -e "$CONTRACT" ]]; then
  exit 0
fi

LAW_BIN="${LAW_BIN:-}"
if [[ -z "$LAW_BIN" || ! -x "$LAW_BIN" ]]; then
  LAW_BIN=""
  for cand in \
    "$(command -v law 2>/dev/null || true)" \
    "/opt/homebrew/bin/law" \
    "$HOME/bin/law" \
    "$SCRIPT_DIR/law" \
    "$HOME/.cache/universal-laws-target/release/law" \
    "$SCRIPT_DIR/rust/target/release/law"; do
    if [[ -n "$cand" && -x "$cand" ]]; then
      LAW_BIN="$cand"
      break
    fi
  done
fi
if [[ -z "$LAW_BIN" ]]; then
  exit 0
fi

ARGS=(brief "$CONTRACT" --root "$ROOT")
if [[ -n "$ARTIFACTS" && -d "$ARTIFACTS" ]]; then
  ARGS+=(--artifacts "$ARTIFACTS")
fi
exec "$LAW_BIN" "${ARGS[@]}"
