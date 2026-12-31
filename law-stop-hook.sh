#!/usr/bin/env bash
# Law v2 Stop hook — fails closed if any contract obligation, freshness check, or anti-vacuity reject fails.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="${LAW_ROOT:-$(git rev-parse --show-toplevel 2>/dev/null || pwd)}"
CONTRACT="${LAW_CONTRACT:-}"
ARTIFACTS="${LAW_ARTIFACTS:-}"
AGAINST="${LAW_AGAINST:-}"

if [[ -z "$CONTRACT" ]]; then
  if compgen -G "$ROOT/specs/*.law" >/dev/null 2>&1; then
    CONTRACT="$ROOT/specs"
  elif [[ -f "$ROOT/contract.law" ]]; then
    CONTRACT="$ROOT/contract.law"
  else
    echo "[law-stop-hook] contract not found (checked specs/*.law and contract.law under $ROOT)" >&2
    exit 2
  fi
fi

if [[ ! -e "$CONTRACT" ]]; then
  echo "[law-stop-hook] contract not found: $CONTRACT" >&2
  exit 2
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
  echo "[law-stop-hook] law binary not found on PATH or standard locations." >&2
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
