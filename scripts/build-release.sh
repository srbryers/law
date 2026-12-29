#!/usr/bin/env bash
# Build a reproducible native release archive of `law` with SHA-256 checksums.
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
OUT_DIR="${LAW_RELEASE_OUT:-/tmp/law-release}"
TARGET_DIR="${CARGO_TARGET_DIR:-$REPO_ROOT/rust/target}"
VERSION="$(sed -n 's/^version = "\([^"]*\)"/\1/p' "$REPO_ROOT/rust/Cargo.toml" | head -n 1)"
OS_NAME="$(uname -s | tr '[:upper:]' '[:lower:]')"
ARCH_NAME="$(uname -m)"
STAGE="$OUT_DIR/law-${VERSION}-${OS_NAME}-${ARCH_NAME}"

mkdir -p "$OUT_DIR"
rm -rf "$STAGE"
mkdir -p "$STAGE/docs" "$STAGE/examples"

echo "[build-release] Running Rust unit tests..."
CARGO_TARGET_DIR="$TARGET_DIR" cargo test --manifest-path "$REPO_ROOT/rust/Cargo.toml"

echo "[build-release] Building native release binary..."
CARGO_TARGET_DIR="$TARGET_DIR" cargo build --release --manifest-path "$REPO_ROOT/rust/Cargo.toml"

BIN="$TARGET_DIR/release/law"
install -m 755 "$BIN" "$STAGE/law"
install -m 755 "$REPO_ROOT/law-stop-hook.sh" "$STAGE/law-stop-hook.sh"
install -m 755 "$REPO_ROOT/law-session-hook.sh" "$STAGE/law-session-hook.sh"
install -m 644 "$REPO_ROOT/README.md" "$STAGE/README.md"
install -m 644 "$REPO_ROOT/LICENSE" "$STAGE/LICENSE"
install -m 644 "$REPO_ROOT/docs/law-v2-contracts.md" "$STAGE/docs/law-v2-contracts.md"
install -m 644 "$REPO_ROOT/examples/pipeline_v1.law" "$STAGE/examples/pipeline_v1.law"
install -m 644 "$REPO_ROOT/examples/pipeline_v2.law" "$STAGE/examples/pipeline_v2.law"

ARCHIVE="$OUT_DIR/law-${VERSION}-${OS_NAME}-${ARCH_NAME}.tar.gz"
tar -C "$OUT_DIR" -czf "$ARCHIVE" "law-${VERSION}-${OS_NAME}-${ARCH_NAME}"

if command -v shasum >/dev/null 2>&1; then
  (cd "$OUT_DIR" && shasum -a 256 "$(basename "$ARCHIVE")" > SHA256SUMS)
else
  (cd "$OUT_DIR" && sha256sum "$(basename "$ARCHIVE")" > SHA256SUMS)
fi

echo "[build-release] Built: $ARCHIVE ($(stat -f '%z' "$BIN" 2>/dev/null || stat -c '%s' "$BIN") bytes binary)"
cat "$OUT_DIR/SHA256SUMS"
