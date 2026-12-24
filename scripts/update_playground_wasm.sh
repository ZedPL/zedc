#!/usr/bin/env bash
# Rebuilds the live browser playground WebAssembly compiler (`docs/site/wasm/zed_playground.wasm`)
# from the current repository source and verifies the entire `docs/site` test suite.
#
# Run automatically on every `v*` release (`.github/workflows/release.yml`) so the
# zedpl.org interactive playground always runs the latest released version of `zedc`.
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/.." && pwd)"
SITE_DIR="$REPO_ROOT/docs/site"
PLAYGROUND_CRATE="$SITE_DIR/wasm/playground_crate"
OUT_WASM="$SITE_DIR/wasm/zed_playground.wasm"

VERSION="${1:-}"
if [ -n "$VERSION" ]; then
  CLEAN_VER="${VERSION#v}"
  if [ -f "$PLAYGROUND_CRATE/Cargo.toml" ]; then
    python3 -c '
import pathlib, re, sys
p = pathlib.Path(sys.argv[1])
v = sys.argv[2]
txt = p.read_text()
txt2 = re.sub(r"(?m)^version\s*=\s*\"[^\"]+\"", f"version = \"{v}\"", txt, count=1)
p.write_text(txt2)
' "$PLAYGROUND_CRATE/Cargo.toml" "$CLEAN_VER"
  fi
fi

if [ -f "$PLAYGROUND_CRATE/Cargo.toml" ]; then
  echo "==> Rebuilding $OUT_WASM from $PLAYGROUND_CRATE (wasm32-unknown-unknown --release)..."
  cargo build \
    --manifest-path "$PLAYGROUND_CRATE/Cargo.toml" \
    --target wasm32-unknown-unknown \
    --release
  BUILT_WASM="$PLAYGROUND_CRATE/target/wasm32-unknown-unknown/release/zed_playground_wasm.wasm"
  if [ ! -f "$BUILT_WASM" ]; then
    BUILT_WASM="$(find "$PLAYGROUND_CRATE" "$REPO_ROOT/build" -name 'zed_playground_wasm.wasm' 2>/dev/null | head -n 1 || true)"
  fi
  if [ -z "$BUILT_WASM" ] || [ ! -f "$BUILT_WASM" ]; then
    echo "error: zed_playground_wasm.wasm not found after build" >&2
    exit 1
  fi
  cp "$BUILT_WASM" "$OUT_WASM"
  rm -rf --one-file-system --preserve-root=all "$PLAYGROUND_CRATE/target"
else
  echo "error: pure-Zed playground wasm build entrypoint not configured yet" >&2
  exit 1
fi

ls -lh "$OUT_WASM"
echo "==> Verifying docs/site test suite against rebuilt $OUT_WASM..."
(cd "$SITE_DIR" && npm test)
echo "==> Doc playground updated and verified successfully."
