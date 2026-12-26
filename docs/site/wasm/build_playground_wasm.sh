#!/usr/bin/env bash
# Pure-Zed browser playground WASM builder & end-to-end ABI verifier
# (`docs/site/wasm/build_playground_wasm.sh`).
#
# Compiles `docs/site/wasm/playground_main.zed` using `/tmp/stage2_latest` (or `--zedc <path>`),
# validates WebAssembly structure (`wasm-validate` if installed), runs the real Node.js
# `WebAssembly.instantiate` E2E test suite (`docs/site/runtime/test_playground_wasm_e2e.mjs`),
# and atomically promotes the verified `.wasm` only after every check passes.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../../.." && pwd)"
WASM_DIR="$SCRIPT_DIR"
ENTRY_ZED="$WASM_DIR/playground_main.zed"
E2E_TEST="$REPO_ROOT/docs/site/runtime/test_playground_wasm_e2e.mjs"

ZEDC="${ZEDC:-/tmp/stage2_latest}"
OUT_WASM="$WASM_DIR/zed_playground.wasm"
SKIP_E2E=0
CHECK_ONLY=0

usage() {
  cat <<'EOF'
Usage: docs/site/wasm/build_playground_wasm.sh [OPTIONS]

Compiles docs/site/wasm/playground_main.zed to a standalone browser WebAssembly module
and verifies all 6 required ABI exports (memory, alloc, dealloc, eval_zed, check_zed,
format_zed) end-to-end in Node.js before promoting the output binary.

Options:
  --zedc <path>   Compiler binary to invoke (default: $ZEDC or /tmp/stage2_latest)
  --out <path>    Output .wasm path (default: docs/site/wasm/zed_playground.wasm)
  --check-only    Only run fmt --check and check across docs/site/wasm/*.zed
  --skip-e2e      Skip Node.js test_playground_wasm_e2e.mjs verification
  -h, --help      Show this help message and exit
EOF
}

die() {
  echo "error: $*" >&2
  exit 1
}

while [ "$#" -gt 0 ]; do
  case "$1" in
    --zedc)
      [ "$#" -ge 2 ] || die "--zedc requires a path"
      ZEDC="$2"
      shift 2
      ;;
    --out)
      [ "$#" -ge 2 ] || die "--out requires a path"
      OUT_WASM="$2"
      shift 2
      ;;
    --check-only)
      CHECK_ONLY=1
      shift
      ;;
    --skip-e2e)
      SKIP_E2E=1
      shift
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    *)
      die "unknown option '$1' (use --help)"
      ;;
  esac
done

[ -x "$ZEDC" ] || die "compiler binary not found or not executable: $ZEDC"
[ -f "$ENTRY_ZED" ] || die "missing playground entrypoint: $ENTRY_ZED"

echo "==> Checking formatting and static semantics of docs/site/wasm/*.zed via $ZEDC"
for zf in "$WASM_DIR"/*.zed; do
  [ -f "$zf" ] || continue
  "$ZEDC" fmt --check "$zf"
  "$ZEDC" check "$zf"
done

if [ "$CHECK_ONLY" -eq 1 ]; then
  echo "PLAYGROUND_ZED_CHECK_OK"
  exit 0
fi

STAGE_DIR="$(mktemp -d "${TMPDIR:-/tmp}/zed_pg_wasm_build.XXXXXX")"
cleanup() {
  if [ -n "${STAGE_DIR:-}" ] && [ -d "$STAGE_DIR" ]; then
    rm -rf "$STAGE_DIR"
  fi
}
trap cleanup EXIT

STAGED_WASM="$STAGE_DIR/zed_playground.wasm"
ERR_STANDALONE="$STAGE_DIR/standalone.err"
ERR_EMIT="$STAGE_DIR/emit_wasm.err"
BUILT_MODE=""

echo "==> Compiling $ENTRY_ZED -> $STAGED_WASM via $ZEDC"
if "$ZEDC" build --target wasm32-standalone --standalone --dot-assign \
  "$ENTRY_ZED" -o "$STAGED_WASM" 2>"$ERR_STANDALONE" && [ -s "$STAGED_WASM" ]; then
  BUILT_MODE="build --target wasm32-standalone --standalone"
elif rm -f "$STAGED_WASM" \
  && "$ZEDC" emit-wasm "$ENTRY_ZED" "$STAGED_WASM" 2>"$ERR_EMIT" && [ -s "$STAGED_WASM" ]; then
  BUILT_MODE="emit-wasm"
else
  echo "error: failed to compile $ENTRY_ZED to standalone WebAssembly using $ZEDC" >&2
  if [ -s "$ERR_STANDALONE" ]; then
    echo "--- build --target wasm32-standalone stderr ---" >&2
    cat "$ERR_STANDALONE" >&2
  fi
  if [ -s "$ERR_EMIT" ]; then
    echo "--- emit-wasm stderr ---" >&2
    cat "$ERR_EMIT" >&2
  fi
  exit 1
fi

echo "==> Emitted staged WASM via '$BUILT_MODE' ($(wc -c < "$STAGED_WASM" | tr -d ' ') bytes)"

if command -v wasm-validate >/dev/null 2>&1; then
  echo "==> Running wasm-validate on $STAGED_WASM"
  wasm-validate "$STAGED_WASM"
fi

if [ "$SKIP_E2E" -eq 0 ]; then
  [ -f "$E2E_TEST" ] || die "missing Node.js E2E test: $E2E_TEST"
  echo "==> Verifying all 6 browser ABI exports end-to-end in Node.js"
  node "$E2E_TEST" --wasm "$STAGED_WASM"
fi

mkdir -p "$(dirname "$OUT_WASM")"
chmod 0644 "$STAGED_WASM"
mv -f "$STAGED_WASM" "$OUT_WASM"
echo "==> Promoted verified playground WASM to $OUT_WASM"
