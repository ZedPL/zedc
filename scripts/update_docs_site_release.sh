#!/usr/bin/env bash
# Channel 16 automated docs site updater for post-Rust pure-Zed releases.
# Updates BOTH:
#   1. The interactive browser playground WASM (`docs/site/wasm/zed_playground.wasm` and
#      the freshly released `docs/site/wasm/zedc-wasm32-wasi.wasm`), AND
#   2. Compiled HTML API docs (`docs/site/api/`) generated via `zedc doc --out` into a
#      temporary staging directory before an atomic swap.
# Also verifies `docs/site/install.{sh,ps1}` remain byte-identical to `packaging/` and
# runs the full `docs/site` `npm test` verification suite.
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/.." && pwd)"
SITE_DIR="$REPO_ROOT/docs/site"
API_DIR="$SITE_DIR/api"
WASM_DIR="$SITE_DIR/wasm"

TAG_NAME=""
ZEDC_BIN=""
WASI_WASM=""
PLAYGROUND_WASM=""
LIBZED_DIR="${ZED_LIBZED_DIR:-$REPO_ROOT/../libzed}"
SKIP_NPM_TEST=0

die() {
  echo "error: $*" >&2
  exit 1
}

API_STAGE=""
API_OLD=""
WASM_TMP=""
cleanup() {
  if [ -n "$WASM_TMP" ] && [ -e "$WASM_TMP" ]; then
    rm -f "$WASM_TMP"
  fi
  if [ -n "$API_STAGE" ] && [ -d "$API_STAGE" ]; then
    rm -rf "$API_STAGE"
  fi
  if [ -n "$API_OLD" ] && [ -d "$API_OLD" ] && [ ! -d "$API_DIR" ]; then
    mv "$API_OLD" "$API_DIR" 2>/dev/null || true
  fi
}
trap cleanup EXIT INT TERM

while [ $# -gt 0 ]; do
  case "$1" in
    --tag) TAG_NAME="$2"; shift 2 ;;
    --zedc-bin) ZEDC_BIN="$2"; shift 2 ;;
    --wasi-wasm) WASI_WASM="$2"; shift 2 ;;
    --playground-wasm) PLAYGROUND_WASM="$2"; shift 2 ;;
    --libzed-dir) LIBZED_DIR="$2"; shift 2 ;;
    --skip-npm-test) SKIP_NPM_TEST=1; shift 1 ;;
    *) die "unknown argument: $1" ;;
  esac
done

[ -n "$TAG_NAME" ] || die "--tag is required (e.g. v0.9.1)"

mkdir -p "$WASM_DIR"

# 1. Update playground WASM artifacts (zero-Rust pure-Zed primary path).
if [ -n "$WASI_WASM" ]; then
  [ -f "$WASI_WASM" ] || die "WASI WASM not found: $WASI_WASM"
  if command -v wasm-validate >/dev/null 2>&1; then
    wasm-validate "$WASI_WASM"
  fi
  WASM_TMP="$(mktemp "$WASM_DIR/.zedc-wasm32-wasi.XXXXXX")"
  cp "$WASI_WASM" "$WASM_TMP"
  mv -f "$WASM_TMP" "$WASM_DIR/zedc-wasm32-wasi.wasm"
  WASM_TMP=""
  echo "==> Staged freshly built WASI compiler at $WASM_DIR/zedc-wasm32-wasi.wasm"
fi

check_playground_abi() {
  local wasm_path="$1"
  node --input-type=module -e '
    import fs from "node:fs";
    import path from "node:path";
    import { pathToFileURL } from "node:url";

    const wasmPath = path.resolve(process.argv[1]);
    const bridgePath = path.resolve(process.argv[2]);
    const bytes = fs.readFileSync(wasmPath);
    const mod = new WebAssembly.Module(bytes);
    const exportsMap = new Map(
      WebAssembly.Module.exports(mod).map((e) => [e.name, e.kind]),
    );
    const requiredFns = ["alloc", "dealloc", "eval_zed", "check_zed", "format_zed"];
    for (const fn of requiredFns) {
      if (exportsMap.get(fn) !== "function") {
        console.error(`Missing or non-function WASM export: ${fn}`);
        process.exit(1);
      }
    }
    if (exportsMap.get("memory") !== "memory") {
      console.error("Missing or non-memory WASM export: memory");
      process.exit(1);
    }

    const { loadPlaygroundCompiler } = await import(pathToFileURL(bridgePath).href);
    const compiler = await loadPlaygroundCompiler(pathToFileURL(wasmPath));

    const formatted = compiler.format("main()->int=1+2;");
    if (!formatted || formatted.ok !== true || typeof formatted.formatted !== "string" || !formatted.formatted.includes("main() -> int = 1 + 2;")) {
      console.error("Playground WASM format_zed round-trip failed:", JSON.stringify(formatted));
      process.exit(1);
    }

    const checked = compiler.check(formatted.formatted);
    if (!checked || checked.ok !== true || !Array.isArray(checked.diagnostics) || checked.diagnostics.length !== 0) {
      console.error("Playground WASM check_zed round-trip failed:", JSON.stringify(checked));
      process.exit(1);
    }

    const evaluated = compiler.evaluate(formatted.formatted);
    if (!evaluated || evaluated.ok !== true || evaluated.value !== "3") {
      console.error("Playground WASM eval_zed round-trip failed:", JSON.stringify(evaluated));
      process.exit(1);
    }
  ' "$wasm_path" "$SITE_DIR/runtime/playground_wasm.js"
}

if [ -n "$PLAYGROUND_WASM" ]; then
  [ -f "$PLAYGROUND_WASM" ] || die "playground WASM not found: $PLAYGROUND_WASM"
  check_playground_abi "$PLAYGROUND_WASM" || die "$PLAYGROUND_WASM failed playground ABI/round-trip validation"
  WASM_TMP="$(mktemp "$WASM_DIR/.zed_playground.XXXXXX")"
  cp "$PLAYGROUND_WASM" "$WASM_TMP"
  mv -f "$WASM_TMP" "$WASM_DIR/zed_playground.wasm"
  WASM_TMP=""
  echo "==> Updated $WASM_DIR/zed_playground.wasm from --playground-wasm"
elif [ -n "$WASI_WASM" ] && check_playground_abi "$WASI_WASM" 2>/dev/null; then
  WASM_TMP="$(mktemp "$WASM_DIR/.zed_playground.XXXXXX")"
  cp "$WASI_WASM" "$WASM_TMP"
  mv -f "$WASM_TMP" "$WASM_DIR/zed_playground.wasm"
  WASM_TMP=""
  echo "==> Updated $WASM_DIR/zed_playground.wasm from unified pure-Zed WASM"
elif [ -n "$ZEDC_BIN" ] && [ -x "$ZEDC_BIN" ] && [ -f "$WASM_DIR/playground_main.zed" ]; then
  echo "==> Building pure-Zed playground WASM via $ZEDC_BIN..."
  WASM_TMP="$(mktemp "$WASM_DIR/.zed_playground.XXXXXX")"
  ZED_S1_VERIFY_LIVE_ZERO=1 "$ZEDC_BIN" build --target wasm32-unknown-unknown --dot-assign \
    "$WASM_DIR/playground_main.zed" -o "$WASM_TMP"
  check_playground_abi "$WASM_TMP" \
    || die "built zed_playground.wasm failed playground ABI/round-trip validation"
  mv -f "$WASM_TMP" "$WASM_DIR/zed_playground.wasm"
  WASM_TMP=""
else
  [ -f "$WASM_DIR/zed_playground.wasm" ] || die "missing $WASM_DIR/zed_playground.wasm"
  check_playground_abi "$WASM_DIR/zed_playground.wasm" \
    || die "existing $WASM_DIR/zed_playground.wasm failed ABI/round-trip validation"
  echo "==> Verified existing $WASM_DIR/zed_playground.wasm (5-export ABI + eval/check/format ok, zero-Rust mode)"
fi

# 2. Generate compiled HTML API docs (`docs/site/api/`) into a staging dir before atomic swap.
if [ -n "$ZEDC_BIN" ]; then
  [ -x "$ZEDC_BIN" ] || die "zedc binary is not executable: $ZEDC_BIN"
  API_STAGE="$(mktemp -d "$SITE_DIR/.api-stage.XXXXXX")"
  mkdir -p "$API_STAGE/prelude" "$API_STAGE/stdlib"

  echo "==> Generating Zed prelude HTML API docs ($API_STAGE/prelude)..."
  ZED_S1_VERIFY_LIVE_ZERO=1 "$ZEDC_BIN" doc --dot-assign --out "$API_STAGE/prelude" "$REPO_ROOT/zed/prelude"

  echo "==> Generating Zed stdlib HTML API docs ($API_STAGE/stdlib)..."
  ZED_S1_VERIFY_LIVE_ZERO=1 "$ZEDC_BIN" doc --dot-assign --out "$API_STAGE/stdlib" "$REPO_ROOT/zed/lib"

  LIBZED_API_LINK=""
  if [ -d "$LIBZED_DIR/src" ]; then
    mkdir -p "$API_STAGE/libzed"
    echo "==> Generating libzed HTML API docs ($API_STAGE/libzed)..."
    ZED_S1_VERIFY_LIVE_ZERO=1 "$ZEDC_BIN" doc --dot-assign --out "$API_STAGE/libzed" "$LIBZED_DIR/src"
    LIBZED_API_LINK='      <li><a href="./libzed/index.html">libzed Standard &amp; ML Library</a></li>'
  elif [ -d "$LIBZED_DIR" ]; then
    mkdir -p "$API_STAGE/libzed"
    echo "==> Generating libzed HTML API docs ($API_STAGE/libzed)..."
    ZED_S1_VERIFY_LIVE_ZERO=1 "$ZEDC_BIN" doc --dot-assign --out "$API_STAGE/libzed" "$LIBZED_DIR"
    LIBZED_API_LINK='      <li><a href="./libzed/index.html">libzed Standard &amp; ML Library</a></li>'
  else
    echo "==> Note: libzed directory not found at $LIBZED_DIR; skipping libzed API docs."
  fi

  if [ ! -f "$API_STAGE/index.html" ]; then
    cat > "$API_STAGE/index.html" <<EOF
<!doctype html>
<html lang="en">
  <head>
    <meta charset="utf-8" />
    <meta name="viewport" content="width=device-width, initial-scale=1" />
    <title>ZedPL API Documentation (${TAG_NAME})</title>
    <link rel="stylesheet" href="../styles.css" />
  </head>
  <body>
    <main class="api-index">
      <h1>ZedPL API Documentation (${TAG_NAME})</h1>
      <p>Compiled HTML API reference generated by <code>zedc doc</code> for release <code>${TAG_NAME}</code>.</p>
      <ul>
        <li><a href="./prelude/index.html">Zed Prelude</a></li>
        <li><a href="./stdlib/index.html">Zed Standard Library</a></li>
${LIBZED_API_LINK}
      </ul>
      <p><a href="../index.html">Back to ZedPL Documentation &amp; Playground</a></p>
    </main>
  </body>
</html>
EOF
  fi

  [ -s "$API_STAGE/index.html" ] || die "staged API index.html missing or empty"
  [ -s "$API_STAGE/prelude/index.html" ] || die "staged prelude API index.html missing or empty"
  [ -s "$API_STAGE/stdlib/index.html" ] || die "staged stdlib API index.html missing or empty"

  if [ -d "$API_DIR" ]; then
    API_OLD="$SITE_DIR/.api-old.$$"
    rm -rf "$API_OLD"
    mv "$API_DIR" "$API_OLD"
    if ! mv "$API_STAGE" "$API_DIR"; then
      mv "$API_OLD" "$API_DIR" || true
      die "failed to swap staged API docs into $API_DIR"
    fi
    API_STAGE=""
    rm -rf "$API_OLD"
    API_OLD=""
  else
    mv "$API_STAGE" "$API_DIR"
    API_STAGE=""
  fi
  ls -la "$API_DIR"
else
  echo "==> --zedc-bin not provided; skipping zedc doc HTML API generation."
fi

# 3. Verify installer byte-identity contract (`docs/site/install.*` == `packaging/install.*`).
echo "==> Verifying docs/site/install.{sh,ps1} byte-identity with packaging/..."
diff -u "$REPO_ROOT/packaging/install.sh" "$SITE_DIR/install.sh"
diff -u "$REPO_ROOT/packaging/install.ps1" "$SITE_DIR/install.ps1"

# 4. Run full docs site test suite.
if [ "$SKIP_NPM_TEST" -eq 0 ]; then
  echo "==> Running docs/site npm test..."
  (cd "$SITE_DIR" && npm test)
fi

echo "==> Channel 16 docs site update & verification completed for ${TAG_NAME}."
