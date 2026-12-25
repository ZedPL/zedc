#!/usr/bin/env bash
# Channel 16 automated docs site updater for post-Rust pure-Zed releases.
# Updates BOTH:
#   1. The interactive browser playground WASM (`docs/site/wasm/zed_playground.wasm` and
#      the freshly released `docs/site/wasm/zedc-wasm32-wasi.wasm`), AND
#   2. Compiled HTML API docs (`docs/site/api/`) generated via `zedc doc --out` into a
#      temporary staging directory and validated (indexes + relative links/anchors) before
#      an atomic swap.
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
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM
trap cleanup EXIT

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

# Shared D1 validator imported directly from docs/site/runtime/playground_wasm.js:
# verifies memory + all 5 function exports (alloc, dealloc, eval_zed, check_zed, format_zed)
# with exact export kinds, instantiates, and runs format + check + evaluate smoke tests.
check_playground_abi() {
  local wasm_path="$1"
  node --input-type=module -e '
    import path from "node:path";
    import { pathToFileURL } from "node:url";

    const wasmPath = path.resolve(process.argv[1]);
    const bridgePath = path.resolve(process.argv[2]);
    const { validatePlaygroundWasmArtifact } = await import(pathToFileURL(bridgePath).href);
    await validatePlaygroundWasmArtifact(pathToFileURL(wasmPath));
  ' "$wasm_path" "$SITE_DIR/runtime/playground_wasm.js"
}

# D2 validator: checks required API indexes, verifies every relative href/src and local #anchor,
# blocks unsafe URI schemes and stale Rust/host paths, and confirms Playground back-links before
# atomically replacing docs/site/api/ (or when auditing existing docs/site/api/).
validate_staged_api_docs() {
  local stage_dir="$1"
  local has_libzed="$2"
  local mode="${3:-staged}"
  node --input-type=module -e '
    import fs from "node:fs";
    import path from "node:path";

    const stageDir = path.resolve(process.argv[1]);
    const siteDir = path.resolve(process.argv[2]);
    const hasLibzed = process.argv[3] === "1";
    const mode = process.argv[4] || "staged";

    const requiredIndexes = mode === "staged"
      ? ["index.html", "prelude/index.html", "stdlib/index.html"]
      : ["index.html"];
    if (mode === "staged" && hasLibzed) requiredIndexes.push("libzed/index.html");
    const errors = [];
    for (const rel of requiredIndexes) {
      const full = path.join(stageDir, rel);
      if (!fs.existsSync(full) || fs.statSync(full).size === 0) {
        errors.push(`staged API index missing or empty: ${rel}`);
      }
    }

    const htmlFiles = [];
    const walk = (dir) => {
      for (const ent of fs.readdirSync(dir, { withFileTypes: true })) {
        const full = path.join(dir, ent.name);
        if (ent.isDirectory()) walk(full);
        else if (ent.name.endsWith(".html")) htmlFiles.push(full);
      }
    };
    if (fs.existsSync(stageDir)) walk(stageDir);

    const idsByFile = new Map();
    const refsByFile = new Map();
    const idRe = /\bid\s*=\s*"([^"]+)"/gi;
    const refRe = /<(?:a|link|script|img)\b[^>]*(?:\bhref|\bsrc)\s*=\s*"([^"]*)"/gi;
    const staleRustRe = /(?:crates\/zed(?:c|-)|target\/(?:release|debug)\/|cargo\s+(?:build|run|test)|\/(?:home|working_dir)\/)/i;
    const symLinkRe = /<a\b[^>]*\bclass="[^"]*\b(?:doc-sym-link|zed-doc-link)\b[^"]*"[^>]*\bhref="/i;
    let totalSymLinks = 0;

    for (const file of htmlFiles) {
      const relSrc = path.relative(stageDir, file).split(path.sep).join("/");
      const txt = fs.readFileSync(file, "utf8");
      if (staleRustRe.test(txt)) {
        errors.push(`${relSrc}: stale Rust or host path detected`);
      }
      if (symLinkRe.test(txt)) totalSymLinks += 1;
      const ids = new Set();
      for (const m of txt.matchAll(idRe)) ids.add(m[1]);
      idsByFile.set(file, ids);
      const refs = [];
      for (const m of txt.matchAll(refRe)) refs.push(m[1]);
      refsByFile.set(file, refs);
    }

    const rootIndexPath = path.join(stageDir, "index.html");
    if (refsByFile.has(rootIndexPath)) {
      const rootRefs = refsByFile.get(rootIndexPath);
      if (!rootRefs.some((r) => r === "../index.html" || r.startsWith("../index.html#"))) {
        errors.push("index.html: missing link back to Playground (../index.html)");
      }
      if (mode === "staged" && hasLibzed && !rootRefs.includes("./libzed/index.html")) {
        errors.push("index.html: missing ./libzed/index.html link");
      }
    }
    if (mode === "existing" && totalSymLinks === 0) {
      errors.push("existing docs/site/api/ contains 0 clickable [symbol] doc-sym-link hyperlinks");
    }

    for (const [file, refs] of refsByFile.entries()) {
      const relSrc = path.relative(stageDir, file).split(path.sep).join("/");
      const fileDir = path.dirname(file);
      for (const rawRef of refs) {
        const low = rawRef.trim().toLowerCase();
        if (!low) {
          errors.push(`${relSrc}: empty href/src attribute`);
          continue;
        }
        if (low.startsWith("javascript:") || low.startsWith("vbscript:") || low.startsWith("data:")) {
          errors.push(`${relSrc}: unsafe URI scheme in ${rawRef}`);
          continue;
        }
        if (low.startsWith("http://") || low.startsWith("https://") || low.startsWith("mailto:")) {
          continue;
        }
        const hashIdx = rawRef.indexOf("#");
        const pathPart = hashIdx >= 0 ? rawRef.slice(0, hashIdx) : rawRef;
        const fragPart = hashIdx >= 0 ? rawRef.slice(hashIdx + 1) : "";
        if (!pathPart) {
          if (fragPart && !idsByFile.get(file).has(fragPart)) {
            errors.push(`${relSrc}: broken same-page anchor #${fragPart}`);
          }
          continue;
        }
        let target = path.resolve(fileDir, pathPart);
        const relToStage = path.relative(stageDir, target);
        if (relToStage.startsWith("..")) {
          // Links escaping docs/site/api/ (e.g. ../styles.css, ../index.html) resolve against docs/site/.
          const postSwapDir = path.join(siteDir, "api", path.relative(stageDir, fileDir));
          target = path.resolve(postSwapDir, pathPart);
        }
        if (!fs.existsSync(target)) {
          errors.push(`${relSrc}: broken relative link ${rawRef} (missing ${target})`);
          continue;
        }
        if (fragPart && target.endsWith(".html")) {
          let targetIds = idsByFile.get(target);
          if (!targetIds) {
            targetIds = new Set();
            for (const m of fs.readFileSync(target, "utf8").matchAll(idRe)) targetIds.add(m[1]);
            idsByFile.set(target, targetIds);
          }
          if (!targetIds.has(fragPart)) {
            errors.push(`${relSrc}: broken cross-page anchor ${rawRef}`);
          }
        }
      }
    }

    if (errors.length > 0) {
      for (const e of errors.slice(0, 40)) console.error(`API_STAGE_VALIDATION_FAIL: ${e}`);
      process.exit(1);
    }
  ' "$stage_dir" "$SITE_DIR" "$has_libzed" "$mode"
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
  ZED_S1_VERIFY_LIVE_ZERO=1 "$ZEDC_BIN" build --target wasm32-standalone --dot-assign \
    "$WASM_DIR/playground_main.zed" -o "$WASM_TMP"
  check_playground_abi "$WASM_TMP" \
    || die "built zed_playground.wasm failed playground ABI/round-trip validation"
  mv -f "$WASM_TMP" "$WASM_DIR/zed_playground.wasm"
  WASM_TMP=""
else
  [ -f "$WASM_DIR/zed_playground.wasm" ] || die "missing $WASM_DIR/zed_playground.wasm"
  check_playground_abi "$WASM_DIR/zed_playground.wasm" \
    || die "existing $WASM_DIR/zed_playground.wasm failed ABI/round-trip validation"
  echo "==> Verified existing $WASM_DIR/zed_playground.wasm (memory + 5-fn ABI + eval/check/format ok, zero-Rust mode)"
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
  HAS_LIBZED=0
  if [ -d "$LIBZED_DIR/src" ]; then
    mkdir -p "$API_STAGE/libzed"
    echo "==> Generating libzed HTML API docs ($API_STAGE/libzed)..."
    ZED_S1_VERIFY_LIVE_ZERO=1 "$ZEDC_BIN" doc --dot-assign --out "$API_STAGE/libzed" "$LIBZED_DIR/src"
    LIBZED_API_LINK='      <li><a href="./libzed/index.html">libzed Standard &amp; ML Library</a></li>'
    HAS_LIBZED=1
  elif [ -d "$LIBZED_DIR" ]; then
    mkdir -p "$API_STAGE/libzed"
    echo "==> Generating libzed HTML API docs ($API_STAGE/libzed)..."
    ZED_S1_VERIFY_LIVE_ZERO=1 "$ZEDC_BIN" doc --dot-assign --out "$API_STAGE/libzed" "$LIBZED_DIR"
    LIBZED_API_LINK='      <li><a href="./libzed/index.html">libzed Standard &amp; ML Library</a></li>'
    HAS_LIBZED=1
  else
    echo "==> Note: libzed directory not found at $LIBZED_DIR; skipping libzed API docs."
  fi

  if [ ! -f "$API_STAGE/index.html" ]; then
    SAFE_TAG="${TAG_NAME//&/&amp;}"
    SAFE_TAG="${SAFE_TAG//</&lt;}"
    SAFE_TAG="${SAFE_TAG//>/&gt;}"
    SAFE_TAG="${SAFE_TAG//\"/&quot;}"
    cat > "$API_STAGE/index.html" <<EOF
<!doctype html>
<html lang="en">
  <head>
    <meta charset="utf-8" />
    <meta name="viewport" content="width=device-width, initial-scale=1" />
    <title>ZedPL API Documentation (${SAFE_TAG})</title>
    <link rel="stylesheet" href="../styles.css" />
  </head>
  <body>
    <main class="api-index">
      <h1>ZedPL API Documentation (${SAFE_TAG})</h1>
      <p>Compiled HTML API reference generated by <code>zedc doc</code> for release <code>${SAFE_TAG}</code>.</p>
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

  echo "==> Validating staged API indexes and relative links before atomic swap..."
  validate_staged_api_docs "$API_STAGE" "$HAS_LIBZED" "staged" \
    || die "staged API docs failed index/link validation; existing $API_DIR untouched"

  if [ -d "$API_DIR" ]; then
    API_OLD="$SITE_DIR/.api-old.$$.${RANDOM:-0}"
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
  echo "==> --zedc-bin not provided; verifying existing $API_DIR..."
  validate_staged_api_docs "$API_DIR" 0 "existing" \
    || die "existing $API_DIR failed link/hygiene validation"
fi

# 3. Verify installer byte-identity contract (`docs/site/install.*` == `packaging/install.*`).
echo "==> Verifying docs/site/install.{sh,ps1} byte-identity with packaging/..."
cmp -s "$REPO_ROOT/packaging/install.sh" "$SITE_DIR/install.sh" \
  || { diff -u "$REPO_ROOT/packaging/install.sh" "$SITE_DIR/install.sh"; exit 1; }
cmp -s "$REPO_ROOT/packaging/install.ps1" "$SITE_DIR/install.ps1" \
  || { diff -u "$REPO_ROOT/packaging/install.ps1" "$SITE_DIR/install.ps1"; exit 1; }

# 4. Run full docs site test suite.
if [ "$SKIP_NPM_TEST" -eq 0 ]; then
  echo "==> Running docs/site npm test..."
  (cd "$SITE_DIR" && npm test)
fi

echo "==> Channel 16 docs site update & verification completed for ${TAG_NAME}."
