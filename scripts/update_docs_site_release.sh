#!/usr/bin/env bash
# Channel 16 automated docs site updater for post-Rust pure-Zed releases.
# Updates BOTH atomically (staging everything into temporary destinations and validating
# ABI + indexes + relative links/anchors + installer parity BEFORE swapping):
#   1. The interactive browser playground WASM (`docs/site/wasm/zed_playground.wasm` and
#      the freshly released `docs/site/wasm/zedc-wasm32-wasi.wasm`), AND
#   2. Compiled HTML API docs (`docs/site/api/`) generated via `scripts/build_api_docs.sh`
#      (or a compatible `zedc doc --out` producer) into a temporary staging directory.
# Also verifies `docs/site/install.{sh,ps1}` remain byte-identical to `packaging/` and
# runs the full `docs/site` `npm test` verification suite.
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/.." && pwd)"
SITE_DIR="$REPO_ROOT/docs/site"
BUILD_API_DOCS_SCRIPT="${ZED_BUILD_API_DOCS_SCRIPT:-$REPO_ROOT/scripts/build_api_docs.sh}"

TAG_NAME=""
ZEDC_BIN=""
WASI_WASM=""
PLAYGROUND_WASM=""
LIBZED_DIR="${ZED_LIBZED_DIR:-}"
LIBZED_DIR_EXPLICIT=0
if [ -n "$LIBZED_DIR" ]; then
  LIBZED_DIR_EXPLICIT=1
fi
DOC_GENERATOR="auto"
SKIP_NPM_TEST=0

die() {
  echo "error: $*" >&2
  exit 1
}

API_STAGE=""
API_OLD=""
WASI_WASM_STAGE=""
WASI_WASM_OLD=""
PG_WASM_STAGE=""
PG_WASM_STAGE_DIR=""
PG_WASM_OLD=""
PG_STANDALONE_ERR_LOG=""
PG_FALLBACK_ERR_LOG=""
LEGACY_BOOTSTRAP_ZEDC=0
DOC_ERR_LOG=""
COMMIT_COMPLETE=0

cleanup() {
  if [ -n "$DOC_ERR_LOG" ] && [ -e "$DOC_ERR_LOG" ]; then
    rm -f "$DOC_ERR_LOG"
  fi
  if [ -n "$PG_STANDALONE_ERR_LOG" ] && [ -e "$PG_STANDALONE_ERR_LOG" ]; then
    rm -f "$PG_STANDALONE_ERR_LOG"
  fi
  if [ -n "$PG_FALLBACK_ERR_LOG" ] && [ -e "$PG_FALLBACK_ERR_LOG" ]; then
    rm -f "$PG_FALLBACK_ERR_LOG"
  fi
  if [ -n "$WASI_WASM_STAGE" ] && [ -e "$WASI_WASM_STAGE" ]; then
    rm -f "$WASI_WASM_STAGE"
  fi
  if [ -n "$PG_WASM_STAGE" ] && [ -e "$PG_WASM_STAGE" ]; then
    rm -f "$PG_WASM_STAGE"
  fi
  if [ -n "$PG_WASM_STAGE_DIR" ] && [ -d "$PG_WASM_STAGE_DIR" ]; then
    rm -rf "$PG_WASM_STAGE_DIR"
  fi
  if [ -n "$API_STAGE" ] && [ -d "$API_STAGE" ]; then
    rm -rf "$API_STAGE"
  fi
  if [ "$COMMIT_COMPLETE" -eq 0 ]; then
    if [ -n "$PG_WASM_OLD" ] && [ -f "$PG_WASM_OLD" ]; then
      mv -f "$PG_WASM_OLD" "$WASM_DIR/zed_playground.wasm" 2>/dev/null || true
    fi
    if [ -n "$WASI_WASM_OLD" ] && [ -f "$WASI_WASM_OLD" ]; then
      mv -f "$WASI_WASM_OLD" "$WASM_DIR/zedc-wasm32-wasi.wasm" 2>/dev/null || true
    fi
    if [ -n "$API_OLD" ] && [ -d "$API_OLD" ]; then
      local api_failed=""
      if [ -d "$API_DIR" ]; then
        api_failed="$SITE_DIR/.api-failed.$$.${RANDOM:-0}"
        mv "$API_DIR" "$api_failed" 2>/dev/null || true
      fi
      if [ ! -d "$API_DIR" ]; then
        mv "$API_OLD" "$API_DIR" 2>/dev/null || true
      fi
      if [ -n "$api_failed" ] && [ -d "$api_failed" ]; then
        rm -rf "$api_failed" 2>/dev/null || true
      fi
    fi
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
    --libzed-dir) LIBZED_DIR="$2"; LIBZED_DIR_EXPLICIT=1; shift 2 ;;
    --site-dir) SITE_DIR="$2"; shift 2 ;;
    --doc-generator) DOC_GENERATOR="$2"; shift 2 ;;
    --skip-npm-test) SKIP_NPM_TEST=1; shift 1 ;;
    *) die "unknown argument: $1" ;;
  esac
done

case "$DOC_GENERATOR" in
  auto|build-api-docs|zedc-doc) ;;
  *) die "unknown --doc-generator value: $DOC_GENERATOR (expected auto|build-api-docs|zedc-doc)" ;;
esac

[ -n "$TAG_NAME" ] || die "--tag is required (e.g. v0.9.1)"
[ -d "$SITE_DIR" ] || die "site directory not found: $SITE_DIR"

if [ "$LIBZED_DIR_EXPLICIT" -eq 0 ]; then
  if [ -d "$REPO_ROOT/../libzed" ]; then
    LIBZED_DIR="$REPO_ROOT/../libzed"
  else
    REAL_HOME=""
    if command -v getent >/dev/null 2>&1; then
      REAL_HOME="$(getent passwd "$(id -un)" 2>/dev/null | cut -d: -f6 || true)"
    fi
    if [ -n "${HOME:-}" ] && [ -d "$HOME/Work/libzed" ]; then
      LIBZED_DIR="$HOME/Work/libzed"
    elif [ -n "$REAL_HOME" ] && [ -d "$REAL_HOME/Work/libzed" ]; then
      LIBZED_DIR="$REAL_HOME/Work/libzed"
    else
      LIBZED_DIR="$REPO_ROOT/../libzed"
    fi
  fi
fi

API_DIR="$SITE_DIR/api"
WASM_DIR="$SITE_DIR/wasm"
mkdir -p "$WASM_DIR"

# Zero-dependency WebAssembly binary validator: verifies exact `\0asm\x01\x00\x00\x00`
# magic+version header, strict section framing (valid section IDs, LEB128 u32 lengths,
# custom section names, zero trailing garbage), and full V8 `WebAssembly.validate` +
# `new WebAssembly.Module` verification (plus `wasm-validate` when installed).
validate_wasm_binary() {
  local wasm_path="$1"
  [ -f "$wasm_path" ] || { echo "WASM_BINARY_VALIDATION_FAIL: file not found: $wasm_path" >&2; return 1; }
  node --input-type=module -e '
    import fs from "node:fs";
    import path from "node:path";

    const wasmPath = path.resolve(process.argv[1]);
    const bytes = fs.readFileSync(wasmPath);
    const fail = (msg) => {
      console.error(`WASM_BINARY_VALIDATION_FAIL (${path.basename(wasmPath)}): ${msg}`);
      process.exit(1);
    };

    if (bytes.length < 8) {
      fail(`file too small (${bytes.length} bytes; expected >= 8-byte WASM header)`);
    }
    if (
      bytes[0] !== 0x00 ||
      bytes[1] !== 0x61 ||
      bytes[2] !== 0x73 ||
      bytes[3] !== 0x6d ||
      bytes[4] !== 0x01 ||
      bytes[5] !== 0x00 ||
      bytes[6] !== 0x00 ||
      bytes[7] !== 0x00
    ) {
      fail("invalid WebAssembly header (expected \\0asm\\x01\\x00\\x00\\x00)");
    }

    const readLebU32 = (pos, limit, label) => {
      let result = 0;
      let shift = 0;
      let count = 0;
      while (true) {
        if (pos >= limit) fail(`unterminated LEB128 ${label}`);
        const b = bytes[pos++];
        count += 1;
        if (count > 5) fail(`overlong LEB128 ${label} (> 5 bytes)`);
        if (count === 5 && (b & 0xf0) !== 0) fail(`LEB128 ${label} overflows u32`);
        result = (result | ((b & 0x7f) << shift)) >>> 0;
        if ((b & 0x80) === 0) return { value: result, next: pos };
        shift += 7;
      }
    };

    let off = 8;
    let sections = 0;
    while (off < bytes.length) {
      const secId = bytes[off++];
      if (secId > 13) {
        fail(`invalid WebAssembly section id ${secId} at offset ${off - 1}`);
      }
      const { value: secLen, next: payloadStart } = readLebU32(off, bytes.length, `section[${secId}] length`);
      const payloadEnd = payloadStart + secLen;
      if (payloadEnd > bytes.length) {
        fail(`truncated section id=${secId}: declares ${secLen} bytes at offset ${payloadStart}, file ends at ${bytes.length}`);
      }
      if (secId === 0) {
        const { value: nameLen, next: nameStart } = readLebU32(payloadStart, payloadEnd, "custom section name length");
        if (nameStart + nameLen > payloadEnd) {
          fail(`truncated custom section name (declares ${nameLen} bytes, exceeds section end)`);
        }
      }
      off = payloadEnd;
      sections += 1;
    }
    if (off !== bytes.length) {
      fail(`section framing mismatch: ended at ${off}, file length is ${bytes.length}`);
    }
    if (!WebAssembly.validate(bytes)) {
      fail("WebAssembly.validate() rejected binary module");
    }
    try {
      new WebAssembly.Module(bytes);
    } catch (err) {
      fail(`WebAssembly.Module compilation failed: ${err?.message || err}`);
    }
  ' "$wasm_path" || return 1
  if command -v wasm-validate >/dev/null 2>&1; then
    wasm-validate "$wasm_path" || return 1
  fi
}

# Mandatory fail-closed Rust-ban audit: rejects any playground .wasm containing frozen Rust
# compiler paths or toy-playground strings.
audit_playground_wasm_no_rust() {
  local wasm_path="$1"
  [ -s "$wasm_path" ] || { echo "RUST_BAN_AUDIT_FAIL: missing or empty $wasm_path" >&2; return 1; }
  node --input-type=module - "$wasm_path" <<'NODE'
import fs from "node:fs";

const [wasmPath] = process.argv.slice(2);
const raw = fs.readFileSync(wasmPath);
const needles = [
  "crates/zed-",
  "/rustc/",
  "core::panicking",
  "unsupported construct in minimal playground",
];
for (const needle of needles) {
  const idx = raw.indexOf(Buffer.from(needle, "utf8"));
  if (idx !== -1) {
    let start = idx;
    while (start > 0 && idx - start < 96 && raw[start - 1] >= 0x20 && raw[start - 1] <= 0x7e) {
      start -= 1;
    }
    let end = idx + needle.length;
    while (end < raw.length && end - idx < 160 && raw[end] >= 0x20 && raw[end] <= 0x7e) {
      end += 1;
    }
    const snippet = raw.subarray(start, end).toString("utf8");
    console.error(`RUST_BAN_AUDIT_FAIL (${wasmPath}): forbidden Rust/toy string detected: ${snippet}`);
    process.exit(1);
  }
}
NODE
}

# Mandatory fail-closed 8-program Node.js WebAssembly.instantiate smoke audit.
audit_playground_wasm_smoke8() {
  local wasm_path="$1"
  node --input-type=module - "$wasm_path" <<'NODE'
import assert from "node:assert/strict";
import fs from "node:fs";

const [wasmPath] = process.argv.slice(2);
const bytes = fs.readFileSync(wasmPath);
const mod = new WebAssembly.Module(bytes);
assert.equal(WebAssembly.Module.imports(mod).length, 0, "expected 0 WASM imports");
const { exports } = await WebAssembly.instantiate(mod);
assert.ok(exports.memory instanceof WebAssembly.Memory, "missing memory export");
for (const fn of ["alloc", "dealloc", "format_zed", "check_zed", "eval_zed"]) {
  assert.equal(typeof exports[fn], "function", `missing function export: ${fn}`);
}
const enc = new TextEncoder();
const dec = new TextDecoder();
function callAbi(fnName, src) {
  const raw = enc.encode(src);
  const inPtr = exports.alloc(raw.length) >>> 0;
  assert.ok(inPtr > 0, `alloc(${raw.length}) returned 0`);
  new Uint8Array(exports.memory.buffer, inPtr, raw.length).set(raw);
  const packed = BigInt(exports[fnName](inPtr, raw.length));
  exports.dealloc(inPtr, raw.length);
  const outPtr = Number((packed >> 32n) & 0xffffffffn);
  const outLen = Number(packed & 0xffffffffn);
  assert.ok(outPtr > 0 && outLen > 0, `${fnName} returned empty output`);
  assert.notEqual(outPtr, inPtr, `${fnName} echoed input pointer`);
  const txt = dec.decode(new Uint8Array(exports.memory.buffer, outPtr, outLen));
  exports.dealloc(outPtr, outLen);
  return JSON.parse(txt);
}
const r1 = callAbi("eval_zed", "struct Pt { x: int, y: int }\nmain() -> int { p = Pt(x: 17, y: 25); p.x + p.y }");
assert.equal(r1.ok, true); assert.equal(r1.value, "42");
const r2 = callAbi("eval_zed", "main() -> int = loop i { initial .acc = 0; while i < 10; .acc' = .acc + i; }.acc;");
assert.equal(r2.ok, true); assert.equal(r2.value, "45");
const r3 = callAbi("eval_zed", "classify(n: int) -> int = match n { 0 -> 10, 1 -> 20, _ -> 30 };\nmain() -> int = classify(1) + classify(7);");
assert.equal(r3.ok, true); assert.equal(r3.value, "50");
const r4 = callAbi("eval_zed", "triple(n: int) -> int = n * 3;\nmain() -> int = triple(14);");
assert.equal(r4.ok, true); assert.equal(r4.value, "42");
const r5 = callAbi("format_zed", "main()->int=1+2;");
assert.equal(r5.ok, true); assert.ok(typeof r5.formatted === "string" && r5.formatted.includes("main() -> int = 1 + 2;"));
const r6 = callAbi("check_zed", 'x = 1 + "oops";');
assert.equal(r6.ok, false); assert.ok(Array.isArray(r6.diagnostics) && r6.diagnostics.length > 0);
assert.ok(!r6.diagnostics.some((d) => d?.code === "E_WASM_TRAP"));
const r7 = callAbi("check_zed", "f(x: UnknownTypeName) -> int = 1;\nmain() -> int = 0;");
assert.equal(r7.ok, false); assert.ok(Array.isArray(r7.diagnostics) && r7.diagnostics.length > 0);
assert.ok(!r7.diagnostics.some((d) => d?.code === "E_WASM_TRAP"));
const r8 = callAbi("eval_zed", 'main() -> Utf8String = "hello " ++ "zed";');
assert.equal(r8.ok, true); assert.equal(r8.value, '"hello zed"');
NODE
}

# Shared D1 validator imported directly from docs/site/runtime/playground_wasm.js:
# verifies Rust-ban, 8-program smoke audit, memory + all 5 function exports (alloc, dealloc,
# eval_zed, check_zed, format_zed) with exact export kinds, and format + check + evaluate round-trips.
check_playground_abi() {
  local wasm_path="$1"
  local bridge_js="$SITE_DIR/runtime/playground_wasm.js"
  if [ ! -f "$bridge_js" ]; then
    bridge_js="$REPO_ROOT/docs/site/runtime/playground_wasm.js"
  fi
  audit_playground_wasm_no_rust "$wasm_path" || return 1
  audit_playground_wasm_smoke8 "$wasm_path" || return 1
  node --input-type=module -e '
    import path from "node:path";
    import { pathToFileURL } from "node:url";

    const wasmPath = path.resolve(process.argv[1]);
    const bridgePath = path.resolve(process.argv[2]);
    const { validatePlaygroundWasmArtifact } = await import(pathToFileURL(bridgePath).href);
    await validatePlaygroundWasmArtifact(pathToFileURL(wasmPath));
  ' "$wasm_path" "$bridge_js"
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
      : mode === "build_api_docs"
        ? ["index.html", "style.css"]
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
    if (htmlFiles.length === 0) {
      errors.push("staged API directory contains 0 HTML files");
    }

    const idsByFile = new Map();
    const refsByFile = new Map();
    const idRe = /\bid\s*=\s*"([^"]+)"/gi;
    const refRe = /<(?:a|link|script|img)\b[^>]*(?:\bhref|\bsrc)\s*=\s*"([^"]*)"/gi;
    const staleRustRe = /(?:crates\/zed(?:c|-)|target\/(?:release|debug)\/|cargo\s+(?:build|run|test)|\/(?:home|working_dir)\/)/i;
    const legacyBrand = "zed" + "lang";
    const staleLegacyUrlRe = new RegExp(`(?:https?:\\/\\/[^\\s"\\x27<>]*${legacyBrand}|\\b${legacyBrand}\\.org\\b)`, "i");
    const symLinkRe = /<a\b[^>]*\bclass="[^"]*\b(?:doc-sym-link|zed-doc-link)\b[^"]*"[^>]*\bhref="/i;
    let totalSymLinks = 0;

    for (const file of htmlFiles) {
      const relSrc = path.relative(stageDir, file).split(path.sep).join("/");
      const txt = fs.readFileSync(file, "utf8");
      if (staleRustRe.test(txt)) {
        errors.push(`${relSrc}: stale Rust or host path detected`);
      }
      if (staleLegacyUrlRe.test(txt)) {
        errors.push(`${relSrc}: stale ${legacyBrand} URL detected`);
      }
      if (symLinkRe.test(txt)) totalSymLinks += 1;
      const ids = new Set();
      for (const m of txt.matchAll(idRe)) ids.add(m[1]);
      idsByFile.set(file, ids);
      const refs = new Set();
      for (const m of txt.matchAll(refRe)) refs.add(m[1]);
      refsByFile.set(file, refs);
    }

    const rootIndexPath = path.join(stageDir, "index.html");
    if (fs.existsSync(rootIndexPath)) {
      const rootHtml = fs.readFileSync(rootIndexPath, "utf8");
      const titleHead = rootHtml.match(/<title>[\s\S]*?<\/title>|<h1\b[^>]*>[\s\S]*?<\/h1>/gi) || [];
      if (titleHead.some((frag) => /\bv0\.\d+\.\d+\b/i.test(frag))) {
        errors.push("index.html: stale version number leaked into API landing title/heading");
      }
    }
    if (refsByFile.has(rootIndexPath)) {
      const rootRefs = refsByFile.get(rootIndexPath);
      let hasBackLink = false;
      for (const r of rootRefs) {
        if (r === "../index.html" || r.startsWith("../index.html#")) {
          hasBackLink = true;
          break;
        }
      }
      if (!hasBackLink) {
        errors.push("index.html: missing link back to Playground (../index.html)");
      }
      if (mode === "staged" && hasLibzed && !rootRefs.has("./libzed/index.html")) {
        errors.push("index.html: missing ./libzed/index.html link");
      }
    }
    if ((mode === "existing" || mode === "build_api_docs") && totalSymLinks === 0) {
      errors.push(`${mode} docs/site/api/ contains 0 clickable [symbol] doc-sym-link hyperlinks`);
    }

    const existsCache = new Map();
    const resolveCacheByDir = new Map();
    const checkExists = (target) => {
      if (idsByFile.has(target)) return true;
      let ex = existsCache.get(target);
      if (ex === undefined) {
        ex = fs.existsSync(target);
        existsCache.set(target, ex);
      }
      return ex;
    };

    for (const [file, refs] of refsByFile.entries()) {
      const relSrc = path.relative(stageDir, file).split(path.sep).join("/");
      const fileDir = path.dirname(file);
      let dirCache = resolveCacheByDir.get(fileDir);
      if (!dirCache) {
        dirCache = new Map();
        resolveCacheByDir.set(fileDir, dirCache);
      }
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
        let target = dirCache.get(pathPart);
        if (target === undefined) {
          target = path.resolve(fileDir, pathPart);
          const relToStage = path.relative(stageDir, target);
          if (relToStage.startsWith("..")) {
            // Links escaping docs/site/api/ (e.g. ../styles.css, ../index.html) resolve against docs/site/.
            const postSwapDir = path.join(siteDir, "api", path.relative(stageDir, fileDir));
            target = path.resolve(postSwapDir, pathPart);
          }
          dirCache.set(pathPart, target);
        }
        if (!checkExists(target)) {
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

run_build_api_docs_staged() {
  local stage_dir="$1"
  [ -x "$BUILD_API_DOCS_SCRIPT" ] || die "API docs generator script is not executable: $BUILD_API_DOCS_SCRIPT"
  local -a build_args=(--strict-links --zedc-bin "$ZEDC_BIN" --out "$stage_dir")
  local has_libzed=0
  if [ -n "$LIBZED_DIR" ] && [ -d "$LIBZED_DIR" ]; then
    build_args+=(--libzed-dir "$LIBZED_DIR")
    has_libzed=1
  else
    build_args+=(--no-libzed)
  fi
  echo "==> Generating HTML API docs via $BUILD_API_DOCS_SCRIPT into $stage_dir..."
  "$BUILD_API_DOCS_SCRIPT" "${build_args[@]}"
  echo "==> Validating build_api_docs.sh staged API indexes and relative links..."
  validate_staged_api_docs "$stage_dir" "$has_libzed" "build_api_docs" \
    || die "staged API docs from $BUILD_API_DOCS_SCRIPT failed validation; existing $API_DIR untouched"
}

# 1. Stage & validate WASM artifacts into temp files (NEVER overwriting live files yet!).
if [ -n "$WASI_WASM" ]; then
  [ -f "$WASI_WASM" ] || die "WASI WASM not found: $WASI_WASM"
  validate_wasm_binary "$WASI_WASM" || die "WASI WASM failed WebAssembly header/section validation: $WASI_WASM"
  WASI_WASM_STAGE="$(mktemp "$WASM_DIR/.zedc-wasm32-wasi.XXXXXX")"
  cp "$WASI_WASM" "$WASI_WASM_STAGE"
  chmod 0644 "$WASI_WASM_STAGE"
  echo "==> Validated & staged WASI compiler candidate (awaiting atomic commit)"
fi

if [ -n "$PLAYGROUND_WASM" ]; then
  [ -f "$PLAYGROUND_WASM" ] || die "playground WASM not found: $PLAYGROUND_WASM"
  validate_wasm_binary "$PLAYGROUND_WASM" || die "$PLAYGROUND_WASM failed WebAssembly header/section validation"
  check_playground_abi "$PLAYGROUND_WASM" || die "$PLAYGROUND_WASM failed playground ABI/round-trip validation"
  PG_WASM_STAGE="$(mktemp "$WASM_DIR/.zed_playground.XXXXXX")"
  cp "$PLAYGROUND_WASM" "$PG_WASM_STAGE"
  chmod 0644 "$PG_WASM_STAGE"
  echo "==> Validated & staged playground WASM candidate from --playground-wasm (awaiting atomic commit)"
elif [ -n "$ZEDC_BIN" ] && [ -x "$ZEDC_BIN" ] && [ -f "$WASM_DIR/playground_main.zed" ]; then
  PG_BUILDER_BIN="$ZEDC_BIN"
  SIBLING_CROSS_BIN="$(dirname "$ZEDC_BIN")/zedc-cross"
  if [ -x "$SIBLING_CROSS_BIN" ]; then
    PG_BUILDER_BIN="$SIBLING_CROSS_BIN"
  elif [ -x "${SIBLING_CROSS_BIN}.exe" ]; then
    PG_BUILDER_BIN="${SIBLING_CROSS_BIN}.exe"
  fi
  echo "==> Building pure-Zed playground WASM via $PG_BUILDER_BIN into temporary staging file..."
  PG_WASM_STAGE_DIR="$(mktemp -d "$WASM_DIR/.zed_playground.stage.XXXXXX")"
  PG_WASM_STAGE="$PG_WASM_STAGE_DIR/zed_playground.wasm"
  PG_STANDALONE_ERR_LOG="$(mktemp "${TMPDIR:-/tmp}/.zed_pg_standalone_err.XXXXXX")"
  PG_FALLBACK_ERR_LOG="$(mktemp "${TMPDIR:-/tmp}/.zed_pg_fallback_err.XXXXXX")"
  if ZED_S1_VERIFY_LIVE_ZERO=1 "$PG_BUILDER_BIN" build --target wasm32-standalone --dot-assign \
    "$WASM_DIR/playground_main.zed" -o "$PG_WASM_STAGE" 2>"$PG_STANDALONE_ERR_LOG" \
    && [ -s "$PG_WASM_STAGE" ] \
    && validate_wasm_binary "$PG_WASM_STAGE" 2>>"$PG_STANDALONE_ERR_LOG" \
    && check_playground_abi "$PG_WASM_STAGE" 2>>"$PG_STANDALONE_ERR_LOG"; then
    chmod 0644 "$PG_WASM_STAGE"
    echo "==> Built & verified playground WASM via --target wasm32-standalone (awaiting atomic commit)"
  elif rm -f "$PG_WASM_STAGE" \
    && ZED_S1_VERIFY_LIVE_ZERO=1 "$PG_BUILDER_BIN" build --target wasm32-wasi --dot-assign \
      "$WASM_DIR/playground_main.zed" -o "$PG_WASM_STAGE" 2>>"$PG_FALLBACK_ERR_LOG" \
    && [ -s "$PG_WASM_STAGE" ] \
    && validate_wasm_binary "$PG_WASM_STAGE" 2>>"$PG_FALLBACK_ERR_LOG" \
    && check_playground_abi "$PG_WASM_STAGE" 2>>"$PG_FALLBACK_ERR_LOG"; then
    chmod 0644 "$PG_WASM_STAGE"
    echo "==> Built & verified playground WASM via --target wasm32-wasi (awaiting atomic commit)"
  elif rm -f "$PG_WASM_STAGE" \
    && ZED_S1_VERIFY_LIVE_ZERO=1 "$PG_BUILDER_BIN" build --target wasm32-wasip1 --dot-assign \
      "$WASM_DIR/playground_main.zed" -o "$PG_WASM_STAGE" 2>>"$PG_FALLBACK_ERR_LOG" \
    && [ -s "$PG_WASM_STAGE" ] \
    && validate_wasm_binary "$PG_WASM_STAGE" 2>>"$PG_FALLBACK_ERR_LOG" \
    && check_playground_abi "$PG_WASM_STAGE" 2>>"$PG_FALLBACK_ERR_LOG"; then
    chmod 0644 "$PG_WASM_STAGE"
    echo "==> Built & verified playground WASM via --target wasm32-wasip1 (awaiting atomic commit)"
  elif rm -f "$PG_WASM_STAGE" \
    && ZED_S1_VERIFY_LIVE_ZERO=1 "$PG_BUILDER_BIN" build --target wasm --standalone --dot-assign \
      "$WASM_DIR/playground_main.zed" -o "$PG_WASM_STAGE" 2>>"$PG_FALLBACK_ERR_LOG" \
    && [ -s "$PG_WASM_STAGE" ] \
    && validate_wasm_binary "$PG_WASM_STAGE" 2>>"$PG_FALLBACK_ERR_LOG" \
    && check_playground_abi "$PG_WASM_STAGE" 2>>"$PG_FALLBACK_ERR_LOG"; then
    chmod 0644 "$PG_WASM_STAGE"
    echo "==> Built & verified playground WASM via --target wasm --standalone (awaiting atomic commit)"
  elif rm -f "$PG_WASM_STAGE" \
    && ZED_S1_VERIFY_LIVE_ZERO=1 "$PG_BUILDER_BIN" build --target wasm --dot-assign \
      "$WASM_DIR/playground_main.zed" -o "$PG_WASM_STAGE" 2>>"$PG_FALLBACK_ERR_LOG" \
    && [ -s "$PG_WASM_STAGE" ] \
    && validate_wasm_binary "$PG_WASM_STAGE" 2>>"$PG_FALLBACK_ERR_LOG" \
    && check_playground_abi "$PG_WASM_STAGE" 2>>"$PG_FALLBACK_ERR_LOG"; then
    chmod 0644 "$PG_WASM_STAGE"
    echo "==> Built & verified playground WASM via --target wasm (awaiting atomic commit)"
  elif rm -f "$PG_WASM_STAGE" \
    && ZED_S1_VERIFY_LIVE_ZERO=1 "$PG_BUILDER_BIN" emit-wasm \
      "$WASM_DIR/playground_main.zed" "$PG_WASM_STAGE" 2>>"$PG_FALLBACK_ERR_LOG" \
    && [ -s "$PG_WASM_STAGE" ] \
    && validate_wasm_binary "$PG_WASM_STAGE" 2>>"$PG_FALLBACK_ERR_LOG" \
    && check_playground_abi "$PG_WASM_STAGE" 2>>"$PG_FALLBACK_ERR_LOG"; then
    chmod 0644 "$PG_WASM_STAGE"
    echo "==> Built & verified playground WASM via emit-wasm (awaiting atomic commit)"
  elif grep -Eqi 'unknown target.*wasm32-standalone|unrecognized subcommand.*emit-wasm' \
        "$PG_STANDALONE_ERR_LOG" "$PG_FALLBACK_ERR_LOG" 2>/dev/null \
    && [ -n "$WASI_WASM_STAGE" ] && [ -f "$WASI_WASM_STAGE" ]; then
    LEGACY_BOOTSTRAP_ZEDC=1
    if check_playground_abi "$WASI_WASM" 2>/dev/null; then
      rm -f "$PG_WASM_STAGE"
      cp "$WASI_WASM" "$PG_WASM_STAGE"
      chmod 0644 "$PG_WASM_STAGE"
      echo "==> Legacy bootstrap $PG_BUILDER_BIN lacks pure-Zed wasm32-standalone; staged unified verified pure-Zed release WASM candidate (awaiting atomic commit)"
    else
      rm -rf "$PG_WASM_STAGE_DIR"
      PG_WASM_STAGE=""
      PG_WASM_STAGE_DIR=""
      [ -f "$WASM_DIR/zed_playground.wasm" ] \
        || die "legacy bootstrap fallback rejected: $WASM_DIR/zed_playground.wasm is missing; existing site untouched"
      validate_wasm_binary "$WASM_DIR/zed_playground.wasm" \
        || die "legacy bootstrap fallback rejected: existing $WASM_DIR/zed_playground.wasm failed WASM header/section validation; existing site untouched"
      check_playground_abi "$WASM_DIR/zed_playground.wasm" \
        || die "legacy bootstrap fallback rejected: existing $WASM_DIR/zed_playground.wasm failed pure-Zed ABI/no-Rust validation; existing site untouched"
      echo "==> Legacy bootstrap $PG_BUILDER_BIN lacks pure-Zed wasm32-standalone; staging verified release zedc-wasm32-wasi.wasm directly and keeping ABI-verified pure-Zed $WASM_DIR/zed_playground.wasm (0 Rust strings + 8/8 smoke ok, awaiting atomic commit)"
    fi
  else
    pg_standalone_err="$(cat "$PG_STANDALONE_ERR_LOG" 2>/dev/null || true)"
    pg_fallback_err="$(cat "$PG_FALLBACK_ERR_LOG" 2>/dev/null || true)"
    rm -f "$PG_STANDALONE_ERR_LOG" "$PG_FALLBACK_ERR_LOG"
    PG_STANDALONE_ERR_LOG=""
    PG_FALLBACK_ERR_LOG=""
    [ -n "$pg_standalone_err" ] && printf '%s\n' "$pg_standalone_err" >&2
    [ -n "$pg_fallback_err" ] && printf '%s\n' "$pg_fallback_err" >&2
    die "failed to build playground WASM (pure-Zed fail-closed: Rust preservation fallback is forbidden); existing site untouched"
  fi
  rm -f "$PG_STANDALONE_ERR_LOG" "$PG_FALLBACK_ERR_LOG"
  PG_STANDALONE_ERR_LOG=""
  PG_FALLBACK_ERR_LOG=""
elif [ -n "$WASI_WASM" ] && check_playground_abi "$WASI_WASM" 2>/dev/null; then
  PG_WASM_STAGE="$(mktemp "$WASM_DIR/.zed_playground.XXXXXX")"
  cp "$WASI_WASM" "$PG_WASM_STAGE"
  chmod 0644 "$PG_WASM_STAGE"
  echo "==> Validated & staged playground WASM candidate from unified pure-Zed WASM (awaiting atomic commit)"
else
  [ -f "$WASM_DIR/zed_playground.wasm" ] || die "missing $WASM_DIR/zed_playground.wasm"
  validate_wasm_binary "$WASM_DIR/zed_playground.wasm" \
    || die "existing $WASM_DIR/zed_playground.wasm failed WebAssembly header/section validation"
  check_playground_abi "$WASM_DIR/zed_playground.wasm" \
    || die "existing $WASM_DIR/zed_playground.wasm failed ABI/round-trip validation"
  echo "==> Verified existing $WASM_DIR/zed_playground.wasm (memory + 5-fn ABI + eval/check/format ok, zero-Rust mode)"
fi

# 2. Generate & validate compiled HTML API docs into a staging dir (NEVER deleting live $API_DIR first!).
if [ -n "$ZEDC_BIN" ]; then
  [ -x "$ZEDC_BIN" ] || die "zedc binary is not executable: $ZEDC_BIN"
  LEGACY_API_PRESERVED=0
  if [ "$DOC_GENERATOR" = "auto" ] && [ "$LEGACY_BOOTSTRAP_ZEDC" -eq 1 ]; then
    emit_obj_probe="$("$ZEDC_BIN" emit-obj 2>&1 || true)"
    if grep -Eqi 'unrecognized subcommand|unknown subcommand|unknown command' <<< "$emit_obj_probe" \
      && [ -d "$API_DIR" ] \
      && validate_staged_api_docs "$API_DIR" 0 "existing" 2>/dev/null; then
      echo "==> Legacy bootstrap $ZEDC_BIN lacks pure-Zed emit-obj (required by build_api_docs.sh); verified and preserved existing $API_DIR"
      LEGACY_API_PRESERVED=1
    fi
  fi

  if [ "$LEGACY_API_PRESERVED" -eq 0 ]; then
  API_STAGE="$(mktemp -d "$SITE_DIR/.api-stage.XXXXXX")"
  chmod 0755 "$API_STAGE"

  if [ "$DOC_GENERATOR" = "build-api-docs" ]; then
    run_build_api_docs_staged "$API_STAGE"
  else
    mkdir -p "$API_STAGE/prelude" "$API_STAGE/stdlib"
    DOC_ERR_LOG="$(mktemp "${TMPDIR:-/tmp}/.zed_doc_err.XXXXXX")"
    echo "==> Generating Zed prelude HTML API docs ($API_STAGE/prelude)..."
    if ZED_S1_VERIFY_LIVE_ZERO=1 "$ZEDC_BIN" doc --dot-assign --out "$API_STAGE/prelude" "$REPO_ROOT/zed/prelude" 2>"$DOC_ERR_LOG"; then
      rm -f "$DOC_ERR_LOG"
      DOC_ERR_LOG=""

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
        cat > "$API_STAGE/index.html" <<EOF
<!doctype html>
<html lang="en">
  <head>
    <meta charset="utf-8" />
    <meta name="viewport" content="width=device-width, initial-scale=1" />
    <title>Zed API Documentation</title>
    <link rel="stylesheet" href="../styles.css" />
  </head>
  <body>
    <main class="api-index">
      <h1>Zed API Documentation</h1>
      <p>Compiled HTML API reference for the Zed prelude, standard library, and <code>libzed</code>.</p>
      <ul>
        <li><a href="./prelude/index.html">Zed Prelude</a></li>
        <li><a href="./stdlib/index.html">Zed Standard Library</a></li>
${LIBZED_API_LINK}
      </ul>
      <p><a href="../index.html">Back to Zed Documentation &amp; Interactive Playground</a></p>
    </main>
  </body>
</html>
EOF
      fi

      echo "==> Validating staged API indexes and relative links before atomic swap..."
      validate_staged_api_docs "$API_STAGE" "$HAS_LIBZED" "staged" \
        || die "staged API docs failed index/link validation; existing $API_DIR untouched"
    else
      doc_err_text="$(cat "$DOC_ERR_LOG" 2>/dev/null || true)"
      rm -f "$DOC_ERR_LOG"
      DOC_ERR_LOG=""
      if [ "$DOC_GENERATOR" = "auto" ] && grep -Eqi \
        'unknown flag.*--out|unrecognized subcommand|unknown subcommand|subcommand .* is not available|not available in host-only|usage: stage1|usage: zedc|unexpected extra argument|is a directory|not a file' <<< "$doc_err_text"; then
        echo "==> $ZEDC_BIN does not accept 'doc --out <dir>'; delegating to $BUILD_API_DOCS_SCRIPT..."
        rm -rf "$API_STAGE/prelude" "$API_STAGE/stdlib"
        run_build_api_docs_staged "$API_STAGE"
      else
        [ -n "$doc_err_text" ] && printf '%s\n' "$doc_err_text" >&2
        die "zedc doc generation failed; existing $API_DIR and $WASM_DIR untouched"
      fi
    fi
  fi
  fi
else
  echo "==> --zedc-bin not provided; verifying existing $API_DIR..."
  validate_staged_api_docs "$API_DIR" 0 "existing" \
    || die "existing $API_DIR failed link/hygiene validation"
fi

# 3. Verify installer byte-identity contract (`docs/site/install.*` == `packaging/install.*`)
#    AND TextMate <-> VS Code extension asset parity (S4) BEFORE swapping.
echo "==> Verifying $SITE_DIR/install.{sh,ps1} byte-identity with packaging/..."
cmp -s "$REPO_ROOT/packaging/install.sh" "$SITE_DIR/install.sh" \
  || { diff -u "$REPO_ROOT/packaging/install.sh" "$SITE_DIR/install.sh"; exit 1; }
cmp -s "$REPO_ROOT/packaging/install.ps1" "$SITE_DIR/install.ps1" \
  || { diff -u "$REPO_ROOT/packaging/install.ps1" "$SITE_DIR/install.ps1"; exit 1; }

EXT_ASSET_ROOT="${ZED_EXT_ASSET_ROOT:-$REPO_ROOT}"
echo "==> Verifying TextMate <-> VS Code extension asset parity (S4)..."
cmp -s "$EXT_ASSET_ROOT/editors/textmate/zed.tmLanguage.json" \
  "$EXT_ASSET_ROOT/zed/tooling/vscode_ext/syntaxes/zed.tmLanguage.json" \
  || { diff -u "$EXT_ASSET_ROOT/editors/textmate/zed.tmLanguage.json" \
    "$EXT_ASSET_ROOT/zed/tooling/vscode_ext/syntaxes/zed.tmLanguage.json"; exit 1; }
cmp -s "$EXT_ASSET_ROOT/editors/textmate/language-configuration.json" \
  "$EXT_ASSET_ROOT/zed/tooling/vscode_ext/language-configuration.json" \
  || { diff -u "$EXT_ASSET_ROOT/editors/textmate/language-configuration.json" \
    "$EXT_ASSET_ROOT/zed/tooling/vscode_ext/language-configuration.json"; exit 1; }
cmp -s "$EXT_ASSET_ROOT/editors/textmate/snippets/zed.json" \
  "$EXT_ASSET_ROOT/zed/tooling/vscode_ext/snippets/zed.json" \
  || { diff -u "$EXT_ASSET_ROOT/editors/textmate/snippets/zed.json" \
    "$EXT_ASSET_ROOT/zed/tooling/vscode_ext/snippets/zed.json"; exit 1; }

# 4. Atomic commit phase: all staged WASM + API docs passed validation; swap cleanly with rollback on error.
if [ -n "$API_STAGE" ]; then
  if [ -d "$API_DIR" ]; then
    API_OLD="$SITE_DIR/.api-old.$$.${RANDOM:-0}"
    rm -rf "$API_OLD"
    mv "$API_DIR" "$API_OLD"
    if ! mv "$API_STAGE" "$API_DIR"; then
      mv "$API_OLD" "$API_DIR" 2>/dev/null || true
      API_OLD=""
      die "failed to swap staged API docs into $API_DIR"
    fi
    API_STAGE=""
  else
    mv "$API_STAGE" "$API_DIR"
    API_STAGE=""
  fi
fi

if [ -n "$WASI_WASM_STAGE" ]; then
  if [ -f "$WASM_DIR/zedc-wasm32-wasi.wasm" ]; then
    WASI_WASM_OLD="$WASM_DIR/.zedc-wasm32-wasi.old.$$.${RANDOM:-0}"
    cp -p "$WASM_DIR/zedc-wasm32-wasi.wasm" "$WASI_WASM_OLD"
  fi
  if ! mv -f "$WASI_WASM_STAGE" "$WASM_DIR/zedc-wasm32-wasi.wasm"; then
    if [ -n "$API_OLD" ] && [ -d "$API_OLD" ]; then
      rm -rf "$API_DIR"
      mv "$API_OLD" "$API_DIR" 2>/dev/null || true
      API_OLD=""
    fi
    die "failed to commit staged WASI WASM into $WASM_DIR/zedc-wasm32-wasi.wasm"
  fi
  WASI_WASM_STAGE=""
  echo "==> Committed freshly built WASI compiler at $WASM_DIR/zedc-wasm32-wasi.wasm"
fi

if [ -n "$PG_WASM_STAGE" ]; then
  if [ -f "$WASM_DIR/zed_playground.wasm" ]; then
    PG_WASM_OLD="$WASM_DIR/.zed_playground.old.$$.${RANDOM:-0}"
    cp -p "$WASM_DIR/zed_playground.wasm" "$PG_WASM_OLD"
  fi
  if ! mv -f "$PG_WASM_STAGE" "$WASM_DIR/zed_playground.wasm"; then
    if [ -n "$WASI_WASM_OLD" ] && [ -f "$WASI_WASM_OLD" ]; then
      mv -f "$WASI_WASM_OLD" "$WASM_DIR/zedc-wasm32-wasi.wasm" 2>/dev/null || true
      WASI_WASM_OLD=""
    fi
    if [ -n "$API_OLD" ] && [ -d "$API_OLD" ]; then
      rm -rf "$API_DIR"
      mv "$API_OLD" "$API_DIR" 2>/dev/null || true
      API_OLD=""
    fi
    die "failed to commit staged playground WASM into $WASM_DIR/zed_playground.wasm"
  fi
  PG_WASM_STAGE=""
  if [ -n "$PG_WASM_STAGE_DIR" ] && [ -d "$PG_WASM_STAGE_DIR" ]; then
    rm -rf "$PG_WASM_STAGE_DIR"
    PG_WASM_STAGE_DIR=""
  fi
  echo "==> Committed validated playground WASM at $WASM_DIR/zed_playground.wasm"
fi

# Commit succeeded: mark transaction complete and remove rollback backups.
COMMIT_COMPLETE=1
if [ -n "$API_OLD" ] && [ -d "$API_OLD" ]; then
  rm -rf "$API_OLD"
  API_OLD=""
fi
if [ -n "$WASI_WASM_OLD" ] && [ -f "$WASI_WASM_OLD" ]; then
  rm -f "$WASI_WASM_OLD"
  WASI_WASM_OLD=""
fi
if [ -n "$PG_WASM_OLD" ] && [ -f "$PG_WASM_OLD" ]; then
  rm -f "$PG_WASM_OLD"
  PG_WASM_OLD=""
fi

if [ -d "$API_DIR" ]; then
  ls -la "$API_DIR" | awk 'NR <= 20'
fi

# 5. Run full docs site test suite.
if [ "$SKIP_NPM_TEST" -eq 0 ]; then
  echo "==> Running docs/site npm test..."
  (cd "$SITE_DIR" && npm test)
fi

echo "==> Channel 16 docs site update & verification completed for ${TAG_NAME}."
