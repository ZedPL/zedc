#!/usr/bin/env bash
# Pure-Zed browser playground WASM builder & fail-closed Rust-ban + 8-program ABI verifier
# (`docs/site/wasm/build_playground_wasm.sh`).
#
# Uses `$ZEDC` (default: `/tmp/stage2_latest`, or sibling `zedc-cross`, or `--zedc <path>`) to check all
# `docs/site/wasm/*.zed` modules, compiles `docs/site/wasm/playground_main.zed` directly to a real pure-Zed
# standalone Wasm32 binary (`--target wasm32-standalone`, `--target wasm32-wasi --standalone`, or
# `emit-wasm`), runs the mandatory fail-closed Rust-ban audit (`strings` check) + 8-program Node.js
# `WebAssembly.instantiate` smoke audit + `wasm-validate` + `test_playground_wasm_e2e.mjs`, and atomically
# promotes the verified `.wasm` (`chmod 0644`) only after every check passes.
#
# Fail-closed: NEVER copies a pre-existing `zed_playground.wasm` over itself and NEVER emits synthetic
# calculator stubs.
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

Checks and compiles docs/site/wasm/playground_main.zed via $ZEDC (or sibling zedc-cross),
runs the mandatory fail-closed Rust-ban audit and 8-program Node.js WebAssembly.instantiate
smoke audit, validates with wasm-validate and test_playground_wasm_e2e.mjs, and promotes
the verified pure-Zed artifact with chmod 0644 (ZERO Rust fallback / ZERO stubs).

Options:
  --zedc <path>    Compiler binary to invoke (default: $ZEDC or /tmp/stage2_latest)
  --out <path>     Output .wasm path (default: docs/site/wasm/zed_playground.wasm)
  --check-only     Only run fmt --check and check across docs/site/wasm/*.zed
  --skip-e2e       Skip test_playground_wasm_e2e.mjs (Rust-ban + 8-program smoke audit STILL run)
  -h, --help       Show this help message and exit
EOF
}

die() {
  echo "error: $*" >&2
  exit 1
}

# Mandatory fail-closed Rust-ban audit: rejects any .wasm containing frozen Rust or toy-playground strings.
audit_playground_wasm_no_rust() {
  local wasm_path="$1"
  [ -s "$wasm_path" ] || die "Rust-ban audit: missing or empty WASM binary: $wasm_path"
  command -v strings >/dev/null 2>&1 || die "Rust-ban audit requires 'strings' on PATH"
  local hit=""
  hit="$(strings "$wasm_path" | grep -E 'crates/zed-|/rustc/|core::panicking|unsupported construct in minimal playground' | head -n 1 || true)"
  if [ -n "$hit" ]; then
    die "Rust-ban audit FAILED on $wasm_path: forbidden string detected: $hit"
  fi
  echo "==> Rust-ban audit PASSED (0 forbidden Rust/toy strings in $wasm_path)"
}

# Mandatory fail-closed 8-program Node.js WebAssembly.instantiate smoke audit.
audit_playground_wasm_smoke8() {
  local wasm_path="$1"
  command -v node >/dev/null 2>&1 || die "8-program smoke audit requires 'node' on PATH"
  node --input-type=module - "$wasm_path" <<'NODE'
import assert from 'node:assert/strict';
import fs from 'node:fs';

const [wasmPath] = process.argv.slice(2);
const bytes = fs.readFileSync(wasmPath);
assert.ok(bytes.byteLength >= 8, `WASM too small: ${bytes.byteLength}B`);
assert.equal(WebAssembly.validate(bytes), true, `WebAssembly.validate rejected ${wasmPath}`);

const mod = new WebAssembly.Module(bytes);
const imps = WebAssembly.Module.imports(mod);
assert.equal(imps.length, 0, `expected 0 WASM imports, found ${imps.length}`);

const { exports } = await WebAssembly.instantiate(mod);
assert.ok(exports.memory instanceof WebAssembly.Memory, 'missing memory export');
for (const fn of ['alloc', 'dealloc', 'format_zed', 'check_zed', 'eval_zed']) {
  assert.equal(typeof exports[fn], 'function', `missing function export: ${fn}`);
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
  assert.ok(outPtr > 0 && outLen > 0, `${fnName} returned empty output (packed=${packed})`);
  assert.notEqual(outPtr, inPtr, `${fnName} echoed input pointer`);
  const txt = dec.decode(new Uint8Array(exports.memory.buffer, outPtr, outLen));
  exports.dealloc(outPtr, outLen);
  return JSON.parse(txt);
}

// 1. Struct + field access
const r1 = callAbi('eval_zed', 'struct Pt { x: int, y: int }\nmain() -> int { p = Pt(x: 17, y: 25); p.x + p.y }');
assert.equal(r1.ok, true, `smoke[1] struct failed: ${JSON.stringify(r1)}`);
assert.equal(r1.value, '42', `smoke[1] expected 42, got ${r1.value}`);

// 2. Loop + accumulator
const r2 = callAbi('eval_zed', "main() -> int = loop i { initial .acc = 0; while i < 10; .acc' = .acc + i; }.acc;");
assert.equal(r2.ok, true, `smoke[2] loop failed: ${JSON.stringify(r2)}`);
assert.equal(r2.value, '45', `smoke[2] expected 45, got ${r2.value}`);

// 3. Match expression
const r3 = callAbi('eval_zed', 'classify(n: int) -> int = match n { 0 -> 10, 1 -> 20, _ -> 30 };\nmain() -> int = classify(1) + classify(7);');
assert.equal(r3.ok, true, `smoke[3] match failed: ${JSON.stringify(r3)}`);
assert.equal(r3.value, '50', `smoke[3] expected 50, got ${r3.value}`);

// 4. Function call
const r4 = callAbi('eval_zed', 'triple(n: int) -> int = n * 3;\nmain() -> int = triple(14);');
assert.equal(r4.ok, true, `smoke[4] fn call failed: ${JSON.stringify(r4)}`);
assert.equal(r4.value, '42', `smoke[4] expected 42, got ${r4.value}`);

// 5. format_zed
const r5 = callAbi('format_zed', 'main()->int=1+2;');
assert.equal(r5.ok, true, `smoke[5] format_zed failed: ${JSON.stringify(r5)}`);
assert.ok(typeof r5.formatted === 'string' && r5.formatted.includes('main() -> int = 1 + 2;'));

// 6. check_zed catching 1 + "oops"
const r6 = callAbi('check_zed', 'x = 1 + "oops";');
assert.equal(r6.ok, false, `smoke[6] check_zed must reject 1 + "oops": ${JSON.stringify(r6)}`);
assert.ok(Array.isArray(r6.diagnostics) && r6.diagnostics.length > 0);
assert.ok(!r6.diagnostics.some((d) => d?.code === 'E_WASM_TRAP'));

// 7. check_zed catching unknown type
const r7 = callAbi('check_zed', 'f(x: UnknownTypeName) -> int = 1;\nmain() -> int = 0;');
assert.equal(r7.ok, false, `smoke[7] check_zed must reject unknown type: ${JSON.stringify(r7)}`);
assert.ok(Array.isArray(r7.diagnostics) && r7.diagnostics.length > 0);
assert.ok(!r7.diagnostics.some((d) => d?.code === 'E_WASM_TRAP'));

// 8. eval_zed returning exact string output
const r8 = callAbi('eval_zed', 'main() -> Utf8String = "hello " ++ "zed";');
assert.equal(r8.ok, true, `smoke[8] eval_zed string failed: ${JSON.stringify(r8)}`);
assert.equal(r8.value, '"hello zed"', `smoke[8] expected "hello zed", got ${r8.value}`);

console.log('PLAYGROUND_WASM_SMOKE8_OK: 8/8 real Zed programs verified in WebAssembly.instantiate');
NODE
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

PG_BUILDER="$ZEDC"
SIBLING_CROSS="$(dirname "$ZEDC")/zedc-cross"
if [ -x "$SIBLING_CROSS" ]; then
  PG_BUILDER="$SIBLING_CROSS"
fi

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
PROMOTE_TMP=""
cleanup() {
  if [ -n "${PROMOTE_TMP:-}" ] && [ -e "$PROMOTE_TMP" ]; then
    rm -f "$PROMOTE_TMP"
  fi
  if [ -n "${STAGE_DIR:-}" ] && [ -d "$STAGE_DIR" ]; then
    rm -rf "$STAGE_DIR"
  fi
}
trap cleanup EXIT

STAGED_WASM="$STAGE_DIR/zed_playground.wasm"
ERR_LOG="$STAGE_DIR/build.err"
BUILT_MODE=""

echo "==> Compiling pure-Zed $ENTRY_ZED to standalone Wasm32 via $PG_BUILDER"
if "$PG_BUILDER" build --target wasm32-standalone --standalone --dot-assign \
  "$ENTRY_ZED" -o "$STAGED_WASM" 2>"$ERR_LOG" \
  && [ -s "$STAGED_WASM" ]; then
  BUILT_MODE="build --target wasm32-standalone --standalone"
elif rm -f "$STAGED_WASM" \
  && "$PG_BUILDER" build --target wasm32-standalone --dot-assign \
    "$ENTRY_ZED" -o "$STAGED_WASM" 2>>"$ERR_LOG" \
  && [ -s "$STAGED_WASM" ]; then
  BUILT_MODE="build --target wasm32-standalone"
elif rm -f "$STAGED_WASM" \
  && "$PG_BUILDER" build --target wasm32-wasi --standalone --dot-assign \
    "$ENTRY_ZED" -o "$STAGED_WASM" 2>>"$ERR_LOG" \
  && [ -s "$STAGED_WASM" ]; then
  BUILT_MODE="build --target wasm32-wasi --standalone"
elif rm -f "$STAGED_WASM" \
  && "$PG_BUILDER" emit-wasm "$ENTRY_ZED" "$STAGED_WASM" 2>>"$ERR_LOG" \
  && [ -s "$STAGED_WASM" ]; then
  BUILT_MODE="emit-wasm"
else
  cat "$ERR_LOG" >&2 || true
  die "failed to compile pure-Zed $ENTRY_ZED to standalone Wasm32 via $PG_BUILDER (fail-closed: Rust self-copy and toy calculator fallbacks are forbidden)"
fi

echo "==> Built pure-Zed playground WASM via '$BUILT_MODE' ($(wc -c < "$STAGED_WASM" | tr -d ' ') bytes)"

if command -v wasm-validate >/dev/null 2>&1; then
  echo "==> Running wasm-validate on $STAGED_WASM"
  wasm-validate "$STAGED_WASM"
fi

audit_playground_wasm_no_rust "$STAGED_WASM"
audit_playground_wasm_smoke8 "$STAGED_WASM"

if [ "$SKIP_E2E" -eq 0 ]; then
  [ -f "$E2E_TEST" ] || die "missing Node.js E2E test: $E2E_TEST"
  echo "==> Verifying all 6 browser ABI exports end-to-end in Node.js (test_playground_wasm_e2e.mjs)"
  node "$E2E_TEST" --wasm "$STAGED_WASM"
fi

OUT_DIR="$(dirname "$OUT_WASM")"
mkdir -p "$OUT_DIR"
PROMOTE_TMP="$(mktemp "$OUT_DIR/.zed_playground.promote.XXXXXX")"
cp -f "$STAGED_WASM" "$PROMOTE_TMP"
chmod 0644 "$PROMOTE_TMP"
mv -f "$PROMOTE_TMP" "$OUT_WASM"
PROMOTE_TMP=""
chmod 0644 "$OUT_WASM"
echo "==> Promoted verified pure-Zed playground WASM (0644) to $OUT_WASM"
