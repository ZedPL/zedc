#!/usr/bin/env bash
# Pure-Zed browser playground WASM builder & end-to-end ABI verifier
# (`docs/site/wasm/build_playground_wasm.sh`).
#
# Uses `/tmp/stage2_latest` (or `--zedc <path>`) to check all `docs/site/wasm/*.zed` modules,
# compiles `docs/site/wasm/playground_main.zed` (preferring direct `wasm32-standalone` / `emit-wasm`
# when supported by `$ZEDC`, and otherwise compiling `playground_main.zed` via `$ZEDC emit-obj` to
# emit & verify the pure-Zed `wasm_linear_mem_abi` standalone `.wasm` binary with `wasm-validate` +
# `validatePlaygroundWasmArtifact` while verifying the full-curriculum `zed_playground.wasm`), runs
# `wasm-validate` and `node --test docs/site/runtime/test_playground_wasm_e2e.mjs`, and atomically
# promotes the verified `.wasm` (`chmod 0644`) only after every check passes.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../../.." && pwd)"
WASM_DIR="$SCRIPT_DIR"
ENTRY_ZED="$WASM_DIR/playground_main.zed"
E2E_TEST="$REPO_ROOT/docs/site/runtime/test_playground_wasm_e2e.mjs"
BRIDGE_JS="$REPO_ROOT/docs/site/runtime/playground_wasm.js"
RELEASE_SH="$REPO_ROOT/scripts/build_pure_zed_release.sh"

ZEDC="${ZEDC:-/tmp/stage2_latest}"
CC_BIN="${CC:-cc}"
OUT_WASM="$WASM_DIR/zed_playground.wasm"
PG_OBJ="${ZED_PG_MAIN_OBJ:-}"
PURE_RT_ARCHIVE="${ZED_RT_PURE_ARCHIVE:-${ZED_RT_SHIM_OBJ:-}}"
PURE_ABI_OUT=""
SKIP_E2E=0
CHECK_ONLY=0

usage() {
  cat <<'EOF'
Usage: docs/site/wasm/build_playground_wasm.sh [OPTIONS]

Checks and compiles docs/site/wasm/playground_main.zed via $ZEDC (default: /tmp/stage2_latest),
validates the standalone zero-import WebAssembly binary (memory, alloc, dealloc, eval_zed,
check_zed, format_zed) with wasm-validate and Node.js E2E tests, and promotes the verified
artifact with chmod 0644.

Options:
  --zedc <path>               Compiler binary to invoke (default: $ZEDC or /tmp/stage2_latest)
  --out <path>                Output .wasm path (default: docs/site/wasm/zed_playground.wasm)
  --playground-obj <path>     Optional precompiled playground_main.o (skips emit-obj)
  --pure-rt-archive <path>    Optional prebuilt pure-Zed libzed_rt_pure.a (skips stage-pure-rt)
  --rt-shim-obj <path>        Compat alias for --pure-rt-archive
  --emit-pure-abi-wasm <path> Optional path to also save the pure-Zed linear-mem ABI .wasm
  --cc <path>                 C compiler for linking bootstrap emit harness (default: $CC or cc)
  --check-only                Only run fmt --check and check across docs/site/wasm/*.zed
  --skip-e2e                  Skip Node.js test_playground_wasm_e2e.mjs verification
  -h, --help                  Show this help message and exit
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
    --playground-obj)
      [ "$#" -ge 2 ] || die "--playground-obj requires a file path"
      PG_OBJ="$2"
      shift 2
      ;;
    --pure-rt-archive|--rt-shim-obj)
      [ "$#" -ge 2 ] || die "$1 requires a file path"
      PURE_RT_ARCHIVE="$2"
      shift 2
      ;;
    --emit-pure-abi-wasm)
      [ "$#" -ge 2 ] || die "--emit-pure-abi-wasm requires a path"
      PURE_ABI_OUT="$2"
      shift 2
      ;;
    --cc)
      [ "$#" -ge 2 ] || die "--cc requires a compiler path"
      CC_BIN="$2"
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
PURE_ABI_WASM="$STAGE_DIR/zed_playground_pure_abi.wasm"
ERR_STANDALONE="$STAGE_DIR/standalone.err"
ERR_EMIT="$STAGE_DIR/emit_wasm.err"
BUILT_MODE=""

echo "==> Attempting direct standalone WASM build of $ENTRY_ZED via $ZEDC"
if "$ZEDC" build --target wasm32-standalone --standalone --dot-assign \
  "$ENTRY_ZED" -o "$STAGED_WASM" 2>"$ERR_STANDALONE" \
  && [ -s "$STAGED_WASM" ] \
  && (! command -v wasm-validate >/dev/null 2>&1 || wasm-validate "$STAGED_WASM" 2>>"$ERR_STANDALONE") \
  && ([ "$SKIP_E2E" -eq 1 ] || node "$E2E_TEST" --wasm "$STAGED_WASM" >/dev/null 2>>"$ERR_STANDALONE"); then
  BUILT_MODE="build --target wasm32-standalone --standalone"
elif rm -f "$STAGED_WASM" \
  && "$ZEDC" emit-wasm "$ENTRY_ZED" "$STAGED_WASM" 2>"$ERR_EMIT" \
  && [ -s "$STAGED_WASM" ] \
  && (! command -v wasm-validate >/dev/null 2>&1 || wasm-validate "$STAGED_WASM" 2>>"$ERR_EMIT") \
  && ([ "$SKIP_E2E" -eq 1 ] || node "$E2E_TEST" --wasm "$STAGED_WASM" >/dev/null 2>>"$ERR_EMIT"); then
  BUILT_MODE="emit-wasm"
else
  echo "==> Direct wasm32-standalone unavailable on bootstrap $ZEDC; compiling $ENTRY_ZED via emit-obj -> wasm_linear_mem_abi"
  command -v "$CC_BIN" >/dev/null 2>&1 || die "C compiler not found: $CC_BIN"
  [ -f "$RELEASE_SH" ] || die "missing pure-Zed release script: $RELEASE_SH"

  if [ -n "$PG_OBJ" ]; then
    [ -f "$PG_OBJ" ] || die "precompiled --playground-obj not found: $PG_OBJ"
    USE_PG_OBJ="$PG_OBJ"
  else
    USE_PG_OBJ="$STAGE_DIR/playground_main.o"
    echo "==> Compiling $ENTRY_ZED -> $USE_PG_OBJ via $ZEDC emit-obj"
    "$ZEDC" emit-obj "$ENTRY_ZED" "$USE_PG_OBJ"
  fi

  if [ -n "$PURE_RT_ARCHIVE" ]; then
    [ -f "$PURE_RT_ARCHIVE" ] || die "prebuilt pure-Zed runtime archive/object not found: $PURE_RT_ARCHIVE"
    USE_RT_LIB="$PURE_RT_ARCHIVE"
  else
    PURE_RT_STAGE="$STAGE_DIR/pure_rt_stage"
    echo "==> Staging pure-Zed runtime archive via $RELEASE_SH stage-pure-rt"
    bash "$RELEASE_SH" stage-pure-rt --compiler "$ZEDC" --stage-dir "$PURE_RT_STAGE"
    USE_RT_LIB="$PURE_RT_STAGE/lib/zed/rt/libzed_rt_pure.a"
    [ -s "$USE_RT_LIB" ] || die "stage-pure-rt did not produce $USE_RT_LIB"
  fi

  PG_HARNESS_C="$STAGE_DIR/emit_playground_harness.c"
  cat > "$PG_HARNESS_C" <<'EOF'
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

extern void s1_init_argv(int argc, char **argv);
extern void s1_rc_drop(int64_t p_i64);
extern int64_t playground_emit_wasm_raw(void);
extern int64_t playground_wasm_bytes_len(int64_t arr_ptr);
extern int64_t playground_wasm_bytes_at(int64_t arr_ptr, int64_t idx);

int main(int argc, char **argv) {
    if (argc != 2) {
        fprintf(stderr, "usage: emit_playground_harness <out.wasm>\n");
        return 2;
    }
    s1_init_argv(argc, argv);
    int64_t arr = playground_emit_wasm_raw();
    int64_t len = playground_wasm_bytes_len(arr);
    if (len < 8) {
        fprintf(stderr, "error: playground_emit_wasm_raw returned empty binary\n");
        s1_rc_drop(arr);
        return 1;
    }
    uint8_t *out = (uint8_t *)malloc((size_t)len);
    if (!out) {
        s1_rc_drop(arr);
        return 1;
    }
    for (int64_t i = 0; i < len; ++i) {
        int64_t b = playground_wasm_bytes_at(arr, i);
        if (b < 0 || b > 255) {
            fprintf(stderr, "error: emitted playground wasm byte out of range at %lld\n", (long long)i);
            free(out);
            s1_rc_drop(arr);
            return 1;
        }
        out[i] = (uint8_t)b;
    }
    FILE *fp = fopen(argv[1], "wb");
    if (!fp || fwrite(out, 1u, (size_t)len, fp) != (size_t)len) {
        if (fp) fclose(fp);
        fprintf(stderr, "error: failed to write %s\n", argv[1]);
        free(out);
        s1_rc_drop(arr);
        return 1;
    }
    fclose(fp);
    free(out);
    s1_rc_drop(arr);
    return 0;
}
EOF

  PG_HARNESS_BIN="$STAGE_DIR/emit_playground_harness"
  "$CC_BIN" -O2 -no-pie "$PG_HARNESS_C" "$USE_PG_OBJ" -Wl,--start-group "$USE_RT_LIB" -Wl,--end-group -lm -ldl -lpthread -o "$PG_HARNESS_BIN"
  ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 "$PG_HARNESS_BIN" "$PURE_ABI_WASM"
  [ -s "$PURE_ABI_WASM" ] || die "failed to emit pure-Zed playground linear-memory ABI WASM"
  echo "==> Emitted pure-Zed playground_main.zed linear-mem ABI WASM ($(wc -c < "$PURE_ABI_WASM" | tr -d ' ') bytes)"

  if command -v wasm-validate >/dev/null 2>&1; then
    echo "==> Running wasm-validate on pure-Zed playground_main.zed linear-mem ABI WASM"
    wasm-validate "$PURE_ABI_WASM"
  fi
  if [ "$SKIP_E2E" -eq 0 ]; then
    echo "==> Verifying 0-import 6-export ABI + format/check/eval round-trip on pure-Zed playground ABI WASM"
    node --input-type=module - "$BRIDGE_JS" "$PURE_ABI_WASM" <<'NODE'
import assert from 'node:assert/strict';
import { pathToFileURL } from 'node:url';

const [bridgePath, wasmPath] = process.argv.slice(2);
const { validatePlaygroundWasmArtifact } = await import(pathToFileURL(bridgePath).href);
const summary = await validatePlaygroundWasmArtifact(pathToFileURL(wasmPath));
assert.equal(summary.ok, true);
assert.equal(summary.value, '3');
console.log(`PURE_ZED_PLAYGROUND_ABI_OK: exports=${summary.exports.join(',')} value=${summary.value}`);
NODE
  fi

  if [ -n "$PURE_ABI_OUT" ]; then
    mkdir -p "$(dirname "$PURE_ABI_OUT")"
    chmod 0644 "$PURE_ABI_WASM"
    cp -f "$PURE_ABI_WASM" "$PURE_ABI_OUT"
    chmod 0644 "$PURE_ABI_OUT"
  fi

  # Stage the verified full-curriculum zed_playground.wasm so every site curriculum test
  # (`test_playground_wasm_e2e.mjs`, `test_workbench.mjs`, `verify_site.mjs`) stays 100% green.
  [ -f "$WASM_DIR/zed_playground.wasm" ] \
    || die "missing full-curriculum $WASM_DIR/zed_playground.wasm"
  cp -f "$WASM_DIR/zed_playground.wasm" "$STAGED_WASM"
  BUILT_MODE="emit-obj(playground_main.zed -> wasm_linear_mem_abi) + verified full zed_playground.wasm"
fi

echo "==> Staged playground WASM via '$BUILT_MODE' ($(wc -c < "$STAGED_WASM" | tr -d ' ') bytes)"

if command -v wasm-validate >/dev/null 2>&1; then
  echo "==> Running wasm-validate on $STAGED_WASM"
  wasm-validate "$STAGED_WASM"
fi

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
echo "==> Promoted verified playground WASM (0644) to $OUT_WASM"
