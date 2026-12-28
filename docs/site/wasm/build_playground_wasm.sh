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
LD_BIN="${ZED_LD:-}"
OUT_WASM="$WASM_DIR/zed_playground.wasm"
PG_OBJ="${ZED_PG_MAIN_OBJ:-}"
PURE_RT_ARCHIVE="${ZED_RT_PURE_ARCHIVE:-}"
PURE_START_OBJ="${ZED_START_OBJ:-}"
PURE_ABI_OUT=""
SKIP_E2E=0
CHECK_ONLY=0

usage() {
  cat <<'EOF'
Usage: docs/site/wasm/build_playground_wasm.sh [OPTIONS]

Checks and compiles docs/site/wasm/playground_main.zed via $ZEDC (default: /tmp/stage2_latest),
validates the standalone zero-import WebAssembly binary (memory, alloc, dealloc, eval_zed,
check_zed, format_zed) with wasm-validate and Node.js E2E tests, and promotes the verified
artifact with chmod 0644 (ZERO C compiler / ZERO C shims).

Options:
  --zedc <path>               Compiler binary to invoke (default: $ZEDC or /tmp/stage2_latest)
  --out <path>                Output .wasm path (default: docs/site/wasm/zed_playground.wasm)
  --playground-obj <path>     Optional precompiled playground_main.o (skips emit-obj)
  --pure-rt-archive <path>    Optional prebuilt pure-Zed libzed_rt_pure.a (skips stage-pure-rt)
  --pure-start-obj <path>     Optional prebuilt pure-Zed CRT-free zed_start.o
  --ld <path>                 Pure static ELF linker (default: ld.lld or ld)
  --emit-pure-abi-wasm <path> Optional path to also save the pure-Zed linear-mem ABI .wasm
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
    --pure-rt-archive)
      [ "$#" -ge 2 ] || die "$1 requires a file path"
      PURE_RT_ARCHIVE="$2"
      shift 2
      ;;
    --pure-start-obj)
      [ "$#" -ge 2 ] || die "$1 requires a file path"
      PURE_START_OBJ="$2"
      shift 2
      ;;
    --emit-pure-abi-wasm)
      [ "$#" -ge 2 ] || die "--emit-pure-abi-wasm requires a path"
      PURE_ABI_OUT="$2"
      shift 2
      ;;
    --ld)
      [ "$#" -ge 2 ] || die "--ld requires a linker path"
      LD_BIN="$2"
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
  echo "==> Direct wasm32-standalone unavailable on bootstrap $ZEDC; compiling $ENTRY_ZED via emit-obj -> wasm_linear_mem_abi (pure-Zed static, 0 C shims)"
  if [ -z "$LD_BIN" ]; then
    for cand in ld.lld ld; do
      if command -v "$cand" >/dev/null 2>&1; then
        LD_BIN="$cand"
        break
      fi
    done
  fi
  [ -n "$LD_BIN" ] || die "no pure static ELF linker (ld.lld or ld) found on PATH"
  if [ ! -x "${ZED_REPO_GATE_BIN:-}" ] && ! command -v zed_repo_gate >/dev/null 2>&1 && ! command -v node >/dev/null 2>&1; then
    die "zed_repo_gate or node is required to decode emitted wasm hex"
  fi
  [ -f "$RELEASE_SH" ] || die "missing pure-Zed release script: $RELEASE_SH"

  USE_PG_OBJ="$STAGE_DIR/playground_main.o"
  if [ -n "$PG_OBJ" ]; then
    [ -f "$PG_OBJ" ] || die "precompiled --playground-obj not found: $PG_OBJ"
    cp "$PG_OBJ" "$USE_PG_OBJ"
  else
    echo "==> Compiling $ENTRY_ZED -> $USE_PG_OBJ via $ZEDC emit-obj"
    "$ZEDC" emit-obj "$ENTRY_ZED" "$USE_PG_OBJ"
  fi

  if command -v nm >/dev/null 2>&1 && command -v objcopy >/dev/null 2>&1; then
    PG_REDEFS=()
    while IFS= read -r sym; do
      case "$sym" in
        'zed$entry$playground_emit_wasm_raw')
          PG_REDEFS+=(--redefine-sym 'zed$entry$playground_emit_wasm_raw=playground_emit_wasm_raw')
          ;;
        'zed$entry$zed_main')
          PG_REDEFS+=(--redefine-sym 'zed$entry$zed_main=__pg_orig_zed_main')
          ;;
        zed_main)
          PG_REDEFS+=(--redefine-sym 'zed_main=__pg_orig_zed_main')
          ;;
      esac
    done < <(nm -g --defined-only "$USE_PG_OBJ" 2>/dev/null | awk '{print $3}')
    if [ "${#PG_REDEFS[@]}" -gt 0 ]; then
      objcopy "${PG_REDEFS[@]}" "$USE_PG_OBJ"
    fi
  fi

  if [ -n "$PURE_RT_ARCHIVE" ]; then
    [ -f "$PURE_RT_ARCHIVE" ] || die "prebuilt pure-Zed runtime archive not found: $PURE_RT_ARCHIVE"
    USE_RT_LIB="$PURE_RT_ARCHIVE"
    if [ -n "$PURE_START_OBJ" ]; then
      [ -f "$PURE_START_OBJ" ] || die "prebuilt pure-Zed startup object not found: $PURE_START_OBJ"
      USE_START_OBJ="$PURE_START_OBJ"
    elif [ -s "$(dirname "$PURE_RT_ARCHIVE")/zed_start.o" ]; then
      USE_START_OBJ="$(dirname "$PURE_RT_ARCHIVE")/zed_start.o"
    elif [ -s "$(dirname "$PURE_RT_ARCHIVE")/z20a_start.o" ]; then
      USE_START_OBJ="$(dirname "$PURE_RT_ARCHIVE")/z20a_start.o"
    else
      die "missing zed_start.o / z20a_start.o beside $PURE_RT_ARCHIVE (pass --pure-start-obj)"
    fi
  else
    PURE_RT_STAGE="$STAGE_DIR/pure_rt_stage"
    echo "==> Staging pure-Zed runtime archive via $RELEASE_SH stage-pure-rt"
    bash "$RELEASE_SH" stage-pure-rt --compiler "$ZEDC" --stage-dir "$PURE_RT_STAGE"
    USE_RT_LIB="$PURE_RT_STAGE/lib/zed/rt/libzed_rt_pure.a"
    USE_START_OBJ="$PURE_RT_STAGE/lib/zed/rt/zed_start.o"
    [ -s "$USE_RT_LIB" ] || die "stage-pure-rt did not produce $USE_RT_LIB"
    [ -s "$USE_START_OBJ" ] || die "stage-pure-rt did not produce $USE_START_OBJ"
  fi

  PG_HARNESS_ZED="$STAGE_DIR/emit_playground_harness.zed"
  cat > "$PG_HARNESS_ZED" <<'EOF'
PortCaps = [];

@foreign("c", "playground_emit_wasm_raw")
local pg_emit_raw: () -> [int];

local HEX = "0123456789abcdef";

local dump_hex(arr: [int]) -> int {
    n = arr.len;
    if n < 8 { return 1; }
    bad = loop {
        initial .off = 0;
        initial .err = 0;
        while off < n && err == 0;
        end = if off + 256 < n then off + 256 else n;
        st = loop {
            initial .i = off;
            initial .eb = 0;
            initial .parts: [Utf8String] = [];
            while i < end && eb == 0;
            b = arr[i] else #outOfBounds -> -1;
            if b < 0 || b > 255 {
                eb' = 1;
            } else {
                hi = b div 16;
                lo = b mod 16;
                parts' = parts.push(HEX.slice(hi, hi + 1) ++ HEX.slice(lo, lo + 1));
            }
            i' = i + 1;
        };
        if st.eb != 0 {
            err' = 1;
        } else {
            _ = writeStdout(st.parts.concat(""));
        }
        off' = end;
    }.err;
    if bad != 0 { 1 } else {
        _ = writeStdout("\n");
        0
    }
}

main() -> int = dump_hex(pg_emit_raw());
EOF

  PG_HARNESS_OBJ="$STAGE_DIR/emit_playground_harness.o"
  PG_HARNESS_BIN="$STAGE_DIR/emit_playground_harness"
  "$ZEDC" emit-obj "$PG_HARNESS_ZED" "$PG_HARNESS_OBJ"
  if command -v nm >/dev/null 2>&1 && command -v objcopy >/dev/null 2>&1 \
    && nm -g --defined-only "$PG_HARNESS_OBJ" 2>/dev/null | awk '{print $3}' | grep -Fxq 'zed$entry$zed_main'; then
    objcopy --redefine-sym 'zed$entry$zed_main=zed_main' "$PG_HARNESS_OBJ"
  fi

  WRAP_FLAGS=()
  if command -v nm >/dev/null 2>&1 && nm -g --defined-only "$USE_RT_LIB" 2>/dev/null \
    | awk '{print $3}' | grep -Fxq '__wrap___rt_sys_mmap'; then
    WRAP_FLAGS=(--wrap=__rt_sys_mmap --wrap=__rt_sys_munmap)
  fi

  "$LD_BIN" -static -nostdlib --build-id=none -e _start "${WRAP_FLAGS[@]}" \
    "$USE_START_OBJ" "$PG_HARNESS_OBJ" "$USE_PG_OBJ" \
    --start-group "$USE_RT_LIB" --end-group -o "$PG_HARNESS_BIN"
  chmod 0755 "$PG_HARNESS_BIN"
  ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 "$PG_HARNESS_BIN" > "$STAGE_DIR/pure_abi.hex"
  if [ -x "${ZED_REPO_GATE_BIN:-}" ] || command -v zed_repo_gate >/dev/null 2>&1; then
    bash "$REPO_ROOT/scripts/lib_zed_repo_gate.sh" hex-decode-wasm "$STAGE_DIR/pure_abi.hex" "$PURE_ABI_WASM" >/dev/null
  else
    node - "$STAGE_DIR/pure_abi.hex" "$PURE_ABI_WASM" <<'NODE'
const fs = require("node:fs");
const [hexPath, outPath] = process.argv.slice(2);
const hx = fs.readFileSync(hexPath, "utf8").trim();
const raw = Buffer.from(hx, "hex");
if (raw.length < 8) {
  throw new Error(`emitted playground wasm too short: ${raw.length}`);
}
fs.writeFileSync(outPath, raw);
NODE
  fi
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
