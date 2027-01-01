#!/usr/bin/env bash
# run_riscv64_qemu_parity.sh — Local & CI runner for stage1 emit-riscv64 vs native x86-64 parity (R3).
#
# Builds the current-tree pure-Zed stage1 compiler from `zed/selfhost/stage1_driver/main.zed` (unless
# `--stage1` is supplied), compiles every `zed/tests/riscv64_qemu_parity/p[0-9][0-9]_*.zed` fixture to
# both x86-64 and RISC-V 64-bit LP64D ELF64 objects, verifies every RV64 ELF64 header, and runs x86-64
# and (when `qemu-riscv64` + an RV64 cross-C compiler are available, or always under `--require-qemu`)
# `qemu-riscv64` binaries under `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`, checking exact exit-code,
# stdout, and stderr parity bit-for-bit.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/.." && pwd)"
BUILD_RELEASE_SCRIPT="${REPO_ROOT}/scripts/build_pure_zed_release.sh"

COMPILER="${ZEDC_BIN:-}"
STAGE1_BIN=""
FIXTURES_DIR="zed/tests/riscv64_qemu_parity"
REQUIRE_QEMU=0
BUILD_STAGE1=0
MIN_FIXTURES=15
PURE_RT_ARCHIVE="${ZED_RT_PURE_ARCHIVE:-}"
PURE_START_OBJ="${ZED_START_OBJ:-}"
LD_BIN="${ZED_LD:-}"
RV64_RT_ARCHIVE="${ZED_RV64_RT_ARCHIVE:-}"
RV64_START_OBJ="${ZED_RV64_START_OBJ:-}"
RV64_RT_SHIM_OBJ="${RV64_RT_SHIM_O:-}"
EXPLICIT_ZERO_C_SHIM=0
MODE_LEGACY_C_SHIM=0
USE_PURE_X64_RT=1

usage() {
  cat <<'USAGE'
Usage: scripts/run_riscv64_qemu_parity.sh --compiler <PATH> [OPTIONS]

Options:
  --compiler <PATH>         Compiler binary (uses directly if it supports emit-riscv64, else builds
                            current-tree stage1 from main.zed; required unless --stage1 or ZEDC_BIN
                            is provided)
  --stage1 <PATH>           Pre-built current-tree stage1 binary supporting emit-riscv64
  --build-stage1            Always rebuild current-tree stage1 from zed/selfhost/stage1_driver/main.zed
  --fixtures-dir <DIR>      Directory containing p[0-9][0-9]_*.zed fixtures
                            (default: zed/tests/riscv64_qemu_parity)
  --pure-rt-archive <PATH>  Prebuilt pure-Zed x86-64 libzed_rt_pure.a (default: auto-probed or staged)
  --pure-start-obj <PATH>   Prebuilt pure-Zed x86-64 zed_start.o (default: auto-probed or staged)
  --ld <PATH>               Pure static ELF linker for x86-64 (default: ld.lld or ld)
  --rv64-rt-archive <PATH>  Optional prebuilt pure-Zed RV64 runtime archive
  --rv64-start-obj <PATH>   Optional prebuilt pure-Zed RV64 startup object
  --rv64-rt-shim <PATH>     Optional prebuilt RV64 rt_shim.o object
  --zero-c-shim             DEFAULT on x86-64 host: link x86-64 binaries with pure-Zed libzed_rt_pure.a + zed_start.o
  --legacy-c-shim           Explicitly opt in to legacy rt_shim.c linking while present on disk
  --require-qemu            Fail if qemu-riscv64 or an RV64 cross-C compiler is unavailable (for CI)
  -h, --help                Show this help message
USAGE
}

while [ "$#" -gt 0 ]; do
  case "$1" in
    --compiler)
      [ "$#" -ge 2 ] || { echo "ERROR: --compiler requires a path" >&2; exit 2; }
      COMPILER="$2"
      shift 2
      ;;
    --stage1)
      [ "$#" -ge 2 ] || { echo "ERROR: --stage1 requires a path" >&2; exit 2; }
      STAGE1_BIN="$2"
      shift 2
      ;;
    --build-stage1)
      BUILD_STAGE1=1
      shift
      ;;
    --fixtures-dir)
      [ "$#" -ge 2 ] || { echo "ERROR: --fixtures-dir requires a directory" >&2; exit 2; }
      FIXTURES_DIR="$2"
      shift 2
      ;;
    --pure-rt-archive)
      [ "$#" -ge 2 ] || { echo "ERROR: --pure-rt-archive requires a path" >&2; exit 2; }
      PURE_RT_ARCHIVE="$2"
      shift 2
      ;;
    --pure-start-obj)
      [ "$#" -ge 2 ] || { echo "ERROR: --pure-start-obj requires a path" >&2; exit 2; }
      PURE_START_OBJ="$2"
      shift 2
      ;;
    --ld)
      [ "$#" -ge 2 ] || { echo "ERROR: --ld requires a path" >&2; exit 2; }
      LD_BIN="$2"
      shift 2
      ;;
    --rv64-rt-archive)
      [ "$#" -ge 2 ] || { echo "ERROR: --rv64-rt-archive requires a path" >&2; exit 2; }
      RV64_RT_ARCHIVE="$2"
      shift 2
      ;;
    --rv64-start-obj)
      [ "$#" -ge 2 ] || { echo "ERROR: --rv64-start-obj requires a path" >&2; exit 2; }
      RV64_START_OBJ="$2"
      shift 2
      ;;
    --rv64-rt-shim)
      [ "$#" -ge 2 ] || { echo "ERROR: --rv64-rt-shim requires a path" >&2; exit 2; }
      RV64_RT_SHIM_OBJ="$2"
      shift 2
      ;;
    --zero-c-shim)
      EXPLICIT_ZERO_C_SHIM=1
      shift
      ;;
    --legacy-c-shim)
      MODE_LEGACY_C_SHIM=1
      shift
      ;;
    --require-qemu)
      REQUIRE_QEMU=1
      shift
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    *)
      echo "ERROR: unknown argument: $1" >&2
      usage >&2
      exit 2
      ;;
  esac
done

if [ "$EXPLICIT_ZERO_C_SHIM" -eq 1 ] && [ "$MODE_LEGACY_C_SHIM" -eq 1 ]; then
  echo "ERROR: --zero-c-shim forbids --legacy-c-shim" >&2
  exit 2
fi
if [ "$MODE_LEGACY_C_SHIM" -eq 1 ]; then
  USE_PURE_X64_RT=0
fi

cd "$REPO_ROOT"

cleanup_work() {
  cd "$REPO_ROOT" 2>/dev/null || return 0
  rm -rf --one-file-system --preserve-root=all dist/r3_emit_riscv64_parity
  rmdir dist 2>/dev/null || true
}
trap cleanup_work EXIT

rm -rf --one-file-system --preserve-root=all dist/r3_emit_riscv64_parity
mkdir -p dist/r3_emit_riscv64_parity

resolve_compiler() {
  if [ -z "$COMPILER" ]; then
    echo "ERROR: compiler required: pass --compiler <path> (or --stage1 <path> or set ZEDC_BIN=<path>)" >&2
    exit 1
  fi
  [ -x "$COMPILER" ] || { echo "ERROR: compiler not executable: $COMPILER" >&2; exit 1; }
}

RV64_CC_CMD=()
RV64_CC_IS_GCC=0
detect_rv64_cc() {
  if [ -n "${RV64_CC:-}" ]; then
    read -r -a RV64_CC_CMD <<< "$RV64_CC"
    case "${RV64_CC_CMD[0]}" in *gcc*) RV64_CC_IS_GCC=1 ;; esac
  elif command -v riscv64-linux-gnu-gcc >/dev/null 2>&1; then
    RV64_CC_CMD=(riscv64-linux-gnu-gcc)
    RV64_CC_IS_GCC=1
  elif [ -x "${HOME}/.cache/zed-test-deps/bin/riscv64-cc" ]; then
    RV64_CC_CMD=("${HOME}/.cache/zed-test-deps/bin/riscv64-cc")
  elif command -v zig >/dev/null 2>&1; then
    RV64_CC_CMD=(zig cc -target riscv64-linux-gnu)
  elif [ -x /opt/zig-x86_64-linux-0.18.0-dev.1005+75d48dfff/zig ]; then
    RV64_CC_CMD=(/opt/zig-x86_64-linux-0.18.0-dev.1005+75d48dfff/zig cc -target riscv64-linux-gnu)
  fi
}

QEMU_CMD=()
detect_qemu_rv64() {
  local qbin="${QEMU_RISCV64:-}"
  if [ -z "$qbin" ]; then
    if command -v qemu-riscv64 >/dev/null 2>&1; then
      qbin="$(command -v qemu-riscv64)"
    elif command -v qemu-riscv64-static >/dev/null 2>&1; then
      qbin="$(command -v qemu-riscv64-static)"
    fi
  fi
  if [ -z "$qbin" ]; then
    return 0
  fi
  local sysroot="${QEMU_LD_PREFIX:-}"
  if [ -z "$sysroot" ]; then
    if [ -d /usr/riscv64-linux-gnu ]; then
      sysroot="/usr/riscv64-linux-gnu"
    elif [ -d "${HOME}/.cache/zed-test-deps/riscv64/usr/riscv64-linux-gnu" ]; then
      sysroot="${HOME}/.cache/zed-test-deps/riscv64/usr/riscv64-linux-gnu"
    fi
  fi
  if [ -n "$sysroot" ]; then
    QEMU_CMD=("$qbin" -L "$sysroot")
  else
    QEMU_CMD=("$qbin")
  fi
}

verify_rv64_elf_obj() {
  local obj="$1"
  [ -s "$obj" ] || { echo "FAIL: missing or empty RV64 ELF object: $obj" >&2; return 1; }
  local hdr
  hdr="$(od -An -tx1 -N 52 "$obj" | tr -d ' \n\r\t')"
  if [ "${#hdr}" -lt 104 ]; then
    echo "FAIL: truncated ELF64 header in $obj" >&2
    return 1
  fi
  local magic_ei="${hdr:0:12}"
  local type_em="${hdr:32:8}"
  local e_flags="${hdr:96:8}"
  if [ "$magic_ei" != "7f454c460201" ] || [ "$type_em" != "0100f300" ] || [ "$e_flags" != "04000000" ]; then
    echo "FAIL: bad RV64 LP64D ELF64 header in $obj (ei=$magic_ei te=$type_em ef=$e_flags)" >&2
    return 1
  fi
}

parse_expected_exit() {
  local src="$1"
  local rc_line
  rc_line="$(head -n 10 "$src" | grep -E 'expect-exit:[[:space:]]*[0-9]+' | head -n 1 || true)"
  if [ -n "$rc_line" ]; then
    printf '%s\n' "$rc_line" | sed -E 's/.*expect-exit:[[:space:]]*([0-9]+).*/\1/'
  else
    echo "0"
  fi
}

[ -d "$FIXTURES_DIR" ] || { echo "ERROR: fixtures directory missing: $FIXTURES_DIR" >&2; exit 1; }

if [ "$USE_PURE_X64_RT" -eq 1 ]; then
  if [ -z "$LD_BIN" ]; then
    for cand in ld.lld ld; do
      if command -v "$cand" >/dev/null 2>&1; then
        LD_BIN="$cand"
        break
      fi
    done
  fi
  [ -n "$LD_BIN" ] || { echo "ERROR: no pure static ELF linker (ld.lld or ld) found on PATH" >&2; exit 1; }
else
  command -v gcc >/dev/null 2>&1 || { echo "ERROR: host gcc is required for --legacy-c-shim" >&2; exit 1; }
fi

detect_rv64_cc
detect_qemu_rv64

HAVE_RV64_CC=0
HAVE_QEMU=0
[ "${#RV64_CC_CMD[@]}" -gt 0 ] && HAVE_RV64_CC=1
[ "${#QEMU_CMD[@]}" -gt 0 ] && HAVE_QEMU=1

RT_SHIM_C_PATH="zed/selfhost/stage1_driver/rt_shim.c"
RV64_RT_MODE="none"
if [ -n "$RV64_RT_ARCHIVE" ] && [ -n "$RV64_START_OBJ" ] && [ -s "$RV64_RT_ARCHIVE" ] && [ -s "$RV64_START_OBJ" ]; then
  RV64_RT_MODE="pure"
elif [ "$USE_PURE_X64_RT" -eq 1 ] && [ -z "$RV64_RT_SHIM_OBJ" ] && [ -f "$BUILD_RELEASE_SCRIPT" ]; then
  # Auto-stage pure-Zed riscv64-linux libzed_rt_pure.a + zed_start.o (Zero-C-Shim default; works post-delete!)
  rv64_comp_for_rt="${STAGE1_BIN:-$COMPILER}"
  if [ -z "$rv64_comp_for_rt" ]; then
    resolve_compiler
    rv64_comp_for_rt="${STAGE1_BIN:-$COMPILER}"
  fi
  if [ -n "$rv64_comp_for_rt" ] && [ -x "$rv64_comp_for_rt" ]; then
    if bash "$BUILD_RELEASE_SCRIPT" stage-pure-rt \
      --target riscv64-linux \
      --stage-dir "dist/r3_emit_riscv64_parity/pure_rv64_rt_stage" \
      --compiler "$rv64_comp_for_rt"; then
      RV64_RT_ARCHIVE="dist/r3_emit_riscv64_parity/pure_rv64_rt_stage/lib/zed/rt/libzed_rt_pure.a"
      RV64_START_OBJ="dist/r3_emit_riscv64_parity/pure_rv64_rt_stage/lib/zed/rt/zed_start.o"
      if [ -s "$RV64_RT_ARCHIVE" ] && [ -s "$RV64_START_OBJ" ]; then
        RV64_RT_MODE="pure"
      fi
    fi
  fi
fi
if [ "$RV64_RT_MODE" = "none" ]; then
  if [ -n "$RV64_RT_SHIM_OBJ" ] && [ -s "$RV64_RT_SHIM_OBJ" ] && [ "$HAVE_RV64_CC" -eq 1 ]; then
    RV64_RT_MODE="legacy_obj"
  elif [ "$HAVE_RV64_CC" -eq 1 ] && [ -f "$RT_SHIM_C_PATH" ]; then
    RV64_RT_MODE="legacy_src"
  fi
fi

if [ "$REQUIRE_QEMU" -eq 1 ]; then
  if [ "$HAVE_QEMU" -ne 1 ] || [ "$RV64_RT_MODE" = "none" ]; then
    echo "ERROR: --require-qemu set, but rv64_rt_mode=${RV64_RT_MODE} rv64_cc=${HAVE_RV64_CC} qemu_riscv64=${HAVE_QEMU}" >&2
    exit 1
  fi
fi

ensure_x64_pure_rt() {
  local comp_for_rt="${STAGE1_BIN:-$COMPILER}"
  if [ -z "$PURE_RT_ARCHIVE" ] && [ -z "$PURE_START_OBJ" ] && [ -n "$comp_for_rt" ]; then
    local sib_rt
    sib_rt="$(cd "$(dirname "$comp_for_rt")/.." 2>/dev/null && pwd)/lib/zed/rt"
    if [ -s "${sib_rt}/libzed_rt_pure.a" ] && [ -s "${sib_rt}/zed_start.o" ]; then
      PURE_RT_ARCHIVE="${sib_rt}/libzed_rt_pure.a"
      PURE_START_OBJ="${sib_rt}/zed_start.o"
    fi
  fi
  if [ -n "$PURE_RT_ARCHIVE" ] && [ -z "$PURE_START_OBJ" ]; then
    PURE_START_OBJ="$(dirname "$PURE_RT_ARCHIVE")/zed_start.o"
  elif [ -z "$PURE_RT_ARCHIVE" ] && [ -n "$PURE_START_OBJ" ]; then
    PURE_RT_ARCHIVE="$(dirname "$PURE_START_OBJ")/libzed_rt_pure.a"
  fi
  if [ -z "$PURE_RT_ARCHIVE" ] || [ -z "$PURE_START_OBJ" ]; then
    [ -n "$comp_for_rt" ] || resolve_compiler
    comp_for_rt="${STAGE1_BIN:-$COMPILER}"
    bash "$BUILD_RELEASE_SCRIPT" stage-pure-rt \
      --stage-dir "dist/r3_emit_riscv64_parity/pure_rt_stage" \
      --compiler "$comp_for_rt"
    PURE_RT_ARCHIVE="dist/r3_emit_riscv64_parity/pure_rt_stage/lib/zed/rt/libzed_rt_pure.a"
    PURE_START_OBJ="dist/r3_emit_riscv64_parity/pure_rt_stage/lib/zed/rt/zed_start.o"
  fi
  [ -s "$PURE_RT_ARCHIVE" ] || { echo "ERROR: missing pure-Zed runtime archive: $PURE_RT_ARCHIVE" >&2; exit 1; }
  [ -s "$PURE_START_OBJ" ] || { echo "ERROR: missing pure-Zed startup object: $PURE_START_OBJ" >&2; exit 1; }
}

link_x64_bin() {
  local obj_in="$1" bin_out="$2"
  if [ "$USE_PURE_X64_RT" -eq 1 ]; then
    local -a wrap_flags=()
    if command -v nm >/dev/null 2>&1 && nm -g --defined-only "$PURE_RT_ARCHIVE" 2>/dev/null \
      | awk '$3 == "__wrap___rt_sys_mmap" { found = 1 } END { exit !found }'; then
      wrap_flags=(--wrap=__rt_sys_mmap --wrap=__rt_sys_munmap)
    fi
    "$LD_BIN" -static -nostdlib --build-id=none -e _start ${wrap_flags[@]+"${wrap_flags[@]}"} \
      "$PURE_START_OBJ" "$obj_in" \
      --start-group "$PURE_RT_ARCHIVE" --end-group \
      -o "$bin_out"
    chmod 0755 "$bin_out"
  else
    gcc -O2 -g0 -no-pie -fno-strict-aliasing \
      dist/r3_emit_riscv64_parity/entry.c \
      dist/r3_emit_riscv64_parity/rt_x64.o \
      "$obj_in" -o "$bin_out"
  fi
}

if [ "$USE_PURE_X64_RT" -eq 1 ]; then
  ensure_x64_pure_rt
else
  [ -f "$RT_SHIM_C_PATH" ] || { echo "ERROR: --legacy-c-shim requested, but $RT_SHIM_C_PATH not found" >&2; exit 1; }
  cat > dist/r3_emit_riscv64_parity/entry.c <<'EOF'
#include <stdint.h>
extern void s1_init_argv(int argc, char **argv);
extern int64_t zed_main(int64_t m);
int main(int argc, char **argv) {
    s1_init_argv(argc, argv);
    return (int)zed_main(0);
}
EOF
  gcc -O2 -g0 -Wall -Wextra -Werror -fno-strict-aliasing \
    -c "$RT_SHIM_C_PATH" -o dist/r3_emit_riscv64_parity/rt_x64.o
fi

if [ "$RV64_RT_MODE" = "legacy_obj" ] || [ "$RV64_RT_MODE" = "legacy_src" ]; then
  cat > dist/r3_emit_riscv64_parity/entry.c <<'EOF'
#include <stdint.h>
extern void s1_init_argv(int argc, char **argv);
extern int64_t zed_main(int64_t m);
int main(int argc, char **argv) {
    s1_init_argv(argc, argv);
    return (int)zed_main(0);
}
EOF
  if [ "$RV64_RT_MODE" = "legacy_obj" ]; then
    cp "$RV64_RT_SHIM_OBJ" dist/r3_emit_riscv64_parity/rt_rv64.o
  elif [ "$RV64_CC_IS_GCC" -eq 1 ]; then
    "${RV64_CC_CMD[@]}" -O2 -g0 -Wall -Wextra -Werror -fno-strict-aliasing \
      -c "$RT_SHIM_C_PATH" -o dist/r3_emit_riscv64_parity/rt_rv64.o
  else
    "${RV64_CC_CMD[@]}" -O2 -g0 -Wall -Wextra -fno-strict-aliasing \
      -c "$RT_SHIM_C_PATH" -o dist/r3_emit_riscv64_parity/rt_rv64.o
  fi
fi

RV64_EMIT_MODE="emit-riscv64"
if [ -n "$STAGE1_BIN" ]; then
  [ -x "$STAGE1_BIN" ] || { echo "ERROR: --stage1 binary not executable: $STAGE1_BIN" >&2; exit 1; }
  STAGE1_EXE="$STAGE1_BIN"
  printf 'main() -> int = 0;\n' > dist/r3_emit_riscv64_parity/probe.zed
  if "$STAGE1_EXE" emit-obj --target riscv64-linux dist/r3_emit_riscv64_parity/probe.zed dist/r3_emit_riscv64_parity/probe_rv64.o >/dev/null 2>&1 \
    && verify_rv64_elf_obj dist/r3_emit_riscv64_parity/probe_rv64.o >/dev/null 2>&1; then
    RV64_EMIT_MODE="emit-obj-target"
  fi
else
  resolve_compiler
  printf 'main() -> int = 0;\n' > dist/r3_emit_riscv64_parity/probe.zed
  if [ "$BUILD_STAGE1" -eq 0 ] \
    && "$COMPILER" emit-obj --target riscv64-linux dist/r3_emit_riscv64_parity/probe.zed dist/r3_emit_riscv64_parity/probe_rv64.o >/dev/null 2>&1 \
    && verify_rv64_elf_obj dist/r3_emit_riscv64_parity/probe_rv64.o >/dev/null 2>&1; then
    STAGE1_EXE="$COMPILER"
    RV64_EMIT_MODE="emit-obj-target"
  elif [ "$BUILD_STAGE1" -eq 0 ] \
    && "$COMPILER" emit-riscv64 dist/r3_emit_riscv64_parity/probe.zed dist/r3_emit_riscv64_parity/probe_rv64.o >/dev/null 2>&1 \
    && verify_rv64_elf_obj dist/r3_emit_riscv64_parity/probe_rv64.o >/dev/null 2>&1; then
    STAGE1_EXE="$COMPILER"
    RV64_EMIT_MODE="emit-riscv64"
  else
    echo "==> Building stage1 from zed/selfhost/stage1_driver/main.zed using ${COMPILER}..."
    if "$COMPILER" emit-obj dist/r3_emit_riscv64_parity/probe.zed dist/r3_emit_riscv64_parity/probe.o >/dev/null 2>&1 \
      && [ -s dist/r3_emit_riscv64_parity/probe.o ]; then
      "$COMPILER" emit-obj zed/selfhost/stage1_driver/main.zed dist/r3_emit_riscv64_parity/stage1.o
    else
      "$COMPILER" build --emit-obj zed/selfhost/stage1_driver/main.zed -o dist/r3_emit_riscv64_parity/stage1.o
    fi
    link_x64_bin dist/r3_emit_riscv64_parity/stage1.o dist/r3_emit_riscv64_parity/stage1
    STAGE1_EXE="dist/r3_emit_riscv64_parity/stage1"
    RV64_EMIT_MODE="emit-riscv64"
  fi
fi

STAGE1_VERSION="$("$STAGE1_EXE" version 2>/dev/null | head -n 1 || "$STAGE1_EXE" --version 2>/dev/null | head -n 1 || echo "unknown")"
echo "==> Compiler: ${STAGE1_EXE} (${STAGE1_VERSION})"

mapfile -t FIXTURES < <(find "$FIXTURES_DIR" -maxdepth 1 -type f -name 'p[0-9][0-9]_*.zed' | LC_ALL=C sort)
if [ "${#FIXTURES[@]}" -lt "$MIN_FIXTURES" ]; then
  echo "ERROR: expected at least ${MIN_FIXTURES} fixtures in ${FIXTURES_DIR}, found ${#FIXTURES[@]}" >&2
  exit 1
fi

passed=0
for src in "${FIXTURES[@]}"; do
  name="$(basename "$src" .zed)"
  expected_rc="$(parse_expected_exit "$src")"
  x64_obj="dist/r3_emit_riscv64_parity/${name}_x64.o"
  rv64_obj="dist/r3_emit_riscv64_parity/${name}_rv64.o"
  x64_bin="dist/r3_emit_riscv64_parity/${name}_x64"
  rv64_bin="dist/r3_emit_riscv64_parity/${name}_rv64"
  x64_out="dist/r3_emit_riscv64_parity/${name}_x64.out"
  x64_err="dist/r3_emit_riscv64_parity/${name}_x64.err"
  rv64_out="dist/r3_emit_riscv64_parity/${name}_rv64.out"
  rv64_err="dist/r3_emit_riscv64_parity/${name}_rv64.err"

  ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 "$STAGE1_EXE" emit-obj "$src" "$x64_obj" >/dev/null
  if [ "$RV64_EMIT_MODE" = "emit-obj-target" ]; then
    ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 "$STAGE1_EXE" emit-obj --target riscv64-linux "$src" "$rv64_obj" >/dev/null
  else
    ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 "$STAGE1_EXE" emit-riscv64 "$src" "$rv64_obj" >/dev/null
  fi
  verify_rv64_elf_obj "$rv64_obj"

  link_x64_bin "$x64_obj" "$x64_bin"

  set +e
  ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 "$x64_bin" > "$x64_out" 2> "$x64_err"
  x64_rc=$?
  set -e

  if [ "$x64_rc" -ne "$expected_rc" ]; then
    echo "FAIL(${name}): x86-64 expected rc=${expected_rc}, got rc=${x64_rc}" >&2
    cat "$x64_err" >&2 || true
    exit 1
  fi
  if [ "$expected_rc" -eq 0 ] && [ ! -s "$x64_out" ]; then
    echo "FAIL(${name}): x86-64 produced empty stdout" >&2
    exit 1
  fi
  if [ "$expected_rc" -ne 0 ] && [ ! -s "$x64_out" ] && [ ! -s "$x64_err" ]; then
    echo "FAIL(${name}): non-zero exit case produced empty stdout and stderr" >&2
    exit 1
  fi

  if [ "$RV64_RT_MODE" = "pure" ]; then
    rv64_wrap_flags=()
    if command -v nm >/dev/null 2>&1 && nm -g --defined-only "$RV64_RT_ARCHIVE" 2>/dev/null \
      | awk '$3 == "__wrap___rt_sys_mmap" { found = 1 } END { exit !found }'; then
      rv64_wrap_flags=(--wrap=__rt_sys_mmap --wrap=__rt_sys_munmap)
    fi
    "$LD_BIN" -static -nostdlib --build-id=none -e _start ${rv64_wrap_flags[@]+"${rv64_wrap_flags[@]}"} \
      "$RV64_START_OBJ" "$rv64_obj" \
      --start-group "$RV64_RT_ARCHIVE" --end-group \
      -o "$rv64_bin"
    chmod 0755 "$rv64_bin"
  elif [ "$RV64_RT_MODE" = "legacy_obj" ] || [ "$RV64_RT_MODE" = "legacy_src" ]; then
    "${RV64_CC_CMD[@]}" -O2 -g0 -no-pie -fno-strict-aliasing \
      dist/r3_emit_riscv64_parity/entry.c \
      dist/r3_emit_riscv64_parity/rt_rv64.o \
      "$rv64_obj" -o "$rv64_bin"
  fi

  if [ "$RV64_RT_MODE" != "none" ] && [ "$HAVE_QEMU" -eq 1 ]; then
    set +e
    ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 "${QEMU_CMD[@]}" "$rv64_bin" > "$rv64_out" 2> "$rv64_err"
    rv64_rc=$?
    set -e
    if [ "$rv64_rc" -ne "$expected_rc" ]; then
      echo "FAIL(${name}): expected rc=${expected_rc}, got x86_64=${x64_rc} riscv64=${rv64_rc}" >&2
      cat "$rv64_err" >&2 || true
      exit 1
    fi
    if ! diff -u "$x64_out" "$rv64_out"; then
      echo "FAIL(${name}): stdout mismatch between native x86-64 and qemu-riscv64" >&2
      exit 1
    fi
    if ! diff -u "$x64_err" "$rv64_err"; then
      echo "FAIL(${name}): stderr mismatch between native x86-64 and qemu-riscv64" >&2
      exit 1
    fi
    summary_txt="$(tr '\n' ' ' < "$rv64_out")$(tr '\n' ' ' < "$rv64_err")"
    echo "PARITY_OK ${name}: rc=${rv64_rc} out=${summary_txt}"
  elif [ "$HAVE_RV64_CC" -eq 1 ]; then
    summary_txt="$(tr '\n' ' ' < "$x64_out")$(tr '\n' ' ' < "$x64_err")"
    echo "X64_AND_RV64_LINK_OK ${name}: rc=${x64_rc} elf=EM_RISCV(LP64D) out=${summary_txt}"
  else
    summary_txt="$(tr '\n' ' ' < "$x64_out")$(tr '\n' ' ' < "$x64_err")"
    echo "X64_AND_RV64_OBJ_OK ${name}: rc=${x64_rc} elf=EM_RISCV(LP64D) out=${summary_txt}"
  fi

  passed=$((passed + 1))
done

if [ "$HAVE_RV64_CC" -eq 1 ] && [ "$HAVE_QEMU" -eq 1 ]; then
  echo "==> R3 stage1 emit-riscv64 QEMU vs x86-64 parity passed (${passed}/${#FIXTURES[@]} cases, compiler=\"${STAGE1_VERSION}\", ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1)"
elif [ "$HAVE_RV64_CC" -eq 1 ]; then
  echo "==> R3 stage1 x86-64 strict run + emit-riscv64 ELF64 object + RV64 cross-link passed (${passed}/${#FIXTURES[@]} cases, compiler=\"${STAGE1_VERSION}\"; qemu-riscv64 not installed locally)"
else
  echo "==> R3 stage1 x86-64 strict run + emit-riscv64 ELF64 object check passed (${passed}/${#FIXTURES[@]} cases, compiler=\"${STAGE1_VERSION}\"; rv64 cross-cc/qemu-riscv64 not installed locally)"
fi
