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

COMPILER="${ZEDC_BIN:-}"
STAGE1_BIN=""
FIXTURES_DIR="zed/tests/riscv64_qemu_parity"
REQUIRE_QEMU=0
BUILD_STAGE1=0
MIN_FIXTURES=15

usage() {
  cat <<'USAGE'
Usage: scripts/run_riscv64_qemu_parity.sh --compiler <PATH> [OPTIONS]

Options:
  --compiler <PATH>      Compiler binary (uses directly if it supports emit-riscv64, else builds
                         current-tree stage1 from main.zed; required unless --stage1 or ZEDC_BIN
                         is provided)
  --stage1 <PATH>        Pre-built current-tree stage1 binary supporting emit-riscv64
  --build-stage1         Always rebuild current-tree stage1 from zed/selfhost/stage1_driver/main.zed
  --fixtures-dir <DIR>   Directory containing p[0-9][0-9]_*.zed fixtures
                         (default: zed/tests/riscv64_qemu_parity)
  --require-qemu         Fail if qemu-riscv64 or an RV64 cross-C compiler is unavailable (for CI)
  -h, --help             Show this help message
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

command -v gcc >/dev/null 2>&1 || { echo "ERROR: host gcc is required" >&2; exit 1; }
[ -d "$FIXTURES_DIR" ] || { echo "ERROR: fixtures directory missing: $FIXTURES_DIR" >&2; exit 1; }

detect_rv64_cc
detect_qemu_rv64

HAVE_RV64_CC=0
HAVE_QEMU=0
[ "${#RV64_CC_CMD[@]}" -gt 0 ] && HAVE_RV64_CC=1
[ "${#QEMU_CMD[@]}" -gt 0 ] && HAVE_QEMU=1

if [ "$REQUIRE_QEMU" -eq 1 ]; then
  if [ "$HAVE_RV64_CC" -ne 1 ] || [ "$HAVE_QEMU" -ne 1 ]; then
    echo "ERROR: --require-qemu set, but rv64_cc=${HAVE_RV64_CC} qemu_riscv64=${HAVE_QEMU}" >&2
    exit 1
  fi
fi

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
  -c zed/selfhost/stage1_driver/rt_shim.c -o dist/r3_emit_riscv64_parity/rt_x64.o

if [ "$HAVE_RV64_CC" -eq 1 ]; then
  if [ "$RV64_CC_IS_GCC" -eq 1 ]; then
    "${RV64_CC_CMD[@]}" -O2 -g0 -Wall -Wextra -Werror -fno-strict-aliasing \
      -c zed/selfhost/stage1_driver/rt_shim.c -o dist/r3_emit_riscv64_parity/rt_rv64.o
  else
    "${RV64_CC_CMD[@]}" -O2 -g0 -Wall -Wextra -fno-strict-aliasing \
      -c zed/selfhost/stage1_driver/rt_shim.c -o dist/r3_emit_riscv64_parity/rt_rv64.o
  fi
fi

if [ -n "$STAGE1_BIN" ]; then
  [ -x "$STAGE1_BIN" ] || { echo "ERROR: --stage1 binary not executable: $STAGE1_BIN" >&2; exit 1; }
  STAGE1_EXE="$STAGE1_BIN"
else
  resolve_compiler
  printf 'main() -> int = 0;\n' > dist/r3_emit_riscv64_parity/probe.zed
  if [ "$BUILD_STAGE1" -eq 0 ] \
    && "$COMPILER" emit-riscv64 dist/r3_emit_riscv64_parity/probe.zed dist/r3_emit_riscv64_parity/probe_rv64.o >/dev/null 2>&1 \
    && verify_rv64_elf_obj dist/r3_emit_riscv64_parity/probe_rv64.o >/dev/null 2>&1; then
    STAGE1_EXE="$COMPILER"
  else
    echo "==> Building stage1 from zed/selfhost/stage1_driver/main.zed using ${COMPILER}..."
    if "$COMPILER" emit-obj dist/r3_emit_riscv64_parity/probe.zed dist/r3_emit_riscv64_parity/probe.o >/dev/null 2>&1 \
      && [ -s dist/r3_emit_riscv64_parity/probe.o ]; then
      "$COMPILER" emit-obj zed/selfhost/stage1_driver/main.zed dist/r3_emit_riscv64_parity/stage1.o
    else
      "$COMPILER" build --emit-obj zed/selfhost/stage1_driver/main.zed -o dist/r3_emit_riscv64_parity/stage1.o
    fi
    gcc -O2 -g0 -no-pie -fno-strict-aliasing \
      dist/r3_emit_riscv64_parity/entry.c \
      dist/r3_emit_riscv64_parity/rt_x64.o \
      dist/r3_emit_riscv64_parity/stage1.o \
      -o dist/r3_emit_riscv64_parity/stage1
    STAGE1_EXE="dist/r3_emit_riscv64_parity/stage1"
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
  ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 "$STAGE1_EXE" emit-riscv64 "$src" "$rv64_obj" >/dev/null
  verify_rv64_elf_obj "$rv64_obj"

  gcc -O2 -g0 -no-pie -fno-strict-aliasing \
    dist/r3_emit_riscv64_parity/entry.c \
    dist/r3_emit_riscv64_parity/rt_x64.o \
    "$x64_obj" -o "$x64_bin"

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

  if [ "$HAVE_RV64_CC" -eq 1 ]; then
    "${RV64_CC_CMD[@]}" -O2 -g0 -no-pie -fno-strict-aliasing \
      dist/r3_emit_riscv64_parity/entry.c \
      dist/r3_emit_riscv64_parity/rt_rv64.o \
      "$rv64_obj" -o "$rv64_bin"
  fi

  if [ "$HAVE_RV64_CC" -eq 1 ] && [ "$HAVE_QEMU" -eq 1 ]; then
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
