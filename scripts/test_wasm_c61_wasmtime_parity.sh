#!/usr/bin/env bash
# End-to-end live differential verification harness for Claude C61 / C59 / C60 / C63 (Wasm32/WASI).
#
# Compiles real Zed programs to BOTH native x86-64 (default: pure-Zed `libzed_rt_pure.a` +
# `zed_start.o` via `ld.lld`/`ld -static -nostdlib`; explicit `RT_OBJ`/`MAIN_OBJ` legacy fallback)
# AND Wasm32/WASI (via `$ZEDC_CROSS build --target wasm32-wasip1 --wasi`), validates EVERY emitted `.wasm` binary with
# `wasm-validate`, executes it with `wasmtime`, and compares stdout, exit codes, and checked-overflow
# trap behavior against native x86-64 across all 13 rows of `CLAUDE_AUDIT.md` C61 plus monotonic clock,
# RFC 3629 UTF-8 validation, surrogate rejection, `f2i` NaN/out-of-range handling, and C60 WASI exit
# status normalization.
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/.." && pwd)"
BUILD_RELEASE_SCRIPT="$REPO_ROOT/scripts/build_pure_zed_release.sh"
ZEDC="${ZEDC:-${ZED_COMPILER:-/tmp/stage2_latest}}"
ZEDC_CROSS="${ZEDC_CROSS:-${ZED_CROSS_COMPILER:-}}"
if [ -z "$ZEDC_CROSS" ] && [ -x "$(dirname "$ZEDC")/zedc-cross" ]; then
  ZEDC_CROSS="$(dirname "$ZEDC")/zedc-cross"
fi
if [ -z "$ZEDC_CROSS" ]; then
  ZEDC_CROSS="$ZEDC"
fi
PURE_RT_ARCHIVE="${ZED_RT_PURE_ARCHIVE:-}"
PURE_START_OBJ="${ZED_START_OBJ:-}"
LD_BIN="${ZED_LD:-}"
RT_OBJ="${RT_OBJ:-}"
MAIN_OBJ="${MAIN_OBJ:-}"
USE_PURE_RT=1
if [ -n "$RT_OBJ" ] || [ -n "$MAIN_OBJ" ]; then
  USE_PURE_RT=0
fi

WASM_VALIDATE="${WASM_VALIDATE:-/usr/bin/wasm-validate}"
if [ ! -x "$WASM_VALIDATE" ]; then
  WASM_VALIDATE="$(command -v wasm-validate 2>/dev/null || true)"
fi

WASMTIME="${WASMTIME:-/home/luke/.cargo/bin/wasmtime}"
if [ ! -x "$WASMTIME" ]; then
  WASMTIME="$(command -v wasmtime 2>/dev/null || true)"
fi

CC_BIN="${CC:-}"
if [ "$USE_PURE_RT" -eq 0 ] && [ -z "$CC_BIN" ]; then
  for cand in gcc clang cc; do
    if command -v "$cand" >/dev/null 2>&1; then
      CC_BIN="$cand"
      break
    fi
  done
fi

if [ "$USE_PURE_RT" -eq 1 ] && [ -z "$LD_BIN" ]; then
  for cand in ld.lld ld; do
    if command -v "$cand" >/dev/null 2>&1; then
      LD_BIN="$cand"
      break
    fi
  done
fi

die() {
  echo "ERROR: $*" >&2
  exit 1
}

[ -x "$ZEDC" ] || die "ZEDC not found or not executable: $ZEDC"
[ -x "$ZEDC_CROSS" ] || die "ZEDC_CROSS not found or not executable: $ZEDC_CROSS"
[ -n "$WASM_VALIDATE" ] && [ -x "$WASM_VALIDATE" ] || die "wasm-validate not found or not executable"
[ -n "$WASMTIME" ] && [ -x "$WASMTIME" ] || die "wasmtime not found or not executable"
if [ "$USE_PURE_RT" -eq 1 ]; then
  [ -n "$LD_BIN" ] || die "no pure static ELF linker (ld.lld or ld) found on PATH"
else
  [ -f "$RT_OBJ" ] || die "RT_OBJ not found: $RT_OBJ"
  [ -f "$MAIN_OBJ" ] || die "MAIN_OBJ not found: $MAIN_OBJ"
  [ -n "$CC_BIN" ] || die "no C compiler found (tried gcc, clang, cc)"
fi

TMP_DIR="/tmp/zed_wasm_c61_parity_$$"
cleanup() {
  rm -rf --one-file-system --preserve-root=all "$TMP_DIR"
}
trap cleanup EXIT
mkdir -p "$TMP_DIR"

if [ "$USE_PURE_RT" -eq 1 ]; then
  if [ -z "$PURE_RT_ARCHIVE" ] && [ -z "$PURE_START_OBJ" ]; then
    sib_rt="$(cd "$(dirname "$ZEDC")/.." 2>/dev/null && pwd)/lib/zed/rt"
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
    bash "$BUILD_RELEASE_SCRIPT" stage-pure-rt \
      --stage-dir "$TMP_DIR/pure_rt_stage" \
      --compiler "$ZEDC"
    PURE_RT_ARCHIVE="$TMP_DIR/pure_rt_stage/lib/zed/rt/libzed_rt_pure.a"
    PURE_START_OBJ="$TMP_DIR/pure_rt_stage/lib/zed/rt/zed_start.o"
  fi
  [ -s "$PURE_RT_ARCHIVE" ] || die "missing pure-Zed runtime archive: $PURE_RT_ARCHIVE"
  [ -s "$PURE_START_OBJ" ] || die "missing pure-Zed startup object: $PURE_START_OBJ"
fi

PASS_CNT=0
FAIL_CNT=0

record_pass() {
  PASS_CNT=$((PASS_CNT + 1))
  echo "  PASS [$1]: $2"
}

record_fail() {
  FAIL_CNT=$((FAIL_CNT + 1))
  echo "  FAIL [$1]: $2" >&2
}

compile_native() {
  local name="$1"
  local src="$2"
  local obj="$TMP_DIR/${name}.o"
  local bin="$TMP_DIR/${name}.native"
  local cerr="$TMP_DIR/${name}.nat_build.err"

  if ! "$ZEDC" emit-obj "$src" "$obj" >"$TMP_DIR/${name}.nat_emit.out" 2>"$cerr"; then
    record_fail "$name" "native emit-obj failed: $(tr '\n' ' ' <"$cerr")"
    return 1
  fi
  if [ "$USE_PURE_RT" -eq 1 ]; then
    if ! "$LD_BIN" -static -nostdlib --build-id=none -e _start \
        "$PURE_START_OBJ" "$obj" \
        --start-group "$PURE_RT_ARCHIVE" --end-group \
        -o "$bin" 2>>"$cerr"; then
      record_fail "$name" "native pure-Zed link failed: $(tr '\n' ' ' <"$cerr")"
      return 1
    fi
    chmod 0755 "$bin"
  elif ! "$CC_BIN" -O2 -no-pie -fno-strict-aliasing "$MAIN_OBJ" "$RT_OBJ" "$obj" -o "$bin" 2>>"$cerr"; then
    record_fail "$name" "native link failed: $(tr '\n' ' ' <"$cerr")"
    return 1
  fi
  return 0
}

compile_and_validate_wasm() {
  local name="$1"
  local src="$2"
  local wasm="$TMP_DIR/${name}.wasm"
  local werr="$TMP_DIR/${name}.wasm_build.err"
  local verr="$TMP_DIR/${name}.wasm_validate.err"

  if ! "$ZEDC_CROSS" build --target wasm32-wasip1 --wasi "$src" -o "$wasm" >"$TMP_DIR/${name}.wasm_emit.out" 2>"$werr"; then
    record_fail "$name" "zedc-cross wasm32-wasip1 build failed: $(tr '\n' ' ' <"$werr")"
    return 1
  fi
  if [ ! -s "$wasm" ]; then
    record_fail "$name" "emitted .wasm file is empty"
    return 1
  fi
  if ! "$WASM_VALIDATE" "$wasm" 2>"$verr"; then
    record_fail "$name" "wasm-validate FAILED: $(tr '\n' ' ' <"$verr")"
    return 1
  fi
  return 0
}

# Runs a checked-overflow / arbitrary-precision BigInt case:
# - Native x86-64 must exit 0 and match expected exact BigInt stdout (never wrap).
# - Wasm32/WASI must pass wasm-validate and EITHER match exact BigInt stdout byte-for-byte
#   with native (full Wasm BigInt runtime) OR trap non-zero in wasmtime (NEVER silently wrap).
run_trap_case() {
  local name="$1"
  local exp_native_out="$2"
  local src="$TMP_DIR/${name}.zed"
  cat >"$src"

  compile_native "$name" "$src" || return 0
  compile_and_validate_wasm "$name" "$src" || return 0

  local n_out="$TMP_DIR/${name}.nat.out"
  local n_err="$TMP_DIR/${name}.nat.err"
  local w_out="$TMP_DIR/${name}.wasm.out"
  local w_err="$TMP_DIR/${name}.wasm.err"
  local n_rc=0
  local w_rc=0

  set +e
  "$TMP_DIR/${name}.native" >"$n_out" 2>"$n_err"
  n_rc=$?
  "$WASMTIME" "$TMP_DIR/${name}.wasm" >"$w_out" 2>"$w_err"
  w_rc=$?
  set -e

  local got_nat
  got_nat="$(tr -d '\r\n' <"$n_out")"
  if [ "$n_rc" -ne 0 ] || [ "$got_nat" != "$exp_native_out" ]; then
    record_fail "$name" "native mismatch (rc=$n_rc out='$got_nat', expected rc=0 out='$exp_native_out')"
    return 0
  fi

  local got_wasm
  got_wasm="$(tr -d '\r\n' <"$w_out")"
  local wbytes
  wbytes="$(wc -c <"$TMP_DIR/${name}.wasm")"
  if [ "$w_rc" -eq 0 ] && [ "$got_wasm" = "$exp_native_out" ] && cmp -s "$w_out" "$n_out"; then
    record_pass "$name" "wasm-validate=ok wasmtime=exact-bigint-parity('$got_wasm') (${wbytes}B)"
    return 0
  fi
  if [ "$w_rc" -eq 0 ]; then
    record_fail "$name" "wasmtime did NOT trap and did NOT match BigInt (rc=0, silently wrapped/printed '$got_wasm', expected '$exp_native_out')"
    return 0
  fi
  if ! grep -Fq "wasm trap:" "$w_err"; then
    record_fail "$name" "wasmtime failed without a Wasm trap (rc=$w_rc): $(cat "$w_err")"
    return 0
  fi
  if [ -n "$got_wasm" ]; then
    record_fail "$name" "wasmtime printed unexpected output before trap: '$got_wasm' (rc=$w_rc)"
    return 0
  fi

  record_pass "$name" "wasm-validate=ok wasmtime=TRAP(rc=$w_rc) native='$got_nat' (${wbytes}B)"
}

# Runs f2i(NaN) case:
# - Native x86-64 returns #notFinite ("notFinite").
# - Wasm32/WASI must pass wasm-validate and EITHER trap non-zero OR match native "notFinite" (NEVER wrap to 0!).
run_f2i_nan_case() {
  local name="$1"
  local src="$TMP_DIR/${name}.zed"
  cat >"$src"

  compile_native "$name" "$src" || return 0
  compile_and_validate_wasm "$name" "$src" || return 0

  local n_out="$TMP_DIR/${name}.nat.out"
  local n_err="$TMP_DIR/${name}.nat.err"
  local w_out="$TMP_DIR/${name}.wasm.out"
  local w_err="$TMP_DIR/${name}.wasm.err"
  local n_rc=0
  local w_rc=0

  set +e
  "$TMP_DIR/${name}.native" >"$n_out" 2>"$n_err"
  n_rc=$?
  "$WASMTIME" "$TMP_DIR/${name}.wasm" >"$w_out" 2>"$w_err"
  w_rc=$?
  set -e

  local got_nat
  got_nat="$(tr -d '\r\n' <"$n_out")"
  if [ "$n_rc" -ne 0 ] || [ "$got_nat" != "notFinite" ]; then
    record_fail "$name" "native mismatch (rc=$n_rc out='$got_nat', expected 'notFinite')"
    return 0
  fi

  local got_wasm
  got_wasm="$(tr -d '\r\n' <"$w_out")"
  local wbytes
  wbytes="$(wc -c <"$TMP_DIR/${name}.wasm")"
  if [ "$w_rc" -ne 0 ] && [ -z "$got_wasm" ] && grep -Fq "wasm trap:" "$w_err"; then
    record_pass "$name" "wasm-validate=ok wasmtime=TRAP(rc=$w_rc) native='notFinite' (${wbytes}B)"
  elif [ "$w_rc" -eq 0 ] && cmp -s "$w_out" "$n_out"; then
    record_pass "$name" "wasm-validate=ok wasmtime=exact-parity('notFinite') (${wbytes}B)"
  else
    record_fail "$name" "wasmtime wrong behavior on f2i(NaN): rc=$w_rc out='$got_wasm'"
  fi
}

# Runs an exact native-vs-Wasm differential value parity case:
# - Compiles BOTH native x86-64 and Wasm32/WASI, runs wasm-validate, runs both, and checks
#   byte-for-byte stdout equality, exact exit-code equality, and expected output match.
run_parity_case() {
  local name="$1"
  local exp_rc="$2"
  local exp_stdout="$3"
  local src="$TMP_DIR/${name}.zed"
  cat >"$src"

  compile_native "$name" "$src" || return 0
  compile_and_validate_wasm "$name" "$src" || return 0

  local n_out="$TMP_DIR/${name}.nat.out"
  local n_err="$TMP_DIR/${name}.nat.err"
  local w_out="$TMP_DIR/${name}.wasm.out"
  local w_err="$TMP_DIR/${name}.wasm.err"
  local n_rc=0
  local w_rc=0

  set +e
  "$TMP_DIR/${name}.native" >"$n_out" 2>"$n_err"
  n_rc=$?
  "$WASMTIME" "$TMP_DIR/${name}.wasm" >"$w_out" 2>"$w_err"
  w_rc=$?
  set -e

  if [ "$n_rc" -ne "$exp_rc" ]; then
    record_fail "$name" "native exit=$n_rc expected=$exp_rc stderr='$(tr '\n' ' ' <"$n_err")'"
    return 0
  fi
  if [ "$w_rc" -ne "$n_rc" ]; then
    record_fail "$name" "exit mismatch: wasmtime=$w_rc native=$n_rc stderr='$(tr '\n' ' ' <"$w_err")'"
    return 0
  fi
  if ! cmp -s "$w_out" "$n_out"; then
    record_fail "$name" "stdout mismatch: wasmtime='$(cat "$w_out")' native='$(cat "$n_out")'"
    return 0
  fi

  local exp_file="$TMP_DIR/${name}.exp.out"
  printf '%s' "$exp_stdout" >"$exp_file"
  if ! cmp -s "$w_out" "$exp_file"; then
    record_fail "$name" "expected stdout mismatch: got='$(cat "$w_out")' expected='$exp_stdout'"
    return 0
  fi

  local wbytes
  wbytes="$(wc -c <"$TMP_DIR/${name}.wasm")"
  record_pass "$name" "wasm-validate=ok rc=${w_rc}==native stdout=exact (${wbytes}B)"
}

# Runs C60/C65 WASI _start exit-status normalization check (out-of-range return > 125 maps to 125, never 0).
run_wasi_exit_norm_case() {
  local name="$1"
  local exp_wasi_rc="$2"
  local src="$TMP_DIR/${name}.zed"
  cat >"$src"

  compile_and_validate_wasm "$name" "$src" || return 0

  local w_out="$TMP_DIR/${name}.wasm.out"
  local w_err="$TMP_DIR/${name}.wasm.err"
  local w_rc=0

  set +e
  "$WASMTIME" "$TMP_DIR/${name}.wasm" >"$w_out" 2>"$w_err"
  w_rc=$?
  set -e

  if [ "$w_rc" -ne "$exp_wasi_rc" ]; then
    record_fail "$name" "wasmtime exit=$w_rc expected=$exp_wasi_rc stderr='$(tr '\n' ' ' <"$w_err")'"
    return 0
  fi

  local wbytes
  wbytes="$(wc -c <"$TMP_DIR/${name}.wasm")"
  record_pass "$name" "wasm-validate=ok wasmtime_rc=${w_rc} (${wbytes}B)"
}

echo "=== Live C61/C59/C60/C63 Wasm32/WASI vs Native x86-64 Differential Parity Suite ==="
echo "ZEDC=$ZEDC"
echo "ZEDC_CROSS=$ZEDC_CROSS"
echo "RT_OBJ=$RT_OBJ"
echo "MAIN_OBJ=$MAIN_OBJ"
echo "WASM_VALIDATE=$WASM_VALIDATE"
echo "WASMTIME=$WASMTIME"

echo ""
echo "[Part 1/3] Checked Overflow & Out-of-Range Traps (must trap non-zero in wasmtime, never wrap)"

run_trap_case "c61_01_fact25_overflow" "15511210043330985984000000" <<'ZED'
fact(n: int) -> int = loop {
    initial .i = 1;
    initial .acc = 1;
    while .i <= n;
    .acc' = .acc * .i;
    .i' = .i + 1;
}.acc;

main(m: MainArgs) -> int {
    k = if m.args.len > 999999 then 1 else 0;
    r = fact(25 + k);
    m.stdout <- "${r}\n";
    0
}
ZED

run_trap_case "c61_02_i64max_add1_overflow" "9223372036854775808" <<'ZED'
main(m: MainArgs) -> int {
    k = if m.args.len > 999999 then 1 else 0;
    r = 9223372036854775807 + k + 1;
    m.stdout <- "${r}\n";
    0
}
ZED

run_trap_case "c61_03_i64max_mul3_overflow" "27670116110564327421" <<'ZED'
main(m: MainArgs) -> int {
    k = if m.args.len > 999999 then 1 else 0;
    r = (9223372036854775807 + k) * 3;
    m.stdout <- "${r}\n";
    0
}
ZED

run_trap_case "c61_04_square_2p32_overflow" "18446744073709551616" <<'ZED'
main(m: MainArgs) -> int {
    k = if m.args.len > 999999 then 1 else 0;
    x = 4294967296 + k;
    r = x * x;
    m.stdout <- "${r}\n";
    0
}
ZED

run_trap_case "c61_05_pow_3_50_overflow" "717897987691852588770249" <<'ZED'
main(m: MainArgs) -> int {
    k = if m.args.len > 999999 then 1 else 0;
    r = (3 + k) ^ 50;
    m.stdout <- "${r}\n";
    0
}
ZED

run_trap_case "c61_06_shl_1_70_overflow" "1180591620717411303424" <<'ZED'
main(m: MainArgs) -> int {
    k = if m.args.len > 999999 then 1 else 0;
    r = shl(1 + k, 70);
    m.stdout <- "${r}\n";
    0
}
ZED

run_trap_case "c61_07a_f2i_1e30_overflow" "1000000000000000019884624838656" <<'ZED'
main(m: MainArgs) -> int {
    x = if m.args.len > 999999 then 1.0 else 1.0e30;
    r = int(x) else #notFinite -> -99;
    m.stdout <- "${r}\n";
    0
}
ZED

run_f2i_nan_case "c61_07b_f2i_nan_checked" <<'ZED'
main(m: MainArgs) -> int {
    z = if m.args.len > 999999 then 1.0 else 0.0;
    nan = z / z;
    out = match int(nan) {
        #notFinite -> "notFinite",
        v -> "WRAPPED:${v}",
    };
    m.stdout <- out ++ "\n";
    0
}
ZED

echo ""
echo "[Part 2/3] Exact Native-vs-Wasm Value Parity (stdout & exit code byte-for-byte identical)"

run_parity_case "c61_08_nested_int_arr_eq" 0 $'true false\n' <<'ZED'
main(m: MainArgs) -> int {
    k = if m.args.len > 999999 then 1 else 0;
    eq1 = [[1, k], [2, 3]] == [[1, k], [2, 3]];
    eq2 = [[1, k], [2, 3]] == [[1, k], [2, 4]];
    s1 = if eq1 then "true" else "false";
    s2 = if eq2 then "true" else "false";
    m.stdout <- s1 ++ " " ++ s2 ++ "\n";
    0
}
ZED

run_parity_case "c61_09_str_arr_eq" 0 $'true false\n' <<'ZED'
main(m: MainArgs) -> int {
    k = if m.args.len > 999999 then 1 else 0;
    eq1 = ["x${k}", "y"] == ["x${k}", "y"];
    eq2 = ["x${k}", "y"] == ["x${k}", "z"];
    s1 = if eq1 then "true" else "false";
    s2 = if eq2 then "true" else "false";
    m.stdout <- s1 ++ " " ++ s2 ++ "\n";
    0
}
ZED

run_parity_case "c61_10_nan_arr_eq" 0 $'false\n' <<'ZED'
main(m: MainArgs) -> int {
    z = if m.args.len > 999999 then 1.0 else 0.0;
    nan = z / z;
    eq = [nan] == [nan];
    m.stdout <- if eq then "true\n" else "false\n";
    0
}
ZED

run_parity_case "c61_11_signed_zero_arr_eq" 0 $'true\n' <<'ZED'
main(m: MainArgs) -> int {
    pz = if m.args.len > 999999 then 1.0 else 0.0;
    nz = pz * (-1.0);
    eq = [pz] == [nz];
    m.stdout <- if eq then "true\n" else "false\n";
    0
}
ZED

run_parity_case "c61_12_f64_fmt_add" 0 $'0.30000000000000004\n' <<'ZED'
main(m: MainArgs) -> int {
    a = if m.args.len > 999999 then 0.2 else 0.1;
    m.stdout <- "${a + 0.2}\n";
    0
}
ZED

run_parity_case "c61_13_f64_fmt_div" 0 $'0.33333333333333337\n' <<'ZED'
main(m: MainArgs) -> int {
    a = if m.args.len > 999999 then 0.2 else 0.1;
    m.stdout <- "${a / 0.3}\n";
    0
}
ZED

run_parity_case "c61_14_alloc_loop_1m_freelist_rc" 0 $'125001250000\n' <<'ZED'
pick4(a: [int], idx: int) -> int = a[idx] else #outOfBounds -> 0;

main(m: MainArgs) -> int {
    k = if m.args.len > 999999 then 1 else 0;
    n = if m.args.len > 999999 then 10 else 1000000;
    acc = loop i {
        initial .s = 0;
        while i < n;
        a = [i, k, 3, 4];
        .s' = .s + pick4(a, bitAnd(i, 3));
    }.s;
    m.stdout <- "${acc}\n";
    0
}
ZED

echo ""
echo "[Part 3/3] Monotonic Clock, RFC 3629 UTF-8 Validation, Surrogate Rejection & C60 WASI Exit"

run_parity_case "c61_15_monotonic_clock" 0 $'clock_ok\n' <<'ZED'
spin(n: int) -> int = loop i {
    initial .acc = 0;
    while i < n;
    .acc' = .acc + bitAnd(i, 7);
}.acc;

main(m: MainArgs) -> int {
    n = if m.args.len > 999999 then 10 else 50000;
    t0 = clockNow();
    w = spin(n);
    t1 = clockNow();
    ok = t0[0] > 0 && t1[0] >= t0[0] && w > 0;
    m.stdout <- if ok then "clock_ok\n" else "clock_fail\n";
    if ok then 0 else 1
}
ZED

run_parity_case "c61_16_utf8_validation" 0 $'ok:3 bad bad bad bad\n' <<'ZED'
chk_utf8(bs: Bytes) -> Utf8String = match str_from_bytes(bs) {
    #badEncoding -> "bad",
    s -> {
        n = s.byte_len;
        "ok:${n}"
    },
};

main(m: MainArgs) -> int {
    k = if m.args.len > 999999 then 1 else 0;
    v_ok = chk_utf8(Bytes(65 + k) ++ Bytes(195) ++ Bytes(169));
    v_over = chk_utf8(Bytes(192 + k) ++ Bytes(175));
    v_surr = chk_utf8(Bytes(237 + k) ++ Bytes(160) ++ Bytes(128));
    v_cont = chk_utf8(Bytes(128 + k));
    v_hi = chk_utf8(Bytes(244 + k) ++ Bytes(144) ++ Bytes(128) ++ Bytes(128));
    m.stdout <- v_ok ++ " " ++ v_over ++ " " ++ v_surr ++ " " ++ v_cont ++ " " ++ v_hi ++ "\n";
    0
}
ZED

run_parity_case "c61_17_surrogate_codepoint_reject" 0 $'1:2:3:4:3:3:3:3:3\n' <<'ZED'
main(m: MainArgs) -> int {
    k = if m.args.len > 999999 then 1 else 0;
    c1 = from_codepoint(65 + k).byte_len;
    c2 = from_codepoint(233 + k).byte_len;
    c3 = from_codepoint(20013 + k).byte_len;
    c4 = from_codepoint(128512 + k).byte_len;
    s0 = from_codepoint(55296 + k).byte_len;
    s1 = from_codepoint(56320 + k).byte_len;
    s2 = from_codepoint(57343 + k).byte_len;
    lo = from_codepoint(-1 - k).byte_len;
    hi = from_codepoint(1114112 + k).byte_len;
    m.stdout <- "${c1}:${c2}:${c3}:${c4}:${s0}:${s1}:${s2}:${lo}:${hi}\n";
    0
}
ZED

run_parity_case "c60_18_exit_code_42_parity" 42 "" <<'ZED'
main() -> int = 42;
ZED

run_wasi_exit_norm_case "c60_19_wasi_exit_norm_4950" 125 <<'ZED'
main() -> int = 4950;
ZED

echo ""
echo "=== Summary: passed=${PASS_CNT} failed=${FAIL_CNT} ==="
if [ "$FAIL_CNT" -ne 0 ]; then
  echo "WASM_C61_WASMTIME_PARITY_FAIL: passed=${PASS_CNT} failed=${FAIL_CNT}" >&2
  exit 1
fi
echo "WASM_C61_WASMTIME_PARITY_PASS: passed=${PASS_CNT} failed=0 wasm-validate=ALL_OK wasmtime=ALL_MATCH"
