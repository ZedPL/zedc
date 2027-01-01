#!/usr/bin/env bash
# Regression test suite for CLAUDE_AUDIT.md B19 (all 7 items) on scripts/bench_c_vs_zed_pmu.sh.
set -euo pipefail
export LC_ALL=C

SCRIPT_DIR="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd -- "$SCRIPT_DIR/../.." && pwd)"
BENCH_SCRIPT="$REPO_ROOT/scripts/bench_c_vs_zed_pmu.sh"

TMP_ROOT="$(mktemp -d "/tmp/29x_b19_reg.XXXXXX")"
cleanup() {
    rm -rf --one-file-system --preserve-root=all "$TMP_ROOT"
}
trap cleanup EXIT INT TERM

PASS_COUNT=0
FAIL_COUNT=0

pass() {
    PASS_COUNT=$((PASS_COUNT + 1))
    printf '  [PASS] %s\n' "$1"
}

fail() {
    FAIL_COUNT=$((FAIL_COUNT + 1))
    printf '  [FAIL] %s\n' "$1" >&2
}

assert_rc_eq() {
    local label="$1"
    local expected="$2"
    local actual="$3"
    local log="${4:-}"
    if [[ "$actual" -eq "$expected" ]]; then
        pass "$label"
    else
        fail "$label (expected rc=$expected, got rc=$actual)${log:+ -- $(tail -n 5 "$log" | tr '\n' ' ')}"
    fi
}

assert_rc_ne() {
    local label="$1"
    local forbidden="$2"
    local actual="$3"
    local log="${4:-}"
    if [[ "$actual" -ne "$forbidden" ]]; then
        pass "$label"
    else
        fail "$label (expected rc!=$forbidden, got rc=$actual)${log:+ -- $(tail -n 5 "$log" | tr '\n' ' ')}"
    fi
}

assert_contains() {
    local label="$1"
    local file="$2"
    local needle="$3"
    if grep -Fq -- "$needle" "$file"; then
        pass "$label"
    else
        fail "$label (missing '$needle' in $file)"
    fi
}

assert_not_contains() {
    local label="$1"
    local file="$2"
    local needle="$3"
    if ! grep -Fq -- "$needle" "$file"; then
        pass "$label"
    else
        fail "$label (unexpectedly found '$needle' in $file)"
    fi
}

# Create a mock `zedc` compiler that compiles a paired C file (stored alongside .zed or embedded
# in `// MOCK_C_BODY:`) into a real native binary or ET_REL .o so parity, LD_PRELOAD, and real
# or mocked perf all execute genuine ELF binaries.
MOCK_ZEDC="$TMP_ROOT/mock_zedc"
cat > "$MOCK_ZEDC" <<'EOF'
#!/usr/bin/env bash
set -euo pipefail
cmd="${1:-}"
if [[ "$cmd" == "version" || "$cmd" == "--version" ]]; then
    echo "mock-zedc 1.0.0"
    exit 0
fi
if [[ "${MOCK_ZEDC_FAIL_BUILD:-0}" == "1" ]]; then
    echo "mock_zedc: simulated build failure" >&2
    exit 1
fi
if [[ "$cmd" == "build" ]]; then
    if [[ "${MOCK_ZEDC_FAIL_BUILD_SUBCMD:-0}" == "1" ]]; then
        echo "mock_zedc: build subcommand disabled" >&2
        exit 1
    fi
    shift
    out=""
    src=""
    while [[ $# -gt 0 ]]; do
        case "$1" in
            -o) out="$2"; shift 2 ;;
            --opt|--pgo-use) shift 2 ;;
            -*) shift ;;
            *) src="$1"; shift ;;
        esac
    done
    [[ -n "$out" && -n "$src" ]] || { echo "mock_zedc: missing -o or src" >&2; exit 2; }
    c_twin="${src%.zed}.c"
    if [[ -f "${src%.zed}.zed.c" ]]; then
        c_twin="${src%.zed}.zed.c"
    fi
    if [[ "${MOCK_ZEDC_EMIT_STATIC:-0}" == "1" ]]; then
        gcc -O2 -std=c99 -static "$c_twin" -o "$out" -lm
    else
        gcc -O2 -std=c99 "$c_twin" -o "$out" -lm
    fi
    exit 0
fi
if [[ "$cmd" == "emit-obj" ]]; then
    shift
    src="${1:-}"
    out="${2:-}"
    [[ -n "$src" && -n "$out" && $# -eq 2 ]] || { echo "mock_zedc: usage: emit-obj <src> <out.o>" >&2; exit 2; }
    tmpc="${out}.mock.c"
    cat > "$tmpc" <<'CEOF'
#include <stdint.h>
#include <stdio.h>
int64_t zed_main(int64_t m) { (void)m; printf("emit_obj_ok\n"); return 0; }
CEOF
    gcc -O2 -std=c99 -c "$tmpc" -o "$out"
    rm -f "$tmpc"
    exit 0
fi
echo "mock_zedc: unknown cmd '$cmd'" >&2
exit 2
EOF
chmod +x "$MOCK_ZEDC"

# Create a configurable mock `perf` wrapper that supports:
#   MOCK_PERF_MODE=fail_stat       -> perf stat always fails (PMU unavailable)
#   MOCK_PERF_MODE=fail_record     -> perf stat succeeds, perf record fails
#   MOCK_PERF_MODE=table           -> reads "<bin_basename>|<arg>|<insns>|<cycles>" rows from MOCK_PERF_TABLE
#   MOCK_PERF_MODE=partial_missing -> drops PMU output on binaries matching MOCK_PERF_DROP_PAT
MOCK_PERF_DIR="$TMP_ROOT/mock_perf_bin"
mkdir -p "$MOCK_PERF_DIR"
cat > "$MOCK_PERF_DIR/perf" <<'EOF'
#!/usr/bin/env bash
set -euo pipefail
sub="${1:-}"
shift || true
mode="${MOCK_PERF_MODE:-table}"

if [[ "$sub" == "stat" ]]; then
    if [[ "$mode" == "fail_stat" ]]; then
        echo "Error: Access to performance monitoring and observability operations is limited." >&2
        exit 1
    fi
    evs=""
    out_file=""
    while [[ $# -gt 0 ]]; do
        case "$1" in
            -x*) shift ;;
            -e) evs="$2"; shift 2 ;;
            -o) out_file="$2"; shift 2 ;;
            --) shift; break ;;
            *) shift ;;
        esac
    done
    bin="${1:-}"
    shift || true
    arg_str="$*"
    bbase="$(basename "$bin")"

    # Execute the target command so any real runtime errors propagate.
    if [[ -n "$bin" && "$bin" != "/bin/true" ]]; then
        "$bin" $arg_str >/dev/null 2>&1
    fi

    if [[ "$mode" == split_cache_failure ]]; then
        # Individual probes pass. The cache group cannot run together, and
        # one individual counter then fails only during actual measurement.
        if [[ "$evs" == L1-dcache-load-misses:u,* ]]; then exit 1; fi
        if [[ "$evs" == "${MOCK_FAIL_CACHE_EVENT}" && -n "$out_file" ]]; then exit 1; fi
    fi

    if [[ "$mode" == "partial_missing" && -n "${MOCK_PERF_DROP_PAT:-}" && "$bbase" == *"$MOCK_PERF_DROP_PAT"* ]]; then
        # Emit multiplexed/not-counted output to force missing counters on this target.
        emit_line() {
            if [[ -n "$out_file" ]]; then printf '%s\n' "$1" >> "$out_file"; else printf '%s\n' "$1" >&2; fi
        }
        [[ -n "$out_file" ]] && : > "$out_file"
        IFS=',' read -r -a ev_arr <<< "$evs"
        for ev in "${ev_arr[@]}"; do
            emit_line "<not counted>,,${ev},0,0.00,,"
        done
        exit 0
    fi

    insns=100000
    cycles=50000
    if [[ -n "${MOCK_PERF_TABLE:-}" && -f "${MOCK_PERF_TABLE}" && "$bin" != "/bin/true" ]]; then
        while IFS='|' read -r pat parg pins pcyc; do
            [[ -z "$pat" || "$pat" == \#* ]] && continue
            if [[ "$bbase" == *"$pat" && ( "$parg" == "*" || "$parg" == "$arg_str" ) ]]; then
                insns="$pins"
                cycles="$pcyc"
                break
            fi
        done < "$MOCK_PERF_TABLE"
    fi

    emit_line() {
        local line="$1"
        if [[ "$mode" == missing_pct && -n "$out_file" ]]; then
            line="${line/,100.00,/,,}"
        fi
        if [[ -n "$out_file" ]]; then printf '%s\n' "$line" >> "$out_file"; else printf '%s\n' "$line" >&2; fi
    }
    [[ -n "$out_file" ]] && : > "$out_file"
    IFS=',' read -r -a ev_arr <<< "$evs"
    for ev in "${ev_arr[@]}"; do
        case "$ev" in
            instructions*) emit_line "${insns},,${ev},1000000,100.00,," ;;
            cycles*)       emit_line "${cycles},,${ev},1000000,100.00,," ;;
            branches*)     emit_line "20000,,${ev},1000000,100.00,," ;;
            branch-misses*) emit_line "200,,${ev},1000000,100.00,," ;;
            *)             emit_line "500,,${ev},1000000,100.00,," ;;
        esac
    done
    exit 0
fi

if [[ "$sub" == "record" ]]; then
    if [[ "$mode" == "fail_record" ]]; then
        echo "perf record: simulated failure" >&2
        exit 1
    fi
    out_data="perf.data"
    while [[ $# -gt 0 ]]; do
        case "$1" in
            -o) out_data="$2"; shift 2 ;;
            -e|-c) shift 2 ;;
            --) shift; break ;;
            *) shift ;;
        esac
    done
    bin="${1:-}"; shift || true
    [[ -n "$bin" ]] && "$bin" "$@" >/dev/null 2>&1
    printf 'MOCK_PERF_DATA\n' > "$out_data"
    exit 0
fi

if [[ "$sub" == "report" ]]; then
    printf '    85.00%%       850  bench_bin  [.] hot_loop\n'
    printf '    15.00%%       150  bench_bin  [.] main\n'
    exit 0
fi

echo "mock_perf: unsupported subcommand '$sub'" >&2
exit 2
EOF
chmod +x "$MOCK_PERF_DIR/perf"

# Helper to create a minimal paired benchmark in a given directory.
make_bench() {
    local dir="$1"
    local stem="$2"
    local complexity="$3"
    local tag="$4"
    local extra_zed_flags="${5:-}"
    local s1x="${6:-100}"
    local s8x="${7:-800}"
    mkdir -p "$dir"
    cat > "$dir/${stem}.c" <<CEOF
#include <stdio.h>
#include <stdlib.h>
int main(int argc, char **argv) {
    long n = (argc > 1) ? atol(argv[1]) : 100;
    volatile long acc = 0;
    long *buf = (long *)malloc((size_t)(n > 0 ? n : 1) * sizeof(long));
    if (!buf) return 2;
    for (long i = 0; i < n; i++) {
        buf[i] = i * 3 + 1;
        acc += buf[i];
    }
    printf("${tag}:%ld:%ld\n", n, acc);
    free(buf);
    return 0;
}
CEOF
    printf '// mock zed source for %s\n' "$tag" > "$dir/${stem}.zed"
    cat > "$dir/${stem}.conf" <<CONFEOF
SCALE_1X=$s1x
SCALE_8X=$s8x
COMPLEXITY="$complexity"
EXTRA_ZED_FLAGS="$extra_zed_flags"
CONFEOF
}

echo "=== B19 Regression Test Suite (scripts/bench_c_vs_zed_pmu.sh) ==="

# ---------------------------------------------------------------------------
# T0: Syntax check
# ---------------------------------------------------------------------------
echo "--- T0: bash -n syntax validation ---"
t0_err="$TMP_ROOT/t0.err"
rc=0; bash -n "$BENCH_SCRIPT" 2>"$t0_err" || rc=$?
assert_rc_eq "T0: bash -n exits 0" 0 "$rc" "$t0_err"
if [[ ! -s "$t0_err" ]]; then
    pass "T0: bash -n produces 0 warnings"
else
    fail "T0: bash -n emitted stderr: $(cat "$t0_err")"
fi

# ---------------------------------------------------------------------------
# T1: Item 2 — Require explicit --compiler <path> (never fallback to PATH zedc)
# ---------------------------------------------------------------------------
echo "--- T1: Item 2 — explicit --compiler required ---"
t1_dir="$TMP_ROOT/t1_bench"
make_bench "$t1_dir/simple" "simple" "O(n)" "simple"
decoy_bin="$TMP_ROOT/decoy_path"
mkdir -p "$decoy_bin"
decoy_hit="$TMP_ROOT/decoy_zedc_was_invoked"
cat > "$decoy_bin/zedc" <<EOF
#!/usr/bin/env bash
touch "$decoy_hit"
echo "DECOY 0.9.0 INVOKED" >&2
exit 0
EOF
chmod +x "$decoy_bin/zedc"

t1a_log="$TMP_ROOT/t1a.log"
rc=0; PATH="$decoy_bin:$MOCK_PERF_DIR:$PATH" bash "$BENCH_SCRIPT" --bench-dir "$t1_dir" --samples 1 --warmup 0 --no-profile >"$t1a_log" 2>&1 || rc=$?
assert_rc_ne "T1a: missing --compiler fails closed" 0 "$rc" "$t1a_log"
assert_contains "T1a: error mentions --compiler" "$t1a_log" "--compiler"
if [[ ! -e "$decoy_hit" ]]; then
    pass "T1a: ambient PATH zedc was NOT invoked"
else
    fail "T1a: ambient PATH zedc WAS invoked!"
fi

t1b_log="$TMP_ROOT/t1b.log"
rc=0; PATH="$MOCK_PERF_DIR:$PATH" bash "$BENCH_SCRIPT" --bench-dir "$t1_dir" --compiler "$TMP_ROOT/no_such_compiler" >"$t1b_log" 2>&1 || rc=$?
assert_rc_ne "T1b: nonexistent --compiler fails closed" 0 "$rc" "$t1b_log"

t1c_log="$TMP_ROOT/t1c.log"
rc=0; PATH="$MOCK_PERF_DIR:$PATH" bash "$BENCH_SCRIPT" --bench-dir "$t1_dir" --compiler "$TMP_ROOT" >"$t1c_log" 2>&1 || rc=$?
assert_rc_ne "T1c: directory passed as --compiler fails closed" 0 "$rc" "$t1c_log"

nonexec="$TMP_ROOT/nonexec_zedc"
printf '#!/bin/sh\nexit 0\n' > "$nonexec"
chmod 644 "$nonexec"
t1d_log="$TMP_ROOT/t1d.log"
rc=0; PATH="$MOCK_PERF_DIR:$PATH" bash "$BENCH_SCRIPT" --bench-dir "$t1_dir" --compiler "$nonexec" >"$t1d_log" 2>&1 || rc=$?
assert_rc_ne "T1d: non-executable --compiler fails closed" 0 "$rc" "$t1d_log"

# ---------------------------------------------------------------------------
# T2: Item 1 — Count measured_pairs, never claim "0 benchmarks flagged" with 0 measurements,
#             refuse --fail-on-zed-slower without hardware PMU (even with --allow-wall-fallback)
# ---------------------------------------------------------------------------
echo "--- T2: Item 1 — measured_pairs & fail-closed PMU checks ---"
t2a_log="$TMP_ROOT/t2a.log"
rc=0; PATH="$MOCK_PERF_DIR:$PATH" MOCK_PERF_MODE=fail_stat \
    bash "$BENCH_SCRIPT" --bench-dir "$t1_dir" --compiler "$MOCK_ZEDC" \
    --allow-wall-fallback --fail-on-zed-slower --samples 1 --warmup 0 --no-profile >"$t2a_log" 2>&1 || rc=$?
assert_rc_ne "T2a: --allow-wall-fallback --fail-on-zed-slower without perf fails closed" 0 "$rc" "$t2a_log"
assert_contains "T2a: error explains --fail-on-zed-slower requires hardware PMU" "$t2a_log" "--fail-on-zed-slower requires hardware PMU"
assert_not_contains "T2a: never prints '0 benchmarks flagged'" "$t2a_log" "0 benchmarks flagged"

t2b_log="$TMP_ROOT/t2b.log"
rc=0; PATH="$MOCK_PERF_DIR:$PATH" MOCK_PERF_MODE=fail_stat \
    bash "$BENCH_SCRIPT" --bench-dir "$t1_dir" --compiler "$MOCK_ZEDC" \
    --allow-wall-fallback --samples 1 --warmup 0 --no-profile >"$t2b_log" 2>&1 || rc=$?
assert_rc_ne "T2b: measured_pairs==0 under --allow-wall-fallback exits non-zero" 0 "$rc" "$t2b_log"
assert_contains "T2b: prints 'no instruction counts measured'" "$t2b_log" "no instruction counts measured"
assert_not_contains "T2b: never prints '0 benchmarks flagged'" "$t2b_log" "0 benchmarks flagged"

t2c_log="$TMP_ROOT/t2c.log"
rc=0; PATH="$MOCK_PERF_DIR:$PATH" MOCK_PERF_MODE=table MOCK_ZEDC_FAIL_BUILD=1 \
    bash "$BENCH_SCRIPT" --bench-dir "$t1_dir" --compiler "$MOCK_ZEDC" \
    --fail-on-zed-slower --samples 1 --warmup 0 --no-profile >"$t2c_log" 2>&1 || rc=$?
assert_rc_ne "T2c: build failure with --fail-on-zed-slower exits non-zero" 0 "$rc" "$t2c_log"
assert_contains "T2c: prints 'no instruction counts measured'" "$t2c_log" "no instruction counts measured"
assert_not_contains "T2c: never prints '0 benchmarks flagged'" "$t2c_log" "0 benchmarks flagged"

# T2d: Partial PMU coverage across 2 benchmarks must fail --fail-on-zed-slower
t2d_dir="$TMP_ROOT/t2d_bench"
make_bench "$t2d_dir/alpha" "alpha" "O(n)" "alpha"
make_bench "$t2d_dir/beta" "beta" "O(n)" "beta"
t2d_tbl="$TMP_ROOT/t2d.tbl"
cat > "$t2d_tbl" <<'EOF'
_c|100|100000|50000
_c|800|800000|400000
_zed|100|95000|48000
_zed|800|760000|384000
EOF
t2d_log="$TMP_ROOT/t2d.log"
rc=0; PATH="$MOCK_PERF_DIR:$PATH" MOCK_PERF_MODE=partial_missing MOCK_PERF_DROP_PAT="beta" MOCK_PERF_TABLE="$t2d_tbl" \
    bash "$BENCH_SCRIPT" --bench-dir "$t2d_dir" --compiler "$MOCK_ZEDC" \
    --fail-on-zed-slower --samples 1 --warmup 0 --no-profile >"$t2d_log" 2>&1 || rc=$?
assert_rc_ne "T2d: partial PMU coverage (1 of 2 benches unmeasured) fails closed" 0 "$rc" "$t2d_log"

# Benchmarks without a distinct configured workload pair get one baseline measurement.
for mode in absent identical; do
    dir="$TMP_ROOT/t2_scale_$mode"
    make_bench "$dir/simple" simple 'O(n)' fixed "" 100 100
    if [[ "$mode" == absent ]]; then rm "$dir/simple/simple.conf"; fi
    log="$dir/report.log"
    json="$dir/report.json"
    PATH="$MOCK_PERF_DIR:$PATH" MOCK_PERF_MODE=table MOCK_PERF_TABLE="$t2d_tbl" \
        bash "$BENCH_SCRIPT" --bench-dir "$dir" --compiler "$MOCK_ZEDC" \
        --samples 1 --warmup 0 --no-profile --out-json "$json" >"$log" 2>&1
    if python3 - "$json" <<'PYTEST'
import json, sys
with open(sys.argv[1]) as f:
    report = json.load(f)
assert [r["scale"] for r in report["results"]] == ["baseline"]
assert [r["verdict"] for r in report["scaling"]] == ["NO DISTINCT DECLARED SCALE PAIR"]
PYTEST
    then pass "T2: $mode scales produce one baseline and no scaling result"
    else fail "T2: $mode scales incorrectly qualified for a scaling result"
    fi
done

t2_pct_log="$TMP_ROOT/t2_pct.log"
rc=0; PATH="$MOCK_PERF_DIR:$PATH" MOCK_PERF_MODE=missing_pct \
    bash "$BENCH_SCRIPT" --bench-dir "$t1_dir" --compiler "$MOCK_ZEDC" \
    --samples 1 --warmup 0 --no-profile >"$t2_pct_log" 2>&1 || rc=$?
assert_rc_ne "T2: counters with no active-time percentage fail closed" 0 "$rc" "$t2_pct_log"
assert_contains "T2: unverifiable samples are excluded" "$t2_pct_log" "measured_pairs=0/2"

for cache_event in L1-dcache-load-misses:u LLC-load-misses:u; do
    log="$TMP_ROOT/t2_split_cache.log"
    rc=0; PATH="$MOCK_PERF_DIR:$PATH" MOCK_PERF_MODE=split_cache_failure MOCK_FAIL_CACHE_EVENT="$cache_event" \
        bash "$BENCH_SCRIPT" --bench-dir "$t1_dir" --compiler "$MOCK_ZEDC" --llc-event LLC-load-misses:u \
        --samples 1 --warmup 0 --no-profile >"$log" 2>&1 || rc=$?
    assert_rc_ne "T2: failed separate $cache_event pass is fatal" 0 "$rc" "$log"
    assert_contains "T2: missing $cache_event invalidates the measurement" "$log" "measured_pairs=0/2"
done

# T2e: Partial PMU coverage where 2nd bench emits 0 counters (hard_failures==0, measured_pairs=2/4 < 4)
# Closes CLAUDE_AUDIT.md 6c4c4d1b Low bug where --fail-on-zed-slower only checked measured==0.
t2e_tbl="$TMP_ROOT/t2e.tbl"
cat > "$t2e_tbl" <<'EOF'
alpha__alpha_c|100|100000|50000
alpha__alpha_c|800|800000|400000
alpha__alpha_zed|100|95000|48000
alpha__alpha_zed|800|760000|384000
beta__beta_c|100|0|0
beta__beta_c|800|0|0
beta__beta_zed|100|0|0
beta__beta_zed|800|0|0
EOF
t2e_log="$TMP_ROOT/t2e.log"
rc=0; PATH="$MOCK_PERF_DIR:$PATH" MOCK_PERF_MODE=table MOCK_PERF_TABLE="$t2e_tbl" \
    bash "$BENCH_SCRIPT" --bench-dir "$t2d_dir" --compiler "$MOCK_ZEDC" \
    --fail-on-zed-slower --samples 1 --warmup 0 --no-profile >"$t2e_log" 2>&1 || rc=$?
assert_rc_ne "T2e: partial PMU coverage (2/4 pairs with 0 counters) fails --fail-on-zed-slower" 0 "$rc" "$t2e_log"
assert_contains "T2e: reports incomplete hardware PMU coverage" "$t2e_log" "incomplete hardware PMU coverage"

# ---------------------------------------------------------------------------
# T3: Item 3 — Compare BOTH RetiredInstructions AND Cycles
# ---------------------------------------------------------------------------
echo "--- T3: Item 3 — compare both RetiredInstructions and Cycles ---"
t3a_tbl="$TMP_ROOT/t3a.tbl"
cat > "$t3a_tbl" <<'EOF'
_c|100|100000|50000
_c|800|800000|400000
_zed|100|90000|45000
_zed|800|720000|360000
EOF
t3a_log="$TMP_ROOT/t3a.log"
t3a_json="$TMP_ROOT/t3a.json"
rc=0; PATH="$MOCK_PERF_DIR:$PATH" MOCK_PERF_MODE=table MOCK_PERF_TABLE="$t3a_tbl" \
    bash "$BENCH_SCRIPT" --bench-dir "$t1_dir" --compiler "$MOCK_ZEDC" \
    --fail-on-zed-slower --samples 1 --warmup 0 --no-profile --out-json "$t3a_json" >"$t3a_log" 2>&1 || rc=$?
assert_rc_eq "T3a: Zed <= C on both insns and cycles passes" 0 "$rc" "$t3a_log"
assert_contains "T3a: scorecard shows Zed/C insns ratio 0.900x" "$t3a_log" "0.900x"
assert_contains "T3a: scorecard shows measured_pairs=2/2" "$t3a_log" "measured_pairs=2/2"

# T3b: Zed beats C on instructions (0.900x) but LOSES on cycles (1.200x) -> MUST FLAG & FAIL!
t3b_tbl="$TMP_ROOT/t3b.tbl"
cat > "$t3b_tbl" <<'EOF'
_c|100|100000|50000
_c|800|800000|400000
_zed|100|90000|60000
_zed|800|720000|480000
EOF
t3b_log="$TMP_ROOT/t3b.log"
t3b_json="$TMP_ROOT/t3b.json"
rc=0; PATH="$MOCK_PERF_DIR:$PATH" MOCK_PERF_MODE=table MOCK_PERF_TABLE="$t3b_tbl" \
    bash "$BENCH_SCRIPT" --bench-dir "$t1_dir" --compiler "$MOCK_ZEDC" \
    --fail-on-zed-slower --samples 1 --warmup 0 --no-profile --out-json "$t3b_json" >"$t3b_log" 2>&1 || rc=$?
assert_rc_ne "T3b: Zed <= C insns but Zed > C cycles fails --fail-on-zed-slower" 0 "$rc" "$t3b_log"
assert_contains "T3b: scorecard flags Zed>C cycles" "$t3b_log" "FLAG (Zed>C cycles)"
assert_contains "T3b: scorecard prints both insns (0.900x) and cycles (1.200x)" "$t3b_log" "1.200x"
assert_contains "T3b: JSON marks zed_slower_cycles:true" "$t3b_json" '"zed_slower_cycles":true'

# T3c: Zed loses on instructions (1.200x) but beats C on cycles (0.800x) -> MUST FLAG & FAIL!
t3c_tbl="$TMP_ROOT/t3c.tbl"
cat > "$t3c_tbl" <<'EOF'
_c|100|100000|50000
_c|800|800000|400000
_zed|100|120000|40000
_zed|800|960000|320000
EOF
t3c_log="$TMP_ROOT/t3c.log"
rc=0; PATH="$MOCK_PERF_DIR:$PATH" MOCK_PERF_MODE=table MOCK_PERF_TABLE="$t3c_tbl" \
    bash "$BENCH_SCRIPT" --bench-dir "$t1_dir" --compiler "$MOCK_ZEDC" \
    --fail-on-zed-slower --samples 1 --warmup 0 --no-profile >"$t3c_log" 2>&1 || rc=$?
assert_rc_ne "T3c: Zed > C insns but Zed <= C cycles fails --fail-on-zed-slower" 0 "$rc" "$t3c_log"
assert_contains "T3c: scorecard flags Zed>C insns" "$t3c_log" "FLAG (Zed>C insns)"

# ---------------------------------------------------------------------------
# T4: Item 4 — Duplicate-basename collision prevention via relative path keys
# ---------------------------------------------------------------------------
echo "--- T4: Item 4 — duplicate basename collision test ---"
t4_dir="$TMP_ROOT/t4_dups"
make_bench "$t4_dir/chess_alphabeta" "chess_alphabeta" "O(n)" "chess_top"
make_bench "$t4_dir/games" "chess_alphabeta" "O(n)" "chess_games"
make_bench "$t4_dir/kalman_ekf" "kalman_ekf" "O(n)" "kalman_top"
make_bench "$t4_dir/simulation" "kalman_ekf" "O(n)" "kalman_sim"
t4_work="$TMP_ROOT/t4_work"
t4_json="$TMP_ROOT/t4.json"
t4_log="$TMP_ROOT/t4.log"
rc=0; PATH="$MOCK_PERF_DIR:$PATH" MOCK_PERF_MODE=table MOCK_PERF_TABLE="$t3a_tbl" \
    bash "$BENCH_SCRIPT" --bench-dir "$t4_dir" --compiler "$MOCK_ZEDC" \
    --fail-on-zed-slower --samples 1 --warmup 0 --no-profile \
    --keep-work "$t4_work" --out-json "$t4_json" >"$t4_log" 2>&1 || rc=$?
assert_rc_eq "T4: duplicate-basename suite passes without collision" 0 "$rc" "$t4_log"
assert_contains "T4: key chess_alphabeta/chess_alphabeta present" "$t4_log" '`chess_alphabeta/chess_alphabeta`'
assert_contains "T4: key games/chess_alphabeta present" "$t4_log" '`games/chess_alphabeta`'
assert_contains "T4: key kalman_ekf/kalman_ekf present" "$t4_log" '`kalman_ekf/kalman_ekf`'
assert_contains "T4: key simulation/kalman_ekf present" "$t4_log" '`simulation/kalman_ekf`'
if python3 - "$t4_json" "$t4_work/bin" <<'PY'
import json, os, sys
d = json.load(open(sys.argv[1]))
assert d["summary"]["benchmarks"] == 4, d["summary"]
assert d["summary"]["measured_pairs"] == 8, d["summary"]
bnames = sorted(set(r["benchmark"] for r in d["results"]))
assert bnames == [
    "chess_alphabeta/chess_alphabeta",
    "games/chess_alphabeta",
    "kalman_ekf/kalman_ekf",
    "simulation/kalman_ekf",
], bnames
shas_1x = {r["benchmark"]: r["sha256"] for r in d["results"] if r["scale"] == "1x"}
assert len(set(shas_1x.values())) == 4, f"expected 4 distinct outputs, got {shas_1x}"
bins = sorted(os.listdir(sys.argv[2]))
assert len(bins) == 8, f"expected 8 distinct binaries (4x C + 4x Zed), got {bins}"
PY
then
    pass "T4: all 4 duplicate-basename benchmarks produced 4 distinct keys, 4 distinct checksums, and 8 distinct binaries"
else
    fail "T4: JSON/binary collision verification failed"
fi

# ---------------------------------------------------------------------------
# T5: Item 5 — Case-insensitive complexity classes & reject unknown fail-closed
# ---------------------------------------------------------------------------
echo "--- T5: Item 5 — complexity normalization, thresholds, and unknown rejection ---"
for bad_cls in "O(2^n)" "O(n^4)" "linear" "quadratic" ""; do
    t5_bad_dir="$TMP_ROOT/t5_bad_$(printf '%s' "$bad_cls" | tr -cd 'A-Za-z0-9')"
    make_bench "$t5_bad_dir/b" "b" "$bad_cls" "badcls"
    t5_bad_log="$TMP_ROOT/t5_bad_${RANDOM}.log"
    rc=0; PATH="$MOCK_PERF_DIR:$PATH" MOCK_PERF_MODE=table MOCK_PERF_TABLE="$t3a_tbl" \
        bash "$BENCH_SCRIPT" --bench-dir "$t5_bad_dir" --compiler "$MOCK_ZEDC" \
        --samples 1 --warmup 0 --no-profile >"$t5_bad_log" 2>&1 || rc=$?
    assert_rc_ne "T5a: unknown complexity '${bad_cls}' rejected fail-closed" 0 "$rc" "$t5_bad_log"
    assert_contains "T5a: unknown complexity '${bad_cls}' reports BAD-COMPLEXITY" "$t5_bad_log" "BAD-COMPLEXITY"
done

# T5b: Verify canonical case-insensitive classes & boundary pass/fail for O(1), O(log n), O(n log n), O(n^2), O(n^3)
run_complexity_case() {
    local label="$1"
    local cls="$2"
    local c1="$3"
    local c8="$4"
    local z1="$5"
    local z8="$6"
    local expect_rc="$7"
    local case_dir="$TMP_ROOT/t5_${RANDOM}_dir"
    local case_tbl="$TMP_ROOT/t5_${RANDOM}.tbl"
    local case_log="$TMP_ROOT/t5_${RANDOM}.log"
    make_bench "$case_dir/cx" "cx" "$cls" "cx"
    cat > "$case_tbl" <<EOF
_c|100|$c1|$c1
_c|800|$c8|$c8
_zed|100|$z1|$z1
_zed|800|$z8|$z8
EOF
    local rc=0
    PATH="$MOCK_PERF_DIR:$PATH" MOCK_PERF_MODE=table MOCK_PERF_TABLE="$case_tbl" \
        bash "$BENCH_SCRIPT" --bench-dir "$case_dir" --compiler "$MOCK_ZEDC" \
        --samples 1 --warmup 0 --no-profile >"$case_log" 2>&1 || rc=$?
    if [[ "$expect_rc" -eq 0 ]]; then
        assert_rc_eq "$label" 0 "$rc" "$case_log"
    else
        assert_rc_ne "$label" 0 "$rc" "$case_log"
    fi
}

run_complexity_case "T5b: o(1) accepts 1.45x (<=1.5x)"              "o(1)"       100000 100000 100000 145000 0
run_complexity_case "T5b: o(1) rejects 1.60x (>1.5x, C=1.0x)"       "o(1)"       100000 100000 100000 160000 1
run_complexity_case "T5b: O(LOG N) accepts 1.95x (<=2.0x)"          "O(LOG N)"   100000 120000 100000 195000 0
run_complexity_case "T5b: O(LOG N) rejects 2.20x (>2.0x, C=1.2x)"   "O(LOG N)"   100000 120000 100000 220000 1
run_complexity_case "T5b: O(N LOG N) accepts 15.50x (<=16.0x)"      "O(N LOG N)" 100000 1200000 100000 1550000 0
run_complexity_case "T5b: O(n log n) rejects 16.50x (>16.0x, C=12x)" "O(n log n)" 100000 1200000 100000 1650000 1
run_complexity_case "T5b: o(n^2) accepts 74.00x (<=75.0x)"          "o(n^2)"     10000 640000 10000 740000 0
run_complexity_case "T5b: o(n^2) rejects 76.50x (>75.0x, C=64x)"    "o(n^2)"     10000 640000 10000 765000 1
run_complexity_case "T5b: O(N^3) accepts 595.00x (<=600.0x)"        "O(N^3)"     1000 512000 1000 595000 0
run_complexity_case "T5b: O(N^3) rejects 615.00x (>600.0x, C=512x)" "O(N^3)"     1000 512000 1000 615000 1

# ---------------------------------------------------------------------------
# T6: Item 6 — Surface heap-probe & profile failures; reject ignored flags in emit-obj mode
# ---------------------------------------------------------------------------
echo "--- T6: Item 6 — emit-obj flags, profile failures, heap probe failures ---"
t6a_log="$TMP_ROOT/t6a.log"
rc=0; PATH="$MOCK_PERF_DIR:$PATH" MOCK_PERF_MODE=table MOCK_PERF_TABLE="$t3a_tbl" \
    bash "$BENCH_SCRIPT" --bench-dir "$t1_dir" --compiler "$MOCK_ZEDC" \
    --zed-mode emit-obj --zed-flags "--opt size" --samples 1 --warmup 0 --no-profile >"$t6a_log" 2>&1 || rc=$?
assert_rc_ne "T6a: --zed-mode emit-obj rejects --zed-flags" 0 "$rc" "$t6a_log"
assert_contains "T6a: error explains emit-obj cannot honor --zed-flags" "$t6a_log" "emit-obj"

t6b_dir="$TMP_ROOT/t6b_bench"
make_bench "$t6b_dir/withflag" "withflag" "O(n)" "withflag" "--custom-opt"
t6b_log="$TMP_ROOT/t6b.log"
rc=0; PATH="$MOCK_PERF_DIR:$PATH" MOCK_PERF_MODE=table MOCK_PERF_TABLE="$t3a_tbl" \
    bash "$BENCH_SCRIPT" --bench-dir "$t6b_dir" --compiler "$MOCK_ZEDC" \
    --zed-mode emit-obj --samples 1 --warmup 0 --no-profile >"$t6b_log" 2>&1 || rc=$?
assert_rc_ne "T6b: --zed-mode emit-obj rejects per-benchmark EXTRA_ZED_FLAGS" 0 "$rc" "$t6b_log"
assert_contains "T6b: warning reports refusing to ignore extra Zed flags" "$t6b_log" "extra Zed flags"

t6c_log="$TMP_ROOT/t6c.log"
rc=0; PATH="$MOCK_PERF_DIR:$PATH" MOCK_PERF_MODE=table MOCK_PERF_TABLE="$t3a_tbl" MOCK_ZEDC_FAIL_BUILD_SUBCMD=1 \
    bash "$BENCH_SCRIPT" --bench-dir "$t1_dir" --compiler "$MOCK_ZEDC" \
    --zed-mode auto --zed-flags "--custom-opt" --samples 1 --warmup 0 --no-profile >"$t6c_log" 2>&1 || rc=$?
assert_rc_ne "T6c: --zed-mode auto refuses emit-obj fallback when --zed-flags set" 0 "$rc" "$t6c_log"
assert_contains "T6c: warning reports auto emit-obj fallback refuses to drop flags" "$t6c_log" "refuses to drop extra Zed flags"

t6d_log="$TMP_ROOT/t6d.log"
rc=0; PATH="$MOCK_PERF_DIR:$PATH" MOCK_PERF_MODE=fail_record MOCK_PERF_TABLE="$t3a_tbl" \
    bash "$BENCH_SCRIPT" --bench-dir "$t1_dir" --compiler "$MOCK_ZEDC" \
    --samples 1 --warmup 0 >"$t6d_log" 2>&1 || rc=$?
assert_rc_ne "T6d: perf record failure is surfaced and exits non-zero" 0 "$rc" "$t6d_log"
assert_contains "T6d: scorecard flags FAIL (PROFILE)" "$t6d_log" "FAIL (PROFILE)"
assert_contains "T6d: summary counts profile_failures=1" "$t6d_log" "profile_failures=1"

# T6e: Heap probe failure (binary aborts when LD_PRELOAD heap probe env var is set)
t6e_dir="$TMP_ROOT/t6e_bench"
make_bench "$t6e_dir/hprobe" "hprobe" "O(n)" "hprobe"
cat > "$t6e_dir/hprobe/hprobe.zed.c" <<'CEOF'
#include <stdio.h>
#include <stdlib.h>
int main(int argc, char **argv) {
    if (getenv("ZED_HEAP_PROBE_OUT") != NULL) {
        fprintf(stderr, "simulated_heap_probe_crash\n");
        return 19;
    }
    long n = (argc > 1) ? atol(argv[1]) : 100;
    volatile long acc = 0;
    for (long i = 0; i < n; i++) acc += i * 3 + 1;
    printf("hprobe:%ld:%ld\n", n, acc);
    return 0;
}
CEOF
t6e_log="$TMP_ROOT/t6e.log"
rc=0; PATH="$MOCK_PERF_DIR:$PATH" MOCK_PERF_MODE=table MOCK_PERF_TABLE="$t3a_tbl" \
    bash "$BENCH_SCRIPT" --bench-dir "$t6e_dir" --compiler "$MOCK_ZEDC" \
    --samples 1 --warmup 0 --no-profile >"$t6e_log" 2>&1 || rc=$?
assert_rc_ne "T6e: heap probe failure is surfaced and exits non-zero" 0 "$rc" "$t6e_log"
assert_contains "T6e: scorecard flags FAIL (HEAP-PROBE)" "$t6e_log" "FAIL (HEAP-PROBE)"
assert_contains "T6e: summary reports nonzero probe_failures" "$t6e_log" "probe_failures=2"

# ---------------------------------------------------------------------------
# T7: Item 7 — Fair Zed-vs-C relative growth check
# ---------------------------------------------------------------------------
echo "--- T7: Item 7 — fair Zed-vs-C relative growth check ---"
# rigid2d_impulse: O(n), C grows 14.77x, Zed grows 14.47x -> PASS!
run_complexity_case "T7a: rigid2d_impulse (O(n), C=14.77x, Zed=14.47x) PASSES" \
    "O(n)" 100000 1477000 100000 1447000 0
# hnsw_vec_search: O(n), C grows 12.42x, Zed grows 12.14x -> PASS!
run_complexity_case "T7b: hnsw_vec_search (O(n), C=12.42x, Zed=12.14x) PASSES" \
    "O(n)" 100000 1242000 100000 1214000 0
# Boundary pass: C grows 14.00x, Zed grows 15.82x (1.13x <= 1.15x) -> PASS!
run_complexity_case "T7c: relative growth within 1.15x C (C=14.00x, Zed=15.82x) PASSES" \
    "O(n)" 100000 1400000 100000 1582000 0
# Super-linear regression above 1.15x C: C grows 14.77x, Zed grows 18.50x (1.25x > 1.15x) -> FAIL!
run_complexity_case "T7d: Zed >> C growth when C>cap (C=14.77x, Zed=18.50x) FAILS" \
    "O(n)" 100000 1477000 100000 1850000 1
# Super-linear regression when C is nominal O(n): C grows 8.00x, Zed grows 12.00x -> FAIL!
run_complexity_case "T7e: Zed >> C growth when C nominal (C=8.00x, Zed=12.00x) FAILS" \
    "O(n)" 100000 800000 100000 1200000 1

# ---------------------------------------------------------------------------
# T8: Real host hardware PMU end-to-end smoke (if available on this host)
# ---------------------------------------------------------------------------
echo "--- T8: Real host hardware PMU end-to-end smoke ---"
if command -v perf >/dev/null 2>&1 \
    && taskset -c 0 perf stat -x, -e instructions:u,cycles:u,branches:u,branch-misses:u -- /bin/true >/dev/null 2>&1; then
    t8_dir="$TMP_ROOT/t8_real"
    make_bench "$t8_dir/real_smoke" "real_smoke" "O(n)" "real_smoke" "" 5000 40000
    t8_log="$TMP_ROOT/t8.log"
    t8_json="$TMP_ROOT/t8.json"
    rc=0; bash "$BENCH_SCRIPT" --bench-dir "$t8_dir" --compiler "$MOCK_ZEDC" \
        --samples 1 --warmup 0 --no-profile --out-json "$t8_json" >"$t8_log" 2>&1 || rc=$?
    assert_rc_eq "T8: real host perf stat + LD_PRELOAD heap probe end-to-end passes" 0 "$rc" "$t8_log"
    assert_contains "T8: real PMU measured_pairs=2/2" "$t8_log" "measured_pairs=2/2"
else
    echo "  [SKIP] T8: host hardware PMU unavailable in this environment"
fi

echo "================================================================"
printf 'B19_REGRESSION_SUMMARY: pass=%d fail=%d\n' "$PASS_COUNT" "$FAIL_COUNT"
[[ "$FAIL_COUNT" -eq 0 ]]
