#!/usr/bin/env bash
# Track 1: Top-Down Self-Compilation Profiler (`perf` / `valgrind` / PMU)
#
# Profiles pure-Zed self-host compilation (`zedc emit-obj`) across 4 structured passes:
#   Pass 1: Cold (`ZED_NO_CACHE=1`) vs Warm incremental cache wall-time + Core-0 PMU
#           (`instructions,cycles,cache-misses,branch-misses,L1-icache-load-misses`).
#   Pass 2: `perf record -e instructions:u,cycles:u -F 999 -g --call-graph dwarf` ->
#           `perf report --stdio --no-children --percent-limit 0.5` + top-20 hotspot
#           `perf annotate --stdio -l`.
#   Pass 3 (optional `--valgrind`): `valgrind --tool=callgrind` + `callgrind_annotate --auto=yes`
#           AND `valgrind --tool=massif` + `ms_print` for allocation hotspot analysis.
#   Pass 4 (optional `--debug-mode`): `-O3` vs `-O1` (`ZED_OPT_LEVEL=1`) vs `-O0` (`ZED_OPT_LEVEL=0`)
#           optimization tier comparison.
#
# Emits `$OUT_DIR/summary.json` and `$OUT_DIR/report.md` (NEVER writes into the git repo).
#
# Usage:
#   scripts/profile_selfhost_compile.sh [TARGET_ZED] [--valgrind] [--debug-mode] [OPTIONS]
#
# Environment variables:
#   ZEDC        Compiler binary path (default: /tmp/stage2_latest)
#   OUT_DIR     Output directory outside git repo (default: /tmp/zed_compile_profile)
#
# Options:
#   --zedc <path>       Override ZEDC compiler binary path
#   --out-dir <dir>     Override OUT_DIR output directory (must be outside git repo)
#   --valgrind          Enable Pass 3 (valgrind callgrind + massif allocation analysis)
#   --debug-mode        Enable Pass 4 (-O3 vs -O1 vs -O0 tier profiling via ZED_OPT_LEVEL)
#   --core <id>         CPU core ID for taskset pinning (default: 0)
#   --freq <hz>         Sampling frequency for perf record (default: 999)
#   -h, --help          Show this help message

set -euo pipefail
export LC_ALL=C

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(git -C "$SCRIPT_DIR/.." rev-parse --show-toplevel 2>/dev/null || (cd "$SCRIPT_DIR/.." && pwd))"

ZEDC="${ZEDC:-/tmp/stage2_latest}"
OUT_DIR="${OUT_DIR:-/tmp/zed_compile_profile}"
DEFAULT_TARGET_ZED="zed/selfhost/zedc_full/boot_main.zed"
TARGET_ZED=""
ENABLE_VALGRIND=0
ENABLE_DEBUG_MODE=0
PIN_CORE="0"
PERF_FREQ="999"

usage() {
    sed -n '2,31p' "$0" | sed 's/^# \{0,1\}//'
}

die() {
    echo "error: $*" >&2
    exit 2
}

warn() {
    echo "warning: $*" >&2
}

need_arg() {
    if [[ "$2" -lt 2 ]]; then
        die "option '$1' requires a value"
    fi
}

while [[ $# -gt 0 ]]; do
    case "$1" in
        --valgrind)
            ENABLE_VALGRIND=1
            shift
            ;;
        --debug-mode)
            ENABLE_DEBUG_MODE=1
            shift
            ;;
        --zedc)
            need_arg "$1" "$#"
            ZEDC="$2"
            shift 2
            ;;
        --out-dir)
            need_arg "$1" "$#"
            OUT_DIR="$2"
            shift 2
            ;;
        --core)
            need_arg "$1" "$#"
            PIN_CORE="$2"
            shift 2
            ;;
        --freq)
            need_arg "$1" "$#"
            PERF_FREQ="$2"
            shift 2
            ;;
        -h|--help)
            usage
            exit 0
            ;;
        --)
            shift
            if [[ $# -gt 0 && -z "$TARGET_ZED" ]]; then
                TARGET_ZED="$1"
                shift
            fi
            if [[ $# -gt 0 ]]; then
                die "unexpected extra positional arguments: $*"
            fi
            ;;
        -*)
            die "unknown option '$1' (run with --help)"
            ;;
        *)
            if [[ -z "$TARGET_ZED" ]]; then
                TARGET_ZED="$1"
                shift
            else
                die "unexpected extra positional argument '$1' (TARGET_ZED already set to '$TARGET_ZED')"
            fi
            ;;
    esac
done

TARGET_ZED="${TARGET_ZED:-$DEFAULT_TARGET_ZED}"

# Validate inputs
[[ "$PIN_CORE" =~ ^[0-9]+$ ]] || die "--core must be a non-negative integer"
[[ "$PERF_FREQ" =~ ^[1-9][0-9]*$ ]] || die "--freq must be a positive integer"
[[ -x "$ZEDC" ]] || die "ZEDC compiler binary not found or not executable: $ZEDC"
if [[ ! -f "$TARGET_ZED" ]]; then
    if [[ -f "$REPO_ROOT/$TARGET_ZED" ]]; then
        TARGET_ZED="$REPO_ROOT/$TARGET_ZED"
    else
        die "TARGET_ZED not found: $TARGET_ZED"
    fi
fi
command -v node >/dev/null 2>&1 || die "node is required for report generation"

resolve_realpath() {
    local p="$1"
    if command -v realpath >/dev/null 2>&1; then
        realpath -m "$p" 2>/dev/null && return 0
        if [[ -e "$p" ]]; then
            realpath "$p" 2>/dev/null && return 0
        fi
    fi
    local cur="$p" tail=""
    [[ "$cur" == /* ]] || cur="$PWD/$cur"
    while [[ ! -e "$cur" && "$cur" != "/" ]]; do
        tail="/$(basename "$cur")$tail"
        cur="$(dirname "$cur")"
    done
    if [[ -d "$cur" ]]; then
        cur="$(cd "$cur" && pwd -P)"
    elif [[ -e "$cur" ]]; then
        cur="$(cd "$(dirname "$cur")" && pwd -P)/$(basename "$cur")"
    fi
    if [[ "$cur" == "/" ]]; then
        printf '%s\n' "${tail:-/}"
    else
        printf '%s%s\n' "$cur" "$tail"
    fi
}

# Safety guard: NEVER write reports or artifacts inside the git repository
REPO_ROOT_ABS="$(resolve_realpath "$REPO_ROOT")"
OUT_DIR_ABS="$(resolve_realpath "$OUT_DIR")"
if [[ "$OUT_DIR_ABS" == "$REPO_ROOT_ABS" || "$OUT_DIR_ABS" == "$REPO_ROOT_ABS/"* ]]; then
    die "OUT_DIR ('$OUT_DIR_ABS') must NOT be inside the git repository ('$REPO_ROOT_ABS')"
fi

mkdir -p "$OUT_DIR"
WORK_DIR="$OUT_DIR/work"
CACHE_DIR="$OUT_DIR/cache"
mkdir -p "$WORK_DIR" "$CACHE_DIR"

# Core-0 pinning detection
PIN_CMD=()
CORE_PINNED=0
if command -v taskset >/dev/null 2>&1 && taskset -c "$PIN_CORE" true 2>/dev/null; then
    PIN_CMD=(taskset -c "$PIN_CORE")
    CORE_PINNED=1
else
    warn "taskset -c $PIN_CORE unavailable; running unpinned"
fi

# Host & compiler metadata
CPU_MODEL="$(awk -F: '/model name/ {gsub(/^[ \t]+/, "", $2); print $2; exit}' /proc/cpuinfo 2>/dev/null || uname -m)"
KERNEL_REL="$(uname -r)"
ZEDC_VERSION="$("$ZEDC" version 2>/dev/null | head -n 1 || "$ZEDC" --version 2>/dev/null | head -n 1 || echo "unknown")"
TIMESTAMP_UTC="$(date -u +%Y-%m-%dT%H:%M:%SZ)"

# Probe `perf stat` and `perf record`
HAVE_PERF=0
HAVE_PERF_STAT=0
HAVE_PERF_RECORD=0
PERF_STAT_EVENTS=""
REQ_PERF_EVENTS="instructions,cycles,cache-misses,branch-misses,L1-icache-load-misses"

probe_perf_stat_events() {
    local evs="$1"
    local out
    out="$("${PIN_CMD[@]}" perf stat -x, -e "$evs" -- /bin/true 2>&1)" || return 1
    awk -F, -v need="$(awk -v s="$evs" 'BEGIN{print split(s,a,",")}')" '
        $1 ~ /^[0-9]+$/ { ok++ }
        END { exit !(ok == need) }
    ' <<< "$out"
}

if command -v perf >/dev/null 2>&1; then
    HAVE_PERF=1
    if probe_perf_stat_events "$REQ_PERF_EVENTS"; then
        HAVE_PERF_STAT=1
        PERF_STAT_EVENTS="$REQ_PERF_EVENTS"
    else
        # Fallback: probe each requested event individually
        avail=()
        IFS=',' read -r -a ev_arr <<< "$REQ_PERF_EVENTS"
        for ev in "${ev_arr[@]}"; do
            if probe_perf_stat_events "$ev"; then
                avail+=("$ev")
            fi
        done
        if [[ "${#avail[@]}" -gt 0 ]]; then
            HAVE_PERF_STAT=1
            PERF_STAT_EVENTS="$(IFS=','; echo "${avail[*]}")"
            warn "using supported perf stat subset: $PERF_STAT_EVENTS (full set '$REQ_PERF_EVENTS' partially unsupported)"
        else
            warn "perf stat hardware counters unavailable on this host; falling back to wall-clock only"
        fi
    fi

    if "${PIN_CMD[@]}" perf record -e instructions:u,cycles:u -F "$PERF_FREQ" -o "$WORK_DIR/probe.perf.data" -- /bin/true >/dev/null 2>&1; then
        HAVE_PERF_RECORD=1
        rm -f "$WORK_DIR/probe.perf.data"
    else
        warn "perf record unavailable or restricted on this host (check /proc/sys/kernel/perf_event_paranoid)"
    fi
else
    warn "perf not found in PATH; PMU stat and hotspot profiling will be skipped"
fi

# Run a single `zedc emit-obj` measurement with wall-time + optional `perf stat`
# Writes `<tag>.meta` (key=value lines) and `<tag>.perf.csv` under `$WORK_DIR`.
run_compile_measure() {
    local tag="$1"
    local no_cache="$2"
    local cache_dir="$3"
    local opt_level="$4"
    local out_obj="$5"
    local use_perf="$6"

    local csv_file="$WORK_DIR/${tag}.perf.csv"
    local log_file="$WORK_DIR/${tag}.compile.log"
    local meta_file="$WORK_DIR/${tag}.meta"
    rm -f "$csv_file" "$log_file" "$meta_file" "$out_obj"

    local -a env_cmd=(env)
    # GNU env requires all -u VAR options before VAR=VAL assignments
    if [[ "$no_cache" == "1" ]]; then
        env_cmd+=(-u ZED_CACHE_DIR)
    else
        env_cmd+=(-u ZED_NO_CACHE)
    fi
    if [[ -z "$opt_level" ]]; then
        env_cmd+=(-u ZED_OPT_LEVEL)
    fi
    if [[ "$no_cache" == "1" ]]; then
        env_cmd+=(ZED_NO_CACHE=1)
    else
        env_cmd+=("ZED_CACHE_DIR=$cache_dir")
    fi
    if [[ -n "$opt_level" ]]; then
        env_cmd+=("ZED_OPT_LEVEL=$opt_level")
    fi

    local -a full_cmd=()
    if [[ "${#PIN_CMD[@]}" -gt 0 ]]; then
        full_cmd+=("${PIN_CMD[@]}")
    fi
    full_cmd+=("${env_cmd[@]}")
    if [[ "$use_perf" == "1" && "$HAVE_PERF_STAT" -eq 1 ]]; then
        full_cmd+=(perf stat -x, -e "$PERF_STAT_EVENTS" -o "$csv_file" --)
    fi
    full_cmd+=("$ZEDC" emit-obj "$TARGET_ZED" "$out_obj")

    local t0 t1 rc=0
    t0="$(date +%s%N)"
    "${full_cmd[@]}" >"$log_file" 2>&1 || rc=$?
    t1="$(date +%s%N)"

    local wall_ns=$(( t1 - t0 ))
    local obj_bytes=0
    local obj_sha256=""
    if [[ -f "$out_obj" ]]; then
        obj_bytes="$(stat -c%s "$out_obj" 2>/dev/null || wc -c < "$out_obj")"
        obj_sha256="$(sha256sum "$out_obj" | awk '{print $1}')"
    fi

    cat > "$meta_file" <<EOF
tag=$tag
exit_code=$rc
wall_ns=$wall_ns
obj_path=$out_obj
obj_bytes=$obj_bytes
obj_sha256=$obj_sha256
no_cache=$no_cache
opt_level=$opt_level
perf_csv=$([[ -f "$csv_file" ]] && echo "$csv_file" || echo "")
log_file=$log_file
EOF

    if [[ "$rc" -ne 0 ]]; then
        warn "[$tag] zedc emit-obj failed (rc=$rc); see $log_file"
        return "$rc"
    fi
    return 0
}

echo "[profile_selfhost_compile] ZEDC=$ZEDC" >&2
echo "[profile_selfhost_compile] TARGET_ZED=$TARGET_ZED" >&2
echo "[profile_selfhost_compile] OUT_DIR=$OUT_DIR (core_pinned=$CORE_PINNED core=$PIN_CORE)" >&2

# ===========================================================================
# PASS 1: Cold (`ZED_NO_CACHE=1`) vs Warm incremental cache + perf stat
# ===========================================================================
echo "[Pass 1/4] Cold (ZED_NO_CACHE=1) vs Warm incremental cache + perf stat..." >&2
rm -rf "$CACHE_DIR"
mkdir -p "$CACHE_DIR"

run_compile_measure "cold" "1" "" "" "$WORK_DIR/cold.o" "1" || die "Pass 1 cold compile failed (see $WORK_DIR/cold.compile.log)"
run_compile_measure "warm_populate" "0" "$CACHE_DIR" "" "$WORK_DIR/warm_populate.o" "0" || die "Pass 1 warm-populate compile failed (see $WORK_DIR/warm_populate.compile.log)"
run_compile_measure "warm" "0" "$CACHE_DIR" "" "$WORK_DIR/warm.o" "1" || die "Pass 1 warm compile failed (see $WORK_DIR/warm.compile.log)"

OBJ_IDENTICAL="false"
if [[ -f "$WORK_DIR/cold.o" && -f "$WORK_DIR/warm.o" ]] && cmp -s "$WORK_DIR/cold.o" "$WORK_DIR/warm.o"; then
    OBJ_IDENTICAL="true"
fi

# ===========================================================================
# PASS 2: perf record (-F 999 -g --call-graph dwarf) + report + top-20 annotate
# ===========================================================================
PERF_DATA="$OUT_DIR/perf.data"
PERF_HOTSPOTS="$OUT_DIR/perf_hotspots.txt"
PERF_TOP20_ANNOTATE="$OUT_DIR/perf_top20_annotate.txt"
TOP20_SYMS_FILE="$WORK_DIR/top20_syms.txt"
rm -f "$PERF_DATA" "$PERF_HOTSPOTS" "$PERF_TOP20_ANNOTATE" "$TOP20_SYMS_FILE"

PASS2_STATUS="skipped"
if [[ "$HAVE_PERF_RECORD" -eq 1 ]]; then
    echo "[Pass 2/4] perf record (-e instructions:u,cycles:u -F $PERF_FREQ -g --call-graph dwarf)..." >&2
    rec_rc=0
    "${PIN_CMD[@]}" env -u ZED_CACHE_DIR -u ZED_OPT_LEVEL ZED_NO_CACHE=1 \
        perf record -e instructions:u,cycles:u -F "$PERF_FREQ" -g --call-graph dwarf -o "$PERF_DATA" -- \
        "$ZEDC" emit-obj "$TARGET_ZED" "$WORK_DIR/perf_rec.o" \
        >"$WORK_DIR/pass2_record.log" 2>&1 || rec_rc=$?

    if [[ "$rec_rc" -eq 0 && -s "$PERF_DATA" ]]; then
        perf report -i "$PERF_DATA" --stdio --no-children --percent-limit 0.5 \
            >"$PERF_HOTSPOTS" 2>"$WORK_DIR/pass2_report.err" || true

        # Extract top-20 unique user-space hotspot symbols (ranked by instructions:u, then cycles:u)
        node - "$PERF_HOTSPOTS" "$TOP20_SYMS_FILE" <<'NODE'
const fs = require("fs");

const [hotspotsPath, outPath] = process.argv.slice(2);
const eventRe = /^#\s*Samples:\s*\d+\S*\s+of event\s+'([^']+)'/;
const rowRe = /^\s*([0-9]+\.[0-9]+)%\s+(\S+)\s+(\S+)\s+\[([^\]]+)\]\s+(.+?)\s*$/;
const hexSymRe = /^(?:0x)?[0-9a-fA-F]{8,}$/;

let curEv = null;
const byEv = { instructions: [], cycles: [] };
let text = "";
try {
  text = fs.readFileSync(hotspotsPath, "utf8");
} catch {
  text = "";
}

for (const line of text.split(/\r?\n/)) {
  const m = line.match(eventRe);
  if (m) {
    const ev = m[1];
    if (ev.includes("instruction")) curEv = "instructions";
    else if (ev.includes("cycle")) curEv = "cycles";
    else curEv = null;
    continue;
  }
  if (curEv === null) continue;
  const rm = line.match(rowRe);
  if (rm) {
    const pct = parseFloat(rm[1]);
    const dso = rm[3];
    const dom = rm[4];
    const sym = rm[5].trim();
    if (dom === "k" || dso === "[unknown]" || hexSymRe.test(sym)) continue;
    byEv[curEv].push([pct, dso, sym]);
  }
}

const seen = new Set();
const ordered = [];
for (const ev of ["instructions", "cycles"]) {
  const sorted = byEv[ev].slice().sort((a, b) => b[0] - a[0]);
  for (const [, , sym] of sorted) {
    if (!seen.has(sym)) {
      seen.add(sym);
      ordered.push(sym);
    }
    if (ordered.length >= 20) break;
  }
  if (ordered.length >= 20) break;
}

fs.writeFileSync(outPath, ordered.map((s) => s + "\n").join(""), "utf8");
NODE

        echo "[Pass 2/4] Annotating top-20 hotspots into $PERF_TOP20_ANNOTATE..." >&2
        : > "$PERF_TOP20_ANNOTATE"
        if [[ -s "$TOP20_SYMS_FILE" ]]; then
            rank=0
            while IFS= read -r sym; do
                [[ -n "$sym" ]] || continue
                rank=$((rank + 1))
                {
                    printf '================================================================================\n'
                    printf '[#%d] perf annotate --stdio -l --symbol=%s\n' "$rank" "$sym"
                    printf '================================================================================\n'
                    perf annotate -i "$PERF_DATA" --stdio -l --symbol="$sym" 2>/dev/null || echo "(annotation unavailable for symbol '$sym')"
                    printf '\n'
                } >> "$PERF_TOP20_ANNOTATE"
            done < "$TOP20_SYMS_FILE"
        else
            {
                echo "# No user-space hotspot symbols exceeded 0.5% threshold (workload may be too short for -F $PERF_FREQ)."
                perf annotate -i "$PERF_DATA" --stdio -l 2>/dev/null | head -n 400 || true
            } > "$PERF_TOP20_ANNOTATE"
        fi
        PASS2_STATUS="ok"
    else
        PASS2_STATUS="failed"
        warn "Pass 2 perf record failed (rc=$rec_rc); see $WORK_DIR/pass2_record.log"
    fi
else
    echo "[Pass 2/4] Skipped (perf record unavailable)" >&2
    printf '# perf record unavailable on this host\n' > "$PERF_HOTSPOTS"
    printf '# perf record unavailable on this host\n' > "$PERF_TOP20_ANNOTATE"
fi

# ===========================================================================
# PASS 3 (Optional --valgrind): Callgrind + Massif
# ===========================================================================
CALLGRIND_OUT="$OUT_DIR/callgrind.out"
CALLGRIND_TXT="$OUT_DIR/callgrind_annotate.txt"
MASSIF_OUT="$OUT_DIR/massif.out"
MASSIF_TXT="$OUT_DIR/massif_report.txt"
PASS3_STATUS="disabled"

if [[ "$ENABLE_VALGRIND" -eq 1 ]]; then
    if ! command -v valgrind >/dev/null 2>&1; then
        PASS3_STATUS="missing_tool"
        warn "--valgrind requested but 'valgrind' is not installed in PATH"
    else
        echo "[Pass 3/4] Valgrind Callgrind + Massif allocation hotspot analysis..." >&2
        rm -f "$CALLGRIND_OUT" "$CALLGRIND_TXT" "$MASSIF_OUT" "$MASSIF_TXT"

        cg_rc=0
        cg_t0="$(date +%s%N)"
        "${PIN_CMD[@]}" env -u ZED_CACHE_DIR -u ZED_OPT_LEVEL ZED_NO_CACHE=1 \
            valgrind --tool=callgrind --callgrind-out-file="$CALLGRIND_OUT" \
            "$ZEDC" emit-obj "$TARGET_ZED" "$WORK_DIR/valgrind_callgrind.o" \
            >"$WORK_DIR/pass3_callgrind.log" 2>&1 || cg_rc=$?
        cg_t1="$(date +%s%N)"
        echo "callgrind_wall_ns=$(( cg_t1 - cg_t0 ))" > "$WORK_DIR/valgrind.meta"
        echo "callgrind_rc=$cg_rc" >> "$WORK_DIR/valgrind.meta"

        if [[ "$cg_rc" -eq 0 && -s "$CALLGRIND_OUT" ]]; then
            if command -v callgrind_annotate >/dev/null 2>&1; then
                callgrind_annotate --auto=yes "$CALLGRIND_OUT" >"$CALLGRIND_TXT" 2>"$WORK_DIR/pass3_cg_annotate.err" || true
            else
                warn "callgrind_annotate not found in PATH"
            fi
        else
            warn "valgrind callgrind failed (rc=$cg_rc); see $WORK_DIR/pass3_callgrind.log"
        fi

        ms_rc=0
        ms_t0="$(date +%s%N)"
        "${PIN_CMD[@]}" env -u ZED_CACHE_DIR -u ZED_OPT_LEVEL ZED_NO_CACHE=1 \
            valgrind --tool=massif --massif-out-file="$MASSIF_OUT" --stacks=yes \
            "$ZEDC" emit-obj "$TARGET_ZED" "$WORK_DIR/valgrind_massif.o" \
            >"$WORK_DIR/pass3_massif.log" 2>&1 || ms_rc=$?
        ms_t1="$(date +%s%N)"
        echo "massif_wall_ns=$(( ms_t1 - ms_t0 ))" >> "$WORK_DIR/valgrind.meta"
        echo "massif_rc=$ms_rc" >> "$WORK_DIR/valgrind.meta"

        if [[ "$ms_rc" -eq 0 && -s "$MASSIF_OUT" ]]; then
            if command -v ms_print >/dev/null 2>&1; then
                ms_print "$MASSIF_OUT" >"$MASSIF_TXT" 2>"$WORK_DIR/pass3_ms_print.err" || true
            else
                warn "ms_print not found in PATH"
            fi
        else
            warn "valgrind massif failed (rc=$ms_rc); see $WORK_DIR/pass3_massif.log"
        fi

        if [[ "$cg_rc" -eq 0 && "$ms_rc" -eq 0 ]]; then
            PASS3_STATUS="ok"
        else
            PASS3_STATUS="partial_or_failed"
        fi
    fi
else
    echo "[Pass 3/4] Valgrind skipped (pass --valgrind to enable)" >&2
fi

# ===========================================================================
# PASS 4 (Optional --debug-mode): -O3 vs -O1 vs -O0 tier comparison
# ===========================================================================
PASS4_STATUS="disabled"
if [[ "$ENABLE_DEBUG_MODE" -eq 1 ]]; then
    echo "[Pass 4/4] Measuring optimization tiers: -O3 vs -O1 (ZED_OPT_LEVEL=1) vs -O0 (ZED_OPT_LEVEL=0)..." >&2
    p4_fail=0
    run_compile_measure "tier_o3" "1" "" "3" "$WORK_DIR/tier_o3.o" "1" || p4_fail=1
    run_compile_measure "tier_o1" "1" "" "1" "$WORK_DIR/tier_o1.o" "1" || p4_fail=1
    run_compile_measure "tier_o0" "1" "" "0" "$WORK_DIR/tier_o0.o" "1" || p4_fail=1
    if [[ "$p4_fail" -eq 0 ]]; then
        PASS4_STATUS="ok"
    else
        PASS4_STATUS="partial_or_failed"
    fi
else
    echo "[Pass 4/4] Debug/opt-tier mode skipped (pass --debug-mode to enable)" >&2
fi

# ===========================================================================
# Emit $OUT_DIR/summary.json and $OUT_DIR/report.md
# ===========================================================================
SUMMARY_JSON="$OUT_DIR/summary.json"
REPORT_MD="$OUT_DIR/report.md"

node - \
    "$OUT_DIR" "$WORK_DIR" "$SUMMARY_JSON" "$REPORT_MD" \
    "$ZEDC" "$ZEDC_VERSION" "$TARGET_ZED" "$CPU_MODEL" "$KERNEL_REL" \
    "$TIMESTAMP_UTC" "$CORE_PINNED" "$PIN_CORE" "$PERF_FREQ" \
    "$PERF_STAT_EVENTS" "$OBJ_IDENTICAL" "$PASS2_STATUS" "$PASS3_STATUS" "$PASS4_STATUS" \
    "$ENABLE_VALGRIND" "$ENABLE_DEBUG_MODE" \
<<'NODE'
const fs = require("fs");
const path = require("path");

const [
  outDir, workDir, summaryJson, reportMd,
  zedc, zedcVersion, targetZed, cpuModel, kernelRel,
  timestampUtc, corePinnedStr, pinCoreStr, perfFreqStr,
  perfStatEvents, objIdenticalStr, pass2Status, pass3Status, pass4Status,
  enableValgrindStr, enableDebugModeStr,
] = process.argv.slice(2, 22);

const corePinned = corePinnedStr === "1";
const pinCore = parseInt(pinCoreStr, 10);
const perfFreq = parseInt(perfFreqStr, 10);
const objIdentical = objIdenticalStr === "true";
const enableValgrind = enableValgrindStr === "1";
const enableDebugMode = enableDebugModeStr === "1";

function isFile(p) {
  try {
    return fs.statSync(p).isFile();
  } catch {
    return false;
  }
}

function round3(x) {
  return Number(x.toFixed(3));
}

function parseStrictNumber(s) {
  if (/^[+-]?\d+$/.test(s)) return Number(s);
  if (/^[+-]?(?:\d+\.?\d*|\.\d+)(?:[eE][+-]?\d+)?$/.test(s)) {
    const n = Number(s);
    return Number.isFinite(n) ? n : null;
  }
  return null;
}

function readKv(filePath) {
  const res = {};
  if (!isFile(filePath)) return res;
  const lines = fs.readFileSync(filePath, "utf8").split(/\r?\n/);
  for (const line of lines) {
    const eq = line.indexOf("=");
    if (eq !== -1) {
      res[line.slice(0, eq).trim()] = line.slice(eq + 1).trim();
    }
  }
  return res;
}

function parsePerfCsv(filePath) {
  const metrics = {};
  if (!filePath || !isFile(filePath)) return metrics;
  const hybRe = /^[^/]+\/([^/]+)\//;
  const lines = fs.readFileSync(filePath, "utf8").split(/\r?\n/);
  for (const rawLine of lines) {
    const line = rawLine.trim();
    if (!line || line.startsWith("#")) continue;
    const parts = line.split(",");
    if (parts.length < 3) continue;
    const valS = parts[0].trim();
    const evRaw = parts[2].trim();
    let ev = evRaw;
    const mHyb = ev.match(hybRe);
    if (mHyb) ev = mHyb[1];
    ev = ev.split(":")[0];
    const val = parseStrictNumber(valS);
    let pctRunning = null;
    if (parts.length >= 5 && parts[4].trim()) {
      pctRunning = parseStrictNumber(parts[4].trim());
    }
    if (val !== null) {
      metrics[ev] = { count: val, pct_running: pctRunning, raw_event: evRaw };
    }
  }
  return metrics;
}

function loadRunRecord(tag) {
  const meta = readKv(path.join(workDir, `${tag}.meta`));
  if (Object.keys(meta).length === 0) return null;
  const wallNs = parseInt(meta.wall_ns || "0", 10);
  const perf = parsePerfCsv(meta.perf_csv || "");

  const evCnt = (name) => (perf[name] ? perf[name].count : null);
  const insns = evCnt("instructions");
  const cycles = evCnt("cycles");
  const ipc = insns !== null && cycles && cycles > 0 ? round3(insns / cycles) : null;
  return {
    tag,
    exit_code: parseInt(meta.exit_code !== undefined ? meta.exit_code : "-1", 10),
    wall_ms: round3(wallNs / 1000000.0),
    wall_ns: wallNs,
    obj_bytes: parseInt(meta.obj_bytes || "0", 10),
    obj_sha256: meta.obj_sha256 || "",
    instructions: insns,
    cycles,
    ipc,
    cache_misses: evCnt("cache-misses"),
    branch_misses: evCnt("branch-misses"),
    l1_icache_load_misses: evCnt("L1-icache-load-misses"),
    perf_raw: perf,
  };
}

function parsePerfHotspots(filePath) {
  const eventRe = /^#\s*Samples:\s*(\d+\S*)\s+of event\s+'([^']+)'/;
  const countRe = /^#\s*Event count \(approx\.\):\s*(\d+)/;
  const rowRe = /^\s*([0-9]+\.[0-9]+)%\s+(\S+)\s+(\S+)\s+\[([^\]]+)\]\s+(.+?)\s*$/;

  let curEv = null;
  const eventMeta = {};
  const entries = { instructions: [], cycles: [] };

  if (!isFile(filePath)) return [eventMeta, [], []];

  const lines = fs.readFileSync(filePath, "utf8").split(/\r?\n/);
  for (const line of lines) {
    const em = line.match(eventRe);
    if (em) {
      const [, samplesS, evName] = em;
      if (evName.includes("instruction")) curEv = "instructions";
      else if (evName.includes("cycle")) curEv = "cycles";
      else curEv = null;
      if (curEv) {
        eventMeta[curEv] = { event: evName, samples: samplesS, approx_count: null };
      }
      continue;
    }
    const cm = line.match(countRe);
    if (cm && curEv && eventMeta[curEv]) {
      eventMeta[curEv].approx_count = parseInt(cm[1], 10);
      continue;
    }
    if (curEv === null) continue;
    const rm = line.match(rowRe);
    if (rm) {
      entries[curEv].push({
        pct: parseFloat(rm[1]),
        command: rm[2],
        dso: rm[3],
        domain: rm[4],
        symbol: rm[5].trim(),
      });
    }
  }

  const insnsMap = new Map();
  for (const e of entries.instructions) {
    insnsMap.set(`${e.dso}\0${e.symbol}`, e.pct);
  }
  const cyclesMap = new Map();
  for (const e of entries.cycles) {
    cyclesMap.set(`${e.dso}\0${e.symbol}`, e.pct);
  }

  const top25Insns = entries.instructions
    .slice()
    .sort((a, b) => b.pct - a.pct)
    .slice(0, 25)
    .map((e, i) => ({
      rank: i + 1,
      symbol: e.symbol,
      dso: e.dso,
      domain: e.domain,
      pct_instructions: e.pct,
      pct_cycles: cyclesMap.has(`${e.dso}\0${e.symbol}`)
        ? cyclesMap.get(`${e.dso}\0${e.symbol}`)
        : null,
    }));

  const top25Cycles = entries.cycles
    .slice()
    .sort((a, b) => b.pct - a.pct)
    .slice(0, 25)
    .map((e, i) => ({
      rank: i + 1,
      symbol: e.symbol,
      dso: e.dso,
      domain: e.domain,
      pct_cycles: e.pct,
      pct_instructions: insnsMap.has(`${e.dso}\0${e.symbol}`)
        ? insnsMap.get(`${e.dso}\0${e.symbol}`)
        : null,
    }));

  return [eventMeta, top25Insns, top25Cycles];
}

function parseCallgrindAnnotate(filePath) {
  const res = { total_ir: null, top_functions: [] };
  if (!isFile(filePath)) return res;
  const totalRe = /^\s*([0-9,]+)\s+\(100\.0+%?\)\s+PROGRAM TOTALS/;
  const fnRe = /^\s*([0-9,]+)\s+\(\s*([0-9.]+)%\)\s+(.+?)\s*$/;
  let inTable = false;
  const lines = fs.readFileSync(filePath, "utf8").split(/\r?\n/);
  for (const line of lines) {
    const tm = line.match(totalRe);
    if (tm) {
      res.total_ir = parseInt(tm[1].replaceAll(",", ""), 10);
      inTable = true;
      continue;
    }
    if (!inTable) continue;
    if (line.startsWith("-- Auto-annotated") || line.startsWith("------")) {
      if (res.top_functions.length > 0) break;
      continue;
    }
    const fm = line.match(fnRe);
    if (fm) {
      const ir = parseInt(fm[1].replaceAll(",", ""), 10);
      const pct = parseFloat(fm[2]);
      const fn = fm[3].trim();
      if (fn !== "PROGRAM TOTALS") {
        res.top_functions.push({ ir, pct, function: fn });
        if (res.top_functions.length >= 25) break;
      }
    }
  }
  return res;
}

function parseMassif(massifOutPath, massifTxtPath) {
  const res = {
    peak_snapshot: null,
    peak_heap_bytes: null,
    peak_heap_extra_bytes: null,
    peak_stacks_bytes: null,
    peak_total_bytes: null,
    top_peak_allocators: [],
  };
  if (isFile(massifOutPath)) {
    const snaps = [];
    let cur = null;
    for (const rawLine of fs.readFileSync(massifOutPath, "utf8").split(/\r?\n/)) {
      const line = rawLine.trim();
      if (line.startsWith("snapshot=")) {
        if (cur) snaps.push(cur);
        cur = { snapshot: parseInt(line.slice("snapshot=".length), 10) };
      } else if (line.includes("=") && cur) {
        const eq = line.indexOf("=");
        const k = line.slice(0, eq);
        const v = line.slice(eq + 1);
        if (k === "mem_heap_B" || k === "mem_heap_extra_B" || k === "mem_stacks_B") {
          const parsedInt = parseStrictNumber(v);
          if (parsedInt !== null && Number.isInteger(parsedInt)) cur[k] = parsedInt;
        } else if (k === "heap_tree") {
          cur[k] = v;
        }
      }
    }
    if (cur) snaps.push(cur);
    let best = null;
    for (const s of snaps) {
      const tot = (s.mem_heap_B || 0) + (s.mem_heap_extra_B || 0) + (s.mem_stacks_B || 0);
      s.total = tot;
      if (best === null || tot > best.total) best = s;
    }
    if (best) {
      res.peak_snapshot = best.snapshot !== undefined ? best.snapshot : null;
      res.peak_heap_bytes = best.mem_heap_B || 0;
      res.peak_heap_extra_bytes = best.mem_heap_extra_B || 0;
      res.peak_stacks_bytes = best.mem_stacks_B || 0;
      res.peak_total_bytes = best.total;
    }
  }

  if (isFile(massifTxtPath)) {
    const allocRe = /^->([0-9.]+)%\s+\(([0-9,]+)B\)\s+(.+?)\s*$/;
    const subAllocRe = /^\| ->([0-9.]+)%\s+\(([0-9,]+)B\)\s+(.+?)\s*$/;
    const lines = fs.readFileSync(massifTxtPath, "utf8").split(/\r?\n/);
    const peakSnap = res.peak_snapshot;
    let peakIdx = -1;
    if (peakSnap !== null) {
      const snapRe = new RegExp(`^\\s*${peakSnap}\\s+[0-9,]+\\s+[0-9,]+`);
      for (let i = 0; i < lines.length; i++) {
        if (
          snapRe.test(lines[i]) &&
          i + 1 < lines.length &&
          lines[i + 1].includes("heap allocation functions")
        ) {
          peakIdx = i + 1;
          break;
        }
      }
    }
    let scan;
    if (peakIdx >= 0) {
      scan = [];
      for (let i = peakIdx + 1; i < lines.length; i++) {
        if (lines[i].startsWith("-------")) break;
        scan.push(lines[i]);
      }
    } else {
      scan = lines;
    }
    const seenAlloc = new Set();
    for (const line of scan) {
      const am = line.match(allocRe) || line.match(subAllocRe);
      if (am) {
        const pct = parseFloat(am[1]);
        const b = parseInt(am[2].replaceAll(",", ""), 10);
        const site = am[3].trim();
        if (
          site.includes("below ms_print's threshold") ||
          site.includes("below massif's threshold")
        ) {
          continue;
        }
        const key = `${pct}\0${b}\0${site}`;
        if (!seenAlloc.has(key)) {
          seenAlloc.add(key);
          res.top_peak_allocators.push({ pct, bytes: b, site });
          if (res.top_peak_allocators.length >= 15) break;
        }
      }
    }
  }
  return res;
}

function safeRatio(num, den) {
  if (num === null || num === undefined || den === null || den === undefined || den === 0) {
    return null;
  }
  return round3(num / den);
}

function fmtInt(v) {
  if (typeof v !== "number" || !Number.isInteger(v)) return "n/a";
  return v.toString().replace(/\B(?=(\d{3})+(?!\d))/g, ",");
}

function fmtFloat(v, suffix = "") {
  if (typeof v !== "number" || Number.isNaN(v)) return "n/a";
  return v.toFixed(3) + suffix;
}

function fmtPct(v) {
  if (typeof v !== "number" || Number.isNaN(v)) return "n/a";
  return v.toFixed(2) + "%";
}

const cold = loadRunRecord("cold");
const warmPop = loadRunRecord("warm_populate");
const warm = loadRunRecord("warm");

const speedupWallX = safeRatio(cold ? cold.wall_ns : null, warm ? warm.wall_ns : null);
const speedupInsnsX = safeRatio(cold ? cold.instructions : null, warm ? warm.instructions : null);
const speedupCyclesX = safeRatio(cold ? cold.cycles : null, warm ? warm.cycles : null);

const hotspotsPath = path.join(outDir, "perf_hotspots.txt");
const [eventMeta, top25Insns, top25Cycles] = parsePerfHotspots(hotspotsPath);

let top20Syms = [];
const top20Path = path.join(workDir, "top20_syms.txt");
if (isFile(top20Path)) {
  top20Syms = fs
    .readFileSync(top20Path, "utf8")
    .split(/\r?\n/)
    .map((l) => l.trim())
    .filter(Boolean);
}

const pass3Data = { enabled: enableValgrind, status: pass3Status };
if (enableValgrind) {
  const vgMeta = readKv(path.join(workDir, "valgrind.meta"));
  Object.assign(pass3Data, {
    callgrind_wall_ms: round3(parseInt(vgMeta.callgrind_wall_ns || "0", 10) / 1000000.0),
    massif_wall_ms: round3(parseInt(vgMeta.massif_wall_ns || "0", 10) / 1000000.0),
    callgrind: parseCallgrindAnnotate(path.join(outDir, "callgrind_annotate.txt")),
    massif: parseMassif(path.join(outDir, "massif.out"), path.join(outDir, "massif_report.txt")),
    files: {
      callgrind_out: path.join(outDir, "callgrind.out"),
      callgrind_annotate: path.join(outDir, "callgrind_annotate.txt"),
      massif_out: path.join(outDir, "massif.out"),
      massif_report: path.join(outDir, "massif_report.txt"),
    },
  });
}

const pass4Data = { enabled: enableDebugMode, status: pass4Status, tiers: {} };
if (enableDebugMode) {
  const tO3 = loadRunRecord("tier_o3");
  const tO1 = loadRunRecord("tier_o1");
  const tO0 = loadRunRecord("tier_o0");
  pass4Data.tiers = { O3: tO3, O1: tO1, O0: tO0 };
  pass4Data.ratios_vs_o3 = {
    O1_speedup_wall_x: safeRatio(tO3 ? tO3.wall_ns : null, tO1 ? tO1.wall_ns : null),
    O0_speedup_wall_x: safeRatio(tO3 ? tO3.wall_ns : null, tO0 ? tO0.wall_ns : null),
    O1_speedup_insns_x: safeRatio(tO3 ? tO3.instructions : null, tO1 ? tO1.instructions : null),
    O0_speedup_insns_x: safeRatio(tO3 ? tO3.instructions : null, tO0 ? tO0.instructions : null),
  };
}

const summary = {
  schema_version: 1,
  tool: "profile_selfhost_compile.sh",
  timestamp_utc: timestampUtc,
  host: {
    cpu_model: cpuModel,
    kernel: kernelRel,
    core_pinned: corePinned,
    pin_core: pinCore,
    perf_stat_events: perfStatEvents ? perfStatEvents.split(",") : [],
    perf_freq_hz: perfFreq,
  },
  target: {
    zedc,
    zedc_version: zedcVersion,
    target_zed: targetZed,
    out_dir: outDir,
  },
  pass1_cache_perf: {
    cold,
    warm_populate: warmPop,
    warm,
    obj_identical: objIdentical,
    speedup_wall_x: speedupWallX,
    speedup_insns_x: speedupInsnsX,
    speedup_cycles_x: speedupCyclesX,
  },
  pass2_perf_hotspots: {
    status: pass2Status,
    event_meta: eventMeta,
    top25_by_instructions: top25Insns,
    top25_by_cycles: top25Cycles,
    top20_annotated_symbols: top20Syms,
    files: {
      perf_data: path.join(outDir, "perf.data"),
      perf_hotspots: path.join(outDir, "perf_hotspots.txt"),
      perf_top20_annotate: path.join(outDir, "perf_top20_annotate.txt"),
    },
  },
  pass3_valgrind: pass3Data,
  pass4_debug_mode: pass4Data,
};

fs.writeFileSync(summaryJson, JSON.stringify(summary, null, 2) + "\n", "utf8");

// Build Markdown report
const md = [];
md.push("# Top-Down Self-Compilation Profile Report");
md.push("");
md.push(`- **Timestamp (UTC):** \`${timestampUtc}\``);
md.push(`- **Compiler (\`ZEDC\`):** \`${zedc}\` (\`${zedcVersion}\`)`);
md.push(`- **Target (\`TARGET_ZED\`):** \`${targetZed}\``);
md.push(`- **Host CPU:** \`${cpuModel}\` (Linux \`${kernelRel}\`, Core-0 pinned: \`${corePinned}\` core \`${pinCore}\`)`);
md.push(`- **Output Directory:** \`${outDir}\``);
md.push("");

md.push("## Pass 1: Cold (`ZED_NO_CACHE=1`) vs Warm Incremental Cache + PMU");
md.push("");
md.push("| Mode | Wall (ms) | Instructions | Cycles | IPC | Cache Misses | Branch Misses | L1-icache Misses | `.o` Bytes |");
md.push("|---|---:|---:|---:|---:|---:|---:|---:|---:|");
for (const [label, rec] of [
  ["Cold (`ZED_NO_CACHE=1`)", cold],
  ["Warm Populate", warmPop],
  ["Warm Cache Hit", warm],
]) {
  if (!rec) continue;
  md.push(
    `| ${label} | ${fmtFloat(rec.wall_ms)} | ${fmtInt(rec.instructions)} | ` +
      `${fmtInt(rec.cycles)} | ${fmtFloat(rec.ipc)} | ${fmtInt(rec.cache_misses)} | ` +
      `${fmtInt(rec.branch_misses)} | ${fmtInt(rec.l1_icache_load_misses)} | ${fmtInt(rec.obj_bytes)} |`
  );
}
md.push("");
md.push(`- **Byte-Exact Object Parity (Cold vs Warm):** \`${objIdentical ? "PASS" : "DIFF"}\``);
md.push(
  `- **Warm Cache Speedup:** Wall \`${fmtFloat(speedupWallX, "x")}\` | Instructions \`${fmtFloat(
    speedupInsnsX,
    "x"
  )}\` | Cycles \`${fmtFloat(speedupCyclesX, "x")}\``
);
md.push("");

md.push(
  `## Pass 2: Top-25 Hotspots (\`perf record -e instructions:u,cycles:u -F ${perfFreq} -g --call-graph dwarf\`)`
);
md.push("");
md.push(`- **Status:** \`${pass2Status}\` (cutoff \`>= 0.5%\` per \`perf report --stdio --no-children --percent-limit 0.5\`)`);
for (const v of Object.values(eventMeta)) {
  md.push(`- **Event \`${v.event}\`:** \`${v.samples}\` samples (approx count \`${fmtInt(v.approx_count)}\`)`);
}
md.push("");

md.push("### Top-25 Functions Ranked by `% instructions`");
md.push("");
if (top25Insns.length > 0) {
  md.push("| Rank | `% instructions` | `% cycles` | DSO | Symbol |");
  md.push("|---:|---:|---:|---|---|");
  for (const r of top25Insns) {
    md.push(
      `| ${r.rank} | ${fmtPct(r.pct_instructions)} | ${fmtPct(r.pct_cycles)} | \`${r.dso}\` | \`${r.symbol}\` |`
    );
  }
} else {
  md.push("_No functions above 0.5% threshold recorded for `instructions:u`._");
}
md.push("");

md.push("### Top-25 Functions Ranked by `% cycles`");
md.push("");
if (top25Cycles.length > 0) {
  md.push("| Rank | `% cycles` | `% instructions` | DSO | Symbol |");
  md.push("|---:|---:|---:|---|---|");
  for (const r of top25Cycles) {
    md.push(
      `| ${r.rank} | ${fmtPct(r.pct_cycles)} | ${fmtPct(r.pct_instructions)} | \`${r.dso}\` | \`${r.symbol}\` |`
    );
  }
} else {
  md.push("_No functions above 0.5% threshold recorded for `cycles:u`._");
}
md.push("");

if (enableValgrind) {
  md.push("## Pass 3: Valgrind Callgrind + Massif Allocation Hotspots");
  md.push("");
  md.push(`- **Status:** \`${pass3Status}\``);
  const cg = pass3Data.callgrind || {};
  const ms = pass3Data.massif || {};
  md.push(
    `- **Callgrind Total Ir:** \`${fmtInt(cg.total_ir)}\` (wall \`${fmtFloat(
      pass3Data.callgrind_wall_ms,
      " ms"
    )}\`)`
  );
  md.push(
    `- **Massif Peak Memory:** Total \`${fmtInt(ms.peak_total_bytes)} B\` ` +
      `(Heap \`${fmtInt(ms.peak_heap_bytes)} B\`, Extra \`${fmtInt(ms.peak_heap_extra_bytes)} B\`, ` +
      `Stack \`${fmtInt(ms.peak_stacks_bytes)} B\`, snapshot \`#${
        ms.peak_snapshot !== null && ms.peak_snapshot !== undefined ? ms.peak_snapshot : "n/a"
      }\`)`
  );
  md.push("");
  if (cg.top_functions && cg.top_functions.length > 0) {
    md.push("### Callgrind Top Functions (Ir)");
    md.push("");
    md.push("| Rank | `% Ir` | Ir Count | Function |");
    md.push("|---:|---:|---:|---|");
    cg.top_functions.slice(0, 15).forEach((fn, idx) => {
      md.push(`| ${idx + 1} | ${fmtPct(fn.pct)} | ${fmtInt(fn.ir)} | \`${fn.function}\` |`);
    });
    md.push("");
  }
  if (ms.top_peak_allocators && ms.top_peak_allocators.length > 0) {
    md.push("### Massif Peak Heap Allocation Callers");
    md.push("");
    md.push("| `% Peak` | Bytes | Allocation Site |");
    md.push("|---:|---:|---|");
    for (const al of ms.top_peak_allocators.slice(0, 15)) {
      md.push(`| ${fmtPct(al.pct)} | ${fmtInt(al.bytes)} | \`${al.site}\` |`);
    }
    md.push("");
  }
}

if (enableDebugMode) {
  md.push("## Pass 4: Optimization Tiers (`-O3` vs `-O1` vs `-O0`)");
  md.push("");
  md.push(`- **Status:** \`${pass4Status}\``);
  md.push("");
  md.push("| Tier | `ZED_OPT_LEVEL` | Wall (ms) | Instructions | Cycles | IPC | Cache Misses | Branch Misses | L1-icache Misses | `.o` Bytes |");
  md.push("|---|---|---:|---:|---:|---:|---:|---:|---:|---:|");
  for (const [label, lvl, key] of [
    ["-O3 (default)", "3", "O3"],
    ["-O1 (dev-fast)", "1", "O1"],
    ["-O0 (unopt)", "0", "O0"],
  ]) {
    const rec = pass4Data.tiers[key];
    if (!rec) continue;
    md.push(
      `| ${label} | \`${lvl}\` | ${fmtFloat(rec.wall_ms)} | ${fmtInt(rec.instructions)} | ` +
        `${fmtInt(rec.cycles)} | ${fmtFloat(rec.ipc)} | ${fmtInt(rec.cache_misses)} | ` +
        `${fmtInt(rec.branch_misses)} | ${fmtInt(rec.l1_icache_load_misses)} | ${fmtInt(rec.obj_bytes)} |`
    );
  }
  const ratios = pass4Data.ratios_vs_o3 || {};
  md.push("");
  md.push(
    `- **Tier Speedups vs \`-O3\`:** ` +
      `\`-O1\` wall \`${fmtFloat(ratios.O1_speedup_wall_x, "x")}\` / insns \`${fmtFloat(
        ratios.O1_speedup_insns_x,
        "x"
      )}\` | ` +
      `\`-O0\` wall \`${fmtFloat(ratios.O0_speedup_wall_x, "x")}\` / insns \`${fmtFloat(
        ratios.O0_speedup_insns_x,
        "x"
      )}\``
  );
  md.push("");
}

md.push("## Artifacts");
md.push("");
md.push(`- JSON summary: \`${summaryJson}\``);
md.push(`- Markdown report: \`${reportMd}\``);
md.push(`- Perf data: \`${path.join(outDir, "perf.data")}\``);
md.push(`- Perf hotspots: \`${path.join(outDir, "perf_hotspots.txt")}\``);
md.push(`- Perf top-20 annotate: \`${path.join(outDir, "perf_top20_annotate.txt")}\``);
if (enableValgrind) {
  md.push(`- Valgrind callgrind: \`${path.join(outDir, "callgrind.out")}\` -> \`${path.join(outDir, "callgrind_annotate.txt")}\``);
  md.push(`- Valgrind massif: \`${path.join(outDir, "massif.out")}\` -> \`${path.join(outDir, "massif_report.txt")}\``);
}
md.push("");

fs.writeFileSync(reportMd, md.join("\n"), "utf8");

console.error(`[profile_selfhost_compile] Wrote ${summaryJson} and ${reportMd}`);
NODE
