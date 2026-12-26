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
command -v python3 >/dev/null 2>&1 || die "python3 is required for report generation"

# Safety guard: NEVER write reports or artifacts inside the git repository
REPO_ROOT_ABS="$(python3 -c 'import os,sys; print(os.path.realpath(sys.argv[1]))' "$REPO_ROOT")"
OUT_DIR_ABS="$(python3 -c 'import os,sys; print(os.path.realpath(sys.argv[1]))' "$OUT_DIR")"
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
        python3 - "$PERF_HOTSPOTS" "$TOP20_SYMS_FILE" <<'PY'
import re, sys

hotspots_path, out_path = sys.argv[1], sys.argv[2]
event_re = re.compile(r"^#\s*Samples:\s*\d+\S*\s+of event\s+'([^']+)'")
row_re = re.compile(r"^\s*([0-9]+\.[0-9]+)%\s+(\S+)\s+(\S+)\s+\[([^\]]+)\]\s+(.+?)\s*$")

cur_ev = None
by_ev = {"instructions": [], "cycles": []}
try:
    text = open(hotspots_path, "r", errors="replace").read()
except OSError:
    text = ""

for line in text.splitlines():
    m = event_re.match(line)
    if m:
        ev = m.group(1)
        if "instruction" in ev:
            cur_ev = "instructions"
        elif "cycle" in ev:
            cur_ev = "cycles"
        else:
            cur_ev = None
        continue
    if cur_ev is None:
        continue
    rm = row_re.match(line)
    if rm:
        pct = float(rm.group(1))
        dso = rm.group(3)
        dom = rm.group(4)
        sym = rm.group(5).strip()
        if dom == "k" or dso == "[unknown]" or re.match(r"^(?:0x)?[0-9a-fA-F]{8,}$", sym):
            continue
        by_ev[cur_ev].append((pct, dso, sym))

seen = set()
ordered = []
for ev in ("instructions", "cycles"):
    for pct, dso, sym in sorted(by_ev[ev], key=lambda x: -x[0]):
        if sym not in seen:
            seen.add(sym)
            ordered.append(sym)
        if len(ordered) >= 20:
            break
    if len(ordered) >= 20:
        break

with open(out_path, "w") as f:
    for s in ordered:
        f.write(s + "\n")
PY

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

python3 - \
    "$OUT_DIR" "$WORK_DIR" "$SUMMARY_JSON" "$REPORT_MD" \
    "$ZEDC" "$ZEDC_VERSION" "$TARGET_ZED" "$CPU_MODEL" "$KERNEL_REL" \
    "$TIMESTAMP_UTC" "$CORE_PINNED" "$PIN_CORE" "$PERF_FREQ" \
    "$PERF_STAT_EVENTS" "$OBJ_IDENTICAL" "$PASS2_STATUS" "$PASS3_STATUS" "$PASS4_STATUS" \
    "$ENABLE_VALGRIND" "$ENABLE_DEBUG_MODE" \
<<'PY'
import json
import os
import re
import sys

(
    out_dir, work_dir, summary_json, report_md,
    zedc, zedc_version, target_zed, cpu_model, kernel_rel,
    timestamp_utc, core_pinned, pin_core, perf_freq,
    perf_stat_events, obj_identical, pass2_status, pass3_status, pass4_status,
    enable_valgrind, enable_debug_mode
) = sys.argv[1:21]

core_pinned = core_pinned == "1"
pin_core = int(pin_core)
perf_freq = int(perf_freq)
obj_identical = obj_identical == "true"
enable_valgrind = enable_valgrind == "1"
enable_debug_mode = enable_debug_mode == "1"


def read_kv(path):
    res = {}
    if not os.path.isfile(path):
        return res
    with open(path, "r", errors="replace") as f:
        for line in f:
            line = line.rstrip("\n")
            if "=" in line:
                k, v = line.split("=", 1)
                res[k.strip()] = v.strip()
    return res


def parse_perf_csv(path):
    metrics = {}
    if not path or not os.path.isfile(path):
        return metrics
    with open(path, "r", errors="replace") as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith("#"):
                continue
            parts = line.split(",")
            if len(parts) < 3:
                continue
            val_s = parts[0].strip()
            ev_raw = parts[2].strip()
            # Normalize event key (strip :u/:k suffix and cpu_core/.../ wrapper if hybrid)
            ev = ev_raw
            m_hyb = re.match(r"^[^/]+/([^/]+)/", ev)
            if m_hyb:
                ev = m_hyb.group(1)
            ev = ev.split(":")[0]
            try:
                val = int(val_s)
            except ValueError:
                try:
                    val = float(val_s)
                except ValueError:
                    val = None
            pct_running = None
            if len(parts) >= 5 and parts[4].strip():
                try:
                    pct_running = float(parts[4].strip())
                except ValueError:
                    pct_running = None
            if val is not None:
                metrics[ev] = {"count": val, "pct_running": pct_running, "raw_event": ev_raw}
    return metrics


def load_run_record(tag):
    meta = read_kv(os.path.join(work_dir, f"{tag}.meta"))
    if not meta:
        return None
    wall_ns = int(meta.get("wall_ns", "0") or "0")
    perf = parse_perf_csv(meta.get("perf_csv", ""))

    def ev_cnt(name):
        entry = perf.get(name)
        return entry["count"] if entry else None

    insns = ev_cnt("instructions")
    cycles = ev_cnt("cycles")
    ipc = round(insns / cycles, 3) if (insns is not None and cycles and cycles > 0) else None
    return {
        "tag": tag,
        "exit_code": int(meta.get("exit_code", "-1")),
        "wall_ms": round(wall_ns / 1_000_000.0, 3),
        "wall_ns": wall_ns,
        "obj_bytes": int(meta.get("obj_bytes", "0") or "0"),
        "obj_sha256": meta.get("obj_sha256", ""),
        "instructions": insns,
        "cycles": cycles,
        "ipc": ipc,
        "cache_misses": ev_cnt("cache-misses"),
        "branch_misses": ev_cnt("branch-misses"),
        "l1_icache_load_misses": ev_cnt("L1-icache-load-misses"),
        "perf_raw": perf,
    }


def parse_perf_hotspots(path):
    event_re = re.compile(r"^#\s*Samples:\s*(\d+\S*)\s+of event\s+'([^']+)'")
    count_re = re.compile(r"^#\s*Event count \(approx\.\):\s*(\d+)")
    row_re = re.compile(r"^\s*([0-9]+\.[0-9]+)%\s+(\S+)\s+(\S+)\s+\[([^\]]+)\]\s+(.+?)\s*$")

    cur_ev = None
    event_meta = {}
    entries = {"instructions": [], "cycles": []}

    if not os.path.isfile(path):
        return event_meta, [], []

    with open(path, "r", errors="replace") as f:
        for line in f:
            em = event_re.match(line)
            if em:
                samples_s, ev_name = em.group(1), em.group(2)
                if "instruction" in ev_name:
                    cur_ev = "instructions"
                elif "cycle" in ev_name:
                    cur_ev = "cycles"
                else:
                    cur_ev = None
                if cur_ev:
                    event_meta[cur_ev] = {"event": ev_name, "samples": samples_s, "approx_count": None}
                continue
            cm = count_re.match(line)
            if cm and cur_ev and cur_ev in event_meta:
                event_meta[cur_ev]["approx_count"] = int(cm.group(1))
                continue
            if cur_ev is None:
                continue
            rm = row_re.match(line)
            if rm:
                entries[cur_ev].append({
                    "pct": float(rm.group(1)),
                    "command": rm.group(2),
                    "dso": rm.group(3),
                    "domain": rm.group(4),
                    "symbol": rm.group(5).strip(),
                })

    insns_map = {(e["dso"], e["symbol"]): e["pct"] for e in entries["instructions"]}
    cycles_map = {(e["dso"], e["symbol"]): e["pct"] for e in entries["cycles"]}

    top25_insns = []
    for idx, e in enumerate(sorted(entries["instructions"], key=lambda x: -x["pct"])[:25], 1):
        top25_insns.append({
            "rank": idx,
            "symbol": e["symbol"],
            "dso": e["dso"],
            "domain": e["domain"],
            "pct_instructions": e["pct"],
            "pct_cycles": cycles_map.get((e["dso"], e["symbol"])),
        })

    top25_cycles = []
    for idx, e in enumerate(sorted(entries["cycles"], key=lambda x: -x["pct"])[:25], 1):
        top25_cycles.append({
            "rank": idx,
            "symbol": e["symbol"],
            "dso": e["dso"],
            "domain": e["domain"],
            "pct_cycles": e["pct"],
            "pct_instructions": insns_map.get((e["dso"], e["symbol"])),
        })

    return event_meta, top25_insns, top25_cycles


def parse_callgrind_annotate(path):
    res = {"total_ir": None, "top_functions": []}
    if not os.path.isfile(path):
        return res
    total_re = re.compile(r"^\s*([0-9,]+)\s+\(100\.0+%?\)\s+PROGRAM TOTALS")
    fn_re = re.compile(r"^\s*([0-9,]+)\s+\(\s*([0-9.]+)%\)\s+(.+?)\s*$")
    in_table = False
    with open(path, "r", errors="replace") as f:
        for line in f:
            tm = total_re.match(line)
            if tm:
                res["total_ir"] = int(tm.group(1).replace(",", ""))
                in_table = True
                continue
            if not in_table:
                continue
            if line.startswith("-- Auto-annotated") or line.startswith("------"):
                if res["top_functions"]:
                    break
                continue
            fm = fn_re.match(line)
            if fm:
                ir = int(fm.group(1).replace(",", ""))
                pct = float(fm.group(2))
                fn = fm.group(3).strip()
                if fn != "PROGRAM TOTALS":
                    res["top_functions"].append({"ir": ir, "pct": pct, "function": fn})
                    if len(res["top_functions"]) >= 25:
                        break
    return res


def parse_massif(massif_out_path, massif_txt_path):
    res = {
        "peak_snapshot": None,
        "peak_heap_bytes": None,
        "peak_heap_extra_bytes": None,
        "peak_stacks_bytes": None,
        "peak_total_bytes": None,
        "top_peak_allocators": [],
    }
    if os.path.isfile(massif_out_path):
        snaps = []
        cur = {}
        with open(massif_out_path, "r", errors="replace") as f:
            for line in f:
                line = line.strip()
                if line.startswith("snapshot="):
                    if cur:
                        snaps.append(cur)
                    cur = {"snapshot": int(line.split("=", 1)[1])}
                elif "=" in line and cur:
                    k, v = line.split("=", 1)
                    if k in ("mem_heap_B", "mem_heap_extra_B", "mem_stacks_B"):
                        try:
                            cur[k] = int(v)
                        except ValueError:
                            pass
                    elif k == "heap_tree":
                        cur[k] = v
            if cur:
                snaps.append(cur)
        best = None
        for s in snaps:
            tot = s.get("mem_heap_B", 0) + s.get("mem_heap_extra_B", 0) + s.get("mem_stacks_B", 0)
            s["total"] = tot
            if best is None or tot > best["total"]:
                best = s
        if best:
            res["peak_snapshot"] = best.get("snapshot")
            res["peak_heap_bytes"] = best.get("mem_heap_B", 0)
            res["peak_heap_extra_bytes"] = best.get("mem_heap_extra_B", 0)
            res["peak_stacks_bytes"] = best.get("mem_stacks_B", 0)
            res["peak_total_bytes"] = best["total"]

    if os.path.isfile(massif_txt_path):
        # Extract top-level allocation callers from the exact peak snapshot tree
        alloc_re = re.compile(r"^->([0-9.]+)%\s+\(([0-9,]+)B\)\s+(.+?)\s*$")
        sub_alloc_re = re.compile(r"^\| ->([0-9.]+)%\s+\(([0-9,]+)B\)\s+(.+?)\s*$")
        with open(massif_txt_path, "r", errors="replace") as f:
            lines = f.readlines()
        peak_snap = res.get("peak_snapshot")
        peak_idx = -1
        if peak_snap is not None:
            snap_re = re.compile(rf"^\s*{peak_snap}\s+[0-9,]+\s+[0-9,]+")
            for i, line in enumerate(lines):
                if snap_re.match(line) and i + 1 < len(lines) and "heap allocation functions" in lines[i + 1]:
                    peak_idx = i + 1
                    break
        if peak_idx >= 0:
            scan = []
            for line in lines[peak_idx + 1:]:
                if line.startswith("-------"):
                    break
                scan.append(line)
        else:
            scan = lines
        seen_alloc = set()
        for line in scan:
            am = alloc_re.match(line) or sub_alloc_re.match(line)
            if am:
                pct = float(am.group(1))
                b = int(am.group(2).replace(",", ""))
                site = am.group(3).strip()
                if "below ms_print's threshold" in site or "below massif's threshold" in site:
                    continue
                key = (pct, b, site)
                if key not in seen_alloc:
                    seen_alloc.add(key)
                    res["top_peak_allocators"].append({"pct": pct, "bytes": b, "site": site})
                    if len(res["top_peak_allocators"]) >= 15:
                        break
    return res


def safe_ratio(num, den):
    if num is None or den is None or den == 0:
        return None
    return round(num / den, 3)


def fmt_int(v):
    return f"{v:,}" if isinstance(v, int) else "n/a"


def fmt_float(v, suffix=""):
    return f"{v:.3f}{suffix}" if isinstance(v, (int, float)) else "n/a"


def fmt_pct(v):
    return f"{v:.2f}%" if isinstance(v, (int, float)) else "n/a"


cold = load_run_record("cold")
warm_pop = load_run_record("warm_populate")
warm = load_run_record("warm")

speedup_wall_x = safe_ratio(cold["wall_ns"] if cold else None, warm["wall_ns"] if warm else None)
speedup_insns_x = safe_ratio(cold["instructions"] if cold else None, warm["instructions"] if warm else None)
speedup_cycles_x = safe_ratio(cold["cycles"] if cold else None, warm["cycles"] if warm else None)

hotspots_path = os.path.join(out_dir, "perf_hotspots.txt")
event_meta, top25_insns, top25_cycles = parse_perf_hotspots(hotspots_path)

top20_syms = []
top20_path = os.path.join(work_dir, "top20_syms.txt")
if os.path.isfile(top20_path):
    with open(top20_path, "r", errors="replace") as f:
        top20_syms = [l.strip() for l in f if l.strip()]

pass3_data = {"enabled": enable_valgrind, "status": pass3_status}
if enable_valgrind:
    vg_meta = read_kv(os.path.join(work_dir, "valgrind.meta"))
    pass3_data.update({
        "callgrind_wall_ms": round(int(vg_meta.get("callgrind_wall_ns", "0") or "0") / 1_000_000.0, 3),
        "massif_wall_ms": round(int(vg_meta.get("massif_wall_ns", "0") or "0") / 1_000_000.0, 3),
        "callgrind": parse_callgrind_annotate(os.path.join(out_dir, "callgrind_annotate.txt")),
        "massif": parse_massif(os.path.join(out_dir, "massif.out"), os.path.join(out_dir, "massif_report.txt")),
        "files": {
            "callgrind_out": os.path.join(out_dir, "callgrind.out"),
            "callgrind_annotate": os.path.join(out_dir, "callgrind_annotate.txt"),
            "massif_out": os.path.join(out_dir, "massif.out"),
            "massif_report": os.path.join(out_dir, "massif_report.txt"),
        },
    })

pass4_data = {"enabled": enable_debug_mode, "status": pass4_status, "tiers": {}}
if enable_debug_mode:
    t_o3 = load_run_record("tier_o3")
    t_o1 = load_run_record("tier_o1")
    t_o0 = load_run_record("tier_o0")
    pass4_data["tiers"] = {"O3": t_o3, "O1": t_o1, "O0": t_o0}
    pass4_data["ratios_vs_o3"] = {
        "O1_speedup_wall_x": safe_ratio(t_o3["wall_ns"] if t_o3 else None, t_o1["wall_ns"] if t_o1 else None),
        "O0_speedup_wall_x": safe_ratio(t_o3["wall_ns"] if t_o3 else None, t_o0["wall_ns"] if t_o0 else None),
        "O1_speedup_insns_x": safe_ratio(t_o3["instructions"] if t_o3 else None, t_o1["instructions"] if t_o1 else None),
        "O0_speedup_insns_x": safe_ratio(t_o3["instructions"] if t_o3 else None, t_o0["instructions"] if t_o0 else None),
    }

summary = {
    "schema_version": 1,
    "tool": "profile_selfhost_compile.sh",
    "timestamp_utc": timestamp_utc,
    "host": {
        "cpu_model": cpu_model,
        "kernel": kernel_rel,
        "core_pinned": core_pinned,
        "pin_core": pin_core,
        "perf_stat_events": perf_stat_events.split(",") if perf_stat_events else [],
        "perf_freq_hz": perf_freq,
    },
    "target": {
        "zedc": zedc,
        "zedc_version": zedc_version,
        "target_zed": target_zed,
        "out_dir": out_dir,
    },
    "pass1_cache_perf": {
        "cold": cold,
        "warm_populate": warm_pop,
        "warm": warm,
        "obj_identical": obj_identical,
        "speedup_wall_x": speedup_wall_x,
        "speedup_insns_x": speedup_insns_x,
        "speedup_cycles_x": speedup_cycles_x,
    },
    "pass2_perf_hotspots": {
        "status": pass2_status,
        "event_meta": event_meta,
        "top25_by_instructions": top25_insns,
        "top25_by_cycles": top25_cycles,
        "top20_annotated_symbols": top20_syms,
        "files": {
            "perf_data": os.path.join(out_dir, "perf.data"),
            "perf_hotspots": os.path.join(out_dir, "perf_hotspots.txt"),
            "perf_top20_annotate": os.path.join(out_dir, "perf_top20_annotate.txt"),
        },
    },
    "pass3_valgrind": pass3_data,
    "pass4_debug_mode": pass4_data,
}

with open(summary_json, "w") as f:
    json.dump(summary, f, indent=2)
    f.write("\n")

# Build Markdown report
md = []
md.append("# Top-Down Self-Compilation Profile Report")
md.append("")
md.append(f"- **Timestamp (UTC):** `{timestamp_utc}`")
md.append(f"- **Compiler (`ZEDC`):** `{zedc}` (`{zedc_version}`)")
md.append(f"- **Target (`TARGET_ZED`):** `{target_zed}`")
md.append(f"- **Host CPU:** `{cpu_model}` (Linux `{kernel_rel}`, Core-0 pinned: `{core_pinned}` core `{pin_core}`)")
md.append(f"- **Output Directory:** `{out_dir}`")
md.append("")

md.append("## Pass 1: Cold (`ZED_NO_CACHE=1`) vs Warm Incremental Cache + PMU")
md.append("")
md.append("| Mode | Wall (ms) | Instructions | Cycles | IPC | Cache Misses | Branch Misses | L1-icache Misses | `.o` Bytes |")
md.append("|---|---:|---:|---:|---:|---:|---:|---:|---:|")
for label, rec in (("Cold (`ZED_NO_CACHE=1`)", cold), ("Warm Populate", warm_pop), ("Warm Cache Hit", warm)):
    if not rec:
        continue
    md.append(
        f"| {label} | {fmt_float(rec['wall_ms'])} | {fmt_int(rec['instructions'])} | "
        f"{fmt_int(rec['cycles'])} | {fmt_float(rec['ipc'])} | {fmt_int(rec['cache_misses'])} | "
        f"{fmt_int(rec['branch_misses'])} | {fmt_int(rec['l1_icache_load_misses'])} | {fmt_int(rec['obj_bytes'])} |"
    )
md.append("")
md.append(f"- **Byte-Exact Object Parity (Cold vs Warm):** `{'PASS' if obj_identical else 'DIFF'}`")
md.append(f"- **Warm Cache Speedup:** Wall `{fmt_float(speedup_wall_x, 'x')}` | Instructions `{fmt_float(speedup_insns_x, 'x')}` | Cycles `{fmt_float(speedup_cycles_x, 'x')}`")
md.append("")

md.append("## Pass 2: Top-25 Hotspots (`perf record -e instructions:u,cycles:u -F " + str(perf_freq) + " -g --call-graph dwarf`)")
md.append("")
md.append(f"- **Status:** `{pass2_status}` (cutoff `>= 0.5%` per `perf report --stdio --no-children --percent-limit 0.5`)")
if event_meta:
    for k, v in event_meta.items():
        md.append(f"- **Event `{v['event']}`:** `{v['samples']}` samples (approx count `{fmt_int(v['approx_count'])}`)")
md.append("")

md.append("### Top-25 Functions Ranked by `% instructions`")
md.append("")
if top25_insns:
    md.append("| Rank | `% instructions` | `% cycles` | DSO | Symbol |")
    md.append("|---:|---:|---:|---|---|")
    for r in top25_insns:
        md.append(f"| {r['rank']} | {fmt_pct(r['pct_instructions'])} | {fmt_pct(r['pct_cycles'])} | `{r['dso']}` | `{r['symbol']}` |")
else:
    md.append("_No functions above 0.5% threshold recorded for `instructions:u`._")
md.append("")

md.append("### Top-25 Functions Ranked by `% cycles`")
md.append("")
if top25_cycles:
    md.append("| Rank | `% cycles` | `% instructions` | DSO | Symbol |")
    md.append("|---:|---:|---:|---|---|")
    for r in top25_cycles:
        md.append(f"| {r['rank']} | {fmt_pct(r['pct_cycles'])} | {fmt_pct(r['pct_instructions'])} | `{r['dso']}` | `{r['symbol']}` |")
else:
    md.append("_No functions above 0.5% threshold recorded for `cycles:u`._")
md.append("")

if enable_valgrind:
    md.append("## Pass 3: Valgrind Callgrind + Massif Allocation Hotspots")
    md.append("")
    md.append(f"- **Status:** `{pass3_status}`")
    cg = pass3_data.get("callgrind", {})
    ms = pass3_data.get("massif", {})
    md.append(f"- **Callgrind Total Ir:** `{fmt_int(cg.get('total_ir'))}` (wall `{fmt_float(pass3_data.get('callgrind_wall_ms'), ' ms')}`)")
    md.append(
        f"- **Massif Peak Memory:** Total `{fmt_int(ms.get('peak_total_bytes'))} B` "
        f"(Heap `{fmt_int(ms.get('peak_heap_bytes'))} B`, Extra `{fmt_int(ms.get('peak_heap_extra_bytes'))} B`, "
        f"Stack `{fmt_int(ms.get('peak_stacks_bytes'))} B`, snapshot `#{ms.get('peak_snapshot')}`)"
    )
    md.append("")
    if cg.get("top_functions"):
        md.append("### Callgrind Top Functions (Ir)")
        md.append("")
        md.append("| Rank | `% Ir` | Ir Count | Function |")
        md.append("|---:|---:|---:|---|")
        for idx, fn in enumerate(cg["top_functions"][:15], 1):
            md.append(f"| {idx} | {fmt_pct(fn['pct'])} | {fmt_int(fn['ir'])} | `{fn['function']}` |")
        md.append("")
    if ms.get("top_peak_allocators"):
        md.append("### Massif Peak Heap Allocation Callers")
        md.append("")
        md.append("| `% Peak` | Bytes | Allocation Site |")
        md.append("|---:|---:|---|")
        for al in ms["top_peak_allocators"][:15]:
            md.append(f"| {fmt_pct(al['pct'])} | {fmt_int(al['bytes'])} | `{al['site']}` |")
        md.append("")

if enable_debug_mode:
    md.append("## Pass 4: Optimization Tiers (`-O3` vs `-O1` vs `-O0`)")
    md.append("")
    md.append(f"- **Status:** `{pass4_status}`")
    md.append("")
    md.append("| Tier | `ZED_OPT_LEVEL` | Wall (ms) | Instructions | Cycles | IPC | Cache Misses | Branch Misses | L1-icache Misses | `.o` Bytes |")
    md.append("|---|---|---:|---:|---:|---:|---:|---:|---:|---:|")
    for label, lvl, key in (("-O3 (default)", "3", "O3"), ("-O1 (dev-fast)", "1", "O1"), ("-O0 (unopt)", "0", "O0")):
        rec = pass4_data["tiers"].get(key)
        if not rec:
            continue
        md.append(
            f"| {label} | `{lvl}` | {fmt_float(rec['wall_ms'])} | {fmt_int(rec['instructions'])} | "
            f"{fmt_int(rec['cycles'])} | {fmt_float(rec['ipc'])} | {fmt_int(rec['cache_misses'])} | "
            f"{fmt_int(rec['branch_misses'])} | {fmt_int(rec['l1_icache_load_misses'])} | {fmt_int(rec['obj_bytes'])} |"
        )
    ratios = pass4_data.get("ratios_vs_o3", {})
    md.append("")
    md.append(
        f"- **Tier Speedups vs `-O3`:** "
        f"`-O1` wall `{fmt_float(ratios.get('O1_speedup_wall_x'), 'x')}` / insns `{fmt_float(ratios.get('O1_speedup_insns_x'), 'x')}` | "
        f"`-O0` wall `{fmt_float(ratios.get('O0_speedup_wall_x'), 'x')}` / insns `{fmt_float(ratios.get('O0_speedup_insns_x'), 'x')}`"
    )
    md.append("")

md.append("## Artifacts")
md.append("")
md.append(f"- JSON summary: `{summary_json}`")
md.append(f"- Markdown report: `{report_md}`")
md.append(f"- Perf data: `{os.path.join(out_dir, 'perf.data')}`")
md.append(f"- Perf hotspots: `{os.path.join(out_dir, 'perf_hotspots.txt')}`")
md.append(f"- Perf top-20 annotate: `{os.path.join(out_dir, 'perf_top20_annotate.txt')}`")
if enable_valgrind:
    md.append(f"- Valgrind callgrind: `{os.path.join(out_dir, 'callgrind.out')}` -> `{os.path.join(out_dir, 'callgrind_annotate.txt')}`")
    md.append(f"- Valgrind massif: `{os.path.join(out_dir, 'massif.out')}` -> `{os.path.join(out_dir, 'massif_report.txt')}`")
md.append("")

with open(report_md, "w") as f:
    f.write("\n".join(md))

print(f"[profile_selfhost_compile] Wrote {summary_json} and {report_md}", file=sys.stderr)
PY
