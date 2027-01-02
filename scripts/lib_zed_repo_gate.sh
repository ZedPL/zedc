#!/usr/bin/env bash
# Shared pure-Zed CI & repository gate launcher (Zero-Python).
# Resolves a prebuilt `zed_repo_gate` binary or builds/runs
# `zed/selfhost/tooling/zed_repo_gate.zed` directly via `zedc` + pure-RT.
set -euo pipefail

_zed_gate_repo_root() {
  if [ -n "${REPO_ROOT:-}" ] && [ -d "${REPO_ROOT}/zed/selfhost/tooling" ]; then
    (cd "$REPO_ROOT" && pwd -P)
  else
    cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P
  fi
}

_zed_gate_find_compiler() {
  local cand
  for cand in "${ZED_COMPILER:-}" "${ZEDC:-}" "${ZEDC_BIN:-}" "$(command -v zedc 2>/dev/null || true)"; do
    if [ -n "$cand" ] && [ -x "$cand" ]; then
      printf '%s\n' "$cand"
      return 0
    fi
  done
  return 1
}

_zed_gate_build_cached() {
  local src_zed="$1"
  local bin_name="$2"
  local repo_root comp cache_dir out_bin obj_file ld_bin rt_a start_o sib_rt
  repo_root="$(_zed_gate_repo_root)"
  cache_dir="${ZED_REPO_GATE_CACHE:-${TMPDIR:-/tmp}/zed_repo_gate_cache}/${repo_root#/}"
  out_bin="${cache_dir}/${bin_name}"

  if [ -x "$out_bin" ]; then
    # Either gate can import helpers across the source tree. Directory mtimes
    # also detect deletions and renames. Ignore generated compiler caches.
    local changed
    if changed="$(find "$repo_root/zed" -type d -name build -prune -o \
        \( -type d -o -name '*.zed' -o -name zed.manifest \) -newer "$out_bin" -print -quit)" && [ -z "$changed" ]; then
      printf '%s\n' "$out_bin"
      return 0
    fi
  fi

  comp="$(_zed_gate_find_compiler)" || return 1
  rt_a="${ZED_RT_PURE_ARCHIVE:-${STAGE_PURE_RT_ARCHIVE:-}}"
  start_o="${ZED_START_OBJ:-${STAGE_PURE_START_OBJ:-}}"
  if [ -z "$rt_a" ] || [ -z "$start_o" ]; then
    sib_rt="$(cd "$(dirname "$comp")/.." 2>/dev/null && pwd)/lib/zed/rt"
    if [ -s "${sib_rt}/libzed_rt_pure.a" ] && [ -s "${sib_rt}/zed_start.o" ]; then
      rt_a="${sib_rt}/libzed_rt_pure.a"
      start_o="${sib_rt}/zed_start.o"
    fi
  fi
  ld_bin="${ZED_LD:-$(command -v ld.lld 2>/dev/null || command -v ld 2>/dev/null || true)}"
  if [ -n "$rt_a" ] && [ -s "$rt_a" ] && [ -n "$start_o" ] && [ -s "$start_o" ] && [ -n "$ld_bin" ]; then
    mkdir -p "$cache_dir"
    obj_file="${cache_dir}/${bin_name}.$$.o"
    local tmp_bin="${cache_dir}/${bin_name}.$$.tmp"
    local -a wrap_flags=()
    if command -v nm >/dev/null 2>&1 && nm -g --defined-only "$rt_a" 2>/dev/null \
      | awk '$3 == "__wrap___rt_sys_mmap" { found = 1 } END { exit !found }'; then
      wrap_flags=(--wrap=__rt_sys_mmap --wrap=__rt_sys_munmap)
    fi
    if (cd "$repo_root" && "$comp" emit-obj "$src_zed" "$obj_file" >/dev/null); then
      if "$ld_bin" -static -nostdlib --build-id=none -e _start ${wrap_flags[@]+"${wrap_flags[@]}"} \
        "$start_o" "$obj_file" --start-group "$rt_a" --end-group -o "$tmp_bin" 2>/dev/null; then
        chmod 0755 "$tmp_bin"
        mv -f "$tmp_bin" "$out_bin"
        rm -f "$obj_file"
        printf '%s\n' "$out_bin"
        return 0
      fi
    fi
    rm -f "$obj_file" "$tmp_bin"
  fi
  return 1
}

_zed_gate_emit_cross_rt_verified_only() {
  local repo_root="$1"
  local comp="$2"
  shift 2
  local target_id="" out_dir="" emit_stubs="false"
  while [ $# -gt 0 ]; do
    case "$1" in
      --) shift ;;
      --target) target_id="$2"; shift 2 ;;
      --out-dir) out_dir="$2"; shift 2 ;;
      --emit-sys-stubs) emit_stubs="true"; shift ;;
      *) shift ;;
    esac
  done
  [ -n "$target_id" ] && [ -n "$out_dir" ] || return 1
  command -v node >/dev/null 2>&1 || return 1
  local tmp_zed
  tmp_zed="$(mktemp "${repo_root}/zed/selfhost/tooling/py_migrated/tests_s4/.emit_vo_XXXXXX.zed")"
  cat > "$tmp_zed" <<EOF
import tooling.py_migrated.tests_s4.cross_rt_macho_coff.{CrossTargetBundle, emit_target_bundle_bytes};

local hex_nib(n: int) -> Utf8String = match n {
    0 -> "0", 1 -> "1", 2 -> "2", 3 -> "3", 4 -> "4", 5 -> "5", 6 -> "6", 7 -> "7",
    8 -> "8", 9 -> "9", 10 -> "a", 11 -> "b", 12 -> "c", 13 -> "d", 14 -> "e", _ -> "f",
};

local to_hex(xs: [int]) -> Utf8String = loop i {
    initial .acc = "";
    while i < xs.len;
    b = bitAnd(xs[i] else #outOfBounds -> @sentinel 0, 255);
    .acc' = .acc ++ hex_nib(shr(b, 4)) ++ hex_nib(bitAnd(b, 15));
}.acc;

main(m: MainArgs) -> int {
    out = match emit_target_bundle_bytes("${target_id}", ${emit_stubs}) {
        #unsupportedTarget(m_err) -> "ERR:" ++ m_err,
        b -> {
            st_part = loop i {
                initial .acc = "";
                while i < b.stubs.len;
                st = b.stubs[i];
                bs = loop j {
                    initial .bs: [int] = [];
                    while j < st.content.byte_len;
                    .bs' = .bs.push(st.content.byte_at(j) else #outOfBounds -> @sentinel 0);
                }.bs;
                .acc' = .acc ++ "|" ++ st.file_name ++ "=" ++ to_hex(bs);
            }.acc;
            "OK:" ++ to_hex(b.start_obj) ++ ":" ++ to_hex(b.prims_obj) ++ ":" ++ to_hex(b.tramp_obj) ++ st_part
        },
    };
    m.stdout <- out ++ "\n";
    0
}
EOF
  local raw="" rc=0
  raw="$(cd "$repo_root" && "$comp" run --verified-only "$tmp_zed" 2>&1)" || rc=$?
  rm -f "$tmp_zed"
  [ "$rc" -eq 0 ] || return 1
  mkdir -p "$out_dir"
  node - "$out_dir" "$raw" <<'NODE'
const fs = require("node:fs");
const path = require("node:path");
const [outDir, raw] = process.argv.slice(2);
const m = raw.match(/OK:([0-9a-f]+):([0-9a-f]+):([0-9a-f]+)([^\r\n"]*)/);
if (!m) { console.error("emit_cross_rt verified-only bad output:", raw.slice(0, 300)); process.exit(1); }
fs.writeFileSync(path.join(outDir, "zed_start.o"), Buffer.from(m[1], "hex"));
fs.writeFileSync(path.join(outDir, "z20a_prims.o"), Buffer.from(m[2], "hex"));
fs.writeFileSync(path.join(outDir, "z20a_bi_trampolines.o"), Buffer.from(m[3], "hex"));
if (m[4]) {
  for (const part of m[4].split("|").filter(Boolean)) {
    const eq = part.indexOf("=");
    if (eq > 0) {
      fs.writeFileSync(path.join(outDir, part.slice(0, eq)), Buffer.from(part.slice(eq + 1), "hex"));
    }
  }
}
NODE
}

zed_repo_gate_exec() {
  local repo_root gate_bin comp
  repo_root="$(_zed_gate_repo_root)"
  if [ -n "${ZED_REPO_GATE_BIN:-}" ] && [ -x "${ZED_REPO_GATE_BIN}" ]; then
    "${ZED_REPO_GATE_BIN}" "$@"
    return $?
  fi
  if command -v zed_repo_gate >/dev/null 2>&1; then
    zed_repo_gate "$@"
    return $?
  fi
  if gate_bin="$(_zed_gate_build_cached "${repo_root}/zed/selfhost/tooling/zed_repo_gate.zed" "zed_repo_gate")"; then
    comp="$(_zed_gate_find_compiler || true)"
    if [ -n "$comp" ]; then
      ZED_COMPILER="${ZED_COMPILER:-$comp}" ZEDC="${ZEDC:-$comp}" "$gate_bin" "$@"
    else
      "$gate_bin" "$@"
    fi
    return $?
  fi
  if comp="$(_zed_gate_find_compiler)"; then
    if [ "${1:-}" = "run" ] && [ "${2:-}" = "emit-cross-rt" ]; then
      shift 2
      if _zed_gate_emit_cross_rt_verified_only "$repo_root" "$comp" "$@"; then
        return 0
      fi
      set -- run emit-cross-rt "$@"
    fi
    (cd "$repo_root" && ZED_COMPILER="${ZED_COMPILER:-$comp}" ZEDC="${ZEDC:-$comp}" "$comp" run "zed/selfhost/tooling/zed_repo_gate.zed" -- "$@")
    return $?
  fi
  echo "ERROR: zed_repo_gate unavailable (set ZED_REPO_GATE_BIN, put zed_repo_gate on PATH, or provide ZED_COMPILER/zedc)" >&2
  return 2
}

zed_check_zero_python_exec() {
  local repo_root zp_bin comp
  repo_root="$(_zed_gate_repo_root)"
  if [ -n "${ZED_ZERO_PYTHON_BIN:-}" ] && [ -x "${ZED_ZERO_PYTHON_BIN}" ]; then
    "${ZED_ZERO_PYTHON_BIN}" "$@"
    return $?
  fi
  if command -v check_zero_python >/dev/null 2>&1; then
    check_zero_python "$@"
    return $?
  fi
  if zp_bin="$(_zed_gate_build_cached "${repo_root}/zed/selfhost/tooling/check_zero_python.zed" "check_zero_python")"; then
    "$zp_bin" "$@"
    return $?
  fi
  if comp="$(_zed_gate_find_compiler)"; then
    (cd "$repo_root" && "$comp" run "zed/selfhost/tooling/check_zero_python.zed" -- "$@")
    return $?
  fi
  zed_repo_gate_exec check-zero-python "$@"
}

if [ "${BASH_SOURCE[0]}" = "$0" ]; then
  if [ "${1:-}" = "--zero-python" ]; then
    shift
    zed_check_zero_python_exec "$@"
  else
    zed_repo_gate_exec "$@"
  fi
fi
