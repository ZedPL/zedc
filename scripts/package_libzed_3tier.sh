#!/bin/sh
# scripts/package_libzed_3tier.sh
# Pure POSIX sh helper for staging, monotonic mtime stamping, and verifying
# the 3-tier libzed distribution layout (both full-3tier and zero-source modes):
#   <prefix>/{lib,lib64}/libzed/
#     src/                       (Tier 1: pure-Zed .zed sources,     mtime T0; omitted in zero-source)
#     zir/                       (Tier 2: pre-compiled .zir IR,      mtime T1)
#     libzed.{so,dylib,dll,wasm} (Tier 3: compiled shared lib/wasm,  mtime T2)
#     .zed_meta                  (libzed.meta/v1 manifest+checker,   mtime T2)
#
# Invariant (full-3tier):
#   max_mtime(src/) < min_mtime(zir/) <= max_mtime(zir/) < mtime(libzed.*)
#   and max_mtime(zir/) < mtime(.zed_meta)
# Invariant (zero-source):
#   src/ MUST NOT exist; max_mtime(zir/) < mtime(libzed.*) and max_mtime(zir/) < mtime(.zed_meta)
# Security:
#   NEVER stages or accepts bin/lib, bin/lib64, '..' path traversal, symlinks, or legacy branding.
set -eu

DEFAULT_SOURCE_DATE_EPOCH="${SOURCE_DATE_EPOCH:-1767225600}"
DEFAULT_STEP=60
SCHEMA_VERSION="libzed.meta/v1"
ABI_VERSION="zabi-v1"
LEGACY_BRAND="zed""lang"

die() {
  printf 'ERROR: %s\n' "$*" >&2
  exit 1
}

usage() {
  cat <<'EOF'
Usage:
  package_libzed_3tier.sh stage --stage-root <dir> [--src-dir <dir>] [--doc-src-dir <dir>]
      --zir-dir <dir> --lib-file <file>
      [--lib-subdir lib|lib64] [--meta-file <file>] [--mode full-3tier|zero-source] [--zero-source]
      [--version <ver>] [--target <triple>]
      [--source-date-epoch <epoch> | --base-epoch <epoch>] [--step <seconds>]

  package_libzed_3tier.sh stamp --libzed-dir <dir> [--mode full-3tier|zero-source] [--zero-source]
      [--source-date-epoch <epoch> | --base-epoch <epoch>] [--step <seconds>]

  package_libzed_3tier.sh verify --libzed-dir <dir> [--stage-root <dir>]
      [--mode full-3tier|zero-source] [--zero-source] [--require-embedded-meta]
      [--max-epoch <epoch>]

  package_libzed_3tier.sh --self-test

Epoch modes:
  Default / --source-date-epoch <SDE> (defaults to \${SOURCE_DATE_EPOCH:-1767225600}):
    T2 = SDE, T1 = SDE - step (default 60), T0 = SDE - 2*step (default 120)
    Guarantees T0 < T1 < T2 <= SOURCE_DATE_EPOCH (Arch makepkg clamping-safe).
  Explicit --base-epoch <BASE>:
    T0 = BASE, T1 = BASE + step, T2 = BASE + 2*step.
EOF
}

is_uint() {
  case "$1" in
    ''|*[!0-9]*) return 1 ;;
    *) return 0 ;;
  esac
}

validate_mode() {
  case "$1" in
    full-3tier|zero-source) return 0 ;;
    *) die "invalid --mode (expected 'full-3tier' or 'zero-source'): $1" ;;
  esac
}

validate_safe_path() {
  p="$1"
  label="$2"
  [ -n "$p" ] || die "${label}: path must not be empty"
  norm="$(printf '%s' "$p" | sed -e 's#\\#/#g' -e 's#//*#/#g' -e 's#/$##')"
  low="$(printf '%s' "$norm" | tr 'ABCDEFGHIJKLMNOPQRSTUVWXYZ' 'abcdefghijklmnopqrstuvwxyz')"
  case "/$low/" in
    */../*)
      die "${label}: path traversal ('..') is forbidden: ${p}"
      ;;
    */bin/lib/*|*/bin/lib64/*)
      die "${label}: forbidden bin/lib or bin/lib64 path: ${p}"
      ;;
    *"${LEGACY_BRAND}"*)
      die "${label}: forbidden legacy branding in path: ${p}"
      ;;
  esac
}

check_no_bin_lib_under_root() {
  root="$1"
  for bad in lib lib64; do
    if [ -e "${root}/bin/${bad}" ] || [ -L "${root}/bin/${bad}" ]; then
      die "forbidden nested bin/${bad} directory present under stage root: ${root}/bin/${bad}"
    fi
  done
}

is_canonical_lib_name() {
  case "$1" in
    libzed.so|libzed.dylib|libzed.dll|libzed.wasm) return 0 ;;
    *) return 1 ;;
  esac
}

get_mtime() {
  target="$1"
  if m="$(stat -c %Y "$target" 2>/dev/null)"; then
    printf '%s\n' "$m"
    return 0
  fi
  if m="$(stat -f %m "$target" 2>/dev/null)"; then
    printf '%s\n' "$m"
    return 0
  fi
  die "unable to read mtime via stat for: ${target}"
}

touch_epoch() {
  epoch="$1"
  target="$2"
  if touch -d "@${epoch}" "$target" 2>/dev/null; then
    return 0
  fi
  if ts="$(date -u -r "$epoch" '+%Y%m%d%H%M.%S' 2>/dev/null)"; then
    TZ=UTC touch -t "$ts" "$target"
    return 0
  fi
  die "unable to set mtime epoch ${epoch} on: ${target}"
}

stamp_tree_epoch() {
  dir="$1"
  epoch="$2"
  # Fast batched stamping (2 invocations for large trees), with portable POSIX fallback.
  if touch -d "@${epoch}" "$dir" 2>/dev/null; then
    find "$dir" -type f -exec touch -d "@${epoch}" {} +
    find "$dir" -depth -type d -exec touch -d "@${epoch}" {} +
    return 0
  fi
  if ts="$(date -u -r "$epoch" '+%Y%m%d%H%M.%S' 2>/dev/null)"; then
    find "$dir" -type f -exec env TZ=UTC touch -t "$ts" {} +
    find "$dir" -depth -type d -exec env TZ=UTC touch -t "$ts" {} +
    return 0
  fi
  die "unable to stamp directory tree epoch ${epoch} on: ${dir}"
}

detect_single_lib_file() {
  libzed_dir="$1"
  found=""
  count=0
  for cand in libzed.so libzed.dylib libzed.dll libzed.wasm; do
    if [ -e "${libzed_dir}/${cand}" ] || [ -L "${libzed_dir}/${cand}" ]; then
      count=$((count + 1))
      found="$cand"
    fi
  done
  if [ "$count" -eq 0 ]; then
    die "missing Tier 3 library in ${libzed_dir} (expected one of libzed.{so,dylib,dll,wasm})"
  fi
  if [ "$count" -gt 1 ]; then
    die "multiple conflicting Tier 3 libzed.* libraries found in ${libzed_dir}"
  fi
  printf '%s\n' "$found"
}

detect_meta_tier_mode() {
  meta_file="$1"
  [ -f "$meta_file" ] || { printf 'full-3tier\n'; return 0; }
  awk '
    /^[ \t]*tier_mode[ \t]*[:=]/ {
      v = $0
      sub(/^[ \t]*tier_mode[ \t]*[:=][ \t]*/, "", v)
      sub(/[ \t\r]+$/, "", v)
      print v
      found = 1
      exit 0
    }
    END { if (!found) print "full-3tier" }
  ' "$meta_file"
}

# Collects file stats for a directory tree in one batched stat call.
# Output format: "<total_files> <ext_files> <min_mtime> <max_mtime> <empty_file_or_dash>"
collect_tree_stats() {
  dir="$1"
  ext="$2"
  tmp_stat="$(mktemp)"
  if stat -c '%Y %s %n' "$dir" >/dev/null 2>&1; then
    find "$dir" -type f -exec stat -c '%Y %s %n' {} + >"$tmp_stat"
  elif stat -f '%m %z %N' "$dir" >/dev/null 2>&1; then
    find "$dir" -type f -exec stat -f '%m %z %N' {} + >"$tmp_stat"
  else
    rm -f "$tmp_stat"
    die "unable to stat files in: ${dir}"
  fi
  res="$(awk -v ext="$ext" '
    BEGIN { total = 0; extc = 0; minm = -1; maxm = -1; empty = "-" }
    NF >= 3 {
      m = $1 + 0
      sz = $2 + 0
      p = $0
      sub(/^[0-9]+[ \t]+[0-9]+[ \t]+/, "", p)
      total++
      if (sz <= 0 && empty == "-") empty = p
      el = length(ext)
      if (length(p) >= el && substr(p, length(p) - el + 1) == ext) extc++
      if (minm < 0 || m < minm) minm = m
      if (maxm < 0 || m > maxm) maxm = m
    }
    END { printf "%d %d %d %d %s\n", total, extc, minm, maxm, empty }
  ' "$tmp_stat")"
  rm -f "$tmp_stat"
  printf '%s\n' "$res"
}

# Extracts deterministic doc_module, exports, doc_sym, sig_sym, and (in full-3tier) src_map lines
# from a .zed source directory (or falls back to .zir module entries in zero-source without --doc-src-dir).
emit_meta_symbol_lines() {
  doc_src_dir="$1"
  zir_dir="$2"
  mode="$3"
  out_file="$4"

  tmp_list="$(mktemp)"
  if [ -n "$doc_src_dir" ] && [ -d "$doc_src_dir" ]; then
    find "$doc_src_dir" -type f -name '*.zed' \
      ! -path '*/tests/*' ! -name '*_test.zed' ! -name 'parity_driver.zed' \
      | LC_ALL=C sort >"$tmp_list"
    if [ ! -s "$tmp_list" ]; then
      find "$doc_src_dir" -type f -name '*.zed' | LC_ALL=C sort >"$tmp_list"
    fi
  fi

  if [ -s "$tmp_list" ]; then
    prefix_norm="$(printf '%s' "$doc_src_dir" | sed -e 's#/*$##')/"
    awk -v list_file="$tmp_list" -v pfx="$prefix_norm" \
      -v emit_map="$( [ "$mode" = "full-3tier" ] && printf 1 || printf 0 )" \
      -v brand="$LEGACY_BRAND" '
      function trim(s) {
        sub(/^[ \t\r\n]+/, "", s)
        sub(/[ \t\r\n]+$/, "", s)
        return s
      }
      function is_placeholder(d, l) {
        l = tolower(trim(d))
        return (length(l) < 4 || l == "todo" || l == "tbd" || l == "fixme" || l == "wip" ||
                l ~ /^todo:/ || l ~ /^tbd:/ || l ~ /^fixme:/ || l ~ /^wip:/ ||
                l == "..." || l == "<doc>")
      }
      function has_brand(s) {
        return index(tolower(s), brand) > 0
      }
      function clean_taint(t) {
        t = trim(t)
        gsub(/[ \t"|]+/, "_", t)
        if (t == "") t = "clean"
        return t
      }
      BEGIN {
        mdoc = ""; ndoc = 0; nfb = 0
        while ((getline fname < list_file) > 0) {
          if (fname == "") continue
          doc = ""; taint = ""; blk = ""; cur_mod = ""
          rel = fname
          if (substr(rel, 1, length(pfx)) == pfx) rel = substr(rel, length(pfx) + 1)
          cur_mod = rel
          sub(/\.zed$/, "", cur_mod)
          gsub(/\//, ".", cur_mod)
          ln = 0
          while ((getline line < fname) > 0) {
            ln++
            if (line ~ /^module[ \t]+/) {
              m = trim(substr(line, 7))
              if (m != "" && index(m, " ") == 0) cur_mod = m
              continue
            }
            if (line ~ /^\/\/!/) {
              s = trim(substr(line, 4))
              if (mdoc == "" && !is_placeholder(s) && !has_brand(s)) mdoc = s
              continue
            }
            if (line ~ /^\/\/\//) {
              s = trim(substr(line, 4))
              if (s != "") doc = (doc == "" ? s : doc " " s)
              continue
            }
            if (line ~ /^@taint\(/) {
              t = line
              sub(/^@taint\("?/, "", t)
              sub(/"?\).*/, "", t)
              taint = clean_taint(t)
              continue
            }
            if (line ~ /^@blocking/) { blk = "blocking"; continue }
            if (line ~ /^@mayBlock/ || line ~ /^@may_block/) { blk = "may_block"; continue }
            if (line ~ /^@nonBlocking/ || line ~ /^@non_blocking/) { blk = "non_blocking"; continue }
            if (line ~ /^@/) { continue }
            if (line ~ /^[a-zA-Z_][a-zA-Z0-9_]*\([^)]*\)[ \t]*->/) {
              if (line ~ /^local[ \t]/ || line ~ /^import[ \t]/ || line ~ /^main\(/) {
                doc = ""; taint = ""; blk = ""; continue
              }
              fn = line
              sub(/\(.*/, "", fn)
              sig = line
              sub(/[ \t]*[{=].*/, "", sig)
              sig = trim(sig)
              if (index(sig, "->") == 0) { doc = ""; taint = ""; blk = ""; continue }
              sym = (cur_mod != "" ? cur_mod "." fn : fn)
              tval = (taint != "" ? taint : "clean")
              bval = (blk != "" ? blk : "non_blocking")
              if (!(sym in seen_all)) {
                seen_all[sym] = 1
                if (doc != "" && !is_placeholder(doc) && !has_brand(doc)) {
                  ndoc++
                  d_sym[ndoc] = sym
                  d_doc[ndoc] = doc
                  d_taint[ndoc] = tval
                  d_blk[ndoc] = bval
                  d_sig[ndoc] = sig
                  d_rel[ndoc] = rel
                  d_ln[ndoc] = ln
                } else {
                  nfb++
                  fb_sym[nfb] = sym
                  fb_doc[nfb] = "Exported libzed function " fn " from " rel "."
                  fb_taint[nfb] = tval
                  fb_blk[nfb] = bval
                  fb_sig[nfb] = sig
                  fb_rel[nfb] = rel
                  fb_ln[nfb] = ln
                }
              }
              doc = ""; taint = ""; blk = ""
              continue
            }
            if (line ~ /^[ \t]*$/) { continue }
            doc = ""; taint = ""; blk = ""
          }
          close(fname)
        }
        close(list_file)
        if (mdoc == "") mdoc = "Deterministic pure-Zed standard library package (libzed)."
        print "doc_module=" mdoc
        if (ndoc > 0) {
          print "exports=" ndoc
          for (i = 1; i <= ndoc; i++) {
            print "doc_sym=" d_sym[i] " | " d_doc[i]
            print "sig_sym=" d_sym[i] " | " d_taint[i] " | " d_blk[i] " | " d_sig[i]
            if (emit_map == 1) print "src_map=" d_sym[i] " | " d_rel[i] " | " d_ln[i]
          }
        } else if (nfb > 0) {
          print "exports=" nfb
          for (i = 1; i <= nfb; i++) {
            print "doc_sym=" fb_sym[i] " | " fb_doc[i]
            print "sig_sym=" fb_sym[i] " | " fb_taint[i] " | " fb_blk[i] " | " fb_sig[i]
            if (emit_map == 1) print "src_map=" fb_sym[i] " | " fb_rel[i] " | " fb_ln[i]
          }
        } else {
          print "exports=1"
          print "doc_sym=libzed.entry | Deterministic pure-Zed standard library entrypoint."
          print "sig_sym=libzed.entry | clean | non_blocking | entry() -> int"
        }
      }
    ' </dev/null >"$out_file"
    rm -f "$tmp_list"
    return 0
  fi
  rm -f "$tmp_list"

  # Zero-source fallback without --doc-src-dir: derive clean non-placeholder entries from zir/ units.
  zir_pfx="$(printf '%s' "$zir_dir" | sed -e 's#/*$##')/"
  find "$zir_dir" -type f -name '*.zir' | LC_ALL=C sort | awk -v pfx="$zir_pfx" '
    {
      rel = $0
      if (substr(rel, 1, length(pfx)) == pfx) rel = substr(rel, length(pfx) + 1)
      mod = rel
      sub(/\.zir$/, "", mod)
      gsub(/\//, ".", mod)
      if (mod != "" && !(mod in seen)) {
        seen[mod] = 1
        n++
        mods[n] = mod
        rels[n] = rel
      }
    }
    END {
      print "doc_module=Deterministic zero-source pure-Zed standard library package (libzed)."
      if (n == 0) {
        print "exports=1"
        print "doc_sym=libzed.entry | Deterministic zero-source standard library entrypoint."
        print "sig_sym=libzed.entry | clean | non_blocking | entry() -> int"
      } else {
        print "exports=" n
        for (i = 1; i <= n; i++) {
          sym = "libzed." mods[i]
          print "doc_sym=" sym " | Pre-compiled zero-source ZIR library module " rels[i] "."
          print "sig_sym=" sym " | clean | non_blocking | module_init() -> int"
        }
      }
    }
  ' >"$out_file"
}

write_default_meta() {
  meta_out="$1"
  version="$2"
  target="$3"
  lib_name="$4"
  mode="$5"
  src_count="$6"
  zir_count="$7"
  t0="$8"
  t1="$9"
  shift 9
  t2="$1"
  doc_src_dir="$2"
  zir_dir="$3"

  if [ "$mode" = "zero-source" ]; then
    tier1_val="none"
    inv_val="zir<lib"
    src_epoch="0"
  else
    tier1_val="src"
    inv_val="src<zir<lib"
    src_epoch="$t0"
  fi

  tmp_syms="$(mktemp)"
  emit_meta_symbol_lines "$doc_src_dir" "$zir_dir" "$mode" "$tmp_syms"

  cat >"$meta_out" <<EOF
schema_version=${SCHEMA_VERSION}
package=libzed
module=libzed
abi=${ABI_VERSION}
tier_mode=${mode}
version=${version}
target=${target}
tier1_src=${tier1_val}
tier2_zir=zir
tier3_lib=${lib_name}
src_file_count=${src_count}
zir_file_count=${zir_count}
mtime_src_epoch=${src_epoch}
mtime_zir_epoch=${t1}
mtime_lib_epoch=${t2}
mtime_meta_epoch=${t2}
monotonic_invariant=${inv_val}
checker_contract=taint,blocking,must_consume,zabi_v1
EOF
  cat "$tmp_syms" >>"$meta_out"
  rm -f "$tmp_syms"
}

update_meta_epochs_if_present() {
  meta_file="$1"
  t0="$2"
  t1="$3"
  t2="$4"
  [ -f "$meta_file" ] || return 0
  tmp_meta="${meta_file}.tmp.$$"
  sed \
    -e "s/^mtime_src_epoch=.*/mtime_src_epoch=${t0}/" \
    -e "s/^mtime_zir_epoch=.*/mtime_zir_epoch=${t1}/" \
    -e "s/^mtime_lib_epoch=.*/mtime_lib_epoch=${t2}/" \
    -e "s/^mtime_meta_epoch=.*/mtime_meta_epoch=${t2}/" \
    "$meta_file" >"$tmp_meta"
  mv "$tmp_meta" "$meta_file"
}

verify_src_map_entries() {
  libzed_dir="$1"
  map_file="$2"
  [ -s "$map_file" ] || return 0
  # Check path safety and gather unique relative paths + max requested line per file.
  tmp_req="$(mktemp)"
  awk '
    {
      rel = $1
      ln = $2 + 0
      if (rel == "" || ln <= 0 || rel ~ /(^|\/)\.\.(\/|$)/ || rel ~ /^\// || rel ~ /\\/) {
        printf "BAD_MAP:%s:%s\n", rel, $2
        exit 1
      }
      if (!(rel in max_ln) || ln > max_ln[rel]) max_ln[rel] = ln
    }
    END {
      for (r in max_ln) printf "%d %s\n", max_ln[r], r
    }
  ' "$map_file" >"$tmp_req" || {
    err="$(cat "$tmp_req")"
    rm -f "$tmp_req"
    die ".zed_meta src_map invalid path or line (${err})"
  }

  while IFS=' ' read -r need_ln rel; do
    fpath="${libzed_dir}/src/${rel}"
    if [ ! -f "$fpath" ] || [ -L "$fpath" ] || [ ! -s "$fpath" ]; then
      rm -f "$tmp_req"
      die ".zed_meta src_map target missing or invalid in src/: ${rel}"
    fi
    case "$rel" in
      *.zed) ;;
      *)
        rm -f "$tmp_req"
        die ".zed_meta src_map target is not a .zed file: ${rel}"
        ;;
    esac
    actual_lines="$(wc -l <"$fpath" | tr -d ' ')"
    if [ "$need_ln" -gt "$actual_lines" ]; then
      rm -f "$tmp_req"
      die ".zed_meta src_map line ${need_ln} exceeds ${actual_lines} lines in src/${rel}"
    fi
  done <"$tmp_req"
  rm -f "$tmp_req"
}

verify_meta_file() {
  meta_file="$1"
  lib_name="$2"
  mode="$3"
  libzed_dir="$4"

  tmp_map="$(mktemp)"
  err_msg="$(awk \
    -v want_schema="$SCHEMA_VERSION" \
    -v want_abi="$ABI_VERSION" \
    -v want_mode="$mode" \
    -v want_lib="$lib_name" \
    -v brand="$LEGACY_BRAND" \
    -v map_out="$tmp_map" '
    function trim(s) {
      sub(/^[ \t\r\n]+/, "", s)
      sub(/[ \t\r\n]+$/, "", s)
      return s
    }
    function is_uint(s) { return (s ~ /^[0-9]+$/) }
    function is_placeholder(d, l) {
      l = tolower(trim(d))
      return (length(l) < 4 || l == "todo" || l == "tbd" || l == "fixme" || l == "wip" ||
              l ~ /^todo:/ || l ~ /^tbd:/ || l ~ /^fixme:/ || l ~ /^wip:/ ||
              l == "..." || l == "<doc>")
    }
    function valid_blocking(b) {
      return (b == "non_blocking" || b == "may_block" || b == "blocking" || b ~ /^blocking\([a-zA-Z0-9_.,]+\)$/)
    }
    function fail(msg) {
      print msg
      failed = 1
      exit 0
    }
    BEGIN {
      saw_any = 0; failed = 0
      schema = ""; pkg = ""; mod = ""; abi = ""; tmode = ""
      t1 = ""; t2 = ""; t3 = ""; doc_mod = ""; exports = -1
      has_checker = 0; doc_cnt = 0; sig_cnt = 0; map_cnt = 0
      has_ms = 0; has_mz = 0; has_ml = 0; has_mm = 0
      ms = 0; mz = 0; ml = 0; mm = 0
    }
    {
      if (index(tolower($0), brand) > 0) fail("forbidden legacy branding in .zed_meta")
      ln = trim($0)
      if (ln == "") next
      if (!saw_any) {
        saw_any = 1
        if (ln ~ /^schema_version=/) schema = trim(substr(ln, 16))
        else if (ln ~ /^schema:/) schema = trim(substr(ln, 8))
        else fail(".zed_meta first line must declare schema_version=" want_schema)
        next
      }
      if (ln ~ /^package=/) pkg = trim(substr(ln, 9))
      else if (ln ~ /^module=/) mod = trim(substr(ln, 8))
      else if (ln ~ /^module:/) mod = trim(substr(ln, 8))
      else if (ln ~ /^abi=/) abi = trim(substr(ln, 5))
      else if (ln ~ /^abi:/) abi = trim(substr(ln, 5))
      else if (ln ~ /^tier_mode=/) tmode = trim(substr(ln, 11))
      else if (ln ~ /^tier_mode:/) tmode = trim(substr(ln, 11))
      else if (ln ~ /^tier1_src=/) t1 = trim(substr(ln, 11))
      else if (ln ~ /^tier2_zir=/) t2 = trim(substr(ln, 11))
      else if (ln ~ /^tier3_lib=/) t3 = trim(substr(ln, 11))
      else if (ln ~ /^checker_contract=/) has_checker = 1
      else if (ln ~ /^doc_module=/) doc_mod = trim(substr(ln, 12))
      else if (ln ~ /^doc_module:/) doc_mod = trim(substr(ln, 12))
      else if (ln ~ /^exports=/ || ln ~ /^exports:/) {
        ev = trim(substr(ln, 9))
        if (!is_uint(ev)) fail(".zed_meta exports must be a positive integer")
        exports = ev + 0
      } else if (ln ~ /^mtime_src_epoch=/) {
        ev = trim(substr(ln, 17))
        if (!is_uint(ev)) fail(".zed_meta mtime_src_epoch must be uint")
        has_ms = 1; ms = ev + 0
      } else if (ln ~ /^mtime_zir_epoch=/) {
        ev = trim(substr(ln, 17))
        if (!is_uint(ev)) fail(".zed_meta mtime_zir_epoch must be uint")
        has_mz = 1; mz = ev + 0
      } else if (ln ~ /^mtime_lib_epoch=/) {
        ev = trim(substr(ln, 17))
        if (!is_uint(ev)) fail(".zed_meta mtime_lib_epoch must be uint")
        has_ml = 1; ml = ev + 0
      } else if (ln ~ /^mtime_meta_epoch=/) {
        ev = trim(substr(ln, 18))
        if (!is_uint(ev)) fail(".zed_meta mtime_meta_epoch must be uint")
        has_mm = 1; mm = ev + 0
      } else if (ln ~ /^doc_sym=/ || ln ~ /^doc_sym:/) {
        val = trim(substr(ln, 9))
        bar = index(val, "|")
        if (bar <= 1) fail(".zed_meta malformed doc_sym entry (missing |): " val)
        sn = trim(substr(val, 1, bar - 1))
        sd = trim(substr(val, bar + 1))
        if (sn == "" || sd == "") fail(".zed_meta empty symbol or docstring in doc_sym: " val)
        if (is_placeholder(sd)) fail(".zed_meta placeholder docstring in doc_sym for " sn ": " sd)
        if (sn in seen_doc) fail(".zed_meta duplicate doc_sym for symbol: " sn)
        seen_doc[sn] = 1
        doc_cnt++
      } else if (ln ~ /^sig_sym=/ || ln ~ /^sig_sym:/) {
        val = trim(substr(ln, 9))
        b1 = index(val, "|")
        if (b1 <= 1) fail(".zed_meta malformed sig_sym (missing fields): " val)
        sn = trim(substr(val, 1, b1 - 1))
        r1 = substr(val, b1 + 1)
        b2 = index(r1, "|")
        if (b2 <= 1) fail(".zed_meta malformed sig_sym (missing taint/blocking): " val)
        ta = trim(substr(r1, 1, b2 - 1))
        r2 = substr(r1, b2 + 1)
        b3 = index(r2, "|")
        if (b3 <= 1) fail(".zed_meta malformed sig_sym (missing signature): " val)
        bl = trim(substr(r2, 1, b3 - 1))
        sg = trim(substr(r2, b3 + 1))
        if (sn == "" || ta == "" || bl == "" || sg == "") fail(".zed_meta empty field in sig_sym: " val)
        if (index(ta, " ") > 0) fail(".zed_meta invalid taint label with whitespace for " sn ": " ta)
        if (!valid_blocking(bl)) fail(".zed_meta invalid blocking lattice tag for " sn ": " bl)
        if (index(sg, "->") == 0 && index(sg, ":") == 0) fail(".zed_meta incomplete signature for " sn ": " sg)
        if (sn in seen_sig) fail(".zed_meta duplicate sig_sym for symbol: " sn)
        seen_sig[sn] = 1
        sig_cnt++
      } else if (ln ~ /^src_map=/) {
        val = trim(substr(ln, 9))
        if (want_mode == "zero-source") fail(".zed_meta forbids src_map entries in zero-source mode")
        b1 = index(val, "|")
        if (b1 <= 1) fail(".zed_meta malformed src_map: " val)
        r1 = substr(val, b1 + 1)
        b2 = index(r1, "|")
        if (b2 <= 1) fail(".zed_meta malformed src_map (missing line): " val)
        rel = trim(substr(r1, 1, b2 - 1))
        lno = trim(substr(r1, b2 + 1))
        if (rel == "" || !is_uint(lno) || (lno + 0) <= 0) fail(".zed_meta invalid src_map target: " val)
        print rel " " lno >> map_out
        map_cnt++
      }
    }
    END {
      if (failed) exit 0
      if (schema != want_schema) fail(".zed_meta missing required schema_version=" want_schema)
      if (pkg != "libzed" && mod != "libzed") fail(".zed_meta missing required package=libzed")
      if (abi != want_abi) fail(".zed_meta missing required abi=" want_abi)
      if (tmode != want_mode) fail(".zed_meta tier_mode mismatch (got=" tmode ", expected=" want_mode ")")
      want_t1 = (want_mode == "zero-source" ? "none" : "src")
      if (t1 != want_t1) fail(".zed_meta missing required tier1_src=" want_t1)
      if (t2 != "zir") fail(".zed_meta missing required tier2_zir=zir")
      if (t3 != want_lib) fail(".zed_meta tier3_lib does not match staged library " want_lib)
      if (doc_mod == "" || is_placeholder(doc_mod)) fail(".zed_meta missing or placeholder doc_module")
      if (exports <= 0) fail(".zed_meta exports must be >= 1")
      if (doc_cnt < exports) fail(".zed_meta incomplete docstrings (doc_sym=" doc_cnt " < exports=" exports ")")
      if (has_checker && sig_cnt < exports) fail(".zed_meta incomplete checker sig_sym (sig_sym=" sig_cnt " < exports=" exports ")")
      if (has_mz && has_ml) {
        if (want_mode == "full-3tier") {
          if (!has_ms || ms <= 0 || mz <= 0 || ml <= 0) fail(".zed_meta invalid recorded mtime epochs")
          if (ms >= mz) fail(".zed_meta recorded mtime_src_epoch >= mtime_zir_epoch")
        } else {
          if (mz <= 0 || ml <= 0) fail(".zed_meta invalid recorded zero-source mtime epochs")
        }
        if (mz >= ml) fail(".zed_meta recorded mtime_zir_epoch >= mtime_lib_epoch")
        if (has_mm && mz >= mm) fail(".zed_meta recorded mtime_zir_epoch >= mtime_meta_epoch")
      }
      print "OK:" exports ":" doc_cnt ":" sig_cnt ":" map_cnt
    }
  ' "$meta_file")"

  case "$err_msg" in
    OK:*)
      if [ "$mode" = "full-3tier" ]; then
        verify_src_map_entries "$libzed_dir" "$tmp_map" || exit 1
      fi
      rm -f "$tmp_map"
      printf '%s\n' "$err_msg"
      ;;
    *)
      rm -f "$tmp_map"
      die "$err_msg"
      ;;
  esac
}

verify_embedded_meta() {
  lib_path="$1"
  # Check binary .zed_meta section or ZMET / ZEDM wire header inside the Tier 3 binary.
  has_section=0
  if command -v readelf >/dev/null 2>&1; then
    if readelf -S "$lib_path" 2>/dev/null | grep -Fq ".zed_meta"; then
      has_section=1
    fi
  fi
  if [ "$has_section" -eq 0 ]; then
    if LC_ALL=C grep -aqE 'ZMET|ZEDM' "$lib_path" 2>/dev/null; then
      has_section=1
    fi
  fi
  [ "$has_section" -eq 1 ] \
    || die "Tier 3 binary missing embedded .zed_meta section / ZMET or ZEDM marker: ${lib_path}"
}

cmd_stamp() {
  libzed_dir=""
  mode=""
  base_epoch=""
  has_base_epoch=0
  sde_epoch=""
  has_sde_epoch=0
  step="$DEFAULT_STEP"

  while [ $# -gt 0 ]; do
    case "$1" in
      --libzed-dir)
        [ $# -ge 2 ] || die "--libzed-dir requires a value"
        libzed_dir="$2"
        shift 2
        ;;
      --mode)
        [ $# -ge 2 ] || die "--mode requires a value"
        mode="$2"
        shift 2
        ;;
      --zero-source)
        mode="zero-source"
        shift
        ;;
      --base-epoch)
        [ $# -ge 2 ] || die "--base-epoch requires a value"
        base_epoch="$2"
        has_base_epoch=1
        shift 2
        ;;
      --source-date-epoch|--max-epoch)
        [ $# -ge 2 ] || die "$1 requires a value"
        sde_epoch="$2"
        has_sde_epoch=1
        shift 2
        ;;
      --step)
        [ $# -ge 2 ] || die "--step requires a value"
        step="$2"
        shift 2
        ;;
      *)
        die "unknown option for stamp: $1"
        ;;
    esac
  done

  [ -n "$libzed_dir" ] || die "stamp requires --libzed-dir <dir>"
  validate_safe_path "$libzed_dir" "libzed-dir"
  if [ "$has_base_epoch" -eq 1 ] && [ "$has_sde_epoch" -eq 1 ]; then
    die "cannot combine --base-epoch with --source-date-epoch/--max-epoch"
  fi
  is_uint "$step" || die "--step must be a positive integer: ${step}"
  [ "$step" -gt 0 ] || die "--step must be > 0"
  if [ "$has_base_epoch" -eq 1 ]; then
    is_uint "$base_epoch" || die "--base-epoch must be a non-negative integer: ${base_epoch}"
    t0="$base_epoch"
    t1=$((base_epoch + step))
    t2=$((base_epoch + step + step))
  else
    [ "$has_sde_epoch" -eq 1 ] || sde_epoch="${SOURCE_DATE_EPOCH:-$DEFAULT_SOURCE_DATE_EPOCH}"
    is_uint "$sde_epoch" || die "SOURCE_DATE_EPOCH/--source-date-epoch must be a non-negative integer: ${sde_epoch}"
    min_sde=$((step + step + 1))
    [ "$sde_epoch" -ge "$min_sde" ] || die "SOURCE_DATE_EPOCH (${sde_epoch}) must be >= 2*step+1 (${min_sde})"
    t2="$sde_epoch"
    t1=$((t2 - step))
    t0=$((t2 - step - step))
  fi
  [ -d "$libzed_dir" ] || die "libzed directory does not exist: ${libzed_dir}"

  meta_file="${libzed_dir}/.zed_meta"
  [ -f "$meta_file" ] || die "missing required metadata file: ${meta_file}"
  if [ -z "$mode" ]; then
    mode="$(detect_meta_tier_mode "$meta_file")"
  fi
  validate_mode "$mode"

  if [ "$mode" = "zero-source" ]; then
    [ ! -e "${libzed_dir}/src" ] && [ ! -L "${libzed_dir}/src" ] \
      || die "zero-source stamp rejects unexpected Tier 1 src/: ${libzed_dir}/src"
  else
    [ -d "${libzed_dir}/src" ] || die "missing Tier 1 directory: ${libzed_dir}/src"
  fi
  [ -d "${libzed_dir}/zir" ] || die "missing Tier 2 directory: ${libzed_dir}/zir"

  lib_name="$(detect_single_lib_file "$libzed_dir")" || exit 1

  if [ "$mode" = "zero-source" ]; then
    update_meta_epochs_if_present "$meta_file" "0" "$t1" "$t2"
  else
    update_meta_epochs_if_present "$meta_file" "$t0" "$t1" "$t2"
    stamp_tree_epoch "${libzed_dir}/src" "$t0"
  fi
  stamp_tree_epoch "${libzed_dir}/zir" "$t1"
  touch_epoch "$t2" "${libzed_dir}/${lib_name}"
  touch_epoch "$t2" "$meta_file"
  touch_epoch "$t2" "$libzed_dir"

  if [ "$has_base_epoch" -eq 1 ]; then
    cmd_verify --libzed-dir "$libzed_dir" --mode "$mode"
  else
    cmd_verify --libzed-dir "$libzed_dir" --mode "$mode" --max-epoch "$t2"
  fi
}

cmd_verify() {
  libzed_dir=""
  stage_root=""
  req_mode=""
  require_embedded=0
  max_epoch=""

  while [ $# -gt 0 ]; do
    case "$1" in
      --libzed-dir)
        [ $# -ge 2 ] || die "--libzed-dir requires a value"
        libzed_dir="$2"
        shift 2
        ;;
      --stage-root)
        [ $# -ge 2 ] || die "--stage-root requires a value"
        stage_root="$2"
        shift 2
        ;;
      --mode)
        [ $# -ge 2 ] || die "--mode requires a value"
        req_mode="$2"
        shift 2
        ;;
      --zero-source)
        req_mode="zero-source"
        shift
        ;;
      --require-embedded-meta)
        require_embedded=1
        shift
        ;;
      --max-epoch|--source-date-epoch)
        [ $# -ge 2 ] || die "$1 requires a value"
        max_epoch="$2"
        shift 2
        ;;
      *)
        die "unknown option for verify: $1"
        ;;
    esac
  done

  [ -n "$libzed_dir" ] || die "verify requires --libzed-dir <dir>"
  validate_safe_path "$libzed_dir" "libzed-dir"
  if [ -n "$max_epoch" ]; then
    is_uint "$max_epoch" || die "--max-epoch must be a non-negative integer: ${max_epoch}"
  fi
  if [ -n "$stage_root" ]; then
    validate_safe_path "$stage_root" "stage-root"
    check_no_bin_lib_under_root "$stage_root"
  fi
  if [ -n "$req_mode" ]; then
    validate_mode "$req_mode"
  fi

  [ -d "$libzed_dir" ] && [ ! -L "$libzed_dir" ] || die "libzed dir missing or symlink: ${libzed_dir}"
  [ -d "${libzed_dir}/zir" ] && [ ! -L "${libzed_dir}/zir" ] || die "Tier 2 zir/ missing or symlink: ${libzed_dir}/zir"

  lib_name="$(detect_single_lib_file "$libzed_dir")" || exit 1
  lib_path="${libzed_dir}/${lib_name}"
  if [ ! -f "$lib_path" ] || [ -L "$lib_path" ] || [ ! -s "$lib_path" ]; then
    die "Tier 3 library must be a non-empty regular file (not symlink): ${lib_path}"
  fi

  meta_file="${libzed_dir}/.zed_meta"
  if [ ! -f "$meta_file" ] || [ -L "$meta_file" ] || [ ! -s "$meta_file" ]; then
    die "required .zed_meta missing, empty, or symlink: ${meta_file}"
  fi

  mode="$req_mode"
  if [ -z "$mode" ]; then
    mode="$(detect_meta_tier_mode "$meta_file")"
  fi
  validate_mode "$mode"

  if [ "$mode" = "zero-source" ]; then
    if [ -e "${libzed_dir}/src" ] || [ -L "${libzed_dir}/src" ]; then
      die "unexpected Tier 1 src/ present in zero-source mode: ${libzed_dir}/src"
    fi
    if [ -n "$(find "${libzed_dir}/zir" -type l 2>/dev/null)" ]; then
      die "symlinks are forbidden inside ${libzed_dir}/zir"
    fi
  else
    [ -d "${libzed_dir}/src" ] && [ ! -L "${libzed_dir}/src" ] \
      || die "Tier 1 src/ missing or symlink: ${libzed_dir}/src"
    if [ -n "$(find "${libzed_dir}/src" "${libzed_dir}/zir" -type l 2>/dev/null)" ]; then
      die "symlinks are forbidden inside ${libzed_dir}/src or ${libzed_dir}/zir"
    fi
  fi

  meta_ok="$(verify_meta_file "$meta_file" "$lib_name" "$mode" "$libzed_dir")" || exit 1

  if [ "$require_embedded" -eq 1 ]; then
    verify_embedded_meta "$lib_path" || exit 1
  fi

  src_zed_count=0
  max_src_mtime=0
  if [ "$mode" = "full-3tier" ]; then
    src_stats="$(collect_tree_stats "${libzed_dir}/src" ".zed")" || exit 1
    set -- $src_stats
    src_total="$1"
    src_zed_count="$2"
    max_src_mtime="$4"
    src_empty="$5"
    [ "$src_total" -ge 1 ] || die "Tier 1 src/ contains no files"
    [ "$src_empty" = "-" ] || die "empty file in Tier 1 src/: ${src_empty}"
    [ "$src_zed_count" -ge 1 ] || die "Tier 1 src/ must contain at least one .zed source file"
  fi

  zir_stats="$(collect_tree_stats "${libzed_dir}/zir" ".zir")" || exit 1
  set -- $zir_stats
  zir_total="$1"
  zir_file_count="$2"
  min_zir_mtime="$3"
  max_zir_mtime="$4"
  zir_empty="$5"
  [ "$zir_total" -ge 1 ] || die "Tier 2 zir/ contains no files"
  [ "$zir_empty" = "-" ] || die "empty file in Tier 2 zir/: ${zir_empty}"
  [ "$zir_file_count" -ge 1 ] || die "Tier 2 zir/ must contain at least one .zir file"

  lib_mtime="$(get_mtime "$lib_path")" || exit 1
  meta_mtime="$(get_mtime "$meta_file")" || exit 1

  if [ "$mode" = "full-3tier" ]; then
    if [ "$max_src_mtime" -ge "$min_zir_mtime" ]; then
      die "monotonic mtime violation: max(src)=${max_src_mtime} >= min(zir)=${min_zir_mtime} (require src < zir)"
    fi
  fi
  if [ "$max_zir_mtime" -ge "$lib_mtime" ]; then
    die "monotonic mtime violation: max(zir)=${max_zir_mtime} >= mtime(${lib_name})=${lib_mtime} (require zir < lib)"
  fi
  if [ "$max_zir_mtime" -ge "$meta_mtime" ]; then
    die "monotonic mtime violation: max(zir)=${max_zir_mtime} >= mtime(.zed_meta)=${meta_mtime} (require zir < .zed_meta)"
  fi
  if [ -n "$max_epoch" ]; then
    if [ "$mode" = "full-3tier" ] && [ "$max_src_mtime" -gt "$max_epoch" ]; then
      die "SOURCE_DATE_EPOCH clamping violation: max(src)=${max_src_mtime} > max_epoch=${max_epoch}"
    fi
    if [ "$max_zir_mtime" -gt "$max_epoch" ]; then
      die "SOURCE_DATE_EPOCH clamping violation: max(zir)=${max_zir_mtime} > max_epoch=${max_epoch}"
    fi
    if [ "$lib_mtime" -gt "$max_epoch" ]; then
      die "SOURCE_DATE_EPOCH clamping violation: mtime(${lib_name})=${lib_mtime} > max_epoch=${max_epoch}"
    fi
    if [ "$meta_mtime" -gt "$max_epoch" ]; then
      die "SOURCE_DATE_EPOCH clamping violation: mtime(.zed_meta)=${meta_mtime} > max_epoch=${max_epoch}"
    fi
  fi

  if [ "$mode" = "zero-source" ]; then
    printf 'OK: libzed zero-source verified (%s): zir=%d (min=%s,max=%s) < %s (%s), .zed_meta (%s) [%s]\n' \
      "$libzed_dir" "$zir_file_count" "$min_zir_mtime" "$max_zir_mtime" \
      "$lib_name" "$lib_mtime" "$meta_mtime" "$meta_ok"
  else
    printf 'OK: libzed 3-tier verified (%s): src_zed=%d (max=%s) < zir=%d (min=%s,max=%s) < %s (%s), .zed_meta (%s) [%s]\n' \
      "$libzed_dir" "$src_zed_count" "$max_src_mtime" "$zir_file_count" "$min_zir_mtime" "$max_zir_mtime" \
      "$lib_name" "$lib_mtime" "$meta_mtime" "$meta_ok"
  fi
}

cmd_stage() {
  stage_root=""
  src_dir=""
  doc_src_dir=""
  zir_dir=""
  lib_file=""
  lib_subdir="lib"
  meta_file=""
  mode="full-3tier"
  version="0.9.1"
  target="unknown"
  base_epoch=""
  has_base_epoch=0
  sde_epoch=""
  has_sde_epoch=0
  step="$DEFAULT_STEP"

  while [ $# -gt 0 ]; do
    case "$1" in
      --stage-root)
        [ $# -ge 2 ] || die "--stage-root requires a value"
        stage_root="$2"
        shift 2
        ;;
      --src-dir)
        [ $# -ge 2 ] || die "--src-dir requires a value"
        src_dir="$2"
        shift 2
        ;;
      --doc-src-dir)
        [ $# -ge 2 ] || die "--doc-src-dir requires a value"
        doc_src_dir="$2"
        shift 2
        ;;
      --zir-dir)
        [ $# -ge 2 ] || die "--zir-dir requires a value"
        zir_dir="$2"
        shift 2
        ;;
      --lib-file)
        [ $# -ge 2 ] || die "--lib-file requires a value"
        lib_file="$2"
        shift 2
        ;;
      --lib-subdir)
        [ $# -ge 2 ] || die "--lib-subdir requires a value"
        lib_subdir="$2"
        shift 2
        ;;
      --meta-file)
        [ $# -ge 2 ] || die "--meta-file requires a value"
        meta_file="$2"
        shift 2
        ;;
      --mode)
        [ $# -ge 2 ] || die "--mode requires a value"
        mode="$2"
        shift 2
        ;;
      --zero-source)
        mode="zero-source"
        shift
        ;;
      --version)
        [ $# -ge 2 ] || die "--version requires a value"
        version="$2"
        shift 2
        ;;
      --target)
        [ $# -ge 2 ] || die "--target requires a value"
        target="$2"
        shift 2
        ;;
      --base-epoch)
        [ $# -ge 2 ] || die "--base-epoch requires a value"
        base_epoch="$2"
        has_base_epoch=1
        shift 2
        ;;
      --source-date-epoch|--max-epoch)
        [ $# -ge 2 ] || die "$1 requires a value"
        sde_epoch="$2"
        has_sde_epoch=1
        shift 2
        ;;
      --step)
        [ $# -ge 2 ] || die "--step requires a value"
        step="$2"
        shift 2
        ;;
      *)
        die "unknown option for stage: $1"
        ;;
    esac
  done

  validate_mode "$mode"
  [ -n "$stage_root" ] || die "stage requires --stage-root <dir>"
  [ -n "$zir_dir" ] || die "stage requires --zir-dir <dir>"
  [ -n "$lib_file" ] || die "stage requires --lib-file <file>"

  if [ "$mode" = "zero-source" ]; then
    [ -z "$src_dir" ] || die "zero-source stage forbids --src-dir (use --doc-src-dir to harvest docs without shipping src/)"
  else
    [ -n "$src_dir" ] || die "stage requires --src-dir <dir> in full-3tier mode"
  fi

  case "$lib_subdir" in
    lib|lib64) ;;
    *) die "--lib-subdir must be 'lib' or 'lib64' (got: ${lib_subdir})" ;;
  esac

  validate_safe_path "$stage_root" "stage-root"
  validate_safe_path "$zir_dir" "zir-dir"
  validate_safe_path "$lib_file" "lib-file"
  if [ -n "$src_dir" ]; then
    validate_safe_path "$src_dir" "src-dir"
    [ -d "$src_dir" ] || die "--src-dir does not exist: ${src_dir}"
  fi
  if [ -n "$doc_src_dir" ]; then
    validate_safe_path "$doc_src_dir" "doc-src-dir"
    [ -d "$doc_src_dir" ] || die "--doc-src-dir does not exist: ${doc_src_dir}"
  fi
  if [ "$has_base_epoch" -eq 1 ] && [ "$has_sde_epoch" -eq 1 ]; then
    die "cannot combine --base-epoch with --source-date-epoch/--max-epoch"
  fi
  is_uint "$step" || die "--step must be a positive integer: ${step}"
  [ "$step" -gt 0 ] || die "--step must be > 0"
  if [ "$has_base_epoch" -eq 1 ]; then
    is_uint "$base_epoch" || die "--base-epoch must be a non-negative integer: ${base_epoch}"
    t0="$base_epoch"
    t1=$((base_epoch + step))
    t2=$((base_epoch + step + step))
  else
    [ "$has_sde_epoch" -eq 1 ] || sde_epoch="${SOURCE_DATE_EPOCH:-$DEFAULT_SOURCE_DATE_EPOCH}"
    is_uint "$sde_epoch" || die "SOURCE_DATE_EPOCH/--source-date-epoch must be a non-negative integer: ${sde_epoch}"
    min_sde=$((step + step + 1))
    [ "$sde_epoch" -ge "$min_sde" ] || die "SOURCE_DATE_EPOCH (${sde_epoch}) must be >= 2*step+1 (${min_sde})"
    t2="$sde_epoch"
    t1=$((t2 - step))
    t0=$((t2 - step - step))
  fi

  [ -d "$zir_dir" ] || die "--zir-dir does not exist: ${zir_dir}"
  [ -f "$lib_file" ] && [ ! -L "$lib_file" ] && [ -s "$lib_file" ] \
    || die "--lib-file must be a non-empty regular file (not symlink): ${lib_file}"

  lib_name="$(basename "$lib_file")"
  is_canonical_lib_name "$lib_name" \
    || die "--lib-file basename must be libzed.so, libzed.dylib, libzed.dll, or libzed.wasm (got: ${lib_name})"

  check_no_bin_lib_under_root "$stage_root"

  dest_dir="${stage_root}/${lib_subdir}/libzed"
  validate_safe_path "$dest_dir" "dest-dir"

  rm -rf "$dest_dir"
  mkdir -p "${dest_dir}/zir"
  if [ "$mode" = "full-3tier" ]; then
    mkdir -p "${dest_dir}/src"
    cp -R "${src_dir}/." "${dest_dir}/src/"
  fi
  cp -R "${zir_dir}/." "${dest_dir}/zir/"
  cp "$lib_file" "${dest_dir}/${lib_name}"

  case "$lib_name" in
    libzed.wasm) chmod 0644 "${dest_dir}/${lib_name}" ;;
    *)           chmod 0755 "${dest_dir}/${lib_name}" ;;
  esac

  src_count=0
  if [ "$mode" = "full-3tier" ]; then
    src_count="$(find "${dest_dir}/src" -type f -name '*.zed' | wc -l | tr -d ' ')"
  fi
  zir_count="$(find "${dest_dir}/zir" -type f -name '*.zir' | wc -l | tr -d ' ')"

  if [ -n "$meta_file" ]; then
    [ -f "$meta_file" ] && [ ! -L "$meta_file" ] && [ -s "$meta_file" ] \
      || die "--meta-file must be a non-empty regular file: ${meta_file}"
    cp "$meta_file" "${dest_dir}/.zed_meta"
    chmod 0644 "${dest_dir}/.zed_meta"
    if [ "$mode" = "zero-source" ]; then
      update_meta_epochs_if_present "${dest_dir}/.zed_meta" "0" "$t1" "$t2"
    else
      update_meta_epochs_if_present "${dest_dir}/.zed_meta" "$t0" "$t1" "$t2"
    fi
  else
    meta_doc_src="$doc_src_dir"
    if [ "$mode" = "full-3tier" ] && [ -z "$meta_doc_src" ]; then
      meta_doc_src="${dest_dir}/src"
    fi
    write_default_meta "${dest_dir}/.zed_meta" "$version" "$target" "$lib_name" "$mode" \
      "$src_count" "$zir_count" "$t0" "$t1" "$t2" "$meta_doc_src" "${dest_dir}/zir"
    chmod 0644 "${dest_dir}/.zed_meta"
  fi

  if [ "$mode" = "full-3tier" ]; then
    stamp_tree_epoch "${dest_dir}/src" "$t0"
  fi
  stamp_tree_epoch "${dest_dir}/zir" "$t1"
  touch_epoch "$t2" "${dest_dir}/${lib_name}"
  touch_epoch "$t2" "${dest_dir}/.zed_meta"
  touch_epoch "$t2" "$dest_dir"

  if [ "$has_base_epoch" -eq 1 ]; then
    cmd_verify --libzed-dir "$dest_dir" --stage-root "$stage_root" --mode "$mode"
  else
    cmd_verify --libzed-dir "$dest_dir" --stage-root "$stage_root" --mode "$mode" --max-epoch "$t2"
  fi
}

cmd_self_test() {
  tmp_root="$(mktemp -d)"
  trap 'rm -rf "$tmp_root"' EXIT INT TERM

  mkdir -p "${tmp_root}/in_src/std" "${tmp_root}/in_zir/std"
  cat >"${tmp_root}/in_src/std/core.zed" <<'EOF'
//! Pure-Zed core standard library module.
/// Returns its integer argument unchanged.
@pure
id(x: int) -> int = x
EOF
  printf 'ZIR_V1_CORE_PAYLOAD\n' >"${tmp_root}/in_zir/std/core.zir"

  for ext in so dylib dll wasm; do
    lib_in="${tmp_root}/libzed.${ext}"
    printf 'LIBZED_BINARY_%s_ZEDM_MARKER\n' "$ext" >"$lib_in"
    stage_dir="${tmp_root}/stage_${ext}"
    mkdir -p "${stage_dir}/bin"
    cmd_stage \
      --stage-root "$stage_dir" \
      --src-dir "${tmp_root}/in_src" \
      --zir-dir "${tmp_root}/in_zir" \
      --lib-file "$lib_in" \
      --version "0.9.1" \
      --target "self-test-${ext}" \
      --base-epoch 1767225600 \
      --step 60 >/dev/null
  done

  # Zero-source stage + verify (with docs harvested from --doc-src-dir, zero src/ shipped)
  zs_stage="${tmp_root}/stage_zero_source"
  mkdir -p "${zs_stage}/bin"
  cmd_stage \
    --zero-source \
    --stage-root "$zs_stage" \
    --doc-src-dir "${tmp_root}/in_src" \
    --zir-dir "${tmp_root}/in_zir" \
    --lib-file "${tmp_root}/libzed.so" \
    --version "0.9.1" \
    --target "self-test-zero-source" \
    --base-epoch 1767225600 \
    --step 60 >/dev/null

  # Negative control 1: equal mtime (src == zir) must fail verify
  touch_epoch 1767225660 "${tmp_root}/stage_so/lib/libzed/src/std/core.zed"
  if ( cmd_verify --libzed-dir "${tmp_root}/stage_so/lib/libzed" ) >/dev/null 2>&1; then
    die "self-test failed: equal src/zir mtime was not rejected"
  fi

  # Repair via stamp and re-verify
  cmd_stamp --libzed-dir "${tmp_root}/stage_so/lib/libzed" --base-epoch 1767225600 --step 60 >/dev/null

  # Negative control 2: missing .zed_meta must fail verify
  rm -f "${tmp_root}/stage_dylib/lib/libzed/.zed_meta"
  if ( cmd_verify --libzed-dir "${tmp_root}/stage_dylib/lib/libzed" ) >/dev/null 2>&1; then
    die "self-test failed: missing .zed_meta was not rejected"
  fi

  # Negative control 3: placeholder docstring in .zed_meta must fail verify
  sed 's/Returns its integer argument unchanged\./TODO: write docs/' \
    "${tmp_root}/stage_dll/lib/libzed/.zed_meta" >"${tmp_root}/bad_doc_meta"
  mv "${tmp_root}/bad_doc_meta" "${tmp_root}/stage_dll/lib/libzed/.zed_meta"
  touch_epoch 1767225720 "${tmp_root}/stage_dll/lib/libzed/.zed_meta"
  if ( cmd_verify --libzed-dir "${tmp_root}/stage_dll/lib/libzed" ) >/dev/null 2>&1; then
    die "self-test failed: placeholder TODO docstring in .zed_meta was not rejected"
  fi

  # Negative control 4: unexpected src/ inside zero-source install must fail verify
  mkdir -p "${zs_stage}/lib/libzed/src"
  if ( cmd_verify --libzed-dir "${zs_stage}/lib/libzed" --zero-source ) >/dev/null 2>&1; then
    die "self-test failed: unexpected src/ in zero-source mode was not rejected"
  fi
  rm -rf "${zs_stage}/lib/libzed/src"

  # Negative control 5: forbidden bin/lib must fail verify
  mkdir -p "${tmp_root}/stage_wasm/bin/lib"
  if ( cmd_verify --libzed-dir "${tmp_root}/stage_wasm/lib/libzed" --stage-root "${tmp_root}/stage_wasm" ) >/dev/null 2>&1; then
    die "self-test failed: forbidden bin/lib under stage-root was not rejected"
  fi

  # Deterministic SOURCE_DATE_EPOCH clamping-safe stamping: T0=SDE-120 < T1=SDE-60 < T2=SDE
  sde_stage="${tmp_root}/stage_sde"
  mkdir -p "${sde_stage}/bin"
  SOURCE_DATE_EPOCH=1767225600 cmd_stage \
    --stage-root "$sde_stage" \
    --src-dir "${tmp_root}/in_src" \
    --zir-dir "${tmp_root}/in_zir" \
    --lib-file "${tmp_root}/libzed.so" \
    --version "0.9.1" \
    --target "self-test-sde" >/dev/null
  sde_src_m="$(get_mtime "${sde_stage}/lib/libzed/src/std/core.zed")"
  sde_zir_m="$(get_mtime "${sde_stage}/lib/libzed/zir/std/core.zir")"
  sde_lib_m="$(get_mtime "${sde_stage}/lib/libzed/libzed.so")"
  sde_meta_m="$(get_mtime "${sde_stage}/lib/libzed/.zed_meta")"
  [ "$sde_src_m" -eq 1767225480 ] || die "self-test SDE src mtime mismatch: ${sde_src_m}"
  [ "$sde_zir_m" -eq 1767225540 ] || die "self-test SDE zir mtime mismatch: ${sde_zir_m}"
  [ "$sde_lib_m" -eq 1767225600 ] || die "self-test SDE lib mtime mismatch: ${sde_lib_m}"
  [ "$sde_meta_m" -eq 1767225600 ] || die "self-test SDE meta mtime mismatch: ${sde_meta_m}"
  if ( cmd_verify --libzed-dir "${sde_stage}/lib/libzed" --max-epoch 1767225599 ) >/dev/null 2>&1; then
    die "self-test failed: --max-epoch did not reject mtime > max-epoch"
  fi

  printf 'PASS: package_libzed_3tier.sh self-test passed (so, dylib, dll, wasm, zero-source, SDE clamping + negative controls)\n'
}

if [ $# -lt 1 ]; then
  usage >&2
  exit 2
fi

subcmd="$1"
shift
case "$subcmd" in
  stage)       cmd_stage "$@" ;;
  stamp)       cmd_stamp "$@" ;;
  verify)      cmd_verify "$@" ;;
  --self-test) cmd_self_test ;;
  -h|--help)   usage ;;
  *)           die "unknown subcommand: ${subcmd}" ;;
esac
