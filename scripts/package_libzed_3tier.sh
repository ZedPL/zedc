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
ZEDC_BIN="${ZEDC_BIN:-${ZED_COMPILER:-}}"
EMBEDDED_META_MIN_FNS=250
EMBEDDED_META_MIN_TYPES=500

die() {
  printf 'ERROR: %s\n' "$*" >&2
  exit 1
}

usage() {
  cat <<'EOF'
Usage:
  package_libzed_3tier.sh stage --stage-root <dir> [--src-dir <dir>] [--doc-src-dir <dir>]
      --zir-dir <dir> --lib-file <file> [--compiler <zedc>]
      [--lib-subdir lib|lib64] [--meta-file <file>] [--mode full-3tier|zero-source] [--zero-source]
      [--version <ver>] [--target <triple>]
      [--source-date-epoch <epoch> | --base-epoch <epoch>] [--step <seconds>]

  package_libzed_3tier.sh stamp --libzed-dir <dir> [--mode full-3tier|zero-source] [--zero-source]
      [--source-date-epoch <epoch> | --base-epoch <epoch>] [--step <seconds>]

  package_libzed_3tier.sh verify --libzed-dir <dir> [--stage-root <dir>]
      [--mode full-3tier|zero-source] [--zero-source] [--require-embedded-meta]
      [--max-epoch <epoch>]

  package_libzed_3tier.sh verify-embedded-meta --lib-file <file>

  package_libzed_3tier.sh --self-test

Epoch modes:
  Default / --source-date-epoch <SDE> (defaults to ${SOURCE_DATE_EPOCH:-1767225600}):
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

# Extracts deterministic doc_module, exports, doc_sym, sig_sym, and (in full-3tier) src_map lines.
# Primary path: invokes `$ZEDC_BIN emit-meta` (or `emit-zir --emit-meta`).
# Offline fallback audit mode: runs a full multi-line, bracket-depth-aware Zed lexer/parser
# capturing multi-line functions, methods, structs, types, unions, and `with taint`/`with units`/
# `with mustConsume` facets (never single-line regex scraping).
emit_meta_symbol_lines() {
  doc_src_dir="$1"
  zir_dir="$2"
  mode="$3"
  out_file="$4"
  compiler_bin="${5:-$ZEDC_BIN}"

  if [ -n "$doc_src_dir" ] && [ -d "$doc_src_dir" ] && [ -n "$compiler_bin" ] && [ -x "$compiler_bin" ]; then
    tmp_comp_out="$(mktemp)"
    if "$compiler_bin" emit-meta --src-dir "$doc_src_dir" --mode "$mode" --out "$tmp_comp_out" >/dev/null 2>&1 \
      && [ -s "$tmp_comp_out" ] && grep -Eq '^exports=[1-9][0-9]*$' "$tmp_comp_out"; then
      mv "$tmp_comp_out" "$out_file"
      return 0
    fi
    if "$compiler_bin" emit-zir --emit-meta --src-dir "$doc_src_dir" --out "$tmp_comp_out" >/dev/null 2>&1 \
      && [ -s "$tmp_comp_out" ] && grep -Eq '^exports=[1-9][0-9]*$' "$tmp_comp_out"; then
      mv "$tmp_comp_out" "$out_file"
      return 0
    fi
    rm -f "$tmp_comp_out"
  fi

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
    command -v node >/dev/null 2>&1 || {
      rm -f "$tmp_list"
      die "ZEDC_BIN (emit-meta) or node is required for multi-line bracket-aware Zed metadata extraction"
    }
    prefix_norm="$(printf '%s' "$doc_src_dir" | sed -e 's#/*$##')/"
    emit_map_flag=0
    if [ "$mode" = "full-3tier" ]; then
      emit_map_flag=1
    fi
    if ! node - "$tmp_list" "$prefix_norm" "$emit_map_flag" "$LEGACY_BRAND" "$out_file" <<'NODE'
const fs = require("fs");

const [listFile, pfx, emitMapArg, brand, outFile] = process.argv.slice(2);
const emitMap = emitMapArg === "1";

function isPlaceholder(d) {
  const l = d.trim().toLowerCase();
  return (
    l.length < 4 ||
    l === "todo" ||
    l === "tbd" ||
    l === "fixme" ||
    l === "wip" ||
    l.startsWith("todo:") ||
    l.startsWith("tbd:") ||
    l.startsWith("fixme:") ||
    l.startsWith("wip:") ||
    l === "..." ||
    l === "<doc>"
  );
}

function hasBrand(s) {
  return brand.length > 0 && s.toLowerCase().includes(brand.toLowerCase());
}

function cleanTaint(t) {
  const c = t.trim().replace(/[ \t"|]+/g, "_");
  return c.length > 0 ? c : "clean";
}

function collapseWs(s) {
  return s.replace(/\s+/g, " ").trim();
}

function isIdentStart(ch) {
  return (ch >= "a" && ch <= "z") || (ch >= "A" && ch <= "Z") || ch === "_";
}

function isIdentPart(ch) {
  return isIdentStart(ch) || (ch >= "0" && ch <= "9");
}

// Lex a Zed source file into tokens while preserving line numbers, doc comments,
// annotations, string literals, and balanced brackets.
function tokenizeZed(src) {
  const toks = [];
  const n = src.length;
  let i = 0;
  let line = 1;

  while (i < n) {
    const ch = src[i];
    if (ch === "\r") {
      i += 1;
      continue;
    }
    if (ch === "\n") {
      toks.push({ kind: "nl", text: "\n", line });
      line += 1;
      i += 1;
      continue;
    }
    if (ch === " " || ch === "\t") {
      i += 1;
      continue;
    }
    // Line comments & doc comments
    if (ch === "/" && i + 1 < n && src[i + 1] === "/") {
      const startLine = line;
      let j = i;
      while (j < n && src[j] !== "\n") j += 1;
      const raw = src.slice(i, j).replace(/\r$/, "");
      if (raw.startsWith("//!")) {
        toks.push({ kind: "mdoc", text: raw.slice(3).trim(), line: startLine });
      } else if (raw.startsWith("///")) {
        toks.push({ kind: "doc", text: raw.slice(3).trim(), line: startLine });
      }
      i = j;
      continue;
    }
    // Nested block comments /* ... */
    if (ch === "/" && i + 1 < n && src[i + 1] === "*") {
      let depth = 1;
      i += 2;
      while (i < n && depth > 0) {
        if (src[i] === "\n") {
          line += 1;
          i += 1;
        } else if (src[i] === "/" && i + 1 < n && src[i + 1] === "*") {
          depth += 1;
          i += 2;
        } else if (src[i] === "*" && i + 1 < n && src[i + 1] === "/") {
          depth -= 1;
          i += 2;
        } else {
          i += 1;
        }
      }
      continue;
    }
    // String literal
    if (ch === '"') {
      const startLine = line;
      let j = i + 1;
      while (j < n) {
        if (src[j] === "\\" && j + 1 < n) {
          if (src[j + 1] === "\n") line += 1;
          j += 2;
          continue;
        }
        if (src[j] === "\n") line += 1;
        if (src[j] === '"') {
          j += 1;
          break;
        }
        j += 1;
      }
      toks.push({ kind: "str", text: src.slice(i, j), line: startLine });
      i = j;
      continue;
    }
    // Char literal
    if (ch === "'") {
      const startLine = line;
      let j = i + 1;
      while (j < n && src[j] !== "\n") {
        if (src[j] === "\\" && j + 1 < n) {
          j += 2;
          continue;
        }
        if (src[j] === "'") {
          j += 1;
          break;
        }
        j += 1;
      }
      toks.push({ kind: "str", text: src.slice(i, j), line: startLine });
      i = j;
      continue;
    }
    // Two-character operators
    if (ch === "-" && i + 1 < n && src[i + 1] === ">") {
      toks.push({ kind: "op", text: "->", line });
      i += 2;
      continue;
    }
    if (ch === ":" && i + 1 < n && src[i + 1] === ":") {
      toks.push({ kind: "op", text: "::", line });
      i += 2;
      continue;
    }
    if (ch === "=" && i + 1 < n && src[i + 1] === ">") {
      toks.push({ kind: "op", text: "=>", line });
      i += 2;
      continue;
    }
    // Identifiers & keywords
    if (isIdentStart(ch)) {
      const startLine = line;
      let j = i + 1;
      while (j < n && isIdentPart(src[j])) j += 1;
      toks.push({ kind: "id", text: src.slice(i, j), line: startLine });
      i = j;
      continue;
    }
    // Numbers
    if (ch >= "0" && ch <= "9") {
      const startLine = line;
      let j = i + 1;
      while (j < n && (isIdentPart(src[j]) || src[j] === ".")) j += 1;
      toks.push({ kind: "num", text: src.slice(i, j), line: startLine });
      i = j;
      continue;
    }
    // Single punctuation / operator
    toks.push({ kind: "punc", text: ch, line });
    i += 1;
  }
  return toks;
}

function nextNonNl(toks, idx) {
  let i = idx;
  while (i < toks.length && toks[i].kind === "nl") i += 1;
  return i;
}

function skipBalanced(toks, idx, openCh, closeCh) {
  let depth = 0;
  let i = idx;
  while (i < toks.length) {
    const t = toks[i].text;
    if (t === openCh) depth += 1;
    else if (t === closeCh) {
      depth -= 1;
      if (depth === 0) return i + 1;
    }
    i += 1;
  }
  return i;
}

function renderToks(toks, start, end) {
  const parts = [];
  for (let i = start; i < end && i < toks.length; i += 1) {
    const tk = toks[i];
    if (tk.kind === "nl" || tk.kind === "doc" || tk.kind === "mdoc") continue;
    parts.push(tk.text);
  }
  return collapseWs(
    parts
      .join(" ")
      .replace(/ \( /g, "(")
      .replace(/ \)/g, ")")
      .replace(/\( /g, "(")
      .replace(/ \[ /g, "[")
      .replace(/ \]/g, "]")
      .replace(/\[ /g, "[")
      .replace(/ ,/g, ",")
      .replace(/ :/g, ":")
      .replace(/ \. /g, ".")
      .replace(/ :: /g, "::")
      .replace(/\|/g, "/")
  );
}

// Extract taint/units/mustConsume facets from `with ...` clauses in a signature slice.
function extractWithFacets(toks, start, end) {
  let taint = "";
  const facets = [];
  for (let i = start; i < end && i < toks.length; i += 1) {
    if (toks[i].kind === "id" && toks[i].text === "with") {
      let j = nextNonNl(toks, i + 1);
      while (j < end) {
        if (toks[j].kind === "id") {
          const kw = toks[j].text;
          if (kw === "taint" || kw === "units" || kw === "mustConsume" || kw === "must_consume") {
            let k = nextNonNl(toks, j + 1);
            let facetEnd = k;
            if (k < end && toks[k].text === "(") {
              facetEnd = skipBalanced(toks, k, "(", ")");
              if (kw === "taint" && taint === "") {
                const inner = renderToks(toks, k + 1, facetEnd - 1).replace(/^"|"$/g, "");
                taint = cleanTaint(inner);
              }
            }
            facets.push(renderToks(toks, j, facetEnd));
            j = nextNonNl(toks, facetEnd);
            if (j < end && toks[j].text === ",") {
              j = nextNonNl(toks, j + 1);
              continue;
            }
            continue;
          }
        }
        break;
      }
    }
  }
  return { taint, facets };
}

const files = fs
  .readFileSync(listFile, "utf8")
  .split(/\r?\n/)
  .map((x) => x.trim())
  .filter(Boolean);

let mdoc = "";
const seenAll = new Set();
const entries = [];
let fnCount = 0;
let typeCount = 0;
let structCount = 0;

function recordEntry(sym, docText, fallbackDoc, taintVal, blkVal, sigStr, rel, lineNo, kind) {
  if (!sym || seenAll.has(sym)) return;
  seenAll.add(sym);
  const cleanDoc =
    docText && !isPlaceholder(docText) && !hasBrand(docText)
      ? collapseWs(docText).replace(/\|/g, "/")
      : fallbackDoc;
  entries.push({
    sym,
    doc: cleanDoc,
    taint: taintVal || "clean",
    blk: blkVal || "non_blocking",
    sig: sigStr,
    rel,
    line: lineNo,
    kind,
  });
  if (kind === "fn" || kind === "method") fnCount += 1;
  else if (kind === "struct") structCount += 1;
  else typeCount += 1;
}

for (const fname of files) {
  const src = fs.readFileSync(fname, "utf8");
  let rel = fname;
  if (rel.startsWith(pfx)) rel = rel.slice(pfx.length);
  let curMod = rel.replace(/\.zed$/, "").replace(/\//g, ".");

  const toks = tokenizeZed(src);
  let i = 0;
  let doc = "";
  let taint = "";
  let blk = "";
  let implType = "";
  let implDepth = -1;
  let braceDepth = 0;

  while (i < toks.length) {
    const tk = toks[i];

    if (tk.kind === "nl") {
      i += 1;
      continue;
    }
    if (tk.kind === "mdoc") {
      if (mdoc === "" && !isPlaceholder(tk.text) && !hasBrand(tk.text)) {
        mdoc = tk.text;
      }
      i += 1;
      continue;
    }
    if (tk.kind === "doc") {
      if (tk.text.length > 0) {
        doc = doc === "" ? tk.text : `${doc} ${tk.text}`;
      }
      i += 1;
      continue;
    }

    // Track closing braces (and exit impl blocks)
    if (tk.text === "}") {
      if (braceDepth > 0) braceDepth -= 1;
      if (implDepth >= 0 && braceDepth < implDepth) {
        implType = "";
        implDepth = -1;
      }
      doc = "";
      taint = "";
      blk = "";
      i += 1;
      continue;
    }
    if (tk.text === "{") {
      braceDepth += 1;
      i += 1;
      continue;
    }

    const atDeclLevel = braceDepth === 0 || (implDepth >= 0 && braceDepth === implDepth);
    if (!atDeclLevel) {
      i += 1;
      continue;
    }

    // Annotations: @taint(...), @blocking, @mayBlock, @nonBlocking, @pure, etc.
    if (tk.text === "@") {
      const nextIdx = i + 1;
      if (nextIdx < toks.length && toks[nextIdx].kind === "id") {
        const aname = toks[nextIdx].text;
        let endAnn = nextIdx + 1;
        if (endAnn < toks.length && toks[endAnn].text === "(") {
          const afterParen = skipBalanced(toks, endAnn, "(", ")");
          if (aname === "taint") {
            const inner = renderToks(toks, endAnn + 1, afterParen - 1).replace(/^"|"$/g, "");
            taint = cleanTaint(inner);
          }
          endAnn = afterParen;
        }
        if (aname === "blocking") blk = "blocking";
        else if (aname === "mayBlock" || aname === "may_block") blk = "may_block";
        else if (aname === "nonBlocking" || aname === "non_blocking") blk = "non_blocking";
        i = endAnn;
        continue;
      }
      i += 1;
      continue;
    }

    // module <name>
    if (braceDepth === 0 && tk.kind === "id" && tk.text === "module") {
      let j = nextNonNl(toks, i + 1);
      const mparts = [];
      while (j < toks.length && (toks[j].kind === "id" || toks[j].text === ".")) {
        mparts.push(toks[j].text);
        j += 1;
      }
      if (mparts.length > 0) curMod = mparts.join("");
      doc = "";
      taint = "";
      blk = "";
      i = j;
      continue;
    }

    // Skip `local` declarations completely (including multi-line bodies)
    if (tk.kind === "id" && tk.text === "local") {
      doc = "";
      taint = "";
      blk = "";
      let j = i + 1;
      while (j < toks.length) {
        if (toks[j].text === "{") {
          j = skipBalanced(toks, j, "{", "}");
          break;
        }
        if (toks[j].text === ";") {
          j += 1;
          break;
        }
        if (toks[j].text === "(") {
          j = skipBalanced(toks, j, "(", ")");
          continue;
        }
        if (toks[j].text === "[") {
          j = skipBalanced(toks, j, "[", "]");
          continue;
        }
        j += 1;
      }
      i = j;
      continue;
    }

    // Skip `import` / `PortCaps`
    if (tk.kind === "id" && (tk.text === "import" || tk.text === "PortCaps")) {
      doc = "";
      taint = "";
      blk = "";
      let j = i + 1;
      while (j < toks.length && toks[j].text !== ";" && toks[j].kind !== "nl") {
        if (toks[j].text === "{") j = skipBalanced(toks, j, "{", "}");
        else if (toks[j].text === "[") j = skipBalanced(toks, j, "[", "]");
        else j += 1;
      }
      i = j + 1;
      continue;
    }

    // `impl TypeName { ... }` block for methods
    if (braceDepth === 0 && tk.kind === "id" && tk.text === "impl") {
      let j = nextNonNl(toks, i + 1);
      if (j < toks.length && toks[j].kind === "id") {
        const tyName = toks[j].text;
        j += 1;
        while (j < toks.length && toks[j].text !== "{" && toks[j].text !== ";") {
          if (toks[j].text === "[") j = skipBalanced(toks, j, "[", "]");
          else j += 1;
        }
        if (j < toks.length && toks[j].text === "{") {
          implType = tyName;
          braceDepth += 1;
          implDepth = braceDepth;
          i = j + 1;
          doc = "";
          taint = "";
          blk = "";
          continue;
        }
      }
      i = j;
      continue;
    }

    // Public `struct Name[T] ... { ... }`
    if (braceDepth === 0 && tk.kind === "id" && tk.text === "struct") {
      const declLine = tk.line;
      let j = nextNonNl(toks, i + 1);
      if (j < toks.length && toks[j].kind === "id") {
        const sname = toks[j].text;
        let k = nextNonNl(toks, j + 1);
        if (k < toks.length && toks[k].text === "[") {
          k = skipBalanced(toks, k, "[", "]");
        }
        // Scan until '{' or ';' capturing any `with ...` clauses
        let hdrEnd = k;
        while (hdrEnd < toks.length && toks[hdrEnd].text !== "{" && toks[hdrEnd].text !== ";") {
          if (toks[hdrEnd].text === "(") hdrEnd = skipBalanced(toks, hdrEnd, "(", ")");
          else if (toks[hdrEnd].text === "[") hdrEnd = skipBalanced(toks, hdrEnd, "[", "]");
          else hdrEnd += 1;
        }
        const wf = extractWithFacets(toks, k, hdrEnd);
        const effTaint = taint || wf.taint || "clean";
        const hdrSig = renderToks(toks, i, hdrEnd);
        const sym = curMod ? `${curMod}.${sname}` : sname;
        recordEntry(
          sym,
          doc,
          `Exported libzed struct ${sname} from ${rel}.`,
          effTaint,
          blk || "non_blocking",
          `${hdrSig} : struct`,
          rel,
          declLine,
          "struct"
        );
        if (hdrEnd < toks.length && toks[hdrEnd].text === "{") {
          i = skipBalanced(toks, hdrEnd, "{", "}");
        } else {
          i = hdrEnd + 1;
        }
        doc = "";
        taint = "";
        blk = "";
        continue;
      }
    }

    // Public `type Name[T] = ...` or `union Name[T] = ...`
    if (braceDepth === 0 && tk.kind === "id" && (tk.text === "type" || tk.text === "union")) {
      const kw = tk.text;
      const declLine = tk.line;
      let j = nextNonNl(toks, i + 1);
      if (j < toks.length && toks[j].kind === "id") {
        const tname = toks[j].text;
        let k = nextNonNl(toks, j + 1);
        let pDepth = 0;
        let bDepth = 0;
        let cDepth = 0;
        while (k < toks.length) {
          const tt = toks[k].text;
          if (tt === "(") pDepth += 1;
          else if (tt === ")" && pDepth > 0) pDepth -= 1;
          else if (tt === "[") bDepth += 1;
          else if (tt === "]" && bDepth > 0) bDepth -= 1;
          else if (tt === "{") cDepth += 1;
          else if (tt === "}" && cDepth > 0) cDepth -= 1;
          else if (pDepth === 0 && bDepth === 0 && cDepth === 0 && tt === ";") {
            break;
          }
          k += 1;
        }
        const wf = extractWithFacets(toks, j + 1, k);
        const effTaint = taint || wf.taint || "clean";
        const sigRaw = renderToks(toks, i, Math.min(k, i + 64));
        const sigClean = sigRaw.includes(":") ? sigRaw : `${sigRaw} : ${kw}`;
        const sym = curMod ? `${curMod}.${tname}` : tname;
        recordEntry(
          sym,
          doc,
          `Exported libzed ${kw} ${tname} from ${rel}.`,
          effTaint,
          blk || "non_blocking",
          sigClean,
          rel,
          declLine,
          kw
        );
        i = k < toks.length ? k + 1 : k;
        doc = "";
        taint = "";
        blk = "";
        continue;
      }
    }

    // Public function or method:
    //   [fn|method] [Type(.|::)]name[generics](params...) -> ret [with ...] ({|=)
    let fnStart = i;
    let isExplicitMethod = false;
    if (tk.kind === "id" && (tk.text === "fn" || tk.text === "method")) {
      if (tk.text === "method") isExplicitMethod = true;
      fnStart = nextNonNl(toks, i + 1);
    }

    if (fnStart < toks.length && toks[fnStart].kind === "id") {
      const firstId = toks[fnStart].text;
      if (
        firstId !== "main" &&
        firstId !== "if" &&
        firstId !== "match" &&
        firstId !== "loop" &&
        firstId !== "while" &&
        firstId !== "for" &&
        firstId !== "return"
      ) {
        let cur = fnStart + 1;
        let fullName = firstId;
        let isMethod = isExplicitMethod || implType.length > 0;
        if (implType.length > 0) {
          fullName = `${implType}.${firstId}`;
        } else if (
          cur + 1 < toks.length &&
          (toks[cur].text === "." || toks[cur].text === "::") &&
          toks[cur + 1].kind === "id"
        ) {
          fullName = `${firstId}.${toks[cur + 1].text}`;
          isMethod = true;
          cur += 2;
        }
        cur = nextNonNl(toks, cur);
        if (cur < toks.length && toks[cur].text === "[") {
          cur = skipBalanced(toks, cur, "[", "]");
          cur = nextNonNl(toks, cur);
        }
        if (cur < toks.length && toks[cur].text === "(") {
          const afterParams = skipBalanced(toks, cur, "(", ")");
          const afterParamsNonNl = nextNonNl(toks, afterParams);
          if (afterParamsNonNl < toks.length && toks[afterParamsNonNl].text === "->") {
            // Scan return type + optional `with taint/units/mustConsume` until `{` or `=` or `;` at depth 0
            let sigEnd = afterParamsNonNl + 1;
            let pD = 0;
            let bD = 0;
            while (sigEnd < toks.length) {
              const tt = toks[sigEnd].text;
              if (tt === "(") pD += 1;
              else if (tt === ")" && pD > 0) pD -= 1;
              else if (tt === "[") bD += 1;
              else if (tt === "]" && bD > 0) bD -= 1;
              else if (pD === 0 && bD === 0 && (tt === "{" || tt === "=" || tt === ";")) {
                break;
              }
              sigEnd += 1;
            }
            const wf = extractWithFacets(toks, afterParamsNonNl + 1, sigEnd);
            const effTaint = taint || wf.taint || "clean";
            const sigStr = renderToks(toks, fnStart, sigEnd);
            const sym = curMod ? `${curMod}.${fullName}` : fullName;
            recordEntry(
              sym,
              doc,
              `Exported libzed ${isMethod ? "method" : "function"} ${fullName} from ${rel}.`,
              effTaint,
              blk || "non_blocking",
              sigStr,
              rel,
              toks[fnStart].line,
              isMethod ? "method" : "fn"
            );
            // Advance past function body cleanly
            if (sigEnd < toks.length && toks[sigEnd].text === "{") {
              i = skipBalanced(toks, sigEnd, "{", "}");
            } else if (sigEnd < toks.length && toks[sigEnd].text === "=") {
              let bScan = sigEnd + 1;
              let bp = 0;
              let bb = 0;
              let bc = 0;
              while (bScan < toks.length) {
                const tt = toks[bScan].text;
                if (tt === "(") bp += 1;
                else if (tt === ")" && bp > 0) bp -= 1;
                else if (tt === "[") bb += 1;
                else if (tt === "]" && bb > 0) bb -= 1;
                else if (tt === "{") bc += 1;
                else if (tt === "}" && bc > 0) bc -= 1;
                else if (bp === 0 && bb === 0 && bc === 0 && tt === ";") {
                  bScan += 1;
                  break;
                }
                bScan += 1;
              }
              i = bScan;
            } else {
              i = sigEnd + 1;
            }
            doc = "";
            taint = "";
            blk = "";
            continue;
          }
        }
      }
    }

    // Any other top-level token resets doc/annotation accumulator when not part of a declaration
    doc = "";
    taint = "";
    blk = "";
    i += 1;
  }
}

if (entries.length === 0) {
  console.error("ERROR: multi-line Zed parser extracted 0 exported symbols from .zed sources");
  process.exit(1);
}

const outLines = [];
outLines.push(`doc_module=${mdoc || "Deterministic pure-Zed standard library package (libzed)."}`);
outLines.push(`exports=${entries.length}`);
outLines.push(`fn_exports=${fnCount}`);
outLines.push(`struct_exports=${structCount}`);
outLines.push(`type_exports=${typeCount}`);
for (const e of entries) {
  outLines.push(`doc_sym=${e.sym} | ${e.doc}`);
  outLines.push(`sig_sym=${e.sym} | ${e.taint} | ${e.blk} | ${e.sig}`);
  if (emitMap) {
    outLines.push(`src_map=${e.sym} | ${e.rel} | ${e.line}`);
  }
}
fs.writeFileSync(outFile, outLines.join("\n") + "\n", "utf8");
NODE
    then
      rm -f "$tmp_list"
      die "failed to extract .zed_meta symbol table from ${doc_src_dir}"
    fi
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
      if (n == 0) {
        exit 1
      }
      print "doc_module=Deterministic zero-source pure-Zed standard library package (libzed)."
      print "exports=" n
      for (i = 1; i <= n; i++) {
        sym = "libzed." mods[i]
        print "doc_sym=" sym " | Pre-compiled zero-source ZIR library module " rels[i] "."
        print "sig_sym=" sym " | clean | non_blocking | module_init() -> int"
      }
    }
  ' >"$out_file" || die "zero-source fallback found no .zir modules in ${zir_dir}"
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
  compiler_bin="${4:-$ZEDC_BIN}"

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
  emit_meta_symbol_lines "$doc_src_dir" "$zir_dir" "$mode" "$tmp_syms" "$compiler_bin"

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

# Hardened fail-closed verifier for embedded `.zed_meta` (`ZMET\x00\x01`) sections across
# ELF64 (`.zed_meta`), Mach-O 64 (`__ZED,__zed_meta`), PE/COFF (`.zedmeta`), and Wasm (`zed_meta`).
# Enforces:
#   1. Real binary container with canonical `.zed_meta` section present
#   2. Exact `ZMET\x00\x01` header + valid dual-lane 64-bit FNV-1a integrity checksum
#   3. Full structural decode with >= 250 public functions AND >= 500 structs/types
verify_embedded_meta() {
  lib_path="$1"
  min_fns="${2:-$EMBEDDED_META_MIN_FNS}"
  min_types="${3:-$EMBEDDED_META_MIN_TYPES}"
  [ -f "$lib_path" ] && [ ! -L "$lib_path" ] && [ -s "$lib_path" ] \
    || die "Tier 3 binary missing or empty: ${lib_path}"
  command -v node >/dev/null 2>&1 \
    || die "node is required for fail-closed ZMET\\x00\\x01 embedded metadata verification"

  if ! node - "$lib_path" "$min_fns" "$min_types" <<'NODE'
const fs = require("fs");

const [libPath, minFnsArg, minTypesArg] = process.argv.slice(2);
const minFns = Number(minFnsArg);
const minTypes = Number(minTypesArg);
const buf = fs.readFileSync(libPath);

function fail(msg) {
  console.error(`verify_embedded_meta: ${msg}`);
  process.exit(1);
}

function readCString(b, off, maxEnd) {
  let end = off;
  while (end < maxEnd && b[end] !== 0) end += 1;
  return b.subarray(off, end).toString("utf8");
}

function extractElf64Section(b) {
  if (b.length < 64) fail("truncated ELF64 header");
  if (b[4] !== 2 || b[5] !== 1) fail("expected 64-bit little-endian ELF64");
  const shoff = Number(b.readBigUInt64LE(40));
  const shentsize = b.readUInt16LE(58);
  const shnum = b.readUInt16LE(60);
  const shstrndx = b.readUInt16LE(62);
  if (shoff === 0 || shnum === 0 || shentsize < 64 || shstrndx >= shnum) {
    fail("ELF64 binary missing section header table");
  }
  const strShOff = shoff + shstrndx * shentsize;
  if (strShOff + 64 > b.length) fail("ELF64 shstrtab header out of bounds");
  const strOff = Number(b.readBigUInt64LE(strShOff + 24));
  const strSize = Number(b.readBigUInt64LE(strShOff + 32));
  if (strOff + strSize > b.length) fail("ELF64 shstrtab data out of bounds");

  for (let i = 0; i < shnum; i += 1) {
    const off = shoff + i * shentsize;
    if (off + 64 > b.length) fail("ELF64 section header out of bounds");
    const nameOff = b.readUInt32LE(off);
    if (nameOff >= strSize) continue;
    const name = readCString(b, strOff + nameOff, strOff + strSize);
    if (name === ".zed_meta") {
      const secOff = Number(b.readBigUInt64LE(off + 24));
      const secSz = Number(b.readBigUInt64LE(off + 32));
      if (secOff + secSz > b.length) fail("ELF64 .zed_meta section out of bounds");
      return b.subarray(secOff, secOff + secSz);
    }
  }
  fail("ELF64 binary missing required .zed_meta section");
}

function extractMacho64Section(b) {
  if (b.length < 32) fail("truncated Mach-O 64 header");
  const ncmds = b.readUInt32LE(16);
  let off = 32;
  for (let i = 0; i < ncmds; i += 1) {
    if (off + 8 > b.length) fail("Mach-O load command out of bounds");
    const cmd = b.readUInt32LE(off);
    const cmdsize = b.readUInt32LE(off + 4);
    if (cmdsize < 8 || off + cmdsize > b.length) fail("invalid Mach-O load command size");
    if (cmd === 0x19 && cmdsize >= 72) {
      const nsects = b.readUInt32LE(off + 64);
      let soff = off + 72;
      for (let s = 0; s < nsects; s += 1) {
        if (soff + 80 > off + cmdsize) fail("Mach-O section header out of bounds");
        const sectname = readCString(b, soff, soff + 16);
        const segname = readCString(b, soff + 16, soff + 32);
        if (sectname === "__zed_meta" && (segname === "__ZED" || segname === "__ZEDMETA")) {
          const secSz = Number(b.readBigUInt64LE(soff + 40));
          const secOff = b.readUInt32LE(soff + 48);
          if (secOff + secSz > b.length) fail("Mach-O __zed_meta section out of bounds");
          return b.subarray(secOff, secOff + secSz);
        }
        soff += 80;
      }
    }
    off += cmdsize;
  }
  fail("Mach-O 64 binary missing required __ZED,__zed_meta section");
}

function extractPeSection(b) {
  if (b.length < 64) fail("truncated PE/DOS header");
  const peOff = b.readUInt32LE(60);
  if (peOff + 24 > b.length || !b.subarray(peOff, peOff + 4).equals(Buffer.from([0x50, 0x45, 0x00, 0x00]))) {
    fail("invalid PE signature");
  }
  const numSecs = b.readUInt16LE(peOff + 6);
  const optSize = b.readUInt16LE(peOff + 20);
  let off = peOff + 24 + optSize;
  for (let i = 0; i < numSecs; i += 1) {
    if (off + 40 > b.length) fail("PE section header out of bounds");
    const name = readCString(b, off, off + 8);
    if (name === ".zedmeta" || name === ".zed_meta") {
      const vsize = b.readUInt32LE(off + 8);
      const rawSz = b.readUInt32LE(off + 16);
      const rawPtr = b.readUInt32LE(off + 20);
      const sz = vsize > 0 && vsize < rawSz ? vsize : rawSz;
      if (rawPtr + sz > b.length) fail("PE .zedmeta section out of bounds");
      return b.subarray(rawPtr, rawPtr + sz);
    }
    off += 40;
  }
  fail("PE/COFF binary missing required .zedmeta section");
}

function readUleb128(b, pos) {
  let result = 0;
  let shift = 0;
  let i = pos;
  while (i < b.length) {
    const byte = b[i];
    i += 1;
    result |= (byte & 0x7f) << shift;
    if ((byte & 0x80) === 0) return [result >>> 0, i];
    shift += 7;
    if (shift > 35) fail("ULEB128 overflow in Wasm binary");
  }
  fail("truncated ULEB128 in Wasm binary");
}

function extractWasmSection(b) {
  let pos = 8;
  while (pos < b.length) {
    const secId = b[pos];
    pos += 1;
    const [secLen, afterLen] = readUleb128(b, pos);
    pos = afterLen;
    if (pos + secLen > b.length) fail("truncated Wasm section");
    if (secId === 0) {
      const [nameLen, afterNameLen] = readUleb128(b, pos);
      if (afterNameLen + nameLen > pos + secLen) fail("truncated Wasm custom section name");
      const name = b.subarray(afterNameLen, afterNameLen + nameLen).toString("utf8");
      if (name === "zed_meta" || name === ".zed_meta") {
        return b.subarray(afterNameLen + nameLen, pos + secLen);
      }
    }
    pos += secLen;
  }
  fail("Wasm binary missing required zed_meta custom section");
}

function extractSection(b) {
  if (b.length >= 4 && b[0] === 0x7f && b[1] === 0x45 && b[2] === 0x4c && b[3] === 0x46) {
    return extractElf64Section(b);
  }
  if (b.length >= 4 && b.readUInt32LE(0) === 0xfeedfacf) {
    return extractMacho64Section(b);
  }
  if (b.length >= 2 && b[0] === 0x4d && b[1] === 0x5a) {
    return extractPeSection(b);
  }
  if (b.length >= 8 && b.subarray(0, 8).equals(Buffer.from([0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00]))) {
    return extractWasmSection(b);
  }
  fail(`unrecognized binary container (must be ELF64, Mach-O 64, PE/COFF, or Wasm with .zed_meta section): ${libPath}`);
}

function fnvMix(lo0, hi0, bytes) {
  let lo = BigInt(lo0);
  let hi = BigInt(hi0);
  const primeLo = 16777619n;
  const primeHi = 16777651n;
  const mask = 0xffffffffn;
  for (let i = 0; i < bytes.length; i += 1) {
    const b = BigInt(bytes[i]);
    lo = (lo * primeLo + b + 1n) & mask;
    hi = (hi * primeHi + b * 3n + 7n) & mask;
  }
  return [Number(lo), Number(hi)];
}

const sec = extractSection(buf);
if (sec.length < 20) {
  fail(`embedded .zed_meta section too short (${sec.length} bytes < 20-byte ZMET header)`);
}
if (sec[0] !== 0x5a || sec[1] !== 0x4d || sec[2] !== 0x45 || sec[3] !== 0x54) {
  fail("embedded .zed_meta section missing ZMET magic");
}
if (sec[4] !== 0x00 || sec[5] !== 0x01) {
  fail(`unsupported .zed_meta ZMET version ${sec[4]}.${sec[5]} (expected 0.1)`);
}
const payloadLen = sec.readUInt32LE(8);
if (payloadLen === 0 || 20 + payloadLen > sec.length) {
  fail(`invalid ZMET payload_len=${payloadLen} for section size ${sec.length}`);
}
const wantLo = sec.readUInt32LE(12);
const wantHi = sec.readUInt32LE(16);
const payload = sec.subarray(20, 20 + payloadLen);
const [lo1, hi1] = fnvMix(2166136261, 1469598103, sec.subarray(0, 12));
const [gotLo, gotHi] = fnvMix(lo1, hi1, payload);
if (gotLo !== wantLo || gotHi !== wantHi) {
  fail(`ZMET FNV-1a checksum mismatch (expected ${wantLo}:${wantHi}, got ${gotLo}:${gotHi})`);
}

// Strictly decode ZMET\x00\x01 payload matching zabi_zed_meta_codec.zed byte-for-byte.
let pos = 0;
function need(n) {
  if (pos + n > payload.length) fail(`truncated ZMET payload at offset ${pos} (need ${n} bytes)`);
}
function decU8() { need(1); const v = payload[pos]; pos += 1; return v; }
function decU32() { need(4); const v = payload.readUInt32LE(pos); pos += 4; return v; }
function decU64() { need(8); const v = payload.readBigUInt64LE(pos); pos += 8; return v; }
function decBool() {
  const v = decU8();
  if (v > 1) fail(`invalid ZMET boolean byte ${v} at offset ${pos - 1}`);
  return v === 1;
}
function decStr() {
  const len = decU32();
  need(len);
  const s = payload.subarray(pos, pos + len).toString("utf8");
  pos += len;
  return s;
}
function decStrs() {
  const n = decU32();
  for (let i = 0; i < n; i += 1) decStr();
  return n;
}
function decSpan() {
  const has = decBool();
  if (has) {
    decStr();
    decU32(); decU32(); decU32(); decU32();
  }
}
function decUnit() {
  decStr();
  const prec = decU8();
  const ord = decU8();
  if (prec > 5 || ord > 2) fail(`invalid ZMET unit precision/order (${prec}/${ord})`);
  decStrs();
}
function decRes() {
  decBool();
  decStr();
  decStr();
}

const modName = decStr();
const abiVer = decU32();
decU64(); // perceus_layout_hash
decStr(); // module_doc
decStrs(); // port_caps
decStrs(); // grants

const fnsCount = decU32();
for (let i = 0; i < fnsCount; i += 1) {
  decStr(); // name
  decStr(); // zabi_sym
  const vis = decU8();
  if (vis > 1) fail(`invalid ZMET fn visibility ${vis}`);
  decU64(); // perceus_borrow_mask
  decStrs(); // generics
  const paramsCount = decU32();
  for (let j = 0; j < paramsCount; j += 1) {
    decStr(); decStr(); decStr(); decStr();
    decStrs();
    decUnit();
  }
  decStr(); // ret_ty
  decUnit(); // ret_unit
  decStrs(); // failure_atoms
  decStrs(); // taint_labels
  const blk = decU8();
  if (blk > 2) fail(`invalid ZMET blocking lattice tag ${blk}`);
  decStrs(); // port_caps
  decStrs(); // grants
  decRes(); // resource
  decU8(); // amask
  decStr(); // doc
  decSpan(); // span
}

const typesCount = decU32();
for (let i = 0; i < typesCount; i += 1) {
  decStr(); // name
  decStrs(); // generics
  decStr(); // target_ty
  decUnit();
  decRes();
  decStr(); // doc
  decSpan();
}

const structsCount = decU32();
for (let i = 0; i < structsCount; i += 1) {
  decStr(); // name
  decStrs(); // generics
  const fieldsCount = decU32();
  for (let j = 0; j < fieldsCount; j += 1) {
    decStr(); decStr(); decStr();
    decUnit();
    decStrs();
  }
  decRes();
  decStr(); // doc
  decSpan();
}

const unionsCount = decU32();
for (let i = 0; i < unionsCount; i += 1) {
  decStr(); // name
  decStrs(); // generics
  decStrs(); // variants
  decStrs(); // atoms
  decStr(); // doc
  decSpan();
}

const constsCount = decU32();
for (let i = 0; i < constsCount; i += 1) {
  decStr(); decStr(); decStr();
  decUnit();
  decStrs();
  decStr();
  decSpan();
}

if (pos !== payload.length) {
  fail(`trailing unread bytes in ZMET payload (decoded=${pos}, payload_len=${payload.length})`);
}

const totalTypesAndStructs = structsCount + typesCount;
if (fnsCount < minFns) {
  fail(`embedded .zed_meta has insufficient public functions: ${fnsCount} < required ${minFns} (module=${modName})`);
}
if (totalTypesAndStructs < minTypes) {
  fail(`embedded .zed_meta has insufficient structs/types: ${totalTypesAndStructs} (structs=${structsCount}, types=${typesCount}) < required ${minTypes} (module=${modName})`);
}

console.log(
  `OK: embedded .zed_meta verified (module=${modName}, abi=${abiVer}, fns=${fnsCount}, structs=${structsCount}, types=${typesCount}, unions=${unionsCount}, consts=${constsCount})`
);
NODE
  then
    die "Tier 3 binary failed fail-closed .zed_meta (ZMET\\x00\\x01) verification: ${lib_path}"
  fi
}

cmd_verify_embedded_meta() {
  lib_file=""
  min_fns="$EMBEDDED_META_MIN_FNS"
  min_types="$EMBEDDED_META_MIN_TYPES"
  while [ $# -gt 0 ]; do
    case "$1" in
      --lib-file)
        [ $# -ge 2 ] || die "--lib-file requires a value"
        lib_file="$2"
        shift 2
        ;;
      --min-fns)
        [ $# -ge 2 ] || die "--min-fns requires a value"
        is_uint "$2" || die "--min-fns must be a non-negative integer: $2"
        min_fns="$2"
        shift 2
        ;;
      --min-types)
        [ $# -ge 2 ] || die "--min-types requires a value"
        is_uint "$2" || die "--min-types must be a non-negative integer: $2"
        min_types="$2"
        shift 2
        ;;
      *)
        if [ -z "$lib_file" ]; then
          lib_file="$1"
          shift
        else
          die "unknown option for verify-embedded-meta: $1"
        fi
        ;;
    esac
  done
  [ -n "$lib_file" ] || die "verify-embedded-meta requires --lib-file <file>"
  verify_embedded_meta "$lib_file" "$min_fns" "$min_types"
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
  min_fns="$EMBEDDED_META_MIN_FNS"
  min_types="$EMBEDDED_META_MIN_TYPES"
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
      --min-fns)
        [ $# -ge 2 ] || die "--min-fns requires a value"
        is_uint "$2" || die "--min-fns must be a non-negative integer: $2"
        min_fns="$2"
        shift 2
        ;;
      --min-types)
        [ $# -ge 2 ] || die "--min-types requires a value"
        is_uint "$2" || die "--min-types must be a non-negative integer: $2"
        min_types="$2"
        shift 2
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
    verify_embedded_meta "$lib_path" "$min_fns" "$min_types" || exit 1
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
  compiler_bin="$ZEDC_BIN"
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
      --compiler)
        [ $# -ge 2 ] || die "--compiler requires a value"
        compiler_bin="$2"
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
      "$src_count" "$zir_count" "$t0" "$t1" "$t2" "$meta_doc_src" "${dest_dir}/zir" "$compiler_bin"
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

/// Immutable point struct with unit facet.
struct Point {
  x: int,
  y: int,
}

/// Type alias for distance values.
type Distance = int;

/// Returns its integer argument unchanged.
@pure
id(x: int) -> int = x;

/// Multi-line signature with taint, units, and mustConsume facets.
add_checked(
  a: int,
  b: int,
) -> int with taint("user_input"), units(meters), mustConsume(close_handle) {
  a + b
}

/// Method on Point computing Manhattan norm.
Point.norm(self: Point) -> int = self.x + self.y;
EOF
  printf 'ZIR_V1_CORE_PAYLOAD\n' >"${tmp_root}/in_zir/std/core.zir"

  for ext in so dylib dll wasm; do
    lib_in="${tmp_root}/libzed.${ext}"
    printf 'LIBZED_BINARY_%s_PLACEHOLDER\n' "$ext" >"$lib_in"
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

  # Verify multi-line parser captured struct, type, single-line fn, multi-line fn + facets, and method
  grep -Fq 'sig_sym=std.core.Point |' "${tmp_root}/stage_so/lib/libzed/.zed_meta" \
    || die "self-test failed: struct std.core.Point missing from .zed_meta"
  grep -Fq 'sig_sym=std.core.Distance |' "${tmp_root}/stage_so/lib/libzed/.zed_meta" \
    || die "self-test failed: type std.core.Distance missing from .zed_meta"
  grep -Fq 'sig_sym=std.core.add_checked | user_input |' "${tmp_root}/stage_so/lib/libzed/.zed_meta" \
    || die "self-test failed: multi-line fn std.core.add_checked with taint facet missing from .zed_meta"
  grep -Fq 'sig_sym=std.core.Point.norm |' "${tmp_root}/stage_so/lib/libzed/.zed_meta" \
    || die "self-test failed: method std.core.Point.norm missing from .zed_meta"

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

  # Negative control 6: hollow 90-byte ZMET stub MUST be rejected by verify_embedded_meta
  hollow_stub="${tmp_root}/hollow_90b_stub.so"
  printf 'ZMET\000\001schema_version=libzed.meta/v1;package=libzed;abi=zabi-v1;version=0.9.1;target=x64' >"$hollow_stub"
  if ( verify_embedded_meta "$hollow_stub" ) >/dev/null 2>&1; then
    die "self-test failed: hollow 90-byte ZMET stub was not rejected by verify_embedded_meta"
  fi

  # Positive & negative controls for real ELF64 .zed_meta ZMET\x00\x01 verification
  node - "${tmp_root}/valid_zmet.so" "${tmp_root}/too_few_zmet.so" "${tmp_root}/bad_cksum_zmet.so" <<'NODE'
const fs = require("fs");

function u32(v) { const b = Buffer.alloc(4); b.writeUInt32LE(v >>> 0, 0); return b; }
function u16(v) { const b = Buffer.alloc(2); b.writeUInt16LE(v & 0xffff, 0); return b; }
function u64(v) { const b = Buffer.alloc(8); b.writeBigUInt64LE(BigInt(v), 0); return b; }
function encStr(s) { const b = Buffer.from(s, "utf8"); return Buffer.concat([u32(b.length), b]); }
function encStrs(xs) { return Buffer.concat([u32(xs.length), ...xs.map(encStr)]); }
function encUnit() { return Buffer.concat([encStr(""), Buffer.from([5, 0]), encStrs([])]); }
function encRes() { return Buffer.concat([Buffer.from([0]), encStr(""), encStr("")]); }
function encSpan() { return Buffer.from([0]); }

function buildZmet(fnCount, structCount, typeCount, corruptCksum) {
  const parts = [
    encStr("libzed"),
    u32(1),
    u64(0x5a45445052433031n),
    encStr("libzed core"),
    encStrs([]),
    encStrs([]),
    u32(fnCount),
  ];
  for (let i = 0; i < fnCount; i += 1) {
    parts.push(
      encStr(`fn_${i}`),
      encStr(`zed_fn_${i}`),
      Buffer.from([0]),
      u64(0n),
      encStrs([]),
      u32(0),
      encStr("int"),
      encUnit(),
      encStrs([]),
      encStrs([]),
      Buffer.from([0]),
      encStrs([]),
      encStrs([]),
      encRes(),
      Buffer.from([1]),
      encStr("doc"),
      encSpan()
    );
  }
  parts.push(u32(typeCount));
  for (let i = 0; i < typeCount; i += 1) {
    parts.push(encStr(`T_${i}`), encStrs([]), encStr("int"), encUnit(), encRes(), encStr("doc"), encSpan());
  }
  parts.push(u32(structCount));
  for (let i = 0; i < structCount; i += 1) {
    parts.push(encStr(`S_${i}`), encStrs([]), u32(0), encRes(), encStr("doc"), encSpan());
  }
  parts.push(u32(0), u32(0));
  const payload = Buffer.concat(parts);
  const hdr12 = Buffer.concat([Buffer.from([0x5a, 0x4d, 0x45, 0x54, 0x00, 0x01]), u16(0), u32(payload.length)]);
  let lo = 2166136261n;
  let hi = 1469598103n;
  for (const seg of [hdr12, payload]) {
    for (let i = 0; i < seg.length; i += 1) {
      const b = BigInt(seg[i]);
      lo = (lo * 16777619n + b + 1n) & 0xffffffffn;
      hi = (hi * 16777651n + b * 3n + 7n) & 0xffffffffn;
    }
  }
  if (corruptCksum) lo ^= 1n;
  return Buffer.concat([hdr12, u32(Number(lo)), u32(Number(hi)), payload]);
}

function wrapElf64(secPayload) {
  const shstrtab = Buffer.from("\0.zed_meta\0.shstrtab\0", "ascii");
  const secOff = 64;
  const strOff = secOff + secPayload.length;
  const shOff = (strOff + shstrtab.length + 7) & ~7;
  const padLen = shOff - (strOff + shstrtab.length);

  const ehdr = Buffer.alloc(64);
  Buffer.from([0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0]).copy(ehdr, 0);
  ehdr.writeUInt16LE(3, 16); // ET_DYN
  ehdr.writeUInt16LE(62, 18); // EM_X86_64
  ehdr.writeUInt32LE(1, 20);
  ehdr.writeBigUInt64LE(BigInt(shOff), 40);
  ehdr.writeUInt16LE(64, 52);
  ehdr.writeUInt16LE(64, 58);
  ehdr.writeUInt16LE(3, 60);
  ehdr.writeUInt16LE(2, 62);

  function shdr(nameOff, typ, off, sz) {
    const b = Buffer.alloc(64);
    b.writeUInt32LE(nameOff, 0);
    b.writeUInt32LE(typ, 4);
    b.writeBigUInt64LE(BigInt(off), 24);
    b.writeBigUInt64LE(BigInt(sz), 32);
    return b;
  }

  return Buffer.concat([
    ehdr,
    secPayload,
    shstrtab,
    Buffer.alloc(padLen),
    shdr(0, 0, 0, 0),
    shdr(1, 1, secOff, secPayload.length),
    shdr(11, 3, strOff, shstrtab.length),
  ]);
}

const [validOut, tooFewOut, badCksumOut] = process.argv.slice(2);
fs.writeFileSync(validOut, wrapElf64(buildZmet(250, 300, 200, false)));
fs.writeFileSync(tooFewOut, wrapElf64(buildZmet(10, 5, 5, false)));
fs.writeFileSync(badCksumOut, wrapElf64(buildZmet(250, 300, 200, true)));
NODE

  verify_embedded_meta "${tmp_root}/valid_zmet.so" >/dev/null
  if ( verify_embedded_meta "${tmp_root}/too_few_zmet.so" ) >/dev/null 2>&1; then
    die "self-test failed: under-populated ZMET binary (<250 fns / <500 structs+types) was not rejected"
  fi
  if ( verify_embedded_meta "${tmp_root}/bad_cksum_zmet.so" ) >/dev/null 2>&1; then
    die "self-test failed: corrupt ZMET FNV-1a checksum was not rejected"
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

  printf 'PASS: package_libzed_3tier.sh self-test passed (multi-line parser, ZMET checksum + >=250 fns / >=500 types, SDE clamping + negative controls)\n'
}

if [ $# -lt 1 ]; then
  usage >&2
  exit 2
fi

subcmd="$1"
shift
case "$subcmd" in
  stage)                cmd_stage "$@" ;;
  stamp)                cmd_stamp "$@" ;;
  verify)               cmd_verify "$@" ;;
  verify-embedded-meta) cmd_verify_embedded_meta "$@" ;;
  --self-test)          cmd_self_test ;;
  -h|--help)            usage ;;
  *)                    die "unknown subcommand: ${subcmd}" ;;
esac
