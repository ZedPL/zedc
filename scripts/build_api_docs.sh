#!/usr/bin/env bash
# Compiles and runs the Pure-Zed static HTML API site generator (`zed/tooling/doc_cover/gen_api_site_cli.zed`)
# across all non-test `zed/lib/**/*.zed` standard library packages (plus external `libzed` if present) into
# `docs/site/api/`, wires LSP-parity `[symbol]` / `[param]` `<a href="...">` cross-links with hover tooltips,
# externalizes CSS/JS for strict CSP compliance, and validates zero broken internal `#anchor` or `.html` links.
#
# Usage:
#   ./scripts/build_api_docs.sh [--strict-links|--deny-warnings] [--out <dir>] [--zedc-bin <bin>]
#                               [--libzed-dir <dir>|--no-libzed] [--title <title>]
#                               [--manifest <file>|--input <file.zed>...]
#                               [--list-manifest] [--postprocess-only]
#
# Environment overrides:
#   ZEDC / ZED_COMPILER  Path to Pure-Zed compiler supporting `emit-obj` (default: `/tmp/stage2_full` or `zedc`)
#   OUT_DIR              Output directory (default: `<repo>/docs/site/api`)
#   ZED_LIBZED_DIR       Optional path to `libzed` checkout (auto-probed at ../libzed and ~/Work/libzed)
#   ZED_NO_LIBZED        Set to `1` to disable external `libzed` auto-discovery
#   ZED_LD               Pure static ELF linker (default: ld.lld or ld; zero C shims)
#   ZED_RT_PURE_ARCHIVE  Optional prebuilt pure-Zed libzed_rt_pure.a
#   ZED_START_OBJ        Optional prebuilt pure-Zed CRT-free zed_start.o
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/.." && pwd)"
LIB_DIR="$REPO_ROOT/zed/lib"
CLI_SRC="$REPO_ROOT/zed/tooling/doc_cover/gen_api_site_cli.zed"
BUILD_RELEASE_SCRIPT="$REPO_ROOT/scripts/build_pure_zed_release.sh"
OUT_DIR="${OUT_DIR:-$REPO_ROOT/docs/site/api}"
COMPILER="${ZED_COMPILER:-${ZEDC:-}}"
PURE_RT_ARCHIVE="${ZED_RT_PURE_ARCHIVE:-}"
PURE_START_OBJ="${ZED_START_OBJ:-}"
LD_BIN="${ZED_LD:-}"
STRICT_LINKS=0
SITE_TITLE=""
CUSTOM_MANIFEST=""
CUSTOM_INPUTS=()
LIBZED_DIR="${ZED_LIBZED_DIR:-}"
LIBZED_EXPLICIT=0
if [ -n "$LIBZED_DIR" ]; then
  LIBZED_EXPLICIT=1
fi
INCLUDE_LIBZED=1
if [ "${ZED_NO_LIBZED:-0}" = "1" ]; then
  INCLUDE_LIBZED=0
fi
LIST_MANIFEST=0
POSTPROCESS_ONLY=0

while [ "$#" -gt 0 ]; do
  case "$1" in
    --strict-links|--deny-warnings)
      STRICT_LINKS=1
      shift
      ;;
    --out)
      shift
      if [ "$#" -eq 0 ]; then
        echo "error: --out requires a directory path" >&2
        exit 2
      fi
      OUT_DIR="$1"
      shift
      ;;
    --out=*)
      OUT_DIR="${1#--out=}"
      if [ -z "$OUT_DIR" ]; then
        echo "error: --out requires a directory path" >&2
        exit 2
      fi
      shift
      ;;
    --title)
      shift
      if [ "$#" -eq 0 ]; then
        echo "error: --title requires a value" >&2
        exit 2
      fi
      SITE_TITLE="$1"
      shift
      ;;
    --title=*)
      SITE_TITLE="${1#--title=}"
      shift
      ;;
    --zedc-bin|--zedc|--compiler)
      flag="$1"
      shift
      if [ "$#" -eq 0 ]; then
        echo "error: $flag requires a binary path" >&2
        exit 2
      fi
      COMPILER="$1"
      shift
      ;;
    --zedc-bin=*|--zedc=*|--compiler=*)
      COMPILER="${1#*=}"
      if [ -z "$COMPILER" ]; then
        echo "error: compiler flag requires a binary path" >&2
        exit 2
      fi
      shift
      ;;
    --libzed-dir)
      shift
      if [ "$#" -eq 0 ]; then
        echo "error: --libzed-dir requires a directory path" >&2
        exit 2
      fi
      LIBZED_DIR="$1"
      LIBZED_EXPLICIT=1
      INCLUDE_LIBZED=1
      shift
      ;;
    --libzed-dir=*)
      LIBZED_DIR="${1#--libzed-dir=}"
      if [ -z "$LIBZED_DIR" ]; then
        echo "error: --libzed-dir requires a directory path" >&2
        exit 2
      fi
      LIBZED_EXPLICIT=1
      INCLUDE_LIBZED=1
      shift
      ;;
    --no-libzed)
      INCLUDE_LIBZED=0
      LIBZED_DIR=""
      LIBZED_EXPLICIT=0
      shift
      ;;
    --manifest)
      shift
      if [ "$#" -eq 0 ]; then
        echo "error: --manifest requires a file path" >&2
        exit 2
      fi
      CUSTOM_MANIFEST="$1"
      shift
      ;;
    --manifest=*)
      CUSTOM_MANIFEST="${1#--manifest=}"
      shift
      ;;
    --input)
      shift
      if [ "$#" -eq 0 ]; then
        echo "error: --input requires a .zed file path" >&2
        exit 2
      fi
      CUSTOM_INPUTS+=("$1")
      shift
      ;;
    --input=*)
      CUSTOM_INPUTS+=("${1#--input=}")
      shift
      ;;
    --list-manifest)
      LIST_MANIFEST=1
      shift
      ;;
    --postprocess-only)
      POSTPROCESS_ONLY=1
      shift
      ;;
    -h|--help)
      sed -n '2,18p' "$0"
      exit 0
      ;;
    *)
      echo "error: unknown argument: $1" >&2
      exit 2
      ;;
  esac
done

STAGE_DIR="$(mktemp -d "${TMPDIR:-/tmp}/zed_api_docs_build.XXXXXX")"
SWAP_DIR=""
BACKUP_DIR=""
cleanup() {
  if [ -n "${SWAP_DIR:-}" ] && [ -d "$SWAP_DIR" ]; then
    rm -rf "$SWAP_DIR"
  fi
  if [ -n "${BACKUP_DIR:-}" ] && [ -d "$BACKUP_DIR" ]; then
    rm -rf "$BACKUP_DIR"
  fi
  if [ -n "${STAGE_DIR:-}" ] && [ -d "$STAGE_DIR" ]; then
    rm -rf "$STAGE_DIR"
  fi
}
trap cleanup EXIT

resolve_libzed_src() {
  local cand=""
  if [ "$INCLUDE_LIBZED" -eq 0 ]; then
    return 0
  fi
  if [ -n "$LIBZED_DIR" ]; then
    if [ ! -d "$LIBZED_DIR" ]; then
      if [ "$LIBZED_EXPLICIT" -eq 1 ]; then
        echo "error: --libzed-dir directory not found: $LIBZED_DIR" >&2
        exit 1
      fi
      return 0
    fi
    cand="$LIBZED_DIR"
  else
    local real_home=""
    if command -v getent >/dev/null 2>&1; then
      real_home="$(getent passwd "$(id -un)" 2>/dev/null | cut -d: -f6 || true)"
    fi
    for try_dir in "$REPO_ROOT/../libzed" "${HOME:-}/Work/libzed" "${real_home:+${real_home}/Work/libzed}"; do
      if [ -n "$try_dir" ] && [ -d "$try_dir" ]; then
        cand="$try_dir"
        break
      fi
    done
  fi
  if [ -n "$cand" ]; then
    if [ -d "$cand/src" ]; then
      printf '%s\n' "$(cd "$cand/src" && pwd)"
    else
      printf '%s\n' "$(cd "$cand" && pwd)"
    fi
  fi
}

LIBZED_SRC_DIR=""
USE_SYMLINK_ROOT=0
RUN_ROOT="$REPO_ROOT"
MANIFEST="$STAGE_DIR/stdlib_manifest.txt"

if [ "$POSTPROCESS_ONLY" -eq 0 ]; then
  if [ -n "$CUSTOM_MANIFEST" ]; then
    if [ ! -f "$CUSTOM_MANIFEST" ]; then
      echo "error: manifest not found: $CUSTOM_MANIFEST" >&2
      exit 1
    fi
    cp "$CUSTOM_MANIFEST" "$MANIFEST"
  elif [ "${#CUSTOM_INPUTS[@]}" -gt 0 ]; then
    printf '%s\n' "${CUSTOM_INPUTS[@]}" > "$MANIFEST"
  else
    if [ ! -d "$LIB_DIR" ]; then
      echo "error: missing standard library directory: $LIB_DIR" >&2
      exit 1
    fi
    LIBZED_SRC_DIR="$(resolve_libzed_src)"
    USE_SYMLINK_ROOT=1
    SRC_ROOT="$STAGE_DIR/src_root"
    mkdir -p "$SRC_ROOT/zed"
    ln -s "$LIB_DIR" "$SRC_ROOT/zed/lib"
    if [ -n "$LIBZED_SRC_DIR" ]; then
      ln -s "$LIBZED_SRC_DIR" "$SRC_ROOT/libzed"
    fi
    (
      cd "$SRC_ROOT"
      find -L zed/lib -type f -name '*.zed' \
        ! -path '*/tests/*' \
        ! -name '*_test.zed' \
        ! -name '*_tests.zed' \
        ! -name 'tests.zed' \
        ! -name 'test_*.zed' \
        ! -name '*_pmu.zed' \
        ! -name '*_pmu_bench.zed' \
        ! -name '*_pmu_neg.zed' \
        ! -name '*_bench.zed' \
        ! -name '*_parity.zed' \
        ! -name 'parity_*.zed' \
        ! -name '*_parity_driver.zed' \
        | LC_ALL=C sort
      if [ -d "$SRC_ROOT/libzed" ]; then
        find -L libzed -type f -name '*.zed' \
          ! -path '*/tests/*' \
          ! -path '*/integration_tests/*' \
          ! -name '*_test.zed' \
          ! -name '*_tests.zed' \
          ! -name 'tests.zed' \
          ! -name 'test_*.zed' \
          ! -name '*_pmu.zed' \
          ! -name '*_pmu_bench.zed' \
          ! -name '*_pmu_neg.zed' \
          ! -name '*_bench.zed' \
          ! -name '*_parity.zed' \
          ! -name 'parity_*.zed' \
          ! -name '*_parity_driver.zed' \
          | LC_ALL=C sort
      fi
    ) > "$MANIFEST"
  fi

  PKG_COUNT="$(wc -l < "$MANIFEST" | tr -d ' ')"
  if [ "$PKG_COUNT" -eq 0 ]; then
    echo "error: discovered 0 non-test packages under $LIB_DIR" >&2
    exit 1
  fi

  if [ "$LIST_MANIFEST" -eq 1 ]; then
    cat "$MANIFEST"
    exit 0
  fi

  if [ -z "$SITE_TITLE" ]; then
    if [ -n "$LIBZED_SRC_DIR" ]; then
      SITE_TITLE="Zed & libzed Standard Library API"
    else
      SITE_TITLE="Zed Standard Library API"
    fi
  fi

  if [ -z "$COMPILER" ]; then
    if command -v zedc >/dev/null 2>&1; then
      COMPILER="$(command -v zedc)"
    elif [ -x "/tmp/stage2_full" ]; then
      COMPILER="/tmp/stage2_full"
    else
      echo "error: no Zed compiler found (expected zedc on PATH or /tmp/stage2_full)" >&2
      exit 1
    fi
  fi

  if [ ! -x "$COMPILER" ]; then
    echo "error: compiler is not executable: $COMPILER" >&2
    exit 1
  fi
  if [ ! -f "$CLI_SRC" ]; then
    echo "error: missing Pure-Zed CLI source: $CLI_SRC" >&2
    exit 1
  fi

  if [ -z "$LD_BIN" ]; then
    for cand in ld.lld ld; do
      if command -v "$cand" >/dev/null 2>&1; then
        LD_BIN="$cand"
        break
      fi
    done
  fi
  if [ -z "$LD_BIN" ] || ! command -v "$LD_BIN" >/dev/null 2>&1; then
    echo "error: no pure static ELF linker (ld.lld or ld) found on PATH" >&2
    exit 1
  fi

  if [ -z "$PURE_RT_ARCHIVE" ] || [ -z "$PURE_START_OBJ" ]; then
    COMP_SIB_RT="$(cd "$(dirname "$COMPILER")/.." 2>/dev/null && pwd)/lib/zed/rt"
    if [ -s "${COMP_SIB_RT}/libzed_rt_pure.a" ] && [ -s "${COMP_SIB_RT}/zed_start.o" ]; then
      PURE_RT_ARCHIVE="${COMP_SIB_RT}/libzed_rt_pure.a"
      PURE_START_OBJ="${COMP_SIB_RT}/zed_start.o"
    else
      bash "$BUILD_RELEASE_SCRIPT" stage-pure-rt \
        --stage-dir "$STAGE_DIR/pure_rt_stage" \
        --compiler "$COMPILER"
      PURE_RT_ARCHIVE="$STAGE_DIR/pure_rt_stage/lib/zed/rt/libzed_rt_pure.a"
      PURE_START_OBJ="$STAGE_DIR/pure_rt_stage/lib/zed/rt/zed_start.o"
    fi
  fi
  case "$(basename "$PURE_RT_ARCHIVE") $(basename "$PURE_START_OBJ")" in
    *rt_shim*|*mcp_tty_bridge*|*main_shim*)
      echo "error: Zero-C-Shim build_api_docs.sh forbids legacy C shims" >&2
      exit 1
      ;;
  esac

  echo "==> Compiling Pure-Zed CLI ($CLI_SRC) via $COMPILER (Zero-C-Shim) ..."
  "$COMPILER" emit-obj "$CLI_SRC" "$STAGE_DIR/gen_api_site_cli.o"

  "$LD_BIN" -static -nostdlib --build-id=none -e _start \
    --wrap=__rt_sys_mmap --wrap=__rt_sys_munmap \
    "$PURE_START_OBJ" "$STAGE_DIR/gen_api_site_cli.o" \
    --start-group "$PURE_RT_ARCHIVE" --end-group \
    -o "$STAGE_DIR/gen_api_site_cli"
  chmod 0755 "$STAGE_DIR/gen_api_site_cli"

  WORK_OUT_DIR="$STAGE_DIR/out_stage"
  mkdir -p "$WORK_OUT_DIR"

  CLI_CMD=("$STAGE_DIR/gen_api_site_cli" --out "$WORK_OUT_DIR" --manifest "$MANIFEST" --title "$SITE_TITLE")
  RUN_ROOT="$REPO_ROOT"
  if [ "$USE_SYMLINK_ROOT" -eq 1 ]; then
    RUN_ROOT="$SRC_ROOT"
  fi

  if [ -n "$LIBZED_SRC_DIR" ]; then
    echo "==> Generating static HTML API docs for $PKG_COUNT modules (zed/lib + libzed) into staging dir for $OUT_DIR ..."
  else
    echo "==> Generating static HTML API docs for $PKG_COUNT modules (zed/lib) into staging dir for $OUT_DIR ..."
  fi
  (cd "$RUN_ROOT" && ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 "${CLI_CMD[@]}")
else
  WORK_OUT_DIR="$OUT_DIR"
  if [ -n "$CUSTOM_MANIFEST" ]; then
    if [ ! -f "$CUSTOM_MANIFEST" ]; then
      echo "error: manifest not found: $CUSTOM_MANIFEST" >&2
      exit 1
    fi
    cp "$CUSTOM_MANIFEST" "$MANIFEST"
  else
    : > "$MANIFEST"
  fi
  if [ ! -d "$OUT_DIR" ]; then
    echo "error: output directory not found for --postprocess-only: $OUT_DIR" >&2
    exit 1
  fi
fi

echo "==> Wiring [symbol] links (LSP F12/hover semantics), externalizing CSP-safe api.js, and validating all generated HTML/CSS/anchors (strict=$STRICT_LINKS) ..."
if ! command -v node >/dev/null 2>&1; then
  echo "error: node is required for API docs post-processing and link validation" >&2
  exit 1
fi
node - "$WORK_OUT_DIR" "$MANIFEST" "$REPO_ROOT" "$STRICT_LINKS" "$RUN_ROOT" <<'NODE'
const fs = require("fs");
const path = require("path");

const outDir = path.resolve(process.argv[2]);
const manifestPath = process.argv[3] || "";
const repoRoot = path.resolve(process.argv[4]);
const strictLinks = process.argv.length > 5 && process.argv[5] === "1";
const runRoot =
  process.argv.length > 6 && process.argv[6]
    ? path.resolve(process.argv[6])
    : repoRoot;
const siteParentFallback = path.join(repoRoot, "docs", "site");

function isFile(p) {
  try {
    return fs.statSync(p).isFile();
  } catch {
    return false;
  }
}

function fileSize(p) {
  try {
    return fs.statSync(p).size;
  } catch {
    return 0;
  }
}

function normPath(p) {
  let n = path.normalize(p);
  while (n.length > 1 && n.endsWith(path.sep)) {
    n = n.slice(0, -1);
  }
  return n;
}

function escapeRegex(s) {
  return s.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
}

function htmlEscape(s) {
  return String(s)
    .replace(/&/g, "&amp;")
    .replace(/</g, "&lt;")
    .replace(/>/g, "&gt;")
    .replace(/"/g, "&quot;")
    .replace(/'/g, "&#x27;");
}

const HTML_ENTITIES = new Map([
  ["amp", "&"],
  ["lt", "<"],
  ["gt", ">"],
  ["quot", '"'],
  ["apos", "'"],
  ["nbsp", "\u00a0"],
  ["ndash", "\u2013"],
  ["mdash", "\u2014"],
  ["lsquo", "\u2018"],
  ["rsquo", "\u2019"],
  ["ldquo", "\u201c"],
  ["rdquo", "\u201d"],
  ["hellip", "\u2026"],
  ["bull", "\u2022"],
  ["middot", "\u00b7"],
  ["larr", "\u2190"],
  ["rarr", "\u2192"],
  ["harr", "\u2194"],
  ["rArr", "\u21d2"],
  ["times", "\u00d7"],
  ["divide", "\u00f7"],
  ["plusmn", "\u00b1"],
  ["le", "\u2264"],
  ["ge", "\u2265"],
  ["ne", "\u2260"],
  ["copy", "\u00a9"],
]);

function htmlUnescape(s) {
  if (!s || !s.includes("&")) return s;
  return s.replace(/&(#x[0-9a-fA-F]+|#[0-9]+|[A-Za-z][A-Za-z0-9]+);/g, (m, ent) => {
    if (ent[0] === "#") {
      const cp =
        ent[1] === "x" || ent[1] === "X"
          ? parseInt(ent.slice(2), 16)
          : parseInt(ent.slice(1), 10);
      if (!Number.isNaN(cp) && cp >= 0 && cp <= 0x10ffff) {
        try {
          return String.fromCodePoint(cp);
        } catch {
          return m;
        }
      }
      return m;
    }
    return HTML_ENTITIES.has(ent) ? HTML_ENTITIES.get(ent) : m;
  });
}

function mapPush(map, key, val) {
  let arr = map.get(key);
  if (!arr) {
    arr = [];
    map.set(key, arr);
  }
  arr.push(val);
}

// Ensure every generated HTML symbol/param anchor carries the canonical `doc-sym-link` class
// (preserving existing `doc-sym` and `doc-param` classes and CSS styling).
const cssPath = path.join(outDir, "style.css");
if (isFile(cssPath)) {
  const cssRaw = fs.readFileSync(cssPath, "utf8");
  let cssUpd = cssRaw;
  if (!cssUpd.includes(".doc-sym-link")) {
    cssUpd = cssUpd
      .replaceAll(".doc-sym{", ".doc-sym,.doc-sym-link{")
      .replaceAll(".doc-sym:hover{", ".doc-sym:hover,.doc-sym-link:hover{");
  }
  if (!cssUpd.includes(".doc-local-sym")) {
    cssUpd += "\n.doc-local-sym{color:var(--muted);border-bottom:1px dashed var(--border);}\n";
  }
  if (cssUpd !== cssRaw) {
    fs.writeFileSync(cssPath, cssUpd, "utf8");
  }
}

const BUILTINS = new Map([
  ["Utf8String", "Built-in immutable UTF-8 string value."],
  ["Bytes", "Built-in immutable byte buffer ([int[0..=255]])."],
  [
    "int",
    "Built-in arbitrary-precision signed integer (inline 64-bit fast path with transparent BigInt promotion).",
  ],
  ["f64", "Built-in IEEE-754 binary64 floating-point number."],
  ["f32", "Built-in IEEE-754 binary32 floating-point number."],
  ["bool", "Built-in boolean (true | false)."],
  ["char", "Built-in Unicode scalar value."],
  ["char32", "Built-in 32-bit Unicode scalar value."],
  ["Map", "Built-in persistent key-value map."],
  ["Set", "Built-in persistent value set."],
  ["Vec", "Built-in persistent indexed vector."],
  ["Never", "Built-in uninhabited bottom type."],
  ["MainArgs", "Built-in entrypoint port and argument record."],
]);

const h1ModRe = /<header class="topic-header"[^>]*>.*?<h1><code>([^<]+)<\/code><\/h1>/s;
const artRe = /(<article class="card api-item" id="([^"]+)"[^>]*>)(.*?)(<\/article>)/gs;
const sigRe = /<pre class="sig-block"><code>(.*?)<\/code><\/pre>/s;
const hdrRe = /(<header class="topic-header"[^>]*>)(.*?)(<\/header>)/gs;
const docRe = /(<div class="doc-body">)(.*?)(<\/div>)/gs;
const scriptSearchRe = /<script>((?:(?!<\/script>).)*)<\/script>/s;
const scriptReplaceRe = /<script>((?:(?!<\/script>).)*)<\/script>/gs;
// Preserves existing <a> tags, fenced code blocks (``` / ~~~), inline code spans (`...`),
// escaped brackets (\[), and Markdown links ([text](url)); matches intra-doc [symbol] refs
// including dotted and :: qualified paths (matching LSP F12 / hover semantics).
const tokRe =
  /(<a\b[^>]*>.*?<\/a>|```[\s\S]*?```|~~~[\s\S]*?~~~|`[^`]*`|\\\[|(?<![\p{L}\p{N}_)\]'"}?;])\[([A-Za-z_][A-Za-z0-9_.:]*)\](?!\())/gsu;
const segRe = /^[A-Za-z_][A-Za-z0-9_]*$/;
const paramTypeRe = /\b([A-Za-z_][A-Za-z0-9_]*)\s*:\s*([A-Za-z_][A-Za-z0-9_]*)/g;
const localDeclRe =
  /^local\s+(?:(struct|type)\s+([A-Za-z_][A-Za-z0-9_]*)\b|([A-Za-z_][A-Za-z0-9_]*)\s*(\(|[:=]))/gm;

const structFields = new Map();
const structFieldTypes = new Map();
const modStructFields = new Map();
const globalSyms = new Map();
const modSyms = new Map();
const modulePages = new Map();
const localSymsByPage = new Map();
const expectedPages = new Set();

function baseSlugForManifestEntry(rawEntry) {
  const mod = rawEntry.endsWith(".zed") ? rawEntry.slice(0, -4) : rawEntry;
  const parts = mod.split(/[./\\]+/).filter(Boolean);
  const dot = parts.join(".");
  if (!dot) return "module";
  const bs = Buffer.from(dot, "utf8");
  let out = "";
  for (const b of bs) {
    if (
      (b >= 65 && b <= 90) ||
      (b >= 97 && b <= 122) ||
      (b >= 48 && b <= 57) ||
      b === 95 ||
      b === 45
    ) {
      out += String.fromCharCode(b);
    } else {
      out += "_";
    }
  }
  return out;
}

const usedSlugs = new Set(["index"]);
const slugCounts = new Map([["index", 1]]);

function allocPageFn(rawEntry) {
  const base = baseSlugForManifestEntry(rawEntry);
  let chosen;
  if (!usedSlugs.has(base)) {
    chosen = base;
    slugCounts.set(base, 1);
  } else {
    let k = (slugCounts.get(base) || 1) + 1;
    while (usedSlugs.has(`${base}-${k}`)) {
      k += 1;
    }
    chosen = `${base}-${k}`;
    slugCounts.set(base, k);
  }
  usedSlugs.add(chosen);
  return `${chosen}.html`;
}

if (manifestPath && isFile(manifestPath)) {
  const mfLines = fs.readFileSync(manifestPath, "utf8").split(/\r?\n/);
  for (const line of mfLines) {
    const rawLn = line.trim();
    if (!rawLn || rawLn.startsWith("#")) continue;
    let pageFn;
    let relDisk;
    const tabIdx = rawLn.indexOf("\t");
    if (tabIdx !== -1) {
      const modCol = rawLn.slice(0, tabIdx);
      const pathCol = rawLn.slice(tabIdx + 1);
      pageFn = allocPageFn(modCol.trim());
      relDisk = pathCol.trim();
    } else {
      pageFn = allocPageFn(rawLn);
      relDisk = rawLn;
    }
    expectedPages.add(pageFn);
    const srcPath = path.isAbsolute(relDisk) ? relDisk : path.join(runRoot, relDisk);
    if (isFile(srcPath)) {
      const srcTxt = fs.readFileSync(srcPath, "utf8");
      let lmap = localSymsByPage.get(pageFn);
      if (!lmap) {
        lmap = new Map();
        localSymsByPage.set(pageFn, lmap);
      }
      for (const lm of srcTxt.matchAll(localDeclRe)) {
        if (lm[1]) {
          lmap.set(lm[2], `local ${lm[1]} ${lm[2]}`);
        } else {
          const kindLbl = lm[4] === "(" ? "fn" : "const";
          lmap.set(lm[3], `local ${kindLbl} ${lm[3]}`);
        }
      }
    }
  }
}

function moduleKeysFor(modDot) {
  const parts = modDot.split(".").filter(Boolean);
  const keys = new Set();
  for (let i = 0; i < parts.length; i++) {
    keys.add(parts.slice(i).join("."));
  }
  return keys;
}

function parseParamTypes(sigText) {
  const out = new Map();
  const isStruct = sigText.trimStart().startsWith("struct ");
  let openCh = isStruct ? "{" : "(";
  let closeCh = isStruct ? "}" : ")";
  let start = sigText.indexOf(openCh);
  if (start < 0) {
    const altOpen = isStruct ? "(" : "{";
    const altClose = isStruct ? ")" : "}";
    start = sigText.indexOf(altOpen);
    if (start < 0) return out;
    openCh = altOpen;
    closeCh = altClose;
  }
  let depth = 0;
  let end = sigText.length;
  for (let i = start; i < sigText.length; i++) {
    const ch = sigText[i];
    if (ch === openCh) {
      depth += 1;
    } else if (ch === closeCh) {
      depth -= 1;
      if (depth === 0) {
        end = i;
        break;
      }
    }
  }
  const body = sigText.slice(start + 1, end);
  for (const pm of body.matchAll(paramTypeRe)) {
    out.set(pm[1], pm[2]);
  }
  return out;
}

function mainSlice(txt) {
  const idx = txt.indexOf("<main");
  return idx >= 0 ? [txt.slice(0, idx), txt.slice(idx)] : ["", txt];
}

const htmlFiles = fs
  .readdirSync(outDir)
  .filter((f) => f.endsWith(".html"))
  .sort();
const modHtmlFiles = htmlFiles.filter((f) => f !== "index.html");

// Pass 1: Index declarations, struct fields, and field types from <main> only (skips repeated sidebars).
for (const fname of modHtmlFiles) {
  const txt = fs.readFileSync(path.join(outDir, fname), "utf8");
  const [, bodyPart] = mainSlice(txt);
  const hm = bodyPart.match(h1ModRe);
  const modDot = hm
    ? htmlUnescape(hm[1]).trim()
    : fname.slice(0, -5).replaceAll("_", ".");
  const mkeys = moduleKeysFor(modDot);
  for (const mk of mkeys) {
    mapPush(modulePages, mk, [fname, `module ${modDot}`]);
  }

  for (const am of bodyPart.matchAll(artRe)) {
    const itemId = am[2];
    const inner = am[3];
    const sm = inner.match(sigRe);
    const sigTxt = sm ? htmlUnescape(sm[1]).trim() : itemId;
    for (const pref of ["fn-", "struct-", "type-", "const-"]) {
      if (itemId.startsWith(pref)) {
        const shortName = itemId.slice(pref.length);
        mapPush(globalSyms, shortName, [fname, itemId, sigTxt]);
        for (const mk of mkeys) {
          mapPush(modSyms, `${mk}\0${shortName}`, [fname, itemId, sigTxt]);
        }
        if (pref === "struct-") {
          const fTypes = parseParamTypes(sigTxt);
          const fldRe = new RegExp(`id="${escapeRegex(itemId)}-param-([^"]+)"`, "g");
          for (const fm of inner.matchAll(fldRe)) {
            const fld = fm[1];
            const ft = fTypes.get(fld);
            const ftip = ft ? `field ${shortName}.${fld}: ${ft}` : `field ${shortName}.${fld}`;
            const entry = [fname, `${itemId}-param-${fld}`, ftip];
            mapPush(structFields, `${shortName}\0${fld}`, entry);
            if (ft) {
              mapPush(structFieldTypes, `${shortName}\0${fld}`, [fname, ft]);
            }
            for (const mk of mkeys) {
              mapPush(modStructFields, `${mk}\0${shortName}\0${fld}`, entry);
            }
          }
        }
        break;
      }
    }
  }
}

function pickCandidate(cands, curFname) {
  if (!cands || cands.length === 0) return null;
  const same = cands.filter((c) => c[0] === curFname);
  if (same.length === 1) return same[0];
  if (cands.length === 1) return cands[0];
  return null;
}

function makeSymAnchor(sym, href, tooltip = "", extraCls = "") {
  const cls = "doc-sym doc-sym-link" + (extraCls ? ` ${extraCls}` : "");
  const tAttr = tooltip ? ` title="${htmlEscape(tooltip)}"` : "";
  return `<a class="${cls}" href="${htmlEscape(href)}"${tAttr}><code>${htmlEscape(sym)}</code></a>`;
}

function normalizeSymRef(raw) {
  let s = raw;
  if (s.includes("::")) {
    s = s.replaceAll("::", ".");
  }
  if (s.includes(":")) return null;
  const parts = s.split(".");
  if (parts.length === 0 || parts.some((p) => !segRe.test(p))) return null;
  return parts.join(".");
}

const usedBuiltins = new Set();
const unresolvedRefs = [];

function resolveParamFieldChain(fname, parts, paramTypes) {
  let curTy = paramTypes.get(parts[0]);
  if (!curTy) return null;
  let curPage = fname;
  let hit = null;
  for (let i = 1; i < parts.length; i++) {
    if (!curTy) return null;
    const fld = parts[i];
    hit = pickCandidate(structFields.get(`${curTy}\0${fld}`), curPage);
    if (!hit) return null;
    curPage = hit[0];
    const ftHit = pickCandidate(structFieldTypes.get(`${curTy}\0${fld}`), curPage);
    curTy = ftHit ? ftHit[1] : null;
  }
  return hit;
}

function linkDocBody(fname, itemId, itemParams, paramTypes, body) {
  const localSyms = localSymsByPage.get(fname);

  return body.replace(tokRe, (_match, full, rawSym) => {
    if (rawSym === undefined) return full;
    const norm = normalizeSymRef(rawSym);
    if (norm === null) return full;

    if (!norm.includes(".")) {
      // 1. Owning item parameter or struct field (matches LSP local scope priority).
      if (itemParams.has(norm)) {
        const pt = paramTypes.get(norm);
        const ptip = pt ? `param ${norm}: ${pt}` : `param ${norm}`;
        return makeSymAnchor(rawSym, `#${itemId}-param-${norm}`, ptip, "doc-param");
      }
      // 2. Same-module `local` declaration directly after parameters (before other modules' public symbols).
      if (localSyms && localSyms.has(norm)) {
        const tip = htmlEscape(localSyms.get(norm));
        return `<code class="doc-local-sym" title="${tip}">${htmlEscape(rawSym)}</code>`;
      }
      // 3. Same-module public declaration first, then unambiguous global declaration.
      const hit = pickCandidate(globalSyms.get(norm), fname);
      if (hit) {
        const [targetPage, targetId, sigTxt] = hit;
        const href = targetPage === fname ? `#${targetId}` : `${targetPage}#${targetId}`;
        return makeSymAnchor(rawSym, href, sigTxt);
      }
      // 4. Built-in prelude type.
      if (BUILTINS.has(norm)) {
        usedBuiltins.add(norm);
        return makeSymAnchor(rawSym, `index.html#builtin-${norm}`, BUILTINS.get(norm));
      }
      // 5. Unambiguous module short name.
      const mhit = pickCandidate(modulePages.get(norm), fname);
      if (mhit) {
        const [targetPage, mtip] = mhit;
        return makeSymAnchor(rawSym, targetPage, mtip);
      }
      unresolvedRefs.push([fname, itemId, rawSym]);
      return full;
    }

    const parts = norm.split(".");
    // Qualified reference (`Struct.field`, `param.field[.subfield...]`, `mod.sym`, `mod.Struct.field`, `a.b.mod`).
    if (parts.length === 2) {
      const [lhs, rhs] = parts;
      const fhit = pickCandidate(structFields.get(`${lhs}\0${rhs}`), fname);
      if (fhit) {
        const [targetPage, targetId, ftip] = fhit;
        const href = targetPage === fname ? `#${targetId}` : `${targetPage}#${targetId}`;
        return makeSymAnchor(rawSym, href, ftip);
      }
    }

    if (itemParams.has(parts[0])) {
      const chainHit = resolveParamFieldChain(fname, parts, paramTypes);
      if (chainHit) {
        const [targetPage, targetId, ftip] = chainHit;
        const href = targetPage === fname ? `#${targetId}` : `${targetPage}#${targetId}`;
        return makeSymAnchor(rawSym, href, ftip);
      }
      if (parts.length === 2) {
        return makeSymAnchor(rawSym, `#${itemId}-param-${parts[0]}`, `param ${parts[0]}`, "doc-param");
      }
    }

    if (parts.length >= 3) {
      const mpfx = parts.slice(0, -2).join(".");
      const stName = parts[parts.length - 2];
      const fldName = parts[parts.length - 1];
      const mfhit = pickCandidate(modStructFields.get(`${mpfx}\0${stName}\0${fldName}`), fname);
      if (mfhit) {
        const [targetPage, targetId, ftip] = mfhit;
        const href = targetPage === fname ? `#${targetId}` : `${targetPage}#${targetId}`;
        return makeSymAnchor(rawSym, href, ftip);
      }
    }

    const lastDot = norm.lastIndexOf(".");
    const modPfx = norm.slice(0, lastDot);
    const leaf = norm.slice(lastDot + 1);
    const mshit = pickCandidate(modSyms.get(`${modPfx}\0${leaf}`), fname);
    if (mshit) {
      const [targetPage, targetId, sigTxt] = mshit;
      const href = targetPage === fname ? `#${targetId}` : `${targetPage}#${targetId}`;
      return makeSymAnchor(rawSym, href, sigTxt);
    }

    const mphit = pickCandidate(modulePages.get(norm), fname);
    if (mphit) {
      const [targetPage, mtip] = mphit;
      return makeSymAnchor(rawSym, targetPage, mtip);
    }

    unresolvedRefs.push([fname, itemId, rawSym]);
    return full;
  });
}

const commentRe = /<!--[\s\S]*?-->/g;
const tagAttrRe = /<([a-zA-Z][a-zA-Z0-9:-]*)\s+([^>]+)>/g;
const quotedValRe = /"[^"]*"|'[^']*'/g;
const idValRe = /\bid\s*=\s*(?:"([^"]*)"|'([^']*)')/i;
const hrefValRe = /\bhref\s*=\s*(?:"([^"]*)"|'([^']*)')/i;
const srcValRe = /\bsrc\s*=\s*(?:"([^"]*)"|'([^']*)')/i;
const clsValRe = /\bclass\s*=\s*(?:"([^"]*)"|'([^']*)')/i;
const styleAttrRe = /(?:^|\s)style\s*=/i;
const onAttrRe = /(?:^|\s)on[a-z]+\s*=/i;
const stalePathRe =
  /(?:crates\/zed(?:c|-)|target\/(?:release|debug)\/|cargo\s+(?:build|run|test)|\/(?:home|working_dir)\/)/i;
const inlineScriptRe = /<script\b(?![^>]*\bsrc=)[^>]*>/i;
const inlineStyleTagRe = /<style\b/i;
const versionChromeRe = /\bv0\.\d+\.\d+\b/i;
const indexHdrRe = /<title>.*?<\/title>|<header\b[^>]*>.*?<\/header>/s;

function collectHtmlRefs(txt) {
  const scan = txt.includes("<!--") ? txt.replace(commentRe, "") : txt;
  const ids = new Set();
  const dupIds = [];
  const hrefs = [];
  const srcs = [];
  let symLinks = 0;
  let paramLinks = 0;
  let paramChips = 0;
  let hasStyleAttr = false;
  let hasOnAttr = false;

  for (const m of scan.matchAll(tagAttrRe)) {
    const tag = m[1].toLowerCase();
    const attrs = m[2];
    if (!hasStyleAttr && (attrs.includes("style") || attrs.includes("STYLE"))) {
      if (styleAttrRe.test(attrs) && styleAttrRe.test(attrs.replace(quotedValRe, '""'))) {
        hasStyleAttr = true;
      }
    }
    if (!hasOnAttr && (attrs.includes("on") || attrs.includes("ON"))) {
      if (onAttrRe.test(attrs) && onAttrRe.test(attrs.replace(quotedValRe, '""'))) {
        hasOnAttr = true;
      }
    }
    if (attrs.includes("id") || attrs.includes("ID") || attrs.includes("Id")) {
      const im = attrs.match(idValRe);
      if (im) {
        const ident = htmlUnescape(im[1] !== undefined ? im[1] : im[2]);
        if (ids.has(ident)) dupIds.push(ident);
        ids.add(ident);
      }
    }
    if (tag === "code" && attrs.includes("param-chip")) {
      const cm = attrs.match(clsValRe);
      if (cm) {
        const cls = cm[1] !== undefined ? cm[1] : cm[2];
        if (cls.trim().split(/\s+/).includes("param-chip")) {
          paramChips += 1;
        }
      }
    } else if (
      (tag === "a" || tag === "link") &&
      (attrs.includes("href") || attrs.includes("HREF") || attrs.includes("Href"))
    ) {
      const hm = attrs.match(hrefValRe);
      if (hm) {
        const href = htmlUnescape(hm[1] !== undefined ? hm[1] : hm[2]);
        hrefs.push([tag, href]);
        if (tag === "a" && attrs.includes("doc-sym-link")) {
          const cm = attrs.match(clsValRe);
          if (cm) {
            const classes = (cm[1] !== undefined ? cm[1] : cm[2]).trim().split(/\s+/);
            if (classes.includes("doc-sym-link")) {
              if (classes.includes("doc-param")) {
                paramLinks += 1;
              } else {
                symLinks += 1;
              }
            }
          }
        }
      }
    } else if (
      (tag === "script" || tag === "img") &&
      (attrs.includes("src") || attrs.includes("SRC") || attrs.includes("Src"))
    ) {
      const sm = attrs.match(srcValRe);
      if (sm) {
        const src = htmlUnescape(sm[1] !== undefined ? sm[1] : sm[2]);
        srcs.push([tag, src]);
      }
    }
  }
  return { ids, dupIds, hrefs, srcs, symLinks, paramLinks, paramChips, hasStyleAttr, hasOnAttr };
}

const errors = [];
const parsed = new Map();
let totalHrefs = 0;
let totalSymLinks = 0;
let totalParamLinks = 0;
let totalParamChips = 0;
let apiJsBody = null;
let usesApiJs = false;

// Pass 2+3 combined: rewrite [symbol] links, externalize api.js, and collect IDs/links in one read per file.
// Process index.html last so usedBuiltins is complete before rendering #builtin-types.
const orderedFiles = modHtmlFiles.concat(htmlFiles.includes("index.html") ? ["index.html"] : []);

for (const fname of orderedFiles) {
  const fpath = path.join(outDir, fname);
  const raw = fs.readFileSync(fpath, "utf8");
  let upd = raw
    .replaceAll('<a class="doc-sym doc-param"', '<a class="doc-sym doc-sym-link doc-param"')
    .replaceAll('<a class="doc-sym"', '<a class="doc-sym doc-sym-link"')
    .replaceAll('<a class="zed-doc-link"', '<a class="doc-sym doc-sym-link"')
    .replaceAll(
      '<a class="nav-pill" href="../index.html">Zed Docs</a>',
      '<a class="nav-pill" href="../index.html">Zed Docs &amp; Playground</a>'
    );
  if (upd.includes("<script>")) {
    const sm = upd.match(scriptSearchRe);
    if (sm && sm[1].trim()) {
      if (apiJsBody === null) {
        apiJsBody = sm[1].trim() + "\n";
      }
      upd = upd.replace(scriptReplaceRe, '<script src="api.js" defer></script>');
    }
  }

  if (fname !== "index.html") {
    const [prefix, rawBodyPart] = mainSlice(upd);
    let bodyPart = rawBodyPart.replace(hdrRe, (_m, g1, g2, g3) => {
      const inner2 = g2.replace(docRe, (_dm, d1, d2, d3) => {
        return d1 + linkDocBody(fname, "module", new Set(), new Map(), d2) + d3;
      });
      return g1 + inner2 + g3;
    });
    bodyPart = bodyPart.replace(artRe, (_m, openT, itemId, inner, closeT) => {
      const params = new Set();
      const paramRe = new RegExp(`id="${escapeRegex(itemId)}-param-([^"]+)"`, "g");
      for (const pm of inner.matchAll(paramRe)) {
        params.add(pm[1]);
      }
      const sgm = inner.match(sigRe);
      const pTypes = sgm ? parseParamTypes(htmlUnescape(sgm[1])) : new Map();
      const inner2 = inner.replace(docRe, (_dm, d1, d2, d3) => {
        return d1 + linkDocBody(fname, itemId, params, pTypes, d2) + d3;
      });
      return openT + inner2 + closeT;
    });
    upd = prefix + bodyPart;
  } else if (usedBuiltins.size > 0 && upd.includes("</main>") && !upd.includes('id="builtin-types"')) {
    const itemsHtml = Array.from(usedBuiltins)
      .sort()
      .map(
        (b) =>
          `<div class="sym-row" id="builtin-${b}"><code>${b}</code>` +
          `<span class="sym-sig">${htmlEscape(BUILTINS.get(b))}</span></div>`
      )
      .join("");
    const sec =
      '<section class="card" id="builtin-types" aria-label="Built-in Prelude Types">' +
      `<h2>Built-in Prelude Types</h2>${itemsHtml}</section>`;
    upd = upd.replace("</main>", () => sec + "</main>");
  }

  if (upd !== raw) {
    fs.writeFileSync(fpath, upd, "utf8");
  }

  if (inlineStyleTagRe.test(upd)) {
    errors.push(`${fname}: expected externalized style.css link, found inline <style>`);
  }
  if (inlineScriptRe.test(upd)) {
    errors.push(`${fname}: expected externalized api.js script, found inline <script>`);
  }
  const smStale = upd.match(stalePathRe);
  if (smStale) {
    errors.push(`${fname}: stale Rust or host path detected (${JSON.stringify(smStale[0])})`);
  }
  if (fname === "index.html") {
    const hdrM = upd.match(indexHdrRe);
    if (hdrM && versionChromeRe.test(hdrM[0])) {
      errors.push(`${fname}: stale version number leaked in API landing chrome`);
    }
  }
  const refs = collectHtmlRefs(upd);
  if (refs.hasStyleAttr) {
    errors.push(`${fname}: CSP violation: found inline style= attribute`);
  }
  if (refs.hasOnAttr) {
    errors.push(`${fname}: CSP violation: found inline event handler on*= attribute`);
  }
  for (const dup of refs.dupIds) {
    errors.push(`${fname}: duplicate HTML id=${JSON.stringify(dup)}`);
  }
  if (refs.srcs.some(([, src]) => src === "api.js")) {
    usesApiJs = true;
  }
  parsed.set(fname, [refs.ids, refs.hrefs, refs.srcs]);
  totalSymLinks += refs.symLinks;
  totalParamLinks += refs.paramLinks;
  totalParamChips += refs.paramChips;
}

const apiJsPath = path.join(outDir, "api.js");
if (apiJsBody !== null) {
  fs.writeFileSync(apiJsPath, apiJsBody, "utf8");
}

if (usesApiJs) {
  if (!isFile(apiJsPath) || fileSize(apiJsPath) === 0) {
    errors.push(`missing or empty external script: ${apiJsPath}`);
  } else {
    const jsTxt = fs.readFileSync(apiJsPath, "utf8");
    for (const badTok of [
      "eval(",
      "new Function",
      "innerHTML",
      "outerHTML",
      "document.write",
      "http://",
      "https://",
    ]) {
      if (jsTxt.includes(badTok)) {
        errors.push(`api.js CSP/security violation: forbidden token ${JSON.stringify(badTok)}`);
      }
    }
  }
}

const idxPath = path.join(outDir, "index.html");
if (!isFile(cssPath) || fileSize(cssPath) === 0) {
  errors.push(`missing or empty stylesheet: ${cssPath}`);
} else {
  const cssTxt = fs.readFileSync(cssPath, "utf8");
  for (const tok of [
    "--bg:#0c111b",
    "--accent:#38bdf8",
    'html[data-theme="light"]',
    "--bg:#f6f8fc",
  ]) {
    if (!cssTxt.includes(tok)) {
      errors.push(`style.css missing expected theme token: ${tok}`);
    }
  }
  if (cssTxt.includes("http://") || cssTxt.includes("https://")) {
    errors.push("style.css contains external network URL");
  }
}

if (!isFile(idxPath) || fileSize(idxPath) === 0) {
  errors.push(`missing or empty index page: ${idxPath}`);
}

const htmlSet = new Set(htmlFiles);
const missingPages = Array.from(expectedPages)
  .filter((p) => !htmlSet.has(p))
  .sort();
for (const mp of missingPages) {
  errors.push(`missing expected module HTML page: ${mp}`);
}

if (parsed.has("index.html")) {
  const idxHrefs = parsed.get("index.html")[1].map(([, h]) => h);
  if (!idxHrefs.some((h) => h === "../index.html" || h.startsWith("../index.html#"))) {
    errors.push("index.html: missing link back to Docs & Playground (../index.html)");
  }
}

const extIdsCache = new Map();
const fileExistsCache = new Map();
for (const [fname, [colIds, colHrefs, colSrcs]] of parsed.entries()) {
  for (const [tag, ref] of colHrefs.concat(colSrcs)) {
    totalHrefs += 1;
    const low = ref.trim().toLowerCase();
    if (!low) {
      errors.push(`${fname}: empty ${tag} link attribute`);
      continue;
    }
    if (low.startsWith("javascript:") || low.startsWith("vbscript:") || low.startsWith("data:")) {
      errors.push(`${fname}: unsafe scheme in ${tag} ref=${JSON.stringify(ref)}`);
      continue;
    }
    if (low.startsWith("http://") || low.startsWith("https://") || low.startsWith("mailto:")) {
      continue;
    }
    const hashIdx = ref.indexOf("#");
    const pathPart = hashIdx >= 0 ? ref.slice(0, hashIdx) : ref;
    const fragPart = hashIdx >= 0 ? ref.slice(hashIdx + 1) : "";
    if (pathPart === "") {
      if (fragPart && !colIds.has(fragPart)) {
        errors.push(`${fname}: broken same-page anchor #${fragPart}`);
      }
    } else {
      if (parsed.has(pathPart)) {
        if (fragPart && !parsed.get(pathPart)[0].has(fragPart)) {
          errors.push(`${fname}: broken cross-page anchor ${JSON.stringify(ref)}`);
        }
        continue;
      }
      let target = fileExistsCache.get(pathPart);
      if (target === undefined) {
        let cand = normPath(path.join(outDir, pathPart));
        if (!isFile(cand) && pathPart.startsWith("../")) {
          const fb = normPath(path.join(siteParentFallback, pathPart.slice(3)));
          if (isFile(fb)) cand = fb;
        }
        target = isFile(cand) ? cand : "";
        fileExistsCache.set(pathPart, target);
      }
      if (!target) {
        errors.push(
          `${fname}: broken relative link ${JSON.stringify(ref)} -> missing ${normPath(
            path.join(outDir, pathPart)
          )}`
        );
      } else if (fragPart) {
        const tdir = path.dirname(target);
        const tbase = path.basename(target);
        if (tdir === outDir && parsed.has(tbase)) {
          if (!parsed.get(tbase)[0].has(fragPart)) {
            errors.push(`${fname}: broken cross-page anchor ${JSON.stringify(ref)}`);
          }
        } else {
          let tids = extIdsCache.get(target);
          if (tids === undefined) {
            tids = collectHtmlRefs(fs.readFileSync(target, "utf8")).ids;
            extIdsCache.set(target, tids);
          }
          if (!tids.has(fragPart)) {
            errors.push(`${fname}: broken external-page anchor ${JSON.stringify(ref)}`);
          }
        }
      }
    }
  }
}

if (totalSymLinks === 0) {
  errors.push("generated HTML site contains 0 clickable [symbol] hyperlinks");
}
if (totalParamChips > 0 && totalParamLinks === 0) {
  errors.push("generated HTML site contains 0 clickable [param] hyperlinks");
}
if (strictLinks && unresolvedRefs.length > 0) {
  for (const [uFn, uItem, uSym] of unresolvedRefs) {
    errors.push(`${uFn}: unresolved doc link [${uSym}] in #${uItem}`);
  }
}

if (errors.length > 0) {
  for (const e of errors.slice(0, 50)) {
    console.error(`LINK_CHECK_FAIL: ${e}`);
  }
  console.error(`error: ${errors.length} validation failure(s) in ${outDir}`);
  process.exit(1);
}

let unresolvedNote;
if (unresolvedRefs.length > 0) {
  const sampleNames = [];
  for (const [, , uSym] of unresolvedRefs) {
    if (!sampleNames.includes(uSym)) sampleNames.push(uSym);
    if (sampleNames.length >= 5) break;
  }
  unresolvedNote = `, ${unresolvedRefs.length} unresolved ref(s) (${sampleNames.join(", ")})`;
} else {
  unresolvedNote = ", 0 unresolved refs";
}

const modCount = expectedPages.size > 0 ? expectedPages.size : Math.max(0, htmlFiles.length - 1);
console.log(
  `==> Link validation PASS: ${htmlFiles.length} HTML pages ` +
    `(${modCount} modules + index.html), ` +
    `${totalHrefs} internal/external refs verified, ` +
    `${totalSymLinks} [symbol] links, ${totalParamLinks} [param] links, 0 broken links` +
    `${unresolvedNote}.`
);
NODE

if [ "$POSTPROCESS_ONLY" -eq 0 ]; then
  OUT_NORM="${OUT_DIR%/}"
  [ -z "$OUT_NORM" ] && OUT_NORM="$OUT_DIR"
  if [ -e "$OUT_NORM" ] && [ ! -d "$OUT_NORM" ]; then
    echo "error: --out path exists and is not a directory: $OUT_NORM" >&2
    exit 1
  fi
  if [ -d "$OUT_NORM" ] && [ ! -w "$OUT_NORM" ]; then
    echo "error: output directory is not writable: $OUT_NORM" >&2
    exit 1
  fi

  NEW_MANIFEST="$STAGE_DIR/new_generated_files.txt"
  node - "$WORK_OUT_DIR" "$NEW_MANIFEST" <<'NODE_MAN'
const fs = require("fs");
const [workDir, outFile] = process.argv.slice(2);
const names = fs
  .readdirSync(workDir, { withFileTypes: true })
  .filter((e) => e.isFile())
  .map((e) => e.name)
  .sort();
fs.writeFileSync(outFile, names.map((n) => n + "\n").join(""), "utf8");
NODE_MAN
  cp -f "$NEW_MANIFEST" "$WORK_OUT_DIR/.zed_api_docs_manifest"

  OUT_PARENT="$(dirname "$OUT_NORM")"
  OUT_BASE="$(basename "$OUT_NORM")"
  mkdir -p "$OUT_PARENT"
  if [ ! -w "$OUT_PARENT" ] && [ ! -d "$OUT_NORM" ]; then
    echo "error: output parent directory is not writable: $OUT_PARENT" >&2
    exit 1
  fi

  # Prefer atomic same-filesystem directory swap once staging + link validation succeed,
  # so a failure never leaves OUT_DIR empty or half-written (W21).
  CAN_SWAP=0
  case "$OUT_NORM" in
    /|/tmp|/var/tmp|"${HOME:-}") CAN_SWAP=0 ;;
    *)
      if [ -w "$OUT_PARENT" ] && [ ! -L "$OUT_NORM" ]; then
        CAN_SWAP=1
      fi
      ;;
  esac

  if [ "$CAN_SWAP" -eq 1 ]; then
    SWAP_DIR="$(mktemp -d "${OUT_PARENT}/.${OUT_BASE}.stage.XXXXXX")"
    cp -a "$WORK_OUT_DIR/." "$SWAP_DIR/"
    chmod 755 "$SWAP_DIR" 2>/dev/null || true
    if [ -d "$OUT_NORM" ]; then
      BACKUP_DIR="${OUT_PARENT}/.${OUT_BASE}.old.$$.$(date +%s)"
      mv "$OUT_NORM" "$BACKUP_DIR"
      if ! mv "$SWAP_DIR" "$OUT_NORM"; then
        mv "$BACKUP_DIR" "$OUT_NORM" || true
        BACKUP_DIR=""
        echo "error: failed to atomically install generated API docs into $OUT_NORM" >&2
        exit 1
      fi
      SWAP_DIR=""
      rm -rf "$BACKUP_DIR"
      BACKUP_DIR=""
    else
      mv "$SWAP_DIR" "$OUT_NORM"
      SWAP_DIR=""
    fi
  else
    mkdir -p "$OUT_NORM"
    GEN_MANIFEST="$OUT_NORM/.zed_api_docs_manifest"
    if [ -f "$GEN_MANIFEST" ]; then
      while IFS= read -r old_f; do
        [ -z "$old_f" ] && continue
        case "$old_f" in
          */*|..|.) continue ;;
        esac
        if ! grep -Fxq "$old_f" "$NEW_MANIFEST"; then
          rm -f "$OUT_NORM/$old_f"
        fi
      done < "$GEN_MANIFEST"
    fi
    while IFS= read -r new_f; do
      [ -z "$new_f" ] && continue
      cp -f "$WORK_OUT_DIR/$new_f" "$OUT_NORM/$new_f"
    done < "$NEW_MANIFEST"
    cp -f "$NEW_MANIFEST" "$GEN_MANIFEST"
  fi
fi
