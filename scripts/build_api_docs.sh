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
python3 - "$WORK_OUT_DIR" "$MANIFEST" "$REPO_ROOT" "$STRICT_LINKS" "$RUN_ROOT" <<'PY'
import html
import os
import re
import sys

out_dir = os.path.abspath(sys.argv[1])
manifest_path = sys.argv[2]
repo_root = os.path.abspath(sys.argv[3])
strict_links = sys.argv[4] == "1" if len(sys.argv) > 4 else False
run_root = os.path.abspath(sys.argv[5]) if len(sys.argv) > 5 and sys.argv[5] else repo_root
site_parent_fallback = os.path.join(repo_root, "docs", "site")

# Ensure every generated HTML symbol/param anchor carries the canonical `doc-sym-link` class
# (preserving existing `doc-sym` and `doc-param` classes and CSS styling).
css_path = os.path.join(out_dir, "style.css")
if os.path.isfile(css_path):
    css_raw = open(css_path, encoding="utf-8").read()
    css_upd = css_raw
    if ".doc-sym-link" not in css_upd:
        css_upd = css_upd.replace(".doc-sym{", ".doc-sym,.doc-sym-link{").replace(
            ".doc-sym:hover{", ".doc-sym:hover,.doc-sym-link:hover{"
        )
    if ".doc-local-sym" not in css_upd:
        css_upd += "\n.doc-local-sym{color:var(--muted);border-bottom:1px dashed var(--border);}\n"
    if css_upd != css_raw:
        open(css_path, "w", encoding="utf-8").write(css_upd)

BUILTINS = {
    "Utf8String": "Built-in immutable UTF-8 string value.",
    "Bytes": "Built-in immutable byte buffer ([int[0..=255]]).",
    "int": "Built-in arbitrary-precision signed integer (inline 64-bit fast path with transparent BigInt promotion).",
    "f64": "Built-in IEEE-754 binary64 floating-point number.",
    "f32": "Built-in IEEE-754 binary32 floating-point number.",
    "bool": "Built-in boolean (true | false).",
    "char": "Built-in Unicode scalar value.",
    "char32": "Built-in 32-bit Unicode scalar value.",
    "Map": "Built-in persistent key-value map.",
    "Set": "Built-in persistent value set.",
    "Vec": "Built-in persistent indexed vector.",
    "Never": "Built-in uninhabited bottom type.",
    "MainArgs": "Built-in entrypoint port and argument record.",
}

h1_mod_re = re.compile(r'<header class="topic-header"[^>]*>.*?<h1><code>([^<]+)</code></h1>', re.S)
art_re = re.compile(r'(<article class="card api-item" id="([^"]+)"[^>]*>)(.*?)(</article>)', re.S)
sig_re = re.compile(r'<pre class="sig-block"><code>(.*?)</code></pre>', re.S)
hdr_re = re.compile(r'(<header class="topic-header"[^>]*>)(.*?)(</header>)', re.S)
doc_re = re.compile(r'(<div class="doc-body">)(.*?)(</div>)', re.S)
script_re = re.compile(r'<script>((?:(?!</script>).)*)</script>', re.S)
# Preserves existing <a> tags, fenced code blocks (``` / ~~~), inline code spans (`...`),
# escaped brackets (\[), and Markdown links ([text](url)); matches intra-doc [symbol] refs
# including dotted and :: qualified paths (matching LSP F12 / hover semantics).
tok_re = re.compile(
    r'(<a\b[^>]*>.*?</a>|```[\s\S]*?```|~~~[\s\S]*?~~~|`[^`]*`|\\\[|(?<![\w)\]\'"\}?;])\[([A-Za-z_][A-Za-z0-9_.:]*)\](?!\())',
    re.S,
)
seg_re = re.compile(r'^[A-Za-z_][A-Za-z0-9_]*$')
param_type_re = re.compile(r'\b([A-Za-z_][A-Za-z0-9_]*)\s*:\s*([A-Za-z_][A-Za-z0-9_]*)')
local_decl_re = re.compile(
    r'^local\s+(?:(struct|type)\s+([A-Za-z_][A-Za-z0-9_]*)\b|([A-Za-z_][A-Za-z0-9_]*)\s*(\(|[:=]))',
    re.M,
)

struct_fields = {}
struct_field_types = {}
mod_struct_fields = {}
global_syms = {}
mod_syms = {}
module_pages = {}
local_syms_by_page = {}
expected_pages = set()


def base_slug_for_manifest_entry(raw_entry):
    mod = raw_entry[:-4] if raw_entry.endswith(".zed") else raw_entry
    parts = [p for p in re.split(r"[./\\]+", mod) if p]
    dot = ".".join(parts)
    if not dot:
        return "module"
    bs = dot.encode("utf-8")
    out = []
    for b in bs:
        if (65 <= b <= 90) or (97 <= b <= 122) or (48 <= b <= 57) or b in (95, 45):
            out.append(chr(b))
        else:
            out.append("_")
    return "".join(out)


used_slugs = {"index"}
slug_counts = {"index": 1}


def alloc_page_fn(raw_entry):
    base = base_slug_for_manifest_entry(raw_entry)
    if base not in used_slugs:
        chosen = base
        slug_counts[base] = 1
    else:
        k = slug_counts.get(base, 1) + 1
        while f"{base}-{k}" in used_slugs:
            k += 1
        chosen = f"{base}-{k}"
        slug_counts[base] = k
    used_slugs.add(chosen)
    return chosen + ".html"


if manifest_path and os.path.isfile(manifest_path):
    with open(manifest_path, encoding="utf-8") as mf:
        for line in mf:
            raw_ln = line.strip()
            if not raw_ln or raw_ln.startswith("#"):
                continue
            if "\t" in raw_ln:
                mod_col, path_col = raw_ln.split("\t", 1)
                page_fn = alloc_page_fn(mod_col.strip())
                rel_disk = path_col.strip()
            else:
                page_fn = alloc_page_fn(raw_ln)
                rel_disk = raw_ln
            expected_pages.add(page_fn)
            src_path = rel_disk if os.path.isabs(rel_disk) else os.path.join(run_root, rel_disk)
            if os.path.isfile(src_path):
                src_txt = open(src_path, encoding="utf-8").read()
                lmap = local_syms_by_page.setdefault(page_fn, {})
                for lm in local_decl_re.finditer(src_txt):
                    if lm.group(1):
                        lmap[lm.group(2)] = f"local {lm.group(1)} {lm.group(2)}"
                    else:
                        kind_lbl = "fn" if lm.group(4) == "(" else "const"
                        lmap[lm.group(3)] = f"local {kind_lbl} {lm.group(3)}"


def module_keys_for(mod_dot):
    parts = [p for p in mod_dot.split(".") if p]
    keys = set()
    for i in range(len(parts)):
        keys.add(".".join(parts[i:]))
    return keys


def parse_param_types(sig_text):
    out = {}
    is_struct = sig_text.lstrip().startswith("struct ")
    open_ch, close_ch = ("{", "}") if is_struct else ("(", ")")
    start = sig_text.find(open_ch)
    if start < 0:
        alt_open, alt_close = ("(", ")") if is_struct else ("{", "}")
        start = sig_text.find(alt_open)
        if start < 0:
            return out
        open_ch, close_ch = alt_open, alt_close
    depth = 0
    end = len(sig_text)
    for i in range(start, len(sig_text)):
        ch = sig_text[i]
        if ch == open_ch:
            depth += 1
        elif ch == close_ch:
            depth -= 1
            if depth == 0:
                end = i
                break
    body = sig_text[start + 1 : end]
    for pm in param_type_re.finditer(body):
        out[pm.group(1)] = pm.group(2)
    return out


def main_slice(txt):
    idx = txt.find("<main")
    return (txt[:idx], txt[idx:]) if idx >= 0 else ("", txt)


html_files = sorted(f for f in os.listdir(out_dir) if f.endswith(".html"))
mod_html_files = [f for f in html_files if f != "index.html"]

# Pass 1: Index declarations, struct fields, and field types from <main> only (skips repeated sidebars).
for fname in mod_html_files:
    txt = open(os.path.join(out_dir, fname), encoding="utf-8").read()
    _, body_part = main_slice(txt)
    hm = h1_mod_re.search(body_part)
    mod_dot = html.unescape(hm.group(1)).strip() if hm else fname[:-5].replace("_", ".")
    mkeys = module_keys_for(mod_dot)
    for mk in mkeys:
        module_pages.setdefault(mk, []).append((fname, f"module {mod_dot}"))

    for am in art_re.finditer(body_part):
        item_id = am.group(2)
        inner = am.group(3)
        sm = sig_re.search(inner)
        sig_txt = html.unescape(sm.group(1)).strip() if sm else item_id
        for pref in ("fn-", "struct-", "type-", "const-"):
            if item_id.startswith(pref):
                short_name = item_id[len(pref):]
                global_syms.setdefault(short_name, []).append((fname, item_id, sig_txt))
                for mk in mkeys:
                    mod_syms.setdefault((mk, short_name), []).append((fname, item_id, sig_txt))
                if pref == "struct-":
                    f_types = parse_param_types(sig_txt)
                    for fld in re.findall(rf'id="{re.escape(item_id)}-param-([^"]+)"', inner):
                        ft = f_types.get(fld)
                        ftip = f"field {short_name}.{fld}: {ft}" if ft else f"field {short_name}.{fld}"
                        entry = (fname, f"{item_id}-param-{fld}", ftip)
                        struct_fields.setdefault((short_name, fld), []).append(entry)
                        if ft:
                            struct_field_types.setdefault((short_name, fld), []).append((fname, ft))
                        for mk in mkeys:
                            mod_struct_fields.setdefault((mk, short_name, fld), []).append(entry)
                break


def pick_candidate(cands, cur_fname):
    if not cands:
        return None
    same = [c for c in cands if c[0] == cur_fname]
    if len(same) == 1:
        return same[0]
    if len(cands) == 1:
        return cands[0]
    return None


def make_sym_anchor(sym, href, tooltip="", extra_cls=""):
    cls = "doc-sym doc-sym-link" + (f" {extra_cls}" if extra_cls else "")
    t_attr = f' title="{html.escape(tooltip, quote=True)}"' if tooltip else ""
    return f'<a class="{cls}" href="{html.escape(href, quote=True)}"{t_attr}><code>{html.escape(sym)}</code></a>'


def normalize_sym_ref(raw):
    if "::" in raw:
        raw = raw.replace("::", ".")
    if ":" in raw:
        return None
    parts = raw.split(".")
    if not parts or any(not seg_re.match(p) for p in parts):
        return None
    return ".".join(parts)


used_builtins = set()
unresolved_refs = []


def resolve_param_field_chain(fname, parts, param_types):
    cur_ty = param_types.get(parts[0])
    if not cur_ty:
        return None
    cur_page = fname
    hit = None
    for fld in parts[1:]:
        hit = pick_candidate(struct_fields.get((cur_ty, fld)), cur_page)
        if not hit:
            return None
        cur_page = hit[0]
        ft_hit = pick_candidate(struct_field_types.get((cur_ty, fld)), cur_page)
        cur_ty = ft_hit[1] if ft_hit else None
        if cur_ty is None and fld is not parts[-1]:
            pass
    return hit


def link_doc_body(fname, item_id, item_params, param_types, body):
    local_syms = local_syms_by_page.get(fname)

    def repl(m):
        full = m.group(1)
        raw_sym = m.group(2)
        if raw_sym is None:
            return full
        norm = normalize_sym_ref(raw_sym)
        if norm is None:
            return full

        if "." not in norm:
            # 1. Owning item parameter or struct field (matches LSP local scope priority).
            if norm in item_params:
                pt = param_types.get(norm)
                ptip = f"param {norm}: {pt}" if pt else f"param {norm}"
                return make_sym_anchor(raw_sym, f"#{item_id}-param-{norm}", ptip, "doc-param")
            # 2. Same-module `local` declaration directly after parameters (before other modules' public symbols).
            if local_syms and norm in local_syms:
                tip = html.escape(local_syms[norm], quote=True)
                return f'<code class="doc-local-sym" title="{tip}">{html.escape(raw_sym)}</code>'
            # 3. Same-module public declaration first, then unambiguous global declaration.
            hit = pick_candidate(global_syms.get(norm), fname)
            if hit:
                target_page, target_id, sig_txt = hit
                href = f"#{target_id}" if target_page == fname else f"{target_page}#{target_id}"
                return make_sym_anchor(raw_sym, href, sig_txt)
            # 4. Built-in prelude type.
            if norm in BUILTINS:
                used_builtins.add(norm)
                return make_sym_anchor(raw_sym, f"index.html#builtin-{norm}", BUILTINS[norm])
            # 5. Unambiguous module short name.
            mhit = pick_candidate(module_pages.get(norm), fname)
            if mhit:
                target_page, mtip = mhit
                return make_sym_anchor(raw_sym, target_page, mtip)
            unresolved_refs.append((fname, item_id, raw_sym))
            return full

        parts = norm.split(".")
        # Qualified reference (`Struct.field`, `param.field[.subfield...]`, `mod.sym`, `mod.Struct.field`, `a.b.mod`).
        if len(parts) == 2:
            lhs, rhs = parts
            fhit = pick_candidate(struct_fields.get((lhs, rhs)), fname)
            if fhit:
                target_page, target_id, ftip = fhit
                href = f"#{target_id}" if target_page == fname else f"{target_page}#{target_id}"
                return make_sym_anchor(raw_sym, href, ftip)

        if parts[0] in item_params:
            chain_hit = resolve_param_field_chain(fname, parts, param_types)
            if chain_hit:
                target_page, target_id, ftip = chain_hit
                href = f"#{target_id}" if target_page == fname else f"{target_page}#{target_id}"
                return make_sym_anchor(raw_sym, href, ftip)
            if len(parts) == 2:
                return make_sym_anchor(raw_sym, f"#{item_id}-param-{parts[0]}", f"param {parts[0]}", "doc-param")

        if len(parts) >= 3:
            mpfx = ".".join(parts[:-2])
            st_name, fld_name = parts[-2], parts[-1]
            mfhit = pick_candidate(mod_struct_fields.get((mpfx, st_name, fld_name)), fname)
            if mfhit:
                target_page, target_id, ftip = mfhit
                href = f"#{target_id}" if target_page == fname else f"{target_page}#{target_id}"
                return make_sym_anchor(raw_sym, href, ftip)

        mod_pfx, leaf = norm.rsplit(".", 1)
        mshit = pick_candidate(mod_syms.get((mod_pfx, leaf)), fname)
        if mshit:
            target_page, target_id, sig_txt = mshit
            href = f"#{target_id}" if target_page == fname else f"{target_page}#{target_id}"
            return make_sym_anchor(raw_sym, href, sig_txt)

        mphit = pick_candidate(module_pages.get(norm), fname)
        if mphit:
            target_page, mtip = mphit
            return make_sym_anchor(raw_sym, target_page, mtip)

        unresolved_refs.append((fname, item_id, raw_sym))
        return full

    return tok_re.sub(repl, body)


comment_re = re.compile(r'<!--[\s\S]*?-->')
tag_attr_re = re.compile(r'<([a-zA-Z][a-zA-Z0-9:-]*)\s+([^>]+)>')
quoted_val_re = re.compile(r'"[^"]*"|\'[^\']*\'')
id_val_re = re.compile(r'\bid\s*=\s*(?:"([^"]*)"|\'([^\']*)\')', re.I)
href_val_re = re.compile(r'\bhref\s*=\s*(?:"([^"]*)"|\'([^\']*)\')', re.I)
src_val_re = re.compile(r'\bsrc\s*=\s*(?:"([^"]*)"|\'([^\']*)\')', re.I)
cls_val_re = re.compile(r'\bclass\s*=\s*(?:"([^"]*)"|\'([^\']*)\')', re.I)
style_attr_re = re.compile(r'(?:^|\s)style\s*=', re.I)
on_attr_re = re.compile(r'(?:^|\s)on[a-z]+\s*=', re.I)
stale_path_re = re.compile(
    r'(?:crates/zed(?:c|-)|target/(?:release|debug)/|cargo\s+(?:build|run|test)|/(?:home|working_dir)/)',
    re.I,
)
inline_script_re = re.compile(r'<script\b(?![^>]*\bsrc=)[^>]*>', re.I)
inline_style_tag_re = re.compile(r'<style\b', re.I)
version_chrome_re = re.compile(r'\bv0\.\d+\.\d+\b', re.I)


def collect_html_refs(txt):
    scan = comment_re.sub("", txt) if "<!--" in txt else txt
    ids = set()
    dup_ids = []
    hrefs = []
    srcs = []
    sym_links = 0
    param_links = 0
    param_chips = 0
    has_style_attr = False
    has_on_attr = False
    for m in tag_attr_re.finditer(scan):
        tag = m.group(1).lower()
        attrs = m.group(2)
        if not has_style_attr and ("style" in attrs or "STYLE" in attrs):
            if style_attr_re.search(attrs) and style_attr_re.search(quoted_val_re.sub('""', attrs)):
                has_style_attr = True
        if not has_on_attr and ("on" in attrs or "ON" in attrs):
            if on_attr_re.search(attrs) and on_attr_re.search(quoted_val_re.sub('""', attrs)):
                has_on_attr = True
        if "id" in attrs or "ID" in attrs or "Id" in attrs:
            im = id_val_re.search(attrs)
            if im:
                ident = html.unescape(im.group(1) if im.group(1) is not None else im.group(2))
                if ident in ids:
                    dup_ids.append(ident)
                ids.add(ident)
        if tag == "code" and "param-chip" in attrs:
            cm = cls_val_re.search(attrs)
            if cm:
                cls = cm.group(1) if cm.group(1) is not None else cm.group(2)
                if "param-chip" in cls.split():
                    param_chips += 1
        elif tag in ("a", "link") and ("href" in attrs or "HREF" in attrs or "Href" in attrs):
            hm = href_val_re.search(attrs)
            if hm:
                href = html.unescape(hm.group(1) if hm.group(1) is not None else hm.group(2))
                hrefs.append((tag, href))
                if tag == "a" and "doc-sym-link" in attrs:
                    cm = cls_val_re.search(attrs)
                    if cm:
                        classes = (cm.group(1) if cm.group(1) is not None else cm.group(2)).split()
                        if "doc-sym-link" in classes:
                            if "doc-param" in classes:
                                param_links += 1
                            else:
                                sym_links += 1
        elif tag in ("script", "img") and ("src" in attrs or "SRC" in attrs or "Src" in attrs):
            sm = src_val_re.search(attrs)
            if sm:
                src = html.unescape(sm.group(1) if sm.group(1) is not None else sm.group(2))
                srcs.append((tag, src))
    return ids, dup_ids, hrefs, srcs, sym_links, param_links, param_chips, has_style_attr, has_on_attr


errors = []
parsed = {}
total_hrefs = 0
total_sym_links = 0
total_param_links = 0
total_param_chips = 0
api_js_body = None
uses_api_js = False

# Pass 2+3 combined: rewrite [symbol] links, externalize api.js, and collect IDs/links in one read per file.
# Process index.html last so used_builtins is complete before rendering #builtin-types.
ordered_files = mod_html_files + (["index.html"] if "index.html" in html_files else [])

for fname in ordered_files:
    fpath = os.path.join(out_dir, fname)
    raw = open(fpath, encoding="utf-8").read()
    upd = (
        raw.replace('<a class="doc-sym doc-param"', '<a class="doc-sym doc-sym-link doc-param"')
        .replace('<a class="doc-sym"', '<a class="doc-sym doc-sym-link"')
        .replace('<a class="zed-doc-link"', '<a class="doc-sym doc-sym-link"')
        .replace('<a class="nav-pill" href="../index.html">Zed Docs</a>',
                 '<a class="nav-pill" href="../index.html">Zed Docs &amp; Playground</a>')
    )
    if "<script>" in upd:
        sm = script_re.search(upd)
        if sm and sm.group(1).strip():
            if api_js_body is None:
                api_js_body = sm.group(1).strip() + "\n"
            upd = script_re.sub('<script src="api.js" defer></script>', upd)

    if fname != "index.html":
        prefix, body_part = main_slice(upd)

        def fix_hdr(hm):
            inner2 = doc_re.sub(
                lambda dm: dm.group(1) + link_doc_body(fname, "module", set(), {}, dm.group(2)) + dm.group(3),
                hm.group(2),
            )
            return hm.group(1) + inner2 + hm.group(3)

        def fix_art(am):
            open_t, item_id, inner, close_t = am.group(1), am.group(2), am.group(3), am.group(4)
            params = set(re.findall(rf'id="{re.escape(item_id)}-param-([^"]+)"', inner))
            sgm = sig_re.search(inner)
            p_types = parse_param_types(html.unescape(sgm.group(1))) if sgm else {}
            inner2 = doc_re.sub(
                lambda dm: dm.group(1) + link_doc_body(fname, item_id, params, p_types, dm.group(2)) + dm.group(3),
                inner,
            )
            return open_t + inner2 + close_t

        body_part = hdr_re.sub(fix_hdr, body_part)
        body_part = art_re.sub(fix_art, body_part)
        upd = prefix + body_part
    elif used_builtins and "</main>" in upd and 'id="builtin-types"' not in upd:
        items_html = "".join(
            f'<div class="sym-row" id="builtin-{b}"><code>{b}</code>'
            f'<span class="sym-sig">{html.escape(BUILTINS[b])}</span></div>'
            for b in sorted(used_builtins)
        )
        sec = (
            '<section class="card" id="builtin-types" aria-label="Built-in Prelude Types">'
            f'<h2>Built-in Prelude Types</h2>{items_html}</section>'
        )
        upd = upd.replace("</main>", sec + "</main>", 1)

    if upd != raw:
        open(fpath, "w", encoding="utf-8").write(upd)

    if inline_style_tag_re.search(upd):
        errors.append(f"{fname}: expected externalized style.css link, found inline <style>")
    if inline_script_re.search(upd):
        errors.append(f"{fname}: expected externalized api.js script, found inline <script>")
    sm_stale = stale_path_re.search(upd)
    if sm_stale:
        errors.append(f"{fname}: stale Rust or host path detected ({sm_stale.group(0)!r})")
    if fname == "index.html":
        hdr_m = re.search(r'<title>.*?</title>|<header\b[^>]*>.*?</header>', upd, re.S)
        if hdr_m and version_chrome_re.search(hdr_m.group(0)):
            errors.append(f"{fname}: stale version number leaked in API landing chrome")
    ids, dup_ids, hrefs, srcs, sl, pl, pc, has_style_attr, has_on_attr = collect_html_refs(upd)
    if has_style_attr:
        errors.append(f"{fname}: CSP violation: found inline style= attribute")
    if has_on_attr:
        errors.append(f"{fname}: CSP violation: found inline event handler on*= attribute")
    for dup in dup_ids:
        errors.append(f"{fname}: duplicate HTML id={dup!r}")
    if any(src == "api.js" for _, src in srcs):
        uses_api_js = True
    parsed[fname] = (ids, hrefs, srcs)
    total_sym_links += sl
    total_param_links += pl
    total_param_chips += pc

api_js_path = os.path.join(out_dir, "api.js")
if api_js_body is not None:
    open(api_js_path, "w", encoding="utf-8").write(api_js_body)

if uses_api_js:
    if not os.path.isfile(api_js_path) or os.path.getsize(api_js_path) == 0:
        errors.append(f"missing or empty external script: {api_js_path}")
    else:
        js_txt = open(api_js_path, encoding="utf-8").read()
        for bad_tok in ("eval(", "new Function", "innerHTML", "outerHTML", "document.write", "http://", "https://"):
            if bad_tok in js_txt:
                errors.append(f"api.js CSP/security violation: forbidden token {bad_tok!r}")

idx_path = os.path.join(out_dir, "index.html")
if not os.path.isfile(css_path) or os.path.getsize(css_path) == 0:
    errors.append(f"missing or empty stylesheet: {css_path}")
else:
    css_txt = open(css_path, encoding="utf-8").read()
    for tok in ("--bg:#0c111b", "--accent:#38bdf8", 'html[data-theme="light"]', "--bg:#f6f8fc"):
        if tok not in css_txt:
            errors.append(f"style.css missing expected theme token: {tok}")
    if "http://" in css_txt or "https://" in css_txt:
        errors.append("style.css contains external network URL")

if not os.path.isfile(idx_path) or os.path.getsize(idx_path) == 0:
    errors.append(f"missing or empty index page: {idx_path}")

html_set = set(html_files)
missing_pages = sorted(expected_pages - html_set)
for mp in missing_pages:
    errors.append(f"missing expected module HTML page: {mp}")

if "index.html" in parsed:
    idx_hrefs = [h for _, h in parsed["index.html"][1]]
    if not any(h == "../index.html" or h.startswith("../index.html#") for h in idx_hrefs):
        errors.append("index.html: missing link back to Docs & Playground (../index.html)")

ext_ids_cache = {}
file_exists_cache = {}
for fname, (col_ids, col_hrefs, col_srcs) in parsed.items():
    for tag, ref in col_hrefs + col_srcs:
        total_hrefs += 1
        low = ref.strip().lower()
        if not low:
            errors.append(f"{fname}: empty {tag} link attribute")
            continue
        if low.startswith(("javascript:", "vbscript:", "data:")):
            errors.append(f"{fname}: unsafe scheme in {tag} ref={ref!r}")
            continue
        if low.startswith(("http://", "https://", "mailto:")):
            continue
        if "#" in ref:
            path_part, frag_part = ref.split("#", 1)
        else:
            path_part, frag_part = ref, ""
        if path_part == "":
            if frag_part and frag_part not in col_ids:
                errors.append(f"{fname}: broken same-page anchor #{frag_part}")
        else:
            if path_part in parsed:
                if frag_part and frag_part not in parsed[path_part][0]:
                    errors.append(f"{fname}: broken cross-page anchor {ref!r}")
                continue
            target = file_exists_cache.get(path_part)
            if target is None:
                cand = os.path.normpath(os.path.join(out_dir, path_part))
                if not os.path.isfile(cand) and path_part.startswith("../"):
                    fb = os.path.normpath(os.path.join(site_parent_fallback, path_part[3:]))
                    if os.path.isfile(fb):
                        cand = fb
                target = cand if os.path.isfile(cand) else ""
                file_exists_cache[path_part] = target
            if not target:
                errors.append(f"{fname}: broken relative link {ref!r} -> missing {os.path.normpath(os.path.join(out_dir, path_part))}")
            elif frag_part:
                tdir = os.path.dirname(target)
                tbase = os.path.basename(target)
                if tdir == out_dir and tbase in parsed:
                    if frag_part not in parsed[tbase][0]:
                        errors.append(f"{fname}: broken cross-page anchor {ref!r}")
                else:
                    tids = ext_ids_cache.get(target)
                    if tids is None:
                        tids = collect_html_refs(open(target, encoding="utf-8").read())[0]
                        ext_ids_cache[target] = tids
                    if frag_part not in tids:
                        errors.append(f"{fname}: broken external-page anchor {ref!r}")

if total_sym_links == 0:
    errors.append("generated HTML site contains 0 clickable [symbol] hyperlinks")
if total_param_chips > 0 and total_param_links == 0:
    errors.append("generated HTML site contains 0 clickable [param] hyperlinks")
if strict_links and unresolved_refs:
    for u_fn, u_item, u_sym in unresolved_refs:
        errors.append(f"{u_fn}: unresolved doc link [{u_sym}] in #{u_item}")

if errors:
    for e in errors[:50]:
        print(f"LINK_CHECK_FAIL: {e}", file=sys.stderr)
    print(f"error: {len(errors)} validation failure(s) in {out_dir}", file=sys.stderr)
    sys.exit(1)

if unresolved_refs:
    sample_names = []
    for _, _, u_sym in unresolved_refs:
        if u_sym not in sample_names:
            sample_names.append(u_sym)
        if len(sample_names) >= 5:
            break
    unresolved_note = f", {len(unresolved_refs)} unresolved ref(s) ({', '.join(sample_names)})"
else:
    unresolved_note = ", 0 unresolved refs"

print(
    f"==> Link validation PASS: {len(html_files)} HTML pages "
    f"({len(expected_pages) if expected_pages else max(0, len(html_files) - 1)} modules + index.html), "
    f"{total_hrefs} internal/external refs verified, "
    f"{total_sym_links} [symbol] links, {total_param_links} [param] links, 0 broken links"
    f"{unresolved_note}."
)
PY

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
  python3 - "$WORK_OUT_DIR" "$NEW_MANIFEST" <<'PY_MAN'
import os, sys
work_dir, out_file = sys.argv[1], sys.argv[2]
names = sorted(
    e.name for e in os.scandir(work_dir)
    if e.is_file(follow_symlinks=False)
)
with open(out_file, "w", encoding="utf-8") as fh:
    for n in names:
        fh.write(n + "\n")
PY_MAN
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
