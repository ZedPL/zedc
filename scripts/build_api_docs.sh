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
#   CC                   C99 compiler for linking `rt_shim.c` (default: gcc/clang/cc)
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/.." && pwd)"
LIB_DIR="$REPO_ROOT/zed/lib"
CLI_SRC="$REPO_ROOT/zed/tooling/doc_cover/gen_api_site_cli.zed"
RT_SHIM="$REPO_ROOT/zed/selfhost/stage1_driver/rt_shim.c"
OUT_DIR="${OUT_DIR:-$REPO_ROOT/docs/site/api}"
COMPILER="${ZED_COMPILER:-${ZEDC:-}}"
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
cleanup() {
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
    if [ -x "/tmp/stage2_full" ]; then
      COMPILER="/tmp/stage2_full"
    elif command -v zedc >/dev/null 2>&1; then
      COMPILER="$(command -v zedc)"
    else
      echo "error: no Zed compiler found (expected /tmp/stage2_full or zedc on PATH)" >&2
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
  if [ ! -f "$RT_SHIM" ]; then
    echo "error: missing runtime shim: $RT_SHIM" >&2
    exit 1
  fi

  CC_BIN=""
  if [ -n "${CC:-}" ] && command -v "$CC" >/dev/null 2>&1; then
    CC_BIN="$CC"
  else
    for cand in gcc clang cc; do
      if command -v "$cand" >/dev/null 2>&1; then
        CC_BIN="$cand"
        break
      fi
    done
  fi
  if [ -z "$CC_BIN" ]; then
    echo "error: no C99 compiler (gcc/clang/cc) found on PATH" >&2
    exit 1
  fi

  echo "==> Compiling Pure-Zed CLI ($CLI_SRC) via $COMPILER ..."
  "$COMPILER" emit-obj "$CLI_SRC" "$STAGE_DIR/gen_api_site_cli.o"

  cat > "$STAGE_DIR/entry.c" <<'EOF'
#include <stdint.h>
extern void s1_init_argv(int argc, char **argv);
extern int64_t zed_main(int64_t m);
int main(int argc, char **argv) {
    s1_init_argv(argc, argv);
    return (int)zed_main(0);
}
EOF

  "$CC_BIN" -O2 -fno-strict-aliasing \
    "$STAGE_DIR/entry.c" "$RT_SHIM" "$STAGE_DIR/gen_api_site_cli.o" \
    -o "$STAGE_DIR/gen_api_site_cli"

  mkdir -p "$OUT_DIR"
  rm -f "$OUT_DIR"/*.html "$OUT_DIR/style.css" "$OUT_DIR/api.js"

  CLI_CMD=("$STAGE_DIR/gen_api_site_cli" --out "$OUT_DIR" --manifest "$MANIFEST" --title "$SITE_TITLE")
  RUN_ROOT="$REPO_ROOT"
  if [ "$USE_SYMLINK_ROOT" -eq 1 ]; then
    RUN_ROOT="$SRC_ROOT"
  fi

  if [ -n "$LIBZED_SRC_DIR" ]; then
    echo "==> Generating static HTML API docs for $PKG_COUNT modules (zed/lib + libzed) into $OUT_DIR ..."
  else
    echo "==> Generating static HTML API docs for $PKG_COUNT modules (zed/lib) into $OUT_DIR ..."
  fi
  (cd "$RUN_ROOT" && ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 "${CLI_CMD[@]}")
else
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
python3 - "$OUT_DIR" "$MANIFEST" "$REPO_ROOT" "$STRICT_LINKS" <<'PY'
import html
import os
import re
import sys
from html.parser import HTMLParser

out_dir = os.path.abspath(sys.argv[1])
manifest_path = sys.argv[2]
repo_root = os.path.abspath(sys.argv[3])
strict_links = sys.argv[4] == "1" if len(sys.argv) > 4 else False
site_parent_fallback = os.path.join(repo_root, "docs", "site")

# Ensure every generated HTML symbol/param anchor carries the canonical `doc-sym-link` class
# (preserving existing `doc-sym` and `doc-param` classes and CSS styling).
css_path = os.path.join(out_dir, "style.css")
if os.path.isfile(css_path):
    css_raw = open(css_path, encoding="utf-8").read()
    if ".doc-sym-link" not in css_raw:
        css_upd = css_raw.replace(".doc-sym{", ".doc-sym,.doc-sym-link{").replace(
            ".doc-sym:hover{", ".doc-sym:hover,.doc-sym-link:hover{"
        )
        open(css_path, "w", encoding="utf-8").write(css_upd)

BUILTINS = {
    "Utf8String": "Built-in immutable UTF-8 string value.",
    "Bytes": "Built-in immutable byte buffer ([int[0..=255]]).",
    "int": "Built-in signed 64-bit integer.",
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

id_re = re.compile(r'id="([^"]+)"')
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
    r'(<a\b[^>]*>.*?</a>|```[\s\S]*?```|~~~[\s\S]*?~~~|`[^`]*`|\\\[|\[([A-Za-z_][A-Za-z0-9_.:]*)\](?!\())',
    re.S,
)
seg_re = re.compile(r'^[A-Za-z_][A-Za-z0-9_]*$')
param_type_re = re.compile(r'\b([A-Za-z_][A-Za-z0-9_]*)\s*:\s*([A-Za-z_][A-Za-z0-9_]*)')

struct_fields = {}
mod_struct_fields = {}
global_syms = {}
mod_syms = {}
module_pages = {}


def module_keys_for(mod_dot):
    parts = [p for p in mod_dot.split(".") if p]
    keys = set()
    for i in range(len(parts)):
        keys.add(".".join(parts[i:]))
    return keys


def parse_param_types(sig_text):
    out = {}
    m = re.search(r'\(([^)]*)\)|\{([^}]*)\}', sig_text)
    if not m:
        return out
    body = m.group(1) if m.group(1) is not None else m.group(2)
    for pm in param_type_re.finditer(body):
        out[pm.group(1)] = pm.group(2)
    return out


for fname in sorted(f for f in os.listdir(out_dir) if f.endswith(".html") and f != "index.html"):
    txt = open(os.path.join(out_dir, fname), encoding="utf-8").read()
    hm = h1_mod_re.search(txt)
    mod_dot = html.unescape(hm.group(1)).strip() if hm else fname[:-5].replace("_", ".")
    mkeys = module_keys_for(mod_dot)
    for mk in mkeys:
        module_pages.setdefault(mk, []).append((fname, f"module {mod_dot}"))

    for am in art_re.finditer(txt):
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


def link_doc_body(fname, item_id, item_params, param_types, body):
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
            # 2. Same-module declaration first, then unambiguous global declaration.
            hit = pick_candidate(global_syms.get(norm), fname)
            if hit:
                target_page, target_id, sig_txt = hit
                href = f"#{target_id}" if target_page == fname else f"{target_page}#{target_id}"
                return make_sym_anchor(raw_sym, href, sig_txt)
            # 3. Built-in prelude type.
            if norm in BUILTINS:
                used_builtins.add(norm)
                return make_sym_anchor(raw_sym, f"index.html#builtin-{norm}", BUILTINS[norm])
            # 4. Unambiguous module short name.
            mhit = pick_candidate(module_pages.get(norm), fname)
            if mhit:
                target_page, mtip = mhit
                return make_sym_anchor(raw_sym, target_page, mtip)
            unresolved_refs.append((fname, item_id, raw_sym))
            return full

        parts = norm.split(".")
        # Qualified reference (`Struct.field`, `mod.sym`, `mod.Struct.field`, `param.field`, `a.b.mod`).
        if len(parts) == 2:
            lhs, rhs = parts
            fhit = pick_candidate(struct_fields.get((lhs, rhs)), fname)
            if fhit:
                target_page, target_id, ftip = fhit
                href = f"#{target_id}" if target_page == fname else f"{target_page}#{target_id}"
                return make_sym_anchor(raw_sym, href, ftip)
            # Receiver/parameter field (`param.field`): resolve via declared type if known, else param anchor.
            if lhs in item_params:
                lhs_ty = param_types.get(lhs)
                if lhs_ty:
                    tfhit = pick_candidate(struct_fields.get((lhs_ty, rhs)), fname)
                    if tfhit:
                        target_page, target_id, ftip = tfhit
                        href = f"#{target_id}" if target_page == fname else f"{target_page}#{target_id}"
                        return make_sym_anchor(raw_sym, href, ftip)
                return make_sym_anchor(raw_sym, f"#{item_id}-param-{lhs}", f"param {lhs}", "doc-param")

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


api_js_body = None
for fname in sorted(f for f in os.listdir(out_dir) if f.endswith(".html")):
    fpath = os.path.join(out_dir, fname)
    raw = open(fpath, encoding="utf-8").read()
    upd = (
        raw.replace('<a class="doc-sym doc-param"', '<a class="doc-sym doc-sym-link doc-param"')
        .replace('<a class="doc-sym"', '<a class="doc-sym doc-sym-link"')
        .replace('<a class="zed-doc-link"', '<a class="doc-sym doc-sym-link"')
        .replace('<a class="nav-pill" href="../index.html">Zed Docs</a>',
                 '<a class="nav-pill" href="../index.html">Zed Docs &amp; Playground</a>')
    )
    sm = script_re.search(upd)
    if sm and sm.group(1).strip():
        if api_js_body is None:
            api_js_body = sm.group(1).strip() + "\n"
        upd = script_re.sub('<script src="api.js" defer></script>', upd)

    if fname != "index.html":
        def fix_hdr(hm):
            inner2 = doc_re.sub(
                lambda dm: dm.group(1) + link_doc_body(fname, "module", set(), {}, dm.group(2)) + dm.group(3),
                hm.group(2),
            )
            return hm.group(1) + inner2 + hm.group(3)

        upd = hdr_re.sub(fix_hdr, upd)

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

        upd = art_re.sub(fix_art, upd)

    if upd != raw:
        open(fpath, "w", encoding="utf-8").write(upd)

if api_js_body is not None:
    open(os.path.join(out_dir, "api.js"), "w", encoding="utf-8").write(api_js_body)

if used_builtins:
    idx_f = os.path.join(out_dir, "index.html")
    if os.path.isfile(idx_f):
        idx_raw = open(idx_f, encoding="utf-8").read()
        items_html = "".join(
            f'<div class="sym-row" id="builtin-{b}"><code>{b}</code>'
            f'<span class="sym-sig">{html.escape(BUILTINS[b])}</span></div>'
            for b in sorted(used_builtins)
        )
        sec = (
            '<section class="card" id="builtin-types" aria-label="Built-in Prelude Types">'
            f'<h2>Built-in Prelude Types</h2>{items_html}</section>'
        )
        if "</main>" in idx_raw and 'id="builtin-types"' not in idx_raw:
            open(idx_f, "w", encoding="utf-8").write(idx_raw.replace("</main>", sec + "</main>", 1))


class DocLinkCollector(HTMLParser):
    def __init__(self):
        super().__init__()
        self.ids = set()
        self.dup_ids = []
        self.hrefs = []
        self.srcs = []
        self.sym_links = 0
        self.param_links = 0
        self.param_chips = 0

    def handle_starttag(self, tag, attrs):
        amap = dict(attrs)
        if "id" in amap and amap["id"] is not None:
            ident = amap["id"]
            if ident in self.ids:
                self.dup_ids.append(ident)
            self.ids.add(ident)
        if tag == "code" and "param-chip" in (amap.get("class") or "").split():
            self.param_chips += 1
        if tag in ("a", "link") and "href" in amap and amap["href"] is not None:
            href = amap["href"]
            cls = amap.get("class") or ""
            self.hrefs.append((tag, href))
            classes = cls.split()
            if tag == "a" and "doc-sym-link" in classes:
                if "doc-param" in classes:
                    self.param_links += 1
                else:
                    self.sym_links += 1
        if tag in ("script", "img") and "src" in amap and amap["src"] is not None:
            self.srcs.append((tag, amap["src"]))


errors = []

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

expected_pages = set()
if manifest_path and os.path.isfile(manifest_path):
    with open(manifest_path, encoding="utf-8") as mf:
        for line in mf:
            raw_ln = line.strip()
            if not raw_ln or raw_ln.startswith("#"):
                continue
            p = raw_ln.split("\t", 1)[0].strip() if "\t" in raw_ln else raw_ln
            mod = p[:-4] if p.endswith(".zed") else p
            mod = mod.lstrip("/\\").replace("/", ".").replace("\\", ".")
            slug = re.sub(r"[^A-Za-z0-9_-]", "_", mod)
            expected_pages.add(slug + ".html")

html_files = sorted(f for f in os.listdir(out_dir) if f.endswith(".html"))
html_set = set(html_files)
missing_pages = sorted(expected_pages - html_set)
for mp in missing_pages:
    errors.append(f"missing expected module HTML page: {mp}")

stale_path_re = re.compile(
    r'(?:crates/zed(?:c|-)|target/(?:release|debug)/|cargo\s+(?:build|run|test)|/(?:home|working_dir)/)',
    re.I,
)
inline_script_re = re.compile(r'<script\b(?![^>]*\bsrc=)[^>]*>', re.I)
version_chrome_re = re.compile(r'\bv0\.\d+\.\d+\b', re.I)

parsed = {}
total_hrefs = 0
total_sym_links = 0
total_param_links = 0
total_param_chips = 0

for fname in html_files:
    fpath = os.path.join(out_dir, fname)
    txt = open(fpath, encoding="utf-8").read()
    if "<style>" in txt:
        errors.append(f"{fname}: expected externalized style.css link, found inline <style>")
    if inline_script_re.search(txt):
        errors.append(f"{fname}: expected externalized api.js script, found inline <script>")
    sm_stale = stale_path_re.search(txt)
    if sm_stale:
        errors.append(f"{fname}: stale Rust or host path detected ({sm_stale.group(0)!r})")
    if fname == "index.html":
        hdr_m = re.search(r'<title>.*?</title>|<header\b[^>]*>.*?</header>', txt, re.S)
        if hdr_m and version_chrome_re.search(hdr_m.group(0)):
            errors.append(f"{fname}: stale version number leaked in API landing chrome")
    col = DocLinkCollector()
    col.feed(txt)
    for dup in col.dup_ids:
        errors.append(f"{fname}: duplicate HTML id={dup!r}")
    parsed[fname] = col
    total_sym_links += col.sym_links
    total_param_links += col.param_links
    total_param_chips += col.param_chips

if "index.html" in parsed:
    idx_hrefs = [h for _, h in parsed["index.html"].hrefs]
    if not any(h == "../index.html" or h.startswith("../index.html#") for h in idx_hrefs):
        errors.append("index.html: missing link back to Docs & Playground (../index.html)")

for fname, col in parsed.items():
    for tag, ref in col.hrefs + col.srcs:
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
            if frag_part and frag_part not in col.ids:
                errors.append(f"{fname}: broken same-page anchor #{frag_part}")
        else:
            target = os.path.normpath(os.path.join(out_dir, path_part))
            if not os.path.isfile(target) and path_part.startswith("../"):
                fb = os.path.normpath(os.path.join(site_parent_fallback, path_part[3:]))
                if os.path.isfile(fb):
                    target = fb
            if not os.path.isfile(target):
                errors.append(f"{fname}: broken relative link {ref!r} -> missing {target}")
            elif frag_part:
                tdir = os.path.dirname(target)
                tbase = os.path.basename(target)
                if tdir == out_dir and tbase in parsed:
                    if frag_part not in parsed[tbase].ids:
                        errors.append(f"{fname}: broken cross-page anchor {ref!r}")
                else:
                    tcol = DocLinkCollector()
                    tcol.feed(open(target, encoding="utf-8").read())
                    if frag_part not in tcol.ids:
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

print(
    f"==> Link validation PASS: {len(html_files)} HTML pages "
    f"({len(expected_pages) if expected_pages else max(0, len(html_files) - 1)} modules + index.html), "
    f"{total_hrefs} internal/external refs verified, "
    f"{total_sym_links} [symbol] links, {total_param_links} [param] links, 0 broken links."
)
PY
