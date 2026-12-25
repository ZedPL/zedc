#!/usr/bin/env bash
# Compiles and runs the Pure-Zed static HTML API site generator (`zed/tooling/doc_cover/gen_api_site_cli.zed`)
# across all non-test `zed/lib/**/*.zed` standard library packages into `docs/site/api/`, and validates that
# every generated `.html` file has zero broken internal `#anchor` or `.html` links.
#
# Usage:
#   ./scripts/build_api_docs.sh [--strict-links|--deny-warnings] [--out <dir>] [--zedc-bin <bin>]
#
# Environment overrides:
#   ZEDC / ZED_COMPILER  Path to Pure-Zed compiler supporting `emit-obj` (default: `/tmp/stage2_full` or `zedc`)
#   OUT_DIR              Output directory (default: `<repo>/docs/site/api`)
#   CC                   C99 compiler for linking `rt_shim.c` (default: gcc/clang/cc)
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/.." && pwd)"
LIB_DIR="$REPO_ROOT/zed/lib"
CLI_SRC="$REPO_ROOT/zed/tooling/doc_cover/gen_api_site_cli.zed"
RT_SHIM="$REPO_ROOT/zed/selfhost/stage1_driver/rt_shim.c"
OUT_DIR="${OUT_DIR:-$REPO_ROOT/docs/site/api}"
COMPILER="${ZED_COMPILER:-${ZEDC:-}}"
STRICT_LINKS=0
SITE_TITLE="Zed Standard Library API"
CUSTOM_MANIFEST=""
CUSTOM_INPUTS=()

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
    -h|--help)
      sed -n '2,12p' "$0"
      exit 0
      ;;
    *)
      echo "error: unknown argument: $1" >&2
      exit 2
      ;;
  esac
done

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
if [ ! -d "$LIB_DIR" ]; then
  echo "error: missing standard library directory: $LIB_DIR" >&2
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

STAGE_DIR="$(mktemp -d "${TMPDIR:-/tmp}/zed_api_docs_build.XXXXXX")"
cleanup() {
  if [ -n "${STAGE_DIR:-}" ] && [ -d "$STAGE_DIR" ]; then
    rm -rf "$STAGE_DIR"
  fi
}
trap cleanup EXIT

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

MANIFEST="$STAGE_DIR/stdlib_manifest.txt"
if [ -n "$CUSTOM_MANIFEST" ]; then
  if [ ! -f "$CUSTOM_MANIFEST" ]; then
    echo "error: manifest not found: $CUSTOM_MANIFEST" >&2
    exit 1
  fi
  cp "$CUSTOM_MANIFEST" "$MANIFEST"
elif [ "${#CUSTOM_INPUTS[@]}" -gt 0 ]; then
  printf '%s
' "${CUSTOM_INPUTS[@]}" > "$MANIFEST"
else
  (
    cd "$REPO_ROOT"
    find zed/lib -type f -name '*.zed' \
      ! -path '*/tests/*' \
      ! -name '*_test.zed' \
      ! -name '*_tests.zed' \
      ! -name 'tests.zed' \
      ! -name '*_pmu.zed' \
      ! -name '*_pmu_bench.zed' \
      ! -name '*_pmu_neg.zed' \
      ! -name '*_parity.zed' \
      | LC_ALL=C sort
  ) > "$MANIFEST"
fi

PKG_COUNT="$(wc -l < "$MANIFEST" | tr -d ' ')"
if [ "$PKG_COUNT" -eq 0 ]; then
  echo "error: discovered 0 non-test packages under $LIB_DIR" >&2
  exit 1
fi

mkdir -p "$OUT_DIR"
rm -f "$OUT_DIR"/*.html "$OUT_DIR/style.css"

CLI_CMD=("$STAGE_DIR/gen_api_site_cli" --out "$OUT_DIR" --manifest "$MANIFEST" --title "$SITE_TITLE")

echo "==> Generating static HTML API docs for $PKG_COUNT modules into $OUT_DIR ..."
(cd "$REPO_ROOT" && ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 "${CLI_CMD[@]}")

echo "==> Wiring [symbol] links and validating all generated HTML files, CSS theme tokens, and internal #anchor / .html links (strict=$STRICT_LINKS) ..."
python3 - "$OUT_DIR" "$MANIFEST" "$REPO_ROOT" "$STRICT_LINKS" <<'PY'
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
    "Bytes": "Built-in immutable byte buffer (`[int[0..=255]]`).",
    "int": "Built-in signed 64-bit integer.",
    "f64": "Built-in IEEE-754 binary64 floating-point number.",
    "bool": "Built-in boolean (`true` | `false`).",
    "Map": "Built-in persistent key-value map.",
    "Set": "Built-in persistent value set.",
}
id_re = re.compile(r'id="([^"]+)"')
art_re = re.compile(r'(<article class="card api-item" id="([^"]+)"[^>]*>)(.*?)(</article>)', re.S)
doc_re = re.compile(r'(<div class="doc-body">)(.*?)(</div>)', re.S)
tok_re = re.compile(r'(<a [^>]*>.*?</a>|`[^`]*`|\[([A-Za-z_][A-Za-z0-9_.]*)\])', re.S)

struct_fields = {}
global_syms = {}
for fname in sorted(f for f in os.listdir(out_dir) if f.endswith(".html") and f != "index.html"):
    txt = open(os.path.join(out_dir, fname), encoding="utf-8").read()
    for ident in id_re.findall(txt):
        if ident.startswith("struct-") and "-param-" in ident:
            st, fld = ident[len("struct-"):].split("-param-", 1)
            struct_fields.setdefault((st, fld), []).append((fname, ident))
        for pref in ("fn-", "struct-", "type-", "const-"):
            if ident.startswith(pref) and "-param-" not in ident:
                global_syms.setdefault(ident[len(pref):], []).append((fname, ident))

used_builtins = set()
unresolved_refs = []

def link_doc_body(fname, item_id, item_params, body):
    def repl(m):
        full = m.group(1)
        sym = m.group(2)
        if sym is None:
            return full
        if sym in BUILTINS:
            used_builtins.add(sym)
            return f'<a class="doc-sym doc-sym-link" href="index.html#builtin-{sym}" title="{BUILTINS[sym]}"><code>{sym}</code></a>'
        if "." in sym:
            lhs, rhs = sym.split(".", 1)
            cands = struct_fields.get((lhs, rhs))
            if cands:
                target_page, target_id = next((c for c in cands if c[0] == fname), cands[0])
                href = f"#{target_id}" if target_page == fname else f"{target_page}#{target_id}"
                return f'<a class="doc-sym doc-sym-link" href="{href}"><code>{sym}</code></a>'
            if lhs in item_params:
                return f'<a class="doc-sym doc-sym-link doc-param" href="#{item_id}-param-{lhs}"><code>{sym}</code></a>'
        if sym in item_params:
            return f'<a class="doc-sym doc-sym-link doc-param" href="#{item_id}-param-{sym}"><code>{sym}</code></a>'
        cands = global_syms.get(sym)
        if cands and len(cands) == 1:
            target_page, target_id = cands[0]
            href = f"#{target_id}" if target_page == fname else f"{target_page}#{target_id}"
            return f'<a class="doc-sym doc-sym-link" href="{href}"><code>{sym}</code></a>'
        unresolved_refs.append((fname, item_id, sym))
        return full
    return tok_re.sub(repl, body)

for fname in sorted(f for f in os.listdir(out_dir) if f.endswith(".html")):
    fpath = os.path.join(out_dir, fname)
    raw = open(fpath, encoding="utf-8").read()
    upd = raw.replace('<a class="doc-sym doc-param"', '<a class="doc-sym doc-sym-link doc-param"').replace(
        '<a class="doc-sym"', '<a class="doc-sym doc-sym-link"'
    )
    if fname != "index.html":
        hdr_re = re.compile(r'(<header class="topic-header"[^>]*>)(.*?)(</header>)', re.S)
        def fix_hdr(hm):
            inner2 = doc_re.sub(lambda dm: dm.group(1) + link_doc_body(fname, "module", set(), dm.group(2)) + dm.group(3), hm.group(2))
            return hm.group(1) + inner2 + hm.group(3)
        upd = hdr_re.sub(fix_hdr, upd)
        def fix_art(am):
            open_t, item_id, inner, close_t = am.group(1), am.group(2), am.group(3), am.group(4)
            params = set(re.findall(rf'id="{re.escape(item_id)}-param-([^"]+)"', inner))
            inner2 = doc_re.sub(lambda dm: dm.group(1) + link_doc_body(fname, item_id, params, dm.group(2)) + dm.group(3), inner)
            return open_t + inner2 + close_t
        upd = art_re.sub(fix_art, upd)
    if upd != raw:
        open(fpath, "w", encoding="utf-8").write(upd)

if used_builtins:
    idx_f = os.path.join(out_dir, "index.html")
    if os.path.isfile(idx_f):
        idx_raw = open(idx_f, encoding="utf-8").read()
        items_html = "".join(
            f'<div class="sym-row" id="builtin-{b}"><code>{b}</code><span class="sym-sig">{BUILTINS[b]}</span></div>'
            for b in sorted(used_builtins)
        )
        sec = f'<section class="card" id="builtin-types" aria-label="Built-in Prelude Types"><h2>Built-in Prelude Types</h2>{items_html}</section>'
        if "</main>" in idx_raw and 'id="builtin-types"' not in idx_raw:
            open(idx_f, "w", encoding="utf-8").write(idx_raw.replace("</main>", sec + "</main>", 1))

class DocLinkCollector(HTMLParser):
    def __init__(self):
        super().__init__()
        self.ids = set()
        self.dup_ids = []
        self.hrefs = []
        self.sym_links = 0
        self.param_links = 0

    def handle_starttag(self, tag, attrs):
        amap = dict(attrs)
        if "id" in amap and amap["id"] is not None:
            ident = amap["id"]
            if ident in self.ids:
                self.dup_ids.append(ident)
            self.ids.add(ident)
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
with open(manifest_path, encoding="utf-8") as mf:
    for line in mf:
        p = line.strip()
        if not p or p.startswith("#"):
            continue
        mod = p[:-4] if p.endswith(".zed") else p
        mod = mod.lstrip("/\\").replace("/", ".").replace("\\", ".")
        slug = re.sub(r"[^A-Za-z0-9_-]", "_", mod)
        expected_pages.add(slug + ".html")

html_files = sorted(f for f in os.listdir(out_dir) if f.endswith(".html"))
html_set = set(html_files)
missing_pages = sorted(expected_pages - html_set)
for mp in missing_pages:
    errors.append(f"missing expected module HTML page: {mp}")

parsed = {}
total_hrefs = 0
total_sym_links = 0
total_param_links = 0

for fname in html_files:
    fpath = os.path.join(out_dir, fname)
    txt = open(fpath, encoding="utf-8").read()
    if "<style>" in txt:
        errors.append(f"{fname}: expected externalized style.css link, found inline <style>")
    col = DocLinkCollector()
    col.feed(txt)
    for dup in col.dup_ids:
        errors.append(f"{fname}: duplicate HTML id={dup!r}")
    parsed[fname] = col
    total_sym_links += col.sym_links
    total_param_links += col.param_links

for fname, col in parsed.items():
    for tag, href in col.hrefs:
        total_hrefs += 1
        low = href.lower()
        if low.startswith(("javascript:", "data:")):
            errors.append(f"{fname}: unsafe scheme in href={href!r}")
            continue
        if low.startswith(("http://", "https://", "mailto:")):
            continue
        if "#" in href:
            path_part, frag_part = href.split("#", 1)
        else:
            path_part, frag_part = href, ""
        if path_part == "":
            if frag_part not in col.ids:
                errors.append(f"{fname}: broken same-page anchor #{frag_part}")
        else:
            target = os.path.normpath(os.path.join(out_dir, path_part))
            if not os.path.isfile(target) and path_part.startswith("../"):
                fb = os.path.normpath(os.path.join(site_parent_fallback, path_part[3:]))
                if os.path.isfile(fb):
                    target = fb
            if not os.path.isfile(target):
                errors.append(f"{fname}: broken relative link {href!r} -> missing {target}")
            elif frag_part:
                tdir = os.path.dirname(target)
                tbase = os.path.basename(target)
                if tdir == out_dir and tbase in parsed:
                    if frag_part not in parsed[tbase].ids:
                        errors.append(f"{fname}: broken cross-page anchor {href!r}")
                else:
                    tcol = DocLinkCollector()
                    tcol.feed(open(target, encoding="utf-8").read())
                    if frag_part not in tcol.ids:
                        errors.append(f"{fname}: broken external-page anchor {href!r}")

if total_sym_links == 0:
    errors.append("generated HTML site contains 0 clickable [symbol] hyperlinks")
if total_param_links == 0:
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
    f"({len(expected_pages)} modules + index.html), "
    f"{total_hrefs} internal/external hrefs verified, "
    f"{total_sym_links} [symbol] links, {total_param_links} [param] links, 0 broken links."
)
PY
