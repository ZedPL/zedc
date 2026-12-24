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

PKG_COUNT="$(wc -l < "$MANIFEST" | tr -d ' ')"
if [ "$PKG_COUNT" -eq 0 ]; then
  echo "error: discovered 0 non-test packages under $LIB_DIR" >&2
  exit 1
fi

mkdir -p "$OUT_DIR"
rm -f "$OUT_DIR"/*.html "$OUT_DIR/style.css"

CLI_CMD=("$STAGE_DIR/gen_api_site_cli" --out "$OUT_DIR" --manifest "$MANIFEST" --title "$SITE_TITLE")
if [ "$STRICT_LINKS" -eq 1 ]; then
  CLI_CMD+=(--deny-warnings)
fi

echo "==> Generating static HTML API docs for $PKG_COUNT stdlib modules into $OUT_DIR ..."
(cd "$REPO_ROOT" && ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 "${CLI_CMD[@]}")

echo "==> Wiring doc-sym-link class and validating all generated HTML files, CSS theme tokens, and internal #anchor / .html links ..."
python3 - "$OUT_DIR" "$MANIFEST" "$REPO_ROOT" <<'PY'
import os
import re
import sys
from html.parser import HTMLParser

out_dir = os.path.abspath(sys.argv[1])
manifest_path = sys.argv[2]
repo_root = os.path.abspath(sys.argv[3])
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

for fname in sorted(f for f in os.listdir(out_dir) if f.endswith(".html")):
    fpath = os.path.join(out_dir, fname)
    raw = open(fpath, encoding="utf-8").read()
    upd = raw.replace('<a class="doc-sym doc-param"', '<a class="doc-sym doc-sym-link doc-param"').replace(
        '<a class="doc-sym"', '<a class="doc-sym doc-sym-link"'
    )
    if upd != raw:
        open(fpath, "w", encoding="utf-8").write(upd)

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
        mod = mod.replace("/", ".").replace("\\", ".")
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
