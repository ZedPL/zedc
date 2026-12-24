#!/usr/bin/env bash
# Builds the static HTML API documentation (`docs/site/api/`) for the ZedPL prelude
# (`zed/prelude/`) and pure-Zed standard library packages (`zed/lib/`, `libzed`) using `zedc doc`.
#
# Usage:
#   ./scripts/build_api_docs.sh [--strict-links] [--out <dir>] [--zedc-bin <bin>] [--zedc <bin>]
#
# Environment overrides:
#   ZEDC      Path to the `zedc` binary (default: `zedc` on PATH)
#   OUT_DIR   Output directory (default: `<repo>/docs/site/api`)
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/.." && pwd)"
PRELUDE_DIR="$REPO_ROOT/zed/prelude"
LIBZED_DIR="$REPO_ROOT/zed/lib"
OUT_DIR="${OUT_DIR:-$REPO_ROOT/docs/site/api}"
ZEDC="${ZEDC:-zedc}"
STRICT_LINKS=0
EXTRA_ARGS=()

while [ "$#" -gt 0 ]; do
  case "$1" in
    --strict-links)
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
    --zedc-bin|--zedc)
      flag="$1"
      shift
      if [ "$#" -eq 0 ]; then
        echo "error: $flag requires a binary path" >&2
        exit 2
      fi
      ZEDC="$1"
      shift
      ;;
    --zedc-bin=*)
      ZEDC="${1#--zedc-bin=}"
      if [ -z "$ZEDC" ]; then
        echo "error: --zedc-bin requires a binary path" >&2
        exit 2
      fi
      shift
      ;;
    --zedc=*)
      ZEDC="${1#--zedc=}"
      if [ -z "$ZEDC" ]; then
        echo "error: --zedc requires a binary path" >&2
        exit 2
      fi
      shift
      ;;
    -h|--help)
      sed -n '2,10p' "$0"
      exit 0
      ;;
    *)
      EXTRA_ARGS+=("$1")
      shift
      ;;
  esac
done

if [ ! -d "$PRELUDE_DIR" ]; then
  echo "error: missing prelude directory: $PRELUDE_DIR" >&2
  exit 1
fi
if [ ! -d "$LIBZED_DIR" ]; then
  echo "error: missing libzed directory: $LIBZED_DIR" >&2
  exit 1
fi

if ! command -v "$ZEDC" >/dev/null 2>&1; then
  echo "error: \`$ZEDC\` not found on PATH (pass --zedc-bin /path/to/zedc or set ZEDC=...)" >&2
  exit 1
fi

STAGE_DIR="$(mktemp -d "${TMPDIR:-/tmp}/zed_api_docs_stage.XXXXXX")"
cleanup() {
  if [ -n "${STAGE_DIR:-}" ] && [ -d "$STAGE_DIR" ]; then
    rm -rf "$STAGE_DIR"
  fi
}
trap cleanup EXIT

# Copy both packages (`prelude` and `libzed`) into one deterministic staging root so
# `zedc doc --out` traverses real directories (not symlinks) and emits a unified
# cross-linked HTML API site with a single search index.
cp -R "$PRELUDE_DIR" "$STAGE_DIR/prelude"
cp -R "$LIBZED_DIR" "$STAGE_DIR/libzed"

# Ensure prelude top-level modules land deterministically under package `prelude`
# rather than inheriting the temporary staging directory name.
if [ ! -f "$STAGE_DIR/prelude/zed.manifest" ]; then
  printf 'package = "prelude";\n' > "$STAGE_DIR/prelude/zed.manifest"
fi

mkdir -p "$OUT_DIR"

CMD=("$ZEDC" doc "$STAGE_DIR" --out "$OUT_DIR")
if [ "$STRICT_LINKS" -eq 1 ]; then
  CMD+=(--strict-links)
fi
if [ "${#EXTRA_ARGS[@]}" -gt 0 ]; then
  CMD+=("${EXTRA_ARGS[@]}")
fi

echo "==> Building ZedPL API docs (prelude + libzed) into $OUT_DIR ..."
"${CMD[@]}"

if [ ! -s "$OUT_DIR/index.html" ]; then
  echo "error: expected non-empty landing page at $OUT_DIR/index.html" >&2
  exit 1
fi

if ! grep -q 'href="modules/' "$OUT_DIR/index.html"; then
  echo "error: $OUT_DIR/index.html contains no clickable module links" >&2
  exit 1
fi

MOD_COUNT="$(find "$OUT_DIR/modules" -type f -name '*.html' 2>/dev/null | wc -l | tr -d ' ')"
if [ "$MOD_COUNT" -eq 0 ]; then
  echo "error: no module HTML pages generated under $OUT_DIR/modules" >&2
  exit 1
fi

if ! grep -rq 'href="#' "$OUT_DIR/modules"; then
  echo "error: generated module pages under $OUT_DIR/modules contain no clickable symbol/param anchors" >&2
  exit 1
fi

echo "==> API docs ready: $OUT_DIR/index.html ($MOD_COUNT module pages)"
