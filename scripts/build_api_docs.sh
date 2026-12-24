#!/usr/bin/env bash
# Builds the static HTML API documentation (`docs/site/api/`) for the Zed prelude
# (`zed/prelude/`) and pure-Zed standard library (`zed/lib/`, `libzed`) using `zedc doc`.
#
# Usage:
#   ./scripts/build_api_docs.sh [--strict-links] [--out <dir>] [--zedc <bin>]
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
    --zedc)
      shift
      if [ "$#" -eq 0 ]; then
        echo "error: --zedc requires a binary path" >&2
        exit 2
      fi
      ZEDC="$1"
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
  echo "error: \`$ZEDC\` not found on PATH (pass --zedc /path/to/zedc or set ZEDC=...)" >&2
  exit 1
fi

STAGE_DIR="$(mktemp -d "${TMPDIR:-/tmp}/zed_api_docs_stage.XXXXXX")"
cleanup() {
  rm -rf "$STAGE_DIR"
}
trap cleanup EXIT

# Stage both packages (`prelude` and `libzed`) under one deterministic workspace root so
# `zedc doc --out` emits a unified cross-linked HTML API site with a single search index.
ln -s "$PRELUDE_DIR" "$STAGE_DIR/prelude"
ln -s "$LIBZED_DIR" "$STAGE_DIR/libzed"

mkdir -p "$OUT_DIR"

CMD=("$ZEDC" doc "$STAGE_DIR" --out "$OUT_DIR")
if [ "$STRICT_LINKS" -eq 1 ]; then
  CMD+=(--strict-links)
fi
if [ "${#EXTRA_ARGS[@]}" -gt 0 ]; then
  CMD+=("${EXTRA_ARGS[@]}")
fi

echo "==> Building Zed API docs (prelude + libzed) into $OUT_DIR ..."
"${CMD[@]}"

if [ ! -f "$OUT_DIR/index.html" ]; then
  echo "error: expected generated landing page at $OUT_DIR/index.html" >&2
  exit 1
fi

echo "==> API docs ready: $OUT_DIR/index.html"
