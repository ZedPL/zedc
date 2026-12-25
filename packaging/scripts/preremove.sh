#!/bin/sh
set -eu
SHELLS_FILE="${ZED_SHELLS_FILE:-/etc/shells}"
case "${1:-}" in
  0|remove)
    if [ -f "$SHELLS_FILE" ] && grep -qx "/usr/bin/zedsh" "$SHELLS_FILE"; then
      tmp="$(mktemp)"
      trap 'rm -f "$tmp"' EXIT
      grep -vx "/usr/bin/zedsh" "$SHELLS_FILE" > "$tmp" || true
      cat "$tmp" > "$SHELLS_FILE"
      rm -f "$tmp"
      trap - EXIT
    fi
    ;;
esac
