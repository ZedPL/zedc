#!/bin/sh
set -eu
SHELLS_FILE="${ZED_SHELLS_FILE:-/etc/shells}"
case "${1:-}" in
  0|remove|purge)
    if [ -f "$SHELLS_FILE" ] && grep -qx "/usr/bin/zedsh" "$SHELLS_FILE"; then
      tmp="$(mktemp)"
      trap 'exit 129' HUP
      trap 'exit 130' INT
      trap 'exit 143' TERM
      trap 'rm -f "$tmp"' EXIT
      grep -vx "/usr/bin/zedsh" "$SHELLS_FILE" > "$tmp" || true
      cat "$tmp" > "$SHELLS_FILE"
      rm -f "$tmp"
      trap - EXIT HUP INT TERM
    fi
    ;;
esac
