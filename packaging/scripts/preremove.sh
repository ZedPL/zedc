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
      if grep -vx "/usr/bin/zedsh" "$SHELLS_FILE" > "$tmp"; then
        :
      else
        status=$?
        # Status 1 means every entry was zedsh and the filtered file is empty.
        [ "$status" -eq 1 ] || exit "$status"
      fi
      cat "$tmp" > "$SHELLS_FILE"
      rm -f "$tmp"
      trap - EXIT HUP INT TERM
    fi
    ;;
esac
