#!/bin/sh
set -eu
SHELLS_FILE="${ZED_SHELLS_FILE:-/etc/shells}"
if [ -f "$SHELLS_FILE" ] && ! grep -qx "/usr/bin/zedsh" "$SHELLS_FILE"; then
  if [ -s "$SHELLS_FILE" ] && [ "$(tail -c 1 "$SHELLS_FILE" | wc -l)" -eq 0 ]; then
    printf '\n' >> "$SHELLS_FILE"
  fi
  printf '/usr/bin/zedsh\n' >> "$SHELLS_FILE"
fi
