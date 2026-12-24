#!/bin/sh
set -eu
if [ -f /etc/shells ] && grep -qx "/usr/bin/zedsh" /etc/shells; then
  tmp="$(mktemp)"
  grep -vx "/usr/bin/zedsh" /etc/shells > "$tmp" || true
  cat "$tmp" > /etc/shells
  rm -f "$tmp"
fi
