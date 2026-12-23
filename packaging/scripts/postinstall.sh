#!/bin/sh
set -eu
if [ -f /etc/shells ] && ! grep -qx "/usr/bin/zedsh" /etc/shells; then
  printf '/usr/bin/zedsh\n' >> /etc/shells
fi
