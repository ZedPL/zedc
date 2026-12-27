#!/bin/sh
set -eu
# Mechanically verifies that zed/selfhost/zedc_full/host_main.zed and its
# transitive zedc_full imports match W105FourMainTreeShakeSound.lean
# (zero zedi, zedsh, or interpreter imports in the host compiler entrypoint).
ROOT="zed/selfhost/zedc_full"
ENTRY="$ROOT/host_main.zed"
if [ ! -f "$ENTRY" ]; then
  echo "ERROR: missing $ENTRY" >&2
  exit 1
fi
python3 - "$ROOT" "$ENTRY" << 'PY'
import os, re, sys
root, entry = sys.argv[1], sys.argv[2]
visited = set()
queue = [entry]
forbidden = ("zedi", "zedsh", "interp")
violations = []
imp_re = re.compile(r'^\s*import\s+([a-zA-Z0-9_.]+)')
while queue:
    path = queue.pop(0)
    if path in visited or not os.path.isfile(path):
        continue
    visited.add(path)
    with open(path, "r", encoding="utf-8") as fh:
        for lineno, line in enumerate(fh, 1):
            m = imp_re.match(line)
            if not m:
                continue
            mod = m.group(1)
            parts = mod.split(".")
            for tok in forbidden:
                if any(p == tok or p.startswith(tok + "_") for p in parts):
                    violations.append(f"{path}:{lineno}: forbidden import '{mod}'")
            if parts[0] == "zedc_full" and len(parts) >= 2:
                cand = os.path.join(root, *parts[1:]) + ".zed"
                if os.path.isfile(cand):
                    queue.append(cand)
if violations:
    print("FAIL: host_main import graph violates W105FourMainTreeShakeSound:")
    for v in violations:
        print("  " + v)
    sys.exit(1)
print(f"OK: host_main transitive zedc_full import graph ({len(visited)} files) has 0 zedi/zedsh/interp imports.")
PY
