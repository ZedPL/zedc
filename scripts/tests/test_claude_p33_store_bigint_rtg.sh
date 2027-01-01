#!/usr/bin/env bash
# Red-Then-Green regression test for `int` keys and values above 62 bits in `{ ... } with store(path)`:
# they came back as an internal handle number, and the file held that handle number.
#
# Usage: ZEDC=<compiler> scripts/tests/test_claude_p33_store_bigint_rtg.sh
# LEVELS picks the optimization levels (default "0 3") and ZED_PURE_RT_ARCHIVE the runtime. Programs,
# binaries and store files stay in a fresh directory under ${TMPDIR:-/tmp}; the script deletes nothing.
set -euo pipefail

ZEDC="${ZEDC:-${ZED_COMPILER:?set ZEDC or ZED_COMPILER to the zedc compiler under test}}"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/zed_claude_p33.XXXXXX")"
LEVELS="${LEVELS:-0 3}"
BIG=1180591620717411303424
FAILS=0

# check <name> <expected output> <store file> <statements of the block>
# Cases run in order, each in its own process, so a later case can read the file of an earlier one.
check() {
  local name="$1" want="$2" file="$3" body="$4" opt got status dir
  for opt in $LEVELS; do
    dir="$WORK/O$opt"
    mkdir -p "$dir"
    cat > "$dir/$name.zed" <<EOF
main(m: MainArgs) -> int {
    n = m.args.len - 1;
    big = $BIG + n;
    neg = 0 - big;
    r = ({ $body }) with store("$dir/$file.kv") else {
        #notFound -> -1,
        #storeOpenFailed -> -2,
        #storeCommitFailed -> -3,
    };
    m.stdout <- "\${r}";
    0
}
EOF
    if ! timeout 60 "$ZEDC" build "-O$opt" "$dir/$name.zed" -o "$dir/$name.bin" > "$dir/$name.log" 2>&1; then
      echo "[FAIL] $name -O$opt: does not build"
      cat "$dir/$name.log"
      FAILS=$((FAILS + 1))
      continue
    fi
    status=0
    got="$(ZED_RT_STRICT=1 ZED_S1_VERIFY_LIVE_ZERO=1 timeout 20 "$dir/$name.bin" 2> "$dir/$name.err")" || status=$?
    if [ "$status" -ne 0 ] || [ "$got" != "$want" ]; then
      echo "[FAIL] $name -O$opt: exit $status, output '$got', want '$want'"
      FAILS=$((FAILS + 1))
    else
      echo "[PASS] $name -O$opt: '$got'"
    fi
  done
}

# Control: an int that fits in a word.
check small 5 small '_ = db.put("k", 5); db.get("k")'

# Values: in the block that wrote them, then from another process.
check same "$BIG" same '_ = db.put("k", big); db.get("k")'
check same_reopen "$BIG" same '_ = db.put("z", n); db.get("k")'
check neg "-$BIG" neg '_ = db.put("k", neg); db.get("k")'
check neg_reopen "-$BIG" neg '_ = db.put("z", n); db.get("k")'
check shrink 7 over '_ = db.put("k", big); _ = db.put("k", 7); db.get("k")'
check grow "$BIG" over '_ = db.put("k", big); db.get("k")'

# Reads whose result is not used, and values that are rolled back.
check unused 1 unused '_ = db.put("k", big); _ = db.get("k"); x = db.get("k"); _ = db.put("j", 1); db.get("j")'
check rollback -1 rollback '_ = db.put("k", big); _ = db.get("k"); _ = db.rollback(); db.get("k")'

# Keys.
check key 3 key '_ = db.put(big, 3); db.get(big)'
check key_reopen 3 key '_ = db.put(n, n); db.get(big)'
check key_remove 9 key '_ = db.put(n, 9); _ = db.remove(big); db.get(n)'
check key_gone -1 key '_ = db.put(n, n); db.get(big)'
check both "$BIG" both '_ = db.put(big, big); _ = db.put(neg, n); _ = db.contains(big); db.get(big)'
check both_reopen 0 both '_ = db.put(n, 9); db.get(neg)'

if [ "$FAILS" -ne 0 ]; then
  echo "$FAILS check(s) failed"
  exit 1
fi
echo "all checks passed"
