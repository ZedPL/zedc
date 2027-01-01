#!/usr/bin/env bash
# Red-Then-Green regression test for `{ ... } with store(path)`: wrong files, typed keys and values,
# unused `get` results, failed writes, and bases that are not a block.
#
# Usage: ZEDC=<compiler> scripts/tests/test_claude_p28_store_rtg.sh
# The runtime comes from ZED_PURE_RT_ARCHIVE when it is set. Programs, binaries and store files stay
# in a fresh directory under ${TMPDIR:-/tmp}; the script deletes nothing.
set -euo pipefail

ZEDC="${ZEDC:-${ZED_COMPILER:?set ZEDC or ZED_COMPILER to the zedc compiler under test}}"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/zed_claude_p28.XXXXXX")"
FAILS=0

fail() {
  echo "[FAIL] $1"
  FAILS=$((FAILS + 1))
}

# source_of <name>: save the program on stdin with a `main` header; `@DIR@` is a directory per level.
source_of() {
  {
    echo 'main(m: MainArgs) -> int {'
    echo '    n = m.args.len - 1;'
    echo '    s = "dyn${n}";'
    cat
    echo '    m.stdout <- "${r}";'
    echo '    0'
    echo '}'
  } > "$WORK/$1.in"
}

# check <name> <expected output>   (body of `main` that binds `r` on stdin)
# A file `$WORK/<name>.seed` is copied to `@DIR@/<name>.kv` first and must be unchanged afterwards.
check() {
  local name="$1" want="$2" opt got status dir
  source_of "$name"
  for opt in 0 3; do
    dir="$WORK/O$opt"
    mkdir -p "$dir"
    sed "s|@DIR@|$dir|g" "$WORK/$name.in" > "$dir/$name.zed"
    if [ -f "$WORK/$name.seed" ]; then cp "$WORK/$name.seed" "$dir/$name.kv"; fi
    if ! timeout 60 "$ZEDC" build "-O$opt" "$dir/$name.zed" -o "$dir/$name.bin" > "$dir/$name.log" 2>&1; then
      fail "$name -O$opt: does not build"
      cat "$dir/$name.log"
      continue
    fi
    status=0
    got="$(ZED_RT_STRICT=1 ZED_S1_VERIFY_LIVE_ZERO=1 timeout 20 "$dir/$name.bin" 2> "$dir/$name.err")" || status=$?
    if [ "$status" -ne 0 ] || [ "$got" != "$want" ]; then
      fail "$name -O$opt: exit $status, output '$got', want '$want'"
    elif [ -f "$WORK/$name.seed" ] && ! cmp -s "$WORK/$name.seed" "$dir/$name.kv"; then
      fail "$name -O$opt: the file was overwritten"
    else
      echo "[PASS] $name -O$opt: '$got'"
    fi
  done
}

# reject <name> <text in the error>   (body of `main` that binds `r` on stdin)
reject() {
  local name="$1" want="$2"
  source_of "$name"
  sed "s|@DIR@|$WORK|g" "$WORK/$name.in" > "$WORK/$name.zed"
  if timeout 60 "$ZEDC" build -O1 "$WORK/$name.zed" -o "$WORK/$name.bin" > "$WORK/$name.log" 2>&1; then
    fail "$name: builds, want an error with '$want'"
  elif grep -qF -- "$want" "$WORK/$name.log"; then
    echo "[PASS] $name: rejected"
  else
    fail "$name: wrong error"
    cat "$WORK/$name.log"
  fi
}

# #28: a file that is not a store is reported and left alone, not replaced by an empty store.
printf 'this is not a store file, and it is long enough to have a header\n' > "$WORK/corrupt.seed"
check corrupt -1 <<'EOF'
    r = ({ c = db.len; c }) with store("@DIR@/corrupt.kv") else #storeOpenFailed -> -1;
EOF

# #29: keys and values have one type per store, and `get` gives that type back.
check get_str hello <<'EOF'
    r = ({ _ = db.put("k", "hello"); db.get("k") }) with store("@DIR@/get_str.kv") else (#notFound | #storeOpenFailed | #storeCommitFailed) -> "none";
EOF

check get_int 5 <<'EOF'
    r = ({ _ = db.put("k", 5); db.get("k") }) with store("@DIR@/get_int.kv") else (#notFound | #storeOpenFailed | #storeCommitFailed) -> -1;
EOF

check get_bool true <<'EOF'
    r = ({ _ = db.put("k", true); db.get("k") }) with store("@DIR@/get_bool.kv") else (#notFound | #storeOpenFailed | #storeCommitFailed) -> false;
EOF

check get_absent none <<'EOF'
    r = ({ _ = db.put("k", s); db.get("other") }) with store("@DIR@/get_absent.kv") else (#notFound | #storeOpenFailed | #storeCommitFailed) -> "none";
EOF

check int_key_on_str_file 1:none <<'EOF'
    a = ({ _ = db.put("k", s); db.len }) with store("@DIR@/clash.kv") else (#storeOpenFailed | #storeCommitFailed) -> -1;
    b = ({ _ = db.put(1, s); db.get(1) }) with store("@DIR@/clash.kv") else
        (#notFound | #storeOpenFailed | #storeCommitFailed) -> "none";
    r = "${a}:${b}";
EOF

reject mixed_values 'store' <<'EOF'
    r = ({ _ = db.put("a", "x"); _ = db.put("b", 1); db.len }) with store("@DIR@/mixed.kv") else (#storeOpenFailed | #storeCommitFailed) -> -1;
EOF

reject stored_get_result 'store' <<'EOF'
    r = ({ x = db.get("zz"); _ = db.put("b", x); db.get("b") }) with store("@DIR@/copied.kv") else (#notFound | #storeOpenFailed | #storeCommitFailed) -> "none";
EOF

# #30: a `get` result that is bound or dropped without being returned is released.
check unused_get 2 <<'EOF'
    r = ({ _ = db.put("k", s); x = db.get("k"); _ = db.get("k"); _ = db.put("k2", "b"); db.len }) with store("@DIR@/unused.kv") else (#storeOpenFailed | #storeCommitFailed) -> -1;
EOF

# #31: a store that cannot be written is reported, and a block that only reads creates no file.
check unwritable -2 <<'EOF'
    r = ({ _ = db.put("k", s); db.len }) with store("@DIR@/missing/f.kv") else { #storeOpenFailed -> -1, #storeCommitFailed -> -2 };
EOF

check read_only 0 <<'EOF'
    r = ({ c = db.len; c }) with store("@DIR@/read_only.kv") else #storeOpenFailed -> -1;
EOF

for opt in 0 3; do
  if [ -e "$WORK/O$opt/read_only.kv" ]; then fail "read_only -O$opt: the block created a file"; fi
done

# #32: only a block or a lambda can take `with store(path)`.
reject map_base 'can only be attached to' <<'EOF'
    t = {"a" -> "b"} with store("@DIR@/map.kv");
    r = t.len;
EOF

echo "failures: $FAILS (files in $WORK)"
[ "$FAILS" -eq 0 ]
