#!/usr/bin/env bash
# Red-Then-Green regression test: the shape of a loop used as an `if` branch.
# A loop with state fields is a value that is a record. The check took its shape from the last expression of the loop
# body: with an `if` there, a matching dot-exposed block in the other branch was rejected; without one, a record
# literal or any other value was. The type check still rejects a wrong use of the result.
#
# Usage: ZEDC=<compiler> scripts/tests/test_claude_p117_loop_branch_shape_rtg.sh
# LEVELS picks the optimization levels (default "0 3") and ZED_PURE_RT_ARCHIVE the runtime. Programs stay in a
# fresh directory under ${TMPDIR:-/tmp}; the script deletes nothing.
set -euo pipefail

ZEDC="${ZEDC:?set ZEDC to the zedc compiler under test}"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/zed_claude_p117.XXXXXX")"
LEVELS="${LEVELS:-0 3}"
FAILS=0
export ZED_NO_CACHE=1

pass() { echo "PASS $1"; }
fail() { echo "FAIL $1"; FAILS=$((FAILS + 1)); }

# runs <name> <level> <expected output>: the program builds, prints that and leaks nothing
runs() {
  local out rc=0
  if ! timeout 55 "$ZEDC" build "$WORK/$1.zed" "-O$2" -o "$WORK/$1.$2" > "$WORK/$1.$2.log" 2>&1; then
    fail "$1 -O$2: does not build: $(grep -a -m1 error "$WORK/$1.$2.log")"; return
  fi
  out="$(ZED_RT_STRICT=1 ZED_S1_VERIFY_LIVE_ZERO=1 timeout 20 "$WORK/$1.$2" 2> /dev/null)" || rc=$?
  if [ "$rc" = 0 ] && [ "$out" = "$3" ]; then pass "$1 -O$2"; else fail "$1 -O$2: exit $rc, output: $out"; fi
}

# rejected <name> <text>: the program must not build, with [text] in the message
rejected() {
  local rc=0
  timeout 55 "$ZEDC" build "$WORK/$1.zed" -O0 -o "$WORK/$1.x" > "$WORK/$1.log" 2>&1 || rc=$?
  if [ "$rc" = 1 ] && grep -aqF "$2" "$WORK/$1.log"; then pass "$1 rejected"; else
    fail "$1: expected a rejection with '$2', got exit $rc: $(head -n 1 "$WORK/$1.log")"
  fi
}

cat > "$WORK/record.zed" <<'PROG'
PortCaps = [#io];

/// The loop body ends in an `if`; both branches give a `{ dir, sub }` record.
pick(xs: [int], c: bool) -> int {
    r = if c {
        loop i {
            initial .dir = 0;
            initial .sub = 0;
            while i < xs.len;
            x = xs[i];
            if x > 2 {
                .dir' = .dir + x;
            } else {
                .sub' = .sub + x;
            }
        }
    } else {
        .dir = 100;
        .sub = 200;
    };
    r.dir * 1000 + r.sub
}

main(m: MainArgs) -> int {
    a = pick([1, 2, 3, 4], true);
    b = pick([1, 2, 3, 4], false);
    m.stdout <- "${a} ${b}";
    0
}
PROG

cat > "$WORK/literal_if.zed" <<'PROG'
PortCaps = [#io];

/// A record literal opposite a loop whose body ends in an `if`.
pick(xs: [int], c: bool) -> int {
    r = if c {
        loop i {
            initial .dir = 0;
            initial .sub = 1;
            while i < xs.len;
            x = xs[i];
            if x > 2 { .dir' = .dir + x; }
        }
    } else { { sub: 7, dir: 3 } };
    r.dir * 10 + r.sub
}

main(m: MainArgs) -> int {
    a = pick([1, 2, 3, 4], true);
    b = pick([1, 2, 3, 4], false);
    m.stdout <- "${a} ${b}";
    0
}
PROG

cat > "$WORK/literal.zed" <<'PROG'
PortCaps = [#io];

/// A record literal opposite a loop whose body ends in an update.
pick(xs: [int], c: bool) -> int {
    r = if c {
        loop i {
            initial .dir = 0;
            initial .sub = 1;
            while i < xs.len;
            x = xs[i];
            .dir' = .dir + (if x > 2 { x } else { 0 });
        }
    } else { { sub: 7, dir: 3 } };
    r.dir * 10 + r.sub
}

main(m: MainArgs) -> int {
    a = pick([1, 2, 3, 4], true);
    b = pick([1, 2, 3, 4], false);
    m.stdout <- "${a} ${b}";
    0
}
PROG

cat > "$WORK/union_if.zed" <<'PROG'
PortCaps = [#io];

/// An `int` opposite a loop whose body ends in an `if`: the result is a union.
pick(xs: [int], c: bool) -> int {
    r = if c {
        loop i {
            initial .dir = 0;
            initial .sub = 1;
            while i < xs.len;
            x = xs[i];
            if x > 2 { .dir' = .dir + x; }
        }
    } else { 5 };
    match r {
        (v is int) -> v,
        q -> q.dir * 10 + q.sub,
    }
}

main(m: MainArgs) -> int {
    a = pick([1, 2, 3, 4], true);
    b = pick([1, 2, 3, 4], false);
    m.stdout <- "${a} ${b}";
    0
}
PROG

cat > "$WORK/union.zed" <<'PROG'
PortCaps = [#io];

/// An `int` opposite a loop whose body ends in an update: the result is a union.
pick(xs: [int], c: bool) -> int {
    r = if c {
        loop i {
            initial .dir = 0;
            initial .sub = 1;
            while i < xs.len;
            x = xs[i];
            .dir' = .dir + (if x > 2 { x } else { 0 });
        }
    } else { 5 };
    match r {
        (v is int) -> v,
        q -> q.dir * 10 + q.sub,
    }
}

main(m: MainArgs) -> int {
    a = pick([1, 2, 3, 4], true);
    b = pick([1, 2, 3, 4], false);
    m.stdout <- "${a} ${b}";
    0
}
PROG

cat > "$WORK/misuse.zed" <<'PROG'
PortCaps = [#io];

/// The same union used as a record: must be rejected.
pick(xs: [int], c: bool) -> int {
    r = if c {
        loop i {
            initial .dir = 0;
            initial .sub = 1;
            while i < xs.len;
            x = xs[i];
            .dir' = .dir + (if x > 2 { x } else { 0 });
        }
    } else { 5 };
    r.dir
}

main(m: MainArgs) -> int {
    a = pick([1, 2, 3, 4], true);
    b = pick([1, 2, 3, 4], false);
    m.stdout <- "${a} ${b}";
    0
}
PROG

cat > "$WORK/mixed.zed" <<'PROG'
PortCaps = [];

/// A dot-exposed block opposite an `int`: must be rejected.
pick(c: bool) -> int {
    r = if c { .dir = 1; } else { 5 };
    0
}

main() -> int = pick(true);
PROG

rejected mixed 'E_BRANCH_SHAPE_MISMATCH'
rejected misuse 'E_UNKNOWN_FIELD'
for lv in $LEVELS; do
  runs record "$lv" '7003 100200'
  runs literal_if "$lv" '71 37'
  runs literal "$lv" '71 37'
  runs union_if "$lv" '71 5'
  runs union "$lv" '71 5'
done

if [ "$FAILS" != 0 ]; then echo "$FAILS check(s) failed"; exit 1; fi
echo "all checks passed"
