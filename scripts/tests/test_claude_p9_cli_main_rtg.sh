#!/usr/bin/env bash
# Red-Then-Green regression test that programs with a `@cli` `main` build and run: options of each kind,
# positional arguments, `--help` (exit 0), argument errors (exit 2) and `T | #atom` results, without leaks.
#
# Usage: ZEDC=<compiler> scripts/tests/test_claude_p9_cli_main_rtg.sh
# Programs and binaries stay in a fresh directory under ${TMPDIR:-/tmp}; the script deletes nothing.
set -euo pipefail

ZEDC="${ZEDC:-${ZED_COMPILER:?set ZEDC or ZED_COMPILER to the zedc compiler under test}}"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/zed_claude_p9.XXXXXX")"
FAILS=0

# check <name> <expected status> <program arguments...>   (source on stdin)
check() {
  local name="$1" want="$2" opt got
  shift 2
  cat > "$WORK/$name.zed"
  for opt in 0 3; do
    if ! timeout 60 "$ZEDC" build "-O$opt" "$WORK/$name.zed" -o "$WORK/$name.$opt" > "$WORK/$name.$opt.log" 2>&1; then
      echo "[FAIL] $name -O$opt: does not build"
      cat "$WORK/$name.$opt.log"
      FAILS=$((FAILS + 1))
      continue
    fi
    got=0
    ZED_RT_STRICT=1 ZED_S1_VERIFY_LIVE_ZERO=1 timeout 20 "$WORK/$name.$opt" "$@" > "$WORK/$name.$opt.out" || got=$?
    if [ "$got" -eq "$want" ]; then
      echo "[PASS] $name -O$opt: exit $got"
    else
      echo "[FAIL] $name -O$opt: exit $got, want $want"
      FAILS=$((FAILS + 1))
    fi
  done
}

check cli_value 9 --n 9 <<'EOF'
struct Opts { @opt(long: "--n", short: "-n") n: int = 0 }

@cli(prog: "t", summary: "s")
main(m: MainArgs, opts: Opts) -> int | #bad = if opts.n > 0 then opts.n else #bad;
EOF

check cli_short 8 -n 8 <<'EOF'
struct Opts { @opt(long: "--n", short: "-n") n: int = 0 }

@cli(prog: "t", summary: "s")
main(m: MainArgs, opts: Opts) -> int | #bad = if opts.n > 0 then opts.n else #bad;
EOF

check cli_atom 1 <<'EOF'
struct Opts { @opt(long: "--n", short: "-n") n: int = 0 }

@cli(prog: "t", summary: "s")
main(m: MainArgs, opts: Opts) -> int | #bad = if opts.n > 0 then opts.n else #bad;
EOF

check cli_help 0 --help <<'EOF'
struct Opts { @opt(long: "--n", short: "-n") n: int = 0 }

@cli(prog: "t", summary: "s")
main(m: MainArgs, opts: Opts) -> int | #bad = if opts.n > 0 then opts.n else #bad;
EOF

check cli_unknown 2 --zzz <<'EOF'
struct Opts { @opt(long: "--n", short: "-n") n: int = 0 }

@cli(prog: "t", summary: "s")
main(m: MainArgs, opts: Opts) -> int | #bad = if opts.n > 0 then opts.n else #bad;
EOF

check cli_bad_int 2 --n x <<'EOF'
struct Opts { @opt(long: "--n", short: "-n") n: int = 0 }

@cli(prog: "t", summary: "s")
main(m: MainArgs, opts: Opts) -> int | #bad = if opts.n > 0 then opts.n else #bad;
EOF

check cli_missing_arg 2 --n <<'EOF'
struct Opts { @opt(long: "--n", short: "-n") n: int = 0 }

@cli(prog: "t", summary: "s")
main(m: MainArgs, opts: Opts) -> int | #bad = if opts.n > 0 then opts.n else #bad;
EOF

check cli_defaults 33 <<'EOF'
struct Opts {
    @opt(long: "--n", short: "-n") n: int = 3,
    @opt(long: "--name") name: Utf8String = "abc",
    @opt(long: "--on") on: bool = false,
    @positional files: [Utf8String] = [],
}

@cli(prog: "t", summary: "s")
main(m: MainArgs, opts: Opts) -> int {
    f = if opts.files.len > 0 { opts.files[opts.files.len - 1].byte_len else #outOfBounds -> 0 } else { 0 };
    opts.n + 10 * opts.name.byte_len + (if opts.on then 100 else 0) + f
}
EOF

check cli_all 176 --n=4 --name abcdefg --on a bb <<'EOF'
struct Opts {
    @opt(long: "--n", short: "-n") n: int = 3,
    @opt(long: "--name") name: Utf8String = "abc",
    @opt(long: "--on") on: bool = false,
    @positional files: [Utf8String] = [],
}

@cli(prog: "t", summary: "s")
main(m: MainArgs, opts: Opts) -> int {
    f = if opts.files.len > 0 { opts.files[opts.files.len - 1].byte_len else #outOfBounds -> 0 } else { 0 };
    opts.n + 10 * opts.name.byte_len + (if opts.on then 100 else 0) + f
}
EOF

check cli_dashdash 36 -- --n <<'EOF'
struct Opts {
    @opt(long: "--n", short: "-n") n: int = 3,
    @opt(long: "--name") name: Utf8String = "abc",
    @opt(long: "--on") on: bool = false,
    @positional files: [Utf8String] = [],
}

@cli(prog: "t", summary: "s")
main(m: MainArgs, opts: Opts) -> int {
    f = if opts.files.len > 0 { opts.files[opts.files.len - 1].byte_len else #outOfBounds -> 0 } else { 0 };
    opts.n + 10 * opts.name.byte_len + (if opts.on then 100 else 0) + f
}
EOF

echo "failures: $FAILS (files in $WORK)"
[ "$FAILS" -eq 0 ]
