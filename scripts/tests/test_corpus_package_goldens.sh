#!/usr/bin/env bash
# Pass the same --compiler and runtime options as test_corpus_e2e.sh.
set -euo pipefail
root="$(cd "$(dirname "$0")/../.." && pwd)"
work="$(mktemp -d)"
trap 'rm -rf -- "$work"' EXIT
corpus="$work/zed/corpus"
mkdir -p "$work/scripts" "$corpus/variants" "$corpus/21-stats-module"
cp "$root/scripts/test_corpus_e2e.sh" "$work/scripts/"
cp "$root/zed/corpus"/01-word-count.{zed,in,out} "$root/zed/corpus"/21-stats-module.{in,out} "$corpus/"
cp "$root/zed/corpus/21-stats-module/"{main.zed,stats.zed,zed.manifest} "$corpus/21-stats-module/"
cp "$root/zed/corpus/variants/20-taint-error.zed" "$corpus/variants/"
runner="$work/scripts/test_corpus_e2e.sh"
bash "$runner" --all-run "$@" >"$work/green.log" 2>&1
grep -q 'all 2 corpus programs matched' "$work/green.log"
printf 'incorrect expected output\n' > "$corpus/21-stats-module.out"
if bash "$runner" --all-run "$@" >"$work/mismatch.log" 2>&1; then
    echo "accepted a mismatched package golden" >&2
    exit 1
fi
grep -q '^-incorrect expected output' "$work/mismatch.log"
rm "$corpus/21-stats-module.out"
if bash "$runner" --all-run "$@" >"$work/missing.log" 2>&1; then
    echo "accepted a missing package golden" >&2
    exit 1
fi
grep -q 'missing output fixture: .*21-stats-module.out' "$work/missing.log"
