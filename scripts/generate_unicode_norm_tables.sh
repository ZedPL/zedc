#!/usr/bin/env bash
# Reproduce the Unicode 18.0.0 normalization data from an installed UCD.
set -euo pipefail
ucd=$(cd "${1:?usage: generate_unicode_norm_tables.sh UCD_DIRECTORY [OUTPUT_DIRECTORY]}" && pwd)
output=${2:-"$(dirname "$0")/../zed/selfhost/intern/unicode_norm_data"}
mkdir -p "$output"
(
    cd "$ucd"
    sha256sum --check --status <<'HASHES'
0736451de439ae7baf1425136617da495e09ee5afbe6e394374db7009ea08950  UnicodeData.txt
98ac7f67d985fe781e317f6182e885e94cabb0c314769e6dd73e48b226931ccd  DerivedNormalizationProps.txt
HASHES
)
# Fixed-width fields encode each nibble as @..O, so every chunk is one ASCII
# literal and random access requires neither whole-array allocation nor decoding.
LC_ALL=C gawk -v dest="$output" '
function hex(s) { return strtonum("0x" s) }
function pack(n, width,    s, i) {
    for (i = 0; i < width; i++) {
        s = sprintf("%c", 64 + n % 16) s
        n = int(n / 16)
    }
    if (n) { print "Unicode field exceeds packed width" > "/dev/stderr"; exit 1 }
    return s
}
function add(table, row,    index_key) {
    index_key = sprintf("%d", counts[table])
    rows[table][index_key] = row
    counts[table] = 1 + counts[table]
}
function emit(table,    out, i, j, chunk) {
    out = dest "/" table ".zed"
    print "//! Generated from Unicode 18.0.0. See the accompanying Unicode license." > out
    printf "ucd_%s_count() -> int = %d;\n", table, counts[table] > out
    printf "ucd_%s_chunk(row: int) -> Utf8String = match row div 32 {\n", table > out
    for (i = 0; i < counts[table]; i += 32) {
        chunk = ""
        for (j = i; j < i+32 && j < counts[table]; j++) chunk = chunk rows[table][j]
        printf "    %d -> \"%s\",\n", i/32, chunk > out
    }
    print "    _ -> \"\",\n};" > out
    close(out)
}
BEGIN { FS = ";" }
ARGIND == 1 {
    sub(/#.*/, "")
    if ($2 !~ /^[[:space:]]*Full_Composition_Exclusion[[:space:]]*$/) next
    gsub(/[[:space:]]/, "", $1)
    n = split($1, bound, /\.\./)
    for (i = hex(bound[1]); i <= hex(bound[n]); i++) excluded[i] = 1
    next
}
{
    cp = hex($1)
    if ($4 != 0) add("classes", pack(cp,6) pack($4,2))
    if ($6 == "") next
    n = split($6, seq, " ")
    compat = seq[1] ~ /^</
    add("mapping", pack(cp,6) pack(counts["pool"],4) pack(n-compat,2) pack(compat,1))
    for (i = 1 + compat; i <= n; i++) add("pool", pack(hex(seq[i]),6))
    if (!compat && n == 2 && !(cp in excluded)) {
        key = pack(hex(seq[1]),6) pack(hex(seq[2]),6)
        composition[key] = pack(cp,6)
    }
}
END {
    n = asorti(composition, ordered)
    for (i = 1; i <= n; i++) add("compositions", ordered[i] composition[ordered[i]])
    for (table in rows) emit(table)
}
' "$ucd/DerivedNormalizationProps.txt" "$ucd/UnicodeData.txt"
