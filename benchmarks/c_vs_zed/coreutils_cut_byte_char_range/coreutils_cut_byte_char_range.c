/*
 * POSIX `cut -b` / `cut -f` Range-List (`1-4,8,12-20,30-`) Extractor over 120,000
 * Synthetic CSV/TSV Lines (C99 Reference).
 *
 * Exercises POSIX range-list parsing, insertion-sort + interval merging of unsorted and
 * overlapping ranges, byte-position slicing (`cut -b`), delimiter-based field slicing
 * (`cut -f` with `-d` and `-s` suppression, empty fields, and no-delimiter passthrough),
 * and 64-bit FNV-1a verification checksum over 120,000 synthetic lines at scale=1.
 *
 * Build:
 *   gcc -std=c99 -O3 -march=native -ffp-contract=off -Wall -Wextra -Werror \
 *       coreutils_cut_byte_char_range.c -o coreutils_cut_byte_char_range -lm
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BASE_CHUNKS = 300,
    CHUNK_LINES = 400,
    BUF_CAP = 65536,
    MAX_RANGES = 16,
    INF_POS = 1000000000,
    BYTE_TAB = 9,
    BYTE_NL = 10,
    BYTE_COMMA = 44,
    BYTE_DASH = 45,
    BYTE_ZERO = 48
};

static const uint32_t M31 = 2147483647u;
static const uint64_t LCG_MUL = 1103515245ull;
static const uint64_t LCG_INC = 12345ull;
static const uint32_t SEED_BASE = 135792468u;
static const uint32_t SEED_STRIDE = 26544357u;
static const uint64_t FNV_OFFSET = 14695981039346656037ull;
static const uint64_t FNV_PRIME = 1099511628211ull;

typedef struct {
    int n_ranges;
    int lo[MAX_RANGES];
    int hi[MAX_RANGES];
} RangeSpec;

typedef struct {
    int out_len;
    int64_t emitted_lines;
    int64_t suppressed_lines;
    int64_t passthrough_lines;
    int64_t extracted_items;
} CutStats;

typedef struct {
    int64_t total_lines;
    int64_t byte_lines;
    int64_t field_lines;
    int64_t emitted_lines;
    int64_t suppressed_lines;
    int64_t passthrough_lines;
    int64_t extracted_items;
    int64_t in_bytes;
    int64_t out_bytes;
    int64_t verify_err;
    uint64_t hash;
} BenchSummary;

static uint32_t lcg_next(uint32_t s) {
    return (uint32_t)(((uint64_t)(s & M31) * LCG_MUL + LCG_INC) & (uint64_t)M31);
}

static uint64_t fnv_byte(uint64_t h, uint8_t b) {
    return (h ^ (uint64_t)b) * FNV_PRIME;
}

static uint64_t fnv_i64(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h = fnv_byte(h, (uint8_t)((u >> (k * 8)) & 255ull));
    }
    return h;
}

static uint8_t token_char(int idx) {
    if (idx < 26) {
        return (uint8_t)(97 + idx);
    }
    if (idx < 36) {
        return (uint8_t)(48 + idx - 26);
    }
    return (uint8_t)95;
}

static int parse_dec_slice(const char *s, int start, int stop) {
    int acc = 0;
    for (int i = start; i < stop; i++) {
        int d = (int)(unsigned char)s[i] - BYTE_ZERO;
        if (d >= 0 && d <= 9) {
            acc = acc * 10 + d;
        }
    }
    return acc;
}

static RangeSpec parse_range_spec(const char *spec_str) {
    RangeSpec raw;
    raw.n_ranges = 0;
    int slen = (int)strlen(spec_str);
    int pos = 0;
    while (pos < slen && raw.n_ranges < MAX_RANGES) {
        int stop = pos;
        while (stop < slen && (int)(unsigned char)spec_str[stop] != BYTE_COMMA) {
            stop++;
        }
        int dash = -1;
        for (int i = pos; i < stop; i++) {
            if ((int)(unsigned char)spec_str[i] == BYTE_DASH) {
                dash = i;
                break;
            }
        }
        int r_lo = 1;
        int r_hi = INF_POS;
        if (dash < 0) {
            int v = parse_dec_slice(spec_str, pos, stop);
            r_lo = (v > 0) ? v : 1;
            r_hi = r_lo;
        } else {
            r_lo = (dash > pos) ? parse_dec_slice(spec_str, pos, dash) : 1;
            if (r_lo < 1) {
                r_lo = 1;
            }
            r_hi = (dash + 1 < stop) ? parse_dec_slice(spec_str, dash + 1, stop) : INF_POS;
            if (r_hi < r_lo) {
                r_hi = r_lo;
            }
        }
        raw.lo[raw.n_ranges] = r_lo;
        raw.hi[raw.n_ranges] = r_hi;
        raw.n_ranges++;
        pos = stop + 1;
    }

    for (int i = 1; i < raw.n_ranges; i++) {
        int klo = raw.lo[i];
        int khi = raw.hi[i];
        int j = i;
        while (j > 0 && (raw.lo[j - 1] > klo || (raw.lo[j - 1] == klo && raw.hi[j - 1] > khi))) {
            raw.lo[j] = raw.lo[j - 1];
            raw.hi[j] = raw.hi[j - 1];
            j--;
        }
        raw.lo[j] = klo;
        raw.hi[j] = khi;
    }

    RangeSpec merged;
    merged.n_ranges = 0;
    for (int i = 0; i < raw.n_ranges; i++) {
        int rlo = raw.lo[i];
        int rhi = raw.hi[i];
        if (merged.n_ranges == 0) {
            merged.lo[0] = rlo;
            merged.hi[0] = rhi;
            merged.n_ranges = 1;
        } else {
            int last = merged.n_ranges - 1;
            if (merged.hi[last] >= INF_POS || rlo <= merged.hi[last] + 1) {
                if (rhi > merged.hi[last]) {
                    merged.hi[last] = rhi;
                }
            } else {
                merged.lo[merged.n_ranges] = rlo;
                merged.hi[merged.n_ranges] = rhi;
                merged.n_ranges++;
            }
        }
    }
    return merged;
}

static int check_canonical_spec(const RangeSpec *spec) {
    if (spec->n_ranges != 4) {
        return 1;
    }
    if (spec->lo[0] != 1 || spec->hi[0] != 4) {
        return 1;
    }
    if (spec->lo[1] != 8 || spec->hi[1] != 8) {
        return 1;
    }
    if (spec->lo[2] != 12 || spec->hi[2] != 20) {
        return 1;
    }
    if (spec->lo[3] != 30 || spec->hi[3] != INF_POS) {
        return 1;
    }
    return 0;
}

static int gen_chunk(int chunk_idx, uint8_t delim, int is_field_mode, uint8_t *buf) {
    uint32_t st = (SEED_BASE + (uint32_t)chunk_idx * SEED_STRIDE) & M31;
    int pos = 0;
    for (int ln = 0; ln < CHUNK_LINES; ln++) {
        st = lcg_next(st);
        int kind = (int)(st & 15u);
        if (is_field_mode && kind == 0) {
            st = lcg_next(st);
            int nlen = 4 + (int)((st >> 8) % 10u);
            for (int c = 0; c < nlen; c++) {
                st = lcg_next(st);
                buf[pos++] = token_char((int)((st >> 8) % 37u));
            }
        } else if (!is_field_mode) {
            int nfields = (kind == 1) ? 2 : (kind == 2) ? 5 : 9;
            for (int f = 0; f < nfields; f++) {
                if (f > 0) {
                    buf[pos++] = delim;
                }
                st = lcg_next(st);
                int flen = 1 + (int)((st >> 8) % 5u);
                for (int c = 0; c < flen; c++) {
                    st = lcg_next(st);
                    buf[pos++] = token_char((int)((st >> 8) % 37u));
                }
            }
        } else {
            int nfields = (kind == 1) ? 32 : (kind == 2) ? 16 : (kind == 3) ? 6 : 22;
            for (int f = 0; f < nfields; f++) {
                if (f > 0) {
                    buf[pos++] = delim;
                }
                st = lcg_next(st);
                int is_empty = ((int)((st >> 8) % 6u) == 0);
                if (!is_empty) {
                    int flen = (nfields >= 30) ? (1 + (int)((st >> 12) % 2u))
                                               : (1 + (int)((st >> 12) % 3u));
                    for (int c = 0; c < flen; c++) {
                        st = lcg_next(st);
                        buf[pos++] = token_char((int)((st >> 8) % 37u));
                    }
                }
            }
        }
        buf[pos++] = (uint8_t)BYTE_NL;
    }
    return pos;
}

static CutStats cut_bytes_buffer(
    const uint8_t *in_buf,
    int in_len,
    const RangeSpec *spec,
    uint8_t *out_buf
) {
    CutStats st;
    memset(&st, 0, sizeof(st));
    int pos = 0;
    while (pos < in_len) {
        int line_end = pos;
        while (line_end < in_len && in_buf[line_end] != (uint8_t)BYTE_NL) {
            line_end++;
        }
        int line_len = line_end - pos;
        for (int r = 0; r < spec->n_ranges; r++) {
            int lo = spec->lo[r];
            if (lo > line_len) {
                break;
            }
            int hi = spec->hi[r];
            if (hi > line_len) {
                hi = line_len;
            }
            int span = hi - lo + 1;
            int src = pos + lo - 1;
            for (int k = 0; k < span; k++) {
                out_buf[st.out_len++] = in_buf[src + k];
            }
            st.extracted_items += (int64_t)span;
        }
        out_buf[st.out_len++] = (uint8_t)BYTE_NL;
        st.emitted_lines++;
        pos = (line_end < in_len) ? (line_end + 1) : in_len;
    }
    return st;
}

static CutStats cut_fields_buffer(
    const uint8_t *in_buf,
    int in_len,
    uint8_t delim,
    int only_delimited,
    const RangeSpec *spec,
    uint8_t *out_buf
) {
    CutStats st;
    memset(&st, 0, sizeof(st));
    int pos = 0;
    while (pos < in_len) {
        int line_end = pos;
        int has_delim = 0;
        while (line_end < in_len && in_buf[line_end] != (uint8_t)BYTE_NL) {
            if (in_buf[line_end] == delim) {
                has_delim = 1;
            }
            line_end++;
        }
        if (!has_delim) {
            if (only_delimited) {
                st.suppressed_lines++;
            } else {
                for (int i = pos; i < line_end; i++) {
                    out_buf[st.out_len++] = in_buf[i];
                }
                out_buf[st.out_len++] = (uint8_t)BYTE_NL;
                st.emitted_lines++;
                st.passthrough_lines++;
            }
            pos = (line_end < in_len) ? (line_end + 1) : in_len;
            continue;
        }

        int f_idx = 1;
        int f_start = pos;
        int r_idx = 0;
        int emitted_any = 0;
        int done = 0;
        while (!done) {
            int f_end = f_start;
            while (f_end < line_end && in_buf[f_end] != delim) {
                f_end++;
            }
            while (r_idx < spec->n_ranges && spec->hi[r_idx] < f_idx) {
                r_idx++;
            }
            int sel = (r_idx < spec->n_ranges && f_idx >= spec->lo[r_idx] && f_idx <= spec->hi[r_idx]);
            if (sel) {
                if (emitted_any) {
                    out_buf[st.out_len++] = delim;
                }
                for (int i = f_start; i < f_end; i++) {
                    out_buf[st.out_len++] = in_buf[i];
                }
                emitted_any = 1;
                st.extracted_items++;
            }
            if (f_end >= line_end) {
                done = 1;
            } else {
                f_start = f_end + 1;
                f_idx++;
            }
        }
        out_buf[st.out_len++] = (uint8_t)BYTE_NL;
        st.emitted_lines++;
        pos = (line_end < in_len) ? (line_end + 1) : in_len;
    }
    return st;
}

static int parse_scale(int argc, char **argv) {
    int scale = 1;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            int v = atoi(argv[i + 1]);
            if (v > 0 && v <= 1000000) {
                return v;
            }
            return 1;
        }
    }
    if (argc > 1) {
        int v = atoi(argv[1]);
        if (v > 0 && v <= 1000000) {
            scale = v;
        }
    }
    return scale;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    int total_chunks = BASE_CHUNKS * scale;
    RangeSpec s_canon = parse_range_spec("1-4,8,12-20,30-");
    RangeSpec s_unsorted = parse_range_spec("12-20,1-4,30-,8,14-18");

    uint8_t *in_buf = (uint8_t *)malloc((size_t)BUF_CAP);
    uint8_t *out_buf = (uint8_t *)malloc((size_t)BUF_CAP);
    if (!in_buf || !out_buf) {
        free(in_buf);
        free(out_buf);
        return 2;
    }

    BenchSummary sum;
    memset(&sum, 0, sizeof(sum));
    sum.hash = FNV_OFFSET;
    sum.verify_err += check_canonical_spec(&s_canon);
    sum.verify_err += check_canonical_spec(&s_unsorted);

    for (int c = 0; c < total_chunks; c++) {
        int prof = c % 4;
        uint8_t delim = (prof == 0 || prof == 2) ? (uint8_t)BYTE_COMMA : (uint8_t)BYTE_TAB;
        int is_field_mode = (prof >= 2) ? 1 : 0;
        int only_delimited = (prof == 3) ? 1 : 0;
        const RangeSpec *spec = (prof == 1) ? &s_unsorted : &s_canon;

        int in_len = gen_chunk(c, delim, is_field_mode, in_buf);
        CutStats res = is_field_mode
            ? cut_fields_buffer(in_buf, in_len, delim, only_delimited, spec, out_buf)
            : cut_bytes_buffer(in_buf, in_len, spec, out_buf);

        int64_t nl_count = 0;
        uint64_t h = sum.hash;
        for (int i = 0; i < res.out_len; i++) {
            uint8_t b = out_buf[i];
            h = fnv_byte(h, b);
            if (b == (uint8_t)BYTE_NL) {
                nl_count++;
            }
        }
        h = fnv_i64(fnv_i64(fnv_i64(h, res.out_len), res.emitted_lines), res.suppressed_lines);
        h = fnv_i64(fnv_i64(h, res.passthrough_lines), res.extracted_items);
        sum.hash = h;

        if (nl_count != res.emitted_lines) {
            sum.verify_err++;
        }
        if (res.emitted_lines + res.suppressed_lines != CHUNK_LINES) {
            sum.verify_err++;
        }
        if (only_delimited && res.passthrough_lines != 0) {
            sum.verify_err++;
        }
        if (res.out_len > in_len) {
            sum.verify_err++;
        }

        sum.total_lines += CHUNK_LINES;
        if (is_field_mode) {
            sum.field_lines += CHUNK_LINES;
        } else {
            sum.byte_lines += CHUNK_LINES;
        }
        sum.emitted_lines += res.emitted_lines;
        sum.suppressed_lines += res.suppressed_lines;
        sum.passthrough_lines += res.passthrough_lines;
        sum.extracted_items += res.extracted_items;
        sum.in_bytes += in_len;
        sum.out_bytes += res.out_len;
    }

    uint64_t hf = sum.hash;
    hf = fnv_i64(fnv_i64(fnv_i64(hf, total_chunks), sum.total_lines), sum.byte_lines);
    hf = fnv_i64(fnv_i64(fnv_i64(hf, sum.field_lines), sum.emitted_lines), sum.suppressed_lines);
    hf = fnv_i64(fnv_i64(fnv_i64(hf, sum.passthrough_lines), sum.extracted_items), sum.in_bytes);
    hf = fnv_i64(hf, sum.out_bytes);

    int ok = (sum.verify_err == 0)
        && (sum.byte_lines > 0)
        && (sum.field_lines > 0)
        && (sum.emitted_lines > 0)
        && (sum.suppressed_lines > 0)
        && (sum.passthrough_lines > 0)
        && (sum.extracted_items > 0)
        && (sum.emitted_lines + sum.suppressed_lines == sum.total_lines);

    printf(
        "coreutils_cut_byte_char_range scale=%d chunks=%d lines=%" PRId64
        " byte_lines=%" PRId64 " field_lines=%" PRId64 " emitted=%" PRId64
        " suppressed=%" PRId64 " passthrough=%" PRId64 " items=%" PRId64
        " in_bytes=%" PRId64 " out_bytes=%" PRId64 " ok=%d checksum=%016" PRIx64 "\n",
        scale,
        total_chunks,
        sum.total_lines,
        sum.byte_lines,
        sum.field_lines,
        sum.emitted_lines,
        sum.suppressed_lines,
        sum.passthrough_lines,
        sum.extracted_items,
        sum.in_bytes,
        sum.out_bytes,
        ok ? 1 : 0,
        hf
    );

    free(in_buf);
    free(out_buf);
    return ok ? 0 : 1;
}
