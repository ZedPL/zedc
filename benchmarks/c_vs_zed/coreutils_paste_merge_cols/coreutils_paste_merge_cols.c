/*
 * Multi-Column Tab-Delimited Line Merge (`paste`) across 4 Parallel 50,000-Line
 * Synthetic Streams with Empty-Cell, Ragged-EOF & No-Trailing-LF Edge Cases (C99).
 *
 * Bit-exact C99 baseline for `coreutils_paste_merge_cols.zed`.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    NUM_STREAMS = 4,
    BASE_CHUNKS = 100,
    CHUNK_LINES = 500,
    STREAM_CAP = 81920,
    OUT_CAP = 327680,
    ASCII_TAB = 9,
    ASCII_LF = 10,
    ASCII_DASH = 45,
    ASCII_ZERO = 48,
    ASCII_UPPER_A = 65,
    ASCII_UNDERSCORE = 95,
    ASCII_LOWER_A = 97,
    RAGGED_MOD = 5,
    RAGGED_BASE_DROP = 5,
    RAGGED_SPAN = 16,
    NO_FINAL_NL_MOD = 10,
    EMPTY_CELL_MOD = 13,
    MIN_CELL_LEN = 48,
    CELL_LEN_SPAN = 96,
    MAX_SCALE = 1000000
};

static const int64_t M31 = INT64_C(2147483647);
static const int64_t LCG_MUL = INT64_C(1103515245);
static const int64_t LCG_INC = INT64_C(12345);
static const int64_t SEED_BASE = INT64_C(314159265);
static const int64_t SEED_CHUNK_STRIDE = INT64_C(26544357);
static const int64_t SEED_STREAM_STRIDE = INT64_C(1013904223);
static const uint64_t FNV_OFFSET = UINT64_C(0xcbf29ce484222325);
static const uint64_t FNV_PRIME = UINT64_C(0x00000100000001b3);

typedef struct {
    int64_t merged_lines;
    int64_t in_bytes;
    int64_t merged_bytes;
    int64_t delims;
    int64_t empty_cells;
    int64_t eof_pads;
    int64_t verify_err;
    uint64_t checksum;
} BenchSummary;

typedef struct {
    int64_t out_len;
    int64_t lines;
    int64_t delims;
    int64_t empty_cells;
    int64_t eof_pads;
} MergeStats;

static inline int64_t lcg_next(int64_t s) {
    return ((s & M31) * LCG_MUL + LCG_INC) & M31;
}

static inline uint64_t fnv_byte(uint64_t h, uint8_t b) {
    return (h ^ (uint64_t)b) * FNV_PRIME;
}

static uint64_t fnv_i64(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; ++k) {
        h = fnv_byte(h, (uint8_t)((u >> (k * 8)) & UINT64_C(255)));
    }
    return h;
}

static uint8_t cell_byte(int64_t stream_idx, int64_t code) {
    int64_t c = code & 63;
    if (stream_idx == 0) {
        int64_t m = c % 37;
        if (m < 26) {
            return (uint8_t)(ASCII_LOWER_A + m);
        }
        if (m < 36) {
            return (uint8_t)(ASCII_ZERO + (m - 26));
        }
        return (uint8_t)ASCII_UNDERSCORE;
    }
    if (stream_idx == 1) {
        int64_t m = c % 37;
        if (m < 26) {
            return (uint8_t)(ASCII_UPPER_A + m);
        }
        if (m < 36) {
            return (uint8_t)(ASCII_ZERO + (m - 26));
        }
        return (uint8_t)ASCII_DASH;
    }
    if (stream_idx == 2) {
        return (uint8_t)(ASCII_ZERO + (c % 10));
    }
    int64_t m = c % 62;
    if (m < 26) {
        return (uint8_t)(ASCII_LOWER_A + m);
    }
    if (m < 52) {
        return (uint8_t)(ASCII_UPPER_A + (m - 26));
    }
    return (uint8_t)(ASCII_ZERO + (m - 52));
}

static int64_t gen_stream(
    int64_t chunk_idx,
    int64_t stream_idx,
    int64_t n_lines,
    int omit_last_nl,
    uint8_t *buf
) {
    int64_t seed = (SEED_BASE + chunk_idx * SEED_CHUNK_STRIDE +
                    stream_idx * SEED_STREAM_STRIDE) &
                   M31;
    int64_t pos = 0;
    for (int64_t line = 0; line < n_lines; ++line) {
        seed = lcg_next(seed);
        int is_empty = (((seed >> 16) % EMPTY_CELL_MOD) == 0);
        if (!is_empty) {
            seed = lcg_next(seed);
            int64_t cell_len = MIN_CELL_LEN + ((seed >> 12) % CELL_LEN_SPAN);
            for (int64_t k = 0; k < cell_len; ++k) {
                seed = lcg_next(seed);
                buf[pos++] = cell_byte(stream_idx, (seed >> 16) & 63);
            }
        }
        if (!(omit_last_nl && line + 1 == n_lines)) {
            buf[pos++] = (uint8_t)ASCII_LF;
        }
    }
    return pos;
}

static int64_t copy_line_col(
    const uint8_t *src,
    int64_t src_len,
    int64_t *pos_io,
    uint8_t *dst,
    int64_t *out_pos_io,
    int64_t *empty_io,
    int64_t *eof_io
) {
    int64_t p = *pos_io;
    int64_t op = *out_pos_io;
    if (p >= src_len) {
        *empty_io += 1;
        *eof_io += 1;
        return 0;
    }
    int64_t cell_len = 0;
    while (p < src_len && src[p] != (uint8_t)ASCII_LF) {
        dst[op++] = src[p++];
        cell_len += 1;
    }
    if (p < src_len && src[p] == (uint8_t)ASCII_LF) {
        p += 1;
    }
    if (cell_len == 0) {
        *empty_io += 1;
    }
    *pos_io = p;
    *out_pos_io = op;
    return cell_len;
}

static MergeStats paste_merge_chunk(
    const uint8_t *b0,
    int64_t len0,
    const uint8_t *b1,
    int64_t len1,
    const uint8_t *b2,
    int64_t len2,
    const uint8_t *b3,
    int64_t len3,
    uint8_t *out
) {
    int64_t p0 = 0;
    int64_t p1 = 0;
    int64_t p2 = 0;
    int64_t p3 = 0;
    int64_t op = 0;
    int64_t lines = 0;
    int64_t delims = 0;
    int64_t empty_cells = 0;
    int64_t eof_pads = 0;

    while (p0 < len0 || p1 < len1 || p2 < len2 || p3 < len3) {
        (void)copy_line_col(b0, len0, &p0, out, &op, &empty_cells, &eof_pads);
        out[op++] = (uint8_t)ASCII_TAB;
        delims += 1;
        (void)copy_line_col(b1, len1, &p1, out, &op, &empty_cells, &eof_pads);
        out[op++] = (uint8_t)ASCII_TAB;
        delims += 1;
        (void)copy_line_col(b2, len2, &p2, out, &op, &empty_cells, &eof_pads);
        out[op++] = (uint8_t)ASCII_TAB;
        delims += 1;
        (void)copy_line_col(b3, len3, &p3, out, &op, &empty_cells, &eof_pads);
        out[op++] = (uint8_t)ASCII_LF;
        lines += 1;
    }

    MergeStats st;
    st.out_len = op;
    st.lines = lines;
    st.delims = delims;
    st.empty_cells = empty_cells;
    st.eof_pads = eof_pads;
    return st;
}

static int64_t verify_and_hash_chunk(
    const uint8_t *out,
    int64_t out_len,
    int64_t expected_lines,
    uint64_t *hash_io
) {
    uint64_t h = *hash_io;
    int64_t err = 0;
    int64_t tabs_in_line = 0;
    int64_t lf_count = 0;

    for (int64_t i = 0; i < out_len; ++i) {
        uint8_t b = out[i];
        h = fnv_byte(h, b);
        if (b == (uint8_t)ASCII_TAB) {
            tabs_in_line += 1;
        } else if (b == (uint8_t)ASCII_LF) {
            if (tabs_in_line != NUM_STREAMS - 1) {
                err += 1;
            }
            tabs_in_line = 0;
            lf_count += 1;
        }
    }
    if (tabs_in_line != 0 || lf_count != expected_lines) {
        err += 1;
    }
    *hash_io = h;
    return err;
}

static int64_t stream_line_count(int64_t chunk_idx, int64_t stream_idx) {
    if ((chunk_idx % RAGGED_MOD) == 0 && (chunk_idx % NUM_STREAMS) == stream_idx) {
        return CHUNK_LINES - (RAGGED_BASE_DROP + (chunk_idx % RAGGED_SPAN));
    }
    return CHUNK_LINES;
}

static void run_chunk(
    int64_t chunk_idx,
    uint8_t *b0,
    uint8_t *b1,
    uint8_t *b2,
    uint8_t *b3,
    uint8_t *out,
    BenchSummary *sum
) {
    int64_t n0 = stream_line_count(chunk_idx, 0);
    int64_t n1 = stream_line_count(chunk_idx, 1);
    int64_t n2 = stream_line_count(chunk_idx, 2);
    int64_t n3 = stream_line_count(chunk_idx, 3);
    int omit3 = ((chunk_idx % NO_FINAL_NL_MOD) == 0) ? 1 : 0;

    int64_t len0 = gen_stream(chunk_idx, 0, n0, 0, b0);
    int64_t len1 = gen_stream(chunk_idx, 1, n1, 0, b1);
    int64_t len2 = gen_stream(chunk_idx, 2, n2, 0, b2);
    int64_t len3 = gen_stream(chunk_idx, 3, n3, omit3, b3);

    MergeStats st = paste_merge_chunk(b0, len0, b1, len1, b2, len2, b3, len3, out);
    int64_t err = verify_and_hash_chunk(out, st.out_len, st.lines, &sum->checksum);

    sum->merged_lines += st.lines;
    sum->in_bytes += len0 + len1 + len2 + len3;
    sum->merged_bytes += st.out_len;
    sum->delims += st.delims;
    sum->empty_cells += st.empty_cells;
    sum->eof_pads += st.eof_pads;
    sum->verify_err += err;
}

static int64_t parse_pos_int(const char *s) {
    if (s == NULL || *s == '\0') {
        return 0;
    }
    int64_t acc = 0;
    for (size_t i = 0; s[i] != '\0'; ++i) {
        unsigned char ch = (unsigned char)s[i];
        if (ch < (unsigned char)ASCII_ZERO || ch > (unsigned char)(ASCII_ZERO + 9)) {
            return 0;
        }
        int64_t d = (int64_t)(ch - (unsigned char)ASCII_ZERO);
        if (acc > MAX_SCALE) {
            return 0;
        }
        acc = acc * 10 + d;
    }
    return (acc > 0 && acc <= MAX_SCALE) ? acc : 0;
}

static int64_t parse_scale(int argc, char **argv) {
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            int64_t v = parse_pos_int(argv[i + 1]);
            return v > 0 ? v : 1;
        }
    }
    if (argc > 1) {
        int64_t v = parse_pos_int(argv[1]);
        if (v > 0) {
            return v;
        }
    }
    return 1;
}

int main(int argc, char **argv) {
    int64_t scale = parse_scale(argc, argv);
    int64_t total_chunks = BASE_CHUNKS * scale;

    uint8_t *b0 = (uint8_t *)calloc((size_t)STREAM_CAP, sizeof(uint8_t));
    uint8_t *b1 = (uint8_t *)calloc((size_t)STREAM_CAP, sizeof(uint8_t));
    uint8_t *b2 = (uint8_t *)calloc((size_t)STREAM_CAP, sizeof(uint8_t));
    uint8_t *b3 = (uint8_t *)calloc((size_t)STREAM_CAP, sizeof(uint8_t));
    uint8_t *out = (uint8_t *)calloc((size_t)OUT_CAP, sizeof(uint8_t));
    if (b0 == NULL || b1 == NULL || b2 == NULL || b3 == NULL || out == NULL) {
        free(b0);
        free(b1);
        free(b2);
        free(b3);
        free(out);
        return 1;
    }

    BenchSummary sum;
    memset(&sum, 0, sizeof(sum));
    sum.checksum = FNV_OFFSET;

    for (int64_t c = 0; c < total_chunks; ++c) {
        run_chunk(c, b0, b1, b2, b3, out, &sum);
    }

    free(b0);
    free(b1);
    free(b2);
    free(b3);
    free(out);

    uint64_t hf = sum.checksum;
    hf = fnv_i64(hf, total_chunks);
    hf = fnv_i64(hf, sum.merged_lines);
    hf = fnv_i64(hf, sum.in_bytes);
    hf = fnv_i64(hf, sum.merged_bytes);
    hf = fnv_i64(hf, sum.delims);
    hf = fnv_i64(hf, sum.empty_cells);
    hf = fnv_i64(hf, sum.eof_pads);

    int64_t expected_lines = total_chunks * CHUNK_LINES;
    int64_t ok = (sum.verify_err == 0 && sum.merged_lines == expected_lines &&
                  sum.delims == sum.merged_lines * (NUM_STREAMS - 1) && sum.empty_cells > 0 &&
                  sum.eof_pads > 0)
                     ? 1
                     : 0;

    printf(
        "coreutils_paste_merge_cols scale=%" PRId64 " streams=%d lines=%" PRId64
        " in_bytes=%" PRId64 " merged_bytes=%" PRId64 " delims=%" PRId64
        " empty_cells=%" PRId64 " eof_pads=%" PRId64 " ok=%" PRId64
        " checksum=%016" PRIx64 "\n",
        scale,
        NUM_STREAMS,
        sum.merged_lines,
        sum.in_bytes,
        sum.merged_bytes,
        sum.delims,
        sum.empty_cells,
        sum.eof_pads,
        ok,
        hf
    );

    return ok ? 0 : 1;
}
