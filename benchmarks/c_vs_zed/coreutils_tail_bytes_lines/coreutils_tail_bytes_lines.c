/*
 * Ring-Buffered `tail -n 250` & `tail -c 8192` Sliding Window over 3 MiB
 * Synthetic Multi-Line Stream (C99 Reference).
 *
 * Streams 3 MiB (3,145,728 bytes at scale=1) in 4 KiB chunks through two
 * simultaneous fixed-capacity circular ring buffers:
 *   1. `tail -c 8192` byte sliding window (8,192-byte circular buffer)
 *   2. `tail -n 250` line sliding window (250-slot circular line buffer)
 *
 * Self-verifies sequence monotonicity, byte-for-byte overlap parity between
 * the retained `tail -c 8192` window and the suffix of the retained
 * `tail -n 250` lines, and prints exact 64-bit FNV-1a checksums.
 *
 * Build:
 *   gcc -std=c99 -O3 -march=native -ffp-contract=off -Wall -Wextra -Werror \
 *       coreutils_tail_bytes_lines.c -o coreutils_tail_bytes_lines -lm
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    BASE_CHUNKS = 768,
    CHUNK_BYTES = 4096,
    TAIL_BYTES = 8192,
    TAIL_BYTE_MASK = 8191,
    TAIL_LINES = 250,
    LINE_STRIDE = 128,
    BYTE_NL = 10,
    BYTE_SPACE = 32,
    BYTE_ZERO = 48,
    BYTE_COLON = 58
};

static const uint32_t M31 = 2147483647u;
static const uint64_t LCG_MUL = 1103515245ull;
static const uint64_t LCG_INC = 12345ull;
static const uint32_t SEED_INIT = 135792468u;
static const uint64_t FNV_OFFSET = 14695981039346656037ull;
static const uint64_t FNV_PRIME = 1099511628211ull;

typedef struct {
    uint32_t rng;
    int64_t line_id;
    int pos_in_line;
    int target_len;
} StreamGen;

typedef struct {
    uint8_t buf[TAIL_BYTES];
    int head;
    int64_t total_bytes;
} ByteRing;

typedef struct {
    uint8_t buf[TAIL_LINES * LINE_STRIDE];
    int lens[TAIL_LINES];
    int64_t seqs[TAIL_LINES];
    int cur_slot;
    int cur_len;
    int64_t total_lines;
    int64_t evicted_lines;
    int64_t empty_lines;
    int min_len;
    int max_len;
    int partial_tail;
} LineRing;

typedef struct {
    int kept_bytes;
    int64_t nl_count;
    int first_byte;
    int last_byte;
    uint64_t hash;
} TailCReport;

typedef struct {
    int kept_lines;
    int64_t kept_bytes;
    uint64_t hash;
    uint64_t first_hash;
    uint64_t last_hash;
    int64_t err;
} TailNReport;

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

static int pow10_small(int exp) {
    if (exp == 0) {
        return 1;
    }
    if (exp == 1) {
        return 10;
    }
    if (exp == 2) {
        return 100;
    }
    if (exp == 3) {
        return 1000;
    }
    if (exp == 4) {
        return 10000;
    }
    return 100000;
}

static int choose_line_len(int64_t line_id, uint32_t r) {
    if (line_id % 37 == 0) {
        return 1;
    }
    if (line_id % 19 == 0) {
        return 10 + (int)((r >> 10) % 16u);
    }
    if (line_id % 13 == 0) {
        return 80 + (int)((r >> 10) % 33u);
    }
    return 28 + (int)((r >> 10) % 52u);
}

static void gen_chunk(StreamGen *g, uint8_t *chunk, int n) {
    for (int i = 0; i < n; i++) {
        if (g->pos_in_line == 0) {
            g->rng = lcg_next(g->rng);
            g->target_len = choose_line_len(g->line_id, g->rng);
        }
        uint8_t b;
        if (g->pos_in_line == g->target_len - 1) {
            b = (uint8_t)BYTE_NL;
            g->line_id++;
            g->pos_in_line = 0;
        } else {
            if (g->target_len >= 10 && g->pos_in_line < 6) {
                int divisor = pow10_small(5 - g->pos_in_line);
                b = (uint8_t)(BYTE_ZERO + (int)((g->line_id / divisor) % 10));
            } else if (g->target_len >= 10 && g->pos_in_line == 6) {
                b = (uint8_t)BYTE_COLON;
            } else if (g->target_len >= 10 && g->pos_in_line == 7) {
                b = (uint8_t)BYTE_SPACE;
            } else {
                g->rng = lcg_next(g->rng);
                b = (uint8_t)(33 + (int)((g->rng >> 12) % 94u));
            }
            g->pos_in_line++;
        }
        chunk[i] = b;
    }
}

static void push_byte_ring(ByteRing *br, const uint8_t *chunk, int n) {
    int h = br->head;
    for (int i = 0; i < n; i++) {
        br->buf[h] = chunk[i];
        h = (h + 1) & TAIL_BYTE_MASK;
    }
    br->head = h;
    br->total_bytes += (int64_t)n;
}

static void finish_line(LineRing *lr) {
    int len = lr->cur_len;
    lr->lens[lr->cur_slot] = len;
    lr->seqs[lr->cur_slot] = lr->total_lines;
    if (len < lr->min_len) {
        lr->min_len = len;
    }
    if (len > lr->max_len) {
        lr->max_len = len;
    }
    if (len == 1) {
        lr->empty_lines++;
    }
    if (lr->total_lines >= TAIL_LINES) {
        lr->evicted_lines++;
    }
    lr->total_lines++;
    lr->cur_slot++;
    if (lr->cur_slot == TAIL_LINES) {
        lr->cur_slot = 0;
    }
    lr->cur_len = 0;
}

static void push_line_ring(LineRing *lr, const uint8_t *chunk, int n) {
    for (int i = 0; i < n; i++) {
        uint8_t b = chunk[i];
        if (lr->cur_len < LINE_STRIDE) {
            lr->buf[lr->cur_slot * LINE_STRIDE + lr->cur_len] = b;
            lr->cur_len++;
        }
        if (b == (uint8_t)BYTE_NL) {
            finish_line(lr);
        }
    }
}

static TailCReport analyze_tail_c(const ByteRing *br) {
    TailCReport r;
    r.kept_bytes = (br->total_bytes < TAIL_BYTES) ? (int)br->total_bytes : TAIL_BYTES;
    int start = (br->total_bytes >= TAIL_BYTES) ? br->head : 0;
    r.nl_count = 0;
    r.first_byte = 0;
    r.last_byte = 0;
    r.hash = FNV_OFFSET;
    for (int i = 0; i < r.kept_bytes; i++) {
        uint8_t b = br->buf[(start + i) & TAIL_BYTE_MASK];
        if (i == 0) {
            r.first_byte = (int)b;
        }
        if (i == r.kept_bytes - 1) {
            r.last_byte = (int)b;
        }
        if (b == (uint8_t)BYTE_NL) {
            r.nl_count++;
        }
        r.hash = fnv_byte(r.hash, b);
    }
    return r;
}

static TailNReport analyze_tail_n(const LineRing *lr) {
    TailNReport r;
    r.kept_lines = (lr->total_lines < TAIL_LINES) ? (int)lr->total_lines : TAIL_LINES;
    r.kept_bytes = 0;
    r.hash = FNV_OFFSET;
    r.first_hash = FNV_OFFSET;
    r.last_hash = FNV_OFFSET;
    r.err = 0;
    int start_slot = (lr->total_lines >= TAIL_LINES) ? lr->cur_slot : 0;
    int64_t expected_base = lr->total_lines - (int64_t)r.kept_lines;
    for (int j = 0; j < r.kept_lines; j++) {
        int slot = start_slot + j;
        if (slot >= TAIL_LINES) {
            slot -= TAIL_LINES;
        }
        if (lr->seqs[slot] != expected_base + (int64_t)j) {
            r.err++;
        }
        int len = lr->lens[slot];
        r.kept_bytes += (int64_t)len;
        uint64_t lh = FNV_OFFSET;
        int base = slot * LINE_STRIDE;
        for (int k = 0; k < len; k++) {
            uint8_t b = lr->buf[base + k];
            r.hash = fnv_byte(r.hash, b);
            lh = fnv_byte(lh, b);
        }
        if (j == 0) {
            r.first_hash = lh;
        }
        if (j == r.kept_lines - 1) {
            r.last_hash = lh;
        }
    }
    return r;
}

static int64_t verify_overlap(const ByteRing *br, const LineRing *lr, int kept_c, int kept_n,
                              int64_t tail_n_bytes) {
    int64_t overlap = ((int64_t)kept_c < tail_n_bytes) ? (int64_t)kept_c : tail_n_bytes;
    int64_t skip = tail_n_bytes - overlap;
    int byte_start = (br->total_bytes >= TAIL_BYTES) ? br->head : 0;
    int byte_off = kept_c - (int)overlap;
    int start_slot = (lr->total_lines >= TAIL_LINES) ? lr->cur_slot : 0;
    int64_t seen = 0;
    int64_t mismatch = 0;
    for (int j = 0; j < kept_n; j++) {
        int slot = start_slot + j;
        if (slot >= TAIL_LINES) {
            slot -= TAIL_LINES;
        }
        int len = lr->lens[slot];
        int base = slot * LINE_STRIDE;
        for (int k = 0; k < len; k++) {
            if (seen >= skip) {
                int bi = (byte_start + byte_off + (int)(seen - skip)) & TAIL_BYTE_MASK;
                if (lr->buf[base + k] != br->buf[bi]) {
                    mismatch++;
                }
            }
            seen++;
        }
    }
    return mismatch;
}

static int parse_pos_int(const char *s) {
    if (s == NULL || s[0] == '\0') {
        return 0;
    }
    int acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        int d = (int)(unsigned char)s[i] - BYTE_ZERO;
        if (d < 0 || d > 9 || acc > 1000000) {
            return 0;
        }
        acc = acc * 10 + d;
    }
    return (acc > 0 && acc <= 1000000) ? acc : 0;
}

static int parse_scale(int argc, char **argv) {
    for (int i = 1; i + 1 < argc; i++) {
        if (argv[i][0] == '-' && argv[i][1] == '-' && argv[i][2] == 's' && argv[i][3] == 'c' &&
            argv[i][4] == 'a' && argv[i][5] == 'l' && argv[i][6] == 'e' && argv[i][7] == '\0') {
            int v = parse_pos_int(argv[i + 1]);
            return (v > 0) ? v : 1;
        }
    }
    if (argc > 1) {
        int v = parse_pos_int(argv[1]);
        if (v > 0) {
            return v;
        }
    }
    return 1;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    int total_chunks = BASE_CHUNKS * scale;
    uint8_t *chunk = (uint8_t *)calloc((size_t)CHUNK_BYTES, 1);
    ByteRing *br = (ByteRing *)calloc(1, sizeof(ByteRing));
    LineRing *lr = (LineRing *)calloc(1, sizeof(LineRing));
    if (chunk == NULL || br == NULL || lr == NULL) {
        free(chunk);
        free(br);
        free(lr);
        return 2;
    }
    lr->min_len = LINE_STRIDE;
    StreamGen gen;
    gen.rng = SEED_INIT;
    gen.line_id = 0;
    gen.pos_in_line = 0;
    gen.target_len = 0;
    for (int c = 0; c < total_chunks; c++) {
        gen_chunk(&gen, chunk, CHUNK_BYTES);
        push_byte_ring(br, chunk, CHUNK_BYTES);
        push_line_ring(lr, chunk, CHUNK_BYTES);
    }
    if (lr->cur_len > 0) {
        lr->partial_tail = 1;
        finish_line(lr);
    }
    TailCReport tc = analyze_tail_c(br);
    TailNReport tn = analyze_tail_n(lr);
    int64_t overlap = ((int64_t)tc.kept_bytes < tn.kept_bytes) ? (int64_t)tc.kept_bytes : tn.kept_bytes;
    int64_t ov_err = verify_overlap(br, lr, tc.kept_bytes, tn.kept_lines, tn.kept_bytes);
    int64_t total_err = tn.err + ov_err;
    uint64_t hf = FNV_OFFSET;
    hf = fnv_i64(hf, br->total_bytes);
    hf = fnv_i64(hf, lr->total_lines);
    hf = fnv_i64(hf, lr->evicted_lines);
    hf = fnv_i64(hf, lr->empty_lines);
    hf = fnv_i64(hf, (int64_t)lr->min_len);
    hf = fnv_i64(hf, (int64_t)lr->max_len);
    hf = fnv_i64(hf, (int64_t)lr->partial_tail);
    hf = fnv_i64(hf, tc.nl_count);
    hf = fnv_i64(hf, tn.kept_bytes);
    hf = fnv_i64(hf, overlap);
    hf = fnv_i64(hf, (int64_t)(tc.hash >> 32));
    hf = fnv_i64(hf, (int64_t)(tc.hash & 4294967295ull));
    hf = fnv_i64(hf, (int64_t)(tn.hash >> 32));
    hf = fnv_i64(hf, (int64_t)(tn.hash & 4294967295ull));
    hf = fnv_i64(hf, (int64_t)(tn.first_hash >> 32));
    hf = fnv_i64(hf, (int64_t)(tn.first_hash & 4294967295ull));
    hf = fnv_i64(hf, (int64_t)(tn.last_hash >> 32));
    hf = fnv_i64(hf, (int64_t)(tn.last_hash & 4294967295ull));
    int ok = (total_err == 0 && br->total_bytes == (int64_t)total_chunks * (int64_t)CHUNK_BYTES &&
              tc.kept_bytes == TAIL_BYTES && tn.kept_lines == TAIL_LINES && overlap == TAIL_BYTES);
    printf("coreutils_tail_bytes_lines scale=%d chunks=%d bytes=%" PRId64 " lines=%" PRId64
           " evicted=%" PRId64 " empty=%" PRId64 " min_len=%d max_len=%d partial=%d"
           " tail_c=%d tail_c_nl=%" PRId64 " tail_c_first=%d tail_c_last=%d"
           " tail_n=%d tail_n_bytes=%" PRId64 " overlap=%" PRId64
           " tail_c_hash=%016" PRIx64 " tail_n_hash=%016" PRIx64
           " tail_n_first=%016" PRIx64 " tail_n_last=%016" PRIx64
           " ok=%d checksum=%016" PRIx64 "\n",
           scale, total_chunks, br->total_bytes, lr->total_lines, lr->evicted_lines, lr->empty_lines,
           lr->min_len, lr->max_len, lr->partial_tail, tc.kept_bytes, tc.nl_count, tc.first_byte,
           tc.last_byte, tn.kept_lines, tn.kept_bytes, overlap, tc.hash, tn.hash, tn.first_hash,
           tn.last_hash, ok, hf);
    free(chunk);
    free(br);
    free(lr);
    return ok ? 0 : 1;
}
