/*
 * Coreutils `comm` Three-Way Set Partition (Left-Only, Right-Only, Both)
 * Benchmark over Two 120,000-Line Sorted Synthetic Streams (C99).
 *
 * Bit-exact C99 counterpart to `coreutils_comm_threeway_sets.zed`.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    LINES_PER_STREAM = 120000,
    MAX_LINE_LEN = 32,
    MAX_SCALE = 1000000,
    ASCII_LF = 10,
    ASCII_DASH = 45,
    ASCII_SLASH = 47,
    ASCII_ZERO = 48,
    ASCII_UNDERSCORE = 95,
    ASCII_LOWER_A = 97,
    ASCII_LOWER_D = 100,
    ASCII_LOWER_K = 107,
    ASCII_LOWER_S = 115,
    DOM_MAX = 98,
    SHARD_MAX = 998,
    SEQ_MAX = 999980,
    VAR_MAX = 24,
    BURST_BASE = 6,
    MIXED_BASE = 12,
    BURST_SPAN_MASK = 15,
    LCG_SHIFT = 16,
    LCG_STEP_SHIFT = 21,
    LCG_BURST_SHIFT = 19,
    LCG_DUP_SHIFT = 20,
    TAG_MASK = 65535,
    BYTE_MASK = 255,
    ALPHA_LEN = 26,
    ALPHA_SQ = 676,
    ALNUM_LEN = 36,
    DIGIT_BASE = 10,
    TAIL_MASK = 3
};

static const int64_t M31 = INT64_C(2147483647);
static const int64_t LCG_MUL = INT64_C(1103515245);
static const int64_t LCG_INC = INT64_C(12345);
static const int64_t SEED_BASE = INT64_C(135792468);
static const int64_t SEED_STRIDE = INT64_C(271828183);
static const uint64_t FNV_OFFSET = UINT64_C(0xcbf29ce484222325);
static const uint64_t FNV_PRIME = UINT64_C(0x00000100000001b3);

typedef struct {
    uint8_t *buf;
    int64_t buf_len;
    int64_t buf_cap;
    int64_t *offs;
    int64_t offs_len;
    int64_t n_lines;
} LineStream;

typedef struct {
    int64_t cmp;
    int64_t byte_cmps;
    int64_t lcp;
} CmpRes;

typedef struct {
    int64_t left_only;
    int64_t right_only;
    int64_t both;
    int64_t left_bytes;
    int64_t right_bytes;
    int64_t both_bytes;
    int64_t cmp_count;
    int64_t byte_cmps;
    int64_t max_lcp;
    uint64_t h_left;
    uint64_t h_right;
    uint64_t h_both;
} CommResult;

typedef struct {
    int64_t a_lines;
    int64_t b_lines;
    int64_t left_only;
    int64_t right_only;
    int64_t both;
    int64_t left_bytes;
    int64_t right_bytes;
    int64_t both_bytes;
    int64_t cmp_count;
    int64_t byte_cmps;
    int64_t max_lcp;
    int64_t order_err;
    int64_t verify_err;
    uint64_t h_left;
    uint64_t h_right;
    uint64_t h_both;
    uint64_t h;
} BenchSummary;

static int64_t lcg_next(int64_t s) {
    return ((s & M31) * LCG_MUL + LCG_INC) & M31;
}

static uint64_t fnv_byte(uint64_t h, int64_t b) {
    return (h ^ (uint64_t)(b & BYTE_MASK)) * FNV_PRIME;
}

static uint64_t fnv_i64(uint64_t h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    uint64_t c = h;
    for (int k = 0; k < 8; ++k) {
        c = fnv_byte(c, (int64_t)((uv >> (k * 8)) & (uint64_t)BYTE_MASK));
    }
    return c;
}

static uint64_t fnv_u64(uint64_t h, uint64_t v) {
    uint64_t hi = (v >> 32) & UINT64_C(0xffffffff);
    uint64_t lo = v & UINT64_C(0xffffffff);
    return fnv_i64(fnv_i64(h, (int64_t)hi), (int64_t)lo);
}

static uint64_t fnv_line(uint64_t h, const uint8_t *buf, int64_t s, int64_t e) {
    uint64_t c = h;
    for (int64_t p = s; p < e; ++p) {
        c = fnv_byte(c, (int64_t)buf[p]);
    }
    return fnv_byte(c, ASCII_LF);
}

static void stream_init(LineStream *st, int64_t target_lines) {
    st->buf_len = 0;
    st->buf_cap = target_lines * MAX_LINE_LEN + MAX_LINE_LEN;
    st->buf = (uint8_t *)malloc((size_t)st->buf_cap * sizeof(uint8_t));
    st->offs_len = 1;
    st->offs = (int64_t *)malloc((size_t)(target_lines + 1) * sizeof(int64_t));
    if (st->buf == NULL || st->offs == NULL) {
        free(st->buf);
        free(st->offs);
        fprintf(stderr, "oom\n");
        exit(2);
    }
    st->offs[0] = 0;
    st->n_lines = 0;
}

static void stream_free(LineStream *st) {
    free(st->buf);
    free(st->offs);
    st->buf = NULL;
    st->offs = NULL;
}

static void stream_append_line(LineStream *st, const uint8_t *line, int64_t len) {
    memcpy(st->buf + st->buf_len, line, (size_t)len);
    st->buf_len += len;
    st->offs[st->offs_len++] = st->buf_len;
    st->n_lines += 1;
}

static int64_t format_key(uint8_t *out, int64_t dom, int64_t shard, int64_t seq, int64_t var_id) {
    int64_t n = 0;
    out[n++] = (uint8_t)ASCII_LOWER_D;
    out[n++] = (uint8_t)(ASCII_ZERO + (dom / 10) % DIGIT_BASE);
    out[n++] = (uint8_t)(ASCII_ZERO + dom % DIGIT_BASE);
    out[n++] = (uint8_t)ASCII_SLASH;
    out[n++] = (uint8_t)ASCII_LOWER_S;
    out[n++] = (uint8_t)(ASCII_ZERO + (shard / 100) % DIGIT_BASE);
    out[n++] = (uint8_t)(ASCII_ZERO + (shard / 10) % DIGIT_BASE);
    out[n++] = (uint8_t)(ASCII_ZERO + shard % DIGIT_BASE);
    out[n++] = (uint8_t)ASCII_SLASH;
    out[n++] = (uint8_t)ASCII_LOWER_K;
    out[n++] = (uint8_t)(ASCII_ZERO + (seq / 100000) % DIGIT_BASE);
    out[n++] = (uint8_t)(ASCII_ZERO + (seq / 10000) % DIGIT_BASE);
    out[n++] = (uint8_t)(ASCII_ZERO + (seq / 1000) % DIGIT_BASE);
    out[n++] = (uint8_t)(ASCII_ZERO + (seq / 100) % DIGIT_BASE);
    out[n++] = (uint8_t)(ASCII_ZERO + (seq / 10) % DIGIT_BASE);
    out[n++] = (uint8_t)(ASCII_ZERO + seq % DIGIT_BASE);
    out[n++] = (uint8_t)ASCII_UNDERSCORE;
    int64_t tag = (dom * 131 + shard * 29 + seq * 17) & TAG_MASK;
    out[n++] = (uint8_t)(ASCII_LOWER_A + (tag % ALPHA_LEN));
    out[n++] = (uint8_t)(ASCII_LOWER_A + ((tag / ALPHA_LEN) % ALPHA_LEN));
    out[n++] = (uint8_t)(ASCII_LOWER_A + ((tag / ALPHA_SQ) % ALPHA_LEN));
    out[n++] = (uint8_t)ASCII_DASH;
    out[n++] = (uint8_t)(ASCII_LOWER_A + var_id);
    int64_t tail_len = (seq + var_id) & TAIL_MASK;
    for (int64_t t = 0; t < tail_len; ++t) {
        int64_t v = (tag + t * 11 + var_id * 5) % ALNUM_LEN;
        out[n++] = (uint8_t)((v < DIGIT_BASE) ? (ASCII_ZERO + v) : (ASCII_LOWER_A + v - DIGIT_BASE));
    }
    return n;
}

static void generate_streams(int64_t iter_idx, LineStream *a, LineStream *b) {
    stream_init(a, LINES_PER_STREAM);
    stream_init(b, LINES_PER_STREAM);

    int64_t s = (SEED_BASE + iter_idx * SEED_STRIDE) & M31;
    int64_t dom = 0;
    int64_t shard = 0;
    int64_t seq = 0;
    int64_t var_id = 0;
    int64_t burst_rem = 0;
    int64_t burst_mode = 0;
    int64_t step_idx = 0;
    uint8_t key_buf[MAX_LINE_LEN];

    while (a->n_lines < LINES_PER_STREAM || b->n_lines < LINES_PER_STREAM) {
        s = lcg_next(s);
        int64_t t = (s >> LCG_SHIFT) & 31;
        if (step_idx > 0) {
            if (t == 0 && dom < DOM_MAX) {
                dom += 1;
                shard = 0;
                seq = 0;
                var_id = 0;
            } else if (t <= 3) {
                int64_t stp = 1 + ((s >> LCG_STEP_SHIFT) & 3);
                if (shard + stp < SHARD_MAX) {
                    shard += stp;
                    seq = 0;
                    var_id = 0;
                } else if (dom < DOM_MAX) {
                    dom += 1;
                    shard = 0;
                    seq = 0;
                    var_id = 0;
                } else {
                    seq += 1;
                    var_id = 0;
                }
            } else if (t <= 10 && var_id < VAR_MAX) {
                var_id += 1;
            } else {
                int64_t stp = 1 + ((s >> LCG_STEP_SHIFT) & 7);
                if (seq + stp < SEQ_MAX) {
                    seq += stp;
                    var_id = 0;
                } else {
                    shard += 1;
                    seq = 0;
                    var_id = 0;
                }
            }
        }
        step_idx += 1;

        int64_t klen = format_key(key_buf, dom, shard, seq, var_id);

        if (burst_rem == 0) {
            s = lcg_next(s);
            int64_t m = (s >> LCG_SHIFT) & 7;
            if (m == 0) {
                burst_mode = 1;
                burst_rem = BURST_BASE + ((s >> LCG_BURST_SHIFT) & BURST_SPAN_MASK);
            } else if (m == 1) {
                burst_mode = 2;
                burst_rem = BURST_BASE + ((s >> LCG_BURST_SHIFT) & BURST_SPAN_MASK);
            } else if (m == 2) {
                burst_mode = 3;
                burst_rem = BURST_BASE + ((s >> LCG_BURST_SHIFT) & BURST_SPAN_MASK);
            } else {
                burst_mode = 0;
                burst_rem = MIXED_BASE + ((s >> LCG_BURST_SHIFT) & BURST_SPAN_MASK);
            }
        }

        int64_t ca = 0;
        int64_t cb = 0;
        if (burst_mode == 1) {
            ca = 1;
        } else if (burst_mode == 2) {
            cb = 1;
        } else if (burst_mode == 3) {
            ca = 1;
            cb = 1;
        } else {
            s = lcg_next(s);
            int64_t p = (s >> LCG_SHIFT) & 15;
            if (p < 5) {
                ca = 1;
            } else if (p < 10) {
                cb = 1;
            } else if (p < 14) {
                ca = 1;
                cb = 1;
            } else if (p == 14) {
                ca = 2 + ((s >> LCG_DUP_SHIFT) & 1);
                cb = 1;
            } else {
                ca = 1;
                cb = 2 + ((s >> LCG_DUP_SHIFT) & 1);
            }
        }
        burst_rem -= 1;

        int64_t rem_a = LINES_PER_STREAM - a->n_lines;
        int64_t rem_b = LINES_PER_STREAM - b->n_lines;
        if (rem_a == 0 && cb == 0) {
            cb = 1;
        } else if (rem_b == 0 && ca == 0) {
            ca = 1;
        }
        if (ca > rem_a) {
            ca = rem_a;
        }
        if (cb > rem_b) {
            cb = rem_b;
        }
        for (int64_t c = 0; c < ca; ++c) {
            stream_append_line(a, key_buf, klen);
        }
        for (int64_t c = 0; c < cb; ++c) {
            stream_append_line(b, key_buf, klen);
        }
    }
}

static CmpRes cmp_line(
    const uint8_t *abuf, int64_t as, int64_t ae, const uint8_t *bbuf, int64_t bs, int64_t be
) {
    int64_t alen = ae - as;
    int64_t blen = be - bs;
    int64_t mlen = (alen < blen) ? alen : blen;
    int64_t k = 0;
    int64_t diff = 0;
    while (k < mlen && diff == 0) {
        int64_t av = (int64_t)abuf[as + k];
        int64_t bv = (int64_t)bbuf[bs + k];
        if (av != bv) {
            diff = (av < bv) ? -1 : 1;
        }
        k += 1;
    }
    CmpRes r;
    r.byte_cmps = k;
    if (diff != 0) {
        r.cmp = diff;
        r.lcp = k - 1;
    } else if (alen < blen) {
        r.cmp = -1;
        r.lcp = mlen;
    } else if (alen > blen) {
        r.cmp = 1;
        r.lcp = mlen;
    } else {
        r.cmp = 0;
        r.lcp = mlen;
    }
    return r;
}

static int64_t verify_sorted(const LineStream *st) {
    int64_t err = 0;
    for (int64_t i = 1; i < st->n_lines; ++i) {
        CmpRes r = cmp_line(
            st->buf, st->offs[i - 1], st->offs[i], st->buf, st->offs[i], st->offs[i + 1]
        );
        if (r.cmp > 0) {
            err += 1;
        }
    }
    return err;
}

static CommResult comm_threeway(const LineStream *a, const LineStream *b) {
    CommResult res;
    memset(&res, 0, sizeof(res));
    res.h_left = FNV_OFFSET;
    res.h_right = FNV_OFFSET;
    res.h_both = FNV_OFFSET;

    int64_t i = 0;
    int64_t j = 0;
    while (i < a->n_lines && j < b->n_lines) {
        int64_t as = a->offs[i];
        int64_t ae = a->offs[i + 1];
        int64_t bs = b->offs[j];
        int64_t be = b->offs[j + 1];
        CmpRes cr = cmp_line(a->buf, as, ae, b->buf, bs, be);
        res.cmp_count += 1;
        res.byte_cmps += cr.byte_cmps;
        if (cr.cmp != 0 && cr.lcp > res.max_lcp) {
            res.max_lcp = cr.lcp;
        }
        if (cr.cmp < 0) {
            res.left_only += 1;
            res.left_bytes += ae - as;
            res.h_left = fnv_line(res.h_left, a->buf, as, ae);
            i += 1;
        } else if (cr.cmp > 0) {
            res.right_only += 1;
            res.right_bytes += be - bs;
            res.h_right = fnv_line(res.h_right, b->buf, bs, be);
            j += 1;
        } else {
            res.both += 1;
            res.both_bytes += ae - as;
            res.h_both = fnv_line(res.h_both, a->buf, as, ae);
            i += 1;
            j += 1;
        }
    }
    while (i < a->n_lines) {
        int64_t as = a->offs[i];
        int64_t ae = a->offs[i + 1];
        res.left_only += 1;
        res.left_bytes += ae - as;
        res.h_left = fnv_line(res.h_left, a->buf, as, ae);
        i += 1;
    }
    while (j < b->n_lines) {
        int64_t bs = b->offs[j];
        int64_t be = b->offs[j + 1];
        res.right_only += 1;
        res.right_bytes += be - bs;
        res.h_right = fnv_line(res.h_right, b->buf, bs, be);
        j += 1;
    }
    return res;
}

static void run_iter(int64_t iter_idx, BenchSummary *sum) {
    LineStream a;
    LineStream b;
    generate_streams(iter_idx, &a, &b);

    int64_t oerr = verify_sorted(&a) + verify_sorted(&b);
    CommResult cr = comm_threeway(&a, &b);

    int64_t verr = 0;
    if (a.n_lines != LINES_PER_STREAM || b.n_lines != LINES_PER_STREAM) {
        verr += 1;
    }
    if (cr.left_only + cr.both != a.n_lines || cr.right_only + cr.both != b.n_lines) {
        verr += 1;
    }
    if (cr.left_bytes + cr.both_bytes != a.buf_len || cr.right_bytes + cr.both_bytes != b.buf_len) {
        verr += 1;
    }
    if (cr.left_only == 0 || cr.right_only == 0 || cr.both == 0) {
        verr += 1;
    }

    sum->a_lines += a.n_lines;
    sum->b_lines += b.n_lines;
    sum->left_only += cr.left_only;
    sum->right_only += cr.right_only;
    sum->both += cr.both;
    sum->left_bytes += cr.left_bytes;
    sum->right_bytes += cr.right_bytes;
    sum->both_bytes += cr.both_bytes;
    sum->cmp_count += cr.cmp_count;
    sum->byte_cmps += cr.byte_cmps;
    if (cr.max_lcp > sum->max_lcp) {
        sum->max_lcp = cr.max_lcp;
    }
    sum->order_err += oerr;
    sum->verify_err += verr;
    sum->h_left = fnv_u64(sum->h_left, cr.h_left);
    sum->h_right = fnv_u64(sum->h_right, cr.h_right);
    sum->h_both = fnv_u64(sum->h_both, cr.h_both);

    uint64_t hb = sum->h;
    hb = fnv_u64(hb, cr.h_left);
    hb = fnv_u64(hb, cr.h_right);
    hb = fnv_u64(hb, cr.h_both);
    hb = fnv_i64(hb, cr.left_only);
    hb = fnv_i64(hb, cr.right_only);
    hb = fnv_i64(hb, cr.both);
    hb = fnv_i64(hb, cr.cmp_count);
    hb = fnv_i64(hb, cr.byte_cmps);
    sum->h = hb;

    stream_free(&a);
    stream_free(&b);
}

static int64_t parse_pos_int(const char *s) {
    if (s == NULL || s[0] == '\0') {
        return 0;
    }
    int64_t acc = 0;
    for (size_t i = 0; s[i] != '\0'; ++i) {
        int64_t d = (int64_t)(unsigned char)s[i] - ASCII_ZERO;
        if (d < 0 || d > 9 || acc > MAX_SCALE) {
            return 0;
        }
        acc = acc * DIGIT_BASE + d;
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

    BenchSummary sum;
    memset(&sum, 0, sizeof(sum));
    sum.h_left = FNV_OFFSET;
    sum.h_right = FNV_OFFSET;
    sum.h_both = FNV_OFFSET;
    sum.h = FNV_OFFSET;

    for (int64_t iter = 0; iter < scale; ++iter) {
        run_iter(iter, &sum);
    }

    int64_t total_bytes = sum.left_bytes + sum.right_bytes + sum.both_bytes;
    uint64_t hf = sum.h;
    hf = fnv_i64(hf, scale);
    hf = fnv_i64(hf, sum.a_lines);
    hf = fnv_i64(hf, sum.b_lines);
    hf = fnv_i64(hf, sum.left_only);
    hf = fnv_i64(hf, sum.right_only);
    hf = fnv_i64(hf, sum.both);
    hf = fnv_i64(hf, total_bytes);
    hf = fnv_i64(hf, sum.cmp_count);
    hf = fnv_i64(hf, sum.byte_cmps);
    hf = fnv_i64(hf, sum.max_lcp);
    hf = fnv_u64(hf, sum.h_left);
    hf = fnv_u64(hf, sum.h_right);
    hf = fnv_u64(hf, sum.h_both);

    int64_t ok = (sum.order_err == 0 && sum.verify_err == 0 &&
                  sum.a_lines == LINES_PER_STREAM * scale &&
                  sum.b_lines == LINES_PER_STREAM * scale &&
                  sum.left_only + sum.both == sum.a_lines &&
                  sum.right_only + sum.both == sum.b_lines)
                     ? 1
                     : 0;

    printf(
        "coreutils_comm_threeway_sets scale=%" PRId64 " a_lines=%" PRId64 " b_lines=%" PRId64
        " left_only=%" PRId64 " right_only=%" PRId64 " both=%" PRId64 " bytes=%" PRId64
        " cmps=%" PRId64 " byte_cmps=%" PRId64 " max_lcp=%" PRId64 " ok=%" PRId64
        " checksum=%016" PRIx64 "\n",
        scale,
        sum.a_lines,
        sum.b_lines,
        sum.left_only,
        sum.right_only,
        sum.both,
        total_bytes,
        sum.cmp_count,
        sum.byte_cmps,
        sum.max_lcp,
        ok,
        hf
    );

    return ok ? 0 : 1;
}
