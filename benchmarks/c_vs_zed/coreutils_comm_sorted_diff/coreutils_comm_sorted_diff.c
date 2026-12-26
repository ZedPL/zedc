/*
 * Coreutils `comm` Three-Column Sorted Stream Set-Difference & Intersection
 * Benchmark with Order Verification and Rolling Per-Column FNV-1a Hashes (C99).
 *
 * Bit-exact C99 counterpart to `coreutils_comm_sorted_diff.zed`.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BASE_BATCHES = 16,
    BASE_KEYS = 3500,
    M31 = 2147483647,
    LCG_MUL = 1103515245,
    LCG_INC = 12345,
    SEED_BASE = 246813579,
    SEED_STRIDE = 31415927
};

static const uint64_t M32 = 4294967295ULL;
static const uint64_t FNV_INIT_HI = 3421674724ULL;
static const uint64_t FNV_INIT_LO = 2216829733ULL;

typedef struct {
    uint64_t hi;
    uint64_t lo;
} U64;

typedef struct {
    int64_t *buf;
    int64_t buf_len;
    int64_t buf_cap;
    int64_t *offs;
    int64_t offs_len;
    int64_t offs_cap;
    int64_t n_lines;
} LineStream;

typedef struct {
    int64_t cmp;
    int64_t byte_cmps;
    int64_t lcp;
} CmpRes;

typedef struct {
    int64_t col1_count;
    int64_t col2_count;
    int64_t col3_count;
    int64_t col1_bytes;
    int64_t col2_bytes;
    int64_t col3_bytes;
    int64_t cmp_count;
    int64_t byte_cmps;
    int64_t max_lcp;
    U64 h_col1;
    U64 h_col2;
    U64 h_col3;
} CommResult;

typedef struct {
    int64_t total_a_lines;
    int64_t total_b_lines;
    int64_t col1_count;
    int64_t col2_count;
    int64_t col3_count;
    int64_t col1_bytes;
    int64_t col2_bytes;
    int64_t col3_bytes;
    int64_t cmp_count;
    int64_t byte_cmps;
    int64_t max_lcp;
    int64_t order_err;
    int64_t verify_err;
    U64 h_col1;
    U64 h_col2;
    U64 h_col3;
    U64 h;
} BenchSummary;

static int64_t lcg_next(int64_t s) {
    return ((s & (int64_t)M31) * (int64_t)LCG_MUL + (int64_t)LCG_INC) & (int64_t)M31;
}

static U64 fnv_init(void) {
    U64 h;
    h.hi = FNV_INIT_HI;
    h.lo = FNV_INIT_LO;
    return h;
}

static U64 fnv_byte(U64 h, int64_t b) {
    uint64_t x = h.lo ^ (uint64_t)(b & 255);
    uint64_t prod = x * 435ULL;
    uint64_t nh = (h.hi * 435ULL + (prod >> 32) + (x & 16777215ULL) * 256ULL) & M32;
    U64 out;
    out.hi = nh;
    out.lo = prod & M32;
    return out;
}

static U64 fnv_i64(U64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    U64 c = h;
    for (int k = 0; k < 8; ++k) {
        c = fnv_byte(c, (int64_t)((uv >> (k * 8)) & 255ULL));
    }
    return c;
}

static U64 fnv_u64(U64 h, U64 v) {
    return fnv_i64(fnv_i64(h, (int64_t)v.hi), (int64_t)v.lo);
}

static U64 fnv_line(U64 h, const int64_t *buf, int64_t s, int64_t e) {
    U64 c = h;
    for (int64_t p = s; p < e; ++p) {
        c = fnv_byte(c, buf[p]);
    }
    return fnv_byte(c, 10);
}

static void stream_init(LineStream *st, int64_t est_lines) {
    st->buf_len = 0;
    st->buf_cap = est_lines * 32 + 64;
    st->buf = (int64_t *)malloc((size_t)st->buf_cap * sizeof(int64_t));
    st->offs_len = 1;
    st->offs_cap = est_lines + 16;
    st->offs = (int64_t *)malloc((size_t)st->offs_cap * sizeof(int64_t));
    if (!st->buf || !st->offs) {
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

static void stream_append_line(LineStream *st, const int64_t *line, int64_t len) {
    if (st->buf_len + len > st->buf_cap) {
        while (st->buf_len + len > st->buf_cap) {
            st->buf_cap *= 2;
        }
        st->buf = (int64_t *)realloc(st->buf, (size_t)st->buf_cap * sizeof(int64_t));
        if (!st->buf) {
            fprintf(stderr, "oom\n");
            exit(2);
        }
    }
    for (int64_t i = 0; i < len; ++i) {
        st->buf[st->buf_len++] = line[i];
    }
    if (st->offs_len + 1 > st->offs_cap) {
        st->offs_cap *= 2;
        st->offs = (int64_t *)realloc(st->offs, (size_t)st->offs_cap * sizeof(int64_t));
        if (!st->offs) {
            fprintf(stderr, "oom\n");
            exit(2);
        }
    }
    st->offs[st->offs_len++] = st->buf_len;
    st->n_lines += 1;
}

static int64_t format_key(int64_t *out, int64_t ns, int64_t grp, int64_t seq, int64_t var_id) {
    int64_t n = 0;
    /* "ns" + 2 digits */
    out[n++] = 110;
    out[n++] = 115;
    out[n++] = 48 + (ns / 10) % 10;
    out[n++] = 48 + ns % 10;
    out[n++] = 47; /* '/' */
    /* "g" + 3 digits */
    out[n++] = 103;
    out[n++] = 48 + (grp / 100) % 10;
    out[n++] = 48 + (grp / 10) % 10;
    out[n++] = 48 + grp % 10;
    out[n++] = 47; /* '/' */
    /* "rec_" + 6 digits */
    out[n++] = 114;
    out[n++] = 101;
    out[n++] = 99;
    out[n++] = 95;
    out[n++] = 48 + (seq / 100000) % 10;
    out[n++] = 48 + (seq / 10000) % 10;
    out[n++] = 48 + (seq / 1000) % 10;
    out[n++] = 48 + (seq / 100) % 10;
    out[n++] = 48 + (seq / 10) % 10;
    out[n++] = 48 + seq % 10;
    out[n++] = 95; /* '_' */
    /* 4-char deterministic prefix tag from (ns, grp, seq) */
    int64_t tag = (ns * 131 + grp * 17 + seq * 31) & 65535;
    out[n++] = 97 + (tag % 26);
    out[n++] = 97 + ((tag / 26) % 26);
    out[n++] = 97 + ((tag / 676) % 26);
    out[n++] = 48 + ((tag >> 3) % 10);
    out[n++] = 45; /* '-' */
    /* Monotonic variant character ensures strict ordering when var_id increases */
    out[n++] = 97 + var_id;
    /* Variable-length tail (0..4 bytes) */
    int64_t tail_len = (seq + var_id) & 3;
    for (int64_t t = 0; t < tail_len; ++t) {
        int64_t v = (tag + t * 7 + var_id * 3) % 36;
        out[n++] = (v < 10) ? (48 + v) : (97 + v - 10);
    }
    return n;
}

static void generate_batch(int64_t batch_idx, LineStream *a, LineStream *b) {
    int64_t n_keys = (int64_t)BASE_KEYS + (batch_idx % 5) * 128;
    stream_init(a, n_keys);
    stream_init(b, n_keys);

    int64_t s = ((int64_t)SEED_BASE + batch_idx * (int64_t)SEED_STRIDE) & (int64_t)M31;
    int64_t ns = 0;
    int64_t grp = 0;
    int64_t seq = 0;
    int64_t var_id = 0;
    int64_t burst_rem = 0;
    int64_t burst_mode = 0;
    int64_t key_buf[36];

    for (int64_t k = 0; k < n_keys; ++k) {
        s = lcg_next(s);
        int64_t t = (s >> 16) & 31;
        if (k > 0) {
            if (t == 0 && ns < 98) {
                ns += 1;
                grp = 0;
                seq = 0;
                var_id = 0;
            } else if (t <= 4) {
                int64_t step = 1 + ((s >> 21) & 3);
                if (grp + step < 999) {
                    grp += step;
                    seq = 0;
                    var_id = 0;
                } else if (ns < 98) {
                    ns += 1;
                    grp = 0;
                    seq = 0;
                    var_id = 0;
                } else {
                    seq += 1;
                    var_id = 0;
                }
            } else if (t <= 11 && var_id < 24) {
                var_id += 1;
            } else {
                int64_t step = 1 + ((s >> 21) & 7);
                if (seq + step < 999990) {
                    seq += step;
                    var_id = 0;
                } else {
                    grp += 1;
                    seq = 0;
                    var_id = 0;
                }
            }
        }

        int64_t klen = format_key(key_buf, ns, grp, seq, var_id);

        if (burst_rem == 0) {
            s = lcg_next(s);
            int64_t m = (s >> 16) & 7;
            if (m == 0) {
                burst_mode = 1;
                burst_rem = 6 + ((s >> 19) & 15);
            } else if (m == 1) {
                burst_mode = 2;
                burst_rem = 6 + ((s >> 19) & 15);
            } else if (m == 2) {
                burst_mode = 3;
                burst_rem = 6 + ((s >> 19) & 15);
            } else {
                burst_mode = 0;
                burst_rem = 12 + ((s >> 19) & 15);
            }
        }

        int64_t ca = 0;
        int64_t cb = 0;
        if (burst_mode == 1) {
            ca = 1;
            cb = 0;
        } else if (burst_mode == 2) {
            ca = 0;
            cb = 1;
        } else if (burst_mode == 3) {
            ca = 1;
            cb = 1;
        } else {
            s = lcg_next(s);
            int64_t p = (s >> 16) & 15;
            if (p < 5) {
                ca = 1;
                cb = 0;
            } else if (p < 10) {
                ca = 0;
                cb = 1;
            } else if (p < 14) {
                ca = 1;
                cb = 1;
            } else if (p == 14) {
                ca = 2 + ((s >> 20) & 1);
                cb = 1;
            } else {
                ca = 1;
                cb = 2 + ((s >> 20) & 1);
            }
        }
        burst_rem -= 1;

        for (int64_t c = 0; c < ca; ++c) {
            stream_append_line(a, key_buf, klen);
        }
        for (int64_t c = 0; c < cb; ++c) {
            stream_append_line(b, key_buf, klen);
        }
    }
}

static CmpRes cmp_line(
    const int64_t *abuf, int64_t as, int64_t ae,
    const int64_t *bbuf, int64_t bs, int64_t be
) {
    int64_t alen = ae - as;
    int64_t blen = be - bs;
    int64_t mlen = (alen < blen) ? alen : blen;
    int64_t k = 0;
    int64_t diff = 0;
    while (k < mlen && diff == 0) {
        int64_t av = abuf[as + k];
        int64_t bv = bbuf[bs + k];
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
            st->buf, st->offs[i - 1], st->offs[i],
            st->buf, st->offs[i], st->offs[i + 1]
        );
        if (r.cmp > 0) {
            err += 1;
        }
    }
    return err;
}

static CommResult comm_merge(const LineStream *a, const LineStream *b) {
    CommResult res;
    memset(&res, 0, sizeof(res));
    res.h_col1 = fnv_init();
    res.h_col2 = fnv_init();
    res.h_col3 = fnv_init();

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
            res.col1_count += 1;
            res.col1_bytes += ae - as;
            res.h_col1 = fnv_line(res.h_col1, a->buf, as, ae);
            i += 1;
        } else if (cr.cmp > 0) {
            res.col2_count += 1;
            res.col2_bytes += be - bs;
            res.h_col2 = fnv_line(res.h_col2, b->buf, bs, be);
            j += 1;
        } else {
            res.col3_count += 1;
            res.col3_bytes += ae - as;
            res.h_col3 = fnv_line(res.h_col3, a->buf, as, ae);
            i += 1;
            j += 1;
        }
    }
    while (i < a->n_lines) {
        int64_t as = a->offs[i];
        int64_t ae = a->offs[i + 1];
        res.col1_count += 1;
        res.col1_bytes += ae - as;
        res.h_col1 = fnv_line(res.h_col1, a->buf, as, ae);
        i += 1;
    }
    while (j < b->n_lines) {
        int64_t bs = b->offs[j];
        int64_t be = b->offs[j + 1];
        res.col2_count += 1;
        res.col2_bytes += be - bs;
        res.h_col2 = fnv_line(res.h_col2, b->buf, bs, be);
        j += 1;
    }
    return res;
}

static void run_batch(int64_t batch_idx, BenchSummary *sum) {
    LineStream a;
    LineStream b;
    generate_batch(batch_idx, &a, &b);

    int64_t oerr = verify_sorted(&a) + verify_sorted(&b);
    CommResult cr = comm_merge(&a, &b);

    int64_t verr = 0;
    if (cr.col1_count + cr.col3_count != a.n_lines) {
        verr += 1;
    }
    if (cr.col2_count + cr.col3_count != b.n_lines) {
        verr += 1;
    }
    if (cr.col1_bytes + cr.col3_bytes != a.buf_len) {
        verr += 1;
    }
    if (cr.col2_bytes + cr.col3_bytes != b.buf_len) {
        verr += 1;
    }
    if (cr.col1_count == 0 || cr.col2_count == 0 || cr.col3_count == 0) {
        verr += 1;
    }

    sum->total_a_lines += a.n_lines;
    sum->total_b_lines += b.n_lines;
    sum->col1_count += cr.col1_count;
    sum->col2_count += cr.col2_count;
    sum->col3_count += cr.col3_count;
    sum->col1_bytes += cr.col1_bytes;
    sum->col2_bytes += cr.col2_bytes;
    sum->col3_bytes += cr.col3_bytes;
    sum->cmp_count += cr.cmp_count;
    sum->byte_cmps += cr.byte_cmps;
    if (cr.max_lcp > sum->max_lcp) {
        sum->max_lcp = cr.max_lcp;
    }
    sum->order_err += oerr;
    sum->verify_err += verr;
    sum->h_col1 = fnv_u64(sum->h_col1, cr.h_col1);
    sum->h_col2 = fnv_u64(sum->h_col2, cr.h_col2);
    sum->h_col3 = fnv_u64(sum->h_col3, cr.h_col3);

    U64 hb = sum->h;
    hb = fnv_u64(hb, cr.h_col1);
    hb = fnv_u64(hb, cr.h_col2);
    hb = fnv_u64(hb, cr.h_col3);
    hb = fnv_i64(hb, cr.col1_count);
    hb = fnv_i64(hb, cr.col2_count);
    hb = fnv_i64(hb, cr.col3_count);
    hb = fnv_i64(hb, cr.cmp_count);
    hb = fnv_i64(hb, cr.byte_cmps);
    sum->h = hb;

    stream_free(&a);
    stream_free(&b);
}

static int64_t parse_pos_int(const char *s) {
    if (!s || !s[0]) {
        return 0;
    }
    int64_t acc = 0;
    for (size_t i = 0; s[i] != '\0'; ++i) {
        int64_t d = (int64_t)(unsigned char)s[i] - 48;
        if (d < 0 || d > 9 || acc > 1000000) {
            return 0;
        }
        acc = acc * 10 + d;
    }
    return (acc > 0 && acc <= 1000000) ? acc : 0;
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
    int64_t total_batches = (int64_t)BASE_BATCHES * scale;

    BenchSummary sum;
    memset(&sum, 0, sizeof(sum));
    sum.h_col1 = fnv_init();
    sum.h_col2 = fnv_init();
    sum.h_col3 = fnv_init();
    sum.h = fnv_init();

    for (int64_t b = 0; b < total_batches; ++b) {
        run_batch(b, &sum);
    }

    U64 hf = sum.h;
    hf = fnv_i64(hf, total_batches);
    hf = fnv_i64(hf, sum.total_a_lines);
    hf = fnv_i64(hf, sum.total_b_lines);
    hf = fnv_i64(hf, sum.col1_count);
    hf = fnv_i64(hf, sum.col2_count);
    hf = fnv_i64(hf, sum.col3_count);
    hf = fnv_i64(hf, sum.col1_bytes + sum.col2_bytes + sum.col3_bytes);
    hf = fnv_i64(hf, sum.cmp_count);
    hf = fnv_i64(hf, sum.byte_cmps);
    hf = fnv_i64(hf, sum.max_lcp);
    hf = fnv_u64(hf, sum.h_col1);
    hf = fnv_u64(hf, sum.h_col2);
    hf = fnv_u64(hf, sum.h_col3);

    int64_t total_bytes = sum.col1_bytes + sum.col2_bytes + sum.col3_bytes;
    int64_t ok = (sum.order_err == 0 && sum.verify_err == 0 &&
                  sum.col1_count > 0 && sum.col2_count > 0 && sum.col3_count > 0 &&
                  sum.col1_count + sum.col3_count == sum.total_a_lines &&
                  sum.col2_count + sum.col3_count == sum.total_b_lines)
                     ? 1
                     : 0;

    printf(
        "coreutils_comm_sorted_diff scale=%" PRId64 " batches=%" PRId64
        " a_lines=%" PRId64 " b_lines=%" PRId64 " col1=%" PRId64
        " col2=%" PRId64 " col3=%" PRId64 " bytes=%" PRId64
        " cmps=%" PRId64 " byte_cmps=%" PRId64 " max_lcp=%" PRId64
        " ok=%" PRId64 " checksum=%08" PRIx32 "%08" PRIx32 "\n",
        scale,
        total_batches,
        sum.total_a_lines,
        sum.total_b_lines,
        sum.col1_count,
        sum.col2_count,
        sum.col3_count,
        total_bytes,
        sum.cmp_count,
        sum.byte_cmps,
        sum.max_lcp,
        ok,
        (uint32_t)hf.hi,
        (uint32_t)hf.lo
    );

    return ok ? 0 : 1;
}
