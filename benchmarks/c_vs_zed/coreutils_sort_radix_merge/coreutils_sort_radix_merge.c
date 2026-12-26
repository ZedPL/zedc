/*
 * Coreutils-Style Multi-Key Line Sorting Benchmark:
 *   Pass A: `sort -n` signed numeric key extraction + 4-pass stable LSD radix sort
 *   Pass B: `LC_ALL=C sort` 1-level MSD byte-bucket + stable bottom-up merge sort
 *   Pass C: `sort -t$'\t' -k1,1 -k2,2n -k3,3 -s` multi-key stable bottom-up merge sort
 * with strict monotonicity and tie-breaking stability verification (C99).
 *
 * Bit-exact C99 counterpart to `coreutils_sort_radix_merge.zed`.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BASE_BATCHES = 24,
    RUN_WIDTH = 16,
    M31 = 2147483647,
    LCG_MUL = 1103515245,
    LCG_INC = 12345,
    SEED_BASE = 246813579,
    SEED_STRIDE = 31415927
};

static const uint64_t M32 = 4294967295ULL;
static const uint64_t FNV_INIT_HI = 3421674724ULL;
static const uint64_t FNV_INIT_LO = 2216829733ULL;
static const int64_t RADIX_BIAS = 2147483648LL;

typedef struct {
    uint64_t hi;
    uint64_t lo;
} U64;

typedef struct {
    int64_t n_lines;
    int64_t buf_len;
    int64_t *buf;
    int64_t *line_off;
    int64_t *line_len;
    int64_t *f1_off;
    int64_t *f1_len;
    int64_t *f3_off;
    int64_t *f3_len;
    int64_t *num_key;
} RecordBatch;

typedef struct {
    int64_t total_lines;
    int64_t total_bytes;
    int64_t num_ties;
    int64_t lex_ties;
    int64_t mk_ties;
    int64_t comparisons;
    int64_t verify_err;
    U64 h;
} BenchSummary;

static int64_t lcg_next(int64_t s) {
    return ((s & M31) * (int64_t)LCG_MUL + (int64_t)LCG_INC) & M31;
}

static U64 fnv_init(void) {
    U64 h;
    h.hi = FNV_INIT_HI;
    h.lo = FNV_INIT_LO;
    return h;
}

static U64 fnv_i64(U64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; ++k) {
        uint64_t byte = (uv >> (k * 8)) & 255ULL;
        uint64_t x = h.lo ^ byte;
        uint64_t prod = x * 435ULL;
        uint64_t nh = (h.hi * 435ULL + (prod >> 32) + (x & 16777215ULL) * 256ULL) & M32;
        h.hi = nh;
        h.lo = prod & M32;
    }
    return h;
}

static int64_t emit_uint(int64_t *buf, int64_t pos, int64_t v) {
    if (v == 0) {
        buf[pos] = 48;
        return pos + 1;
    }
    int64_t p10 = 1;
    while (p10 * 10 <= v) {
        p10 *= 10;
    }
    int64_t cur = v;
    while (p10 > 0) {
        buf[pos] = 48 + (cur / p10);
        cur %= p10;
        p10 /= 10;
        pos += 1;
    }
    return pos;
}

static int64_t parse_sort_num(const int64_t *buf, int64_t off, int64_t len) {
    int64_t i = 0;
    while (i < len && (buf[off + i] == 32 || buf[off + i] == 9)) {
        i += 1;
    }
    int64_t neg = 0;
    if (i < len && buf[off + i] == 45) {
        neg = 1;
        i += 1;
    } else if (i < len && buf[off + i] == 43) {
        i += 1;
    }
    int64_t acc = 0;
    while (i < len) {
        int64_t d = buf[off + i] - 48;
        if (d < 0 || d > 9) {
            break;
        }
        acc = acc * 10 + d;
        i += 1;
    }
    return neg ? -acc : acc;
}

static RecordBatch gen_batch(int64_t b_idx) {
    int64_t n_lines = 1000 + (b_idx % 4) * 350;
    int64_t cap = n_lines * 40;
    int64_t *buf = (int64_t *)calloc((size_t)cap, sizeof(int64_t));
    int64_t *line_off = (int64_t *)calloc((size_t)n_lines, sizeof(int64_t));
    int64_t *line_len = (int64_t *)calloc((size_t)n_lines, sizeof(int64_t));
    int64_t *f1_off = (int64_t *)calloc((size_t)n_lines, sizeof(int64_t));
    int64_t *f1_len = (int64_t *)calloc((size_t)n_lines, sizeof(int64_t));
    int64_t *f3_off = (int64_t *)calloc((size_t)n_lines, sizeof(int64_t));
    int64_t *f3_len = (int64_t *)calloc((size_t)n_lines, sizeof(int64_t));
    int64_t *num_key = (int64_t *)calloc((size_t)n_lines, sizeof(int64_t));
    if (!buf || !line_off || !line_len || !f1_off || !f1_len || !f3_off || !f3_len || !num_key) {
        fprintf(stderr, "oom\n");
        exit(2);
    }

    int64_t s = lcg_next((SEED_BASE + b_idx * SEED_STRIDE) & M31);
    int64_t pos = 0;

    for (int64_t i = 0; i < n_lines; ++i) {
        int64_t start = pos;
        line_off[i] = start;

        /* Field 1: 3-byte group tag */
        s = lcg_next(s);
        int64_t g_mode = (s >> 8) % 10;
        if (g_mode < 6) {
            s = lcg_next(s);
            int64_t g_id = (s >> 8) % 16;
            buf[pos] = 97;
            buf[pos + 1] = 48 + (g_id / 10);
            buf[pos + 2] = 48 + (g_id % 10);
            pos += 3;
        } else {
            s = lcg_next(s);
            buf[pos] = 97 + ((s >> 8) % 26);
            s = lcg_next(s);
            buf[pos + 1] = 48 + ((s >> 8) % 10);
            s = lcg_next(s);
            buf[pos + 2] = 48 + ((s >> 8) % 10);
            pos += 3;
        }
        buf[pos] = 9;
        pos += 1;

        /* Field 2: signed numeric key with optional spaces, sign, leading zero */
        s = lcg_next(s);
        int64_t n_mode = (s >> 8) % 10;
        s = lcg_next(s);
        int64_t lead_sp = (s >> 8) % 3;
        for (int64_t sp = 0; sp < lead_sp; ++sp) {
            buf[pos] = 32;
            pos += 1;
        }

        int64_t val = 0;
        if (n_mode < 5) {
            s = lcg_next(s);
            val = ((s >> 8) % 17) - 8;
        } else if (n_mode < 8) {
            s = lcg_next(s);
            val = ((s >> 8) % 1001) - 500;
        } else {
            s = lcg_next(s);
            val = ((s >> 8) % 1000001) - 500000;
        }

        s = lcg_next(s);
        int64_t lead_z = (s >> 8) % 2;
        int64_t abs_v = val;
        if (val == 0) {
            s = lcg_next(s);
            if (((s >> 8) & 1) == 1) {
                buf[pos] = 45;
                pos += 1;
            }
        } else if (val < 0) {
            buf[pos] = 45;
            pos += 1;
            abs_v = -val;
        }
        if (lead_z == 1) {
            buf[pos] = 48;
            pos += 1;
        }
        pos = emit_uint(buf, pos, abs_v);
        buf[pos] = 9;
        pos += 1;

        /* Field 3: variable-length lexicographic secondary key */
        s = lcg_next(s);
        int64_t k_mode = (s >> 8) % 10;
        if (k_mode < 5) {
            s = lcg_next(s);
            int64_t tok = (s >> 8) % 8;
            buf[pos] = 107;
            buf[pos + 1] = 48 + tok;
            buf[pos + 2] = 120;
            buf[pos + 3] = 97 + (tok % 4);
            pos += 4;
        } else {
            s = lcg_next(s);
            int64_t klen = 4 + ((s >> 8) % 7);
            buf[pos] = 109;
            buf[pos + 1] = 48 + (klen % 4);
            pos += 2;
            for (int64_t c = 2; c < klen; ++c) {
                s = lcg_next(s);
                buf[pos] = 97 + ((s >> 8) % 8);
                pos += 1;
            }
        }
        buf[pos] = 9;
        pos += 1;

        /* Field 4: 4-byte payload tag + newline (small pool on hot keys to exercise full-line ties) */
        s = lcg_next(s);
        int64_t pid = (k_mode < 5) ? ((s >> 8) % 4) : ((s >> 8) % 1000);
        buf[pos] = 112;
        buf[pos + 1] = 48 + (pid / 100);
        buf[pos + 2] = 48 + ((pid / 10) % 10);
        buf[pos + 3] = 48 + (pid % 10);
        buf[pos + 4] = 10;
        pos += 5;

        line_len[i] = pos - start;
    }

    /* Parse tab-delimited fields and numeric keys from raw line buffer */
    for (int64_t i = 0; i < n_lines; ++i) {
        int64_t off = line_off[i];
        int64_t len = line_len[i];
        int64_t tab1 = -1;
        int64_t tab2 = -1;
        int64_t tab3 = -1;
        for (int64_t k = 0; k < len; ++k) {
            if (buf[off + k] == 9) {
                if (tab1 < 0) {
                    tab1 = k;
                } else if (tab2 < 0) {
                    tab2 = k;
                } else if (tab3 < 0) {
                    tab3 = k;
                }
            }
        }
        f1_off[i] = off;
        f1_len[i] = tab1;
        int64_t f2_off = off + tab1 + 1;
        int64_t f2_len = tab2 - tab1 - 1;
        f3_off[i] = off + tab2 + 1;
        f3_len[i] = tab3 - tab2 - 1;
        num_key[i] = parse_sort_num(buf, f2_off, f2_len);
    }

    RecordBatch rb;
    rb.n_lines = n_lines;
    rb.buf_len = pos;
    rb.buf = buf;
    rb.line_off = line_off;
    rb.line_len = line_len;
    rb.f1_off = f1_off;
    rb.f1_len = f1_len;
    rb.f3_off = f3_off;
    rb.f3_len = f3_len;
    rb.num_key = num_key;
    return rb;
}

static void free_batch(RecordBatch *rb) {
    free(rb->buf);
    free(rb->line_off);
    free(rb->line_len);
    free(rb->f1_off);
    free(rb->f1_len);
    free(rb->f3_off);
    free(rb->f3_len);
    free(rb->num_key);
}

static int64_t cmp_bytes(
    const int64_t *buf,
    int64_t oa,
    int64_t la,
    int64_t ob,
    int64_t lb
) {
    int64_t m = la < lb ? la : lb;
    for (int64_t k = 0; k < m; ++k) {
        int64_t ba = buf[oa + k];
        int64_t bb = buf[ob + k];
        if (ba != bb) {
            return ba < bb ? -1 : 1;
        }
    }
    if (la < lb) {
        return -1;
    }
    if (la > lb) {
        return 1;
    }
    return 0;
}

static int64_t cmp_line_lex(const RecordBatch *rb, int64_t a, int64_t b) {
    return cmp_bytes(rb->buf, rb->line_off[a], rb->line_len[a], rb->line_off[b], rb->line_len[b]);
}

static int64_t cmp_multikey(const RecordBatch *rb, int64_t a, int64_t b) {
    int64_t c1 = cmp_bytes(rb->buf, rb->f1_off[a], rb->f1_len[a], rb->f1_off[b], rb->f1_len[b]);
    if (c1 != 0) {
        return c1;
    }
    int64_t ka = rb->num_key[a];
    int64_t kb = rb->num_key[b];
    if (ka < kb) {
        return -1;
    }
    if (ka > kb) {
        return 1;
    }
    return cmp_bytes(rb->buf, rb->f3_off[a], rb->f3_len[a], rb->f3_off[b], rb->f3_len[b]);
}

static void radix_sort_numeric(const RecordBatch *rb, int64_t *idx, int64_t *tmp) {
    int64_t n = rb->n_lines;
    int64_t counts[256];
    int64_t offsets[256];
    for (int64_t i = 0; i < n; ++i) {
        idx[i] = i;
    }
    for (int64_t pass = 0; pass < 4; ++pass) {
        int64_t shift = pass * 8;
        memset(counts, 0, sizeof(counts));
        for (int64_t i = 0; i < n; ++i) {
            int64_t ukey = rb->num_key[idx[i]] + RADIX_BIAS;
            int64_t b = (ukey >> shift) & 255;
            counts[b] += 1;
        }
        int64_t acc = 0;
        for (int64_t b = 0; b < 256; ++b) {
            offsets[b] = acc;
            acc += counts[b];
        }
        for (int64_t i = 0; i < n; ++i) {
            int64_t id = idx[i];
            int64_t ukey = rb->num_key[id] + RADIX_BIAS;
            int64_t b = (ukey >> shift) & 255;
            int64_t p = offsets[b];
            tmp[p] = id;
            offsets[b] = p + 1;
        }
        for (int64_t i = 0; i < n; ++i) {
            idx[i] = tmp[i];
        }
    }
}

static int64_t stable_merge_sort_range(
    const RecordBatch *rb,
    int64_t *idx,
    int64_t *tmp,
    int64_t lo,
    int64_t hi,
    int64_t mode
) {
    int64_t cmps = 0;
    for (int64_t base = lo; base < hi; base += RUN_WIDTH) {
        int64_t end = base + RUN_WIDTH;
        if (end > hi) {
            end = hi;
        }
        for (int64_t i = base + 1; i < end; ++i) {
            int64_t key_id = idx[i];
            int64_t j = i - 1;
            while (j >= base) {
                int64_t c = (mode == 0) ? cmp_line_lex(rb, idx[j], key_id)
                                        : cmp_multikey(rb, idx[j], key_id);
                cmps += 1;
                if (c > 0) {
                    idx[j + 1] = idx[j];
                    j -= 1;
                } else {
                    break;
                }
            }
            idx[j + 1] = key_id;
        }
    }

    int64_t len = hi - lo;
    for (int64_t width = RUN_WIDTH; width < len; width *= 2) {
        for (int64_t left = lo; left < hi; left += width * 2) {
            int64_t mid = left + width;
            if (mid > hi) {
                mid = hi;
            }
            int64_t right = mid + width;
            if (right > hi) {
                right = hi;
            }
            int64_t i = left;
            int64_t j = mid;
            int64_t k = left;
            while (i < mid && j < right) {
                int64_t c = (mode == 0) ? cmp_line_lex(rb, idx[i], idx[j])
                                        : cmp_multikey(rb, idx[i], idx[j]);
                cmps += 1;
                if (c <= 0) {
                    tmp[k] = idx[i];
                    i += 1;
                } else {
                    tmp[k] = idx[j];
                    j += 1;
                }
                k += 1;
            }
            while (i < mid) {
                tmp[k] = idx[i];
                i += 1;
                k += 1;
            }
            while (j < right) {
                tmp[k] = idx[j];
                j += 1;
                k += 1;
            }
        }
        for (int64_t p = lo; p < hi; ++p) {
            idx[p] = tmp[p];
        }
    }
    return cmps;
}

static int64_t lex_bucket_merge_sort(const RecordBatch *rb, int64_t *idx, int64_t *tmp) {
    int64_t n = rb->n_lines;
    int64_t counts[256];
    int64_t starts[256];
    int64_t cursor[256];
    memset(counts, 0, sizeof(counts));

    for (int64_t i = 0; i < n; ++i) {
        int64_t b = rb->buf[rb->line_off[i]] & 255;
        counts[b] += 1;
    }
    int64_t acc = 0;
    for (int64_t b = 0; b < 256; ++b) {
        starts[b] = acc;
        cursor[b] = acc;
        acc += counts[b];
    }
    for (int64_t i = 0; i < n; ++i) {
        int64_t b = rb->buf[rb->line_off[i]] & 255;
        int64_t p = cursor[b];
        idx[p] = i;
        cursor[b] = p + 1;
    }

    int64_t cmps = 0;
    for (int64_t b = 0; b < 256; ++b) {
        if (counts[b] > 1) {
            cmps += stable_merge_sort_range(rb, idx, tmp, starts[b], starts[b] + counts[b], 0);
        }
    }
    return cmps;
}

static void run_batch(int64_t b_idx, BenchSummary *sum) {
    RecordBatch rb = gen_batch(b_idx);
    int64_t n = rb.n_lines;
    int64_t *idx = (int64_t *)calloc((size_t)n, sizeof(int64_t));
    int64_t *tmp = (int64_t *)calloc((size_t)n, sizeof(int64_t));
    if (!idx || !tmp) {
        fprintf(stderr, "oom\n");
        exit(2);
    }

    U64 h = sum->h;
    h = fnv_i64(h, n);
    h = fnv_i64(h, rb.buf_len);

    /* Pass A: sort -n (4-pass stable LSD radix sort) */
    radix_sort_numeric(&rb, idx, tmp);
    int64_t num_ties = 0;
    int64_t err_a = 0;
    for (int64_t i = 0; i < n; ++i) {
        h = fnv_i64(h, idx[i] * 131 + rb.num_key[idx[i]]);
        if (i + 1 < n) {
            int64_t ka = rb.num_key[idx[i]];
            int64_t kb = rb.num_key[idx[i + 1]];
            if (ka > kb) {
                err_a += 1;
            } else if (ka == kb) {
                num_ties += 1;
                if (idx[i] >= idx[i + 1]) {
                    err_a += 1;
                }
            }
        }
    }

    /* Pass B: LC_ALL=C full-line lexicographic MSD bucket + stable merge sort */
    int64_t cmps_b = lex_bucket_merge_sort(&rb, idx, tmp);
    int64_t lex_ties = 0;
    int64_t err_b = 0;
    for (int64_t i = 0; i < n; ++i) {
        h = fnv_i64(h, idx[i] * 257 + rb.line_len[idx[i]]);
        if (i + 1 < n) {
            int64_t c = cmp_line_lex(&rb, idx[i], idx[i + 1]);
            if (c > 0) {
                err_b += 1;
            } else if (c == 0) {
                lex_ties += 1;
                if (idx[i] >= idx[i + 1]) {
                    err_b += 1;
                }
            }
        }
    }

    /* Pass C: multi-key (-k1,1 -k2,2n -k3,3 -s) stable merge sort */
    for (int64_t i = 0; i < n; ++i) {
        idx[i] = i;
    }
    int64_t cmps_c = stable_merge_sort_range(&rb, idx, tmp, 0, n, 1);
    int64_t mk_ties = 0;
    int64_t err_c = 0;
    for (int64_t i = 0; i < n; ++i) {
        h = fnv_i64(h, idx[i] * 521 + rb.buf[rb.line_off[idx[i]]]);
        if (i + 1 < n) {
            int64_t c = cmp_multikey(&rb, idx[i], idx[i + 1]);
            if (c > 0) {
                err_c += 1;
            } else if (c == 0) {
                mk_ties += 1;
                if (idx[i] >= idx[i + 1]) {
                    err_c += 1;
                }
            }
        }
    }

    sum->total_lines += n;
    sum->total_bytes += rb.buf_len;
    sum->num_ties += num_ties;
    sum->lex_ties += lex_ties;
    sum->mk_ties += mk_ties;
    sum->comparisons += cmps_b + cmps_c;
    sum->verify_err += err_a + err_b + err_c;
    sum->h = h;

    free(idx);
    free(tmp);
    free_batch(&rb);
}

static int64_t parse_pos_int(const char *s) {
    if (!s || !s[0]) {
        return 0;
    }
    int64_t acc = 0;
    for (size_t i = 0; s[i] != '\0'; ++i) {
        if (s[i] < '0' || s[i] > '9') {
            return 0;
        }
        if (acc > 1000000) {
            return 0;
        }
        acc = acc * 10 + (int64_t)(s[i] - '0');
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
    sum.h = fnv_init();

    for (int64_t b = 0; b < total_batches; ++b) {
        run_batch(b, &sum);
    }

    U64 hf = sum.h;
    hf = fnv_i64(hf, total_batches);
    hf = fnv_i64(hf, sum.total_lines);
    hf = fnv_i64(hf, sum.total_bytes);
    hf = fnv_i64(hf, sum.num_ties);
    hf = fnv_i64(hf, sum.lex_ties);
    hf = fnv_i64(hf, sum.mk_ties);
    hf = fnv_i64(hf, sum.comparisons);

    int64_t ok = (sum.verify_err == 0 && sum.total_lines > 0 && sum.num_ties > 0 &&
                  sum.lex_ties > 0 && sum.mk_ties > 0 && sum.comparisons > 0)
                     ? 1
                     : 0;

    printf(
        "coreutils_sort_radix_merge scale=%" PRId64 " batches=%" PRId64
        " lines=%" PRId64 " bytes=%" PRId64 " num_ties=%" PRId64
        " lex_ties=%" PRId64 " mk_ties=%" PRId64 " comparisons=%" PRId64
        " ok=%" PRId64 " checksum=%08" PRIx32 "%08" PRIx32 "\n",
        scale,
        total_batches,
        sum.total_lines,
        sum.total_bytes,
        sum.num_ties,
        sum.lex_ties,
        sum.mk_ties,
        sum.comparisons,
        ok,
        (uint32_t)hf.hi,
        (uint32_t)hf.lo
    );

    return ok ? 0 : 1;
}
