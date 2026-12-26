/*
 * Deterministic Roaring Bitmap Array/Bitset/Run Container AND/OR/XOR Set Algebra Benchmark (C99).
 *
 * Implements a complete 32-bit Roaring Bitmap container engine with:
 *   - Sorted 16-bit Array containers (card <= 4096)
 *   - 8 KB Bitset containers (2048 x 32-bit words = 65536 bits)
 *   - Run-length encoded Run containers (sorted non-adjacent [start, len] intervals)
 *   - Exact pairwise AND / OR / XOR set algebra, run-optimization, and zero-alloc cardinality
 *   - 200 deterministic set-algebra queries per scale unit with algebraic identity verification
 *     and split-32 64-bit FNV-1a checksum.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    KIND_EMPTY = 0,
    KIND_ARRAY = 1,
    KIND_BITSET = 2,
    KIND_RUN = 3,

    BITSET_WORDS = 2048,
    ARRAY_MAX_CARD = 4096,
    RUN_MAX_RUNS = 2048,

    NUM_BITMAPS = 16,
    NUM_CHUNKS = 32,
    QUERIES_PER_SCALE = 200
};

#define LCG_MASK 2147483647LL
#define U32_MASK 4294967295ULL

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

typedef struct {
    int64_t kind;
    int64_t card;
    int64_t len;
    int64_t *data;
} Container;

typedef struct {
    int64_t n;
    int64_t *keys;
    Container *containers;
} RoaringBitmap;

static Hash64 fnv64_init(void) {
    Hash64 h;
    h.hi = 3421674724U;
    h.lo = 2216829733U;
    return h;
}

static Hash64 fnv64_i64(Hash64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        uint64_t x = (uint64_t)h.lo ^ ((uv >> (k * 8)) & 255ULL);
        uint64_t p = x * 435ULL;
        uint64_t nhi = ((uint64_t)h.hi * 435ULL + (p >> 32) + (x & 16777215ULL) * 256ULL) & U32_MASK;
        h.hi = (uint32_t)nhi;
        h.lo = (uint32_t)(p & U32_MASK);
    }
    return h;
}

static int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) & LCG_MASK;
}

static int64_t popcount32(int64_t w) {
    uint32_t x = (uint32_t)w;
    x = x - ((x >> 1) & 0x55555555U);
    x = (x & 0x33333333U) + ((x >> 2) & 0x33333333U);
    x = (x + (x >> 4)) & 0x0F0F0F0FU;
    x = x + (x >> 8);
    x = x + (x >> 16);
    return (int64_t)(x & 0x3FU);
}

static Container container_empty(void) {
    Container c;
    c.kind = KIND_EMPTY;
    c.card = 0;
    c.len = 0;
    c.data = NULL;
    return c;
}

static void container_free(Container *c) {
    free(c->data);
    c->data = NULL;
    c->len = 0;
    c->card = 0;
    c->kind = KIND_EMPTY;
}

static Container container_clone(const Container *src) {
    Container dst;
    dst.kind = src->kind;
    dst.card = src->card;
    dst.len = src->len;
    if (src->len > 0) {
        dst.data = (int64_t *)malloc((size_t)src->len * sizeof(int64_t));
        memcpy(dst.data, src->data, (size_t)src->len * sizeof(int64_t));
    } else {
        dst.data = NULL;
    }
    return dst;
}

static void bitmap_free(RoaringBitmap *b) {
    for (int64_t i = 0; i < b->n; i++) {
        container_free(&b->containers[i]);
    }
    free(b->keys);
    free(b->containers);
    b->keys = NULL;
    b->containers = NULL;
    b->n = 0;
}

static int64_t bitmap_card(const RoaringBitmap *b) {
    int64_t total = 0;
    for (int64_t i = 0; i < b->n; i++) {
        total += b->containers[i].card;
    }
    return total;
}

static void bitset_set_range(int64_t *words, int64_t start, int64_t len) {
    int64_t end = start + len;
    int64_t w0 = start >> 5;
    int64_t w1 = end >> 5;
    int64_t b0 = start & 31;
    int64_t b1 = end & 31;
    if (w0 == w1) {
        uint32_t m0 = (uint32_t)((0xFFFFFFFFULL << b0) & U32_MASK);
        uint32_t m1 = (uint32_t)(0xFFFFFFFFULL >> (31 - b1));
        words[w0] |= (int64_t)(m0 & m1);
    } else {
        uint32_t m0 = (uint32_t)((0xFFFFFFFFULL << b0) & U32_MASK);
        uint32_t m1 = (uint32_t)(0xFFFFFFFFULL >> (31 - b1));
        words[w0] |= (int64_t)m0;
        for (int64_t w = w0 + 1; w < w1; w++) {
            words[w] = (int64_t)U32_MASK;
        }
        words[w1] |= (int64_t)m1;
    }
}

static int64_t bitset_count_range(const int64_t *words, int64_t start, int64_t len) {
    int64_t end = start + len;
    int64_t w0 = start >> 5;
    int64_t w1 = end >> 5;
    int64_t b0 = start & 31;
    int64_t b1 = end & 31;
    if (w0 == w1) {
        uint32_t m0 = (uint32_t)((0xFFFFFFFFULL << b0) & U32_MASK);
        uint32_t m1 = (uint32_t)(0xFFFFFFFFULL >> (31 - b1));
        return popcount32(words[w0] & (int64_t)(m0 & m1));
    }
    uint32_t m0 = (uint32_t)((0xFFFFFFFFULL << b0) & U32_MASK);
    uint32_t m1 = (uint32_t)(0xFFFFFFFFULL >> (31 - b1));
    int64_t cnt = popcount32(words[w0] & (int64_t)m0);
    for (int64_t w = w0 + 1; w < w1; w++) {
        cnt += popcount32(words[w]);
    }
    cnt += popcount32(words[w1] & (int64_t)m1);
    return cnt;
}

static int64_t *container_to_bitset_words(const Container *c) {
    int64_t *words = (int64_t *)calloc((size_t)BITSET_WORDS, sizeof(int64_t));
    if (c->kind == KIND_BITSET) {
        memcpy(words, c->data, (size_t)BITSET_WORDS * sizeof(int64_t));
    } else if (c->kind == KIND_ARRAY) {
        for (int64_t i = 0; i < c->len; i++) {
            int64_t v = c->data[i];
            words[v >> 5] |= (1LL << (v & 31));
        }
    } else if (c->kind == KIND_RUN) {
        for (int64_t i = 0; i < c->len; i += 2) {
            bitset_set_range(words, c->data[i], c->data[i + 1]);
        }
    }
    return words;
}

static Container bitset_words_to_array(const int64_t *words, int64_t card) {
    Container out;
    out.kind = KIND_ARRAY;
    out.card = card;
    out.len = card;
    out.data = (int64_t *)malloc((size_t)card * sizeof(int64_t));
    int64_t pos = 0;
    for (int64_t w = 0; w < BITSET_WORDS; w++) {
        int64_t word = words[w];
        if (word == 0) {
            continue;
        }
        int64_t base = w << 5;
        for (int64_t b = 0; b < 32; b++) {
            if (((word >> b) & 1LL) != 0) {
                out.data[pos++] = base + b;
            }
        }
    }
    return out;
}

static Container bitset_words_canonical(int64_t *words, int64_t card) {
    if (card == 0) {
        free(words);
        return container_empty();
    }
    if (card <= ARRAY_MAX_CARD) {
        Container out = bitset_words_to_array(words, card);
        free(words);
        return out;
    }
    Container out;
    out.kind = KIND_BITSET;
    out.card = card;
    out.len = BITSET_WORDS;
    out.data = words;
    return out;
}

static Container run_to_array(const Container *r) {
    Container out;
    out.kind = KIND_ARRAY;
    out.card = r->card;
    out.len = r->card;
    out.data = (int64_t *)malloc((size_t)r->card * sizeof(int64_t));
    int64_t pos = 0;
    for (int64_t i = 0; i < r->len; i += 2) {
        int64_t st = r->data[i];
        int64_t ln = r->data[i + 1];
        for (int64_t k = 0; k <= ln; k++) {
            out.data[pos++] = st + k;
        }
    }
    return out;
}

static Container container_run_optimize(const Container *c) {
    if (c->kind == KIND_EMPTY || c->card == 0) {
        return container_empty();
    }
    if (c->kind == KIND_RUN) {
        int64_t n_runs = c->len / 2;
        if (c->card <= ARRAY_MAX_CARD && c->card <= 2 * n_runs) {
            return run_to_array(c);
        }
        return container_clone(c);
    }
    if (c->kind == KIND_ARRAY) {
        int64_t n_runs = 1;
        for (int64_t i = 1; i < c->len; i++) {
            if (c->data[i] != c->data[i - 1] + 1) {
                n_runs++;
            }
        }
        if (n_runs <= RUN_MAX_RUNS && 2 * n_runs < c->card) {
            int64_t *runs = (int64_t *)malloc((size_t)(2 * n_runs) * sizeof(int64_t));
            int64_t pos = 0;
            int64_t st = c->data[0];
            int64_t prev = st;
            for (int64_t i = 1; i < c->len; i++) {
                int64_t v = c->data[i];
                if (v == prev + 1) {
                    prev = v;
                } else {
                    runs[pos++] = st;
                    runs[pos++] = prev - st;
                    st = v;
                    prev = v;
                }
            }
            runs[pos++] = st;
            runs[pos++] = prev - st;
            Container out;
            out.kind = KIND_RUN;
            out.card = c->card;
            out.len = pos;
            out.data = runs;
            return out;
        }
        return container_clone(c);
    }
    /* KIND_BITSET: count runs and extract if compact */
    int64_t n_runs = 0;
    int64_t prev_bit = 0;
    for (int64_t w = 0; w < BITSET_WORDS; w++) {
        uint32_t word = (uint32_t)c->data[w];
        uint32_t shifted = (word << 1) | (uint32_t)prev_bit;
        uint32_t starts = word & (~shifted);
        n_runs += popcount32((int64_t)starts);
        prev_bit = (int64_t)((word >> 31) & 1U);
    }
    if (n_runs <= RUN_MAX_RUNS && 2 * n_runs < ARRAY_MAX_CARD && 2 * n_runs < c->card) {
        int64_t *runs = (int64_t *)malloc((size_t)(2 * n_runs) * sizeof(int64_t));
        int64_t pos = 0;
        int64_t in_run = 0;
        int64_t run_st = 0;
        for (int64_t w = 0; w < BITSET_WORDS; w++) {
            int64_t word = c->data[w];
            int64_t base = w << 5;
            if (word == 0) {
                if (in_run) {
                    runs[pos++] = run_st;
                    runs[pos++] = (base - 1) - run_st;
                    in_run = 0;
                }
            } else if (word == (int64_t)U32_MASK) {
                if (!in_run) {
                    in_run = 1;
                    run_st = base;
                }
            } else {
                for (int64_t b = 0; b < 32; b++) {
                    int64_t bit = (word >> b) & 1LL;
                    if (bit != 0) {
                        if (!in_run) {
                            in_run = 1;
                            run_st = base + b;
                        }
                    } else if (in_run) {
                        runs[pos++] = run_st;
                        runs[pos++] = (base + b - 1) - run_st;
                        in_run = 0;
                    }
                }
            }
        }
        if (in_run) {
            runs[pos++] = run_st;
            runs[pos++] = 65535 - run_st;
        }
        Container out;
        out.kind = KIND_RUN;
        out.card = c->card;
        out.len = pos;
        out.data = runs;
        return out;
    }
    if (c->card <= ARRAY_MAX_CARD) {
        return bitset_words_to_array(c->data, c->card);
    }
    return container_clone(c);
}

/* ==================== Container AND ==================== */

static Container and_arr_arr(const Container *a, const Container *b) {
    int64_t cap = a->len < b->len ? a->len : b->len;
    int64_t *buf = (int64_t *)malloc((size_t)cap * sizeof(int64_t));
    int64_t i = 0, j = 0, n = 0;
    while (i < a->len && j < b->len) {
        int64_t va = a->data[i];
        int64_t vb = b->data[j];
        if (va < vb) {
            i++;
        } else if (va > vb) {
            j++;
        } else {
            buf[n++] = va;
            i++;
            j++;
        }
    }
    if (n == 0) {
        free(buf);
        return container_empty();
    }
    Container out;
    out.kind = KIND_ARRAY;
    out.card = n;
    out.len = n;
    out.data = buf;
    return out;
}

static Container and_arr_bs(const Container *a, const Container *bs) {
    int64_t *buf = (int64_t *)malloc((size_t)a->len * sizeof(int64_t));
    int64_t n = 0;
    for (int64_t i = 0; i < a->len; i++) {
        int64_t v = a->data[i];
        if (((bs->data[v >> 5] >> (v & 31)) & 1LL) != 0) {
            buf[n++] = v;
        }
    }
    if (n == 0) {
        free(buf);
        return container_empty();
    }
    Container out;
    out.kind = KIND_ARRAY;
    out.card = n;
    out.len = n;
    out.data = buf;
    return out;
}

static Container and_arr_run(const Container *a, const Container *r) {
    int64_t *buf = (int64_t *)malloc((size_t)a->len * sizeof(int64_t));
    int64_t i = 0, j = 0, n = 0;
    while (i < a->len && j < r->len) {
        int64_t v = a->data[i];
        int64_t st = r->data[j];
        int64_t en = st + r->data[j + 1];
        if (v < st) {
            i++;
        } else if (v > en) {
            j += 2;
        } else {
            buf[n++] = v;
            i++;
        }
    }
    if (n == 0) {
        free(buf);
        return container_empty();
    }
    Container out;
    out.kind = KIND_ARRAY;
    out.card = n;
    out.len = n;
    out.data = buf;
    return out;
}

static Container and_bs_bs(const Container *a, const Container *b) {
    int64_t *words = (int64_t *)malloc((size_t)BITSET_WORDS * sizeof(int64_t));
    int64_t card = 0;
    for (int64_t w = 0; w < BITSET_WORDS; w++) {
        int64_t v = a->data[w] & b->data[w];
        words[w] = v;
        card += popcount32(v);
    }
    return bitset_words_canonical(words, card);
}

static Container and_bs_run(const Container *bs, const Container *r) {
    int64_t *words = (int64_t *)calloc((size_t)BITSET_WORDS, sizeof(int64_t));
    int64_t card = 0;
    for (int64_t i = 0; i < r->len; i += 2) {
        int64_t start = r->data[i];
        int64_t end = start + r->data[i + 1];
        int64_t w0 = start >> 5;
        int64_t w1 = end >> 5;
        int64_t b0 = start & 31;
        int64_t b1 = end & 31;
        if (w0 == w1) {
            uint32_t m0 = (uint32_t)((0xFFFFFFFFULL << b0) & U32_MASK);
            uint32_t m1 = (uint32_t)(0xFFFFFFFFULL >> (31 - b1));
            int64_t masked = bs->data[w0] & (int64_t)(m0 & m1);
            int64_t nw = words[w0] | masked;
            card += popcount32(nw) - popcount32(words[w0]);
            words[w0] = nw;
        } else {
            uint32_t m0 = (uint32_t)((0xFFFFFFFFULL << b0) & U32_MASK);
            uint32_t m1 = (uint32_t)(0xFFFFFFFFULL >> (31 - b1));
            int64_t nw0 = words[w0] | (bs->data[w0] & (int64_t)m0);
            card += popcount32(nw0) - popcount32(words[w0]);
            words[w0] = nw0;
            for (int64_t w = w0 + 1; w < w1; w++) {
                words[w] = bs->data[w];
                card += popcount32(words[w]);
            }
            int64_t nw1 = words[w1] | (bs->data[w1] & (int64_t)m1);
            card += popcount32(nw1) - popcount32(words[w1]);
            words[w1] = nw1;
        }
    }
    return bitset_words_canonical(words, card);
}

static Container and_run_run(const Container *a, const Container *b) {
    int64_t cap = a->len + b->len;
    int64_t *runs = (int64_t *)malloc((size_t)cap * sizeof(int64_t));
    int64_t i = 0, j = 0, pos = 0, card = 0;
    while (i < a->len && j < b->len) {
        int64_t sa = a->data[i];
        int64_t ea = sa + a->data[i + 1];
        int64_t sb = b->data[j];
        int64_t eb = sb + b->data[j + 1];
        if (ea < sb) {
            i += 2;
        } else if (eb < sa) {
            j += 2;
        } else {
            int64_t st = sa > sb ? sa : sb;
            int64_t en = ea < eb ? ea : eb;
            runs[pos++] = st;
            runs[pos++] = en - st;
            card += (en - st) + 1;
            if (ea < eb) {
                i += 2;
            } else {
                j += 2;
            }
        }
    }
    if (card == 0) {
        free(runs);
        return container_empty();
    }
    Container tmp;
    tmp.kind = KIND_RUN;
    tmp.card = card;
    tmp.len = pos;
    tmp.data = runs;
    if (card <= ARRAY_MAX_CARD && card <= pos) {
        Container arr = run_to_array(&tmp);
        free(runs);
        return arr;
    }
    return tmp;
}

static Container container_and(const Container *a, const Container *b) {
    if (a->kind == KIND_ARRAY) {
        if (b->kind == KIND_ARRAY) return and_arr_arr(a, b);
        if (b->kind == KIND_BITSET) return and_arr_bs(a, b);
        return and_arr_run(a, b);
    }
    if (a->kind == KIND_BITSET) {
        if (b->kind == KIND_ARRAY) return and_arr_bs(b, a);
        if (b->kind == KIND_BITSET) return and_bs_bs(a, b);
        return and_bs_run(a, b);
    }
    if (b->kind == KIND_ARRAY) return and_arr_run(b, a);
    if (b->kind == KIND_BITSET) return and_bs_run(b, a);
    return and_run_run(a, b);
}

/* ==================== Container OR ==================== */

static Container or_arr_arr(const Container *a, const Container *b) {
    int64_t *buf = (int64_t *)malloc((size_t)(a->len + b->len) * sizeof(int64_t));
    int64_t i = 0, j = 0, n = 0;
    while (i < a->len && j < b->len) {
        int64_t va = a->data[i];
        int64_t vb = b->data[j];
        if (va < vb) {
            buf[n++] = va;
            i++;
        } else if (va > vb) {
            buf[n++] = vb;
            j++;
        } else {
            buf[n++] = va;
            i++;
            j++;
        }
    }
    while (i < a->len) buf[n++] = a->data[i++];
    while (j < b->len) buf[n++] = b->data[j++];
    if (n <= ARRAY_MAX_CARD) {
        Container out;
        out.kind = KIND_ARRAY;
        out.card = n;
        out.len = n;
        out.data = buf;
        return out;
    }
    int64_t *words = (int64_t *)calloc((size_t)BITSET_WORDS, sizeof(int64_t));
    for (int64_t k = 0; k < n; k++) {
        int64_t v = buf[k];
        words[v >> 5] |= (1LL << (v & 31));
    }
    free(buf);
    Container out;
    out.kind = KIND_BITSET;
    out.card = n;
    out.len = BITSET_WORDS;
    out.data = words;
    return out;
}

static Container or_arr_bs(const Container *a, const Container *bs) {
    int64_t *words = (int64_t *)malloc((size_t)BITSET_WORDS * sizeof(int64_t));
    memcpy(words, bs->data, (size_t)BITSET_WORDS * sizeof(int64_t));
    int64_t card = bs->card;
    for (int64_t i = 0; i < a->len; i++) {
        int64_t v = a->data[i];
        int64_t w = v >> 5;
        int64_t mask = 1LL << (v & 31);
        if ((words[w] & mask) == 0) {
            words[w] |= mask;
            card++;
        }
    }
    Container out;
    out.kind = KIND_BITSET;
    out.card = card;
    out.len = BITSET_WORDS;
    out.data = words;
    return out;
}

static Container or_bs_bs(const Container *a, const Container *b) {
    int64_t *words = (int64_t *)malloc((size_t)BITSET_WORDS * sizeof(int64_t));
    int64_t card = 0;
    for (int64_t w = 0; w < BITSET_WORDS; w++) {
        int64_t v = a->data[w] | b->data[w];
        words[w] = v;
        card += popcount32(v);
    }
    Container out;
    out.kind = KIND_BITSET;
    out.card = card;
    out.len = BITSET_WORDS;
    out.data = words;
    return out;
}

static Container or_bs_run(const Container *bs, const Container *r) {
    int64_t *words = (int64_t *)malloc((size_t)BITSET_WORDS * sizeof(int64_t));
    memcpy(words, bs->data, (size_t)BITSET_WORDS * sizeof(int64_t));
    for (int64_t i = 0; i < r->len; i += 2) {
        bitset_set_range(words, r->data[i], r->data[i + 1]);
    }
    int64_t card = 0;
    for (int64_t w = 0; w < BITSET_WORDS; w++) {
        card += popcount32(words[w]);
    }
    Container out;
    out.kind = KIND_BITSET;
    out.card = card;
    out.len = BITSET_WORDS;
    out.data = words;
    return out;
}

static Container or_arr_run(const Container *a, const Container *r) {
    int64_t *words = container_to_bitset_words(r);
    int64_t card = r->card;
    for (int64_t i = 0; i < a->len; i++) {
        int64_t v = a->data[i];
        int64_t w = v >> 5;
        int64_t mask = 1LL << (v & 31);
        if ((words[w] & mask) == 0) {
            words[w] |= mask;
            card++;
        }
    }
    return bitset_words_canonical(words, card);
}

static Container or_run_run(const Container *a, const Container *b) {
    int64_t cap = a->len + b->len;
    int64_t *runs = (int64_t *)malloc((size_t)cap * sizeof(int64_t));
    int64_t i = 0, j = 0, pos = 0;
    while (i < a->len || j < b->len) {
        int64_t st, en;
        if (j >= b->len || (i < a->len && a->data[i] <= b->data[j])) {
            st = a->data[i];
            en = st + a->data[i + 1];
            i += 2;
        } else {
            st = b->data[j];
            en = st + b->data[j + 1];
            j += 2;
        }
        if (pos > 0) {
            int64_t prev_st = runs[pos - 2];
            int64_t prev_en = prev_st + runs[pos - 1];
            if (st <= prev_en + 1) {
                if (en > prev_en) {
                    runs[pos - 1] = en - prev_st;
                }
                continue;
            }
        }
        runs[pos++] = st;
        runs[pos++] = en - st;
    }
    int64_t card = 0;
    for (int64_t k = 0; k < pos; k += 2) {
        card += runs[k + 1] + 1;
    }
    Container tmp;
    tmp.kind = KIND_RUN;
    tmp.card = card;
    tmp.len = pos;
    tmp.data = runs;
    int64_t n_runs = pos / 2;
    if (n_runs > RUN_MAX_RUNS) {
        int64_t *words = container_to_bitset_words(&tmp);
        free(runs);
        return bitset_words_canonical(words, card);
    }
    return tmp;
}

static Container container_or(const Container *a, const Container *b) {
    if (a->kind == KIND_ARRAY) {
        if (b->kind == KIND_ARRAY) return or_arr_arr(a, b);
        if (b->kind == KIND_BITSET) return or_arr_bs(a, b);
        return or_arr_run(a, b);
    }
    if (a->kind == KIND_BITSET) {
        if (b->kind == KIND_ARRAY) return or_arr_bs(b, a);
        if (b->kind == KIND_BITSET) return or_bs_bs(a, b);
        return or_bs_run(a, b);
    }
    if (b->kind == KIND_ARRAY) return or_arr_run(b, a);
    if (b->kind == KIND_BITSET) return or_bs_run(b, a);
    return or_run_run(a, b);
}

/* ==================== Container XOR ==================== */

static Container xor_arr_arr(const Container *a, const Container *b) {
    int64_t *buf = (int64_t *)malloc((size_t)(a->len + b->len) * sizeof(int64_t));
    int64_t i = 0, j = 0, n = 0;
    while (i < a->len && j < b->len) {
        int64_t va = a->data[i];
        int64_t vb = b->data[j];
        if (va < vb) {
            buf[n++] = va;
            i++;
        } else if (va > vb) {
            buf[n++] = vb;
            j++;
        } else {
            i++;
            j++;
        }
    }
    while (i < a->len) buf[n++] = a->data[i++];
    while (j < b->len) buf[n++] = b->data[j++];
    if (n == 0) {
        free(buf);
        return container_empty();
    }
    if (n <= ARRAY_MAX_CARD) {
        Container out;
        out.kind = KIND_ARRAY;
        out.card = n;
        out.len = n;
        out.data = buf;
        return out;
    }
    int64_t *words = (int64_t *)calloc((size_t)BITSET_WORDS, sizeof(int64_t));
    for (int64_t k = 0; k < n; k++) {
        int64_t v = buf[k];
        words[v >> 5] |= (1LL << (v & 31));
    }
    free(buf);
    Container out;
    out.kind = KIND_BITSET;
    out.card = n;
    out.len = BITSET_WORDS;
    out.data = words;
    return out;
}

static Container xor_arr_bs(const Container *a, const Container *bs) {
    int64_t *words = (int64_t *)malloc((size_t)BITSET_WORDS * sizeof(int64_t));
    memcpy(words, bs->data, (size_t)BITSET_WORDS * sizeof(int64_t));
    int64_t card = bs->card;
    for (int64_t i = 0; i < a->len; i++) {
        int64_t v = a->data[i];
        int64_t w = v >> 5;
        int64_t mask = 1LL << (v & 31);
        if ((words[w] & mask) != 0) {
            words[w] ^= mask;
            card--;
        } else {
            words[w] |= mask;
            card++;
        }
    }
    return bitset_words_canonical(words, card);
}

static Container xor_bs_bs(const Container *a, const Container *b) {
    int64_t *words = (int64_t *)malloc((size_t)BITSET_WORDS * sizeof(int64_t));
    int64_t card = 0;
    for (int64_t w = 0; w < BITSET_WORDS; w++) {
        int64_t v = a->data[w] ^ b->data[w];
        words[w] = v;
        card += popcount32(v);
    }
    return bitset_words_canonical(words, card);
}

static Container xor_via_bitset(const Container *a, const Container *b) {
    int64_t *wa = container_to_bitset_words(a);
    int64_t *wb = container_to_bitset_words(b);
    int64_t card = 0;
    for (int64_t w = 0; w < BITSET_WORDS; w++) {
        int64_t v = wa[w] ^ wb[w];
        wa[w] = v;
        card += popcount32(v);
    }
    free(wb);
    return bitset_words_canonical(wa, card);
}

static Container container_xor(const Container *a, const Container *b) {
    if (a->kind == KIND_ARRAY && b->kind == KIND_ARRAY) return xor_arr_arr(a, b);
    if (a->kind == KIND_ARRAY && b->kind == KIND_BITSET) return xor_arr_bs(a, b);
    if (a->kind == KIND_BITSET && b->kind == KIND_ARRAY) return xor_arr_bs(b, a);
    if (a->kind == KIND_BITSET && b->kind == KIND_BITSET) return xor_bs_bs(a, b);
    return xor_via_bitset(a, b);
}

/* ==================== Zero-Alloc Cardinality ==================== */

static int64_t and_card_arr_arr(const Container *a, const Container *b) {
    int64_t i = 0, j = 0, cnt = 0;
    while (i < a->len && j < b->len) {
        int64_t va = a->data[i];
        int64_t vb = b->data[j];
        if (va < vb) {
            i++;
        } else if (va > vb) {
            j++;
        } else {
            cnt++;
            i++;
            j++;
        }
    }
    return cnt;
}

static int64_t and_card_arr_bs(const Container *a, const Container *bs) {
    int64_t cnt = 0;
    for (int64_t i = 0; i < a->len; i++) {
        int64_t v = a->data[i];
        cnt += (bs->data[v >> 5] >> (v & 31)) & 1LL;
    }
    return cnt;
}

static int64_t and_card_arr_run(const Container *a, const Container *r) {
    int64_t i = 0, j = 0, cnt = 0;
    while (i < a->len && j < r->len) {
        int64_t v = a->data[i];
        int64_t st = r->data[j];
        int64_t en = st + r->data[j + 1];
        if (v < st) {
            i++;
        } else if (v > en) {
            j += 2;
        } else {
            cnt++;
            i++;
        }
    }
    return cnt;
}

static int64_t and_card_bs_bs(const Container *a, const Container *b) {
    int64_t cnt = 0;
    for (int64_t w = 0; w < BITSET_WORDS; w++) {
        cnt += popcount32(a->data[w] & b->data[w]);
    }
    return cnt;
}

static int64_t and_card_bs_run(const Container *bs, const Container *r) {
    int64_t cnt = 0;
    for (int64_t i = 0; i < r->len; i += 2) {
        cnt += bitset_count_range(bs->data, r->data[i], r->data[i + 1]);
    }
    return cnt;
}

static int64_t and_card_run_run(const Container *a, const Container *b) {
    int64_t i = 0, j = 0, cnt = 0;
    while (i < a->len && j < b->len) {
        int64_t sa = a->data[i];
        int64_t ea = sa + a->data[i + 1];
        int64_t sb = b->data[j];
        int64_t eb = sb + b->data[j + 1];
        if (ea < sb) {
            i += 2;
        } else if (eb < sa) {
            j += 2;
        } else {
            int64_t st = sa > sb ? sa : sb;
            int64_t en = ea < eb ? ea : eb;
            cnt += (en - st) + 1;
            if (ea < eb) {
                i += 2;
            } else {
                j += 2;
            }
        }
    }
    return cnt;
}

static int64_t container_and_card(const Container *a, const Container *b) {
    if (a->kind == KIND_ARRAY) {
        if (b->kind == KIND_ARRAY) return and_card_arr_arr(a, b);
        if (b->kind == KIND_BITSET) return and_card_arr_bs(a, b);
        return and_card_arr_run(a, b);
    }
    if (a->kind == KIND_BITSET) {
        if (b->kind == KIND_ARRAY) return and_card_arr_bs(b, a);
        if (b->kind == KIND_BITSET) return and_card_bs_bs(a, b);
        return and_card_bs_run(a, b);
    }
    if (b->kind == KIND_ARRAY) return and_card_arr_run(b, a);
    if (b->kind == KIND_BITSET) return and_card_bs_run(b, a);
    return and_card_run_run(a, b);
}

/* ==================== Bitmap-Level Operations ==================== */

static RoaringBitmap bitmap_and(const RoaringBitmap *a, const RoaringBitmap *b) {
    int64_t cap = a->n < b->n ? a->n : b->n;
    int64_t *keys = (int64_t *)malloc((size_t)(cap > 0 ? cap : 1) * sizeof(int64_t));
    Container *ct = (Container *)malloc((size_t)(cap > 0 ? cap : 1) * sizeof(Container));
    int64_t i = 0, j = 0, n = 0;
    while (i < a->n && j < b->n) {
        if (a->keys[i] < b->keys[j]) {
            i++;
        } else if (a->keys[i] > b->keys[j]) {
            j++;
        } else {
            Container c = container_and(&a->containers[i], &b->containers[j]);
            if (c.kind != KIND_EMPTY && c.card > 0) {
                keys[n] = a->keys[i];
                ct[n] = c;
                n++;
            }
            i++;
            j++;
        }
    }
    RoaringBitmap out = {n, keys, ct};
    return out;
}

static RoaringBitmap bitmap_or(const RoaringBitmap *a, const RoaringBitmap *b) {
    int64_t cap = a->n + b->n;
    int64_t *keys = (int64_t *)malloc((size_t)(cap > 0 ? cap : 1) * sizeof(int64_t));
    Container *ct = (Container *)malloc((size_t)(cap > 0 ? cap : 1) * sizeof(Container));
    int64_t i = 0, j = 0, n = 0;
    while (i < a->n && j < b->n) {
        if (a->keys[i] < b->keys[j]) {
            keys[n] = a->keys[i];
            ct[n] = container_clone(&a->containers[i]);
            n++;
            i++;
        } else if (a->keys[i] > b->keys[j]) {
            keys[n] = b->keys[j];
            ct[n] = container_clone(&b->containers[j]);
            n++;
            j++;
        } else {
            keys[n] = a->keys[i];
            ct[n] = container_or(&a->containers[i], &b->containers[j]);
            n++;
            i++;
            j++;
        }
    }
    while (i < a->n) {
        keys[n] = a->keys[i];
        ct[n] = container_clone(&a->containers[i]);
        n++;
        i++;
    }
    while (j < b->n) {
        keys[n] = b->keys[j];
        ct[n] = container_clone(&b->containers[j]);
        n++;
        j++;
    }
    RoaringBitmap out = {n, keys, ct};
    return out;
}

static RoaringBitmap bitmap_xor(const RoaringBitmap *a, const RoaringBitmap *b) {
    int64_t cap = a->n + b->n;
    int64_t *keys = (int64_t *)malloc((size_t)(cap > 0 ? cap : 1) * sizeof(int64_t));
    Container *ct = (Container *)malloc((size_t)(cap > 0 ? cap : 1) * sizeof(Container));
    int64_t i = 0, j = 0, n = 0;
    while (i < a->n && j < b->n) {
        if (a->keys[i] < b->keys[j]) {
            keys[n] = a->keys[i];
            ct[n] = container_clone(&a->containers[i]);
            n++;
            i++;
        } else if (a->keys[i] > b->keys[j]) {
            keys[n] = b->keys[j];
            ct[n] = container_clone(&b->containers[j]);
            n++;
            j++;
        } else {
            Container c = container_xor(&a->containers[i], &b->containers[j]);
            if (c.kind != KIND_EMPTY && c.card > 0) {
                keys[n] = a->keys[i];
                ct[n] = c;
                n++;
            }
            i++;
            j++;
        }
    }
    while (i < a->n) {
        keys[n] = a->keys[i];
        ct[n] = container_clone(&a->containers[i]);
        n++;
        i++;
    }
    while (j < b->n) {
        keys[n] = b->keys[j];
        ct[n] = container_clone(&b->containers[j]);
        n++;
        j++;
    }
    RoaringBitmap out = {n, keys, ct};
    return out;
}

static RoaringBitmap bitmap_run_optimize(const RoaringBitmap *b) {
    int64_t *keys = (int64_t *)malloc((size_t)(b->n > 0 ? b->n : 1) * sizeof(int64_t));
    Container *ct = (Container *)malloc((size_t)(b->n > 0 ? b->n : 1) * sizeof(Container));
    for (int64_t i = 0; i < b->n; i++) {
        keys[i] = b->keys[i];
        ct[i] = container_run_optimize(&b->containers[i]);
    }
    RoaringBitmap out = {b->n, keys, ct};
    return out;
}

static int64_t bitmap_and_card(const RoaringBitmap *a, const RoaringBitmap *b) {
    int64_t i = 0, j = 0, cnt = 0;
    while (i < a->n && j < b->n) {
        if (a->keys[i] < b->keys[j]) {
            i++;
        } else if (a->keys[i] > b->keys[j]) {
            j++;
        } else {
            cnt += container_and_card(&a->containers[i], &b->containers[j]);
            i++;
            j++;
        }
    }
    return cnt;
}

/* ==================== Deterministic Corpus Generation ==================== */

static RoaringBitmap generate_bitmap(int64_t bm_idx) {
    int64_t seed = (135792468LL + bm_idx * 97531LL) & LCG_MASK;
    int64_t *keys = (int64_t *)malloc((size_t)NUM_CHUNKS * sizeof(int64_t));
    Container *ct = (Container *)malloc((size_t)NUM_CHUNKS * sizeof(Container));
    int64_t n = 0;

    for (int64_t ch = 0; ch < NUM_CHUNKS; ch++) {
        seed = lcg_next(seed);
        int64_t mode = (ch + bm_idx * 3 + (seed >> 16)) & 7LL;
        if (mode == 0) {
            continue; /* empty chunk */
        }
        int64_t *words = (int64_t *)calloc((size_t)BITSET_WORDS, sizeof(int64_t));
        int64_t card = 0;
        if (mode == 1 || mode == 2 || mode == 3) {
            /* Sparse chunk -> Array container */
            seed = lcg_next(seed);
            int64_t target = 180 + ((seed >> 8) % 1400);
            for (int64_t k = 0; k < target; k++) {
                seed = lcg_next(seed);
                int64_t v = (seed >> 7) & 65535LL;
                int64_t w = v >> 5;
                int64_t mask = 1LL << (v & 31);
                if ((words[w] & mask) == 0) {
                    words[w] |= mask;
                    card++;
                }
            }
        } else if (mode == 4 || mode == 5) {
            /* Dense scattered chunk -> Bitset container */
            seed = lcg_next(seed);
            int64_t density = 2 + ((seed >> 10) % 5); /* 1/density bits set */
            for (int64_t w = 0; w < BITSET_WORDS; w++) {
                seed = lcg_next(seed);
                uint32_t acc = (uint32_t)(((uint64_t)seed * 2654435761ULL) & U32_MASK);
                if (density >= 3) {
                    seed = lcg_next(seed);
                    acc &= (uint32_t)(((uint64_t)seed * 2246822519ULL) & U32_MASK);
                }
                if (density >= 5) {
                    seed = lcg_next(seed);
                    acc |= (uint32_t)(((uint64_t)seed * 3266489917ULL) & U32_MASK);
                }
                words[w] = (int64_t)acc;
                card += popcount32((int64_t)acc);
            }
        } else {
            /* Contiguous intervals -> Run container */
            seed = lcg_next(seed);
            int64_t n_intervals = 8 + ((seed >> 11) % 36);
            for (int64_t r = 0; r < n_intervals; r++) {
                seed = lcg_next(seed);
                int64_t st = (seed >> 8) & 61439LL;
                seed = lcg_next(seed);
                int64_t ln = 64 + ((seed >> 9) % 1600);
                if (st + ln > 65535) {
                    ln = 65535 - st;
                }
                bitset_set_range(words, st, ln);
            }
            for (int64_t w = 0; w < BITSET_WORDS; w++) {
                card += popcount32(words[w]);
            }
        }

        if (card > 0) {
            Container raw = bitset_words_canonical(words, card);
            Container opt = container_run_optimize(&raw);
            container_free(&raw);
            keys[n] = ch;
            ct[n] = opt;
            n++;
        } else {
            free(words);
        }
    }

    RoaringBitmap bm = {n, keys, ct};
    return bm;
}

static Hash64 fold_bitmap_digest(Hash64 h, const RoaringBitmap *b, int64_t *n_arr, int64_t *n_bs, int64_t *n_run) {
    h = fnv64_i64(h, b->n);
    for (int64_t i = 0; i < b->n; i++) {
        const Container *c = &b->containers[i];
        h = fnv64_i64(fnv64_i64(fnv64_i64(h, b->keys[i]), c->kind), c->card);
        if (c->kind == KIND_ARRAY) {
            (*n_arr)++;
            if (c->len > 0) {
                h = fnv64_i64(h, c->data[0]);
                h = fnv64_i64(h, c->data[c->len - 1]);
            }
        } else if (c->kind == KIND_BITSET) {
            (*n_bs)++;
            h = fnv64_i64(h, c->data[0]);
            h = fnv64_i64(h, c->data[1023]);
            h = fnv64_i64(h, c->data[2047]);
        } else if (c->kind == KIND_RUN) {
            (*n_run)++;
            if (c->len >= 2) {
                h = fnv64_i64(h, c->data[0]);
                h = fnv64_i64(h, c->data[c->len - 2] + c->data[c->len - 1]);
            }
        }
    }
    return h;
}

static int64_t parse_scale(int argc, char **argv) {
    if (argc < 2) return 1;
    int64_t v = strtoll(argv[1], NULL, 10);
    return v >= 1 ? v : 1;
}

int main(int argc, char **argv) {
    int64_t scale = parse_scale(argc, argv);
    int64_t total_queries = QUERIES_PER_SCALE * scale;

    RoaringBitmap corpus[NUM_BITMAPS];
    int64_t corpus_cards[NUM_BITMAPS];
    int64_t c_arr = 0, c_bs = 0, c_run = 0;
    Hash64 h = fnv64_init();

    for (int64_t i = 0; i < NUM_BITMAPS; i++) {
        corpus[i] = generate_bitmap(i);
        corpus_cards[i] = bitmap_card(&corpus[i]);
        h = fold_bitmap_digest(h, &corpus[i], &c_arr, &c_bs, &c_run);
    }

    int64_t and_card_sum = 0;
    int64_t or_card_sum = 0;
    int64_t xor_card_sum = 0;
    int64_t cmp_card_sum = 0;
    int64_t res_arr = 0, res_bs = 0, res_run = 0;
    int64_t ident_ok = 0;

    for (int64_t q = 0; q < total_queries; q++) {
        int64_t ia = (q * 7 + 3) % NUM_BITMAPS;
        int64_t ib = (q * 11 + 5) % NUM_BITMAPS;
        if (ib == ia) ib = (ib + 1) % NUM_BITMAPS;
        int64_t ic = (q * 13 + 9) % NUM_BITMAPS;
        if (ic == ia || ic == ib) ic = (ib + 2) % NUM_BITMAPS;

        int64_t op = q & 3LL;
        if (op == 0) {
            RoaringBitmap res = bitmap_and(&corpus[ia], &corpus[ib]);
            int64_t rc = bitmap_card(&res);
            int64_t zc = bitmap_and_card(&corpus[ia], &corpus[ib]);
            if (rc == zc) ident_ok++;
            and_card_sum += rc;
            h = fold_bitmap_digest(h, &res, &res_arr, &res_bs, &res_run);
            bitmap_free(&res);
        } else if (op == 1) {
            RoaringBitmap res = bitmap_or(&corpus[ia], &corpus[ib]);
            int64_t rc = bitmap_card(&res);
            int64_t zc = corpus_cards[ia] + corpus_cards[ib] - bitmap_and_card(&corpus[ia], &corpus[ib]);
            if (rc == zc) ident_ok++;
            or_card_sum += rc;
            h = fold_bitmap_digest(h, &res, &res_arr, &res_bs, &res_run);
            bitmap_free(&res);
        } else if (op == 2) {
            RoaringBitmap res = bitmap_xor(&corpus[ia], &corpus[ib]);
            int64_t rc = bitmap_card(&res);
            int64_t zc = corpus_cards[ia] + corpus_cards[ib] - 2 * bitmap_and_card(&corpus[ia], &corpus[ib]);
            if (rc == zc) ident_ok++;
            xor_card_sum += rc;
            h = fold_bitmap_digest(h, &res, &res_arr, &res_bs, &res_run);
            bitmap_free(&res);
        } else {
            RoaringBitmap tmp = ((q >> 2) & 1LL) == 0 ? bitmap_or(&corpus[ia], &corpus[ib])
                                                      : bitmap_xor(&corpus[ia], &corpus[ib]);
            RoaringBitmap raw = bitmap_and(&tmp, &corpus[ic]);
            RoaringBitmap opt = bitmap_run_optimize(&raw);
            int64_t rc = bitmap_card(&opt);
            int64_t zc = bitmap_and_card(&tmp, &corpus[ic]);
            if (rc == zc && rc == bitmap_card(&raw)) ident_ok++;
            cmp_card_sum += rc;
            h = fold_bitmap_digest(h, &opt, &res_arr, &res_bs, &res_run);
            bitmap_free(&opt);
            bitmap_free(&raw);
            bitmap_free(&tmp);
        }
    }

    for (int64_t i = 0; i < NUM_BITMAPS; i++) {
        bitmap_free(&corpus[i]);
    }

    h = fnv64_i64(fnv64_i64(fnv64_i64(h, and_card_sum), or_card_sum), xor_card_sum);
    h = fnv64_i64(fnv64_i64(fnv64_i64(h, cmp_card_sum), ident_ok), res_arr + res_bs + res_run);

    int64_t ok = (ident_ok == total_queries && c_arr > 0 && c_bs > 0 && c_run > 0 &&
                  res_arr > 0 && res_bs > 0 && res_run > 0)
                     ? 1
                     : 0;

    printf(
        "db_roaring_bitmap_and_or scale=%" PRId64 " queries=%" PRId64
        " corpus_containers=%" PRId64 "/%" PRId64 "/%" PRId64
        " res_containers=%" PRId64 "/%" PRId64 "/%" PRId64
        " and_card=%" PRId64 " or_card=%" PRId64 " xor_card=%" PRId64
        " cmp_card=%" PRId64 " ident=%" PRId64 "/%" PRId64
        " ok=%" PRId64 " fnv64=%08" PRIx32 "%08" PRIx32 "\n",
        scale,
        total_queries,
        c_arr,
        c_bs,
        c_run,
        res_arr,
        res_bs,
        res_run,
        and_card_sum,
        or_card_sum,
        xor_card_sum,
        cmp_card_sum,
        ident_ok,
        total_queries,
        ok,
        h.hi,
        h.lo
    );

    return ok ? 0 : 1;
}
