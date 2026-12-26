/*
 * Deterministic Roaring Bitmap Compressed Container Engine Benchmark
 * (Array / Bitset / Run containers; bulk Union, Intersect, AndNot, Run-Optimize,
 * and Zero-Alloc Cardinality Algebra).
 *
 * Bit-exact C99 counterpart to db_roaring_bitmap_simd_ops.zed.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    CT_EMPTY = 0,
    CT_ARRAY = 1,
    CT_BITSET = 2,
    CT_RUN = 3
};

#define CHUNK_BITS 65536
#define BITSET_WORDS 2048
#define ARRAY_MAX_CARD 4096
#define RUN_MAX_RUNS 2048
#define NUM_CHUNKS 48
#define NUM_BITMAPS 12
#define ROUNDS_PER_SCALE 36
#define M31 0x7fffffffULL
#define M32 0xffffffffULL

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

typedef struct {
    int32_t kind;
    int32_t card;
    int32_t len;
    uint32_t *data;
} Container;

typedef struct {
    int32_t count;
    int32_t *keys;
    Container *containers;
} RoaringBitmap;

typedef struct {
    int64_t total_card;
    int64_t n_arr;
    int64_t n_bs;
    int64_t n_run;
    int64_t ops_card;
    Hash64 digest;
} QueryStats;

static inline Hash64 hash64_init(void) {
    Hash64 h;
    h.hi = 3421674724U;
    h.lo = 2216829733U;
    return h;
}

static inline Hash64 fnv64_i64(Hash64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    uint64_t hi = (uint64_t)h.hi;
    uint64_t lo = (uint64_t)h.lo;
    for (int k = 0; k < 8; ++k) {
        uint64_t x = lo ^ ((uv >> (k * 8)) & 255ULL);
        uint64_t p = x * 435ULL;
        uint64_t nhi = (hi * 435ULL + (p >> 32) + (x & 16777215ULL) * 256ULL) & M32;
        hi = nhi;
        lo = p & M32;
    }
    Hash64 out;
    out.hi = (uint32_t)hi;
    out.lo = (uint32_t)lo;
    return out;
}

static inline int64_t mix31(int64_t x) {
    uint64_t ux = (uint64_t)x;
    uint64_t a = ((ux ^ (ux >> 7)) * 668265263ULL) & M31;
    uint64_t b = ((a ^ (a >> 13)) * 374761393ULL) & M31;
    return (int64_t)(b ^ (b >> 16));
}

static inline int32_t popcount32(uint32_t x) {
    x = x - ((x >> 1) & 0x55555555U);
    x = (x & 0x33333333U) + ((x >> 2) & 0x33333333U);
    x = (x + (x >> 4)) & 0x0f0f0f0fU;
    x = x + (x >> 8);
    x = x + (x >> 16);
    return (int32_t)(x & 63U);
}

static inline int32_t ctz32(uint32_t x) {
    if (x == 0U) {
        return 32;
    }
    int32_t n = 0;
    if ((x & 0x0000ffffU) == 0U) { n += 16; x >>= 16; }
    if ((x & 0x000000ffU) == 0U) { n += 8;  x >>= 8;  }
    if ((x & 0x0000000fU) == 0U) { n += 4;  x >>= 4;  }
    if ((x & 0x00000003U) == 0U) { n += 2;  x >>= 2;  }
    if ((x & 0x00000001U) == 0U) { n += 1; }
    return n;
}

static inline uint32_t word_range_mask(int32_t lo_bit, int32_t hi_bit) {
    int32_t width = hi_bit - lo_bit + 1;
    if (width >= 32) {
        return 0xffffffffU;
    }
    return ((1U << width) - 1U) << lo_bit;
}

static Container ct_empty(void) {
    Container c;
    c.kind = CT_EMPTY;
    c.card = 0;
    c.len = 0;
    c.data = NULL;
    return c;
}

static void ct_free(Container *c) {
    free(c->data);
    c->data = NULL;
    c->kind = CT_EMPTY;
    c->card = 0;
    c->len = 0;
}

static Container ct_clone(const Container *src) {
    Container c;
    c.kind = src->kind;
    c.card = src->card;
    c.len = src->len;
    if (src->len > 0 && src->data != NULL) {
        c.data = (uint32_t *)malloc((size_t)src->len * sizeof(uint32_t));
        memcpy(c.data, src->data, (size_t)src->len * sizeof(uint32_t));
    } else {
        c.data = NULL;
    }
    return c;
}

static void rb_free(RoaringBitmap *rb) {
    if (rb->containers != NULL) {
        for (int32_t i = 0; i < rb->count; ++i) {
            ct_free(&rb->containers[i]);
        }
        free(rb->containers);
    }
    free(rb->keys);
    rb->count = 0;
    rb->keys = NULL;
    rb->containers = NULL;
}

static void bitset_set_range(uint32_t *words, int32_t start, int32_t end) {
    int32_t w0 = start >> 5;
    int32_t w1 = end >> 5;
    int32_t b0 = start & 31;
    int32_t b1 = end & 31;
    if (w0 == w1) {
        words[w0] |= word_range_mask(b0, b1);
    } else {
        words[w0] |= word_range_mask(b0, 31);
        for (int32_t w = w0 + 1; w < w1; ++w) {
            words[w] = 0xffffffffU;
        }
        words[w1] |= word_range_mask(0, b1);
    }
}

static void bitset_clear_range(uint32_t *words, int32_t start, int32_t end) {
    int32_t w0 = start >> 5;
    int32_t w1 = end >> 5;
    int32_t b0 = start & 31;
    int32_t b1 = end & 31;
    if (w0 == w1) {
        words[w0] &= ~word_range_mask(b0, b1);
    } else {
        words[w0] &= ~word_range_mask(b0, 31);
        for (int32_t w = w0 + 1; w < w1; ++w) {
            words[w] = 0U;
        }
        words[w1] &= ~word_range_mask(0, b1);
    }
}

static int32_t bitset_count(const uint32_t *words) {
    int32_t total = 0;
    for (int32_t w = 0; w < BITSET_WORDS; ++w) {
        total += popcount32(words[w]);
    }
    return total;
}

static Container ct_to_bitset(const Container *src) {
    if (src->kind == CT_BITSET) {
        return ct_clone(src);
    }
    uint32_t *words = (uint32_t *)calloc(BITSET_WORDS, sizeof(uint32_t));
    if (src->kind == CT_ARRAY) {
        for (int32_t i = 0; i < src->len; ++i) {
            uint32_t v = src->data[i];
            words[v >> 5] |= (1U << (v & 31U));
        }
    } else if (src->kind == CT_RUN) {
        for (int32_t i = 0; i < src->len; i += 2) {
            int32_t st = (int32_t)src->data[i];
            int32_t en = st + (int32_t)src->data[i + 1];
            bitset_set_range(words, st, en);
        }
    }
    Container c;
    c.kind = CT_BITSET;
    c.card = src->card;
    c.len = BITSET_WORDS;
    c.data = words;
    return c;
}

static Container ct_bitset_finish(uint32_t *words, int32_t card) {
    if (card == 0) {
        free(words);
        return ct_empty();
    }
    if (card <= ARRAY_MAX_CARD) {
        uint32_t *arr = (uint32_t *)malloc((size_t)card * sizeof(uint32_t));
        int32_t idx = 0;
        for (int32_t w = 0; w < BITSET_WORDS; ++w) {
            uint32_t m = words[w];
            uint32_t base = (uint32_t)(w << 5);
            while (m != 0U) {
                int32_t tz = ctz32(m);
                arr[idx++] = base + (uint32_t)tz;
                m &= (m - 1U);
            }
        }
        free(words);
        Container c;
        c.kind = CT_ARRAY;
        c.card = card;
        c.len = card;
        c.data = arr;
        return c;
    }
    Container c;
    c.kind = CT_BITSET;
    c.card = card;
    c.len = BITSET_WORDS;
    c.data = words;
    return c;
}

static Container ct_runs_finish(uint32_t *runs, int32_t rlen, int32_t card) {
    if (card == 0 || rlen == 0) {
        free(runs);
        return ct_empty();
    }
    int32_t nruns = rlen >> 1;
    if (nruns <= RUN_MAX_RUNS && rlen < card && rlen < ARRAY_MAX_CARD) {
        Container c;
        c.kind = CT_RUN;
        c.card = card;
        c.len = rlen;
        c.data = runs;
        return c;
    }
    if (card <= ARRAY_MAX_CARD) {
        uint32_t *arr = (uint32_t *)malloc((size_t)card * sizeof(uint32_t));
        int32_t idx = 0;
        for (int32_t i = 0; i < rlen; i += 2) {
            uint32_t st = runs[i];
            uint32_t en = st + runs[i + 1];
            for (uint32_t v = st; v <= en; ++v) {
                arr[idx++] = v;
            }
        }
        free(runs);
        Container c;
        c.kind = CT_ARRAY;
        c.card = card;
        c.len = card;
        c.data = arr;
        return c;
    }
    uint32_t *words = (uint32_t *)calloc(BITSET_WORDS, sizeof(uint32_t));
    for (int32_t i = 0; i < rlen; i += 2) {
        int32_t st = (int32_t)runs[i];
        int32_t en = st + (int32_t)runs[i + 1];
        bitset_set_range(words, st, en);
    }
    free(runs);
    Container c;
    c.kind = CT_BITSET;
    c.card = card;
    c.len = BITSET_WORDS;
    c.data = words;
    return c;
}

static Container ct_run_optimize(const Container *src) {
    if (src->kind == CT_EMPTY) {
        return ct_empty();
    }
    if (src->kind == CT_RUN) {
        uint32_t *copy = (uint32_t *)malloc((size_t)src->len * sizeof(uint32_t));
        memcpy(copy, src->data, (size_t)src->len * sizeof(uint32_t));
        return ct_runs_finish(copy, src->len, src->card);
    }
    if (src->kind == CT_ARRAY) {
        int32_t nruns = 1;
        for (int32_t i = 1; i < src->len; ++i) {
            if (src->data[i] != src->data[i - 1] + 1U) {
                nruns += 1;
            }
        }
        if (nruns > RUN_MAX_RUNS || 2 * nruns >= src->card) {
            return ct_clone(src);
        }
        uint32_t *runs = (uint32_t *)malloc((size_t)(2 * nruns) * sizeof(uint32_t));
        int32_t out = 0;
        uint32_t st = src->data[0];
        uint32_t prev = st;
        for (int32_t i = 1; i < src->len; ++i) {
            uint32_t cur = src->data[i];
            if (cur == prev + 1U) {
                prev = cur;
            } else {
                runs[out++] = st;
                runs[out++] = prev - st;
                st = cur;
                prev = cur;
            }
        }
        runs[out++] = st;
        runs[out++] = prev - st;
        Container c;
        c.kind = CT_RUN;
        c.card = src->card;
        c.len = out;
        c.data = runs;
        return c;
    }
    /* Bitset -> Run if strictly smaller (2 * nruns < 4096) */
    int32_t nruns = 0;
    uint32_t prev_msb = 0U;
    for (int32_t w = 0; w < BITSET_WORDS; ++w) {
        uint32_t cur = src->data[w];
        uint32_t starts = cur & ~((cur << 1) | prev_msb);
        nruns += popcount32(starts);
        prev_msb = cur >> 31;
    }
    if (nruns == 0) {
        return ct_empty();
    }
    if (nruns >= RUN_MAX_RUNS) {
        return ct_clone(src);
    }
    uint32_t *runs = (uint32_t *)malloc((size_t)(2 * nruns) * sizeof(uint32_t));
    int32_t out = 0;
    int32_t in_run = 0;
    int32_t run_st = 0;
    for (int32_t w = 0; w < BITSET_WORDS; ++w) {
        uint32_t word = src->data[w];
        int32_t base = w << 5;
        if (word == 0U) {
            if (in_run) {
                runs[out++] = (uint32_t)run_st;
                runs[out++] = (uint32_t)((base - 1) - run_st);
                in_run = 0;
            }
        } else if (word == 0xffffffffU) {
            if (!in_run) {
                run_st = base;
                in_run = 1;
            }
        } else {
            for (int32_t b = 0; b < 32; ++b) {
                int32_t bit = (int32_t)((word >> b) & 1U);
                if (bit) {
                    if (!in_run) {
                        run_st = base + b;
                        in_run = 1;
                    }
                } else if (in_run) {
                    runs[out++] = (uint32_t)run_st;
                    runs[out++] = (uint32_t)((base + b - 1) - run_st);
                    in_run = 0;
                }
            }
        }
    }
    if (in_run) {
        runs[out++] = (uint32_t)run_st;
        runs[out++] = (uint32_t)((CHUNK_BITS - 1) - run_st);
    }
    Container c;
    c.kind = CT_RUN;
    c.card = src->card;
    c.len = out;
    c.data = runs;
    return c;
}

/* ---- Container Union (OR) ---- */

static Container ct_or_array_array(const Container *a, const Container *b) {
    int32_t max_n = a->len + b->len;
    uint32_t *buf = (uint32_t *)malloc((size_t)max_n * sizeof(uint32_t));
    int32_t i = 0, j = 0, k = 0;
    while (i < a->len && j < b->len) {
        uint32_t va = a->data[i];
        uint32_t vb = b->data[j];
        if (va < vb) {
            buf[k++] = va;
            ++i;
        } else if (vb < va) {
            buf[k++] = vb;
            ++j;
        } else {
            buf[k++] = va;
            ++i;
            ++j;
        }
    }
    while (i < a->len) { buf[k++] = a->data[i++]; }
    while (j < b->len) { buf[k++] = b->data[j++]; }
    if (k <= ARRAY_MAX_CARD) {
        Container c;
        c.kind = CT_ARRAY;
        c.card = k;
        c.len = k;
        c.data = buf;
        return c;
    }
    uint32_t *words = (uint32_t *)calloc(BITSET_WORDS, sizeof(uint32_t));
    for (int32_t p = 0; p < k; ++p) {
        uint32_t v = buf[p];
        words[v >> 5] |= (1U << (v & 31U));
    }
    free(buf);
    Container c;
    c.kind = CT_BITSET;
    c.card = k;
    c.len = BITSET_WORDS;
    c.data = words;
    return c;
}

static Container ct_or_bitset_bitset(const Container *a, const Container *b) {
    uint32_t *words = (uint32_t *)malloc(BITSET_WORDS * sizeof(uint32_t));
    int32_t card = 0;
    for (int32_t w = 0; w < BITSET_WORDS; ++w) {
        uint32_t v = a->data[w] | b->data[w];
        words[w] = v;
        card += popcount32(v);
    }
    Container c;
    c.kind = CT_BITSET;
    c.card = card;
    c.len = BITSET_WORDS;
    c.data = words;
    return c;
}

static Container ct_or_bitset_array(const Container *bs, const Container *arr) {
    uint32_t *words = (uint32_t *)malloc(BITSET_WORDS * sizeof(uint32_t));
    memcpy(words, bs->data, BITSET_WORDS * sizeof(uint32_t));
    int32_t card = bs->card;
    for (int32_t i = 0; i < arr->len; ++i) {
        uint32_t v = arr->data[i];
        uint32_t mask = 1U << (v & 31U);
        uint32_t w = v >> 5;
        if ((words[w] & mask) == 0U) {
            words[w] |= mask;
            card += 1;
        }
    }
    Container c;
    c.kind = CT_BITSET;
    c.card = card;
    c.len = BITSET_WORDS;
    c.data = words;
    return c;
}

static Container ct_or_bitset_run(const Container *bs, const Container *run) {
    uint32_t *words = (uint32_t *)malloc(BITSET_WORDS * sizeof(uint32_t));
    memcpy(words, bs->data, BITSET_WORDS * sizeof(uint32_t));
    for (int32_t i = 0; i < run->len; i += 2) {
        int32_t st = (int32_t)run->data[i];
        int32_t en = st + (int32_t)run->data[i + 1];
        bitset_set_range(words, st, en);
    }
    Container c;
    c.kind = CT_BITSET;
    c.card = bitset_count(words);
    c.len = BITSET_WORDS;
    c.data = words;
    return c;
}

static Container ct_or_run_run(const Container *a, const Container *b) {
    int32_t max_len = a->len + b->len;
    uint32_t *runs = (uint32_t *)malloc((size_t)max_len * sizeof(uint32_t));
    int32_t i = 0, j = 0, out = 0, card = 0;
    int32_t cur_st = -1, cur_en = -1;
    while (i < a->len || j < b->len) {
        int32_t st, en;
        if (j >= b->len || (i < a->len && a->data[i] <= b->data[j])) {
            st = (int32_t)a->data[i];
            en = st + (int32_t)a->data[i + 1];
            i += 2;
        } else {
            st = (int32_t)b->data[j];
            en = st + (int32_t)b->data[j + 1];
            j += 2;
        }
        if (cur_st < 0) {
            cur_st = st;
            cur_en = en;
        } else if (st <= cur_en + 1) {
            if (en > cur_en) {
                cur_en = en;
            }
        } else {
            runs[out++] = (uint32_t)cur_st;
            runs[out++] = (uint32_t)(cur_en - cur_st);
            card += cur_en - cur_st + 1;
            cur_st = st;
            cur_en = en;
        }
    }
    if (cur_st >= 0) {
        runs[out++] = (uint32_t)cur_st;
        runs[out++] = (uint32_t)(cur_en - cur_st);
        card += cur_en - cur_st + 1;
    }
    return ct_runs_finish(runs, out, card);
}

static Container ct_or_run_array(const Container *run, const Container *arr) {
    int32_t max_len = run->len + 2 * arr->len;
    uint32_t *runs = (uint32_t *)malloc((size_t)max_len * sizeof(uint32_t));
    int32_t i = 0, j = 0, out = 0, card = 0;
    int32_t cur_st = -1, cur_en = -1;
    while (i < run->len || j < arr->len) {
        int32_t st, en;
        if (j >= arr->len || (i < run->len && run->data[i] <= arr->data[j])) {
            st = (int32_t)run->data[i];
            en = st + (int32_t)run->data[i + 1];
            i += 2;
        } else {
            st = (int32_t)arr->data[j];
            en = st;
            j += 1;
        }
        if (cur_st < 0) {
            cur_st = st;
            cur_en = en;
        } else if (st <= cur_en + 1) {
            if (en > cur_en) {
                cur_en = en;
            }
        } else {
            runs[out++] = (uint32_t)cur_st;
            runs[out++] = (uint32_t)(cur_en - cur_st);
            card += cur_en - cur_st + 1;
            cur_st = st;
            cur_en = en;
        }
    }
    if (cur_st >= 0) {
        runs[out++] = (uint32_t)cur_st;
        runs[out++] = (uint32_t)(cur_en - cur_st);
        card += cur_en - cur_st + 1;
    }
    return ct_runs_finish(runs, out, card);
}

static Container ct_or(const Container *a, const Container *b) {
    if (a->kind == CT_EMPTY) { return ct_clone(b); }
    if (b->kind == CT_EMPTY) { return ct_clone(a); }
    if (a->kind == CT_BITSET) {
        if (b->kind == CT_BITSET) { return ct_or_bitset_bitset(a, b); }
        if (b->kind == CT_ARRAY) { return ct_or_bitset_array(a, b); }
        return ct_or_bitset_run(a, b);
    }
    if (a->kind == CT_ARRAY) {
        if (b->kind == CT_BITSET) { return ct_or_bitset_array(b, a); }
        if (b->kind == CT_ARRAY) { return ct_or_array_array(a, b); }
        return ct_or_run_array(b, a);
    }
    if (b->kind == CT_BITSET) { return ct_or_bitset_run(b, a); }
    if (b->kind == CT_ARRAY) { return ct_or_run_array(a, b); }
    return ct_or_run_run(a, b);
}

/* ---- Container Intersection (AND) ---- */

static Container ct_and_array_array(const Container *a, const Container *b) {
    int32_t max_n = a->len < b->len ? a->len : b->len;
    uint32_t *buf = (uint32_t *)malloc((size_t)max_n * sizeof(uint32_t));
    int32_t i = 0, j = 0, k = 0;
    while (i < a->len && j < b->len) {
        uint32_t va = a->data[i];
        uint32_t vb = b->data[j];
        if (va < vb) {
            ++i;
        } else if (vb < va) {
            ++j;
        } else {
            buf[k++] = va;
            ++i;
            ++j;
        }
    }
    if (k == 0) {
        free(buf);
        return ct_empty();
    }
    Container c;
    c.kind = CT_ARRAY;
    c.card = k;
    c.len = k;
    c.data = buf;
    return c;
}

static Container ct_and_bitset_bitset(const Container *a, const Container *b) {
    uint32_t *words = (uint32_t *)malloc(BITSET_WORDS * sizeof(uint32_t));
    int32_t card = 0;
    for (int32_t w = 0; w < BITSET_WORDS; ++w) {
        uint32_t v = a->data[w] & b->data[w];
        words[w] = v;
        card += popcount32(v);
    }
    return ct_bitset_finish(words, card);
}

static Container ct_and_bitset_array(const Container *bs, const Container *arr) {
    uint32_t *buf = (uint32_t *)malloc((size_t)arr->len * sizeof(uint32_t));
    int32_t k = 0;
    for (int32_t i = 0; i < arr->len; ++i) {
        uint32_t v = arr->data[i];
        if ((bs->data[v >> 5] & (1U << (v & 31U))) != 0U) {
            buf[k++] = v;
        }
    }
    if (k == 0) {
        free(buf);
        return ct_empty();
    }
    Container c;
    c.kind = CT_ARRAY;
    c.card = k;
    c.len = k;
    c.data = buf;
    return c;
}

static Container ct_and_bitset_run(const Container *bs, const Container *run) {
    uint32_t *words = (uint32_t *)calloc(BITSET_WORDS, sizeof(uint32_t));
    for (int32_t i = 0; i < run->len; i += 2) {
        int32_t st = (int32_t)run->data[i];
        int32_t en = st + (int32_t)run->data[i + 1];
        int32_t w0 = st >> 5;
        int32_t w1 = en >> 5;
        int32_t b0 = st & 31;
        int32_t b1 = en & 31;
        if (w0 == w1) {
            words[w0] |= bs->data[w0] & word_range_mask(b0, b1);
        } else {
            words[w0] |= bs->data[w0] & word_range_mask(b0, 31);
            for (int32_t w = w0 + 1; w < w1; ++w) {
                words[w] = bs->data[w];
            }
            words[w1] |= bs->data[w1] & word_range_mask(0, b1);
        }
    }
    return ct_bitset_finish(words, bitset_count(words));
}

static Container ct_and_run_run(const Container *a, const Container *b) {
    int32_t max_len = a->len + b->len;
    uint32_t *runs = (uint32_t *)malloc((size_t)max_len * sizeof(uint32_t));
    int32_t i = 0, j = 0, out = 0, card = 0;
    while (i < a->len && j < b->len) {
        int32_t a0 = (int32_t)a->data[i];
        int32_t a1 = a0 + (int32_t)a->data[i + 1];
        int32_t b0 = (int32_t)b->data[j];
        int32_t b1 = b0 + (int32_t)b->data[j + 1];
        int32_t lo = a0 > b0 ? a0 : b0;
        int32_t hi = a1 < b1 ? a1 : b1;
        if (lo <= hi) {
            runs[out++] = (uint32_t)lo;
            runs[out++] = (uint32_t)(hi - lo);
            card += hi - lo + 1;
        }
        if (a1 < b1) {
            i += 2;
        } else {
            j += 2;
        }
    }
    return ct_runs_finish(runs, out, card);
}

static Container ct_and_run_array(const Container *run, const Container *arr) {
    uint32_t *buf = (uint32_t *)malloc((size_t)arr->len * sizeof(uint32_t));
    int32_t i = 0, j = 0, k = 0;
    while (i < run->len && j < arr->len) {
        uint32_t st = run->data[i];
        uint32_t en = st + run->data[i + 1];
        uint32_t v = arr->data[j];
        if (v < st) {
            ++j;
        } else if (v > en) {
            i += 2;
        } else {
            buf[k++] = v;
            ++j;
        }
    }
    if (k == 0) {
        free(buf);
        return ct_empty();
    }
    Container c;
    c.kind = CT_ARRAY;
    c.card = k;
    c.len = k;
    c.data = buf;
    return c;
}

static Container ct_and(const Container *a, const Container *b) {
    if (a->kind == CT_EMPTY || b->kind == CT_EMPTY) { return ct_empty(); }
    if (a->kind == CT_BITSET) {
        if (b->kind == CT_BITSET) { return ct_and_bitset_bitset(a, b); }
        if (b->kind == CT_ARRAY) { return ct_and_bitset_array(a, b); }
        return ct_and_bitset_run(a, b);
    }
    if (a->kind == CT_ARRAY) {
        if (b->kind == CT_BITSET) { return ct_and_bitset_array(b, a); }
        if (b->kind == CT_ARRAY) { return ct_and_array_array(a, b); }
        return ct_and_run_array(b, a);
    }
    if (b->kind == CT_BITSET) { return ct_and_bitset_run(b, a); }
    if (b->kind == CT_ARRAY) { return ct_and_run_array(a, b); }
    return ct_and_run_run(a, b);
}

/* ---- Container Difference (ANDNOT: a \ b) ---- */

static Container ct_andnot_bitset_bitset(const Container *a, const Container *b) {
    uint32_t *words = (uint32_t *)malloc(BITSET_WORDS * sizeof(uint32_t));
    int32_t card = 0;
    for (int32_t w = 0; w < BITSET_WORDS; ++w) {
        uint32_t v = a->data[w] & (~b->data[w]);
        words[w] = v;
        card += popcount32(v);
    }
    return ct_bitset_finish(words, card);
}

static Container ct_andnot_bitset_array(const Container *bs, const Container *arr) {
    uint32_t *words = (uint32_t *)malloc(BITSET_WORDS * sizeof(uint32_t));
    memcpy(words, bs->data, BITSET_WORDS * sizeof(uint32_t));
    int32_t card = bs->card;
    for (int32_t i = 0; i < arr->len; ++i) {
        uint32_t v = arr->data[i];
        uint32_t mask = 1U << (v & 31U);
        uint32_t w = v >> 5;
        if ((words[w] & mask) != 0U) {
            words[w] &= ~mask;
            card -= 1;
        }
    }
    return ct_bitset_finish(words, card);
}

static Container ct_andnot_bitset_run(const Container *bs, const Container *run) {
    uint32_t *words = (uint32_t *)malloc(BITSET_WORDS * sizeof(uint32_t));
    memcpy(words, bs->data, BITSET_WORDS * sizeof(uint32_t));
    for (int32_t i = 0; i < run->len; i += 2) {
        int32_t st = (int32_t)run->data[i];
        int32_t en = st + (int32_t)run->data[i + 1];
        bitset_clear_range(words, st, en);
    }
    return ct_bitset_finish(words, bitset_count(words));
}

static Container ct_andnot_array_bitset(const Container *arr, const Container *bs) {
    uint32_t *buf = (uint32_t *)malloc((size_t)arr->len * sizeof(uint32_t));
    int32_t k = 0;
    for (int32_t i = 0; i < arr->len; ++i) {
        uint32_t v = arr->data[i];
        if ((bs->data[v >> 5] & (1U << (v & 31U))) == 0U) {
            buf[k++] = v;
        }
    }
    if (k == 0) {
        free(buf);
        return ct_empty();
    }
    Container c;
    c.kind = CT_ARRAY;
    c.card = k;
    c.len = k;
    c.data = buf;
    return c;
}

static Container ct_andnot_array_array(const Container *a, const Container *b) {
    uint32_t *buf = (uint32_t *)malloc((size_t)a->len * sizeof(uint32_t));
    int32_t i = 0, j = 0, k = 0;
    while (i < a->len && j < b->len) {
        uint32_t va = a->data[i];
        uint32_t vb = b->data[j];
        if (va < vb) {
            buf[k++] = va;
            ++i;
        } else if (vb < va) {
            ++j;
        } else {
            ++i;
            ++j;
        }
    }
    while (i < a->len) { buf[k++] = a->data[i++]; }
    if (k == 0) {
        free(buf);
        return ct_empty();
    }
    Container c;
    c.kind = CT_ARRAY;
    c.card = k;
    c.len = k;
    c.data = buf;
    return c;
}

static Container ct_andnot_array_run(const Container *arr, const Container *run) {
    uint32_t *buf = (uint32_t *)malloc((size_t)arr->len * sizeof(uint32_t));
    int32_t i = 0, j = 0, k = 0;
    while (i < arr->len && j < run->len) {
        uint32_t v = arr->data[i];
        uint32_t st = run->data[j];
        uint32_t en = st + run->data[j + 1];
        if (v < st) {
            buf[k++] = v;
            ++i;
        } else if (v > en) {
            j += 2;
        } else {
            ++i;
        }
    }
    while (i < arr->len) { buf[k++] = arr->data[i++]; }
    if (k == 0) {
        free(buf);
        return ct_empty();
    }
    Container c;
    c.kind = CT_ARRAY;
    c.card = k;
    c.len = k;
    c.data = buf;
    return c;
}

static Container ct_andnot_run_run(const Container *a, const Container *b) {
    int32_t max_len = a->len + b->len + 4;
    uint32_t *runs = (uint32_t *)malloc((size_t)max_len * sizeof(uint32_t));
    int32_t i = 0, j = 0, out = 0, card = 0;
    while (i < a->len) {
        int32_t cur_st = (int32_t)a->data[i];
        int32_t cur_en = cur_st + (int32_t)a->data[i + 1];
        while (j < b->len) {
            int32_t b0 = (int32_t)b->data[j];
            int32_t b1 = b0 + (int32_t)b->data[j + 1];
            if (b1 < cur_st) {
                j += 2;
            } else if (b0 > cur_en) {
                break;
            } else {
                if (b0 > cur_st) {
                    int32_t l_en = b0 - 1;
                    runs[out++] = (uint32_t)cur_st;
                    runs[out++] = (uint32_t)(l_en - cur_st);
                    card += l_en - cur_st + 1;
                }
                if (b1 < cur_en) {
                    cur_st = b1 + 1;
                    j += 2;
                } else {
                    cur_st = cur_en + 1;
                    break;
                }
            }
        }
        if (cur_st <= cur_en) {
            runs[out++] = (uint32_t)cur_st;
            runs[out++] = (uint32_t)(cur_en - cur_st);
            card += cur_en - cur_st + 1;
        }
        i += 2;
    }
    return ct_runs_finish(runs, out, card);
}

static Container ct_andnot_run_array(const Container *run, const Container *arr) {
    int32_t max_len = run->len + 2 * arr->len + 4;
    uint32_t *runs = (uint32_t *)malloc((size_t)max_len * sizeof(uint32_t));
    int32_t i = 0, j = 0, out = 0, card = 0;
    while (i < run->len) {
        int32_t cur_st = (int32_t)run->data[i];
        int32_t cur_en = cur_st + (int32_t)run->data[i + 1];
        while (j < arr->len) {
            int32_t v = (int32_t)arr->data[j];
            if (v < cur_st) {
                ++j;
            } else if (v > cur_en) {
                break;
            } else {
                if (v > cur_st) {
                    int32_t l_en = v - 1;
                    runs[out++] = (uint32_t)cur_st;
                    runs[out++] = (uint32_t)(l_en - cur_st);
                    card += l_en - cur_st + 1;
                }
                cur_st = v + 1;
                ++j;
                if (cur_st > cur_en) {
                    break;
                }
            }
        }
        if (cur_st <= cur_en) {
            runs[out++] = (uint32_t)cur_st;
            runs[out++] = (uint32_t)(cur_en - cur_st);
            card += cur_en - cur_st + 1;
        }
        i += 2;
    }
    return ct_runs_finish(runs, out, card);
}

static Container ct_andnot(const Container *a, const Container *b) {
    if (a->kind == CT_EMPTY) { return ct_empty(); }
    if (b->kind == CT_EMPTY) { return ct_clone(a); }
    if (a->kind == CT_BITSET) {
        if (b->kind == CT_BITSET) { return ct_andnot_bitset_bitset(a, b); }
        if (b->kind == CT_ARRAY) { return ct_andnot_bitset_array(a, b); }
        return ct_andnot_bitset_run(a, b);
    }
    if (a->kind == CT_ARRAY) {
        if (b->kind == CT_BITSET) { return ct_andnot_array_bitset(a, b); }
        if (b->kind == CT_ARRAY) { return ct_andnot_array_array(a, b); }
        return ct_andnot_array_run(a, b);
    }
    if (b->kind == CT_BITSET) {
        Container tmp = ct_to_bitset(a);
        Container res = ct_andnot_bitset_bitset(&tmp, b);
        ct_free(&tmp);
        return res;
    }
    if (b->kind == CT_ARRAY) { return ct_andnot_run_array(a, b); }
    return ct_andnot_run_run(a, b);
}

/* ---- Zero-Allocation Cardinality Intersection ---- */

static int32_t ct_and_card_bitset_bitset(const Container *a, const Container *b) {
    int32_t card = 0;
    for (int32_t w = 0; w < BITSET_WORDS; ++w) {
        card += popcount32(a->data[w] & b->data[w]);
    }
    return card;
}

static int32_t ct_and_card_bitset_array(const Container *bs, const Container *arr) {
    int32_t card = 0;
    for (int32_t i = 0; i < arr->len; ++i) {
        uint32_t v = arr->data[i];
        if ((bs->data[v >> 5] & (1U << (v & 31U))) != 0U) {
            card += 1;
        }
    }
    return card;
}

static int32_t ct_and_card_bitset_run(const Container *bs, const Container *run) {
    int32_t card = 0;
    for (int32_t i = 0; i < run->len; i += 2) {
        int32_t st = (int32_t)run->data[i];
        int32_t en = st + (int32_t)run->data[i + 1];
        int32_t w0 = st >> 5;
        int32_t w1 = en >> 5;
        int32_t b0 = st & 31;
        int32_t b1 = en & 31;
        if (w0 == w1) {
            card += popcount32(bs->data[w0] & word_range_mask(b0, b1));
        } else {
            card += popcount32(bs->data[w0] & word_range_mask(b0, 31));
            for (int32_t w = w0 + 1; w < w1; ++w) {
                card += popcount32(bs->data[w]);
            }
            card += popcount32(bs->data[w1] & word_range_mask(0, b1));
        }
    }
    return card;
}

static int32_t ct_and_card_array_array(const Container *a, const Container *b) {
    int32_t i = 0, j = 0, card = 0;
    while (i < a->len && j < b->len) {
        uint32_t va = a->data[i];
        uint32_t vb = b->data[j];
        if (va < vb) {
            ++i;
        } else if (vb < va) {
            ++j;
        } else {
            card += 1;
            ++i;
            ++j;
        }
    }
    return card;
}

static int32_t ct_and_card_run_run(const Container *a, const Container *b) {
    int32_t i = 0, j = 0, card = 0;
    while (i < a->len && j < b->len) {
        int32_t a0 = (int32_t)a->data[i];
        int32_t a1 = a0 + (int32_t)a->data[i + 1];
        int32_t b0 = (int32_t)b->data[j];
        int32_t b1 = b0 + (int32_t)b->data[j + 1];
        int32_t lo = a0 > b0 ? a0 : b0;
        int32_t hi = a1 < b1 ? a1 : b1;
        if (lo <= hi) {
            card += hi - lo + 1;
        }
        if (a1 < b1) { i += 2; } else { j += 2; }
    }
    return card;
}

static int32_t ct_and_card_run_array(const Container *run, const Container *arr) {
    int32_t i = 0, j = 0, card = 0;
    while (i < run->len && j < arr->len) {
        uint32_t st = run->data[i];
        uint32_t en = st + run->data[i + 1];
        uint32_t v = arr->data[j];
        if (v < st) {
            ++j;
        } else if (v > en) {
            i += 2;
        } else {
            card += 1;
            ++j;
        }
    }
    return card;
}

static int32_t ct_and_card(const Container *a, const Container *b) {
    if (a->kind == CT_EMPTY || b->kind == CT_EMPTY) { return 0; }
    if (a->kind == CT_BITSET) {
        if (b->kind == CT_BITSET) { return ct_and_card_bitset_bitset(a, b); }
        if (b->kind == CT_ARRAY) { return ct_and_card_bitset_array(a, b); }
        return ct_and_card_bitset_run(a, b);
    }
    if (a->kind == CT_ARRAY) {
        if (b->kind == CT_BITSET) { return ct_and_card_bitset_array(b, a); }
        if (b->kind == CT_ARRAY) { return ct_and_card_array_array(a, b); }
        return ct_and_card_run_array(b, a);
    }
    if (b->kind == CT_BITSET) { return ct_and_card_bitset_run(b, a); }
    if (b->kind == CT_ARRAY) { return ct_and_card_run_array(a, b); }
    return ct_and_card_run_run(a, b);
}

/* ---- RoaringBitmap-Level Operations ---- */

static RoaringBitmap rb_union(const RoaringBitmap *a, const RoaringBitmap *b) {
    int32_t cap = a->count + b->count;
    int32_t *keys = cap > 0 ? (int32_t *)malloc((size_t)cap * sizeof(int32_t)) : NULL;
    Container *cs = cap > 0 ? (Container *)malloc((size_t)cap * sizeof(Container)) : NULL;
    int32_t i = 0, j = 0, k = 0;
    while (i < a->count && j < b->count) {
        if (a->keys[i] < b->keys[j]) {
            keys[k] = a->keys[i];
            cs[k] = ct_clone(&a->containers[i]);
            ++k; ++i;
        } else if (b->keys[j] < a->keys[i]) {
            keys[k] = b->keys[j];
            cs[k] = ct_clone(&b->containers[j]);
            ++k; ++j;
        } else {
            Container u = ct_or(&a->containers[i], &b->containers[j]);
            if (u.kind != CT_EMPTY) {
                keys[k] = a->keys[i];
                cs[k] = u;
                ++k;
            }
            ++i; ++j;
        }
    }
    while (i < a->count) {
        keys[k] = a->keys[i];
        cs[k] = ct_clone(&a->containers[i]);
        ++k; ++i;
    }
    while (j < b->count) {
        keys[k] = b->keys[j];
        cs[k] = ct_clone(&b->containers[j]);
        ++k; ++j;
    }
    RoaringBitmap out;
    out.count = k;
    out.keys = keys;
    out.containers = cs;
    return out;
}

static RoaringBitmap rb_intersect(const RoaringBitmap *a, const RoaringBitmap *b) {
    int32_t cap = a->count < b->count ? a->count : b->count;
    int32_t *keys = cap > 0 ? (int32_t *)malloc((size_t)cap * sizeof(int32_t)) : NULL;
    Container *cs = cap > 0 ? (Container *)malloc((size_t)cap * sizeof(Container)) : NULL;
    int32_t i = 0, j = 0, k = 0;
    while (i < a->count && j < b->count) {
        if (a->keys[i] < b->keys[j]) {
            ++i;
        } else if (b->keys[j] < a->keys[i]) {
            ++j;
        } else {
            Container inter = ct_and(&a->containers[i], &b->containers[j]);
            if (inter.kind != CT_EMPTY) {
                keys[k] = a->keys[i];
                cs[k] = inter;
                ++k;
            }
            ++i; ++j;
        }
    }
    RoaringBitmap out;
    out.count = k;
    out.keys = keys;
    out.containers = cs;
    return out;
}

static RoaringBitmap rb_andnot(const RoaringBitmap *a, const RoaringBitmap *b) {
    int32_t cap = a->count;
    int32_t *keys = cap > 0 ? (int32_t *)malloc((size_t)cap * sizeof(int32_t)) : NULL;
    Container *cs = cap > 0 ? (Container *)malloc((size_t)cap * sizeof(Container)) : NULL;
    int32_t i = 0, j = 0, k = 0;
    while (i < a->count && j < b->count) {
        if (a->keys[i] < b->keys[j]) {
            keys[k] = a->keys[i];
            cs[k] = ct_clone(&a->containers[i]);
            ++k; ++i;
        } else if (b->keys[j] < a->keys[i]) {
            ++j;
        } else {
            Container diff = ct_andnot(&a->containers[i], &b->containers[j]);
            if (diff.kind != CT_EMPTY) {
                keys[k] = a->keys[i];
                cs[k] = diff;
                ++k;
            }
            ++i; ++j;
        }
    }
    while (i < a->count) {
        keys[k] = a->keys[i];
        cs[k] = ct_clone(&a->containers[i]);
        ++k; ++i;
    }
    RoaringBitmap out;
    out.count = k;
    out.keys = keys;
    out.containers = cs;
    return out;
}

static RoaringBitmap rb_run_optimize(const RoaringBitmap *a) {
    int32_t *keys = a->count > 0 ? (int32_t *)malloc((size_t)a->count * sizeof(int32_t)) : NULL;
    Container *cs = a->count > 0 ? (Container *)malloc((size_t)a->count * sizeof(Container)) : NULL;
    for (int32_t i = 0; i < a->count; ++i) {
        keys[i] = a->keys[i];
        cs[i] = ct_run_optimize(&a->containers[i]);
    }
    RoaringBitmap out;
    out.count = a->count;
    out.keys = keys;
    out.containers = cs;
    return out;
}

static int64_t rb_card(const RoaringBitmap *a) {
    int64_t total = 0;
    for (int32_t i = 0; i < a->count; ++i) {
        total += a->containers[i].card;
    }
    return total;
}

static int64_t rb_and_card(const RoaringBitmap *a, const RoaringBitmap *b) {
    int32_t i = 0, j = 0;
    int64_t total = 0;
    while (i < a->count && j < b->count) {
        if (a->keys[i] < b->keys[j]) {
            ++i;
        } else if (b->keys[j] < a->keys[i]) {
            ++j;
        } else {
            total += ct_and_card(&a->containers[i], &b->containers[j]);
            ++i; ++j;
        }
    }
    return total;
}

static Hash64 ct_digest(Hash64 h, int32_t key, const Container *c) {
    h = fnv64_i64(h, key);
    h = fnv64_i64(h, c->kind);
    h = fnv64_i64(h, c->card);
    h = fnv64_i64(h, c->len);
    int32_t step = c->len > 64 ? (c->len / 64) : 1;
    for (int32_t i = 0; i < c->len; i += step) {
        h = fnv64_i64(h, (int64_t)c->data[i]);
    }
    if (c->len > 0) {
        h = fnv64_i64(h, (int64_t)c->data[c->len - 1]);
    }
    return h;
}

static void rb_accumulate_stats(QueryStats *st, const RoaringBitmap *rb) {
    for (int32_t i = 0; i < rb->count; ++i) {
        const Container *c = &rb->containers[i];
        st->total_card += c->card;
        if (c->kind == CT_ARRAY) { st->n_arr += 1; }
        else if (c->kind == CT_BITSET) { st->n_bs += 1; }
        else if (c->kind == CT_RUN) { st->n_run += 1; }
        st->digest = ct_digest(st->digest, rb->keys[i], c);
    }
}

/* ---- Deterministic Corpus Generation ---- */

static Container gen_array_container(int32_t seed, int32_t target_n) {
    uint32_t *arr = (uint32_t *)malloc((size_t)target_n * sizeof(uint32_t));
    int32_t pos = (int32_t)(mix31(seed) & 63);
    int32_t k = 0;
    int32_t avg_gap = (CHUNK_BITS - 128) / (target_n + 1);
    if (avg_gap < 2) { avg_gap = 2; }
    for (int32_t i = 0; i < target_n && pos < CHUNK_BITS; ++i) {
        arr[k++] = (uint32_t)pos;
        int32_t h = (int32_t)mix31(seed * 131 + i * 17 + 7);
        int32_t gap = 1 + (h % (avg_gap * 2 - 1));
        pos += gap;
    }
    Container c;
    c.kind = CT_ARRAY;
    c.card = k;
    c.len = k;
    c.data = arr;
    return c;
}

static Container gen_bitset_container(int32_t seed, int32_t density_mode) {
    uint32_t *words = (uint32_t *)malloc(BITSET_WORDS * sizeof(uint32_t));
    int32_t card = 0;
    for (int32_t w = 0; w < BITSET_WORDS; ++w) {
        uint32_t h1 = (uint32_t)mix31(seed * 4099 + w * 29 + 11);
        uint32_t h2 = (uint32_t)mix31(seed * 8191 + w * 53 + 19);
        uint32_t full = (h1 << 1) ^ (h2 >> 3) ^ ((h2 & 1U) << 31);
        uint32_t v;
        if (density_mode == 0) {
            uint32_t h3 = (uint32_t)mix31(seed * 1009 + w * 97 + 3);
            v = full & ((h3 << 2) ^ h2);
        } else if (density_mode == 1) {
            v = full;
        } else {
            uint32_t h3 = (uint32_t)mix31(seed * 2003 + w * 71 + 5);
            v = full | ((h3 << 1) ^ h2);
        }
        words[w] = v;
        card += popcount32(v);
    }
    return ct_bitset_finish(words, card);
}

static Container gen_run_container(int32_t seed, int32_t nruns) {
    uint32_t *runs = (uint32_t *)malloc((size_t)(2 * nruns) * sizeof(uint32_t));
    int32_t pos = (int32_t)(mix31(seed + 5) & 255);
    int32_t stride = (CHUNK_BITS - 512) / (nruns + 1);
    int32_t out = 0, card = 0;
    for (int32_t i = 0; i < nruns && pos < CHUNK_BITS - 4; ++i) {
        int32_t h1 = (int32_t)mix31(seed * 257 + i * 31 + 13);
        int32_t h2 = (int32_t)mix31(seed * 521 + i * 47 + 23);
        int32_t rlen = 8 + (h1 % (stride > 16 ? (stride * 2 / 3) : 16));
        if (pos + rlen >= CHUNK_BITS) {
            rlen = CHUNK_BITS - 1 - pos;
        }
        runs[out++] = (uint32_t)pos;
        runs[out++] = (uint32_t)rlen;
        card += rlen + 1;
        int32_t gap = 2 + (h2 % (stride > 8 ? (stride / 2) : 8));
        pos = pos + rlen + gap;
    }
    return ct_runs_finish(runs, out, card);
}

static RoaringBitmap build_corpus_bitmap(int32_t bi) {
    int32_t *keys = (int32_t *)malloc(NUM_CHUNKS * sizeof(int32_t));
    Container *cs = (Container *)malloc(NUM_CHUNKS * sizeof(Container));
    int32_t k = 0;
    for (int32_t ch = 0; ch < NUM_CHUNKS; ++ch) {
        int32_t sel = (int32_t)mix31(bi * 997 + ch * 37 + 101);
        if ((sel & 7) == 0) {
            continue;
        }
        int32_t seed = bi * 10007 + ch * 131 + 17;
        int32_t mode = (bi + ch) % 6;
        Container c;
        if (mode == 0) {
            c = gen_array_container(seed, 480 + (sel & 511));
        } else if (mode == 1) {
            c = gen_array_container(seed, 1600 + (sel & 1023));
        } else if (mode == 2) {
            c = gen_bitset_container(seed, 0);
        } else if (mode == 3) {
            c = gen_bitset_container(seed, 1);
        } else if (mode == 4) {
            c = gen_bitset_container(seed, 2);
        } else {
            c = gen_run_container(seed, 18 + (sel & 31));
        }
        if (c.kind != CT_EMPTY) {
            keys[k] = ch;
            cs[k] = c;
            ++k;
        }
    }
    RoaringBitmap rb;
    rb.count = k;
    rb.keys = keys;
    rb.containers = cs;
    return rb;
}

static int32_t parse_pos_int(const char *s, int32_t defv) {
    if (s == NULL || s[0] == '\0') {
        return defv;
    }
    int64_t v = 0;
    for (int i = 0; s[i] != '\0'; ++i) {
        if (s[i] < '0' || s[i] > '9' || v > 100000) {
            return defv;
        }
        v = v * 10 + (s[i] - '0');
    }
    return (v > 0 && v <= 1000000) ? (int32_t)v : defv;
}

int main(int argc, char **argv) {
    int32_t scale = argc > 1 ? parse_pos_int(argv[1], 1) : 1;
    int32_t rounds = ROUNDS_PER_SCALE * scale;

    RoaringBitmap corpus[NUM_BITMAPS];
    int64_t corpus_cards[NUM_BITMAPS];
    int64_t init_arr = 0, init_bs = 0, init_run = 0, init_card = 0;
    for (int32_t i = 0; i < NUM_BITMAPS; ++i) {
        corpus[i] = build_corpus_bitmap(i);
        corpus_cards[i] = rb_card(&corpus[i]);
        init_card += corpus_cards[i];
        for (int32_t c = 0; c < corpus[i].count; ++c) {
            if (corpus[i].containers[c].kind == CT_ARRAY) { init_arr += 1; }
            else if (corpus[i].containers[c].kind == CT_BITSET) { init_bs += 1; }
            else if (corpus[i].containers[c].kind == CT_RUN) { init_run += 1; }
        }
    }

    printf("db_roaring_bitmap_simd_ops scale=%d rounds=%d bitmaps=%d chunks=%d"
           " init_card=%lld init_arr=%lld init_bs=%lld init_run=%lld\n",
           scale, rounds, NUM_BITMAPS, NUM_CHUNKS,
           (long long)init_card, (long long)init_arr,
           (long long)init_bs, (long long)init_run);

    QueryStats q0 = {0, 0, 0, 0, 0, hash64_init()};
    QueryStats q1 = {0, 0, 0, 0, 0, hash64_init()};
    QueryStats q2 = {0, 0, 0, 0, 0, hash64_init()};
    QueryStats q3 = {0, 0, 0, 0, 0, hash64_init()};

    for (int32_t r = 0; r < rounds; ++r) {
        int32_t a = r % NUM_BITMAPS;
        int32_t b = (r * 3 + 1) % NUM_BITMAPS;
        int32_t c = (r * 5 + 2) % NUM_BITMAPS;
        int32_t d = (r * 7 + 5) % NUM_BITMAPS;

        /* Q0: Multi-way Union + Run-Optimize */
        RoaringBitmap u1 = rb_union(&corpus[a], &corpus[b]);
        RoaringBitmap u2 = rb_union(&u1, &corpus[c]);
        RoaringBitmap uopt = rb_run_optimize(&u2);
        rb_accumulate_stats(&q0, &uopt);

        /* Q1: Multi-way Intersection (with Bitset -> Array downcast) */
        RoaringBitmap in1 = rb_intersect(&uopt, &corpus[d]);
        RoaringBitmap in2 = rb_intersect(&corpus[a], &corpus[d]);
        rb_accumulate_stats(&q1, &in1);
        rb_accumulate_stats(&q1, &in2);

        /* Q2: Bulk Difference (ANDNOT) */
        RoaringBitmap ucd = rb_union(&corpus[c], &corpus[d]);
        RoaringBitmap dn1 = rb_andnot(&u1, &ucd);
        RoaringBitmap dn2 = rb_andnot(&uopt, &in1);
        rb_accumulate_stats(&q2, &dn1);
        rb_accumulate_stats(&q2, &dn2);

        /* Q3: Zero-Allocation Pairwise Cardinality Matrix */
        for (int32_t i = 0; i < NUM_BITMAPS; ++i) {
            int32_t j = (i + 1 + (r % (NUM_BITMAPS - 1))) % NUM_BITMAPS;
            int64_t ac = rb_and_card(&corpus[i], &corpus[j]);
            int64_t oc = corpus_cards[i] + corpus_cards[j] - ac;
            q3.total_card += ac;
            q3.ops_card += oc;
            q3.digest = fnv64_i64(fnv64_i64(q3.digest, ac), oc);
        }

        rb_free(&u1);
        rb_free(&u2);
        rb_free(&uopt);
        rb_free(&in1);
        rb_free(&in2);
        rb_free(&ucd);
        rb_free(&dn1);
        rb_free(&dn2);
    }

    printf("q0_union_opt card=%lld arr=%lld bs=%lld run=%lld fnv64=%08x%08x\n",
           (long long)q0.total_card, (long long)q0.n_arr, (long long)q0.n_bs,
           (long long)q0.n_run, q0.digest.hi, q0.digest.lo);
    printf("q1_intersect card=%lld arr=%lld bs=%lld run=%lld fnv64=%08x%08x\n",
           (long long)q1.total_card, (long long)q1.n_arr, (long long)q1.n_bs,
           (long long)q1.n_run, q1.digest.hi, q1.digest.lo);
    printf("q2_andnot card=%lld arr=%lld bs=%lld run=%lld fnv64=%08x%08x\n",
           (long long)q2.total_card, (long long)q2.n_arr, (long long)q2.n_bs,
           (long long)q2.n_run, q2.digest.hi, q2.digest.lo);
    printf("q3_card_ops and_card=%lld or_card=%lld fnv64=%08x%08x\n",
           (long long)q3.total_card, (long long)q3.ops_card,
           q3.digest.hi, q3.digest.lo);

    Hash64 grand = hash64_init();
    grand = fnv64_i64(fnv64_i64(grand, q0.digest.hi), q0.digest.lo);
    grand = fnv64_i64(fnv64_i64(grand, q1.digest.hi), q1.digest.lo);
    grand = fnv64_i64(fnv64_i64(grand, q2.digest.hi), q2.digest.lo);
    grand = fnv64_i64(fnv64_i64(grand, q3.digest.hi), q3.digest.lo);
    grand = fnv64_i64(grand, q0.total_card + q1.total_card + q2.total_card + q3.total_card);

    printf("total card=%lld arr=%lld bs=%lld run=%lld or_card=%lld fnv64=%08x%08x\n",
           (long long)(q0.total_card + q1.total_card + q2.total_card + q3.total_card),
           (long long)(q0.n_arr + q1.n_arr + q2.n_arr),
           (long long)(q0.n_bs + q1.n_bs + q2.n_bs),
           (long long)(q0.n_run + q1.n_run + q2.n_run),
           (long long)q3.ops_card,
           grand.hi, grand.lo);

    for (int32_t i = 0; i < NUM_BITMAPS; ++i) {
        rb_free(&corpus[i]);
    }
    return 0;
}
