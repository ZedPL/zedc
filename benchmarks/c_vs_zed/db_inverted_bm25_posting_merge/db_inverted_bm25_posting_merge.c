/* Deterministic Delta-Coded Inverted Index Posting List Merge + BM25 Top-K Benchmark (C99). */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BASE_DOCS = 16384,
    NUM_TERMS = 96,
    BLOCK_SIZE = 64,
    TOP_K = 16,
    NUM_AND_QUERIES = 128,
    NUM_WAND_QUERIES = 128,
    FP_SHIFT = 20,
    FP_ONE = 1048576,
    LN2_Q20 = 726817,
    MAX_QTERMS = 6
};

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

static Hash64 hash64_init(void) {
    Hash64 h = {3421674724u, 2216829733u};
    return h;
}

static Hash64 fnv64_i64(Hash64 h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        uint64_t x = (uint64_t)(h.lo ^ (uint32_t)((u >> (k * 8)) & 255u));
        uint64_t p = x * 435u;
        uint64_t nhi = ((uint64_t)h.hi * 435u + (p >> 32) + ((x & 16777215u) * 256u)) & 4294967295u;
        h.hi = (uint32_t)nhi;
        h.lo = (uint32_t)(p & 4294967295u);
    }
    return h;
}

static int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) & 2147483647LL;
}

static int64_t ln_q20(int64_t num, int64_t den) {
    if (den <= 0 || num <= den) return 0;
    int64_t x = (num * FP_ONE) / den;
    int64_t e = 0;
    while (x >= 2 * FP_ONE) {
        x >>= 1;
        e += 1;
    }
    int64_t y = ((x - FP_ONE) * FP_ONE) / (x + FP_ONE);
    int64_t y2 = (y * y) >> FP_SHIFT;
    int64_t y3 = (y * y2) >> FP_SHIFT;
    int64_t y5 = (y3 * y2) >> FP_SHIFT;
    int64_t y7 = (y5 * y2) >> FP_SHIFT;
    int64_t ln_m = 2 * (y + y3 / 3 + y5 / 5 + y7 / 7);
    return e * LN2_Q20 + ln_m;
}

static int64_t bm25_score(int64_t idf_q20, int64_t tf, int64_t doc_norm) {
    int64_t tf_num = tf * 22LL * 4096LL;
    int64_t tf_den = tf * 10LL * 4096LL + doc_norm;
    int64_t tf_factor = (tf_num * FP_ONE) / tf_den;
    return (idf_q20 * tf_factor) >> FP_SHIFT;
}

typedef struct {
    int64_t num_docs;
    int64_t num_terms;
    int64_t total_postings;
    int64_t *doc_norm;
    int64_t *term_idf;
    int64_t *term_df;
    int64_t *term_max;
    int64_t *term_blk_off;
    int64_t *blk_last_doc;
    int64_t *blk_byte_off;
    int64_t *blk_count;
    int64_t *blk_max_score;
    int64_t num_blocks;
    int64_t blk_cap;
    uint8_t *postings_buf;
    int64_t buf_len;
    int64_t buf_cap;
} Index;

static void buf_push(Index *idx, uint8_t b) {
    if (idx->buf_len >= idx->buf_cap) {
        int64_t ncap = idx->buf_cap == 0 ? 4096 : idx->buf_cap * 2;
        uint8_t *nb = (uint8_t *)realloc(idx->postings_buf, (size_t)ncap);
        if (!nb) exit(1);
        idx->postings_buf = nb;
        idx->buf_cap = ncap;
    }
    idx->postings_buf[idx->buf_len++] = b;
}

static void write_uvarint(Index *idx, int64_t v) {
    int64_t x = v;
    for (;;) {
        uint8_t lo = (uint8_t)(x & 127LL);
        x >>= 7;
        if (x > 0) {
            buf_push(idx, (uint8_t)(lo | 128u));
        } else {
            buf_push(idx, lo);
            break;
        }
    }
}

static void blk_push(Index *idx, int64_t last_doc, int64_t byte_off, int64_t cnt, int64_t max_sc) {
    if (idx->num_blocks >= idx->blk_cap) {
        int64_t ncap = idx->blk_cap == 0 ? 1024 : idx->blk_cap * 2;
        idx->blk_last_doc = (int64_t *)realloc(idx->blk_last_doc, (size_t)ncap * sizeof(int64_t));
        idx->blk_byte_off = (int64_t *)realloc(idx->blk_byte_off, (size_t)ncap * sizeof(int64_t));
        idx->blk_count = (int64_t *)realloc(idx->blk_count, (size_t)ncap * sizeof(int64_t));
        idx->blk_max_score = (int64_t *)realloc(idx->blk_max_score, (size_t)ncap * sizeof(int64_t));
        if (!idx->blk_last_doc || !idx->blk_byte_off || !idx->blk_count || !idx->blk_max_score) exit(1);
        idx->blk_cap = ncap;
    }
    int64_t b = idx->num_blocks++;
    idx->blk_last_doc[b] = last_doc;
    idx->blk_byte_off[b] = byte_off;
    idx->blk_count[b] = cnt;
    idx->blk_max_score[b] = max_sc;
}

static void build_index(Index *idx, int64_t scale) {
    memset(idx, 0, sizeof(*idx));
    idx->num_docs = BASE_DOCS * scale;
    idx->num_terms = NUM_TERMS;
    idx->doc_norm = (int64_t *)malloc((size_t)idx->num_docs * sizeof(int64_t));
    idx->term_idf = (int64_t *)malloc((size_t)NUM_TERMS * sizeof(int64_t));
    idx->term_df = (int64_t *)malloc((size_t)NUM_TERMS * sizeof(int64_t));
    idx->term_max = (int64_t *)malloc((size_t)NUM_TERMS * sizeof(int64_t));
    idx->term_blk_off = (int64_t *)malloc((size_t)(NUM_TERMS + 1) * sizeof(int64_t));
    int64_t *doc_len = (int64_t *)malloc((size_t)idx->num_docs * sizeof(int64_t));
    int64_t *tmp_docs = (int64_t *)malloc((size_t)idx->num_docs * sizeof(int64_t));
    int64_t *tmp_tfs = (int64_t *)malloc((size_t)idx->num_docs * sizeof(int64_t));
    if (!idx->doc_norm || !idx->term_idf || !idx->term_df || !idx->term_max ||
        !idx->term_blk_off || !doc_len || !tmp_docs || !tmp_tfs) {
        exit(1);
    }

    int64_t rng = 1357924681LL;
    int64_t total_dl = 0;
    for (int64_t d = 0; d < idx->num_docs; d++) {
        rng = lcg_next(rng);
        int64_t dl = 48 + (rng & 511LL);
        doc_len[d] = dl;
        total_dl += dl;
    }
    int64_t avgdl = total_dl / idx->num_docs;
    for (int64_t d = 0; d < idx->num_docs; d++) {
        idx->doc_norm[d] = 12LL * (1024LL + (3LL * doc_len[d] * 1024LL) / avgdl);
    }
    free(doc_len);

    idx->term_blk_off[0] = 0;
    for (int64_t t = 0; t < NUM_TERMS; t++) {
        int64_t trng = lcg_next(975312468LL + t * 26544357LL);
        int64_t span = 3 + (t * t) / 40;
        int64_t df = 0;
        int64_t cur = 0;
        for (;;) {
            trng = lcg_next(trng);
            int64_t gap = 1 + (trng % span);
            cur += gap;
            if (cur >= idx->num_docs) break;
            trng = lcg_next(trng);
            int64_t r = trng & 15LL;
            int64_t tf = r < 8 ? 1 : (r < 12 ? 2 : (r < 14 ? 4 : 7));
            tmp_docs[df] = cur;
            tmp_tfs[df] = tf;
            df += 1;
        }
        if (df == 0) {
            tmp_docs[0] = 1 + (t % idx->num_docs);
            if (tmp_docs[0] >= idx->num_docs) tmp_docs[0] = idx->num_docs - 1;
            tmp_tfs[0] = 1;
            df = 1;
        }
        int64_t idf = ln_q20(2 * idx->num_docs + 2, 2 * df + 1);
        idx->term_idf[t] = idf;
        idx->term_df[t] = df;
        idx->total_postings += df;

        int64_t tmax = 0;
        int64_t prev_doc = 0;
        int64_t p = 0;
        while (p < df) {
            int64_t cnt = df - p;
            if (cnt > BLOCK_SIZE) cnt = BLOCK_SIZE;
            int64_t boff = idx->buf_len;
            int64_t bmax = 0;
            int64_t last_doc = prev_doc;
            for (int64_t j = 0; j < cnt; j++) {
                int64_t d = tmp_docs[p + j];
                int64_t tf = tmp_tfs[p + j];
                write_uvarint(idx, d - last_doc);
                write_uvarint(idx, tf);
                int64_t sc = bm25_score(idf, tf, idx->doc_norm[d]);
                if (sc > bmax) bmax = sc;
                last_doc = d;
            }
            if (bmax > tmax) tmax = bmax;
            blk_push(idx, last_doc, boff, cnt, bmax);
            prev_doc = last_doc;
            p += cnt;
        }
        idx->term_max[t] = tmax;
        idx->term_blk_off[t + 1] = idx->num_blocks;
    }
    free(tmp_docs);
    free(tmp_tfs);
}

static void free_index(Index *idx) {
    free(idx->doc_norm);
    free(idx->term_idf);
    free(idx->term_df);
    free(idx->term_max);
    free(idx->term_blk_off);
    free(idx->blk_last_doc);
    free(idx->blk_byte_off);
    free(idx->blk_count);
    free(idx->blk_max_score);
    free(idx->postings_buf);
}

typedef struct {
    int64_t term;
    int64_t blk_start;
    int64_t blk;
    int64_t blk_end;
    int64_t pos;
    int64_t rem;
    int64_t doc;
    int64_t tf;
    int64_t idf;
    int64_t tmax;
} Cursor;

static int64_t read_uvarint(const uint8_t *buf, int64_t *pos_io) {
    int64_t pos = *pos_io;
    int64_t val = 0;
    int64_t shift = 0;
    for (;;) {
        uint8_t b = buf[pos++];
        val |= ((int64_t)(b & 127u)) << shift;
        if ((b & 128u) == 0) break;
        shift += 7;
    }
    *pos_io = pos;
    return val;
}

static void cursor_next_in_block(const Index *idx, Cursor *c, int64_t *varints) {
    int64_t delta = read_uvarint(idx->postings_buf, &c->pos);
    int64_t tf = read_uvarint(idx->postings_buf, &c->pos);
    *varints += 2;
    c->doc += delta;
    c->tf = tf;
    c->rem -= 1;
}

static void cursor_init(const Index *idx, Cursor *c, int64_t term, int64_t *varints) {
    int64_t bs = idx->term_blk_off[term];
    int64_t be = idx->term_blk_off[term + 1];
    c->term = term;
    c->blk_start = bs;
    c->blk = bs;
    c->blk_end = be;
    c->idf = idx->term_idf[term];
    c->tmax = idx->term_max[term];
    if (bs >= be) {
        c->pos = 0;
        c->rem = 0;
        c->doc = idx->num_docs + 1;
        c->tf = 0;
        return;
    }
    c->pos = idx->blk_byte_off[bs];
    c->rem = idx->blk_count[bs];
    c->doc = 0;
    c->tf = 0;
    cursor_next_in_block(idx, c, varints);
}

static void cursor_advance(
    const Index *idx, Cursor *c, int64_t target, int64_t *blk_skips, int64_t *varints
) {
    int64_t eof = idx->num_docs + 1;
    if (c->doc >= target) return;
    int64_t skipped = 0;
    while (c->blk < c->blk_end && idx->blk_last_doc[c->blk] < target) {
        c->blk += 1;
        skipped += 1;
    }
    if (skipped > 0) {
        *blk_skips += skipped;
        if (c->blk >= c->blk_end) {
            c->doc = eof;
            c->rem = 0;
            c->tf = 0;
            return;
        }
        c->pos = idx->blk_byte_off[c->blk];
        c->rem = idx->blk_count[c->blk];
        c->doc = c->blk == c->blk_start ? 0 : idx->blk_last_doc[c->blk - 1];
    }
    while (c->doc < target) {
        if (c->rem > 0) {
            cursor_next_in_block(idx, c, varints);
        } else {
            c->blk += 1;
            if (c->blk >= c->blk_end) {
                c->doc = eof;
                c->tf = 0;
                return;
            }
            c->pos = idx->blk_byte_off[c->blk];
            c->rem = idx->blk_count[c->blk];
            c->doc = idx->blk_last_doc[c->blk - 1];
            cursor_next_in_block(idx, c, varints);
        }
    }
}

typedef struct {
    int64_t score[TOP_K];
    int64_t doc[TOP_K];
    int64_t sz;
} TopKHeap;

static int is_worse(int64_t s1, int64_t d1, int64_t s2, int64_t d2) {
    return (s1 < s2) || (s1 == s2 && d1 > d2);
}

static void heap_push(TopKHeap *h, int64_t sc, int64_t doc) {
    if (h->sz < TOP_K) {
        int64_t i = h->sz++;
        h->score[i] = sc;
        h->doc[i] = doc;
        while (i > 0) {
            int64_t p = (i - 1) >> 1;
            if (is_worse(h->score[i], h->doc[i], h->score[p], h->doc[p])) {
                int64_t ts = h->score[i];
                int64_t td = h->doc[i];
                h->score[i] = h->score[p];
                h->doc[i] = h->doc[p];
                h->score[p] = ts;
                h->doc[p] = td;
                i = p;
            } else {
                break;
            }
        }
    } else if (is_worse(h->score[0], h->doc[0], sc, doc)) {
        h->score[0] = sc;
        h->doc[0] = doc;
        int64_t i = 0;
        for (;;) {
            int64_t l = i * 2 + 1;
            int64_t r = l + 1;
            int64_t m = i;
            if (l < TOP_K && is_worse(h->score[l], h->doc[l], h->score[m], h->doc[m])) m = l;
            if (r < TOP_K && is_worse(h->score[r], h->doc[r], h->score[m], h->doc[m])) m = r;
            if (m != i) {
                int64_t ts = h->score[i];
                int64_t td = h->doc[i];
                h->score[i] = h->score[m];
                h->doc[i] = h->doc[m];
                h->score[m] = ts;
                h->doc[m] = td;
                i = m;
            } else {
                break;
            }
        }
    }
}

static void heap_sort_desc(TopKHeap *h) {
    for (int64_t i = 1; i < h->sz; i++) {
        int64_t ks = h->score[i];
        int64_t kd = h->doc[i];
        int64_t j = i - 1;
        while (j >= 0 && is_worse(h->score[j], h->doc[j], ks, kd)) {
            h->score[j + 1] = h->score[j];
            h->doc[j + 1] = h->doc[j];
            j -= 1;
        }
        h->score[j + 1] = ks;
        h->doc[j + 1] = kd;
    }
}

static void run_and_query(
    const Index *idx,
    const int64_t *qterms,
    int64_t qlen,
    TopKHeap *heap,
    int64_t *hits,
    int64_t *blk_skips,
    int64_t *varints
) {
    Cursor cs[MAX_QTERMS];
    int64_t sorted_t[MAX_QTERMS];
    for (int64_t i = 0; i < qlen; i++) sorted_t[i] = qterms[i];
    for (int64_t i = 1; i < qlen; i++) {
        int64_t kt = sorted_t[i];
        int64_t j = i - 1;
        while (j >= 0 && idx->term_df[sorted_t[j]] > idx->term_df[kt]) {
            sorted_t[j + 1] = sorted_t[j];
            j -= 1;
        }
        sorted_t[j + 1] = kt;
    }
    for (int64_t i = 0; i < qlen; i++) {
        cursor_init(idx, &cs[i], sorted_t[i], varints);
    }
    heap->sz = 0;
    int64_t eof = idx->num_docs + 1;
    int64_t target = cs[0].doc;
    while (target < eof) {
        int matched = 1;
        for (int64_t i = 1; i < qlen; i++) {
            cursor_advance(idx, &cs[i], target, blk_skips, varints);
            if (cs[i].doc != target) {
                target = cs[i].doc;
                matched = 0;
                break;
            }
        }
        if (matched) {
            int64_t dn = idx->doc_norm[target];
            int64_t sc = 0;
            for (int64_t i = 0; i < qlen; i++) {
                sc += bm25_score(cs[i].idf, cs[i].tf, dn);
            }
            heap_push(heap, sc, target);
            *hits += 1;
            cursor_advance(idx, &cs[0], target + 1, blk_skips, varints);
            target = cs[0].doc;
        } else if (target < eof) {
            cursor_advance(idx, &cs[0], target, blk_skips, varints);
            target = cs[0].doc;
        }
    }
    heap_sort_desc(heap);
}

static void run_wand_query(
    const Index *idx,
    const int64_t *qterms,
    int64_t qlen,
    TopKHeap *heap,
    int64_t *scored,
    int64_t *blk_skips,
    int64_t *pivots_pruned,
    int64_t *varints
) {
    Cursor cs[MAX_QTERMS];
    for (int64_t i = 0; i < qlen; i++) {
        cursor_init(idx, &cs[i], qterms[i], varints);
    }
    heap->sz = 0;
    int64_t eof = idx->num_docs + 1;
    for (;;) {
        for (int64_t i = 1; i < qlen; i++) {
            Cursor kc = cs[i];
            int64_t j = i - 1;
            while (j >= 0 && cs[j].doc > kc.doc) {
                cs[j + 1] = cs[j];
                j -= 1;
            }
            cs[j + 1] = kc;
        }
        int64_t thresh = heap->sz < TOP_K ? 0 : heap->score[0];
        int64_t ub = 0;
        int64_t piv = -1;
        for (int64_t i = 0; i < qlen; i++) {
            if (cs[i].doc >= eof) break;
            ub += cs[i].tmax;
            if (ub > thresh) {
                piv = i;
                break;
            }
        }
        if (piv < 0) break;
        int64_t piv_doc = cs[piv].doc;
        while (piv + 1 < qlen && cs[piv + 1].doc == piv_doc) {
            piv += 1;
        }
        int64_t blk_ub = 0;
        int64_t min_blk_end = eof;
        for (int64_t i = 0; i <= piv; i++) {
            if (cs[i].blk < cs[i].blk_end) {
                int64_t b = cs[i].blk;
                while (b < cs[i].blk_end && idx->blk_last_doc[b] < piv_doc) {
                    b += 1;
                }
                if (b < cs[i].blk_end) {
                    blk_ub += idx->blk_max_score[b];
                    if (idx->blk_last_doc[b] < min_blk_end) {
                        min_blk_end = idx->blk_last_doc[b];
                    }
                }
            }
        }
        if (blk_ub <= thresh) {
            *pivots_pruned += 1;
            int64_t jump = min_blk_end + 1;
            if (jump <= piv_doc) jump = piv_doc + 1;
            if (piv + 1 < qlen && cs[piv + 1].doc < jump) {
                jump = cs[piv + 1].doc;
            }
            for (int64_t i = 0; i <= piv; i++) {
                if (cs[i].doc < jump) {
                    cursor_advance(idx, &cs[i], jump, blk_skips, varints);
                }
            }
            continue;
        }
        if (cs[0].doc == piv_doc) {
            int64_t dn = idx->doc_norm[piv_doc];
            int64_t sc = 0;
            for (int64_t i = 0; i <= piv; i++) {
                sc += bm25_score(cs[i].idf, cs[i].tf, dn);
            }
            heap_push(heap, sc, piv_doc);
            *scored += 1;
            for (int64_t i = 0; i <= piv; i++) {
                cursor_advance(idx, &cs[i], piv_doc + 1, blk_skips, varints);
            }
        } else {
            cursor_advance(idx, &cs[0], piv_doc, blk_skips, varints);
        }
    }
    heap_sort_desc(heap);
}

static int64_t parse_scale(int argc, char **argv) {
    const char *s = NULL;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            s = argv[i + 1];
            break;
        } else if (strncmp(argv[i], "--scale=", 8) == 0) {
            s = argv[i] + 8;
            break;
        } else if (i == 1 && argv[i][0] >= '0' && argv[i][0] <= '9') {
            s = argv[i];
        }
    }
    if (!s || !s[0]) return 1;
    int64_t val = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9' || val > 1000000) return 1;
        val = val * 10 + (int64_t)(s[i] - '0');
    }
    return (val >= 1 && val <= 64) ? val : 1;
}

int main(int argc, char **argv) {
    int64_t scale = parse_scale(argc, argv);
    Index idx;
    build_index(&idx, scale);

    Hash64 h = hash64_init();
    int64_t and_hits = 0;
    int64_t and_blk_skips = 0;
    int64_t and_varints = 0;
    int64_t and_score_sum = 0;
    int64_t qrng = 246813579LL;
    TopKHeap heap;

    for (int64_t q = 0; q < NUM_AND_QUERIES; q++) {
        int64_t qlen = 2 + (q % 3);
        int64_t qterms[MAX_QTERMS];
        int64_t used = 0;
        while (used < qlen) {
            qrng = lcg_next(qrng);
            int64_t t = qrng % 48;
            int dup = 0;
            for (int64_t j = 0; j < used; j++) {
                if (qterms[j] == t) dup = 1;
            }
            if (!dup) qterms[used++] = t;
        }
        run_and_query(&idx, qterms, qlen, &heap, &and_hits, &and_blk_skips, &and_varints);
        for (int64_t i = 0; i < heap.sz; i++) {
            and_score_sum += heap.score[i];
            h = fnv64_i64(fnv64_i64(h, heap.doc[i]), heap.score[i]);
        }
    }

    int64_t wand_scored = 0;
    int64_t wand_blk_skips = 0;
    int64_t wand_pruned = 0;
    int64_t wand_varints = 0;
    int64_t wand_score_sum = 0;

    for (int64_t q = 0; q < NUM_WAND_QUERIES; q++) {
        int64_t qlen = 3 + (q % 3);
        int64_t qterms[MAX_QTERMS];
        int64_t used = 0;
        while (used < qlen) {
            qrng = lcg_next(qrng);
            int64_t t = qrng % NUM_TERMS;
            int dup = 0;
            for (int64_t j = 0; j < used; j++) {
                if (qterms[j] == t) dup = 1;
            }
            if (!dup) qterms[used++] = t;
        }
        run_wand_query(
            &idx,
            qterms,
            qlen,
            &heap,
            &wand_scored,
            &wand_blk_skips,
            &wand_pruned,
            &wand_varints
        );
        for (int64_t i = 0; i < heap.sz; i++) {
            wand_score_sum += heap.score[i];
            h = fnv64_i64(fnv64_i64(h, heap.doc[i]), heap.score[i]);
        }
    }

    h = fnv64_i64(fnv64_i64(fnv64_i64(h, and_hits), wand_scored), wand_pruned);

    printf(
        "db_inverted_bm25_posting_merge scale=%lld docs=%lld terms=%lld postings=%lld"
        " blocks=%lld bytes=%lld\n",
        (long long)scale,
        (long long)idx.num_docs,
        (long long)idx.num_terms,
        (long long)idx.total_postings,
        (long long)idx.num_blocks,
        (long long)idx.buf_len
    );
    printf(
        "and queries=%lld hits=%lld blk_skips=%lld varints=%lld topk_sum=%lld\n",
        (long long)NUM_AND_QUERIES,
        (long long)and_hits,
        (long long)and_blk_skips,
        (long long)and_varints,
        (long long)and_score_sum
    );
    printf(
        "wand queries=%lld scored=%lld blk_skips=%lld pruned=%lld varints=%lld"
        " topk_sum=%lld fnv64=%08x%08x\n",
        (long long)NUM_WAND_QUERIES,
        (long long)wand_scored,
        (long long)wand_blk_skips,
        (long long)wand_pruned,
        (long long)wand_varints,
        (long long)wand_score_sum,
        h.hi,
        h.lo
    );

    free_index(&idx);
    return 0;
}
