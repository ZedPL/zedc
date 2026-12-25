/*
 * Brotli-style LZ77 Hash-Chain + Canonical Huffman Block Codec Round-Trip Benchmark.
 * Pure C99 reference implementation matching comp_brotli_lz77_huff.zed bit-for-bit.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    BLOCK_SIZE = 8192,
    BLOCKS_PER_SCALE = 4,
    WIN_SIZE = 4096,
    WIN_MASK = 4095,
    MAX_CHAIN = 16,
    MIN_MATCH = 4,
    MAX_MATCH = 131,
    LAZY_THRESH = 32,
    LITLEN_ALPHA = 273,
    EOB_SYM = 272,
    DIST_ALPHA = 28,
    MAX_HUFF_BITS = 12,
    LUT_SIZE = 4096,
    LUT_MASK = 4095
};

static const uint32_t HASH_MULT = 2654435761u;
static const uint64_t FNV_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV_PRIME = 1099511628211ULL;

typedef struct {
    int *data;
    int len;
    int cap;
} IntVec;

static void vec_init(IntVec *v, int cap) {
    v->cap = cap > 0 ? cap : 16;
    v->len = 0;
    v->data = (int *)malloc((size_t)v->cap * sizeof(int));
}

static void vec_free(IntVec *v) {
    free(v->data);
    v->data = NULL;
    v->len = 0;
    v->cap = 0;
}

static void vec_push(IntVec *v, int x) {
    if (v->len >= v->cap) {
        v->cap *= 2;
        v->data = (int *)realloc(v->data, (size_t)v->cap * sizeof(int));
    }
    v->data[v->len++] = x;
}

static uint32_t next_rng(uint32_t s) {
    return s * 1664525u + 1013904223u;
}

static uint64_t fnv_byte(uint64_t h, int b) {
    return (h ^ (uint64_t)(b & 255)) * FNV_PRIME;
}

static uint64_t fnv_u32(uint64_t h, uint32_t w) {
    h = fnv_byte(h, (int)((w >> 24) & 255u));
    h = fnv_byte(h, (int)((w >> 16) & 255u));
    h = fnv_byte(h, (int)((w >> 8) & 255u));
    return fnv_byte(h, (int)(w & 255u));
}

static int ilog2_pos(int v) {
    int b = 0;
    while (v > 1) {
        v >>= 1;
        b++;
    }
    return b;
}

static int bitrev(int v, int n) {
    int r = 0;
    for (int i = 0; i < n; i++) {
        r = (r << 1) | ((v >> i) & 1);
    }
    return r;
}

static void push_ascii(int *dst, int *pos, const char *s) {
    while (*s != '\0' && *pos < BLOCK_SIZE) {
        dst[(*pos)++] = (unsigned char)(*s++);
    }
}

static void push_d2(int *dst, int *pos, int v) {
    int x = v % 100;
    if (*pos < BLOCK_SIZE) {
        dst[(*pos)++] = 48 + x / 10;
    }
    if (*pos < BLOCK_SIZE) {
        dst[(*pos)++] = 48 + x % 10;
    }
}

static void gen_text_block(int *dst, int blk, uint32_t rng) {
    static const char *const ROUTES[4] = {
        "GET /v1/assets/item-",
        "POST /v1/orders/ord-",
        "GET /v1/users/prof-",
        "PUT /v1/cache/slot-"
    };
    int pos = 0;
    int rec = 0;
    int is_log = ((blk >> 1) & 1) != 0;
    while (pos < BLOCK_SIZE) {
        rng = next_rng(rng);
        if (!is_log) {
            push_ascii(dst, &pos, "<div class=\"card\" id=\"n");
            push_d2(dst, &pos, (blk * 7 + rec) % 100);
            push_ascii(dst, &pos, "\" svc=\"edge-");
            push_d2(dst, &pos, (int)((rng >> 16) & 15u));
            push_ascii(dst, &pos, "\">cpu=");
            push_d2(dst, &pos, (int)((rng >> 20) & 63u) + 10);
            push_ascii(dst, &pos, " mem=");
            push_d2(dst, &pos, (int)((rng >> 24) & 63u) + 32);
            push_ascii(dst, &pos, (rng & 7u) != 0u ? " ok=1</div>\n" : " ok=0</div>\n");
        } else {
            int warn = ((rng >> 14) & 7u) == 0u;
            push_ascii(dst, &pos, warn ? "WARN " : "INFO ");
            push_ascii(dst, &pos, ROUTES[(rng >> 17) & 3u]);
            push_d2(dst, &pos, (int)((rng >> 19) & 31u) + (blk & 7) * 4);
            push_ascii(dst, &pos, warn ? " status=404 ms=" : " status=200 ms=");
            push_d2(dst, &pos, (int)((rng >> 24) & 63u) + 10);
            push_ascii(dst, &pos, ((rng >> 15) & 3u) != 0u ? " hit=1\n" : " hit=0\n");
        }
        rec++;
    }
}

static void gen_struct_block(int *dst, int blk, uint32_t rng) {
    static const char B64[65] =
        "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    int n_recs = BLOCK_SIZE / 16;
    int mix_noise = ((blk >> 1) & 1) != 0;
    for (int r = 0; r < n_recs; r++) {
        rng = next_rng(rng);
        int base = r * 16;
        if (mix_noise && (r & 3) == 3) {
            for (int k = 0; k < 16; k++) {
                rng = next_rng(rng);
                dst[base + k] = (unsigned char)B64[(rng >> 22) & 63u];
            }
        } else {
            uint32_t ts = (uint32_t)(blk * 1024 + r * 4);
            int sid = (r & 15) + (blk & 3) * 16;
            int val = 2000 + (r & 15) * 7 + (int)((rng >> 20) & 15u);
            uint32_t flg = ((r & 7) == 0) ? 0x00010203u : 0x00010001u;
            uint32_t tag = (uint32_t)(sid * 17 + (val & 31));
            for (int k = 0; k < 4; k++) {
                dst[base + k] = (int)((ts >> (k * 8)) & 255u);
                dst[base + 8 + k] = (int)((flg >> (k * 8)) & 255u);
                dst[base + 12 + k] = (int)((tag >> (k * 8)) & 255u);
            }
            dst[base + 4] = sid & 255;
            dst[base + 5] = (sid >> 8) & 255;
            dst[base + 6] = val & 255;
            dst[base + 7] = (val >> 8) & 255;
        }
    }
}

static void gen_block(int *dst, int blk) {
    uint32_t rng = (uint32_t)(blk + 1) * HASH_MULT + 1234567u;
    if ((blk & 1) == 0) {
        gen_text_block(dst, blk, rng);
    } else {
        gen_struct_block(dst, blk, rng);
    }
}

static int hash4(const int *src, int p) {
    uint32_t v = (uint32_t)(src[p] & 255) | ((uint32_t)(src[p + 1] & 255) << 8)
        | ((uint32_t)(src[p + 2] & 255) << 16) | ((uint32_t)(src[p + 3] & 255) << 24);
    return (int)(((v * HASH_MULT) >> 20) & (uint32_t)WIN_MASK);
}

static void insert_hash(const int *src, int pos, int *head, int *prev) {
    if (pos + MIN_MATCH <= BLOCK_SIZE) {
        int h = hash4(src, pos);
        prev[pos & WIN_MASK] = head[h];
        head[h] = pos;
    }
}

static int match_len_at(const int *src, int p1, int p2) {
    int ml = 0;
    while (ml < MAX_MATCH && p2 + ml < BLOCK_SIZE && src[p1 + ml] == src[p2 + ml]) {
        ml++;
    }
    return ml;
}

typedef struct {
    int len;
    int dist;
    int rc; /* 0..3 for ring-buffer hit, -1 for explicit distance */
} Match;

static Match find_best_match(
    const int *src, int pos, const int *head, const int *prev, const int ring[4]
) {
    Match best = {MIN_MATCH - 1, 0, -1};
    for (int k = 0; k < 4; k++) {
        int d = ring[k];
        if (d > 0 && d <= WIN_SIZE && pos - d >= 0) {
            int ml = match_len_at(src, pos - d, pos);
            if (ml > best.len) {
                best.len = ml;
                best.dist = d;
                best.rc = k;
            }
        }
    }
    int cur = head[hash4(src, pos)];
    for (int st = 0; st < MAX_CHAIN && cur >= 0 && pos - cur <= WIN_SIZE && best.len < MAX_MATCH;
         st++) {
        int ml = match_len_at(src, cur, pos);
        if (ml > best.len) {
            best.len = ml;
            best.dist = pos - cur;
            best.rc = -1;
        }
        int nxt = prev[cur & WIN_MASK];
        if (nxt >= cur) {
            break;
        }
        cur = nxt;
    }
    return best;
}

static void enc_len_code(int ml, int *code, int *nb, int *ex) {
    int v = ml - MIN_MATCH;
    if (v < 8) {
        *code = v;
        *nb = 0;
        *ex = 0;
    } else {
        int b = ilog2_pos(v);
        int top = (v >> (b - 1)) & 1;
        *code = 8 + (b - 3) * 2 + top;
        *nb = b - 1;
        *ex = v - ((2 + top) << (b - 1));
    }
}

static void enc_dist_code(int dist, int rc, int *dcode, int *nb, int *ex) {
    if (rc >= 0) {
        *dcode = rc;
        *nb = 0;
        *ex = 0;
    } else {
        int x = dist - 1;
        if (x < 4) {
            *dcode = 4 + x;
            *nb = 0;
            *ex = 0;
        } else {
            int b = ilog2_pos(x);
            int top = (x >> (b - 1)) & 1;
            *dcode = 8 + (b - 2) * 2 + top;
            *nb = b - 1;
            *ex = x - ((2 + top) << (b - 1));
        }
    }
}

static void update_ring(int ring[4], int dist, int dcode) {
    int r0 = ring[0], r1 = ring[1], r2 = ring[2], r3 = ring[3];
    if (dcode == 0) {
        return;
    } else if (dcode == 1) {
        ring[0] = r1; ring[1] = r0; ring[2] = r2; ring[3] = r3;
    } else if (dcode == 2) {
        ring[0] = r2; ring[1] = r0; ring[2] = r1; ring[3] = r3;
    } else if (dcode == 3) {
        ring[0] = r3; ring[1] = r0; ring[2] = r1; ring[3] = r2;
    } else {
        ring[0] = dist; ring[1] = r0; ring[2] = r1; ring[3] = r2;
    }
}

typedef struct {
    IntVec ll_syms;
    IntVec l_nb;
    IntVec l_ex;
    IntVec d_syms;
    IntVec d_nb;
    IntVec d_ex;
    int matches;
    int literals;
    int rc_hits;
} LzTokens;

static void lz_encode(const int *src, LzTokens *tok) {
    int head[WIN_SIZE];
    int prev[WIN_SIZE];
    for (int i = 0; i < WIN_SIZE; i++) {
        head[i] = -1;
        prev[i] = -1;
    }
    vec_init(&tok->ll_syms, 2048);
    vec_init(&tok->l_nb, 1024);
    vec_init(&tok->l_ex, 1024);
    vec_init(&tok->d_syms, 1024);
    vec_init(&tok->d_nb, 1024);
    vec_init(&tok->d_ex, 1024);
    tok->matches = 0;
    tok->literals = 0;
    tok->rc_hits = 0;

    int ring[4] = {4, 11, 15, 16};
    int pos = 0;
    while (pos + MIN_MATCH <= BLOCK_SIZE) {
        Match m0 = find_best_match(src, pos, head, prev, ring);
        insert_hash(src, pos, head, prev);
        if (m0.len < MIN_MATCH) {
            vec_push(&tok->ll_syms, src[pos]);
            tok->literals++;
            pos++;
            continue;
        }
        int lpos = pos;
        Match bm = m0;
        if (m0.len < LAZY_THRESH && pos + MIN_MATCH + 1 <= BLOCK_SIZE) {
            Match m2 = find_best_match(src, pos + 1, head, prev, ring);
            if (m2.len >= m0.len + 2) {
                vec_push(&tok->ll_syms, src[pos]);
                tok->literals++;
                insert_hash(src, pos + 1, head, prev);
                lpos = pos + 1;
                bm = m2;
            }
        }
        int lc = 0, lnb = 0, lex = 0;
        int dc = 0, dnb = 0, dex = 0;
        enc_len_code(bm.len, &lc, &lnb, &lex);
        enc_dist_code(bm.dist, bm.rc, &dc, &dnb, &dex);
        vec_push(&tok->ll_syms, 256 + lc);
        vec_push(&tok->l_nb, lnb);
        vec_push(&tok->l_ex, lex);
        vec_push(&tok->d_syms, dc);
        vec_push(&tok->d_nb, dnb);
        vec_push(&tok->d_ex, dex);
        tok->matches++;
        if (bm.rc >= 0) {
            tok->rc_hits++;
        }
        update_ring(ring, bm.dist, dc);
        for (int k = lpos + 1; k < lpos + bm.len; k++) {
            insert_hash(src, k, head, prev);
        }
        pos = lpos + bm.len;
    }
    while (pos < BLOCK_SIZE) {
        vec_push(&tok->ll_syms, src[pos]);
        tok->literals++;
        pos++;
    }
    vec_push(&tok->ll_syms, EOB_SYM);
}

typedef struct {
    int bl[LITLEN_ALPHA];
    int code[LITLEN_ALPHA];
    int lut[LUT_SIZE];
} HuffTable;

static void build_huff(const int *freq, int alpha, HuffTable *ht) {
    int syms[LITLEN_ALPHA];
    int w[LITLEN_ALPHA];
    int m = 0;
    for (int s = 0; s < alpha; s++) {
        ht->bl[s] = 0;
        ht->code[s] = 0;
        if (freq[s] > 0) {
            syms[m] = s;
            w[m] = freq[s];
            m++;
        }
    }
    for (int i = 0; i < LUT_SIZE; i++) {
        ht->lut[i] = 0;
    }
    if (m == 0) {
        return;
    }
    if (m == 1) {
        ht->bl[syms[0]] = 1;
        ht->code[syms[0]] = 0;
        for (int idx = 0; idx < LUT_SIZE; idx += 2) {
            ht->lut[idx] = (1 << 10) | syms[0];
        }
        return;
    }
    /* Insertion sort active symbols by (weight asc, symbol asc). */
    for (int i = 1; i < m; i++) {
        int ks = syms[i];
        int kw = w[i];
        int j = i - 1;
        while (j >= 0 && (w[j] > kw || (w[j] == kw && syms[j] > ks))) {
            syms[j + 1] = syms[j];
            w[j + 1] = w[j];
            j--;
        }
        syms[j + 1] = ks;
        w[j + 1] = kw;
    }
    /* Two-queue O(m) Huffman tree construction. */
    int iw[LITLEN_ALPHA];
    int parent[LITLEN_ALPHA * 2];
    int depth[LITLEN_ALPHA * 2];
    for (int i = 0; i < m * 2; i++) {
        parent[i] = -1;
        depth[i] = 0;
    }
    int q1 = 0, q2 = 0, q2_len = 0;
    for (int k = 0; k < m - 1; k++) {
        int n1, w1, n2, w2;
        if (q1 < m && (q2 >= q2_len || w[q1] <= iw[q2])) {
            n1 = q1; w1 = w[q1++];
        } else {
            n1 = m + q2; w1 = iw[q2++];
        }
        if (q1 < m && (q2 >= q2_len || w[q1] <= iw[q2])) {
            n2 = q1; w2 = w[q1++];
        } else {
            n2 = m + q2; w2 = iw[q2++];
        }
        int pnode = m + k;
        parent[n1] = pnode;
        parent[n2] = pnode;
        iw[q2_len++] = w1 + w2;
    }
    for (int i = m * 2 - 3; i >= 0; i--) {
        depth[i] = depth[parent[i]] + 1;
    }
    int kraft = 0;
    for (int i = 0; i < m; i++) {
        int d = depth[i] > MAX_HUFF_BITS ? MAX_HUFF_BITS : depth[i];
        ht->bl[syms[i]] = d;
        kraft += 1 << (MAX_HUFF_BITS - d);
    }
    while (kraft > LUT_SIZE) {
        int best_i = -1;
        int best_d = -1;
        for (int i = 0; i < m; i++) {
            int d = ht->bl[syms[i]];
            if (d < MAX_HUFF_BITS && d > best_d) {
                best_d = d;
                best_i = i;
            }
        }
        if (best_i < 0) {
            break;
        }
        int nd = ht->bl[syms[best_i]] + 1;
        ht->bl[syms[best_i]] = nd;
        kraft -= 1 << (MAX_HUFF_BITS - nd);
    }
    while (kraft < LUT_SIZE) {
        int picked = 0;
        for (int i = m - 1; i >= 0; i--) {
            int d = ht->bl[syms[i]];
            int add = 1 << (MAX_HUFF_BITS - d);
            if (d > 1 && kraft + add <= LUT_SIZE) {
                ht->bl[syms[i]] = d - 1;
                kraft += add;
                picked = 1;
                break;
            }
        }
        if (!picked) {
            break;
        }
    }
    int bl_cnt[MAX_HUFF_BITS + 1];
    int next_code[MAX_HUFF_BITS + 1];
    for (int b = 0; b <= MAX_HUFF_BITS; b++) {
        bl_cnt[b] = 0;
        next_code[b] = 0;
    }
    for (int s = 0; s < alpha; s++) {
        if (ht->bl[s] > 0) {
            bl_cnt[ht->bl[s]]++;
        }
    }
    int c = 0;
    for (int b = 1; b <= MAX_HUFF_BITS; b++) {
        c = (c + bl_cnt[b - 1]) << 1;
        next_code[b] = c;
    }
    for (int s = 0; s < alpha; s++) {
        int nb = ht->bl[s];
        if (nb > 0) {
            int rc = bitrev(next_code[nb]++, nb);
            ht->code[s] = rc;
            int step = 1 << nb;
            int entry = (nb << 10) | s;
            for (int idx = rc; idx < LUT_SIZE; idx += step) {
                ht->lut[idx] = entry;
            }
        }
    }
}

typedef struct {
    IntVec bytes;
    uint64_t acc;
    int cnt;
    int total_bits;
} BitWriter;

static void bw_put(BitWriter *bw, int val, int nb) {
    if (nb <= 0) {
        return;
    }
    bw->acc |= ((uint64_t)val << bw->cnt);
    bw->cnt += nb;
    bw->total_bits += nb;
    while (bw->cnt >= 8) {
        vec_push(&bw->bytes, (int)(bw->acc & 255u));
        bw->acc >>= 8;
        bw->cnt -= 8;
    }
}

static void bw_flush(BitWriter *bw) {
    if (bw->cnt > 0) {
        vec_push(&bw->bytes, (int)(bw->acc & 255u));
        bw->acc = 0;
        bw->cnt = 0;
    }
    vec_push(&bw->bytes, 0);
    vec_push(&bw->bytes, 0);
}

static int read_bits(const int *bs, int len, int bp, int nb) {
    if (nb <= 0) {
        return 0;
    }
    int bi = bp >> 3;
    int b0 = bi < len ? bs[bi] : 0;
    int b1 = (bi + 1) < len ? bs[bi + 1] : 0;
    int b2 = (bi + 2) < len ? bs[bi + 2] : 0;
    int raw = b0 | (b1 << 8) | (b2 << 16);
    return (raw >> (bp & 7)) & ((1 << nb) - 1);
}

static void huff_encode_block(
    const LzTokens *tok, const HuffTable *ht_ll, const HuffTable *ht_d, BitWriter *bw
) {
    vec_init(&bw->bytes, 2048);
    bw->acc = 0;
    bw->cnt = 0;
    bw->total_bits = 0;
    int mi = 0;
    for (int i = 0; i < tok->ll_syms.len; i++) {
        int s = tok->ll_syms.data[i];
        bw_put(bw, ht_ll->code[s], ht_ll->bl[s]);
        if (s >= 256 && s < EOB_SYM) {
            bw_put(bw, tok->l_ex.data[mi], tok->l_nb.data[mi]);
            int dc = tok->d_syms.data[mi];
            bw_put(bw, ht_d->code[dc], ht_d->bl[dc]);
            bw_put(bw, tok->d_ex.data[mi], tok->d_nb.data[mi]);
            mi++;
        }
    }
    bw_flush(bw);
}

static int huff_decode_block(
    const BitWriter *bw, const HuffTable *ht_ll, const HuffTable *ht_d, int *dec, int *bits_used
) {
    int ring[4] = {4, 11, 15, 16};
    int bp = 0;
    int out_len = 0;
    const int *bs = bw->bytes.data;
    int blen = bw->bytes.len;
    while (bp <= bw->total_bits) {
        int entry = ht_ll->lut[read_bits(bs, blen, bp, MAX_HUFF_BITS)];
        int nb = entry >> 10;
        int sym = entry & 1023;
        bp += nb;
        if (sym == EOB_SYM) {
            break;
        }
        if (sym < 256) {
            if (out_len < BLOCK_SIZE) {
                dec[out_len++] = sym;
            }
        } else {
            int lc = sym - 256;
            int ml;
            if (lc < 8) {
                ml = MIN_MATCH + lc;
            } else {
                int k = lc - 8;
                int b = (k >> 1) + 3;
                int top = k & 1;
                int lnb = b - 1;
                int lex = read_bits(bs, blen, bp, lnb);
                bp += lnb;
                ml = MIN_MATCH + ((2 + top) << lnb) + lex;
            }
            int dentry = ht_d->lut[read_bits(bs, blen, bp, MAX_HUFF_BITS)];
            int dnb_h = dentry >> 10;
            int dc = dentry & 1023;
            bp += dnb_h;
            int dist;
            if (dc < 4) {
                dist = ring[dc];
            } else if (dc < 8) {
                dist = (dc - 4) + 1;
            } else {
                int dk = dc - 8;
                int db = (dk >> 1) + 2;
                int dtop = dk & 1;
                int dnb = db - 1;
                int dex = read_bits(bs, blen, bp, dnb);
                bp += dnb;
                dist = ((2 + dtop) << dnb) + dex + 1;
            }
            update_ring(ring, dist, dc);
            for (int k = 0; k < ml && out_len < BLOCK_SIZE; k++) {
                dec[out_len] = dec[out_len - dist];
                out_len++;
            }
        }
    }
    *bits_used = bp;
    return out_len;
}

static int parse_scale(const char *s) {
    if (!s || !s[0]) {
        return 1;
    }
    int acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        int d = (unsigned char)s[i] - 48;
        if (d < 0 || d > 9 || acc * 10 + d > 1000000) {
            return 1;
        }
        acc = acc * 10 + d;
    }
    return acc > 0 ? acc : 1;
}

int main(int argc, char **argv) {
    int scale = argc > 1 ? parse_scale(argv[1]) : 1;
    int total_blocks = scale * BLOCKS_PER_SCALE;
    int src[BLOCK_SIZE];
    int dec[BLOCK_SIZE];
    int blocks_ok = 0;
    int64_t raw_bytes = 0;
    int64_t comp_bits = 0;
    int64_t comp_bytes = 0;
    int64_t matches = 0;
    int64_t literals = 0;
    int64_t rc_hits = 0;
    uint64_t fnv = FNV_OFFSET;

    for (int blk = 0; blk < total_blocks; blk++) {
        gen_block(src, blk);
        LzTokens tok;
        lz_encode(src, &tok);

        int freq_ll[LITLEN_ALPHA];
        int freq_d[DIST_ALPHA];
        for (int i = 0; i < LITLEN_ALPHA; i++) freq_ll[i] = 0;
        for (int i = 0; i < DIST_ALPHA; i++) freq_d[i] = 0;
        for (int i = 0; i < tok.ll_syms.len; i++) freq_ll[tok.ll_syms.data[i]]++;
        for (int i = 0; i < tok.d_syms.len; i++) freq_d[tok.d_syms.data[i]]++;

        HuffTable ht_ll, ht_d;
        build_huff(freq_ll, LITLEN_ALPHA, &ht_ll);
        build_huff(freq_d, DIST_ALPHA, &ht_d);

        BitWriter bw;
        huff_encode_block(&tok, &ht_ll, &ht_d, &bw);

        int bits_used = 0;
        int dec_len = huff_decode_block(&bw, &ht_ll, &ht_d, dec, &bits_used);

        int ok = (dec_len == BLOCK_SIZE && bits_used == bw.total_bits) ? 1 : 0;
        for (int i = 0; i < BLOCK_SIZE && ok; i++) {
            if (dec[i] != src[i]) {
                ok = 0;
            }
        }
        blocks_ok += ok;
        raw_bytes += BLOCK_SIZE;
        comp_bits += bw.total_bits;
        comp_bytes += (bw.total_bits + 7) / 8;
        matches += tok.matches;
        literals += tok.literals;
        rc_hits += tok.rc_hits;

        fnv = fnv_u32(fnv, (uint32_t)bw.total_bits);
        fnv = fnv_u32(fnv, (uint32_t)tok.matches);
        for (int i = 0; i < dec_len; i++) {
            fnv = fnv_byte(fnv, dec[i]);
        }

        vec_free(&tok.ll_syms);
        vec_free(&tok.l_nb);
        vec_free(&tok.l_ex);
        vec_free(&tok.d_syms);
        vec_free(&tok.d_nb);
        vec_free(&tok.d_ex);
        vec_free(&bw.bytes);
    }

    printf(
        "comp_brotli_lz77_huff scale=%d blocks=%d block_size=%d win_size=%d huff_bits=%d\n",
        scale, total_blocks, BLOCK_SIZE, WIN_SIZE, MAX_HUFF_BITS
    );
    printf(
        "result blocks_ok=%d raw_bytes=%lld comp_bits=%lld comp_bytes=%lld "
        "matches=%lld literals=%lld rc_hits=%lld fnv64=%016llx\n",
        blocks_ok, (long long)raw_bytes, (long long)comp_bits, (long long)comp_bytes,
        (long long)matches, (long long)literals, (long long)rc_hits, (unsigned long long)fnv
    );
    return 0;
}
