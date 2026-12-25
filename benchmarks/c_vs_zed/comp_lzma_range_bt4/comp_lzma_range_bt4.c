/*
 * LZMA-style BT4 Binary-Tree 4-Byte Match Finder + Adaptive 11-Bit Range Coder
 * Round-Trip Benchmark.
 * Pure C99 reference implementation matching comp_lzma_range_bt4.zed bit-for-bit.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    BLOCK_SIZE = 8192,
    BLOCKS_PER_SCALE = 4,
    WIN_SIZE = 4096,
    WIN_MASK = 4095,
    HASH4_SIZE = 4096,
    HASH4_MASK = 4095,
    MAX_DEPTH = 32,
    SKIP_DEPTH = 12,
    MIN_MATCH = 3,
    MAX_MATCH = 273,
    PROB_INIT = 1024,
    PROB_MAX = 2048,
    MOVE_BITS = 5,
    TOP_MASK = 16777216,
    P_IS_MATCH = 0,
    P_IS_REP = 48,
    P_IS_REP_G0 = 60,
    P_IS_REP_G1 = 72,
    P_IS_REP_G2 = 84,
    P_IS_REP0_LONG = 96,
    P_POS_SLOT = 144,
    P_SPEC_POS = 400,
    P_ALIGN = 528,
    P_MATCH_LEN = 544,
    P_REP_LEN = 866,
    P_LIT = 1188,
    PROBS_LEN = 4260
};

static const uint32_t HASH_MULT = 2654435761u;
static const uint64_t FNV_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV_PRIME = 1099511628211ULL;

typedef struct {
    int *data;
    int len;
    int cap;
} ByteVec;

static void vec_init(ByteVec *v, int cap) {
    v->cap = cap > 0 ? cap : 64;
    v->len = 0;
    v->data = (int *)malloc((size_t)v->cap * sizeof(int));
}

static void vec_free(ByteVec *v) {
    free(v->data);
    v->data = NULL;
    v->len = 0;
    v->cap = 0;
}

static void vec_push(ByteVec *v, int x) {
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
        "GET /api/v2/items/",
        "POST /api/v2/orders/",
        "GET /api/v2/users/",
        "PUT /api/v2/cache/"
    };
    int pos = 0;
    int rec = 0;
    int is_log = ((blk >> 1) & 1) != 0;
    while (pos < BLOCK_SIZE) {
        rng = next_rng(rng);
        if (!is_log) {
            push_ascii(dst, &pos, "{\"ts\":170");
            push_d2(dst, &pos, (blk * 7 + rec) % 100);
            push_ascii(dst, &pos, ",\"srv\":\"node-");
            push_d2(dst, &pos, (int)((rng >> 16) & 15u));
            push_ascii(dst, &pos, "\",\"cpu\":");
            push_d2(dst, &pos, (int)((rng >> 20) & 63u) + 10);
            push_ascii(dst, &pos, ",\"mem\":");
            push_d2(dst, &pos, (int)((rng >> 24) & 63u) + 32);
            push_ascii(dst, &pos, (rng & 7u) != 0u ? ",\"ok\":true}\n" : ",\"ok\":false}\n");
        } else {
            int warn = ((rng >> 14) & 7u) == 0u;
            push_ascii(dst, &pos, warn ? "WARN " : "INFO ");
            push_ascii(dst, &pos, ROUTES[(rng >> 17) & 3u]);
            push_d2(dst, &pos, (int)((rng >> 19) & 31u) + (blk & 7) * 4);
            push_ascii(dst, &pos, warn ? " status=404 ms=" : " status=200 ms=");
            push_d2(dst, &pos, (int)((rng >> 24) & 63u) + 10);
            push_ascii(dst, &pos, ((rng >> 15) & 3u) != 0u ? " cache=HIT\n" : " cache=MISS\n");
        }
        rec++;
    }
}

static void gen_struct_block(int *dst, int blk, uint32_t rng) {
    static const char B64[65] =
        "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    int pos = 0;
    int mix = ((blk >> 1) & 1) != 0;
    for (int r = 0; r < BLOCK_SIZE / 16; r++) {
        rng = next_rng(rng);
        if (mix && (r & 3) == 3) {
            for (int k = 0; k < 16; k++) {
                rng = next_rng(rng);
                dst[pos++] = (unsigned char)B64[(rng >> 22) & 63u];
            }
        } else {
            uint32_t w0 = (uint32_t)(blk * 1024 + r * 4);
            uint32_t sid = (uint32_t)((r & 15) + (blk & 3) * 16);
            uint32_t val = (uint32_t)(2000 + (r & 15) * 7 + (int)((rng >> 20) & 15u));
            uint32_t w1 = (sid & 65535u) | ((val & 65535u) << 16);
            uint32_t w2 = (r & 7) == 0 ? 66051u : 65537u;
            uint32_t w3 = sid * 17u + (val & 31u);
            uint32_t ws[4] = {w0, w1, w2, w3};
            for (int wi = 0; wi < 4; wi++) {
                for (int k = 0; k < 4; k++) {
                    dst[pos++] = (int)((ws[wi] >> (k * 8)) & 255u);
                }
            }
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
    uint32_t w = (uint32_t)src[p]
        | ((uint32_t)src[p + 1] << 8)
        | ((uint32_t)src[p + 2] << 16)
        | ((uint32_t)src[p + 3] << 24);
    return (int)(((w * HASH_MULT) >> 20) & (uint32_t)HASH4_MASK);
}

typedef struct {
    int best_len;
    int best_dist;
    int steps;
} BtRes;

static BtRes bt4_step(const int *src, int *head, int *son, int pos, int max_depth) {
    BtRes res = {0, 0, 0};
    if (pos + 4 > BLOCK_SIZE) {
        return res;
    }
    int h = hash4(src, pos);
    int cur = head[h];
    head[h] = pos;
    int slot = pos & WIN_MASK;
    int ptr0 = slot * 2 + 1;
    int ptr1 = slot * 2;
    int len0 = 0;
    int len1 = 0;
    int done = 0;
    int depth = 0;
    while (cur >= 0 && pos - cur <= WIN_SIZE && depth < max_depth) {
        int l = len0 < len1 ? len0 : len1;
        while (l < MAX_MATCH && pos + l < BLOCK_SIZE && src[cur + l] == src[pos + l]) {
            l++;
        }
        if (l > res.best_len) {
            res.best_len = l;
            res.best_dist = pos - cur - 1;
        }
        int c_slot = cur & WIN_MASK;
        int c_l = son[c_slot * 2];
        int c_r = son[c_slot * 2 + 1];
        res.steps++;
        depth++;
        if (l == MAX_MATCH || pos + l == BLOCK_SIZE) {
            son[ptr1] = c_l;
            son[ptr0] = c_r;
            done = 1;
            break;
        } else if (src[cur + l] < src[pos + l]) {
            son[ptr1] = cur;
            ptr1 = c_slot * 2 + 1;
            cur = c_r;
            len1 = l;
        } else {
            son[ptr0] = cur;
            ptr0 = c_slot * 2;
            cur = c_l;
            len0 = l;
        }
    }
    if (!done) {
        son[ptr0] = -1;
        son[ptr1] = -1;
    }
    return res;
}

typedef struct {
    uint64_t lo;
    uint32_t rg;
    int cache;
    int csize;
    ByteVec out;
    int pr[PROBS_LEN];
} RangeEnc;

static void rc_init(RangeEnc *e) {
    e->lo = 0;
    e->rg = 0xFFFFFFFFu;
    e->cache = 0;
    e->csize = 1;
    vec_init(&e->out, 2048);
    for (int i = 0; i < PROBS_LEN; i++) {
        e->pr[i] = PROB_INIT;
    }
}

static void rc_shift(RangeEnc *e) {
    uint32_t lo_lo = (uint32_t)(e->lo & 0xFFFFFFFFULL);
    uint32_t lo_hi = (uint32_t)(e->lo >> 32);
    if (lo_lo < 0xFF000000u || lo_hi != 0u) {
        int tmp = e->cache;
        for (int j = 0; j < e->csize; j++) {
            vec_push(&e->out, (int)((tmp + (int)lo_hi) & 255));
            tmp = 255;
        }
        e->cache = (int)((lo_lo >> 24) & 255u);
        e->csize = 1;
    } else {
        e->csize++;
    }
    e->lo = (uint64_t)((lo_lo << 8) & 0xFFFFFFFFu);
}

static void rc_bit(RangeEnc *e, int pi, int bit) {
    int p = e->pr[pi];
    uint32_t bd = (e->rg >> 11) * (uint32_t)p;
    if (bit == 0) {
        e->rg = bd;
        e->pr[pi] = p + ((PROB_MAX - p) >> MOVE_BITS);
    } else {
        e->lo += (uint64_t)bd;
        e->rg -= bd;
        e->pr[pi] = p - (p >> MOVE_BITS);
    }
    if (e->rg < (uint32_t)TOP_MASK) {
        e->rg <<= 8;
        rc_shift(e);
    }
}

static void rc_direct(RangeEnc *e, int val, int nb) {
    for (int i = nb - 1; i >= 0; i--) {
        e->rg >>= 1;
        if (((val >> i) & 1) != 0) {
            e->lo += (uint64_t)e->rg;
        }
        if (e->rg < (uint32_t)TOP_MASK) {
            e->rg <<= 8;
            rc_shift(e);
        }
    }
}

static void rc_tree(RangeEnc *e, int base, int nb, int sym, int rev) {
    int m = 1;
    for (int k = 0; k < nb; k++) {
        int bit = (sym >> (rev ? k : (nb - 1 - k))) & 1;
        rc_bit(e, base + m, bit);
        m = (m << 1) | bit;
    }
}

static void rc_len(RangeEnc *e, int base, int len, int ps) {
    int l = len - 2;
    if (l < 8) {
        rc_bit(e, base, 0);
        rc_tree(e, base + 2 + ps * 8, 3, l, 0);
    } else if (l < 16) {
        rc_bit(e, base, 1);
        rc_bit(e, base + 1, 0);
        rc_tree(e, base + 34 + ps * 8, 3, l - 8, 0);
    } else {
        rc_bit(e, base, 1);
        rc_bit(e, base + 1, 1);
        rc_tree(e, base + 66, 8, l - 16, 0);
    }
}

static int dist_slot(int d) {
    if (d < 4) {
        return d;
    }
    int b = 0;
    int t = d;
    while (t > 1) {
        t >>= 1;
        b++;
    }
    return (b << 1) + ((d >> (b - 1)) & 1);
}

static void rc_dist(RangeEnc *e, int d, int len) {
    int ps = len - 2 < 3 ? len - 2 : 3;
    int sl = dist_slot(d);
    rc_tree(e, P_POS_SLOT + ps * 64, 6, sl, 0);
    if (sl >= 4) {
        int ft = (sl >> 1) - 1;
        int bs = (2 | (sl & 1)) << ft;
        int rem = d - bs;
        if (sl < 14) {
            rc_tree(e, P_SPEC_POS + bs - sl, ft, rem, 1);
        } else {
            rc_direct(e, rem >> 4, ft - 4);
            rc_tree(e, P_ALIGN, 4, rem & 15, 1);
        }
    }
}

static void rc_lit(RangeEnc *e, int sym, int prev, int state, int mbyte) {
    int base = P_LIT + (prev >> 6) * 768;
    int ctx = 1;
    int offs = state >= 7 ? 256 : 0;
    for (int k = 7; k >= 0; k--) {
        int bit = (sym >> k) & 1;
        if (offs != 0) {
            int mb = (mbyte >> k) & 1;
            rc_bit(e, base + ((1 + mb) << 8) + ctx, bit);
            if (bit != mb) {
                offs = 0;
            }
        } else {
            rc_bit(e, base + ctx, bit);
        }
        ctx = (ctx << 1) | bit;
    }
}

typedef struct {
    int lits;
    int matches;
    int reps;
    int sreps;
    int bt_steps;
} EncStats;

static EncStats lzma_encode(const int *src, RangeEnc *e) {
    int head[HASH4_SIZE];
    int son[WIN_SIZE * 2];
    for (int i = 0; i < HASH4_SIZE; i++) {
        head[i] = -1;
    }
    for (int i = 0; i < WIN_SIZE * 2; i++) {
        son[i] = -1;
    }
    rc_init(e);
    EncStats st = {0, 0, 0, 0, 0};
    int reps[4] = {0, 0, 0, 0};
    int state = 0;
    int pos = 0;

    while (pos < BLOCK_SIZE) {
        int ps = pos & 3;
        BtRes bt = bt4_step(src, head, son, pos, MAX_DEPTH);
        st.bt_steps += bt.steps;

        int rep_len = 0;
        int rep_idx = 0;
        for (int ri = 0; ri < 4; ri++) {
            int p_ref = pos - reps[ri] - 1;
            if (p_ref >= 0) {
                int rl = 0;
                while (rl < MAX_MATCH && pos + rl < BLOCK_SIZE && src[p_ref + rl] == src[pos + rl]) {
                    rl++;
                }
                if (rl > rep_len) {
                    rep_len = rl;
                    rep_idx = ri;
                }
            }
        }

        if (rep_len >= 2 && (rep_len + 1 >= bt.best_len || bt.best_len < MIN_MATCH)) {
            rc_bit(e, P_IS_MATCH + state * 4 + ps, 1);
            rc_bit(e, P_IS_REP + state, 1);
            if (rep_idx == 0) {
                rc_bit(e, P_IS_REP_G0 + state, 0);
                rc_bit(e, P_IS_REP0_LONG + state * 4 + ps, 1);
            } else {
                rc_bit(e, P_IS_REP_G0 + state, 1);
                if (rep_idx == 1) {
                    rc_bit(e, P_IS_REP_G1 + state, 0);
                    int tmp = reps[1];
                    reps[1] = reps[0];
                    reps[0] = tmp;
                } else {
                    rc_bit(e, P_IS_REP_G1 + state, 1);
                    if (rep_idx == 2) {
                        rc_bit(e, P_IS_REP_G2 + state, 0);
                        int tmp = reps[2];
                        reps[2] = reps[1];
                        reps[1] = reps[0];
                        reps[0] = tmp;
                    } else {
                        rc_bit(e, P_IS_REP_G2 + state, 1);
                        int tmp = reps[3];
                        reps[3] = reps[2];
                        reps[2] = reps[1];
                        reps[1] = reps[0];
                        reps[0] = tmp;
                    }
                }
            }
            rc_len(e, P_REP_LEN, rep_len, ps);
            state = state < 7 ? 8 : 11;
            st.reps++;
            for (int k = 1; k < rep_len; k++) {
                BtRes sk = bt4_step(src, head, son, pos + k, SKIP_DEPTH);
                st.bt_steps += sk.steps;
            }
            pos += rep_len;
        } else if (bt.best_len >= MIN_MATCH) {
            rc_bit(e, P_IS_MATCH + state * 4 + ps, 1);
            rc_bit(e, P_IS_REP + state, 0);
            rc_len(e, P_MATCH_LEN, bt.best_len, ps);
            rc_dist(e, bt.best_dist, bt.best_len);
            reps[3] = reps[2];
            reps[2] = reps[1];
            reps[1] = reps[0];
            reps[0] = bt.best_dist;
            state = state < 7 ? 7 : 10;
            st.matches++;
            for (int k = 1; k < bt.best_len; k++) {
                BtRes sk = bt4_step(src, head, son, pos + k, SKIP_DEPTH);
                st.bt_steps += sk.steps;
            }
            pos += bt.best_len;
        } else if (pos - reps[0] - 1 >= 0 && src[pos] == src[pos - reps[0] - 1]) {
            rc_bit(e, P_IS_MATCH + state * 4 + ps, 1);
            rc_bit(e, P_IS_REP + state, 1);
            rc_bit(e, P_IS_REP_G0 + state, 0);
            rc_bit(e, P_IS_REP0_LONG + state * 4 + ps, 0);
            state = state < 7 ? 9 : 11;
            st.sreps++;
            pos++;
        } else {
            rc_bit(e, P_IS_MATCH + state * 4 + ps, 0);
            int prev = pos > 0 ? src[pos - 1] : 0;
            int mb = (state >= 7 && pos - reps[0] - 1 >= 0) ? src[pos - reps[0] - 1] : 0;
            rc_lit(e, src[pos], prev, state, mb);
            state = state < 4 ? 0 : (state < 10 ? state - 3 : state - 6);
            st.lits++;
            pos++;
        }
    }
    for (int f = 0; f < 5; f++) {
        rc_shift(e);
    }
    return st;
}

typedef struct {
    uint32_t rg;
    uint32_t cd;
    int ip;
    const int *in;
    int in_len;
    int pr[PROBS_LEN];
} RangeDec;

static int rd_next(RangeDec *d) {
    if (d->ip < d->in_len) {
        return d->in[d->ip++];
    }
    d->ip++;
    return 0;
}

static void rd_init(RangeDec *d, const int *in, int in_len) {
    d->rg = 0xFFFFFFFFu;
    d->cd = 0;
    d->ip = 1;
    d->in = in;
    d->in_len = in_len;
    for (int i = 0; i < 4; i++) {
        d->cd = (d->cd << 8) | (uint32_t)rd_next(d);
    }
    for (int i = 0; i < PROBS_LEN; i++) {
        d->pr[i] = PROB_INIT;
    }
}

static int rd_bit(RangeDec *d, int pi) {
    int p = d->pr[pi];
    uint32_t bd = (d->rg >> 11) * (uint32_t)p;
    int bit;
    if (d->cd < bd) {
        d->rg = bd;
        d->pr[pi] = p + ((PROB_MAX - p) >> MOVE_BITS);
        bit = 0;
    } else {
        d->rg -= bd;
        d->cd -= bd;
        d->pr[pi] = p - (p >> MOVE_BITS);
        bit = 1;
    }
    if (d->rg < (uint32_t)TOP_MASK) {
        d->rg <<= 8;
        d->cd = (d->cd << 8) | (uint32_t)rd_next(d);
    }
    return bit;
}

static int rd_direct(RangeDec *d, int nb) {
    int v = 0;
    for (int i = 0; i < nb; i++) {
        d->rg >>= 1;
        int bit = d->cd >= d->rg ? 1 : 0;
        if (bit != 0) {
            d->cd -= d->rg;
        }
        v = (v << 1) | bit;
        if (d->rg < (uint32_t)TOP_MASK) {
            d->rg <<= 8;
            d->cd = (d->cd << 8) | (uint32_t)rd_next(d);
        }
    }
    return v;
}

static int rd_tree(RangeDec *d, int base, int nb, int rev) {
    int m = 1;
    int sym = 0;
    for (int k = 0; k < nb; k++) {
        int bit = rd_bit(d, base + m);
        m = (m << 1) | bit;
        if (rev) {
            sym |= bit << k;
        }
    }
    return rev ? sym : (m - (1 << nb));
}

static int rd_len(RangeDec *d, int base, int ps) {
    if (rd_bit(d, base) == 0) {
        return 2 + rd_tree(d, base + 2 + ps * 8, 3, 0);
    }
    if (rd_bit(d, base + 1) == 0) {
        return 10 + rd_tree(d, base + 34 + ps * 8, 3, 0);
    }
    return 18 + rd_tree(d, base + 66, 8, 0);
}

static int rd_dist(RangeDec *d, int len) {
    int ps = len - 2 < 3 ? len - 2 : 3;
    int sl = rd_tree(d, P_POS_SLOT + ps * 64, 6, 0);
    if (sl < 4) {
        return sl;
    }
    int ft = (sl >> 1) - 1;
    int bs = (2 | (sl & 1)) << ft;
    if (sl < 14) {
        return bs + rd_tree(d, P_SPEC_POS + bs - sl, ft, 1);
    }
    int hi = rd_direct(d, ft - 4) << 4;
    int lo = rd_tree(d, P_ALIGN, 4, 1);
    return bs + hi + lo;
}

static int rd_lit(RangeDec *d, int prev, int state, int mbyte) {
    int base = P_LIT + (prev >> 6) * 768;
    int ctx = 1;
    int offs = state >= 7 ? 256 : 0;
    for (int k = 7; k >= 0; k--) {
        int bit;
        if (offs != 0) {
            int mb = (mbyte >> k) & 1;
            bit = rd_bit(d, base + ((1 + mb) << 8) + ctx);
            if (bit != mb) {
                offs = 0;
            }
        } else {
            bit = rd_bit(d, base + ctx);
        }
        ctx = (ctx << 1) | bit;
    }
    return ctx - 256;
}

static int lzma_decode(const int *in, int in_len, int *out) {
    RangeDec d;
    rd_init(&d, in, in_len);
    int reps[4] = {0, 0, 0, 0};
    int state = 0;
    int pos = 0;
    while (pos < BLOCK_SIZE) {
        int ps = pos & 3;
        if (rd_bit(&d, P_IS_MATCH + state * 4 + ps) == 0) {
            int prev = pos > 0 ? out[pos - 1] : 0;
            int mb = (state >= 7 && pos - reps[0] - 1 >= 0) ? out[pos - reps[0] - 1] : 0;
            out[pos++] = rd_lit(&d, prev, state, mb);
            state = state < 4 ? 0 : (state < 10 ? state - 3 : state - 6);
        } else if (rd_bit(&d, P_IS_REP + state) == 0) {
            int len = rd_len(&d, P_MATCH_LEN, ps);
            int dist = rd_dist(&d, len);
            reps[3] = reps[2];
            reps[2] = reps[1];
            reps[1] = reps[0];
            reps[0] = dist;
            state = state < 7 ? 7 : 10;
            for (int k = 0; k < len && pos < BLOCK_SIZE; k++) {
                out[pos] = out[pos - dist - 1];
                pos++;
            }
        } else {
            int is_srep = 0;
            if (rd_bit(&d, P_IS_REP_G0 + state) == 0) {
                if (rd_bit(&d, P_IS_REP0_LONG + state * 4 + ps) == 0) {
                    state = state < 7 ? 9 : 11;
                    out[pos] = out[pos - reps[0] - 1];
                    pos++;
                    is_srep = 1;
                }
            } else {
                int dist;
                if (rd_bit(&d, P_IS_REP_G1 + state) == 0) {
                    dist = reps[1];
                } else {
                    if (rd_bit(&d, P_IS_REP_G2 + state) == 0) {
                        dist = reps[2];
                    } else {
                        dist = reps[3];
                        reps[3] = reps[2];
                    }
                    reps[2] = reps[1];
                }
                reps[1] = reps[0];
                reps[0] = dist;
            }
            if (!is_srep) {
                int len = rd_len(&d, P_REP_LEN, ps);
                state = state < 7 ? 8 : 11;
                int dist = reps[0];
                for (int k = 0; k < len && pos < BLOCK_SIZE; k++) {
                    out[pos] = out[pos - dist - 1];
                    pos++;
                }
            }
        }
    }
    return pos;
}

static int parse_scale(const char *s) {
    if (s == NULL || *s == '\0') {
        return 1;
    }
    int acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9') {
            return 1;
        }
        int d = s[i] - '0';
        if (acc * 10 + d > 1000000) {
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
    int64_t comp_bytes = 0;
    int64_t lits = 0;
    int64_t matches = 0;
    int64_t reps = 0;
    int64_t sreps = 0;
    int64_t bt_steps = 0;
    uint64_t fnv = FNV_OFFSET;

    for (int blk = 0; blk < total_blocks; blk++) {
        gen_block(src, blk);
        RangeEnc enc;
        EncStats st = lzma_encode(src, &enc);
        int dec_len = lzma_decode(enc.out.data, enc.out.len, dec);

        int ok = (dec_len == BLOCK_SIZE) ? 1 : 0;
        for (int i = 0; i < BLOCK_SIZE && ok; i++) {
            if (dec[i] != src[i]) {
                ok = 0;
            }
        }
        blocks_ok += ok;
        raw_bytes += BLOCK_SIZE;
        comp_bytes += enc.out.len;
        lits += st.lits;
        matches += st.matches;
        reps += st.reps;
        sreps += st.sreps;
        bt_steps += st.bt_steps;

        fnv = fnv_u32(fnv, (uint32_t)enc.out.len);
        fnv = fnv_u32(fnv, (uint32_t)st.bt_steps);
        for (int i = 0; i < enc.out.len; i++) {
            fnv = fnv_byte(fnv, enc.out.data[i]);
        }
        for (int i = 0; i < dec_len; i++) {
            fnv = fnv_byte(fnv, dec[i]);
        }
        vec_free(&enc.out);
    }

    printf(
        "comp_lzma_range_bt4 scale=%d blocks=%d block_size=%d win_size=%d max_depth=%d\n",
        scale, total_blocks, BLOCK_SIZE, WIN_SIZE, MAX_DEPTH
    );
    printf(
        "result blocks_ok=%d raw_bytes=%lld comp_bytes=%lld lits=%lld matches=%lld "
        "reps=%lld sreps=%lld bt_steps=%lld fnv64=%016llx\n",
        blocks_ok, (long long)raw_bytes, (long long)comp_bytes, (long long)lits,
        (long long)matches, (long long)reps, (long long)sreps, (long long)bt_steps,
        (unsigned long long)fnv
    );
    return 0;
}
