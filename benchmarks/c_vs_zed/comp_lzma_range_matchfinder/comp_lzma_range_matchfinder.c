/*
 * Deterministic LZMA-Style HC4 Hash-Chain Matchfinder + Context-Adaptive Binary Range Coder
 * (Literal / Matched-Literal / Match / Rep0..3 / 3-Tier Length / PosSlot+SpecPos+Align Distance)
 * + Bit-Exact Roundtrip Decoder Benchmark (C99).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    NUM_BLOCKS = 192,
    BLOCK_SIZE = 16384,
    WIN_MASK = 16383,
    HASH2_SIZE = 1024,
    HASH2_MASK = 1023,
    HASH3_SIZE = 4096,
    HASH3_MASK = 4095,
    HASH4_SIZE = 16384,
    HASH4_MASK = 16383,
    MAX_CHAIN = 24,
    NICE_LEN = 48,
    MAX_MATCH_LEN = 273,
    PROB_INIT = 1024,
    K_TOP_VALUE = 16777216,
    PB_MASK = 3,
    NUM_STATES = 12,
    P_IS_MATCH = 0,
    P_IS_REP = 48,
    P_IS_REP_G0 = 60,
    P_IS_REP_G1 = 72,
    P_IS_REP_G2 = 84,
    P_IS_REP0_LONG = 96,
    P_POS_SLOT = 144,
    P_SPEC_POS = 400,
    P_ALIGN = 515,
    P_MATCH_LEN = 531,
    P_REP_LEN = 853,
    P_LITERAL = 1175,
    NUM_PROBS = 7319
};

static const uint8_t MOTIF_TBL[8][16] = {
    {'L', 'Z', 'M', 'A', '_', 'H', 'C', '4', '_', 'B', 'L', 'O', 'C', 'K', ':', '0'},
    {'t', 'i', 'm', 'e', '=', '2', '0', '2', '6', '-', '1', '2', '-', '2', '5', ' '},
    {'s', 't', 'a', 't', 'u', 's', '=', 'O', 'K', ' ', 'l', 'a', 't', '=', '1', '2'},
    {'n', 'o', 'd', 'e', '=', 'u', 's', '-', 'w', 'e', 's', 't', '-', '0', '1', ';'},
    {0x5A, 0xED, 0x00, 0x01, 0x10, 0x20, 0x30, 0x40, 0x7F, 0x80, 0xFE, 0xFF, 0x11, 0x22, 0x33, 0x44},
    {0xAA, 0x55, 0xAA, 0x55, 0x0F, 0xF0, 0x0F, 0xF0, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08},
    {'r', 'a', 'n', 'g', 'e', '_', 'c', 'o', 'd', 'e', 'r', '_', 'b', 'i', 't', 's'},
    {'m', 'a', 't', 'c', 'h', '_', 'f', 'i', 'n', 'd', 'e', 'r', '_', 'h', 'c', '4'}
};

typedef struct {
    uint32_t hi;
    uint32_t lo;
} U64;

static U64 fnv_init(void) {
    U64 h = {3421674724u, 2216829733u};
    return h;
}

static U64 fnv_byte(U64 h, uint32_t b) {
    uint64_t x = (uint64_t)(h.lo ^ (b & 255u));
    uint64_t p = x * 435u;
    uint64_t nh = ((uint64_t)h.hi * 435u + (p >> 32) + ((x & 16777215u) << 8)) & 0xFFFFFFFFu;
    U64 out = {(uint32_t)nh, (uint32_t)(p & 0xFFFFFFFFu)};
    return out;
}

static uint32_t next_rng(uint32_t s) {
    return (uint32_t)(((uint64_t)(s & 0x7FFFFFFFu) * 1103515245u + 12345u) & 0x7FFFFFFFu);
}

static uint32_t hash2(const uint8_t *src, int p) {
    uint32_t v = (uint32_t)src[p] | ((uint32_t)src[p + 1] << 8);
    return ((v * 40503u) >> 6) & HASH2_MASK;
}

static uint32_t hash3(const uint8_t *src, int p) {
    uint32_t lo = (uint32_t)src[p] | ((uint32_t)src[p + 1] << 8);
    uint32_t b2 = (uint32_t)src[p + 2];
    return (((lo * 40503u) ^ (b2 * 51349u)) >> 4) & HASH3_MASK;
}

static uint32_t hash4(const uint8_t *src, int p) {
    uint32_t lo = (uint32_t)src[p] | ((uint32_t)src[p + 1] << 8);
    uint32_t hi = (uint32_t)src[p + 2] | ((uint32_t)src[p + 3] << 8);
    return (((lo * 40503u) ^ (hi * 51349u)) + (lo >> 3) + (hi << 2)) & HASH4_MASK;
}

static void gen_block(int blk, uint8_t *dst) {
    uint32_t rng = next_rng((uint32_t)(1513951796u + (uint32_t)blk * 26544357u));
    int regime = blk & 3;
    int pos = 0;
    while (pos < BLOCK_SIZE) {
        rng = next_rng(rng);
        int sel = (int)((rng >> 16) & 15u);
        if (regime == 0) {
            if (sel < 9) {
                int mid = (int)((rng >> 12) & 3u);
                for (int k = 0; k < 16 && pos < BLOCK_SIZE; k++) {
                    dst[pos++] = MOTIF_TBL[mid][k];
                }
                if (pos + 4 <= BLOCK_SIZE) {
                    dst[pos++] = (uint8_t)('0' + ((rng >> 4) % 10u));
                    dst[pos++] = (uint8_t)('0' + ((rng >> 8) % 10u));
                    dst[pos++] = (uint8_t)(' ');
                    dst[pos++] = (uint8_t)('\n');
                }
            } else if (sel < 13 && pos >= 64) {
                int dist = 16 + (int)((rng >> 6) & 511u);
                if (dist > pos) dist = pos;
                int len = 6 + (int)((rng >> 20) & 31u);
                for (int k = 0; k < len && pos < BLOCK_SIZE; k++) {
                    dst[pos] = dst[pos - dist];
                    pos++;
                }
            } else {
                dst[pos++] = (uint8_t)(32u + ((rng >> 8) % 95u));
            }
        } else if (regime == 1) {
            if (sel < 6) {
                int mid = 4 + (int)((rng >> 12) & 1u);
                for (int k = 0; k < 16 && pos < BLOCK_SIZE; k++) {
                    dst[pos++] = MOTIF_TBL[mid][k];
                }
            } else if (sel < 11) {
                uint8_t val = (uint8_t)((rng >> 8) & 255u);
                int rlen = 3 + (int)((rng >> 20) & 15u);
                for (int k = 0; k < rlen && pos < BLOCK_SIZE; k++) {
                    dst[pos++] = val;
                }
            } else if (sel < 14 && pos >= 32) {
                int dist = 4 + (int)((rng >> 6) & 255u);
                if (dist > pos) dist = pos;
                int len = 4 + (int)((rng >> 20) & 23u);
                for (int k = 0; k < len && pos < BLOCK_SIZE; k++) {
                    dst[pos] = dst[pos - dist];
                    pos++;
                }
            } else {
                dst[pos++] = (uint8_t)((rng >> 10) & 255u);
            }
        } else if (regime == 2) {
            if (sel < 7) {
                int mid = 6 + (int)((rng >> 12) & 1u);
                for (int k = 0; k < 16 && pos < BLOCK_SIZE; k++) {
                    dst[pos++] = MOTIF_TBL[mid][k];
                }
            } else if (sel < 14 && pos >= 128) {
                int dist = 32 + (int)((rng >> 5) & 4095u);
                if (dist > pos) dist = pos;
                int len = 12 + (int)((rng >> 18) & 127u);
                for (int k = 0; k < len && pos < BLOCK_SIZE; k++) {
                    dst[pos] = dst[pos - dist];
                    pos++;
                }
            } else {
                dst[pos++] = (uint8_t)((rng >> 9) & 63u);
            }
        } else {
            if (sel < 4) {
                int mid = (int)((rng >> 12) & 7u);
                for (int k = 0; k < 16 && pos < BLOCK_SIZE; k++) {
                    dst[pos++] = MOTIF_TBL[mid][k];
                }
            } else if (sel < 9 && pos >= 64) {
                int dist = 8 + (int)((rng >> 6) & 1023u);
                if (dist > pos) dist = pos;
                int len = 3 + (int)((rng >> 20) & 15u);
                for (int k = 0; k < len && pos < BLOCK_SIZE; k++) {
                    dst[pos] = dst[pos - dist];
                    pos++;
                }
            } else {
                uint8_t prev = (pos > 0) ? dst[pos - 1] : 0u;
                dst[pos++] = (uint8_t)((prev + ((rng >> 8) & 31u)) & 255u);
            }
        }
    }
}

/* ---- LZMA State Transitions ---- */
static int st_lit(int s) { return s < 4 ? 0 : (s < 10 ? s - 3 : s - 6); }
static int st_match(int s) { return s < 7 ? 7 : 10; }
static int st_rep(int s) { return s < 7 ? 8 : 11; }
static int st_srep(int s) { return s < 7 ? 9 : 11; }

/* ---- Range Encoder ---- */
typedef struct {
    uint64_t lo;
    uint32_t rg;
    uint32_t cache;
    int cache_sz;
    uint8_t *out;
    int out_len;
    int out_cap;
    int probs[NUM_PROBS];
} RangeEnc;

static void re_push(RangeEnc *e, uint8_t b) {
    if (e->out_len >= e->out_cap) {
        e->out_cap = e->out_cap * 2;
        e->out = (uint8_t *)realloc(e->out, (size_t)e->out_cap);
    }
    e->out[e->out_len++] = b;
}

static void re_shift_low(RangeEnc *e) {
    uint32_t lo32 = (uint32_t)(e->lo & 0xFFFFFFFFu);
    uint32_t hi32 = (uint32_t)(e->lo >> 32);
    if (lo32 < 0xFF000000u || hi32 != 0u) {
        uint32_t tmp = e->cache;
        do {
            re_push(e, (uint8_t)((tmp + hi32) & 255u));
            tmp = 255u;
            e->cache_sz--;
        } while (e->cache_sz != 0);
        e->cache = (lo32 >> 24) & 255u;
    }
    e->cache_sz++;
    e->lo = (uint64_t)(lo32 & 0x00FFFFFFu) << 8;
}

static void re_norm(RangeEnc *e) {
    if (e->rg < K_TOP_VALUE) {
        e->rg <<= 8;
        re_shift_low(e);
    }
}

static void re_bit(RangeEnc *e, int idx, int bit) {
    int p = e->probs[idx];
    uint32_t bound = (e->rg >> 11) * (uint32_t)p;
    if (bit == 0) {
        e->rg = bound;
        e->probs[idx] = p + ((2048 - p) >> 5);
    } else {
        e->lo += (uint64_t)bound;
        e->rg -= bound;
        e->probs[idx] = p - (p >> 5);
    }
    re_norm(e);
}

static void re_direct(RangeEnc *e, uint32_t val, int nbits) {
    for (int i = nbits - 1; i >= 0; i--) {
        e->rg >>= 1;
        if (((val >> i) & 1u) != 0u) {
            e->lo += (uint64_t)e->rg;
        }
        re_norm(e);
    }
}

static void re_tree(RangeEnc *e, int base, int nbits, int sym) {
    int m = 1;
    for (int i = nbits - 1; i >= 0; i--) {
        int b = (sym >> i) & 1;
        re_bit(e, base + m, b);
        m = (m << 1) | b;
    }
}

static void re_rtree(RangeEnc *e, int base, int nbits, int sym) {
    int m = 1;
    for (int i = 0; i < nbits; i++) {
        int b = (sym >> i) & 1;
        re_bit(e, base + m, b);
        m = (m << 1) | b;
    }
}

static void re_lit(RangeEnc *e, int prev_byte, int st, int sym, int match_byte) {
    int base = P_LITERAL + ((prev_byte >> 5) & 7) * 768;
    int m = 1;
    int matched = (st >= 7);
    int mb = match_byte;
    for (int i = 7; i >= 0; i--) {
        int b = (sym >> i) & 1;
        if (matched) {
            int mbit = (mb >> 7) & 1;
            mb = (mb << 1) & 255;
            re_bit(e, base + ((1 + mbit) << 8) + m, b);
            if (mbit != b) matched = 0;
        } else {
            re_bit(e, base + m, b);
        }
        m = (m << 1) | b;
    }
}

static void re_len(RangeEnc *e, int base, int len, int ps) {
    int l = len - 2;
    if (l < 8) {
        re_bit(e, base, 0);
        re_tree(e, base + 2 + ps * 8, 3, l);
    } else if (l < 16) {
        re_bit(e, base, 1);
        re_bit(e, base + 1, 0);
        re_tree(e, base + 34 + ps * 8, 3, l - 8);
    } else {
        re_bit(e, base, 1);
        re_bit(e, base + 1, 1);
        re_tree(e, base + 66, 8, l - 16);
    }
}

static int get_pos_slot(int dist) {
    if (dist < 4) return dist;
    int d = dist;
    int bit = 0;
    while (d >= 4) {
        d >>= 1;
        bit++;
    }
    return (bit + 1) * 2 + (d & 1);
}

static void re_dist(RangeEnc *e, int dist, int len) {
    int lps = (len - 2 < 3) ? (len - 2) : 3;
    int slot = get_pos_slot(dist);
    re_tree(e, P_POS_SLOT + lps * 64, 6, slot);
    if (slot >= 4) {
        int fbits = (slot >> 1) - 1;
        int base = (2 | (slot & 1)) << fbits;
        int rem = dist - base;
        if (slot < 14) {
            re_rtree(e, P_SPEC_POS + base - slot - 1, fbits, rem);
        } else {
            re_direct(e, (uint32_t)(rem >> 4), fbits - 4);
            re_rtree(e, P_ALIGN, 4, rem & 15);
        }
    }
}

/* ---- HC4 Hash-Chain Matchfinder ---- */
typedef struct {
    int head2[HASH2_SIZE];
    int head3[HASH3_SIZE];
    int head4[HASH4_SIZE];
    int prev[BLOCK_SIZE];
    int chain_steps;
} Hc4Mf;

static void hc4_init(Hc4Mf *mf) {
    for (int i = 0; i < HASH2_SIZE; i++) mf->head2[i] = -1;
    for (int i = 0; i < HASH3_SIZE; i++) mf->head3[i] = -1;
    for (int i = 0; i < HASH4_SIZE; i++) mf->head4[i] = -1;
    for (int i = 0; i < BLOCK_SIZE; i++) mf->prev[i] = -1;
    mf->chain_steps = 0;
}

static void hc4_insert(Hc4Mf *mf, const uint8_t *src, int pos) {
    if (pos + 2 <= BLOCK_SIZE) mf->head2[hash2(src, pos)] = pos;
    if (pos + 3 <= BLOCK_SIZE) mf->head3[hash3(src, pos)] = pos;
    if (pos + 4 <= BLOCK_SIZE) {
        uint32_t h = hash4(src, pos);
        mf->prev[pos & WIN_MASK] = mf->head4[h];
        mf->head4[h] = pos;
    }
}

static int match_len_at(const uint8_t *src, int a, int b, int max_len) {
    int k = 0;
    while (k < max_len && src[a + k] == src[b + k]) k++;
    return k;
}

typedef struct {
    int best_len;
    int best_dist;
} MatchCand;

static MatchCand hc4_probe(Hc4Mf *mf, const uint8_t *src, int pos, int max_len) {
    MatchCand res = {0, 0};
    int cur2 = (pos + 2 <= BLOCK_SIZE) ? mf->head2[hash2(src, pos)] : -1;
    int cur3 = (pos + 3 <= BLOCK_SIZE) ? mf->head3[hash3(src, pos)] : -1;
    int cur4 = (pos + 4 <= BLOCK_SIZE) ? mf->head4[hash4(src, pos)] : -1;

    if (cur2 >= 0 && cur2 < pos && pos - cur2 <= WIN_MASK && max_len >= 2) {
        if (src[cur2] == src[pos] && src[cur2 + 1] == src[pos + 1]) {
            int l = match_len_at(src, cur2, pos, max_len);
            if (l > res.best_len) {
                res.best_len = l;
                res.best_dist = pos - cur2 - 1;
            }
        }
    }
    if (cur3 >= 0 && cur3 < pos && pos - cur3 <= WIN_MASK && max_len >= 3) {
        if (src[cur3] == src[pos] && src[cur3 + 1] == src[pos + 1] && src[cur3 + 2] == src[pos + 2]) {
            int l = match_len_at(src, cur3, pos, max_len);
            if (l > res.best_len) {
                res.best_len = l;
                res.best_dist = pos - cur3 - 1;
            }
        }
    }
    int cur = cur4;
    int steps = 0;
    while (cur >= 0 && cur < pos && steps < MAX_CHAIN && res.best_len < NICE_LEN && res.best_len < max_len) {
        int d = pos - cur;
        if (d > WIN_MASK) break;
        steps++;
        if (max_len >= 4 && src[cur + res.best_len] == src[pos + res.best_len] && src[cur] == src[pos]) {
            int l = match_len_at(src, cur, pos, max_len);
            if (l > res.best_len) {
                res.best_len = l;
                res.best_dist = d - 1;
            }
        }
        cur = mf->prev[cur & WIN_MASK];
    }
    mf->chain_steps += steps;
    return res;
}

typedef struct {
    int lits;
    int matches;
    int reps;
    int sreps;
    int lazy_wins;
    int chain_steps;
} EncStats;

static void encode_block(const uint8_t *src, RangeEnc *e, EncStats *stats) {
    e->lo = 0;
    e->rg = 0xFFFFFFFFu;
    e->cache = 0;
    e->cache_sz = 1;
    e->out_len = 0;
    for (int i = 0; i < NUM_PROBS; i++) e->probs[i] = PROB_INIT;

    Hc4Mf mf;
    hc4_init(&mf);

    int st = 0;
    int r0 = 0, r1 = 0, r2 = 0, r3 = 0;
    int pos = 0;

    while (pos < BLOCK_SIZE) {
        int ps = pos & PB_MASK;
        int rem = BLOCK_SIZE - pos;
        int max_len = (rem < MAX_MATCH_LEN) ? rem : MAX_MATCH_LEN;

        int reps[4] = {r0, r1, r2, r3};
        int best_rep_idx = -1;
        int best_rep_len = 0;
        for (int ri = 0; ri < 4; ri++) {
            int d = reps[ri] + 1;
            if (d <= pos) {
                int l = match_len_at(src, pos - d, pos, max_len);
                if (l > best_rep_len) {
                    best_rep_len = l;
                    best_rep_idx = ri;
                }
            }
        }

        MatchCand mc = hc4_probe(&mf, src, pos, max_len);
        hc4_insert(&mf, src, pos);

        int chosen_kind = 0; /* 0=lit, 1=srep, 2=rep, 3=match */
        int chosen_len = 1;
        int chosen_dist = 0;
        int chosen_ri = 0;

        if (best_rep_len >= 2 && (best_rep_len >= mc.best_len || best_rep_len >= NICE_LEN)) {
            chosen_kind = 2;
            chosen_len = best_rep_len;
            chosen_ri = best_rep_idx;
        } else if (mc.best_len >= 3 || (mc.best_len == 2 && mc.best_dist < 64)) {
            int take_lazy = 0;
            if (mc.best_len < NICE_LEN && pos + 1 < BLOCK_SIZE) {
                int rem1 = BLOCK_SIZE - (pos + 1);
                int ml1 = (rem1 < MAX_MATCH_LEN) ? rem1 : MAX_MATCH_LEN;
                MatchCand mc1 = hc4_probe(&mf, src, pos + 1, ml1);
                if (mc1.best_len > mc.best_len + 1) {
                    take_lazy = 1;
                }
            }
            if (take_lazy) {
                stats->lazy_wins++;
                int prev_b = (pos > 0) ? (int)src[pos - 1] : 0;
                int mb = (pos - r0 - 1 >= 0) ? (int)src[pos - r0 - 1] : 0;
                re_bit(e, P_IS_MATCH + st * 4 + ps, 0);
                re_lit(e, prev_b, st, (int)src[pos], mb);
                st = st_lit(st);
                stats->lits++;
                pos++;
                continue;
            }
            chosen_kind = 3;
            chosen_len = mc.best_len;
            chosen_dist = mc.best_dist;
        } else if (best_rep_len == 1 && best_rep_idx == 0) {
            chosen_kind = 1;
            chosen_len = 1;
        }

        if (chosen_kind == 0) {
            int prev_b = (pos > 0) ? (int)src[pos - 1] : 0;
            int mb = (pos - r0 - 1 >= 0) ? (int)src[pos - r0 - 1] : 0;
            re_bit(e, P_IS_MATCH + st * 4 + ps, 0);
            re_lit(e, prev_b, st, (int)src[pos], mb);
            st = st_lit(st);
            stats->lits++;
            pos++;
        } else if (chosen_kind == 1) {
            re_bit(e, P_IS_MATCH + st * 4 + ps, 1);
            re_bit(e, P_IS_REP + st, 1);
            re_bit(e, P_IS_REP_G0 + st, 0);
            re_bit(e, P_IS_REP0_LONG + st * 4 + ps, 0);
            st = st_srep(st);
            stats->sreps++;
            pos++;
        } else if (chosen_kind == 2) {
            re_bit(e, P_IS_MATCH + st * 4 + ps, 1);
            re_bit(e, P_IS_REP + st, 1);
            if (chosen_ri == 0) {
                re_bit(e, P_IS_REP_G0 + st, 0);
                re_bit(e, P_IS_REP0_LONG + st * 4 + ps, 1);
            } else {
                re_bit(e, P_IS_REP_G0 + st, 1);
                if (chosen_ri == 1) {
                    re_bit(e, P_IS_REP_G1 + st, 0);
                    int tmp = r1;
                    r1 = r0;
                    r0 = tmp;
                } else {
                    re_bit(e, P_IS_REP_G1 + st, 1);
                    if (chosen_ri == 2) {
                        re_bit(e, P_IS_REP_G2 + st, 0);
                        int tmp = r2;
                        r2 = r1;
                        r1 = r0;
                        r0 = tmp;
                    } else {
                        re_bit(e, P_IS_REP_G2 + st, 1);
                        int tmp = r3;
                        r3 = r2;
                        r2 = r1;
                        r1 = r0;
                        r0 = tmp;
                    }
                }
            }
            re_len(e, P_REP_LEN, chosen_len, ps);
            st = st_rep(st);
            stats->reps++;
            for (int k = 1; k < chosen_len; k++) hc4_insert(&mf, src, pos + k);
            pos += chosen_len;
        } else {
            re_bit(e, P_IS_MATCH + st * 4 + ps, 1);
            re_bit(e, P_IS_REP + st, 0);
            re_len(e, P_MATCH_LEN, chosen_len, ps);
            re_dist(e, chosen_dist, chosen_len);
            r3 = r2;
            r2 = r1;
            r1 = r0;
            r0 = chosen_dist;
            st = st_match(st);
            stats->matches++;
            for (int k = 1; k < chosen_len; k++) hc4_insert(&mf, src, pos + k);
            pos += chosen_len;
        }
    }
    for (int i = 0; i < 5; i++) re_shift_low(e);
    stats->chain_steps += mf.chain_steps;
}

/* ---- Range Decoder ---- */
typedef struct {
    uint32_t rg;
    uint32_t cd;
    const uint8_t *in;
    int in_pos;
    int in_len;
    int probs[NUM_PROBS];
} RangeDec;

static uint32_t rd_byte(RangeDec *d) {
    if (d->in_pos < d->in_len) return (uint32_t)d->in[d->in_pos++];
    return 0u;
}

static void rd_norm(RangeDec *d) {
    if (d->rg < K_TOP_VALUE) {
        d->rg <<= 8;
        d->cd = (d->cd << 8) | rd_byte(d);
    }
}

static int rd_bit(RangeDec *d, int idx) {
    int p = d->probs[idx];
    uint32_t bound = (d->rg >> 11) * (uint32_t)p;
    int bit;
    if (d->cd < bound) {
        d->rg = bound;
        d->probs[idx] = p + ((2048 - p) >> 5);
        bit = 0;
    } else {
        d->rg -= bound;
        d->cd -= bound;
        d->probs[idx] = p - (p >> 5);
        bit = 1;
    }
    rd_norm(d);
    return bit;
}

static int rd_direct(RangeDec *d, int nbits) {
    int res = 0;
    for (int i = 0; i < nbits; i++) {
        d->rg >>= 1;
        int bit = 0;
        if (d->cd >= d->rg) {
            d->cd -= d->rg;
            bit = 1;
        }
        res = (res << 1) | bit;
        rd_norm(d);
    }
    return res;
}

static int rd_tree(RangeDec *d, int base, int nbits) {
    int m = 1;
    for (int i = 0; i < nbits; i++) {
        m = (m << 1) | rd_bit(d, base + m);
    }
    return m - (1 << nbits);
}

static int rd_rtree(RangeDec *d, int base, int nbits) {
    int m = 1;
    int sym = 0;
    for (int i = 0; i < nbits; i++) {
        int b = rd_bit(d, base + m);
        m = (m << 1) | b;
        sym |= (b << i);
    }
    return sym;
}

static int rd_lit(RangeDec *d, int prev_byte, int st, int match_byte) {
    int base = P_LITERAL + ((prev_byte >> 5) & 7) * 768;
    int m = 1;
    int matched = (st >= 7);
    int mb = match_byte;
    for (int i = 0; i < 8; i++) {
        int b;
        if (matched) {
            int mbit = (mb >> 7) & 1;
            mb = (mb << 1) & 255;
            b = rd_bit(d, base + ((1 + mbit) << 8) + m);
            if (mbit != b) matched = 0;
        } else {
            b = rd_bit(d, base + m);
        }
        m = (m << 1) | b;
    }
    return m - 256;
}

static int rd_len(RangeDec *d, int base, int ps) {
    if (rd_bit(d, base) == 0) {
        return 2 + rd_tree(d, base + 2 + ps * 8, 3);
    }
    if (rd_bit(d, base + 1) == 0) {
        return 10 + rd_tree(d, base + 34 + ps * 8, 3);
    }
    return 18 + rd_tree(d, base + 66, 8);
}

static int rd_dist(RangeDec *d, int len) {
    int lps = (len - 2 < 3) ? (len - 2) : 3;
    int slot = rd_tree(d, P_POS_SLOT + lps * 64, 6);
    if (slot < 4) return slot;
    int fbits = (slot >> 1) - 1;
    int base = (2 | (slot & 1)) << fbits;
    if (slot < 14) {
        return base + rd_rtree(d, P_SPEC_POS + base - slot - 1, fbits);
    }
    int hi = rd_direct(d, fbits - 4) << 4;
    int lo = rd_rtree(d, P_ALIGN, 4);
    return base + hi + lo;
}

static void decode_block(const uint8_t *comp, int comp_len, uint8_t *dst) {
    RangeDec d;
    d.rg = 0xFFFFFFFFu;
    d.cd = 0u;
    d.in = comp;
    d.in_pos = 0;
    d.in_len = comp_len;
    for (int i = 0; i < NUM_PROBS; i++) d.probs[i] = PROB_INIT;
    for (int i = 0; i < 5; i++) d.cd = (d.cd << 8) | rd_byte(&d);

    int st = 0;
    int r0 = 0, r1 = 0, r2 = 0, r3 = 0;
    int pos = 0;

    while (pos < BLOCK_SIZE) {
        int ps = pos & PB_MASK;
        if (rd_bit(&d, P_IS_MATCH + st * 4 + ps) == 0) {
            int prev_b = (pos > 0) ? (int)dst[pos - 1] : 0;
            int mb = (pos - r0 - 1 >= 0) ? (int)dst[pos - r0 - 1] : 0;
            dst[pos++] = (uint8_t)rd_lit(&d, prev_b, st, mb);
            st = st_lit(st);
        } else {
            int len;
            if (rd_bit(&d, P_IS_REP + st) == 1) {
                if (rd_bit(&d, P_IS_REP_G0 + st) == 0) {
                    if (rd_bit(&d, P_IS_REP0_LONG + st * 4 + ps) == 0) {
                        dst[pos] = dst[pos - r0 - 1];
                        pos++;
                        st = st_srep(st);
                        continue;
                    }
                } else {
                    int dist;
                    if (rd_bit(&d, P_IS_REP_G1 + st) == 0) {
                        dist = r1;
                    } else {
                        if (rd_bit(&d, P_IS_REP_G2 + st) == 0) {
                            dist = r2;
                        } else {
                            dist = r3;
                            r3 = r2;
                        }
                        r2 = r1;
                    }
                    r1 = r0;
                    r0 = dist;
                }
                len = rd_len(&d, P_REP_LEN, ps);
                st = st_rep(st);
            } else {
                len = rd_len(&d, P_MATCH_LEN, ps);
                int dist = rd_dist(&d, len);
                r3 = r2;
                r2 = r1;
                r1 = r0;
                r0 = dist;
                st = st_match(st);
            }
            for (int k = 0; k < len && pos < BLOCK_SIZE; k++) {
                dst[pos] = dst[pos - r0 - 1];
                pos++;
            }
        }
    }
}

int main(void) {
    uint8_t raw[BLOCK_SIZE];
    uint8_t dec[BLOCK_SIZE];
    RangeEnc enc;
    enc.out_cap = BLOCK_SIZE * 2;
    enc.out = (uint8_t *)malloc((size_t)enc.out_cap);

    EncStats stats = {0, 0, 0, 0, 0, 0};
    U64 raw_fnv = fnv_init();
    U64 comp_fnv = fnv_init();
    U64 dec_fnv = fnv_init();
    int64_t comp_bytes = 0;
    int mismatches = 0;

    for (int blk = 0; blk < NUM_BLOCKS; blk++) {
        gen_block(blk, raw);
        for (int i = 0; i < BLOCK_SIZE; i++) raw_fnv = fnv_byte(raw_fnv, raw[i]);

        encode_block(raw, &enc, &stats);
        comp_bytes += enc.out_len;
        for (int i = 0; i < enc.out_len; i++) comp_fnv = fnv_byte(comp_fnv, enc.out[i]);

        decode_block(enc.out, enc.out_len, dec);
        for (int i = 0; i < BLOCK_SIZE; i++) {
            dec_fnv = fnv_byte(dec_fnv, dec[i]);
            if (dec[i] != raw[i]) mismatches++;
        }
    }

    free(enc.out);
    int rt_ok = (mismatches == 0 && raw_fnv.hi == dec_fnv.hi && raw_fnv.lo == dec_fnv.lo) ? 1 : 0;
    printf(
        "comp_lzma_range_matchfinder blocks=%d raw_bytes=%d comp_bytes=%lld "
        "lits=%d matches=%d reps=%d sreps=%d lazy_wins=%d chain_steps=%d "
        "roundtrip_ok=%d mismatches=%d comp_fnv64=%08x%08x dec_fnv64=%08x%08x\n",
        NUM_BLOCKS,
        NUM_BLOCKS * BLOCK_SIZE,
        (long long)comp_bytes,
        stats.lits,
        stats.matches,
        stats.reps,
        stats.sreps,
        stats.lazy_wins,
        stats.chain_steps,
        rt_ok,
        mismatches,
        comp_fnv.hi,
        comp_fnv.lo,
        dec_fnv.hi,
        dec_fnv.lo
    );
    return rt_ok == 1 ? 0 : 1;
}
