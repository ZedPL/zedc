/*
 * Adaptive Binary Range Coder + Literal/Match LZ Distance Model (LZMA-style)
 * with Full Encode + Decode Bit-Exact Round-Trip Verification (C99).
 *
 * Bit-exact C99 counterpart to `comp_lzma_range_coder.zed`.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BASE_BLOCKS = 24,
    BLOCK_LEN = 16384,
    WINDOW_SIZE = 4096,
    HASH_SIZE = 4096,
    HASH_MASK = 4095,
    MAX_CHAIN = 16,
    MAX_MATCH_LEN = 273,
    MIN_MATCH_LEN = 2,

    PROB_BITS = 11,
    PROB_MAX = 2048,
    PROB_INIT = 1024,
    MOVE_BITS = 5,
    TOP_VALUE = 16777216,

    NUM_STATES = 12,
    NUM_POS_STATES = 4,
    POS_STATE_MASK = 3,

    OFF_IS_MATCH = 0,
    OFF_IS_REP = 48,
    OFF_IS_REP_G0 = 60,
    OFF_IS_REP_G1 = 72,
    OFF_IS_REP_G2 = 84,
    OFF_IS_REP0_LONG = 96,
    OFF_LIT = 144,
    OFF_MATCH_LEN = 6288,
    OFF_REP_LEN = 6610,
    OFF_POS_SLOT = 6932,
    OFF_SPEC_POS = 7188,
    OFF_ALIGN = 7303,
    TOTAL_PROBS = 7319,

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
    uint64_t low;
    uint64_t range;
    int64_t cache;
    int64_t cache_size;
    int64_t out_len;
    int64_t *out;
    int64_t *probs;
} RangeEnc;

typedef struct {
    uint64_t code;
    uint64_t range;
    int64_t in_pos;
    int64_t in_len;
    const int64_t *in_buf;
    int64_t *probs;
} RangeDec;

typedef struct {
    int64_t raw_bytes;
    int64_t comp_bytes;
    int64_t literals;
    int64_t matches;
    int64_t reps;
    int64_t short_reps;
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
    for (int k = 0; k < 8; ++k) {
        uint64_t b = (uint64_t)((v >> (k * 8)) & 255);
        uint64_t x = h.lo ^ b;
        uint64_t nh = (h.hi * 435ULL + ((x * 435ULL) >> 32) + (x & 16777215ULL) * 256ULL) & M32;
        h.hi = nh;
        h.lo = (x * 435ULL) & M32;
    }
    return h;
}

static int64_t state_update_lit(int64_t st) {
    if (st < 4) return 0;
    if (st < 10) return st - 3;
    return st - 6;
}

static int64_t state_update_match(int64_t st) {
    return (st < 7) ? 7 : 10;
}

static int64_t state_update_rep(int64_t st) {
    return (st < 7) ? 8 : 11;
}

static int64_t state_update_short_rep(int64_t st) {
    return (st < 7) ? 9 : 11;
}

static int64_t len_to_pos_state(int64_t len) {
    int64_t d = len - MIN_MATCH_LEN;
    return (d < 3) ? d : 3;
}

static int64_t get_pos_slot(int64_t dist) {
    if (dist < 4) return dist;
    int64_t n = dist;
    int64_t bit = 0;
    while (n >= 2) {
        n >>= 1;
        bit += 1;
    }
    int64_t second = (dist >> (bit - 1)) & 1;
    return bit * 2 + second;
}

static void enc_shift_low(RangeEnc *rc) {
    uint64_t carry = rc->low >> 32;
    if (rc->low < 4278190080ULL || carry != 0) {
        int64_t temp = rc->cache;
        do {
            rc->out[rc->out_len++] = (temp + (int64_t)carry) & 255;
            temp = 255;
            rc->cache_size -= 1;
        } while (rc->cache_size > 0);
        rc->cache = (int64_t)((rc->low >> 24) & 255ULL);
    }
    rc->cache_size += 1;
    rc->low = (rc->low * 256ULL) & M32;
}

static void enc_bit(RangeEnc *rc, int64_t idx, int64_t bit) {
    int64_t prob = rc->probs[idx];
    uint64_t bound = (rc->range >> PROB_BITS) * (uint64_t)prob;
    if (bit == 0) {
        rc->range = bound;
        rc->probs[idx] = prob + ((PROB_MAX - prob) >> MOVE_BITS);
    } else {
        rc->low += bound;
        rc->range -= bound;
        rc->probs[idx] = prob - (prob >> MOVE_BITS);
    }
    if (rc->range < (uint64_t)TOP_VALUE) {
        rc->range *= 256ULL;
        enc_shift_low(rc);
    }
}

static void enc_direct_bits(RangeEnc *rc, int64_t val, int64_t nbits) {
    for (int64_t i = nbits - 1; i >= 0; --i) {
        rc->range >>= 1;
        if (((val >> i) & 1) != 0) {
            rc->low += rc->range;
        }
        if (rc->range < (uint64_t)TOP_VALUE) {
            rc->range *= 256ULL;
            enc_shift_low(rc);
        }
    }
}

static void enc_bit_tree(RangeEnc *rc, int64_t base, int64_t nbits, int64_t sym) {
    int64_t m = 1;
    for (int64_t i = nbits - 1; i >= 0; --i) {
        int64_t bit = (sym >> i) & 1;
        enc_bit(rc, base + m, bit);
        m = m * 2 + bit;
    }
}

static void enc_rev_bit_tree(RangeEnc *rc, int64_t base, int64_t nbits, int64_t sym) {
    int64_t m = 1;
    int64_t s = sym;
    for (int64_t i = 0; i < nbits; ++i) {
        int64_t bit = s & 1;
        enc_bit(rc, base + m, bit);
        m = m * 2 + bit;
        s >>= 1;
    }
}

static void enc_length(RangeEnc *rc, int64_t base, int64_t pos_state, int64_t len) {
    int64_t v = len - MIN_MATCH_LEN;
    if (v < 8) {
        enc_bit(rc, base, 0);
        enc_bit_tree(rc, base + 2 + pos_state * 8, 3, v);
    } else if (v < 16) {
        enc_bit(rc, base, 1);
        enc_bit(rc, base + 1, 0);
        enc_bit_tree(rc, base + 34 + pos_state * 8, 3, v - 8);
    } else {
        enc_bit(rc, base, 1);
        enc_bit(rc, base + 1, 1);
        enc_bit_tree(rc, base + 66, 8, v - 16);
    }
}

static void enc_literal(RangeEnc *rc, int64_t prev_byte, int64_t state,
                        int64_t match_byte, int64_t sym) {
    int64_t ctx_base = OFF_LIT + ((prev_byte >> 5) & 7) * 768;
    int64_t m = 1;
    if (state >= 7) {
        int64_t mb = match_byte;
        int64_t matched = 1;
        for (int64_t i = 7; i >= 0; --i) {
            int64_t bit = (sym >> i) & 1;
            if (matched) {
                int64_t mbit = (mb >> i) & 1;
                enc_bit(rc, ctx_base + (1 + mbit) * 256 + m, bit);
                if (mbit != bit) {
                    matched = 0;
                }
            } else {
                enc_bit(rc, ctx_base + m, bit);
            }
            m = m * 2 + bit;
        }
    } else {
        for (int64_t i = 7; i >= 0; --i) {
            int64_t bit = (sym >> i) & 1;
            enc_bit(rc, ctx_base + m, bit);
            m = m * 2 + bit;
        }
    }
}

static void enc_distance(RangeEnc *rc, int64_t len, int64_t dist) {
    int64_t ps = len_to_pos_state(len);
    int64_t d = dist - 1;
    int64_t slot = get_pos_slot(d);
    enc_bit_tree(rc, OFF_POS_SLOT + ps * 64, 6, slot);
    if (slot >= 4) {
        int64_t footer = (slot >> 1) - 1;
        int64_t base_val = (2 | (slot & 1)) << footer;
        int64_t rem = d - base_val;
        if (slot < 14) {
            enc_rev_bit_tree(rc, OFF_SPEC_POS + base_val - slot, footer, rem);
        } else {
            enc_direct_bits(rc, rem >> 4, footer - 4);
            enc_rev_bit_tree(rc, OFF_ALIGN, 4, rem & 15);
        }
    }
}

static int64_t dec_read_byte(RangeDec *rd) {
    if (rd->in_pos < rd->in_len) {
        return rd->in_buf[rd->in_pos++];
    }
    return 0;
}

static int64_t dec_bit(RangeDec *rd, int64_t idx) {
    int64_t prob = rd->probs[idx];
    uint64_t bound = (rd->range >> PROB_BITS) * (uint64_t)prob;
    int64_t bit = 0;
    if (rd->code < bound) {
        rd->range = bound;
        rd->probs[idx] = prob + ((PROB_MAX - prob) >> MOVE_BITS);
        bit = 0;
    } else {
        rd->range -= bound;
        rd->code -= bound;
        rd->probs[idx] = prob - (prob >> MOVE_BITS);
        bit = 1;
    }
    if (rd->range < (uint64_t)TOP_VALUE) {
        rd->range *= 256ULL;
        rd->code = (rd->code * 256ULL + (uint64_t)dec_read_byte(rd)) & M32;
    }
    return bit;
}

static int64_t dec_direct_bits(RangeDec *rd, int64_t nbits) {
    int64_t res = 0;
    for (int64_t i = 0; i < nbits; ++i) {
        rd->range >>= 1;
        res *= 2;
        if (rd->code >= rd->range) {
            rd->code -= rd->range;
            res += 1;
        }
        if (rd->range < (uint64_t)TOP_VALUE) {
            rd->range *= 256ULL;
            rd->code = (rd->code * 256ULL + (uint64_t)dec_read_byte(rd)) & M32;
        }
    }
    return res;
}

static int64_t dec_bit_tree(RangeDec *rd, int64_t base, int64_t nbits) {
    int64_t m = 1;
    for (int64_t i = 0; i < nbits; ++i) {
        int64_t bit = dec_bit(rd, base + m);
        m = m * 2 + bit;
    }
    return m - (1LL << nbits);
}

static int64_t dec_rev_bit_tree(RangeDec *rd, int64_t base, int64_t nbits) {
    int64_t m = 1;
    int64_t sym = 0;
    for (int64_t i = 0; i < nbits; ++i) {
        int64_t bit = dec_bit(rd, base + m);
        m = m * 2 + bit;
        sym |= (bit << i);
    }
    return sym;
}

static int64_t dec_length(RangeDec *rd, int64_t base, int64_t pos_state) {
    if (dec_bit(rd, base) == 0) {
        return MIN_MATCH_LEN + dec_bit_tree(rd, base + 2 + pos_state * 8, 3);
    }
    if (dec_bit(rd, base + 1) == 0) {
        return MIN_MATCH_LEN + 8 + dec_bit_tree(rd, base + 34 + pos_state * 8, 3);
    }
    return MIN_MATCH_LEN + 16 + dec_bit_tree(rd, base + 66, 8);
}

static int64_t dec_literal(RangeDec *rd, int64_t prev_byte, int64_t state, int64_t match_byte) {
    int64_t ctx_base = OFF_LIT + ((prev_byte >> 5) & 7) * 768;
    int64_t m = 1;
    if (state >= 7) {
        int64_t matched = 1;
        for (int64_t i = 7; i >= 0; --i) {
            int64_t bit = 0;
            if (matched) {
                int64_t mbit = (match_byte >> i) & 1;
                bit = dec_bit(rd, ctx_base + (1 + mbit) * 256 + m);
                if (mbit != bit) {
                    matched = 0;
                }
            } else {
                bit = dec_bit(rd, ctx_base + m);
            }
            m = m * 2 + bit;
        }
    } else {
        for (int64_t i = 0; i < 8; ++i) {
            int64_t bit = dec_bit(rd, ctx_base + m);
            m = m * 2 + bit;
        }
    }
    return m - 256;
}

static int64_t dec_distance(RangeDec *rd, int64_t len) {
    int64_t ps = len_to_pos_state(len);
    int64_t slot = dec_bit_tree(rd, OFF_POS_SLOT + ps * 64, 6);
    if (slot < 4) {
        return slot + 1;
    }
    int64_t footer = (slot >> 1) - 1;
    int64_t base_val = (2 | (slot & 1)) << footer;
    if (slot < 14) {
        int64_t rem = dec_rev_bit_tree(rd, OFF_SPEC_POS + base_val - slot, footer);
        return base_val + rem + 1;
    }
    int64_t hi = dec_direct_bits(rd, footer - 4);
    int64_t lo = dec_rev_bit_tree(rd, OFF_ALIGN, 4);
    return base_val + (hi << 4) + lo + 1;
}

static void generate_block(int64_t block_idx, int64_t *src) {
    int64_t s = (SEED_BASE + block_idx * SEED_STRIDE) & M31;
    int64_t pos = 0;
    int64_t prev = 65;
    while (pos < BLOCK_LEN) {
        s = lcg_next(s);
        int64_t mode = (s >> 16) % 100;
        if (pos >= 32 && mode < 52) {
            s = lcg_next(s);
            int64_t max_d = (pos < WINDOW_SIZE) ? pos : WINDOW_SIZE;
            int64_t dist_band = (s >> 20) & 7;
            int64_t dist = 1;
            if (dist_band < 3) {
                dist = 1 + ((s >> 8) % 32);
            } else if (dist_band < 6) {
                dist = 1 + ((s >> 8) % 256);
            } else {
                dist = 1 + ((s >> 8) % max_d);
            }
            if (dist > pos) dist = pos;
            s = lcg_next(s);
            int64_t mlen = 3 + ((s >> 12) % 28);
            if (pos + mlen > BLOCK_LEN) mlen = BLOCK_LEN - pos;
            for (int64_t k = 0; k < mlen; ++k) {
                int64_t b = src[pos - dist];
                if (k == mlen - 1 && ((s >> 24) & 3) == 0) {
                    b = (b + 1) & 127;
                }
                src[pos++] = b;
                prev = b;
            }
        } else if (mode < 88) {
            s = lcg_next(s);
            int64_t run = 2 + ((s >> 14) % 10);
            if (pos + run > BLOCK_LEN) run = BLOCK_LEN - pos;
            for (int64_t k = 0; k < run; ++k) {
                s = lcg_next(s);
                int64_t step = ((s >> 15) % 16) - 7;
                int64_t b = 32 + ((prev + step + 96) % 64);
                src[pos++] = b;
                prev = b;
            }
        } else {
            s = lcg_next(s);
            int64_t b = (s >> 13) & 255;
            src[pos++] = b;
            prev = b;
        }
    }
}

static int64_t hash3(const int64_t *src, int64_t pos) {
    return (src[pos] * 257 + src[pos + 1] * 31 + src[pos + 2]) & HASH_MASK;
}

static int64_t match_len_at(const int64_t *src, int64_t pos, int64_t dist) {
    if (dist <= 0 || dist > pos) return 0;
    int64_t lim = BLOCK_LEN - pos;
    if (lim > MAX_MATCH_LEN) lim = MAX_MATCH_LEN;
    int64_t l = 0;
    while (l < lim && src[pos + l] == src[pos - dist + l]) {
        l += 1;
    }
    return l;
}

static void run_block(int64_t block_idx, BenchSummary *sum,
                      int64_t *src, int64_t *comp, int64_t *dec,
                      int64_t *probs, int64_t *head, int64_t *prev_chain) {
    generate_block(block_idx, src);

    for (int64_t i = 0; i < TOTAL_PROBS; ++i) probs[i] = PROB_INIT;
    for (int64_t i = 0; i < HASH_SIZE; ++i) head[i] = -1;
    for (int64_t i = 0; i < BLOCK_LEN; ++i) prev_chain[i] = -1;

    RangeEnc rc;
    rc.low = 0;
    rc.range = M32;
    rc.cache = 0;
    rc.cache_size = 1;
    rc.out_len = 0;
    rc.out = comp;
    rc.probs = probs;

    int64_t state = 0;
    int64_t rep0 = 1;
    int64_t rep1 = 1;
    int64_t rep2 = 1;
    int64_t rep3 = 1;
    int64_t pos = 0;

    int64_t blk_lits = 0;
    int64_t blk_matches = 0;
    int64_t blk_reps = 0;
    int64_t blk_short_reps = 0;

    while (pos < BLOCK_LEN) {
        int64_t ps = pos & POS_STATE_MASK;
        int64_t best_rep_idx = -1;
        int64_t best_rep_len = 0;
        if (pos > 0) {
            int64_t reps[4] = {rep0, rep1, rep2, rep3};
            for (int64_t r = 0; r < 4; ++r) {
                int64_t rl = match_len_at(src, pos, reps[r]);
                if (rl > best_rep_len) {
                    best_rep_len = rl;
                    best_rep_idx = r;
                }
            }
        }

        int64_t best_len = 0;
        int64_t best_dist = 1;
        if (pos + 2 < BLOCK_LEN) {
            int64_t h = hash3(src, pos);
            int64_t cur = head[h];
            int64_t steps = 0;
            while (cur >= 0 && pos - cur <= WINDOW_SIZE && steps < MAX_CHAIN) {
                int64_t d = pos - cur;
                int64_t ml = match_len_at(src, pos, d);
                if (ml > best_len) {
                    best_len = ml;
                    best_dist = d;
                    if (best_len >= 64) break;
                }
                cur = prev_chain[cur];
                steps += 1;
            }
            prev_chain[pos] = head[h];
            head[h] = pos;
        }

        int64_t advance = 1;
        if (best_rep_len >= MIN_MATCH_LEN && best_rep_len + 1 >= best_len) {
            enc_bit(&rc, OFF_IS_MATCH + state * NUM_POS_STATES + ps, 1);
            enc_bit(&rc, OFF_IS_REP + state, 1);
            if (best_rep_idx == 0) {
                enc_bit(&rc, OFF_IS_REP_G0 + state, 0);
                enc_bit(&rc, OFF_IS_REP0_LONG + state * NUM_POS_STATES + ps, 1);
            } else {
                enc_bit(&rc, OFF_IS_REP_G0 + state, 1);
                if (best_rep_idx == 1) {
                    enc_bit(&rc, OFF_IS_REP_G1 + state, 0);
                    int64_t d = rep1;
                    rep1 = rep0;
                    rep0 = d;
                } else {
                    enc_bit(&rc, OFF_IS_REP_G1 + state, 1);
                    if (best_rep_idx == 2) {
                        enc_bit(&rc, OFF_IS_REP_G2 + state, 0);
                        int64_t d = rep2;
                        rep2 = rep1;
                        rep1 = rep0;
                        rep0 = d;
                    } else {
                        enc_bit(&rc, OFF_IS_REP_G2 + state, 1);
                        int64_t d = rep3;
                        rep3 = rep2;
                        rep2 = rep1;
                        rep1 = rep0;
                        rep0 = d;
                    }
                }
            }
            enc_length(&rc, OFF_REP_LEN, ps, best_rep_len);
            state = state_update_rep(state);
            blk_reps += 1;
            advance = best_rep_len;
        } else if (best_len >= 3) {
            enc_bit(&rc, OFF_IS_MATCH + state * NUM_POS_STATES + ps, 1);
            enc_bit(&rc, OFF_IS_REP + state, 0);
            enc_length(&rc, OFF_MATCH_LEN, ps, best_len);
            enc_distance(&rc, best_len, best_dist);
            rep3 = rep2;
            rep2 = rep1;
            rep1 = rep0;
            rep0 = best_dist;
            state = state_update_match(state);
            blk_matches += 1;
            advance = best_len;
        } else if (pos >= rep0 && src[pos] == src[pos - rep0]) {
            enc_bit(&rc, OFF_IS_MATCH + state * NUM_POS_STATES + ps, 1);
            enc_bit(&rc, OFF_IS_REP + state, 1);
            enc_bit(&rc, OFF_IS_REP_G0 + state, 0);
            enc_bit(&rc, OFF_IS_REP0_LONG + state * NUM_POS_STATES + ps, 0);
            state = state_update_short_rep(state);
            blk_short_reps += 1;
            advance = 1;
        } else {
            enc_bit(&rc, OFF_IS_MATCH + state * NUM_POS_STATES + ps, 0);
            int64_t prev_b = (pos > 0) ? src[pos - 1] : 0;
            int64_t match_b = (pos >= rep0) ? src[pos - rep0] : 0;
            enc_literal(&rc, prev_b, state, match_b, src[pos]);
            state = state_update_lit(state);
            blk_lits += 1;
            advance = 1;
        }

        for (int64_t k = 1; k < advance; ++k) {
            int64_t p = pos + k;
            if (p + 2 < BLOCK_LEN) {
                int64_t h = hash3(src, p);
                prev_chain[p] = head[h];
                head[h] = p;
            }
        }
        pos += advance;
    }

    for (int64_t i = 0; i < 5; ++i) {
        enc_shift_low(&rc);
    }

    int64_t comp_len = rc.out_len;

    /* Decode and verify round-trip bit-exactness */
    for (int64_t i = 0; i < TOTAL_PROBS; ++i) probs[i] = PROB_INIT;
    RangeDec rd;
    rd.code = 0;
    rd.range = M32;
    rd.in_pos = 0;
    rd.in_len = comp_len;
    rd.in_buf = comp;
    rd.probs = probs;
    for (int64_t i = 0; i < 5; ++i) {
        rd.code = (rd.code * 256ULL + (uint64_t)dec_read_byte(&rd)) & M32;
    }

    state = 0;
    rep0 = 1;
    rep1 = 1;
    rep2 = 1;
    rep3 = 1;
    int64_t dpos = 0;

    while (dpos < BLOCK_LEN) {
        int64_t ps = dpos & POS_STATE_MASK;
        if (dec_bit(&rd, OFF_IS_MATCH + state * NUM_POS_STATES + ps) == 0) {
            int64_t prev_b = (dpos > 0) ? dec[dpos - 1] : 0;
            int64_t match_b = (dpos >= rep0) ? dec[dpos - rep0] : 0;
            dec[dpos++] = dec_literal(&rd, prev_b, state, match_b);
            state = state_update_lit(state);
        } else if (dec_bit(&rd, OFF_IS_REP + state) == 0) {
            int64_t len = dec_length(&rd, OFF_MATCH_LEN, ps);
            int64_t dist = dec_distance(&rd, len);
            rep3 = rep2;
            rep2 = rep1;
            rep1 = rep0;
            rep0 = dist;
            state = state_update_match(state);
            for (int64_t k = 0; k < len && dpos < BLOCK_LEN; ++k) {
                dec[dpos] = (dpos >= rep0) ? dec[dpos - rep0] : 0;
                dpos += 1;
            }
        } else {
            if (dec_bit(&rd, OFF_IS_REP_G0 + state) == 0) {
                if (dec_bit(&rd, OFF_IS_REP0_LONG + state * NUM_POS_STATES + ps) == 0) {
                    dec[dpos] = (dpos >= rep0) ? dec[dpos - rep0] : 0;
                    dpos += 1;
                    state = state_update_short_rep(state);
                    continue;
                }
            } else {
                int64_t dist = 1;
                if (dec_bit(&rd, OFF_IS_REP_G1 + state) == 0) {
                    dist = rep1;
                } else {
                    if (dec_bit(&rd, OFF_IS_REP_G2 + state) == 0) {
                        dist = rep2;
                    } else {
                        dist = rep3;
                        rep3 = rep2;
                    }
                    rep2 = rep1;
                }
                rep1 = rep0;
                rep0 = dist;
            }
            int64_t len = dec_length(&rd, OFF_REP_LEN, ps);
            state = state_update_rep(state);
            for (int64_t k = 0; k < len && dpos < BLOCK_LEN; ++k) {
                dec[dpos] = (dpos >= rep0) ? dec[dpos - rep0] : 0;
                dpos += 1;
            }
        }
    }

    int64_t err = 0;
    U64 h = sum->h;
    h = fnv_i64(h, comp_len);
    for (int64_t i = 0; i < comp_len; i += 17) {
        h = fnv_i64(h, comp[i]);
    }
    for (int64_t i = 0; i < BLOCK_LEN; ++i) {
        if (dec[i] != src[i]) err += 1;
        if ((i & 31) == 0) {
            h = fnv_i64(h, dec[i]);
        }
    }

    sum->raw_bytes += BLOCK_LEN;
    sum->comp_bytes += comp_len;
    sum->literals += blk_lits;
    sum->matches += blk_matches;
    sum->reps += blk_reps;
    sum->short_reps += blk_short_reps;
    sum->verify_err += err;
    sum->h = h;
}

static int64_t parse_pos_int(const char *s) {
    if (s == NULL || s[0] == '\0') return 0;
    int64_t a = 0;
    for (size_t i = 0; s[i] != '\0'; ++i) {
        int64_t d = (int64_t)(unsigned char)s[i] - 48;
        if (d < 0 || d > 9 || a > 1000000) return 0;
        a = a * 10 + d;
    }
    return (a > 0 && a <= 1000000) ? a : 0;
}

static int64_t parse_scale(int argc, char **argv) {
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            int64_t v = parse_pos_int(argv[i + 1]);
            return (v > 0) ? v : 1;
        }
    }
    if (argc > 1) {
        int64_t v = parse_pos_int(argv[1]);
        if (v > 0) return v;
    }
    return 1;
}

int main(int argc, char **argv) {
    int64_t scale = parse_scale(argc, argv);
    int64_t total_blocks = (int64_t)BASE_BLOCKS * scale;

    int64_t *src = (int64_t *)malloc((size_t)BLOCK_LEN * sizeof(int64_t));
    int64_t *comp = (int64_t *)malloc((size_t)(BLOCK_LEN * 2 + 64) * sizeof(int64_t));
    int64_t *dec = (int64_t *)malloc((size_t)BLOCK_LEN * sizeof(int64_t));
    int64_t *probs = (int64_t *)malloc((size_t)TOTAL_PROBS * sizeof(int64_t));
    int64_t *head = (int64_t *)malloc((size_t)HASH_SIZE * sizeof(int64_t));
    int64_t *prev_chain = (int64_t *)malloc((size_t)BLOCK_LEN * sizeof(int64_t));

    if (!src || !comp || !dec || !probs || !head || !prev_chain) {
        free(src);
        free(comp);
        free(dec);
        free(probs);
        free(head);
        free(prev_chain);
        return 1;
    }

    BenchSummary sum;
    memset(&sum, 0, sizeof(sum));
    sum.h = fnv_init();

    for (int64_t b = 0; b < total_blocks; ++b) {
        run_block(b, &sum, src, comp, dec, probs, head, prev_chain);
    }

    U64 hf = sum.h;
    hf = fnv_i64(hf, total_blocks);
    hf = fnv_i64(hf, sum.raw_bytes);
    hf = fnv_i64(hf, sum.comp_bytes);
    hf = fnv_i64(hf, sum.literals);
    hf = fnv_i64(hf, sum.matches);
    hf = fnv_i64(hf, sum.reps);
    hf = fnv_i64(hf, sum.short_reps);

    int64_t ok = (sum.verify_err == 0 && sum.comp_bytes > 0 && sum.comp_bytes < sum.raw_bytes &&
                  sum.literals > 0 && sum.matches > 0 && sum.reps > 0)
                     ? 1
                     : 0;

    printf(
        "comp_lzma_range_coder scale=%" PRId64 " blocks=%" PRId64
        " raw_bytes=%" PRId64 " comp_bytes=%" PRId64
        " literals=%" PRId64 " matches=%" PRId64
        " reps=%" PRId64 " short_reps=%" PRId64
        " ok=%" PRId64 " checksum=%08" PRIx32 "%08" PRIx32 "\n",
        scale,
        total_blocks,
        sum.raw_bytes,
        sum.comp_bytes,
        sum.literals,
        sum.matches,
        sum.reps,
        sum.short_reps,
        ok,
        (uint32_t)hf.hi,
        (uint32_t)hf.lo
    );

    free(src);
    free(comp);
    free(dec);
    free(probs);
    free(head);
    free(prev_chain);

    return ok ? 0 : 1;
}
