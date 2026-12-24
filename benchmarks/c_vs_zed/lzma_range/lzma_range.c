/*
 * LZMA-Style Adaptive Binary Range Coder + LZ77 Hash-Chain Match Finder (C99 Reference).
 *
 * Encodes and decodes N * 4 KiB (N = scale * 4; 1x: 16 KiB, 8x: 128 KiB, O(N) scaling)
 * of deterministic structured text + binary telemetry + RLE + high-entropy payload using:
 *   - 11-bit context-adaptive binary probability models (7,318 probabilities per block)
 *   - LZMA 12-state context machine, literal / delta-matched-literal / normal-match /
 *     rep0..rep3 / shortrep coding, pos-slot + special-pos + direct + align distance coding
 *   - Bounded 16-deep 3-byte hash-chain LZ77 match finder
 * Verifies 100% byte-for-byte lossless round-trip and emits 64-bit FNV-1a checksums.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    BLOCK_SIZE = 4096,
    COMP_CAP = 6144,
    HASH_SIZE = 2048,
    HASH_MASK = 2047,
    MAX_CHAIN = 16,
    MAX_MATCH = 273,
    PROB_INIT = 1024,
    PROB_MAX = 2048,
    MOVE_BITS = 5,
    TOP_VALUE = 16777216,

    P_IS_MATCH = 0,
    P_IS_REP = 48,
    P_IS_REP_G0 = 60,
    P_IS_REP_G1 = 72,
    P_IS_REP_G2 = 84,
    P_IS_REP0_LONG = 96,
    P_LIT = 144,
    P_MATCH_LEN = 6288,
    P_REP_LEN = 6610,
    P_POS_SLOT = 6932,
    P_SPEC_POS = 7188,
    P_ALIGN = 7302,
    PROBS_SIZE = 7318
};

static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

static inline uint32_t lcg_next(uint32_t s) {
    return (uint32_t)(((uint64_t)s * 1103515245ULL + 12345ULL) & 2147483647ULL);
}

static inline uint64_t fnv64_update(uint64_t h, const uint8_t *buf, int len) {
    for (int i = 0; i < len; i++) {
        h = (h ^ (uint64_t)buf[i]) * FNV64_PRIME;
    }
    return h;
}

static inline int next_state_lit(int st) {
    if (st < 4) return 0;
    if (st < 10) return st - 3;
    return st - 6;
}

static inline int next_state_match(int st) { return st < 7 ? 7 : 10; }
static inline int next_state_rep(int st) { return st < 7 ? 8 : 11; }
static inline int next_state_shortrep(int st) { return st < 7 ? 9 : 11; }

static inline int hash3(const uint8_t *buf, int pos) {
    uint64_t v = ((uint64_t)buf[pos] << 8) ^ ((uint64_t)buf[pos + 1] << 4) ^ (uint64_t)buf[pos + 2];
    return (int)(((v * 2654435761ULL) >> 21) & (uint64_t)HASH_MASK);
}

static inline int pos_slot_for(int dist) {
    if (dist < 4) return dist;
    int b = 2;
    int t = dist >> 2;
    while (t >= 2) {
        t >>= 1;
        b++;
    }
    return (b << 1) + ((dist >> (b - 1)) & 1);
}

/* Deterministic 4 KiB mixed text + binary telemetry + RLE + high-entropy block. */
static void generate_block(uint8_t *buf, int blk) {
    static const char REC_TPL[] = "{\"id\":000,\"tag\":\"ok\",\"seq\":00,\"msg\":\"lzma_bench\"}\n";
    uint32_t sd = (uint32_t)(((uint64_t)(blk + 1) * 2654435761ULL + 19088743ULL) & 2147483647ULL);
    for (int pos = 0; pos < BLOCK_SIZE; pos++) {
        uint8_t byte;
        if (pos < 1536) {
            int i = pos % 50;
            int rec = pos / 50;
            int id = (blk * 17 + rec * 3) & 999;
            int sq = (blk * 7 + rec * 11) & 63;
            if (i == 6) byte = (uint8_t)('0' + (id / 100) % 10);
            else if (i == 7) byte = (uint8_t)('0' + (id / 10) % 10);
            else if (i == 8) byte = (uint8_t)('0' + id % 10);
            else if (i == 27) byte = (uint8_t)('0' + (sq / 10) % 10);
            else if (i == 28) byte = (uint8_t)('0' + sq % 10);
            else byte = (uint8_t)REC_TPL[i];
        } else if (pos < 2816) {
            int f = (pos - 1536) >> 4;
            int k = pos & 15;
            if (k == 0) byte = 0xAA;
            else if (k == 1) byte = 0x55;
            else if (k == 2) byte = (uint8_t)(f & 15);
            else if (k == 3) byte = (uint8_t)((blk + (f >> 2)) & 255);
            else if (k == 8 || k == 9) byte = (uint8_t)((f * 5 + blk) & 63);
            else if (k == 14) byte = 0xFE;
            else if (k == 15) byte = 0xED;
            else byte = (uint8_t)((k * 16 + (f & 3)) & 255);
        } else if (pos < 3584) {
            int m = (pos - 2816) >> 5;
            int k = pos & 31;
            int per = (m & 3) + 1;
            byte = (uint8_t)((blk * 13 + m * 29 + (k % per) * 17) & 255);
        } else {
            sd = lcg_next(sd);
            byte = (uint8_t)((sd >> 16) & 255);
        }
        buf[pos] = byte;
    }
}

typedef struct {
    uint64_t low;
    uint32_t range;
    uint32_t cache;
    int cache_size;
    int out_len;
    uint8_t *out;
    uint16_t *probs;
} RangeEnc;

static inline void rc_shift_low(RangeEnc *rc) {
    if (rc->low < 4278190080ULL || (rc->low >> 32) != 0ULL) {
        uint32_t carry = (uint32_t)(rc->low >> 32);
        uint32_t temp = rc->cache;
        do {
            rc->out[rc->out_len++] = (uint8_t)((temp + carry) & 255u);
            temp = 255u;
            rc->cache_size--;
        } while (rc->cache_size > 0);
        rc->cache = (uint32_t)((rc->low >> 24) & 255ULL);
    }
    rc->cache_size++;
    rc->low = (rc->low & 16777215ULL) << 8;
}

static inline void rc_encode_bit(RangeEnc *rc, int prob_idx, int bit) {
    uint32_t prob = rc->probs[prob_idx];
    uint32_t bound = (rc->range >> 11) * prob;
    if (bit == 0) {
        rc->range = bound;
        rc->probs[prob_idx] = (uint16_t)(prob + ((PROB_MAX - prob) >> MOVE_BITS));
    } else {
        rc->low += (uint64_t)bound;
        rc->range -= bound;
        rc->probs[prob_idx] = (uint16_t)(prob - (prob >> MOVE_BITS));
    }
    if (rc->range < (uint32_t)TOP_VALUE) {
        rc->range <<= 8;
        rc_shift_low(rc);
    }
}

static inline void rc_encode_direct(RangeEnc *rc, int val, int num_bits) {
    for (int i = num_bits - 1; i >= 0; i--) {
        rc->range >>= 1;
        if ((val >> i) & 1) {
            rc->low += (uint64_t)rc->range;
        }
        if (rc->range < (uint32_t)TOP_VALUE) {
            rc->range <<= 8;
            rc_shift_low(rc);
        }
    }
}

static void rc_encode_tree(RangeEnc *rc, int base, int num_bits, int sym) {
    int m = 1;
    for (int i = num_bits - 1; i >= 0; i--) {
        int bit = (sym >> i) & 1;
        rc_encode_bit(rc, base + m, bit);
        m = (m << 1) | bit;
    }
}

static void rc_encode_rev_tree(RangeEnc *rc, int base, int num_bits, int sym) {
    int m = 1;
    for (int i = 0; i < num_bits; i++) {
        int bit = (sym >> i) & 1;
        rc_encode_bit(rc, base + m, bit);
        m = (m << 1) | bit;
    }
}

static void rc_encode_len(RangeEnc *rc, int base, int len, int pos_state) {
    int l = len - 2;
    if (l < 8) {
        rc_encode_bit(rc, base, 0);
        rc_encode_tree(rc, base + 2 + pos_state * 8, 3, l);
    } else if (l < 16) {
        rc_encode_bit(rc, base, 1);
        rc_encode_bit(rc, base + 1, 0);
        rc_encode_tree(rc, base + 34 + pos_state * 8, 3, l - 8);
    } else {
        rc_encode_bit(rc, base, 1);
        rc_encode_bit(rc, base + 1, 1);
        rc_encode_tree(rc, base + 66, 8, l - 16);
    }
}

static void rc_encode_dist(RangeEnc *rc, int dist, int len) {
    int d = dist - 1;
    int len_st = (len - 2) < 3 ? (len - 2) : 3;
    int slot = pos_slot_for(d);
    rc_encode_tree(rc, P_POS_SLOT + len_st * 64, 6, slot);
    if (slot >= 4) {
        int foot = (slot >> 1) - 1;
        int base = (2 | (slot & 1)) << foot;
        int extra = d - base;
        if (slot < 14) {
            rc_encode_rev_tree(rc, P_SPEC_POS + base - slot - 1, foot, extra);
        } else {
            rc_encode_direct(rc, extra >> 4, foot - 4);
            rc_encode_rev_tree(rc, P_ALIGN, 4, extra & 15);
        }
    }
}

static void rc_encode_lit(RangeEnc *rc, int state, int prev_byte, int match_byte, int byte) {
    int base = P_LIT + (prev_byte >> 5) * 768;
    int sym = 1;
    if (state < 7) {
        for (int i = 7; i >= 0; i--) {
            int bit = (byte >> i) & 1;
            rc_encode_bit(rc, base + sym, bit);
            sym = (sym << 1) | bit;
        }
    } else {
        int offs = 256;
        for (int i = 7; i >= 0; i--) {
            int mbit = (match_byte >> i) & 1;
            int bit = (byte >> i) & 1;
            int idx = base + offs + (offs != 0 ? (mbit << 8) : 0) + sym;
            rc_encode_bit(rc, idx, bit);
            sym = (sym << 1) | bit;
            if (mbit != bit) offs = 0;
        }
    }
}

typedef struct {
    uint32_t range;
    uint32_t code;
    int in_pos;
    const uint8_t *in;
    uint16_t *probs;
} RangeDec;

static inline int rc_decode_bit(RangeDec *rd, int prob_idx) {
    uint32_t prob = rd->probs[prob_idx];
    uint32_t bound = (rd->range >> 11) * prob;
    int bit;
    if (rd->code < bound) {
        rd->range = bound;
        rd->probs[prob_idx] = (uint16_t)(prob + ((PROB_MAX - prob) >> MOVE_BITS));
        bit = 0;
    } else {
        rd->range -= bound;
        rd->code -= bound;
        rd->probs[prob_idx] = (uint16_t)(prob - (prob >> MOVE_BITS));
        bit = 1;
    }
    if (rd->range < (uint32_t)TOP_VALUE) {
        rd->range <<= 8;
        rd->code = (rd->code << 8) | (uint32_t)rd->in[rd->in_pos++];
    }
    return bit;
}

static inline int rc_decode_direct(RangeDec *rd, int num_bits) {
    int res = 0;
    for (int i = 0; i < num_bits; i++) {
        rd->range >>= 1;
        res <<= 1;
        if (rd->code >= rd->range) {
            rd->code -= rd->range;
            res |= 1;
        }
        if (rd->range < (uint32_t)TOP_VALUE) {
            rd->range <<= 8;
            rd->code = (rd->code << 8) | (uint32_t)rd->in[rd->in_pos++];
        }
    }
    return res;
}

static int rc_decode_tree(RangeDec *rd, int base, int num_bits) {
    int m = 1;
    for (int i = 0; i < num_bits; i++) {
        m = (m << 1) | rc_decode_bit(rd, base + m);
    }
    return m - (1 << num_bits);
}

static int rc_decode_rev_tree(RangeDec *rd, int base, int num_bits) {
    int m = 1;
    int sym = 0;
    for (int i = 0; i < num_bits; i++) {
        int bit = rc_decode_bit(rd, base + m);
        m = (m << 1) | bit;
        sym |= (bit << i);
    }
    return sym;
}

static int rc_decode_len(RangeDec *rd, int base, int pos_state) {
    if (rc_decode_bit(rd, base) == 0) {
        return 2 + rc_decode_tree(rd, base + 2 + pos_state * 8, 3);
    }
    if (rc_decode_bit(rd, base + 1) == 0) {
        return 10 + rc_decode_tree(rd, base + 34 + pos_state * 8, 3);
    }
    return 18 + rc_decode_tree(rd, base + 66, 8);
}

static int rc_decode_dist(RangeDec *rd, int len) {
    int len_st = (len - 2) < 3 ? (len - 2) : 3;
    int slot = rc_decode_tree(rd, P_POS_SLOT + len_st * 64, 6);
    if (slot < 4) return slot + 1;
    int foot = (slot >> 1) - 1;
    int base = (2 | (slot & 1)) << foot;
    if (slot < 14) {
        return base + rc_decode_rev_tree(rd, P_SPEC_POS + base - slot - 1, foot) + 1;
    }
    int hi = rc_decode_direct(rd, foot - 4) << 4;
    int lo = rc_decode_rev_tree(rd, P_ALIGN, 4);
    return base + hi + lo + 1;
}

static int rc_decode_lit(RangeDec *rd, int state, int prev_byte, int match_byte) {
    int base = P_LIT + (prev_byte >> 5) * 768;
    int sym = 1;
    if (state < 7) {
        for (int i = 0; i < 8; i++) {
            sym = (sym << 1) | rc_decode_bit(rd, base + sym);
        }
    } else {
        int offs = 256;
        for (int i = 0; i < 8; i++) {
            int mbit = (match_byte >> (7 - i)) & 1;
            int idx = base + offs + (offs != 0 ? (mbit << 8) : 0) + sym;
            int bit = rc_decode_bit(rd, idx);
            sym = (sym << 1) | bit;
            if (mbit != bit) offs = 0;
        }
    }
    return sym - 256;
}

static inline int match_len_at(const uint8_t *buf, int pos, int cand, int max_len) {
    int l = 0;
    while (l < max_len && buf[cand + l] == buf[pos + l]) {
        l++;
    }
    return l;
}

typedef struct {
    int comp_len;
    int literals;
    int matches;
    int reps;
} EncStats;

static EncStats encode_block(
    const uint8_t *raw,
    uint8_t *comp,
    uint16_t *probs,
    int *head,
    int *prev
) {
    for (int i = 0; i < PROBS_SIZE; i++) probs[i] = PROB_INIT;
    for (int i = 0; i < HASH_SIZE; i++) head[i] = -1;
    for (int i = 0; i < BLOCK_SIZE; i++) prev[i] = -1;

    RangeEnc rc;
    rc.low = 0ULL;
    rc.range = 4294967295u;
    rc.cache = 0u;
    rc.cache_size = 1;
    rc.out_len = 0;
    rc.out = comp;
    rc.probs = probs;

    int rep0 = 1, rep1 = 1, rep2 = 1, rep3 = 1;
    int state = 0;
    int lits = 0, matches = 0, reps = 0;
    int pos = 0;

    while (pos < BLOCK_SIZE) {
        int max_l = BLOCK_SIZE - pos;
        if (max_l > MAX_MATCH) max_l = MAX_MATCH;
        int pos_st = pos & 3;

        /* 1. Check rep0..rep3 candidates. */
        int r_arr[4] = {rep0, rep1, rep2, rep3};
        int best_rep_i = -1;
        int best_rep_l = 0;
        int rep0_l = 0;
        for (int r = 0; r < 4; r++) {
            int d = r_arr[r];
            if (d <= pos) {
                int rl = match_len_at(raw, pos, pos - d, max_l);
                if (r == 0) rep0_l = rl;
                if (rl > best_rep_l) {
                    best_rep_l = rl;
                    best_rep_i = r;
                }
            }
        }

        /* 2. Search 3-byte hash chain (bounded MAX_CHAIN=16). */
        int best_l = 0;
        int best_d = 0;
        if (pos + 3 <= BLOCK_SIZE) {
            int h = hash3(raw, pos);
            int cur = head[h];
            int steps = 0;
            while (cur >= 0 && steps < MAX_CHAIN) {
                if (raw[cur + best_l] == raw[pos + best_l] && raw[cur] == raw[pos]) {
                    int ml = match_len_at(raw, pos, cur, max_l);
                    if (ml > best_l) {
                        best_l = ml;
                        best_d = pos - cur;
                        if (ml == max_l) break;
                    }
                }
                cur = prev[cur];
                steps++;
            }
        }

        int use_match = (best_l >= 4) || (best_l == 3 && best_d < 512);
        int adv = 1;

        if (best_rep_l >= 2 && best_rep_l >= (use_match ? best_l : 0)) {
            rc_encode_bit(&rc, P_IS_MATCH + state * 4 + pos_st, 1);
            rc_encode_bit(&rc, P_IS_REP + state, 1);
            if (best_rep_i == 0) {
                rc_encode_bit(&rc, P_IS_REP_G0 + state, 0);
                rc_encode_bit(&rc, P_IS_REP0_LONG + state * 4 + pos_st, 1);
            } else {
                rc_encode_bit(&rc, P_IS_REP_G0 + state, 1);
                if (best_rep_i == 1) {
                    rc_encode_bit(&rc, P_IS_REP_G1 + state, 0);
                    int tmp = rep1; rep1 = rep0; rep0 = tmp;
                } else {
                    rc_encode_bit(&rc, P_IS_REP_G1 + state, 1);
                    if (best_rep_i == 2) {
                        rc_encode_bit(&rc, P_IS_REP_G2 + state, 0);
                        int tmp = rep2; rep2 = rep1; rep1 = rep0; rep0 = tmp;
                    } else {
                        rc_encode_bit(&rc, P_IS_REP_G2 + state, 1);
                        int tmp = rep3; rep3 = rep2; rep2 = rep1; rep1 = rep0; rep0 = tmp;
                    }
                }
            }
            rc_encode_len(&rc, P_REP_LEN, best_rep_l, pos_st);
            state = next_state_rep(state);
            reps++;
            adv = best_rep_l;
        } else if (use_match) {
            rc_encode_bit(&rc, P_IS_MATCH + state * 4 + pos_st, 1);
            rc_encode_bit(&rc, P_IS_REP + state, 0);
            rc_encode_len(&rc, P_MATCH_LEN, best_l, pos_st);
            rc_encode_dist(&rc, best_d, best_l);
            rep3 = rep2; rep2 = rep1; rep1 = rep0; rep0 = best_d;
            state = next_state_match(state);
            matches++;
            adv = best_l;
        } else if (rep0_l >= 1) {
            rc_encode_bit(&rc, P_IS_MATCH + state * 4 + pos_st, 1);
            rc_encode_bit(&rc, P_IS_REP + state, 1);
            rc_encode_bit(&rc, P_IS_REP_G0 + state, 0);
            rc_encode_bit(&rc, P_IS_REP0_LONG + state * 4 + pos_st, 0);
            state = next_state_shortrep(state);
            reps++;
            adv = 1;
        } else {
            rc_encode_bit(&rc, P_IS_MATCH + state * 4 + pos_st, 0);
            int pb = pos > 0 ? raw[pos - 1] : 0;
            int mb = (state >= 7 && rep0 <= pos) ? raw[pos - rep0] : 0;
            rc_encode_lit(&rc, state, pb, mb, raw[pos]);
            state = next_state_lit(state);
            lits++;
            adv = 1;
        }

        /* Insert current + skipped positions into hash chain. */
        for (int k = 0; k < adv; k++) {
            int p = pos + k;
            if (p + 3 <= BLOCK_SIZE) {
                int h = hash3(raw, p);
                prev[p] = head[h];
                head[h] = p;
            }
        }
        pos += adv;
    }

    for (int f = 0; f < 5; f++) rc_shift_low(&rc);

    EncStats st = {rc.out_len, lits, matches, reps};
    return st;
}

static void decode_block(const uint8_t *comp, uint8_t *dec, uint16_t *probs) {
    for (int i = 0; i < PROBS_SIZE; i++) probs[i] = PROB_INIT;

    RangeDec rd;
    rd.range = 4294967295u;
    rd.code = 0u;
    rd.in_pos = 0;
    rd.in = comp;
    rd.probs = probs;
    for (int i = 0; i < 5; i++) {
        rd.code = (rd.code << 8) | (uint32_t)rd.in[rd.in_pos++];
    }

    int rep0 = 1, rep1 = 1, rep2 = 1, rep3 = 1;
    int state = 0;
    int pos = 0;

    while (pos < BLOCK_SIZE) {
        int pos_st = pos & 3;
        if (rc_decode_bit(&rd, P_IS_MATCH + state * 4 + pos_st) == 0) {
            int pb = pos > 0 ? dec[pos - 1] : 0;
            int mb = (state >= 7 && rep0 <= pos) ? dec[pos - rep0] : 0;
            dec[pos] = (uint8_t)rc_decode_lit(&rd, state, pb, mb);
            state = next_state_lit(state);
            pos++;
        } else if (rc_decode_bit(&rd, P_IS_REP + state) == 0) {
            int len = rc_decode_len(&rd, P_MATCH_LEN, pos_st);
            int dist = rc_decode_dist(&rd, len);
            rep3 = rep2; rep2 = rep1; rep1 = rep0; rep0 = dist;
            for (int k = 0; k < len; k++) {
                dec[pos + k] = dec[pos + k - dist];
            }
            state = next_state_match(state);
            pos += len;
        } else {
            if (rc_decode_bit(&rd, P_IS_REP_G0 + state) == 0) {
                if (rc_decode_bit(&rd, P_IS_REP0_LONG + state * 4 + pos_st) == 0) {
                    dec[pos] = dec[pos - rep0];
                    state = next_state_shortrep(state);
                    pos++;
                    continue;
                }
            } else {
                if (rc_decode_bit(&rd, P_IS_REP_G1 + state) == 0) {
                    int tmp = rep1; rep1 = rep0; rep0 = tmp;
                } else if (rc_decode_bit(&rd, P_IS_REP_G2 + state) == 0) {
                    int tmp = rep2; rep2 = rep1; rep1 = rep0; rep0 = tmp;
                } else {
                    int tmp = rep3; rep3 = rep2; rep2 = rep1; rep1 = rep0; rep0 = tmp;
                }
            }
            int len = rc_decode_len(&rd, P_REP_LEN, pos_st);
            for (int k = 0; k < len; k++) {
                dec[pos + k] = dec[pos + k - rep0];
            }
            state = next_state_rep(state);
            pos += len;
        }
    }
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        char c = s[i];
        if (c < '0' || c > '9') return def_val;
        acc = acc * 10 + (int64_t)(c - '0');
        if (acc > 1000000) return def_val;
    }
    return acc > 0 ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int num_blocks = scale * 4;

    uint8_t *raw = (uint8_t *)malloc(BLOCK_SIZE);
    uint8_t *comp = (uint8_t *)malloc(COMP_CAP);
    uint8_t *dec = (uint8_t *)malloc(BLOCK_SIZE);
    uint16_t *probs = (uint16_t *)malloc(PROBS_SIZE * sizeof(uint16_t));
    int *head = (int *)malloc(HASH_SIZE * sizeof(int));
    int *prev = (int *)malloc(BLOCK_SIZE * sizeof(int));
    if (!raw || !comp || !dec || !probs || !head || !prev) {
        free(raw); free(comp); free(dec); free(probs); free(head); free(prev);
        return 2;
    }

    int64_t total_raw = 0;
    int64_t total_comp = 0;
    int64_t total_lits = 0;
    int64_t total_matches = 0;
    int64_t total_reps = 0;
    int64_t mismatches = 0;
    uint64_t raw_fnv = FNV64_OFFSET;
    uint64_t comp_fnv = FNV64_OFFSET;

    for (int blk = 0; blk < num_blocks; blk++) {
        generate_block(raw, blk);
        EncStats es = encode_block(raw, comp, probs, head, prev);
        decode_block(comp, dec, probs);

        for (int i = 0; i < BLOCK_SIZE; i++) {
            if (raw[i] != dec[i]) mismatches++;
        }
        total_raw += BLOCK_SIZE;
        total_comp += es.comp_len;
        total_lits += es.literals;
        total_matches += es.matches;
        total_reps += es.reps;
        raw_fnv = fnv64_update(raw_fnv, raw, BLOCK_SIZE);
        comp_fnv = fnv64_update(comp_fnv, comp, es.comp_len);
    }

    free(raw); free(comp); free(dec); free(probs); free(head); free(prev);

    int64_t ratio = total_comp > 0 ? (total_raw * 1000 / total_comp) : 0;
    printf("lzma_range scale=%d blocks=%d block_size=%d raw_bytes=%lld\n",
           scale, num_blocks, BLOCK_SIZE, (long long)total_raw);
    printf("result comp_bytes=%lld ratio_x1000=%lld literals=%lld matches=%lld reps=%lld"
           " mismatches=%lld raw_fnv64=%016llx comp_fnv64=%016llx\n",
           (long long)total_comp,
           (long long)ratio,
           (long long)total_lits,
           (long long)total_matches,
           (long long)total_reps,
           (long long)mismatches,
           (unsigned long long)raw_fnv,
           (unsigned long long)comp_fnv);
    return mismatches == 0 ? 0 : 1;
}
