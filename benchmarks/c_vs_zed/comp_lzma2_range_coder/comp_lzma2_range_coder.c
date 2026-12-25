/* LZMA2 Adaptive Bit-Tree Range Encoder + Decoder Round-Trip Benchmark (C99).
 *
 * Implements LZMA2 multi-chunk framing (reset-all 0xE0 with props 0x5D,
 * reset-state 0xC0, continuation 0x80, uncompressed fallback 0x02, EOS 0x00),
 * 11-bit adaptive binary range coding (2048-scale, kNumMoveBits=5),
 * 12-state LZMA model with literal/matched-literal/len/dist bit-tree coders,
 * hash-chain + rep0..3 match finding, and full lossless round-trip verification.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    CHUNK_SIZE = 16384,
    CHUNKS_PER_STREAM = 4,
    STREAM_SIZE = CHUNK_SIZE * CHUNKS_PER_STREAM,
    STREAMS_PER_SCALE = 8,

    WIN_SIZE = 16384,
    WIN_MASK = WIN_SIZE - 1,
    HASH_SIZE = 4096,
    HASH_MASK = HASH_SIZE - 1,
    MAX_CHAIN = 16,
    MAX_MATCH_LEN = 273,

    PROB_INIT = 1024,
    K_TOP_VALUE = 16777216,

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

typedef struct {
    int64_t lo;
    int64_t rg;
    int64_t cache;
    int64_t cache_sz;
    uint8_t *out;
    int64_t out_len;
    int64_t out_cap;
    int32_t *probs;
} RangeEnc;

typedef struct {
    int64_t rg;
    int64_t cd;
    const uint8_t *in_buf;
    int64_t in_pos;
    int64_t in_end;
    int32_t *probs;
} RangeDec;

typedef struct {
    int64_t ok_chunks;
    int64_t raw_bytes;
    int64_t comp_bytes;
    int64_t lits;
    int64_t matches;
    int64_t reps;
    int64_t sreps;
    uint64_t fnv64;
} BenchAcc;

static inline int64_t next_rng(int64_t s) {
    return (s * 1664525LL + 1013904223LL) & 4294967295LL;
}

static inline uint64_t fnv_step(uint64_t h, uint8_t b) {
    return (h ^ (uint64_t)b) * 1099511628211ULL;
}

static inline int state_lit(int s) {
    if (s < 4) return 0;
    if (s < 10) return s - 3;
    return s - 6;
}

static inline int state_match(int s) { return s < 7 ? 7 : 10; }
static inline int state_rep(int s) { return s < 7 ? 8 : 11; }
static inline int state_shortrep(int s) { return s < 7 ? 9 : 11; }

static inline int get_pos_slot(int dist) {
    if (dist < 4) return dist;
    int b = 2;
    int t = dist >> 2;
    while (t > 1) {
        t >>= 1;
        b++;
    }
    return (b << 1) + ((dist >> (b - 1)) & 1);
}

static void init_probs(int32_t *probs) {
    for (int i = 0; i < NUM_PROBS; i++) {
        probs[i] = PROB_INIT;
    }
}

static void enc_push(RangeEnc *e, uint8_t b) {
    if (e->out_len >= e->out_cap) {
        int64_t ncap = e->out_cap * 2;
        uint8_t *nb = (uint8_t *)realloc(e->out, (size_t)ncap);
        if (!nb) exit(1);
        e->out = nb;
        e->out_cap = ncap;
    }
    e->out[e->out_len++] = b;
}

static void enc_shift_low(RangeEnc *e) {
    int64_t lo_hi = e->lo >> 32;
    int64_t lo_lo = e->lo & 4294967295LL;
    if (lo_lo < 4278190080LL || lo_hi != 0) {
        int64_t tmp = e->cache;
        int64_t cnt = e->cache_sz;
        while (cnt > 0) {
            enc_push(e, (uint8_t)((tmp + lo_hi) & 255));
            tmp = 255;
            cnt--;
        }
        e->cache = (lo_lo >> 24) & 255;
        e->cache_sz = 0;
    }
    e->cache_sz++;
    e->lo = (lo_lo << 8) & 4294967295LL;
}

static inline void enc_bit(RangeEnc *e, int idx, int bit) {
    int32_t p = e->probs[idx];
    int64_t bound = (e->rg >> 11) * (int64_t)p;
    if (bit == 0) {
        e->rg = bound;
        e->probs[idx] = p + ((2048 - p) >> 5);
    } else {
        e->lo += bound;
        e->rg -= bound;
        e->probs[idx] = p - (p >> 5);
    }
    if (e->rg < K_TOP_VALUE) {
        e->rg <<= 8;
        enc_shift_low(e);
    }
}

static void enc_direct_bits(RangeEnc *e, int val, int nbits) {
    for (int i = nbits - 1; i >= 0; i--) {
        e->rg >>= 1;
        if (((val >> i) & 1) != 0) {
            e->lo += e->rg;
        }
        if (e->rg < K_TOP_VALUE) {
            e->rg <<= 8;
            enc_shift_low(e);
        }
    }
}

static void enc_bittree(RangeEnc *e, int base, int nbits, int sym) {
    int m = 1;
    for (int i = nbits - 1; i >= 0; i--) {
        int bit = (sym >> i) & 1;
        enc_bit(e, base + m, bit);
        m = (m << 1) | bit;
    }
}

static void enc_bittree_rev(RangeEnc *e, int base, int nbits, int sym) {
    int m = 1;
    for (int i = 0; i < nbits; i++) {
        int bit = (sym >> i) & 1;
        enc_bit(e, base + m, bit);
        m = (m << 1) | bit;
    }
}

static void enc_len(RangeEnc *e, int base, int len_m2, int pos_state) {
    if (len_m2 < 8) {
        enc_bit(e, base, 0);
        enc_bittree(e, base + 2 + pos_state * 8, 3, len_m2);
    } else if (len_m2 < 16) {
        enc_bit(e, base, 1);
        enc_bit(e, base + 1, 0);
        enc_bittree(e, base + 34 + pos_state * 8, 3, len_m2 - 8);
    } else {
        enc_bit(e, base, 1);
        enc_bit(e, base + 1, 1);
        enc_bittree(e, base + 66, 8, len_m2 - 16);
    }
}

static void enc_literal(RangeEnc *e, int prev_byte, int state, int match_byte, int sym) {
    int base = P_LITERAL + (prev_byte >> 5) * 768;
    int m = 1;
    if (state < 7) {
        for (int i = 7; i >= 0; i--) {
            int bit = (sym >> i) & 1;
            enc_bit(e, base + m, bit);
            m = (m << 1) | bit;
        }
    } else {
        int mb = match_byte;
        int matched = 1;
        for (int i = 7; i >= 0; i--) {
            int bit = (sym >> i) & 1;
            if (matched) {
                int mbit = (mb >> i) & 1;
                enc_bit(e, base + ((1 + mbit) << 8) + m, bit);
                if (mbit != bit) matched = 0;
            } else {
                enc_bit(e, base + m, bit);
            }
            m = (m << 1) | bit;
        }
    }
}

static void enc_dist(RangeEnc *e, int dist, int len_m2) {
    int len_st = len_m2 < 3 ? len_m2 : 3;
    int slot = get_pos_slot(dist);
    enc_bittree(e, P_POS_SLOT + len_st * 64, 6, slot);
    if (slot >= 4) {
        int fbits = (slot >> 1) - 1;
        int base = (2 | (slot & 1)) << fbits;
        int rem = dist - base;
        if (slot < 14) {
            enc_bittree_rev(e, P_SPEC_POS + base - slot, fbits, rem);
        } else {
            enc_direct_bits(e, rem >> 4, fbits - 4);
            enc_bittree_rev(e, P_ALIGN, 4, rem & 15);
        }
    }
}

static inline uint8_t dec_next_byte(RangeDec *d) {
    if (d->in_pos < d->in_end) {
        return d->in_buf[d->in_pos++];
    }
    return 0;
}

static void dec_init(RangeDec *d, const uint8_t *buf, int64_t start, int64_t end, int32_t *probs) {
    d->rg = 4294967295LL;
    d->cd = 0;
    d->in_buf = buf;
    d->in_pos = start;
    d->in_end = end;
    d->probs = probs;
    (void)dec_next_byte(d); /* leading 0x00 byte */
    for (int i = 0; i < 4; i++) {
        d->cd = (d->cd << 8) | (int64_t)dec_next_byte(d);
    }
}

static inline int dec_bit(RangeDec *d, int idx) {
    int32_t p = d->probs[idx];
    int64_t bound = (d->rg >> 11) * (int64_t)p;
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
    if (d->rg < K_TOP_VALUE) {
        d->rg <<= 8;
        d->cd = (d->cd << 8) | (int64_t)dec_next_byte(d);
    }
    return bit;
}

static int dec_direct_bits(RangeDec *d, int nbits) {
    int res = 0;
    for (int i = 0; i < nbits; i++) {
        d->rg >>= 1;
        res <<= 1;
        if (d->cd >= d->rg) {
            d->cd -= d->rg;
            res |= 1;
        }
        if (d->rg < K_TOP_VALUE) {
            d->rg <<= 8;
            d->cd = (d->cd << 8) | (int64_t)dec_next_byte(d);
        }
    }
    return res;
}

static int dec_bittree(RangeDec *d, int base, int nbits) {
    int m = 1;
    for (int i = 0; i < nbits; i++) {
        m = (m << 1) | dec_bit(d, base + m);
    }
    return m - (1 << nbits);
}

static int dec_bittree_rev(RangeDec *d, int base, int nbits) {
    int m = 1;
    int sym = 0;
    for (int i = 0; i < nbits; i++) {
        int bit = dec_bit(d, base + m);
        m = (m << 1) | bit;
        sym |= (bit << i);
    }
    return sym;
}

static int dec_len(RangeDec *d, int base, int pos_state) {
    if (dec_bit(d, base) == 0) {
        return dec_bittree(d, base + 2 + pos_state * 8, 3);
    }
    if (dec_bit(d, base + 1) == 0) {
        return 8 + dec_bittree(d, base + 34 + pos_state * 8, 3);
    }
    return 16 + dec_bittree(d, base + 66, 8);
}

static uint8_t dec_literal(RangeDec *d, int prev_byte, int state, int match_byte) {
    int base = P_LITERAL + (prev_byte >> 5) * 768;
    int m = 1;
    if (state < 7) {
        for (int i = 0; i < 8; i++) {
            m = (m << 1) | dec_bit(d, base + m);
        }
    } else {
        int matched = 1;
        for (int i = 7; i >= 0; i--) {
            int bit;
            if (matched) {
                int mbit = (match_byte >> i) & 1;
                bit = dec_bit(d, base + ((1 + mbit) << 8) + m);
                if (mbit != bit) matched = 0;
            } else {
                bit = dec_bit(d, base + m);
            }
            m = (m << 1) | bit;
        }
    }
    return (uint8_t)(m & 255);
}

static int dec_dist(RangeDec *d, int len_m2) {
    int len_st = len_m2 < 3 ? len_m2 : 3;
    int slot = dec_bittree(d, P_POS_SLOT + len_st * 64, 6);
    if (slot < 4) return slot;
    int fbits = (slot >> 1) - 1;
    int dist = (2 | (slot & 1)) << fbits;
    if (slot < 14) {
        dist += dec_bittree_rev(d, P_SPEC_POS + dist - slot, fbits);
    } else {
        dist += dec_direct_bits(d, fbits - 4) << 4;
        dist += dec_bittree_rev(d, P_ALIGN, 4);
    }
    return dist;
}

static int push_str(uint8_t *dst, int pos, int limit, const char *s) {
    for (int i = 0; s[i] != '\0' && pos < limit; i++) {
        dst[pos++] = (uint8_t)s[i];
    }
    return pos;
}

static int push_2d(uint8_t *dst, int pos, int limit, int v) {
    int x = v % 100;
    if (x < 0) x += 100;
    if (pos < limit) dst[pos++] = (uint8_t)(48 + x / 10);
    if (pos < limit) dst[pos++] = (uint8_t)(48 + x % 10);
    return pos;
}

static void gen_chunk(uint8_t *dst, int stream_id, int chunk_idx) {
    int64_t rng = next_rng((int64_t)stream_id * 1315423911LL + (int64_t)chunk_idx * 2654435761LL + 17LL);
    int kind = chunk_idx & 3;
    int pos = 0;
    if (kind == 0) {
        static const char *svcs[4] = {"auth-api", "edge-gw", "order-db", "cache-nd"};
        int rec = 0;
        while (pos < CHUNK_SIZE) {
            rng = next_rng(rng);
            pos = push_str(dst, pos, CHUNK_SIZE, "{\"ts\":17351");
            pos = push_2d(dst, pos, CHUNK_SIZE, stream_id * 3 + rec);
            pos = push_str(dst, pos, CHUNK_SIZE, ",\"svc\":\"");
            pos = push_str(dst, pos, CHUNK_SIZE, svcs[(rng >> 16) & 3]);
            pos = push_str(dst, pos, CHUNK_SIZE, "\",\"lat\":");
            pos = push_2d(dst, pos, CHUNK_SIZE, (int)((rng >> 20) & 63) + 12);
            pos = push_str(dst, pos, CHUNK_SIZE, ",\"code\":");
            pos = push_str(dst, pos, CHUNK_SIZE, ((rng >> 14) & 7) != 0 ? "200,\"ok\":true}\n" : "503,\"ok\":false}\n");
            rec++;
        }
    } else if (kind == 1) {
        int recs = CHUNK_SIZE / 16;
        for (int r = 0; r < recs; r++) {
            rng = next_rng(rng);
            int sid = (r & 15) + (stream_id & 3) * 16;
            int val = 1000 + (r & 15) * 11 + (int)((rng >> 20) & 15);
            int w0 = stream_id * 2048 + r * 4;
            int w1 = (sid & 65535) | ((val & 65535) << 16);
            int w2 = ((r & 7) == 0) ? 131587 : 65537;
            int w3 = sid * 29 + (val & 31);
            int ws[4] = {w0, w1, w2, w3};
            for (int k = 0; k < 16; k++) {
                dst[pos++] = (uint8_t)((ws[k >> 2] >> ((k & 3) * 8)) & 255);
            }
        }
    } else if (kind == 2) {
        static const char *ops[4] = {"  let acc = bitXor(acc, ", "  let nxt = shr(val, ", "  if cur < limit { set(", "  emit_node(ctx, slot, "};
        int ln = 0;
        while (pos < CHUNK_SIZE) {
            rng = next_rng(rng);
            pos = push_str(dst, pos, CHUNK_SIZE, ops[(rng >> 17) & 3]);
            pos = push_2d(dst, pos, CHUNK_SIZE, (int)((rng >> 21) & 31) + (stream_id & 7) * 4);
            pos = push_str(dst, pos, CHUNK_SIZE, ", ");
            pos = push_2d(dst, pos, CHUNK_SIZE, ln + (int)((rng >> 26) & 7));
            pos = push_str(dst, pos, CHUNK_SIZE, ");\n");
            ln++;
        }
    } else {
        static const char *b64 = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
        int recs = CHUNK_SIZE / 16;
        for (int r = 0; r < recs; r++) {
            rng = next_rng(rng);
            if ((r & 3) == 3) {
                for (int k = 0; k < 16; k++) {
                    rng = next_rng(rng);
                    dst[pos++] = (uint8_t)b64[(rng >> 22) & 63];
                }
            } else {
                int tag = (r & 7) + (stream_id & 7) * 8;
                int base = 32 + ((r & 3) * 16);
                for (int k = 0; k < 16; k++) {
                    dst[pos++] = (uint8_t)((k < 4) ? (tag + k) : (base + (k & 7) + ((int)((rng >> 24) & 3))));
                }
            }
        }
    }
}

static inline int hash3(const uint8_t *src, int p) {
    int64_t v = (int64_t)src[p] + ((int64_t)src[p + 1] << 8) + ((int64_t)src[p + 2] << 16);
    return (int)(((v * 2654435761LL) & 4294967295LL) >> 20) & HASH_MASK;
}

static inline int match_len_at(const uint8_t *src, int p1, int p2, int limit) {
    int l = 0;
    while (l < limit && src[p1 + l] == src[p2 + l]) {
        l++;
    }
    return l;
}

static void encode_lzma_chunk(
    const uint8_t *src, int chunk_start, int chunk_end, int dict_origin,
    int32_t *probs, int *state_io, int reps[4],
    int32_t *head, int32_t *prev,
    RangeEnc *rc, BenchAcc *acc
) {
    rc->lo = 0;
    rc->rg = 4294967295LL;
    rc->cache = 0;
    rc->cache_sz = 1;
    rc->out_len = 0;
    rc->probs = probs;

    int st = *state_io;
    int r0 = reps[0], r1 = reps[1], r2 = reps[2], r3 = reps[3];
    int pos = chunk_start;

    while (pos < chunk_end) {
        int avail = chunk_end - pos;
        int max_l = avail < MAX_MATCH_LEN ? avail : MAX_MATCH_LEN;
        int pos_st = pos & 3;

        /* Check rep0..rep3 */
        int best_rep_idx = -1;
        int best_rep_len = 1;
        int shortrep_ok = 0;
        int rarr[4] = {r0, r1, r2, r3};
        for (int ri = 0; ri < 4; ri++) {
            int ref = pos - rarr[ri] - 1;
            if (ref >= dict_origin) {
                if (ri == 0 && src[ref] == src[pos]) {
                    shortrep_ok = 1;
                }
                if (max_l >= 2 && src[ref] == src[pos] && src[ref + 1] == src[pos + 1]) {
                    int rl = 2 + match_len_at(src, ref + 2, pos + 2, max_l - 2);
                    if (rl > best_rep_len) {
                        best_rep_len = rl;
                        best_rep_idx = ri;
                    }
                }
            }
        }

        /* Probe 3-byte hash chain */
        int best_mlen = 2;
        int best_mdist = 0;
        if (avail >= 3) {
            int h = hash3(src, pos);
            int cur = head[h];
            prev[pos & WIN_MASK] = cur;
            head[h] = pos;

            int min_p = pos - WIN_SIZE;
            if (min_p < dict_origin) min_p = dict_origin;
            int steps = 0;
            while (cur >= min_p && steps < MAX_CHAIN) {
                if (src[cur + best_mlen] == src[pos + best_mlen] &&
                    src[cur] == src[pos] && src[cur + 1] == src[pos + 1] && src[cur + 2] == src[pos + 2]) {
                    int ml = 3 + match_len_at(src, cur + 3, pos + 3, max_l - 3);
                    if (ml > best_mlen) {
                        best_mlen = ml;
                        best_mdist = pos - cur - 1;
                        if (ml == max_l) break;
                    }
                }
                int nxt = prev[cur & WIN_MASK];
                if (nxt >= cur) break;
                cur = nxt;
                steps++;
            }
        }

        int step = 1;
        if (best_rep_idx >= 0 && (best_rep_len >= best_mlen || (best_rep_len >= 3 && best_mlen < best_rep_len + 2))) {
            /* Emit Rep Match */
            enc_bit(rc, P_IS_MATCH + st * 4 + pos_st, 1);
            enc_bit(rc, P_IS_REP + st, 1);
            if (best_rep_idx == 0) {
                enc_bit(rc, P_IS_REP_G0 + st, 0);
                enc_bit(rc, P_IS_REP0_LONG + st * 4 + pos_st, 1);
            } else {
                enc_bit(rc, P_IS_REP_G0 + st, 1);
                if (best_rep_idx == 1) {
                    enc_bit(rc, P_IS_REP_G1 + st, 0);
                    int tmp = r1; r1 = r0; r0 = tmp;
                } else {
                    enc_bit(rc, P_IS_REP_G1 + st, 1);
                    if (best_rep_idx == 2) {
                        enc_bit(rc, P_IS_REP_G2 + st, 0);
                        int tmp = r2; r2 = r1; r1 = r0; r0 = tmp;
                    } else {
                        enc_bit(rc, P_IS_REP_G2 + st, 1);
                        int tmp = r3; r3 = r2; r2 = r1; r1 = r0; r0 = tmp;
                    }
                }
            }
            enc_len(rc, P_REP_LEN, best_rep_len - 2, pos_st);
            st = state_rep(st);
            acc->reps++;
            step = best_rep_len;
        } else if (best_mlen >= 3) {
            /* Emit Normal Match */
            enc_bit(rc, P_IS_MATCH + st * 4 + pos_st, 1);
            enc_bit(rc, P_IS_REP + st, 0);
            enc_len(rc, P_MATCH_LEN, best_mlen - 2, pos_st);
            enc_dist(rc, best_mdist, best_mlen - 2);
            r3 = r2; r2 = r1; r1 = r0; r0 = best_mdist;
            st = state_match(st);
            acc->matches++;
            step = best_mlen;
        } else if (shortrep_ok) {
            /* Emit ShortRep */
            enc_bit(rc, P_IS_MATCH + st * 4 + pos_st, 1);
            enc_bit(rc, P_IS_REP + st, 1);
            enc_bit(rc, P_IS_REP_G0 + st, 0);
            enc_bit(rc, P_IS_REP0_LONG + st * 4 + pos_st, 0);
            st = state_shortrep(st);
            acc->sreps++;
            step = 1;
        } else {
            /* Emit Literal */
            enc_bit(rc, P_IS_MATCH + st * 4 + pos_st, 0);
            int prev_b = (pos > dict_origin) ? (int)src[pos - 1] : 0;
            int match_b = (st >= 7 && pos - r0 - 1 >= dict_origin) ? (int)src[pos - r0 - 1] : 0;
            enc_literal(rc, prev_b, st, match_b, (int)src[pos]);
            st = state_lit(st);
            acc->lits++;
            step = 1;
        }

        /* Insert skipped positions into hash chain */
        if (step > 1) {
            for (int k = 1; k < step; k++) {
                int p2 = pos + k;
                if (p2 + 3 <= chunk_end) {
                    int h2 = hash3(src, p2);
                    prev[p2 & WIN_MASK] = head[h2];
                    head[h2] = p2;
                }
            }
        }
        pos += step;
    }

    for (int i = 0; i < 5; i++) {
        enc_shift_low(rc);
    }

    *state_io = st;
    reps[0] = r0; reps[1] = r1; reps[2] = r2; reps[3] = r3;
}

static void decode_lzma_chunk(
    const uint8_t *comp, int64_t comp_start, int64_t comp_end,
    uint8_t *dst, int chunk_start, int chunk_end, int dict_origin,
    int32_t *probs, int *state_io, int reps[4]
) {
    RangeDec rd;
    dec_init(&rd, comp, comp_start, comp_end, probs);

    int st = *state_io;
    int r0 = reps[0], r1 = reps[1], r2 = reps[2], r3 = reps[3];
    int pos = chunk_start;

    while (pos < chunk_end) {
        int pos_st = pos & 3;
        if (dec_bit(&rd, P_IS_MATCH + st * 4 + pos_st) == 0) {
            int prev_b = (pos > dict_origin) ? (int)dst[pos - 1] : 0;
            int match_b = (st >= 7 && pos - r0 - 1 >= dict_origin) ? (int)dst[pos - r0 - 1] : 0;
            dst[pos++] = dec_literal(&rd, prev_b, st, match_b);
            st = state_lit(st);
        } else {
            int len;
            if (dec_bit(&rd, P_IS_REP + st) == 1) {
                if (dec_bit(&rd, P_IS_REP_G0 + st) == 0) {
                    if (dec_bit(&rd, P_IS_REP0_LONG + st * 4 + pos_st) == 0) {
                        dst[pos] = dst[pos - r0 - 1];
                        pos++;
                        st = state_shortrep(st);
                        continue;
                    }
                } else {
                    int dist;
                    if (dec_bit(&rd, P_IS_REP_G1 + st) == 0) {
                        dist = r1;
                    } else {
                        if (dec_bit(&rd, P_IS_REP_G2 + st) == 0) {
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
                len = 2 + dec_len(&rd, P_REP_LEN, pos_st);
                st = state_rep(st);
            } else {
                r3 = r2; r2 = r1; r1 = r0;
                int len_m2 = dec_len(&rd, P_MATCH_LEN, pos_st);
                r0 = dec_dist(&rd, len_m2);
                len = 2 + len_m2;
                st = state_match(st);
            }
            for (int k = 0; k < len && pos < chunk_end; k++) {
                dst[pos] = dst[pos - r0 - 1];
                pos++;
            }
        }
    }

    *state_io = st;
    reps[0] = r0; reps[1] = r1; reps[2] = r2; reps[3] = r3;
}

static void run_stream(int stream_id, BenchAcc *acc) {
    uint8_t *src = (uint8_t *)malloc(STREAM_SIZE);
    uint8_t *dec = (uint8_t *)malloc(STREAM_SIZE);
    uint8_t *lzma2 = (uint8_t *)malloc((size_t)(STREAM_SIZE + 4096));
    int32_t *enc_probs = (int32_t *)malloc(NUM_PROBS * sizeof(int32_t));
    int32_t *dec_probs = (int32_t *)malloc(NUM_PROBS * sizeof(int32_t));
    int32_t *head = (int32_t *)malloc(HASH_SIZE * sizeof(int32_t));
    int32_t *prev = (int32_t *)malloc(WIN_SIZE * sizeof(int32_t));
    if (!src || !dec || !lzma2 || !enc_probs || !dec_probs || !head || !prev) exit(1);

    for (int ci = 0; ci < CHUNKS_PER_STREAM; ci++) {
        gen_chunk(src + ci * CHUNK_SIZE, stream_id, ci);
    }

    RangeEnc rc;
    rc.out_cap = CHUNK_SIZE + 4096;
    rc.out = (uint8_t *)malloc((size_t)rc.out_cap);
    if (!rc.out) exit(1);

    /* Encode 4 LZMA2 chunks into framed stream */
    static const int ctrl_plan[4] = {0xE0, 0x80, 0xC0, 0x80};
    int64_t l2_pos = 0;
    int enc_state = 0;
    int enc_reps[4] = {0, 0, 0, 0};
    int enc_dict_origin = 0;

    for (int ci = 0; ci < CHUNKS_PER_STREAM; ci++) {
        int ctrl = ctrl_plan[ci];
        int c_start = ci * CHUNK_SIZE;
        int c_end = c_start + CHUNK_SIZE;

        if (ctrl == 0xE0) {
            for (int i = 0; i < HASH_SIZE; i++) head[i] = -1;
            for (int i = 0; i < WIN_SIZE; i++) prev[i] = -1;
            init_probs(enc_probs);
            enc_state = 0;
            enc_reps[0] = enc_reps[1] = enc_reps[2] = enc_reps[3] = 0;
            enc_dict_origin = c_start;
        } else if (ctrl == 0xC0) {
            init_probs(enc_probs);
            enc_state = 0;
            enc_reps[0] = enc_reps[1] = enc_reps[2] = enc_reps[3] = 0;
        }

        encode_lzma_chunk(src, c_start, c_end, enc_dict_origin, enc_probs, &enc_state, enc_reps, head, prev, &rc, acc);

        int u_m1 = CHUNK_SIZE - 1;
        if (rc.out_len < CHUNK_SIZE) {
            int c_m1 = (int)(rc.out_len - 1);
            lzma2[l2_pos++] = (uint8_t)(ctrl | ((u_m1 >> 16) & 31));
            lzma2[l2_pos++] = (uint8_t)((u_m1 >> 8) & 255);
            lzma2[l2_pos++] = (uint8_t)(u_m1 & 255);
            lzma2[l2_pos++] = (uint8_t)((c_m1 >> 8) & 255);
            lzma2[l2_pos++] = (uint8_t)(c_m1 & 255);
            if (ctrl == 0xE0) {
                lzma2[l2_pos++] = 0x5D; /* lc=3, lp=0, pb=2 */
            }
            memcpy(lzma2 + l2_pos, rc.out, (size_t)rc.out_len);
            l2_pos += rc.out_len;
        } else {
            lzma2[l2_pos++] = 0x02; /* uncompressed chunk */
            lzma2[l2_pos++] = (uint8_t)((u_m1 >> 8) & 255);
            lzma2[l2_pos++] = (uint8_t)(u_m1 & 255);
            memcpy(lzma2 + l2_pos, src + c_start, CHUNK_SIZE);
            l2_pos += CHUNK_SIZE;
        }
    }
    lzma2[l2_pos++] = 0x00; /* LZMA2 end-of-stream marker */

    /* Decode LZMA2 stream */
    int64_t rp = 0;
    int dec_pos = 0;
    int dec_state = 0;
    int dec_reps[4] = {0, 0, 0, 0};
    int dec_dict_origin = 0;

    while (rp < l2_pos) {
        uint8_t ctrl = lzma2[rp++];
        if (ctrl == 0x00) break;
        if (ctrl == 0x01 || ctrl == 0x02) {
            int u_len = (((int)lzma2[rp] << 8) | (int)lzma2[rp + 1]) + 1;
            rp += 2;
            if (ctrl == 0x01) dec_dict_origin = dec_pos;
            memcpy(dec + dec_pos, lzma2 + rp, (size_t)u_len);
            rp += u_len;
            dec_pos += u_len;
        } else {
            int u_len = (((int)(ctrl & 31) << 16) | ((int)lzma2[rp] << 8) | (int)lzma2[rp + 1]) + 1;
            int c_len = (((int)lzma2[rp + 2] << 8) | (int)lzma2[rp + 3]) + 1;
            rp += 4;
            int reset_mode = (ctrl >> 5) & 3;
            if (reset_mode == 3) {
                /* 0xE0: reset dict, state, props */
                (void)lzma2[rp++]; /* props 0x5D */
                dec_dict_origin = dec_pos;
                init_probs(dec_probs);
                dec_state = 0;
                dec_reps[0] = dec_reps[1] = dec_reps[2] = dec_reps[3] = 0;
            } else if (reset_mode == 2) {
                /* 0xC0: reset state & probs */
                init_probs(dec_probs);
                dec_state = 0;
                dec_reps[0] = dec_reps[1] = dec_reps[2] = dec_reps[3] = 0;
            }
            decode_lzma_chunk(lzma2, rp, rp + c_len, dec, dec_pos, dec_pos + u_len, dec_dict_origin, dec_probs, &dec_state, dec_reps);
            rp += c_len;
            dec_pos += u_len;
        }
    }

    /* Verify round-trip and update FNV-1a checksum */
    acc->raw_bytes += STREAM_SIZE;
    acc->comp_bytes += l2_pos;
    for (int ci = 0; ci < CHUNKS_PER_STREAM; ci++) {
        int c_start = ci * CHUNK_SIZE;
        int ok = (dec_pos == STREAM_SIZE);
        for (int i = 0; i < CHUNK_SIZE; i++) {
            uint8_t db = dec[c_start + i];
            if (db != src[c_start + i]) ok = 0;
            acc->fnv64 = fnv_step(acc->fnv64, db);
        }
        if (ok) acc->ok_chunks++;
    }
    for (int64_t i = 0; i < l2_pos; i++) {
        acc->fnv64 = fnv_step(acc->fnv64, lzma2[i]);
    }

    free(rc.out);
    free(prev);
    free(head);
    free(dec_probs);
    free(enc_probs);
    free(lzma2);
    free(dec);
    free(src);
}

static int parse_scale(int argc, char **argv) {
    if (argc <= 1) return 1;
    const char *s = argv[1];
    if (s[0] == '\0') return 1;
    int64_t v = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        int d = (int)s[i] - 48;
        if (d < 0 || d > 9 || v * 10 + d > 1000000) return 1;
        v = v * 10 + d;
    }
    return v > 0 ? (int)v : 1;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    int total_streams = scale * STREAMS_PER_SCALE;
    int total_chunks = total_streams * CHUNKS_PER_STREAM;

    BenchAcc acc;
    memset(&acc, 0, sizeof(acc));
    acc.fnv64 = 14695981039346656037ULL;

    for (int s = 0; s < total_streams; s++) {
        run_stream(s, &acc);
    }

    printf(
        "comp_lzma2_range_coder scale=%d streams=%d chunks=%d ok=%lld raw=%lld comp=%lld lits=%lld matches=%lld reps=%lld sreps=%lld fnv64=%016llx\n",
        scale,
        total_streams,
        total_chunks,
        (long long)acc.ok_chunks,
        (long long)acc.raw_bytes,
        (long long)acc.comp_bytes,
        (long long)acc.lits,
        (long long)acc.matches,
        (long long)acc.reps,
        (long long)acc.sreps,
        (unsigned long long)acc.fnv64
    );
    return 0;
}
