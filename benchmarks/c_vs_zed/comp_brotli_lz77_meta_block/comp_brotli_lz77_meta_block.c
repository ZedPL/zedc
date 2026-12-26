/*
 * Deterministic Brotli-Style LZ77 Meta-Block Codec with 4-Entry Distance Ring Buffer,
 * Block-Type Switching, 64-Context Clustered Canonical Prefix Coding, and Lossless
 * Roundtrip Verification Benchmark (C99 Reference).
 *
 * Compiles with: gcc -std=c99 -O3 -ffp-contract=off comp_brotli_lz77_meta_block.c -lm
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    META_BLOCKS_PER_SCALE = 16,
    BLOCK_SIZE = 4096,
    WIN_SIZE = 4096,
    HASH_SIZE = 4096,
    HASH_MASK = 4095,
    MAX_CHAIN = 16,
    MIN_MATCH = 4,
    MAX_MATCH = 128,
    NUM_LIT_CTX = 64,
    NUM_LIT_TREES = 4,
    LIT_ALPHA = 256,
    INS_ALPHA = 25,
    COPY_ALPHA = 16,
    COPY_EOB = 15,
    DIST_ALPHA = 40,
    MAX_BL = 12,
    LUT_SIZE = 4096,
    LUT_MASK = 4095
};

#define HASH_MULT 506832829u
#define U32_MASK 0xFFFFFFFFu

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Fnv64;

typedef struct {
    int64_t r0;
    int64_t r1;
    int64_t r2;
    int64_t r3;
} DistRing;

typedef struct {
    int64_t bl[LIT_ALPHA];
    int64_t code[LIT_ALPHA];
    int64_t lut[LUT_SIZE];
    int64_t n_syms;
} HuffTable;

typedef struct {
    uint8_t *bytes;
    int64_t len;
    int64_t cap;
    int64_t acc;
    int64_t cnt;
    int64_t total_bits;
} BitWriter;

typedef struct {
    const uint8_t *bytes;
    int64_t len;
    int64_t pos;
    int64_t acc;
    int64_t cnt;
    int64_t bits_read;
} BitReader;

typedef struct {
    int64_t ins_len[BLOCK_SIZE + 1];
    int64_t copy_len[BLOCK_SIZE + 1];
    int64_t dist_sym[BLOCK_SIZE + 1];
    int64_t dist_eb[BLOCK_SIZE + 1];
    int64_t dist_ex[BLOCK_SIZE + 1];
    int64_t n_cmds;
    uint8_t lits[BLOCK_SIZE];
    int64_t n_lits;
    int64_t matches;
    int64_t ring_hits;
    int64_t delta_hits;
    int64_t lazy_wins;
} LzMetaBlock;

typedef struct {
    int64_t comp_bytes;
    int64_t comp_bits;
    int64_t literals;
    int64_t matches;
    int64_t ring_hits;
    int64_t delta_hits;
    int64_t lazy_wins;
    int64_t block_switches;
    int64_t blocks_ok;
    int64_t mismatches;
    Fnv64 raw_fnv;
    Fnv64 comp_fnv;
    Fnv64 dec_fnv;
} BenchStats;

static Fnv64 fnv_init(void) {
    Fnv64 h = {3421674724u, 2216829733u};
    return h;
}

static Fnv64 fnv_byte(Fnv64 h, int64_t b) {
    uint64_t x = (uint64_t)(h.lo ^ (uint32_t)(b & 255));
    uint64_t prod = x * 435ULL;
    uint64_t hi = ((uint64_t)h.hi * 435ULL + (prod >> 32) + ((x & 0xFFFFFFULL) << 8)) & U32_MASK;
    uint64_t lo = prod & U32_MASK;
    Fnv64 out = {(uint32_t)hi, (uint32_t)lo};
    return out;
}

static Fnv64 fnv_i64(Fnv64 h, int64_t v) {
    Fnv64 cur = h;
    for (int i = 0; i < 8; ++i) {
        cur = fnv_byte(cur, (v >> (i * 8)) & 255);
    }
    return cur;
}

static uint32_t next_rng(uint32_t s) {
    return (uint32_t)(((uint64_t)s * 1664525ULL + 1013904223ULL) & U32_MASK);
}

static void gen_meta_block(int64_t blk, uint8_t *out) {
    static const char *const kPhrases[8] = {
        "{\"meta_block\":1,\"ctx_mode\":\"utf8\",\"ring\":[4,11,15,16],\"status\":\"ok\"}\n",
        "<section class=\"brotli-frame\" data-window=\"4096\" data-trees=\"4\">",
        "key=distance_cache;val=ring_buffer_delta_plus_minus_3;ok=true;\n",
        "SELECT block_id, ctx_id, prefix_len FROM meta_blocks WHERE ok=1;\n",
        "header:version=2;encoding=canonical_prefix;checksum=fnv1a64;\n",
        "payload_record_0123456789_ABCDEF_payload_record_0123456789\n",
        "{\"node\":\"lz77\",\"lazy\":true,\"chain\":16,\"min_match\":4}\n",
        "packet_seq=0042;stride=11;delta=-2;verify=roundtrip_exact;\n"
    };
    uint32_t rng = (uint32_t)(((uint64_t)(blk + 1) * 2654435761ULL + 17ULL) & U32_MASK);
    int64_t pos = 0;
    while (pos < BLOCK_SIZE) {
        rng = next_rng(rng);
        int64_t regime = (int64_t)((rng >> 16) % 5);
        if (regime == 0 || regime == 1) {
            int64_t pidx = (int64_t)((rng >> 8) & 7);
            const char *p = kPhrases[pidx];
            int64_t plen = (int64_t)strlen(p);
            int64_t reps = 1 + (int64_t)((rng >> 24) & 3);
            for (int64_t r = 0; r < reps && pos < BLOCK_SIZE; ++r) {
                for (int64_t j = 0; j < plen && pos < BLOCK_SIZE; ++j) {
                    uint8_t ch = (uint8_t)p[j];
                    if (r > 0 && j == 12 && ch >= '0' && ch <= '9') {
                        ch = (uint8_t)('0' + ((ch - '0' + r + blk) % 10));
                    }
                    out[pos++] = ch;
                }
            }
        } else if (regime == 2) {
            int64_t strides[4] = {4, 11, 15, 16};
            int64_t stride = strides[(rng >> 20) & 3];
            int64_t span = 32 + (int64_t)((rng >> 8) & 63);
            uint8_t base = (uint8_t)(128 + ((rng >> 4) & 63));
            for (int64_t j = 0; j < span && pos < BLOCK_SIZE; ++j) {
                if (j >= stride && pos >= stride && ((j + blk) & 7) != 0) {
                    out[pos] = out[pos - stride];
                } else {
                    out[pos] = (uint8_t)((base + (j % stride) * 7 + (blk & 15)) & 255);
                }
                pos++;
            }
        } else if (regime == 3) {
            int64_t back = 16 + (int64_t)((rng >> 8) & 255);
            int64_t span = 12 + (int64_t)((rng >> 20) & 31);
            for (int64_t j = 0; j < span && pos < BLOCK_SIZE; ++j) {
                if (pos >= back) {
                    out[pos] = out[pos - back];
                } else {
                    rng = next_rng(rng);
                    out[pos] = (uint8_t)((rng >> 16) & 255);
                }
                pos++;
            }
        } else {
            int64_t span = 16 + (int64_t)((rng >> 12) & 31);
            for (int64_t j = 0; j < span && pos < BLOCK_SIZE; ++j) {
                rng = next_rng(rng);
                out[pos++] = (uint8_t)((rng >> 16) & 255);
            }
        }
    }
}

static DistRing ring_init(void) {
    DistRing r = {4, 11, 15, 16};
    return r;
}

static DistRing ring_push(DistRing r, int64_t dist) {
    DistRing out = {dist, r.r0, r.r1, r.r2};
    return out;
}

static int64_t ring_match_sym(DistRing r, int64_t dist) {
    if (dist == r.r0) return 0;
    if (dist == r.r1) return 1;
    if (dist == r.r2) return 2;
    if (dist == r.r3) return 3;
    if (dist == r.r0 - 1) return 4;
    if (dist == r.r0 + 1) return 5;
    if (dist == r.r0 - 2) return 6;
    if (dist == r.r0 + 2) return 7;
    if (dist == r.r0 - 3) return 8;
    if (dist == r.r0 + 3) return 9;
    if (dist == r.r1 - 1) return 10;
    if (dist == r.r1 + 1) return 11;
    if (dist == r.r1 - 2) return 12;
    if (dist == r.r1 + 2) return 13;
    if (dist == r.r1 - 3) return 14;
    if (dist == r.r1 + 3) return 15;
    return -1;
}

static int64_t ring_decode_short(DistRing r, int64_t sym) {
    if (sym == 0) return r.r0;
    if (sym == 1) return r.r1;
    if (sym == 2) return r.r2;
    if (sym == 3) return r.r3;
    if (sym == 4) return r.r0 - 1;
    if (sym == 5) return r.r0 + 1;
    if (sym == 6) return r.r0 - 2;
    if (sym == 7) return r.r0 + 2;
    if (sym == 8) return r.r0 - 3;
    if (sym == 9) return r.r0 + 3;
    if (sym == 10) return r.r1 - 1;
    if (sym == 11) return r.r1 + 1;
    if (sym == 12) return r.r1 - 2;
    if (sym == 13) return r.r1 + 2;
    if (sym == 14) return r.r1 - 3;
    return r.r1 + 3;
}

static void encode_dist_explicit(int64_t dist, int64_t *sym, int64_t *eb, int64_t *ex) {
    if (dist <= 4) {
        *sym = 16 + (dist - 1);
        *eb = 0;
        *ex = 0;
        return;
    }
    int64_t d = dist - 1;
    int64_t msb = 0;
    int64_t tmp = d;
    while (tmp > 1) {
        tmp >>= 1;
        msb++;
    }
    int64_t extra_bits = msb - 1;
    int64_t half = (d >> extra_bits) & 1;
    int64_t base = ((2 + half) << extra_bits) + 1;
    *sym = 16 + 2 * (extra_bits + 1) + half;
    *eb = extra_bits;
    *ex = dist - base;
}

static void decode_dist_prefix(int64_t sym, int64_t *base, int64_t *eb) {
    int64_t idx = sym - 16;
    if (idx < 4) {
        *base = idx + 1;
        *eb = 0;
        return;
    }
    int64_t extra_bits = (idx >> 1) - 1;
    int64_t half = idx & 1;
    *base = ((2 + half) << extra_bits) + 1;
    *eb = extra_bits;
}

static void encode_ins_len(int64_t val, int64_t *sym, int64_t *eb, int64_t *ex) {
    if (val < 4) {
        *sym = val;
        *eb = 0;
        *ex = 0;
        return;
    }
    if (val >= 4096) {
        *sym = 24;
        *eb = 0;
        *ex = 0;
        return;
    }
    int64_t msb = 0;
    int64_t tmp = val;
    while (tmp > 1) {
        tmp >>= 1;
        msb++;
    }
    int64_t extra_bits = msb - 1;
    int64_t half = (val >> extra_bits) & 1;
    int64_t base = (2 + half) << extra_bits;
    *sym = 2 * (extra_bits + 1) + half;
    *eb = extra_bits;
    *ex = val - base;
}

static void decode_ins_prefix(int64_t sym, int64_t *base, int64_t *eb) {
    if (sym < 4) {
        *base = sym;
        *eb = 0;
        return;
    }
    if (sym == 24) {
        *base = 4096;
        *eb = 0;
        return;
    }
    int64_t extra_bits = (sym >> 1) - 1;
    int64_t half = sym & 1;
    *base = (2 + half) << extra_bits;
    *eb = extra_bits;
}

static void encode_copy_len(int64_t val, int64_t *sym, int64_t *eb, int64_t *ex) {
    int64_t v = val - 4;
    if (v < 4) {
        *sym = v;
        *eb = 0;
        *ex = 0;
        return;
    }
    int64_t msb = 0;
    int64_t tmp = v;
    while (tmp > 1) {
        tmp >>= 1;
        msb++;
    }
    int64_t extra_bits = msb - 1;
    int64_t half = (v >> extra_bits) & 1;
    int64_t base = (2 + half) << extra_bits;
    *sym = 2 * (extra_bits + 1) + half;
    *eb = extra_bits;
    *ex = v - base;
}

static void decode_copy_prefix(int64_t sym, int64_t *base, int64_t *eb) {
    if (sym < 4) {
        *base = 4 + sym;
        *eb = 0;
        return;
    }
    int64_t extra_bits = (sym >> 1) - 1;
    int64_t half = sym & 1;
    *base = 4 + ((2 + half) << extra_bits);
    *eb = extra_bits;
}

static int64_t hash4(const uint8_t *raw, int64_t pos) {
    uint64_t v = (uint64_t)raw[pos] | ((uint64_t)raw[pos + 1] << 8) |
                 ((uint64_t)raw[pos + 2] << 16) | ((uint64_t)raw[pos + 3] << 24);
    uint64_t h = (v * (uint64_t)HASH_MULT) & U32_MASK;
    return (int64_t)((h >> 20) & HASH_MASK);
}

static int64_t match_score(DistRing ring, int64_t len, int64_t dist) {
    int64_t short_sym = ring_match_sym(ring, dist);
    int64_t dist_cost = 0;
    if (short_sym >= 0) {
        dist_cost = (short_sym < 4) ? 2 : 4;
    } else {
        int64_t s = 0, eb = 0, ex = 0;
        encode_dist_explicit(dist, &s, &eb, &ex);
        dist_cost = 5 + eb;
    }
    return len * 8 - dist_cost;
}

static void find_best_match(
    const uint8_t *raw,
    const int64_t *head,
    const int64_t *prev,
    DistRing ring,
    int64_t pos,
    int64_t *out_len,
    int64_t *out_dist,
    int64_t *out_score
) {
    *out_len = 0;
    *out_dist = 0;
    *out_score = 0;
    if (pos + MIN_MATCH > BLOCK_SIZE) return;
    int64_t h = hash4(raw, pos);
    int64_t cand = head[h];
    int64_t max_len = BLOCK_SIZE - pos;
    if (max_len > MAX_MATCH) max_len = MAX_MATCH;
    int64_t best_len = 0;
    int64_t best_dist = 0;
    int64_t best_score = 0;
    int64_t steps = 0;
    while (cand >= 0 && steps < MAX_CHAIN) {
        int64_t dist = pos - cand;
        if (dist > WIN_SIZE || dist <= 0) break;
        if (raw[cand] == raw[pos] && raw[cand + 1] == raw[pos + 1] &&
            raw[cand + 2] == raw[pos + 2] && raw[cand + 3] == raw[pos + 3]) {
            int64_t mlen = 4;
            while (mlen < max_len && raw[cand + mlen] == raw[pos + mlen]) {
                mlen++;
            }
            int64_t sc = match_score(ring, mlen, dist);
            if (sc > best_score || (sc == best_score && mlen > best_len)) {
                best_len = mlen;
                best_dist = dist;
                best_score = sc;
                if (mlen == max_len) break;
            }
        }
        cand = prev[cand];
        steps++;
    }
    *out_len = best_len;
    *out_dist = best_dist;
    *out_score = best_score;
}

static void lz_encode_meta_block(const uint8_t *raw, LzMetaBlock *lz) {
    int64_t head[HASH_SIZE];
    int64_t prev[BLOCK_SIZE];
    for (int64_t i = 0; i < HASH_SIZE; ++i) head[i] = -1;
    for (int64_t i = 0; i < BLOCK_SIZE; ++i) prev[i] = -1;

    DistRing ring = ring_init();
    lz->n_cmds = 0;
    lz->n_lits = 0;
    lz->matches = 0;
    lz->ring_hits = 0;
    lz->delta_hits = 0;
    lz->lazy_wins = 0;

    int64_t pos = 0;
    int64_t pending_ins = 0;
    while (pos < BLOCK_SIZE) {
        int64_t mlen = 0, mdist = 0, mscore = 0;
        find_best_match(raw, head, prev, ring, pos, &mlen, &mdist, &mscore);

        if (mlen >= MIN_MATCH && pos + 1 + MIN_MATCH <= BLOCK_SIZE) {
            int64_t h0 = hash4(raw, pos);
            prev[pos] = head[h0];
            head[h0] = pos;

            int64_t nlen = 0, ndist = 0, nscore = 0;
            find_best_match(raw, head, prev, ring, pos + 1, &nlen, &ndist, &nscore);
            if (nlen >= MIN_MATCH && nscore > mscore + 6) {
                lz->lits[lz->n_lits++] = raw[pos];
                pending_ins++;
                lz->lazy_wins++;
                pos++;
                continue;
            }

            int64_t ssym = ring_match_sym(ring, mdist);
            int64_t dsym = 0, deb = 0, dex = 0;
            if (ssym >= 0) {
                dsym = ssym;
                if (ssym < 4) lz->ring_hits++;
                else lz->delta_hits++;
            } else {
                encode_dist_explicit(mdist, &dsym, &deb, &dex);
            }
            if (dsym != 0) ring = ring_push(ring, mdist);

            int64_t cidx = lz->n_cmds++;
            lz->ins_len[cidx] = pending_ins;
            lz->copy_len[cidx] = mlen;
            lz->dist_sym[cidx] = dsym;
            lz->dist_eb[cidx] = deb;
            lz->dist_ex[cidx] = dex;
            lz->matches++;
            pending_ins = 0;

            for (int64_t k = 1; k < mlen; ++k) {
                int64_t p = pos + k;
                if (p + MIN_MATCH <= BLOCK_SIZE) {
                    int64_t hk = hash4(raw, p);
                    prev[p] = head[hk];
                    head[hk] = p;
                }
            }
            pos += mlen;
        } else if (mlen >= MIN_MATCH) {
            int64_t ssym = ring_match_sym(ring, mdist);
            int64_t dsym = 0, deb = 0, dex = 0;
            if (ssym >= 0) {
                dsym = ssym;
                if (ssym < 4) lz->ring_hits++;
                else lz->delta_hits++;
            } else {
                encode_dist_explicit(mdist, &dsym, &deb, &dex);
            }
            if (dsym != 0) ring = ring_push(ring, mdist);

            int64_t cidx = lz->n_cmds++;
            lz->ins_len[cidx] = pending_ins;
            lz->copy_len[cidx] = mlen;
            lz->dist_sym[cidx] = dsym;
            lz->dist_eb[cidx] = deb;
            lz->dist_ex[cidx] = dex;
            lz->matches++;
            pending_ins = 0;

            for (int64_t k = 0; k < mlen; ++k) {
                int64_t p = pos + k;
                if (p + MIN_MATCH <= BLOCK_SIZE) {
                    int64_t hk = hash4(raw, p);
                    prev[p] = head[hk];
                    head[hk] = p;
                }
            }
            pos += mlen;
        } else {
            if (pos + MIN_MATCH <= BLOCK_SIZE) {
                int64_t h0 = hash4(raw, pos);
                prev[pos] = head[h0];
                head[h0] = pos;
            }
            lz->lits[lz->n_lits++] = raw[pos];
            pending_ins++;
            pos++;
        }
    }

    int64_t eidx = lz->n_cmds++;
    lz->ins_len[eidx] = pending_ins;
    lz->copy_len[eidx] = 0;
    lz->dist_sym[eidx] = 0;
    lz->dist_eb[eidx] = 0;
    lz->dist_ex[eidx] = 0;
}

static int64_t lit_context(int64_t mode, int64_t p1, int64_t p2) {
    if (mode == 0) {
        return p1 & 63;
    }
    if (mode == 1) {
        return ((p1 >> 2) & 63);
    }
    int64_t c1 = (p1 >> 5) & 7;
    int64_t c2 = (p2 >> 5) & 7;
    return (c1 << 3) | c2;
}

static int64_t byte_block_type(int64_t b) {
    if (b < 64) return 1;
    if (b < 128) return 0;
    return 2;
}

static int64_t reverse_bits(int64_t v, int64_t nb) {
    int64_t out = 0;
    for (int64_t i = 0; i < nb; ++i) {
        out = (out << 1) | ((v >> i) & 1);
    }
    return out;
}

static void build_canonical_lut(HuffTable *ht) {
    int64_t bl_count[MAX_BL + 1];
    int64_t next_code[MAX_BL + 1];
    for (int64_t i = 0; i <= MAX_BL; ++i) {
        bl_count[i] = 0;
        next_code[i] = 0;
    }
    for (int64_t s = 0; s < ht->n_syms; ++s) {
        if (ht->bl[s] > 0) bl_count[ht->bl[s]]++;
    }
    int64_t code = 0;
    for (int64_t bits = 1; bits <= MAX_BL; ++bits) {
        code = (code + bl_count[bits - 1]) << 1;
        next_code[bits] = code;
    }
    for (int64_t i = 0; i < LUT_SIZE; ++i) ht->lut[i] = 0;
    for (int64_t s = 0; s < ht->n_syms; ++s) {
        int64_t len = ht->bl[s];
        if (len > 0) {
            int64_t c = next_code[len]++;
            int64_t rc = reverse_bits(c, len);
            ht->code[s] = rc;
            int64_t step = 1 << len;
            int64_t entry = (s << 4) | len;
            for (int64_t idx = rc; idx < LUT_SIZE; idx += step) {
                ht->lut[idx] = entry;
            }
        } else {
            ht->code[s] = 0;
        }
    }
}

static void build_huff_table(const int64_t *counts, int64_t n_syms, HuffTable *ht) {
    ht->n_syms = n_syms;
    for (int64_t s = 0; s < n_syms; ++s) {
        ht->bl[s] = 0;
        ht->code[s] = 0;
    }

    int64_t active_count = 0;
    int64_t first_sym = -1;
    for (int64_t s = 0; s < n_syms; ++s) {
        if (counts[s] > 0) {
            active_count++;
            if (first_sym < 0) first_sym = s;
        }
    }
    if (active_count == 0) {
        build_canonical_lut(ht);
        return;
    }
    if (active_count == 1) {
        ht->bl[first_sym] = 1;
        build_canonical_lut(ht);
        return;
    }

    int64_t max_nodes = 2 * LIT_ALPHA;
    int64_t weight[2 * LIT_ALPHA];
    int64_t parent[2 * LIT_ALPHA];
    int64_t alive[2 * LIT_ALPHA];
    for (int64_t i = 0; i < max_nodes; ++i) {
        weight[i] = 0;
        parent[i] = -1;
        alive[i] = 0;
    }
    for (int64_t s = 0; s < n_syms; ++s) {
        if (counts[s] > 0) {
            weight[s] = counts[s];
            alive[s] = 1;
        }
    }

    int64_t next_node = n_syms;
    for (int64_t step = 0; step < active_count - 1; ++step) {
        int64_t m1 = -1, m2 = -1;
        for (int64_t i = 0; i < next_node; ++i) {
            if (!alive[i]) continue;
            if (m1 < 0 || weight[i] < weight[m1]) {
                m2 = m1;
                m1 = i;
            } else if (m2 < 0 || weight[i] < weight[m2]) {
                m2 = i;
            }
        }
        alive[m1] = 0;
        alive[m2] = 0;
        parent[m1] = next_node;
        parent[m2] = next_node;
        weight[next_node] = weight[m1] + weight[m2];
        alive[next_node] = 1;
        next_node++;
    }

    for (int64_t s = 0; s < n_syms; ++s) {
        if (counts[s] > 0) {
            int64_t depth = 0;
            int64_t cur = s;
            while (parent[cur] >= 0) {
                depth++;
                cur = parent[cur];
            }
            ht->bl[s] = (depth > MAX_BL) ? MAX_BL : depth;
        }
    }

    int64_t kraft = 0;
    for (int64_t s = 0; s < n_syms; ++s) {
        if (ht->bl[s] > 0) kraft += (1 << (MAX_BL - ht->bl[s]));
    }
    while (kraft > LUT_SIZE) {
        int64_t best = -1;
        for (int64_t s = 0; s < n_syms; ++s) {
            if (ht->bl[s] > 0 && ht->bl[s] < MAX_BL) {
                if (best < 0 || ht->bl[s] > ht->bl[best] ||
                    (ht->bl[s] == ht->bl[best] && counts[s] < counts[best])) {
                    best = s;
                }
            }
        }
        kraft -= (1 << (MAX_BL - ht->bl[best] - 1));
        ht->bl[best]++;
    }
    while (kraft < LUT_SIZE) {
        int64_t best = -1;
        for (int64_t s = 0; s < n_syms; ++s) {
            if (ht->bl[s] > 1) {
                int64_t add = 1 << (MAX_BL - ht->bl[s]);
                if (kraft + add <= LUT_SIZE) {
                    if (best < 0 || ht->bl[s] < ht->bl[best] ||
                        (ht->bl[s] == ht->bl[best] && counts[s] > counts[best])) {
                        best = s;
                    }
                }
            }
        }
        if (best < 0) break;
        kraft += (1 << (MAX_BL - ht->bl[best]));
        ht->bl[best]--;
    }

    build_canonical_lut(ht);
}

static void bw_init(BitWriter *bw) {
    bw->cap = 8192;
    bw->bytes = (uint8_t *)malloc((size_t)bw->cap);
    bw->len = 0;
    bw->acc = 0;
    bw->cnt = 0;
    bw->total_bits = 0;
}

static void bw_put(BitWriter *bw, int64_t val, int64_t nb) {
    if (nb <= 0) return;
    bw->acc |= (val & ((1LL << nb) - 1)) << bw->cnt;
    bw->cnt += nb;
    bw->total_bits += nb;
    while (bw->cnt >= 8) {
        if (bw->len >= bw->cap) {
            bw->cap *= 2;
            bw->bytes = (uint8_t *)realloc(bw->bytes, (size_t)bw->cap);
        }
        bw->bytes[bw->len++] = (uint8_t)(bw->acc & 255);
        bw->acc >>= 8;
        bw->cnt -= 8;
    }
}

static void bw_flush(BitWriter *bw) {
    if (bw->cnt > 0) {
        if (bw->len >= bw->cap) {
            bw->cap *= 2;
            bw->bytes = (uint8_t *)realloc(bw->bytes, (size_t)bw->cap);
        }
        bw->bytes[bw->len++] = (uint8_t)(bw->acc & 255);
        bw->acc = 0;
        bw->cnt = 0;
    }
}

static void br_init(BitReader *br, const uint8_t *bytes, int64_t len) {
    br->bytes = bytes;
    br->len = len;
    br->pos = 0;
    br->acc = 0;
    br->cnt = 0;
    br->bits_read = 0;
}

static void br_fill(BitReader *br, int64_t need) {
    while (br->cnt < need && br->pos < br->len) {
        br->acc |= ((int64_t)br->bytes[br->pos++]) << br->cnt;
        br->cnt += 8;
    }
}

static int64_t br_get(BitReader *br, int64_t nb) {
    if (nb <= 0) return 0;
    br_fill(br, nb);
    int64_t v = br->acc & ((1LL << nb) - 1);
    br->acc >>= nb;
    br->cnt -= nb;
    br->bits_read += nb;
    return v;
}

static int64_t br_decode_huff(BitReader *br, const HuffTable *ht) {
    br_fill(br, MAX_BL);
    int64_t entry = ht->lut[br->acc & LUT_MASK];
    int64_t len = entry & 15;
    int64_t sym = entry >> 4;
    br->acc >>= len;
    br->cnt -= len;
    br->bits_read += len;
    return sym;
}

static void write_huff_header(BitWriter *bw, const HuffTable *ht) {
    for (int64_t s = 0; s < ht->n_syms; ++s) {
        bw_put(bw, ht->bl[s], 4);
    }
}

static void read_huff_header(BitReader *br, int64_t n_syms, HuffTable *ht) {
    ht->n_syms = n_syms;
    for (int64_t s = 0; s < n_syms; ++s) {
        ht->bl[s] = br_get(br, 4);
        ht->code[s] = 0;
    }
    build_canonical_lut(ht);
}

static int64_t encode_meta_block_stream(
    int64_t blk,
    const uint8_t *raw,
    const LzMetaBlock *lz,
    BitWriter *bw
) {
    int64_t ctx_mode = blk % 3;
    int64_t ctx_map[NUM_LIT_CTX];
    int64_t ctx_tot[NUM_LIT_CTX];
    int64_t ctx_sum[NUM_LIT_CTX];
    for (int64_t c = 0; c < NUM_LIT_CTX; ++c) {
        ctx_tot[c] = 0;
        ctx_sum[c] = 0;
    }

    int64_t p1 = 0, p2 = 0;
    int64_t prev_btype = -1;
    int64_t block_switches = 0;
    for (int64_t i = 0; i < lz->n_lits; ++i) {
        int64_t b = lz->lits[i];
        int64_t bt = byte_block_type(b);
        if (prev_btype >= 0 && bt != prev_btype) block_switches++;
        prev_btype = bt;
        int64_t c = lit_context(ctx_mode, p1, p2);
        ctx_tot[c]++;
        ctx_sum[c] += b;
        p2 = p1;
        p1 = b;
    }

    for (int64_t c = 0; c < NUM_LIT_CTX; ++c) {
        if (ctx_tot[c] == 0) {
            ctx_map[c] = c & 3;
        } else {
            int64_t avg = ctx_sum[c] / ctx_tot[c];
            if (avg < 58) ctx_map[c] = 0;
            else if (avg < 96) ctx_map[c] = 1;
            else if (avg < 128) ctx_map[c] = 2;
            else ctx_map[c] = 3;
        }
    }

    int64_t lit_counts[NUM_LIT_TREES][LIT_ALPHA];
    memset(lit_counts, 0, sizeof(lit_counts));
    int64_t ins_counts[INS_ALPHA];
    int64_t copy_counts[COPY_ALPHA];
    int64_t dist_counts[DIST_ALPHA];
    memset(ins_counts, 0, sizeof(ins_counts));
    memset(copy_counts, 0, sizeof(copy_counts));
    memset(dist_counts, 0, sizeof(dist_counts));

    int64_t lit_idx = 0;
    int64_t out_pos = 0;
    for (int64_t ci = 0; ci < lz->n_cmds; ++ci) {
        int64_t ilen = lz->ins_len[ci];
        int64_t isym = 0, ieb = 0, iex = 0;
        encode_ins_len(ilen, &isym, &ieb, &iex);
        ins_counts[isym]++;

        for (int64_t k = 0; k < ilen; ++k) {
            int64_t bp1 = (out_pos >= 1) ? raw[out_pos - 1] : 0;
            int64_t bp2 = (out_pos >= 2) ? raw[out_pos - 2] : 0;
            int64_t c = lit_context(ctx_mode, bp1, bp2);
            int64_t t = ctx_map[c];
            lit_counts[t][lz->lits[lit_idx++]]++;
            out_pos++;
        }

        int64_t clen = lz->copy_len[ci];
        if (clen == 0) {
            copy_counts[COPY_EOB]++;
        } else {
            int64_t csym = 0, ceb = 0, cex = 0;
            encode_copy_len(clen, &csym, &ceb, &cex);
            copy_counts[csym]++;
            dist_counts[lz->dist_sym[ci]]++;
            out_pos += clen;
        }
    }

    HuffTable lit_ht[NUM_LIT_TREES];
    HuffTable ins_ht, copy_ht, dist_ht;
    for (int64_t t = 0; t < NUM_LIT_TREES; ++t) {
        build_huff_table(lit_counts[t], LIT_ALPHA, &lit_ht[t]);
    }
    build_huff_table(ins_counts, INS_ALPHA, &ins_ht);
    build_huff_table(copy_counts, COPY_ALPHA, &copy_ht);
    build_huff_table(dist_counts, DIST_ALPHA, &dist_ht);

    bw_put(bw, ctx_mode, 2);
    for (int64_t c = 0; c < NUM_LIT_CTX; ++c) {
        bw_put(bw, ctx_map[c], 2);
    }
    for (int64_t t = 0; t < NUM_LIT_TREES; ++t) {
        write_huff_header(bw, &lit_ht[t]);
    }
    write_huff_header(bw, &ins_ht);
    write_huff_header(bw, &copy_ht);
    write_huff_header(bw, &dist_ht);

    lit_idx = 0;
    out_pos = 0;
    for (int64_t ci = 0; ci < lz->n_cmds; ++ci) {
        int64_t ilen = lz->ins_len[ci];
        int64_t isym = 0, ieb = 0, iex = 0;
        encode_ins_len(ilen, &isym, &ieb, &iex);
        bw_put(bw, ins_ht.code[isym], ins_ht.bl[isym]);
        bw_put(bw, iex, ieb);

        for (int64_t k = 0; k < ilen; ++k) {
            int64_t bp1 = (out_pos >= 1) ? raw[out_pos - 1] : 0;
            int64_t bp2 = (out_pos >= 2) ? raw[out_pos - 2] : 0;
            int64_t c = lit_context(ctx_mode, bp1, bp2);
            int64_t t = ctx_map[c];
            int64_t b = lz->lits[lit_idx++];
            bw_put(bw, lit_ht[t].code[b], lit_ht[t].bl[b]);
            out_pos++;
        }

        int64_t clen = lz->copy_len[ci];
        if (clen == 0) {
            bw_put(bw, copy_ht.code[COPY_EOB], copy_ht.bl[COPY_EOB]);
        } else {
            int64_t csym = 0, ceb = 0, cex = 0;
            encode_copy_len(clen, &csym, &ceb, &cex);
            bw_put(bw, copy_ht.code[csym], copy_ht.bl[csym]);
            bw_put(bw, cex, ceb);

            int64_t dsym = lz->dist_sym[ci];
            bw_put(bw, dist_ht.code[dsym], dist_ht.bl[dsym]);
            bw_put(bw, lz->dist_ex[ci], lz->dist_eb[ci]);
            out_pos += clen;
        }
    }

    bw_flush(bw);
    return block_switches;
}

static int64_t decode_meta_block_stream(
    const uint8_t *comp,
    int64_t comp_len,
    uint8_t *dec,
    int64_t *out_bits_read
) {
    BitReader br;
    br_init(&br, comp, comp_len);

    int64_t ctx_mode = br_get(&br, 2);
    int64_t ctx_map[NUM_LIT_CTX];
    for (int64_t c = 0; c < NUM_LIT_CTX; ++c) {
        ctx_map[c] = br_get(&br, 2);
    }

    HuffTable lit_ht[NUM_LIT_TREES];
    HuffTable ins_ht, copy_ht, dist_ht;
    for (int64_t t = 0; t < NUM_LIT_TREES; ++t) {
        read_huff_header(&br, LIT_ALPHA, &lit_ht[t]);
    }
    read_huff_header(&br, INS_ALPHA, &ins_ht);
    read_huff_header(&br, COPY_ALPHA, &copy_ht);
    read_huff_header(&br, DIST_ALPHA, &dist_ht);

    DistRing ring = ring_init();
    int64_t out_pos = 0;
    for (;;) {
        int64_t isym = br_decode_huff(&br, &ins_ht);
        int64_t ibase = 0, ieb = 0;
        decode_ins_prefix(isym, &ibase, &ieb);
        int64_t ilen = ibase + br_get(&br, ieb);

        for (int64_t k = 0; k < ilen; ++k) {
            int64_t bp1 = (out_pos >= 1) ? dec[out_pos - 1] : 0;
            int64_t bp2 = (out_pos >= 2) ? dec[out_pos - 2] : 0;
            int64_t c = lit_context(ctx_mode, bp1, bp2);
            int64_t t = ctx_map[c];
            int64_t b = br_decode_huff(&br, &lit_ht[t]);
            dec[out_pos++] = (uint8_t)b;
        }

        int64_t csym = br_decode_huff(&br, &copy_ht);
        if (csym == COPY_EOB) break;

        int64_t cbase = 0, ceb = 0;
        decode_copy_prefix(csym, &cbase, &ceb);
        int64_t clen = cbase + br_get(&br, ceb);

        int64_t dsym = br_decode_huff(&br, &dist_ht);
        int64_t dist = 0;
        if (dsym < 16) {
            dist = ring_decode_short(ring, dsym);
        } else {
            int64_t dbase = 0, deb = 0;
            decode_dist_prefix(dsym, &dbase, &deb);
            dist = dbase + br_get(&br, deb);
        }
        if (dsym != 0) ring = ring_push(ring, dist);

        for (int64_t k = 0; k < clen; ++k) {
            dec[out_pos] = dec[out_pos - dist];
            out_pos++;
        }
    }

    *out_bits_read = br.bits_read;
    return out_pos;
}

static int64_t parse_scale(int argc, char **argv) {
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            long long v = strtoll(argv[i + 1], NULL, 10);
            return (v > 0) ? (int64_t)v : 1;
        }
        if (argv[i][0] != '-') {
            long long v = strtoll(argv[i], NULL, 10);
            return (v > 0) ? (int64_t)v : 1;
        }
    }
    return 1;
}

int main(int argc, char **argv) {
    int64_t scale = parse_scale(argc, argv);
    int64_t n_blocks = scale * META_BLOCKS_PER_SCALE;

    BenchStats st;
    memset(&st, 0, sizeof(st));
    st.raw_fnv = fnv_init();
    st.comp_fnv = fnv_init();
    st.dec_fnv = fnv_init();

    uint8_t raw[BLOCK_SIZE];
    uint8_t dec[BLOCK_SIZE];
    LzMetaBlock *lz = (LzMetaBlock *)malloc(sizeof(LzMetaBlock));
    if (!lz) return 1;

    for (int64_t blk = 0; blk < n_blocks; ++blk) {
        gen_meta_block(blk, raw);
        for (int64_t i = 0; i < BLOCK_SIZE; ++i) {
            st.raw_fnv = fnv_byte(st.raw_fnv, raw[i]);
        }

        lz_encode_meta_block(raw, lz);
        BitWriter bw;
        bw_init(&bw);
        int64_t bsw = encode_meta_block_stream(blk, raw, lz, &bw);
        for (int64_t i = 0; i < bw.len; ++i) {
            st.comp_fnv = fnv_byte(st.comp_fnv, bw.bytes[i]);
        }

        int64_t bits_read = 0;
        int64_t dec_len = decode_meta_block_stream(bw.bytes, bw.len, dec, &bits_read);
        int64_t blk_ok = (dec_len == BLOCK_SIZE && bits_read == bw.total_bits) ? 1 : 0;
        for (int64_t i = 0; i < BLOCK_SIZE; ++i) {
            int64_t b = (i < dec_len) ? dec[i] : 0;
            st.dec_fnv = fnv_byte(st.dec_fnv, b);
            if (b != raw[i]) {
                st.mismatches++;
                blk_ok = 0;
            }
        }

        st.comp_bytes += bw.len;
        st.comp_bits += bw.total_bits;
        st.literals += lz->n_lits;
        st.matches += lz->matches;
        st.ring_hits += lz->ring_hits;
        st.delta_hits += lz->delta_hits;
        st.lazy_wins += lz->lazy_wins;
        st.block_switches += bsw;
        st.blocks_ok += blk_ok;
        free(bw.bytes);
    }

    free(lz);

    int64_t raw_bytes = n_blocks * BLOCK_SIZE;
    int64_t ok = (st.blocks_ok == n_blocks && st.mismatches == 0 &&
                  st.raw_fnv.hi == st.dec_fnv.hi && st.raw_fnv.lo == st.dec_fnv.lo &&
                  st.comp_bytes > 0 && st.comp_bytes < raw_bytes)
                     ? 1
                     : 0;

    Fnv64 chk = st.comp_fnv;
    chk = fnv_i64(chk, (int64_t)st.raw_fnv.hi);
    chk = fnv_i64(chk, (int64_t)st.raw_fnv.lo);
    chk = fnv_i64(chk, (int64_t)st.dec_fnv.hi);
    chk = fnv_i64(chk, (int64_t)st.dec_fnv.lo);
    chk = fnv_i64(chk, st.comp_bytes);
    chk = fnv_i64(chk, st.comp_bits);
    chk = fnv_i64(chk, st.literals);
    chk = fnv_i64(chk, st.matches);
    chk = fnv_i64(chk, st.ring_hits);
    chk = fnv_i64(chk, st.delta_hits);
    chk = fnv_i64(chk, st.lazy_wins);
    chk = fnv_i64(chk, st.block_switches);

    printf(
        "comp_brotli_lz77_meta_block scale=%" PRId64 " meta_blocks=%" PRId64
        " raw_bytes=%" PRId64 " comp_bytes=%" PRId64 " comp_bits=%" PRId64
        " literals=%" PRId64 " matches=%" PRId64 " ring_hits=%" PRId64
        " delta_hits=%" PRId64 " lazy_wins=%" PRId64 " block_switches=%" PRId64
        " blocks_ok=%" PRId64 " mismatches=%" PRId64 " ok=%" PRId64
        " checksum=%08" PRIx32 "%08" PRIx32 "\n",
        scale,
        n_blocks,
        raw_bytes,
        st.comp_bytes,
        st.comp_bits,
        st.literals,
        st.matches,
        st.ring_hits,
        st.delta_hits,
        st.lazy_wins,
        st.block_switches,
        st.blocks_ok,
        st.mismatches,
        ok,
        chk.hi,
        chk.lo
    );

    return ok ? 0 : 1;
}
