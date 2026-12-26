/*
 * Canonical Huffman Coding + 4-Slot Distance Ring-Buffer LZ77 Compress &
 * Bit-Exact Decompress Round-Trip Benchmark (C99).
 *
 * Bit-exact C99 counterpart to `compress_huff_canon_ring.zed`.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BASE_BLOCKS = 48,
    BLOCK_LEN = 16384,
    WIN_SIZE = 4096,
    HASH_SIZE = 4096,
    HASH_MASK = 4095,
    CHAIN_LIMIT = 8,
    MIN_MATCH = 3,
    MAX_MATCH = 66,
    NUM_SYMS = 273,
    MAX_BITS = 12,
    KRAFT_LIMIT = 4096,
    LUT_SIZE = 4096,
    LUT_MASK = 4095,
    MAX_TOKENS = 16384,
    MAX_WORDS = 16384
};

static const int64_t M31 = 2147483647LL;
static const int64_t LCG_MUL = 1103515245LL;
static const int64_t LCG_INC = 12345LL;
static const int64_t SEED_BASE = 314159265LL;
static const int64_t SEED_STRIDE = 1664525LL;

static inline int64_t lcg_next(int64_t s) {
    return ((s & M31) * LCG_MUL + LCG_INC) & M31;
}

static inline uint64_t fnv_i64(uint64_t h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h ^= (uv >> (k * 8)) & 0xffULL;
        h *= 1099511628211ULL;
    }
    return h;
}

static inline int hash3(const int *raw, int p) {
    int a = raw[p];
    int b = raw[p + 1];
    int c = raw[p + 2];
    return ((a * 257 + b * 31 + c) ^ (a << 4)) & HASH_MASK;
}

static inline int dist_class(int d0) {
    if (d0 == 0) return 0;
    if (d0 == 1) return 1;
    if (d0 < 4) return 2;
    if (d0 < 8) return 3;
    if (d0 < 16) return 4;
    if (d0 < 32) return 5;
    if (d0 < 64) return 6;
    if (d0 < 128) return 7;
    if (d0 < 256) return 8;
    if (d0 < 512) return 9;
    if (d0 < 1024) return 10;
    if (d0 < 2048) return 11;
    return 12;
}

static inline int gen_ascii_lit(int64_t rng) {
    int k = (int)((rng >> 6) & 15);
    if (k < 8) {
        if (k == 0) return 32;
        if (k == 1) return 101;
        if (k == 2) return 116;
        if (k == 3) return 97;
        if (k == 4) return 111;
        if (k == 5) return 105;
        if (k == 6) return 110;
        return 115;
    }
    return 97 + (int)(((rng >> 4) & 4095) % 26);
}

static inline int gen_exp_byte(int64_t rng) {
    int r = (int)((rng >> 9) & 8191);
    if (r < 4096) return 0;
    if (r < 6144) return 1;
    if (r < 7168) return 2;
    if (r < 7680) return 3;
    if (r < 7936) return 4 + (r & 3);
    if (r < 8064) return 8 + (r & 7);
    if (r < 8128) return 16 + (r & 15);
    if (r < 8160) return 32 + (r & 31);
    return 64 + (int)(((rng >> 3) & 255) % 192);
}

static void gen_block(int blk, int *raw) {
    int reg = blk & 3;
    int64_t rng = lcg_next((SEED_BASE + (int64_t)blk * SEED_STRIDE) & M31);
    int prev = (blk * 37 + 17) & 255;
    int copy_rem = 0;
    int copy_dist = 1;

    for (int i = 0; i < BLOCK_LEN; i++) {
        if (copy_rem > 0) {
            int b = raw[i - copy_dist];
            raw[i] = b;
            prev = b;
            copy_rem--;
        } else {
            rng = lcg_next(rng);
            int r = (int)((rng >> 10) & 4095);
            int b = 0;
            if (reg == 0) {
                if (i >= 128 && r < 900) {
                    int s = (r >> 4) & 3;
                    copy_dist = (s == 0) ? 16 : (s == 1) ? 32 : (s == 2) ? 64 : 128;
                    copy_rem = 3 + (r & 15);
                    b = raw[i - copy_dist];
                } else {
                    b = gen_ascii_lit(rng);
                }
            } else if (reg == 1) {
                if (i >= 16 && r < 800) {
                    int s = (r >> 4) & 3;
                    copy_dist = (s == 0) ? 1 : (s == 1) ? 4 : (s == 2) ? 8 : 16;
                    copy_rem = 4 + (r & 15);
                    b = raw[i - copy_dist];
                } else if (r < 2400) {
                    b = prev;
                } else if (r < 3400) {
                    b = (prev + (r & 7) - 3) & 255;
                } else {
                    b = (prev + (r & 31) - 15) & 255;
                }
            } else if (reg == 2) {
                if (i >= 2048 && r < 700) {
                    copy_dist = 1 + (int)((rng >> 3) & 2047);
                    copy_rem = 3 + (r & 15);
                    b = raw[i - copy_dist];
                } else if (i >= 64 && r < 1300) {
                    copy_dist = 1 + (int)((rng >> 3) & 63);
                    copy_rem = 3 + (r & 7);
                    b = raw[i - copy_dist];
                } else {
                    b = gen_exp_byte(rng);
                }
            } else {
                if (i >= 256 && r < 300) {
                    copy_dist = 1 + (int)((rng >> 3) & 255);
                    copy_rem = 2 + (r & 7);
                    b = raw[i - copy_dist];
                } else if ((i & 7) == 0 && r < 2400) {
                    b = r & 15;
                } else {
                    b = (int)((rng >> 5) & 255);
                }
            }
            raw[i] = b;
            prev = b;
        }
    }
}

typedef struct {
    int n_tok;
    int ring_hits;
    int dist_hits;
    int lits;
} LzStats;

static LzStats lz77_ring_tokenize(
    const int *raw,
    int *head,
    int *prev,
    int *tokens
) {
    for (int i = 0; i < HASH_SIZE; i++) head[i] = -1;
    int r0 = 1, r1 = 4, r2 = 8, r3 = 16;
    int pos = 0;
    LzStats st = {0, 0, 0, 0};

    while (pos < BLOCK_LEN) {
        int rem = BLOCK_LEN - pos;
        int max_m = rem < MAX_MATCH ? rem : MAX_MATCH;
        if (max_m >= MIN_MATCH) {
            int rep_best_len = 0;
            int rep_best_idx = 0;
            int reps[4] = {r0, r1, r2, r3};
            for (int ri = 0; ri < 4; ri++) {
                int d = reps[ri];
                if (d <= pos) {
                    int m = 0;
                    while (m < max_m && raw[pos - d + m] == raw[pos + m]) m++;
                    if (m > rep_best_len) {
                        rep_best_len = m;
                        rep_best_idx = ri;
                    }
                }
            }

            int h = hash3(raw, pos);
            int cand = head[h];
            int hc_best_len = 0;
            int hc_best_dist = 1;
            int steps = 0;
            while (cand >= 0 && pos - cand <= WIN_SIZE && steps < CHAIN_LIMIT) {
                if (raw[cand] == raw[pos] && raw[cand + 1] == raw[pos + 1] && raw[cand + 2] == raw[pos + 2]) {
                    int m = 3;
                    while (m < max_m && raw[cand + m] == raw[pos + m]) m++;
                    if (m > hc_best_len) {
                        hc_best_len = m;
                        hc_best_dist = pos - cand;
                    }
                }
                cand = prev[cand];
                steps++;
            }

            int step = 1;
            if (rep_best_len >= MIN_MATCH && rep_best_len + 1 >= hc_best_len) {
                int sym = 256 + rep_best_idx;
                tokens[st.n_tok++] = sym | ((rep_best_len - 3) << 9);
                if (rep_best_idx == 1) {
                    int t = r1; r1 = r0; r0 = t;
                } else if (rep_best_idx == 2) {
                    int t = r2; r2 = r1; r1 = r0; r0 = t;
                } else if (rep_best_idx == 3) {
                    int t = r3; r3 = r2; r2 = r1; r1 = r0; r0 = t;
                }
                step = rep_best_len;
                st.ring_hits++;
            } else if (hc_best_len >= MIN_MATCH) {
                int d0 = hc_best_dist - 1;
                int d_cls = dist_class(d0);
                int sym = 260 + d_cls;
                tokens[st.n_tok++] = sym | ((hc_best_len - 3) << 9) | (d0 << 15);
                r3 = r2; r2 = r1; r1 = r0; r0 = hc_best_dist;
                step = hc_best_len;
                st.dist_hits++;
            } else {
                tokens[st.n_tok++] = raw[pos];
                step = 1;
                st.lits++;
            }

            for (int q = pos; q < pos + step; q++) {
                if (q + 2 < BLOCK_LEN) {
                    int qh = hash3(raw, q);
                    prev[q] = head[qh];
                    head[qh] = q;
                }
            }
            pos += step;
        } else {
            tokens[st.n_tok++] = raw[pos];
            pos++;
            st.lits++;
        }
    }
    return st;
}

static int sort_active_syms(const int *freq, int *syms, int *weights) {
    int k = 0;
    for (int s = 0; s < NUM_SYMS; s++) {
        if (freq[s] > 0) {
            syms[k] = s;
            weights[k] = freq[s];
            k++;
        }
    }
    for (int i = 1; i < k; i++) {
        int ks = syms[i];
        int kw = weights[i];
        int j = i - 1;
        while (j >= 0 && (weights[j] > kw || (weights[j] == kw && syms[j] > ks))) {
            syms[j + 1] = syms[j];
            weights[j + 1] = weights[j];
            j--;
        }
        syms[j + 1] = ks;
        weights[j + 1] = kw;
    }
    return k;
}

static void build_raw_lengths(int k, const int *syms, const int *weights, int *cl) {
    for (int s = 0; s < NUM_SYMS; s++) cl[s] = 0;
    if (k == 0) return;
    if (k == 1) {
        cl[syms[0]] = 1;
        return;
    }
    int total_nodes = 2 * k - 1;
    int node_w[NUM_SYMS];
    int parent[2 * NUM_SYMS];
    int depth[2 * NUM_SYMS];
    for (int i = 0; i < total_nodes; i++) {
        parent[i] = -1;
        depth[i] = 0;
    }
    int lhead = 0, ihead = 0, itail = 0;
    for (int step = 0; step < k - 1; step++) {
        int a_id, a_w;
        if (lhead < k && (ihead >= itail || weights[lhead] <= node_w[ihead])) {
            a_id = lhead;
            a_w = weights[lhead++];
        } else {
            a_id = k + ihead;
            a_w = node_w[ihead++];
        }
        int b_id, b_w;
        if (lhead < k && (ihead >= itail || weights[lhead] <= node_w[ihead])) {
            b_id = lhead;
            b_w = weights[lhead++];
        } else {
            b_id = k + ihead;
            b_w = node_w[ihead++];
        }
        int cur = k + itail;
        node_w[itail++] = a_w + b_w;
        parent[a_id] = cur;
        parent[b_id] = cur;
        parent[cur] = -1;
    }
    for (int idx = total_nodes - 2; idx >= 0; idx--) {
        depth[idx] = depth[parent[idx]] + 1;
    }
    for (int i = 0; i < k; i++) {
        cl[syms[i]] = depth[i];
    }
}

static void limit_lengths(int k, const int *syms, int *cl, int *out_clamped, int *out_kraft_err) {
    int clamped = 0;
    int kraft = 0;
    for (int i = 0; i < k; i++) {
        int s = syms[i];
        int l = cl[s];
        if (l > MAX_BITS) {
            l = MAX_BITS;
            cl[s] = MAX_BITS;
            clamped++;
        }
        kraft += 1 << (MAX_BITS - l);
    }
    if (k <= 1) {
        *out_clamped = clamped;
        *out_kraft_err = (k == 1 && kraft != (KRAFT_LIMIT >> 1)) ? 1 : 0;
        return;
    }
    while (kraft > KRAFT_LIMIT) {
        int picked = -1;
        for (int i = 0; i < k; i++) {
            int s = syms[i];
            if (cl[s] < MAX_BITS) {
                picked = s;
                break;
            }
        }
        if (picked < 0) break;
        int old_l = cl[picked];
        cl[picked] = old_l + 1;
        kraft -= 1 << (MAX_BITS - old_l - 1);
    }
    while (kraft < KRAFT_LIMIT) {
        int picked = -1;
        int gain = 0;
        for (int t = 0; t < k; t++) {
            int s = syms[k - 1 - t];
            int l = cl[s];
            if (l > 1) {
                int g = 1 << (MAX_BITS - l);
                if (kraft + g <= KRAFT_LIMIT) {
                    picked = s;
                    gain = g;
                    break;
                }
            }
        }
        if (picked < 0) break;
        cl[picked]--;
        kraft += gain;
    }
    *out_clamped = clamped;
    *out_kraft_err = (kraft != KRAFT_LIMIT) ? 1 : 0;
}

static inline int bit_rev(int code, int bits) {
    int out = 0;
    for (int i = 0; i < bits; i++) {
        out = (out << 1) | ((code >> i) & 1);
    }
    return out;
}

static void build_canonical(const int *cl, int *rev_code, int *out_max_len, int64_t *out_digest) {
    int bl_count[MAX_BITS + 1];
    int next_code[MAX_BITS + 1];
    for (int i = 0; i <= MAX_BITS; i++) {
        bl_count[i] = 0;
        next_code[i] = 0;
    }
    int max_len = 0;
    for (int s = 0; s < NUM_SYMS; s++) {
        int l = cl[s];
        if (l > 0) {
            bl_count[l]++;
            if (l > max_len) max_len = l;
        }
    }
    int code = 0;
    for (int bits = 1; bits <= MAX_BITS; bits++) {
        code = (code + bl_count[bits - 1]) << 1;
        next_code[bits] = code;
    }
    int64_t digest = 0;
    for (int s = 0; s < NUM_SYMS; s++) {
        int l = cl[s];
        if (l > 0) {
            int c = next_code[l]++;
            int rc = bit_rev(c, l);
            rev_code[s] = rc;
            digest = (digest * 131 + (int64_t)s * 17 + (int64_t)l * 7 + (int64_t)rc) & M31;
        } else {
            rev_code[s] = 0;
        }
    }
    *out_max_len = max_len;
    *out_digest = digest;
}

static void build_decode_lut(const int *cl, const int *rev_code, int *lut) {
    for (int i = 0; i < LUT_SIZE; i++) lut[i] = 0;
    for (int s = 0; s < NUM_SYMS; s++) {
        int l = cl[s];
        if (l > 0) {
            int rc = rev_code[s];
            int step = 1 << l;
            int val = (s << 4) | l;
            for (int idx = rc; idx < LUT_SIZE; idx += step) {
                lut[idx] = val;
            }
        }
    }
}

static void encode_tokens(
    const int *tokens,
    int n_tok,
    const int *cl,
    const int *rev_code,
    uint32_t *words,
    int *out_wlen,
    int *out_enc_bits
) {
    uint64_t bit_buf = 0;
    int bit_cnt = 0;
    int wlen = 0;
    int enc_bits = 0;

    for (int i = 0; i < n_tok; i++) {
        int tok = tokens[i];
        int sym = tok & 511;
        int l = cl[sym];
        bit_buf |= ((uint64_t)rev_code[sym]) << bit_cnt;
        bit_cnt += l;
        enc_bits += l;
        if (bit_cnt >= 32) {
            words[wlen++] = (uint32_t)(bit_buf & 0xffffffffULL);
            bit_buf >>= 32;
            bit_cnt -= 32;
        }
        if (sym >= 256) {
            int len_off = (tok >> 9) & 63;
            bit_buf |= ((uint64_t)len_off) << bit_cnt;
            bit_cnt += 6;
            enc_bits += 6;
            if (bit_cnt >= 32) {
                words[wlen++] = (uint32_t)(bit_buf & 0xffffffffULL);
                bit_buf >>= 32;
                bit_cnt -= 32;
            }
            if (sym >= 260) {
                int d_cls = sym - 260;
                if (d_cls >= 2) {
                    int eb = d_cls - 1;
                    int d0 = (tok >> 15) & 4095;
                    int extra = d0 - (1 << eb);
                    bit_buf |= ((uint64_t)extra) << bit_cnt;
                    bit_cnt += eb;
                    enc_bits += eb;
                    if (bit_cnt >= 32) {
                        words[wlen++] = (uint32_t)(bit_buf & 0xffffffffULL);
                        bit_buf >>= 32;
                        bit_cnt -= 32;
                    }
                }
            }
        }
    }
    if (bit_cnt > 0) {
        words[wlen++] = (uint32_t)(bit_buf & 0xffffffffULL);
    }
    *out_wlen = wlen;
    *out_enc_bits = enc_bits;
}

static void decode_verify_block(
    const uint32_t *words,
    int wlen,
    const int *lut,
    const int *raw,
    int *dec,
    int *out_mm,
    int *out_consumed,
    int64_t *out_dec_mix
) {
    uint64_t bit_buf = 0;
    int bit_cnt = 0;
    int wpos = 0;
    int consumed = 0;
    int out_pos = 0;
    int r0 = 1, r1 = 4, r2 = 8, r3 = 16;

    while (out_pos < BLOCK_LEN) {
        if (bit_cnt < 16 && wpos < wlen) {
            bit_buf |= ((uint64_t)words[wpos++]) << bit_cnt;
            bit_cnt += 32;
        }
        int entry = lut[bit_buf & LUT_MASK];
        int sym = entry >> 4;
        int clen = entry & 15;
        bit_buf >>= clen;
        bit_cnt -= clen;
        consumed += clen;

        if (sym < 256) {
            dec[out_pos++] = sym;
        } else {
            if (bit_cnt < 20 && wpos < wlen) {
                bit_buf |= ((uint64_t)words[wpos++]) << bit_cnt;
                bit_cnt += 32;
            }
            int mlen = (int)(bit_buf & 63ULL) + 3;
            bit_buf >>= 6;
            bit_cnt -= 6;
            consumed += 6;

            int dist = 1;
            if (sym < 260) {
                int r_idx = sym - 256;
                if (r_idx == 0) {
                    dist = r0;
                } else if (r_idx == 1) {
                    dist = r1;
                    r1 = r0;
                    r0 = dist;
                } else if (r_idx == 2) {
                    dist = r2;
                    r2 = r1;
                    r1 = r0;
                    r0 = dist;
                } else {
                    dist = r3;
                    r3 = r2;
                    r2 = r1;
                    r1 = r0;
                    r0 = dist;
                }
            } else {
                int d_cls = sym - 260;
                if (d_cls <= 1) {
                    dist = d_cls + 1;
                } else {
                    int eb = d_cls - 1;
                    int mask = (1 << eb) - 1;
                    int extra = (int)(bit_buf & (uint64_t)mask);
                    bit_buf >>= eb;
                    bit_cnt -= eb;
                    consumed += eb;
                    dist = (1 << eb) + extra + 1;
                }
                r3 = r2;
                r2 = r1;
                r1 = r0;
                r0 = dist;
            }

            for (int j = 0; j < mlen; j++) {
                if (out_pos + j < BLOCK_LEN) {
                    dec[out_pos + j] = dec[out_pos + j - dist];
                }
            }
            out_pos += mlen;
        }
    }

    int mm = (out_pos != BLOCK_LEN) ? 1 : 0;
    int64_t dec_mix = 0;
    for (int i = 0; i < BLOCK_LEN; i++) {
        int b = dec[i];
        if (b != raw[i]) mm++;
        dec_mix = (dec_mix * 31 + (int64_t)b + 1) & M31;
    }
    *out_mm = mm;
    *out_consumed = consumed;
    *out_dec_mix = dec_mix;
}

static int64_t mix_words(const uint32_t *words, int wlen) {
    int64_t m = 0;
    for (int i = 0; i < wlen; i++) {
        m = (m * 131 + (int64_t)(words[i] & 0x7fffffffU)) & M31;
    }
    return m;
}

static int parse_scale(int argc, char **argv) {
    if (argc > 1) {
        long v = strtol(argv[1], NULL, 10);
        if (v > 0 && v <= 1000000) return (int)v;
    }
    return 1;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    int total_blocks = BASE_BLOCKS * scale;

    int *raw = (int *)malloc((size_t)BLOCK_LEN * sizeof(int));
    int *dec = (int *)malloc((size_t)BLOCK_LEN * sizeof(int));
    int *head = (int *)malloc((size_t)HASH_SIZE * sizeof(int));
    int *prev = (int *)malloc((size_t)BLOCK_LEN * sizeof(int));
    int *tokens = (int *)malloc((size_t)MAX_TOKENS * sizeof(int));
    int *lut = (int *)malloc((size_t)LUT_SIZE * sizeof(int));
    uint32_t *words = (uint32_t *)malloc((size_t)MAX_WORDS * sizeof(uint32_t));
    if (!raw || !dec || !head || !prev || !tokens || !lut || !words) {
        free(raw);
        free(dec);
        free(head);
        free(prev);
        free(tokens);
        free(lut);
        free(words);
        return 2;
    }

    int64_t raw_bytes = 0;
    int64_t total_tokens = 0;
    int64_t ring_hits = 0;
    int64_t dist_hits = 0;
    int64_t lits = 0;
    int64_t enc_bits_total = 0;
    int64_t enc_words_total = 0;
    int64_t clamped_total = 0;
    int max_len_total = 0;
    int64_t mismatches_total = 0;
    int64_t bit_errors_total = 0;
    int64_t kraft_errors_total = 0;
    uint64_t h = 14695981039346656037ULL;

    int freq[NUM_SYMS];
    int syms[NUM_SYMS];
    int weights[NUM_SYMS];
    int code_len[NUM_SYMS];
    int rev_code[NUM_SYMS];

    for (int blk = 0; blk < total_blocks; blk++) {
        gen_block(blk, raw);
        LzStats ls = lz77_ring_tokenize(raw, head, prev, tokens);
        for (int s = 0; s < NUM_SYMS; s++) freq[s] = 0;
        for (int i = 0; i < ls.n_tok; i++) freq[tokens[i] & 511]++;

        int k = sort_active_syms(freq, syms, weights);
        build_raw_lengths(k, syms, weights, code_len);
        int clamped = 0, kraft_err = 0;
        limit_lengths(k, syms, code_len, &clamped, &kraft_err);
        int blk_max_len = 0;
        int64_t code_digest = 0;
        build_canonical(code_len, rev_code, &blk_max_len, &code_digest);
        build_decode_lut(code_len, rev_code, lut);

        int wlen = 0, enc_bits = 0;
        encode_tokens(tokens, ls.n_tok, code_len, rev_code, words, &wlen, &enc_bits);

        int mm = 0, consumed = 0;
        int64_t dec_mix = 0;
        decode_verify_block(words, wlen, lut, raw, dec, &mm, &consumed, &dec_mix);

        int64_t wmix = mix_words(words, wlen);
        h = fnv_i64(h, code_digest);
        h = fnv_i64(h, (int64_t)ls.n_tok);
        h = fnv_i64(h, (int64_t)enc_bits);
        h = fnv_i64(h, wmix);
        h = fnv_i64(h, dec_mix);

        raw_bytes += BLOCK_LEN;
        total_tokens += ls.n_tok;
        ring_hits += ls.ring_hits;
        dist_hits += ls.dist_hits;
        lits += ls.lits;
        enc_bits_total += enc_bits;
        enc_words_total += wlen;
        clamped_total += clamped;
        if (blk_max_len > max_len_total) max_len_total = blk_max_len;
        mismatches_total += mm;
        if (consumed != enc_bits) bit_errors_total++;
        kraft_errors_total += kraft_err;
    }

    int64_t milli_bpb = (enc_bits_total * 1000LL) / raw_bytes;
    int ok = (mismatches_total == 0 && bit_errors_total == 0 && kraft_errors_total == 0 &&
              max_len_total <= MAX_BITS && ring_hits > 0 && dist_hits > 0 && enc_bits_total > 0)
                 ? 1
                 : 0;

    h = fnv_i64(h, (int64_t)total_blocks);
    h = fnv_i64(h, raw_bytes);
    h = fnv_i64(h, total_tokens);
    h = fnv_i64(h, ring_hits);
    h = fnv_i64(h, dist_hits);
    h = fnv_i64(h, enc_bits_total);
    h = fnv_i64(h, enc_words_total);
    h = fnv_i64(h, clamped_total);
    h = fnv_i64(h, (int64_t)max_len_total);
    h = fnv_i64(h, mismatches_total);

    printf("compress_huff_canon_ring scale=%d blocks=%d raw_bytes=%lld tokens=%lld ring_hits=%lld dist_hits=%lld lits=%lld enc_bits=%lld enc_words=%lld milli_bpb=%lld clamped=%lld max_len=%d mismatches=%lld ok=%d checksum=%016llx\n",
           scale, total_blocks, (long long)raw_bytes, (long long)total_tokens,
           (long long)ring_hits, (long long)dist_hits, (long long)lits,
           (long long)enc_bits_total, (long long)enc_words_total, (long long)milli_bpb,
           (long long)clamped_total, max_len_total, (long long)mismatches_total,
           ok, (unsigned long long)h);

    free(raw);
    free(dec);
    free(head);
    free(prev);
    free(tokens);
    free(lut);
    free(words);
    return ok ? 0 : 1;
}
