/*
 * Canonical Huffman Length-Limited Code Construction, LSB-First Bit-Packed Encode,
 * and 12-Bit Table-Driven Bit-Stream Decode Round-Trip Benchmark (C99).
 *
 * Bit-exact C99 counterpart to `comp_huffman_canonical_bitio.zed`.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BASE_BLOCKS = 256,
    BLOCK_LEN = 16384,
    NUM_SYMS = 256,
    MAX_BITS = 12,
    KRAFT_LIMIT = 4096,
    LUT_SIZE = 4096,
    LUT_MASK = 4095,
    MAX_WORDS = 8192,
    MAX_NODES = 512,
    M31 = 2147483647,
    LCG_MUL = 1103515245,
    LCG_INC = 12345,
    SEED_BASE = 271828183,
    SEED_STRIDE = 1664525
};

static const uint64_t M32 = 4294967295ULL;
static const uint64_t FNV_INIT_HI = 3421674724ULL;
static const uint64_t FNV_INIT_LO = 2216829733ULL;

typedef struct {
    uint64_t hi;
    uint64_t lo;
} U64;

typedef struct {
    int64_t raw_bytes;
    int64_t enc_bits;
    int64_t enc_words;
    int64_t clamped;
    int64_t max_len;
    int64_t mismatches;
    int64_t bit_errors;
    int64_t kraft_errors;
    U64 h;
} BenchAcc;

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
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; ++k) {
        uint64_t byte = (uv >> (k * 8)) & 255ULL;
        uint64_t x = h.lo ^ byte;
        uint64_t prod = x * 435ULL;
        uint64_t nh = (h.hi * 435ULL + (prod >> 32) + (x & 16777215ULL) * 256ULL) & M32;
        h.hi = nh;
        h.lo = prod & M32;
    }
    return h;
}

static int64_t gen_byte(int64_t reg, int64_t idx, int64_t rng, int64_t prev) {
    if (reg == 0) {
        int64_t r = (rng >> 10) & 4095;
        if (r < 1900) {
            int64_t k = r & 7;
            if (k == 0) return 32;
            if (k == 1) return 101;
            if (k == 2) return 116;
            if (k == 3) return 97;
            if (k == 4) return 111;
            if (k == 5) return 105;
            if (k == 6) return 110;
            return 115;
        }
        if (r < 3200) {
            return 97 + (r % 26);
        }
        if (r < 3750) {
            return 48 + (r % 42);
        }
        if (r < 4020) {
            return 33 + (r & 15);
        }
        return 128 + ((rng >> 4) & 127);
    }
    if (reg == 1) {
        int64_t r = (rng >> 9) & 8191;
        if (r < 4096) return 0;
        if (r < 6144) return 1;
        if (r < 7168) return 2;
        if (r < 7680) return 3;
        if (r < 7936) return 4 + (r & 3);
        if (r < 8064) return 8 + (r & 7);
        if (r < 8128) return 16 + (r & 15);
        if (r < 8160) return 32 + (r & 31);
        return 64 + (((rng >> 3) & 255) % 192);
    }
    if (reg == 2) {
        int64_t r = (rng >> 10) & 4095;
        if (r < 2200) return prev;
        if (r < 3400) return (prev + (r & 7) - 3) & 255;
        if (r < 3900) return (prev + (r & 31) - 15) & 255;
        return (idx * 17 + (rng >> 5)) & 255;
    }
    int64_t r = (rng >> 10) & 4095;
    if ((idx & 7) == 0 && r < 2600) {
        return r & 15;
    }
    return (rng >> 5) & 255;
}

static void gen_block(int64_t blk, int64_t *raw) {
    int64_t reg = blk & 3;
    int64_t rng = lcg_next((SEED_BASE + blk * SEED_STRIDE) & M31);
    int64_t prev = (blk * 41 + 19) & 255;
    for (int64_t i = 0; i < BLOCK_LEN; ++i) {
        rng = lcg_next(rng);
        int64_t b = gen_byte(reg, i, rng, prev);
        raw[i] = b;
        prev = b;
    }
}

static void count_freqs(const int64_t *raw, int64_t *freq) {
    memset(freq, 0, (size_t)NUM_SYMS * sizeof(int64_t));
    for (int64_t i = 0; i < BLOCK_LEN; ++i) {
        freq[raw[i]] += 1;
    }
}

static int64_t sort_active_syms(const int64_t *freq, int64_t *syms, int64_t *weights) {
    int64_t k = 0;
    for (int64_t s = 0; s < NUM_SYMS; ++s) {
        if (freq[s] > 0) {
            syms[k] = s;
            weights[k] = freq[s];
            k += 1;
        }
    }
    for (int64_t i = 1; i < k; ++i) {
        int64_t ks = syms[i];
        int64_t kw = weights[i];
        int64_t j = i - 1;
        while (j >= 0 && (weights[j] > kw || (weights[j] == kw && syms[j] > ks))) {
            syms[j + 1] = syms[j];
            weights[j + 1] = weights[j];
            j -= 1;
        }
        syms[j + 1] = ks;
        weights[j + 1] = kw;
    }
    return k;
}

static void build_raw_lengths(
    int64_t k,
    const int64_t *syms,
    const int64_t *weights,
    int64_t *code_len
) {
    memset(code_len, 0, (size_t)NUM_SYMS * sizeof(int64_t));
    if (k == 0) {
        return;
    }
    if (k == 1) {
        code_len[syms[0]] = 1;
        return;
    }

    int64_t node_w[NUM_SYMS];
    int64_t parent[MAX_NODES];
    int64_t depth[MAX_NODES];
    int64_t total_nodes = 2 * k - 1;
    for (int64_t i = 0; i < total_nodes; ++i) {
        parent[i] = -1;
        depth[i] = 0;
    }

    int64_t lhead = 0;
    int64_t ihead = 0;
    int64_t itail = 0;
    for (int64_t step = 0; step < k - 1; ++step) {
        int64_t a_id;
        int64_t a_w;
        if (lhead < k && (ihead >= itail || weights[lhead] <= node_w[ihead])) {
            a_id = lhead;
            a_w = weights[lhead];
            lhead += 1;
        } else {
            a_id = k + ihead;
            a_w = node_w[ihead];
            ihead += 1;
        }

        int64_t b_id;
        int64_t b_w;
        if (lhead < k && (ihead >= itail || weights[lhead] <= node_w[ihead])) {
            b_id = lhead;
            b_w = weights[lhead];
            lhead += 1;
        } else {
            b_id = k + ihead;
            b_w = node_w[ihead];
            ihead += 1;
        }

        int64_t cur = k + itail;
        node_w[itail] = a_w + b_w;
        parent[a_id] = cur;
        parent[b_id] = cur;
        parent[cur] = -1;
        itail += 1;
    }

    for (int64_t idx = total_nodes - 2; idx >= 0; --idx) {
        depth[idx] = depth[parent[idx]] + 1;
    }
    for (int64_t i = 0; i < k; ++i) {
        code_len[syms[i]] = depth[i];
    }
}

static int64_t limit_lengths(
    int64_t k,
    const int64_t *syms,
    int64_t *code_len,
    int64_t *out_kraft_err
) {
    int64_t clamped = 0;
    int64_t kraft = 0;
    for (int64_t i = 0; i < k; ++i) {
        int64_t s = syms[i];
        int64_t l = code_len[s];
        if (l > MAX_BITS) {
            l = MAX_BITS;
            code_len[s] = l;
            clamped += 1;
        }
        kraft += (int64_t)1 << (MAX_BITS - l);
    }

    if (k <= 1) {
        *out_kraft_err = (k == 1 && kraft != (KRAFT_LIMIT >> 1)) ? 1 : 0;
        return clamped;
    }

    while (kraft > KRAFT_LIMIT) {
        int64_t picked = -1;
        for (int64_t i = 0; i < k; ++i) {
            if (code_len[syms[i]] < MAX_BITS) {
                picked = syms[i];
                break;
            }
        }
        if (picked < 0) {
            break;
        }
        int64_t old_l = code_len[picked];
        code_len[picked] = old_l + 1;
        kraft -= (int64_t)1 << (MAX_BITS - old_l - 1);
    }

    while (kraft < KRAFT_LIMIT) {
        int64_t picked = -1;
        int64_t gain = 0;
        for (int64_t i = k - 1; i >= 0; --i) {
            int64_t s = syms[i];
            int64_t l = code_len[s];
            if (l > 1) {
                int64_t g = (int64_t)1 << (MAX_BITS - l);
                if (kraft + g <= KRAFT_LIMIT) {
                    picked = s;
                    gain = g;
                    break;
                }
            }
        }
        if (picked < 0) {
            break;
        }
        code_len[picked] -= 1;
        kraft += gain;
    }

    *out_kraft_err = (kraft != KRAFT_LIMIT) ? 1 : 0;
    return clamped;
}

static int64_t reverse_bits(int64_t code, int64_t len) {
    int64_t rev = 0;
    for (int64_t i = 0; i < len; ++i) {
        rev = (rev << 1) | ((code >> i) & 1);
    }
    return rev;
}

static int64_t build_canonical(
    const int64_t *code_len,
    int64_t *rev_code,
    int64_t *out_max_len
) {
    int64_t bl_count[MAX_BITS + 1];
    int64_t next_code[MAX_BITS + 1];
    memset(bl_count, 0, sizeof(bl_count));
    memset(next_code, 0, sizeof(next_code));

    int64_t max_l = 0;
    for (int64_t s = 0; s < NUM_SYMS; ++s) {
        int64_t l = code_len[s];
        if (l > 0) {
            bl_count[l] += 1;
            if (l > max_l) {
                max_l = l;
            }
        }
    }

    int64_t code = 0;
    for (int64_t b = 1; b <= MAX_BITS; ++b) {
        code = (code + bl_count[b - 1]) << 1;
        next_code[b] = code;
    }

    int64_t digest = 0;
    for (int64_t s = 0; s < NUM_SYMS; ++s) {
        int64_t l = code_len[s];
        if (l > 0) {
            int64_t c = next_code[l];
            next_code[l] = c + 1;
            rev_code[s] = reverse_bits(c, l);
            digest = (digest * 131 + s * 17 + l * 7 + c) & M31;
        } else {
            rev_code[s] = 0;
        }
    }

    *out_max_len = max_l;
    return digest;
}

static void build_decode_lut(const int64_t *code_len, const int64_t *rev_code, int64_t *lut) {
    memset(lut, 0, (size_t)LUT_SIZE * sizeof(int64_t));
    for (int64_t s = 0; s < NUM_SYMS; ++s) {
        int64_t l = code_len[s];
        if (l > 0) {
            int64_t entry = (s << 5) | l;
            int64_t step = (int64_t)1 << l;
            for (int64_t pos = rev_code[s]; pos < LUT_SIZE; pos += step) {
                lut[pos] = entry;
            }
        }
    }
}

static int64_t encode_block(
    const int64_t *raw,
    const int64_t *code_len,
    const int64_t *rev_code,
    int64_t *words,
    int64_t *out_bits
) {
    int64_t bitbuf = 0;
    int64_t bitcnt = 0;
    int64_t wlen = 0;
    int64_t total_bits = 0;

    for (int64_t i = 0; i < BLOCK_LEN; ++i) {
        int64_t sym = raw[i];
        int64_t clen = code_len[sym];
        bitbuf = bitbuf | (rev_code[sym] << bitcnt);
        bitcnt += clen;
        total_bits += clen;
        if (bitcnt >= 32) {
            words[wlen] = (int64_t)((uint64_t)bitbuf & M32);
            wlen += 1;
            bitbuf = bitbuf >> 32;
            bitcnt -= 32;
        }
    }
    if (bitcnt > 0) {
        words[wlen] = (int64_t)((uint64_t)bitbuf & M32);
        wlen += 1;
    }

    *out_bits = total_bits;
    return wlen;
}

static int64_t decode_verify_block(
    const int64_t *words,
    int64_t wlen,
    const int64_t *lut,
    const int64_t *raw,
    int64_t *out_consumed,
    int64_t *out_mix
) {
    int64_t bitbuf = 0;
    int64_t bitcnt = 0;
    int64_t wpos = 0;
    int64_t mismatches = 0;
    int64_t consumed = 0;
    int64_t mix = 0;

    for (int64_t i = 0; i < BLOCK_LEN; ++i) {
        if (bitcnt < MAX_BITS && wpos < wlen) {
            bitbuf = bitbuf | (words[wpos] << bitcnt);
            wpos += 1;
            bitcnt += 32;
        }
        int64_t entry = lut[bitbuf & LUT_MASK];
        int64_t sym = entry >> 5;
        int64_t clen = entry & 31;
        bitbuf = bitbuf >> clen;
        bitcnt -= clen;
        consumed += clen;
        if (sym != raw[i]) {
            mismatches += 1;
        }
        mix = (mix * 31 + sym) & M31;
    }

    *out_consumed = consumed;
    *out_mix = mix;
    return mismatches;
}

static int64_t parse_pos_int(const char *s) {
    if (s == NULL || s[0] == '\0') {
        return 0;
    }
    int64_t acc = 0;
    for (size_t i = 0; s[i] != '\0'; ++i) {
        if (s[i] < '0' || s[i] > '9') {
            return 0;
        }
        if (acc > 1000000) {
            return 0;
        }
        acc = acc * 10 + (int64_t)(s[i] - '0');
    }
    return (acc > 0 && acc <= 1000000) ? acc : 0;
}

static int64_t parse_scale(int argc, char **argv) {
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            int64_t v = parse_pos_int(argv[i + 1]);
            return v > 0 ? v : 1;
        }
    }
    if (argc > 1) {
        int64_t v = parse_pos_int(argv[1]);
        if (v > 0) {
            return v;
        }
    }
    return 1;
}

int main(int argc, char **argv) {
    int64_t scale = parse_scale(argc, argv);
    int64_t total_blocks = (int64_t)BASE_BLOCKS * scale;

    int64_t *raw = (int64_t *)calloc((size_t)BLOCK_LEN, sizeof(int64_t));
    int64_t *words = (int64_t *)calloc((size_t)MAX_WORDS, sizeof(int64_t));
    int64_t *lut = (int64_t *)calloc((size_t)LUT_SIZE, sizeof(int64_t));
    if (raw == NULL || words == NULL || lut == NULL) {
        free(raw);
        free(words);
        free(lut);
        return 2;
    }

    int64_t freq[NUM_SYMS];
    int64_t syms[NUM_SYMS];
    int64_t weights[NUM_SYMS];
    int64_t code_len[NUM_SYMS];
    int64_t rev_code[NUM_SYMS];

    BenchAcc acc;
    memset(&acc, 0, sizeof(acc));
    acc.h = fnv_init();

    for (int64_t blk = 0; blk < total_blocks; ++blk) {
        gen_block(blk, raw);
        count_freqs(raw, freq);
        int64_t k = sort_active_syms(freq, syms, weights);
        build_raw_lengths(k, syms, weights, code_len);

        int64_t kraft_err = 0;
        int64_t clamped = limit_lengths(k, syms, code_len, &kraft_err);

        int64_t blk_max_len = 0;
        int64_t code_digest = build_canonical(code_len, rev_code, &blk_max_len);
        build_decode_lut(code_len, rev_code, lut);

        int64_t enc_bits = 0;
        int64_t wlen = encode_block(raw, code_len, rev_code, words, &enc_bits);

        int64_t consumed = 0;
        int64_t dec_mix = 0;
        int64_t mm = decode_verify_block(words, wlen, lut, raw, &consumed, &dec_mix);

        int64_t word_mix = 0;
        for (int64_t wi = 0; wi < wlen; ++wi) {
            word_mix = (word_mix * 131 + (words[wi] & 65535) + ((words[wi] >> 16) & 65535)) & M31;
        }

        acc.raw_bytes += BLOCK_LEN;
        acc.enc_bits += enc_bits;
        acc.enc_words += wlen;
        acc.clamped += clamped;
        if (blk_max_len > acc.max_len) {
            acc.max_len = blk_max_len;
        }
        acc.mismatches += mm;
        if (consumed != enc_bits) {
            acc.bit_errors += 1;
        }
        acc.kraft_errors += kraft_err;

        acc.h = fnv_i64(acc.h, code_digest);
        acc.h = fnv_i64(acc.h, enc_bits);
        acc.h = fnv_i64(acc.h, word_mix);
        acc.h = fnv_i64(acc.h, dec_mix);
    }

    int64_t milli_bpb = (acc.enc_bits * 1000) / acc.raw_bytes;
    int64_t ok = (acc.mismatches == 0 && acc.bit_errors == 0 && acc.kraft_errors == 0 &&
                  acc.max_len <= MAX_BITS && acc.clamped > 0 && acc.enc_bits > 0)
                     ? 1
                     : 0;

    U64 hf = acc.h;
    hf = fnv_i64(hf, total_blocks);
    hf = fnv_i64(hf, acc.raw_bytes);
    hf = fnv_i64(hf, acc.enc_bits);
    hf = fnv_i64(hf, acc.enc_words);
    hf = fnv_i64(hf, acc.clamped);
    hf = fnv_i64(hf, acc.max_len);
    hf = fnv_i64(hf, acc.mismatches);

    printf(
        "comp_huffman_canonical_bitio scale=%" PRId64 " blocks=%" PRId64 " raw_bytes=%" PRId64
        " enc_bits=%" PRId64 " enc_words=%" PRId64 " milli_bpb=%" PRId64 " clamped=%" PRId64
        " max_len=%" PRId64 " mismatches=%" PRId64 " ok=%" PRId64 " checksum=%08" PRIx32 "%08" PRIx32
        "\n",
        scale,
        total_blocks,
        acc.raw_bytes,
        acc.enc_bits,
        acc.enc_words,
        milli_bpb,
        acc.clamped,
        acc.max_len,
        acc.mismatches,
        ok,
        (uint32_t)hf.hi,
        (uint32_t)hf.lo
    );

    free(raw);
    free(words);
    free(lut);
    return ok ? 0 : 1;
}
