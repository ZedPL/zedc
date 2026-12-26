/*
 * 12-Bit LZW Dictionary Compressor & Bit-Exact Decompressor Round-Trip
 * Benchmark (C99).
 *
 * Bit-exact C99 counterpart to `compress_lzw_codec.zed`.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    BASE_ROUNDS = 12,
    CORPUS_LEN = 131072,
    SEG_LEN = 32768,
    DICT_SIZE = 4096,
    CLEAR_CODE = 256,
    EOI_CODE = 257,
    FIRST_CODE = 258,
    HASH_SIZE = 8192,
    HASH_MASK = 8191,
    MAX_CODES = 140000,
    MAX_PACKED = 210016
};

static const int64_t M31 = 2147483647LL;
static const int64_t LCG_MUL = 1103515245LL;
static const int64_t LCG_INC = 12345LL;
static const int64_t SEED_BASE = 271828183LL;
static const int64_t SEED_STRIDE = 1664525LL;

static inline int64_t lcg_next(int64_t s) {
    return ((s & M31) * LCG_MUL + LCG_INC) & M31;
}

static inline uint64_t fnv_i64(uint64_t h, int64_t v) {
    for (int k = 0; k < 8; k++) {
        uint64_t b = (uint64_t)((v >> (k * 8)) & 255);
        h ^= b;
        h *= 1099511628211ULL;
    }
    return h;
}

static inline int64_t gen_ascii_lit(int64_t rng) {
    int64_t k = (rng >> 6) & 15;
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
    return 97 + (((rng >> 4) & 4095) % 26);
}

static inline int64_t gen_exp_byte(int64_t rng) {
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

static void gen_corpus(int round_idx, int64_t *raw) {
    int64_t rng = lcg_next((SEED_BASE + (int64_t)round_idx * SEED_STRIDE) & M31);
    int64_t prev = (round_idx * 41 + 19) & 255;
    int copy_rem = 0;
    int copy_dist = 1;

    for (int i = 0; i < CORPUS_LEN; i++) {
        int seg = i / SEG_LEN;
        if (copy_rem > 0) {
            int64_t b = raw[i - copy_dist];
            raw[i] = b;
            prev = b;
            copy_rem--;
        } else {
            rng = lcg_next(rng);
            int64_t r = (rng >> 10) & 4095;
            int64_t b = 0;
            if (seg == 0) {
                if (i >= 128 && r < 1100) {
                    int s = (int)((r >> 4) & 3);
                    copy_dist = (s == 0) ? 16 : (s == 1) ? 32 : (s == 2) ? 64 : 128;
                    copy_rem = 4 + (int)(r & 15);
                    b = raw[i - copy_dist];
                } else {
                    b = gen_ascii_lit(rng);
                }
            } else if (seg == 1) {
                if (i >= 8 && r < 1400) {
                    copy_dist = 1 + (int)((r >> 5) & 3);
                    copy_rem = 5 + (int)(r & 31);
                    b = raw[i - copy_dist];
                } else {
                    b = 65 + (int)(r & 7);
                }
            } else if (seg == 2) {
                if (i >= 24 && r < 900) {
                    copy_dist = 12;
                    copy_rem = 6 + (int)(r & 15);
                    b = raw[i - copy_dist];
                } else {
                    int64_t delta = ((rng >> 5) & 7) - 3;
                    b = (prev + delta) & 255;
                }
            } else {
                if (i >= 64 && r < 550) {
                    copy_dist = 8 + (int)((r >> 3) & 31);
                    copy_rem = 4 + (int)(r & 7);
                    b = raw[i - copy_dist];
                } else {
                    b = gen_exp_byte(rng);
                }
            }
            raw[i] = b;
            prev = b;
        }
    }
}

typedef struct {
    int n_codes;
    int64_t gen;
    int64_t clears;
} EncStats;

static EncStats lzw_encode(const int64_t *raw,
                           int64_t *ht_key,
                           int64_t *ht_val,
                           int64_t *codes,
                           int64_t gen0) {
    int n_codes = 0;
    int64_t gen = gen0 + 1;
    int next_code = FIRST_CODE;
    int64_t clears = 1;

    codes[n_codes++] = CLEAR_CODE;
    int64_t prefix = raw[0];

    for (int i = 1; i < CORPUS_LEN; i++) {
        int64_t ch = raw[i];
        int64_t key = (gen << 20) + (prefix << 8) + ch;
        int slot = (int)(((prefix * 257 + ch * 17) ^ (prefix >> 4)) & HASH_MASK);

        while (ht_key[slot] != key && (ht_key[slot] >> 20) == gen) {
            slot = (slot + 1) & HASH_MASK;
        }

        if (ht_key[slot] == key) {
            prefix = ht_val[slot];
        } else {
            codes[n_codes++] = prefix;
            if (next_code < DICT_SIZE) {
                ht_key[slot] = key;
                ht_val[slot] = next_code;
                next_code++;
            } else {
                codes[n_codes++] = CLEAR_CODE;
                next_code = FIRST_CODE;
                gen++;
                clears++;
            }
            prefix = ch;
        }
    }

    codes[n_codes++] = prefix;
    codes[n_codes++] = EOI_CODE;

    EncStats st = {n_codes, gen, clears};
    return st;
}

static int pack_12bit(const int64_t *codes, int n_codes, int64_t *packed) {
    int pos = 0;
    int i = 0;
    while (i + 1 < n_codes) {
        int64_t c0 = codes[i];
        int64_t c1 = codes[i + 1];
        packed[pos++] = c0 & 255;
        packed[pos++] = (c0 >> 8) | ((c1 & 15) << 4);
        packed[pos++] = (c1 >> 4) & 255;
        i += 2;
    }
    if (i < n_codes) {
        int64_t c0 = codes[i];
        packed[pos++] = c0 & 255;
        packed[pos++] = (c0 >> 8) & 15;
    }
    return pos;
}

static inline int64_t unpack_code(const int64_t *packed, int ci) {
    int base = (ci >> 1) * 3;
    if ((ci & 1) == 0) {
        return packed[base] | ((packed[base + 1] & 15) << 8);
    }
    return (packed[base + 1] >> 4) | (packed[base + 2] << 4);
}

typedef struct {
    int64_t mismatches;
    int64_t kwkwk_hits;
    int64_t dec_errors;
    int64_t dec_mix;
} DecStats;

static DecStats lzw_decode_verify(const int64_t *packed,
                                  int n_codes,
                                  const int64_t *raw,
                                  int64_t *dec,
                                  int64_t *dec_prefix,
                                  int64_t *dec_suffix,
                                  int64_t *dec_stack) {
    int next_code = FIRST_CODE;
    int64_t old_code = -1;
    int64_t first_char = 0;
    int out_pos = 0;
    int64_t kwkwk_hits = 0;
    int64_t dec_errors = 0;

    for (int ci = 0; ci < n_codes; ci++) {
        int64_t code = unpack_code(packed, ci);
        if (code == EOI_CODE) {
            break;
        }
        if (code == CLEAR_CODE) {
            next_code = FIRST_CODE;
            old_code = -1;
            continue;
        }
        if (old_code < 0) {
            if (code >= 0 && code < 256 && out_pos < CORPUS_LEN) {
                dec[out_pos++] = code;
                old_code = code;
                first_char = code;
            } else {
                dec_errors++;
                break;
            }
        } else {
            int sp = 0;
            int64_t cur = code;
            if (code == next_code) {
                kwkwk_hits++;
                dec_stack[sp++] = first_char;
                cur = old_code;
            } else if (code > next_code) {
                dec_errors++;
                break;
            }
            while (cur >= 256 && sp < DICT_SIZE) {
                dec_stack[sp++] = dec_suffix[cur];
                cur = dec_prefix[cur];
            }
            int64_t new_first = cur;
            if (sp < DICT_SIZE) {
                dec_stack[sp++] = cur;
            }
            for (int k = sp - 1; k >= 0; k--) {
                if (out_pos < CORPUS_LEN) {
                    dec[out_pos++] = dec_stack[k];
                } else {
                    dec_errors++;
                }
            }
            if (next_code < DICT_SIZE) {
                dec_prefix[next_code] = old_code;
                dec_suffix[next_code] = new_first;
                next_code++;
            }
            old_code = code;
            first_char = new_first;
        }
    }

    int64_t mm = (out_pos != CORPUS_LEN) ? 1 : 0;
    int64_t mix = 0;
    for (int i = 0; i < CORPUS_LEN; i++) {
        int64_t b = dec[i];
        if (b != raw[i]) mm++;
        mix = (mix * 31 + b + 1) & M31;
    }

    DecStats ds = {mm, kwkwk_hits, dec_errors, mix};
    return ds;
}

static int64_t mix_stream(const int64_t *buf, int len) {
    int64_t m = 0;
    for (int i = 0; i < len; i++) {
        m = (m * 131 + (buf[i] & M31) + 7) & M31;
    }
    return m;
}

static int parse_scale(int argc, char **argv) {
    if (argc <= 1) return 1;
    const char *s = argv[1];
    int64_t a = 0;
    int ok = (*s != '\0');
    for (; *s != '\0' && ok; s++) {
        int d = (int)(unsigned char)(*s) - 48;
        if (d >= 0 && d <= 9 && a <= 1000000) {
            a = a * 10 + d;
        } else {
            ok = 0;
        }
    }
    return (ok && a > 0 && a <= 1000000) ? (int)a : 1;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    int total_rounds = BASE_ROUNDS * scale;

    int64_t *raw = (int64_t *)calloc((size_t)CORPUS_LEN, sizeof(int64_t));
    int64_t *dec = (int64_t *)calloc((size_t)CORPUS_LEN, sizeof(int64_t));
    int64_t *ht_key = (int64_t *)calloc((size_t)HASH_SIZE, sizeof(int64_t));
    int64_t *ht_val = (int64_t *)calloc((size_t)HASH_SIZE, sizeof(int64_t));
    int64_t *codes = (int64_t *)calloc((size_t)MAX_CODES, sizeof(int64_t));
    int64_t *packed = (int64_t *)calloc((size_t)MAX_PACKED, sizeof(int64_t));
    int64_t *dec_prefix = (int64_t *)calloc((size_t)DICT_SIZE, sizeof(int64_t));
    int64_t *dec_suffix = (int64_t *)calloc((size_t)DICT_SIZE, sizeof(int64_t));
    int64_t *dec_stack = (int64_t *)calloc((size_t)DICT_SIZE, sizeof(int64_t));

    if (!raw || !dec || !ht_key || !ht_val || !codes || !packed ||
        !dec_prefix || !dec_suffix || !dec_stack) {
        return 2;
    }

    int64_t gen = 0;
    int64_t raw_bytes = 0;
    int64_t total_codes = 0;
    int64_t total_packed = 0;
    int64_t total_clears = 0;
    int64_t total_kwkwk = 0;
    int64_t total_mm = 0;
    int64_t total_dec_err = 0;
    uint64_t code_crc = 14695981039346656037ULL;
    uint64_t h = 14695981039346656037ULL;

    for (int r = 0; r < total_rounds; r++) {
        gen_corpus(r, raw);
        EncStats es = lzw_encode(raw, ht_key, ht_val, codes, gen);
        gen = es.gen;
        int plen = pack_12bit(codes, es.n_codes, packed);
        DecStats ds = lzw_decode_verify(packed, es.n_codes, raw, dec,
                                        dec_prefix, dec_suffix, dec_stack);

        int64_t cmix = mix_stream(codes, es.n_codes);
        int64_t pmix = mix_stream(packed, plen);

        code_crc = fnv_i64(fnv_i64(fnv_i64(code_crc, (int64_t)es.n_codes), cmix), pmix);
        h = fnv_i64(fnv_i64(fnv_i64(fnv_i64(h, cmix), pmix), ds.dec_mix), es.clears);

        raw_bytes += CORPUS_LEN;
        total_codes += es.n_codes;
        total_packed += plen;
        total_clears += es.clears;
        total_kwkwk += ds.kwkwk_hits;
        total_mm += ds.mismatches;
        total_dec_err += ds.dec_errors;
    }

    int64_t milli_bpb = (total_packed * 8000LL) / raw_bytes;
    int ok = (total_mm == 0 && total_dec_err == 0 && total_clears > 0 &&
              total_kwkwk > 0 && total_packed < raw_bytes)
                 ? 1
                 : 0;

    h = fnv_i64(h, (int64_t)total_rounds);
    h = fnv_i64(h, raw_bytes);
    h = fnv_i64(h, total_codes);
    h = fnv_i64(h, total_packed);
    h = fnv_i64(h, total_clears);
    h = fnv_i64(h, total_kwkwk);
    h = fnv_i64(h, total_mm);

    printf("compress_lzw_codec scale=%d rounds=%d raw_bytes=%lld codes=%lld "
           "packed_bytes=%lld clears=%lld kwkwk=%lld milli_bpb=%lld "
           "mismatches=%lld ok=%d code_crc=%016llx checksum=%016llx\n",
           scale, total_rounds, (long long)raw_bytes, (long long)total_codes,
           (long long)total_packed, (long long)total_clears, (long long)total_kwkwk,
           (long long)milli_bpb, (long long)total_mm, ok,
           (unsigned long long)code_crc, (unsigned long long)h);

    free(raw);
    free(dec);
    free(ht_key);
    free(ht_val);
    free(codes);
    free(packed);
    free(dec_prefix);
    free(dec_suffix);
    free(dec_stack);
    return ok ? 0 : 1;
}
