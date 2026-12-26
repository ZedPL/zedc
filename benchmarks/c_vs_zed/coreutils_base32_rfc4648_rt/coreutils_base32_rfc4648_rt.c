/*
 * RFC 4648 Base32 Encode + Strict Padded Decode Round-Trip Benchmark over a
 * 2 MiB Deterministic Synthetic Binary Buffer with IEEE CRC-32 Verification (C99).
 *
 * Bit-exact C99 counterpart to `coreutils_base32_rfc4648_rt.zed`.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BASE_BUF_BYTES = 2097152,
    MAX_SCALE = 1000,
    M31 = 2147483647,
    LCG_MUL = 1103515245,
    LCG_INC = 12345,
    SEED_INIT = 305419896,
    B32_IN_QUANTUM = 5,
    B32_OUT_QUANTUM = 8,
    B32_ALPHA_LEN = 32,
    ASCII_ZERO = 48,
    ASCII_TWO = 50,
    ASCII_SEVEN = 55,
    ASCII_EQ = 61,
    ASCII_A = 65,
    ASCII_Z = 90,
    B32_DIGIT_BASE = 26,
    DEC_INVALID = -1,
    DEC_PAD = -2,
    ERR_OK = 0,
    ERR_LEN = 1,
    ERR_CHAR = 2,
    ERR_PAD_POS = 3,
    ERR_PAD_COUNT = 4,
    ERR_PAD_BITS = 5,
    CRC_TABLE_LEN = 256,
    CRC_BITS_PER_BYTE = 8,
    BYTE_MASK = 255,
    FIVE_BIT_MASK = 31
};

static const uint32_t CRC32_POLY = 0xEDB88320U;
static const uint32_t CRC32_INIT = 0xFFFFFFFFU;

static const uint8_t B32_ALPHA[B32_ALPHA_LEN] = {
    'A', 'B', 'C', 'D', 'E', 'F', 'G', 'H',
    'I', 'J', 'K', 'L', 'M', 'N', 'O', 'P',
    'Q', 'R', 'S', 'T', 'U', 'V', 'W', 'X',
    'Y', 'Z', '2', '3', '4', '5', '6', '7'
};

typedef struct {
    int64_t len;
    int64_t err;
} DecodeResult;

static int64_t lcg_next(int64_t s) {
    return ((s & M31) * (int64_t)LCG_MUL + (int64_t)LCG_INC) & M31;
}

static void generate_buffer(uint8_t *buf, int64_t total_bytes) {
    int64_t s = SEED_INIT;
    for (int64_t i = 0; i < total_bytes; ++i) {
        s = lcg_next(s);
        buf[i] = (uint8_t)(((s >> 16) ^ (i & BYTE_MASK)) & BYTE_MASK);
    }
}

static void build_crc32_table(uint32_t table[CRC_TABLE_LEN]) {
    for (uint32_t i = 0; i < CRC_TABLE_LEN; ++i) {
        uint32_t c = i;
        for (int b = 0; b < CRC_BITS_PER_BYTE; ++b) {
            if ((c & 1U) != 0U) {
                c = (c >> 1) ^ CRC32_POLY;
            } else {
                c >>= 1;
            }
        }
        table[i] = c;
    }
}

static uint32_t crc32_buf(const uint32_t table[CRC_TABLE_LEN], const uint8_t *buf, int64_t len) {
    uint32_t crc = CRC32_INIT;
    for (int64_t i = 0; i < len; ++i) {
        crc = table[(crc ^ (uint32_t)buf[i]) & (uint32_t)BYTE_MASK] ^ (crc >> 8);
    }
    return crc ^ CRC32_INIT;
}

static int64_t base32_encoded_len(int64_t in_len) {
    if (in_len <= 0) {
        return 0;
    }
    return ((in_len + B32_IN_QUANTUM - 1) / B32_IN_QUANTUM) * B32_OUT_QUANTUM;
}

static int64_t base32_encode(const uint8_t *in_buf, int64_t in_len, uint8_t *out_buf) {
    int64_t full = in_len / B32_IN_QUANTUM;
    int64_t rem = in_len - full * B32_IN_QUANTUM;
    int64_t op = 0;

    for (int64_t q = 0; q < full; ++q) {
        int64_t ip = q * B32_IN_QUANTUM;
        int64_t b0 = (int64_t)in_buf[ip + 0];
        int64_t b1 = (int64_t)in_buf[ip + 1];
        int64_t b2 = (int64_t)in_buf[ip + 2];
        int64_t b3 = (int64_t)in_buf[ip + 3];
        int64_t b4 = (int64_t)in_buf[ip + 4];
        out_buf[op + 0] = B32_ALPHA[(b0 >> 3) & FIVE_BIT_MASK];
        out_buf[op + 1] = B32_ALPHA[((b0 & 7) << 2) | ((b1 >> 6) & 3)];
        out_buf[op + 2] = B32_ALPHA[(b1 >> 1) & FIVE_BIT_MASK];
        out_buf[op + 3] = B32_ALPHA[((b1 & 1) << 4) | ((b2 >> 4) & 15)];
        out_buf[op + 4] = B32_ALPHA[((b2 & 15) << 1) | ((b3 >> 7) & 1)];
        out_buf[op + 5] = B32_ALPHA[(b3 >> 2) & FIVE_BIT_MASK];
        out_buf[op + 6] = B32_ALPHA[((b3 & 3) << 3) | ((b4 >> 5) & 7)];
        out_buf[op + 7] = B32_ALPHA[b4 & FIVE_BIT_MASK];
        op += B32_OUT_QUANTUM;
    }

    if (rem > 0) {
        int64_t ip = full * B32_IN_QUANTUM;
        int64_t b0 = (int64_t)in_buf[ip + 0];
        int64_t b1 = rem > 1 ? (int64_t)in_buf[ip + 1] : 0;
        int64_t b2 = rem > 2 ? (int64_t)in_buf[ip + 2] : 0;
        int64_t b3 = rem > 3 ? (int64_t)in_buf[ip + 3] : 0;
        out_buf[op + 0] = B32_ALPHA[(b0 >> 3) & FIVE_BIT_MASK];
        out_buf[op + 1] = B32_ALPHA[((b0 & 7) << 2) | ((b1 >> 6) & 3)];
        out_buf[op + 2] = rem > 1 ? B32_ALPHA[(b1 >> 1) & FIVE_BIT_MASK] : (uint8_t)ASCII_EQ;
        out_buf[op + 3] = rem > 1 ? B32_ALPHA[((b1 & 1) << 4) | ((b2 >> 4) & 15)] : (uint8_t)ASCII_EQ;
        out_buf[op + 4] = rem > 2 ? B32_ALPHA[((b2 & 15) << 1) | ((b3 >> 7) & 1)] : (uint8_t)ASCII_EQ;
        out_buf[op + 5] = rem > 3 ? B32_ALPHA[(b3 >> 2) & FIVE_BIT_MASK] : (uint8_t)ASCII_EQ;
        out_buf[op + 6] = rem > 3 ? B32_ALPHA[(b3 & 3) << 3] : (uint8_t)ASCII_EQ;
        out_buf[op + 7] = (uint8_t)ASCII_EQ;
        op += B32_OUT_QUANTUM;
    }
    return op;
}

static int64_t b32_decode_char(uint8_t ch) {
    if (ch >= ASCII_A && ch <= ASCII_Z) {
        return (int64_t)(ch - ASCII_A);
    }
    if (ch >= ASCII_TWO && ch <= ASCII_SEVEN) {
        return (int64_t)(ch - ASCII_TWO + B32_DIGIT_BASE);
    }
    if (ch == ASCII_EQ) {
        return DEC_PAD;
    }
    return DEC_INVALID;
}

static DecodeResult base32_decode_strict(const uint8_t *enc, int64_t enc_len, uint8_t *out_buf) {
    DecodeResult res;
    res.len = 0;
    res.err = ERR_OK;
    if (enc_len == 0) {
        return res;
    }
    if ((enc_len % B32_OUT_QUANTUM) != 0) {
        res.err = ERR_LEN;
        return res;
    }

    int64_t num_q = enc_len / B32_OUT_QUANTUM;
    int64_t op = 0;

    for (int64_t q = 0; q < num_q - 1; ++q) {
        int64_t ip = q * B32_OUT_QUANTUM;
        int64_t v0 = b32_decode_char(enc[ip + 0]);
        int64_t v1 = b32_decode_char(enc[ip + 1]);
        int64_t v2 = b32_decode_char(enc[ip + 2]);
        int64_t v3 = b32_decode_char(enc[ip + 3]);
        int64_t v4 = b32_decode_char(enc[ip + 4]);
        int64_t v5 = b32_decode_char(enc[ip + 5]);
        int64_t v6 = b32_decode_char(enc[ip + 6]);
        int64_t v7 = b32_decode_char(enc[ip + 7]);
        if (v0 < 0 || v1 < 0 || v2 < 0 || v3 < 0 || v4 < 0 || v5 < 0 || v6 < 0 || v7 < 0) {
            int any_pad = (v0 == DEC_PAD || v1 == DEC_PAD || v2 == DEC_PAD || v3 == DEC_PAD ||
                           v4 == DEC_PAD || v5 == DEC_PAD || v6 == DEC_PAD || v7 == DEC_PAD);
            res.err = any_pad ? ERR_PAD_POS : ERR_CHAR;
            return res;
        }
        out_buf[op + 0] = (uint8_t)(((v0 << 3) | (v1 >> 2)) & BYTE_MASK);
        out_buf[op + 1] = (uint8_t)(((v1 << 6) | (v2 << 1) | (v3 >> 4)) & BYTE_MASK);
        out_buf[op + 2] = (uint8_t)(((v3 << 4) | (v4 >> 1)) & BYTE_MASK);
        out_buf[op + 3] = (uint8_t)(((v4 << 7) | (v5 << 2) | (v6 >> 3)) & BYTE_MASK);
        out_buf[op + 4] = (uint8_t)(((v6 << 5) | v7) & BYTE_MASK);
        op += B32_IN_QUANTUM;
    }

    int64_t last_ip = (num_q - 1) * B32_OUT_QUANTUM;
    int64_t vals[B32_OUT_QUANTUM];
    int64_t pads = 0;
    int64_t seen_pad = 0;
    for (int64_t k = 0; k < B32_OUT_QUANTUM; ++k) {
        int64_t v = b32_decode_char(enc[last_ip + k]);
        if (v == DEC_INVALID) {
            res.err = ERR_CHAR;
            return res;
        }
        if (v == DEC_PAD) {
            seen_pad = 1;
            pads += 1;
            vals[k] = 0;
        } else {
            if (seen_pad != 0) {
                res.err = ERR_PAD_POS;
                return res;
            }
            vals[k] = v;
        }
    }

    int64_t tail_bytes = 0;
    if (pads == 0) {
        tail_bytes = 5;
    } else if (pads == 1) {
        if ((vals[6] & 7) != 0) {
            res.err = ERR_PAD_BITS;
            return res;
        }
        tail_bytes = 4;
    } else if (pads == 3) {
        if ((vals[4] & 1) != 0) {
            res.err = ERR_PAD_BITS;
            return res;
        }
        tail_bytes = 3;
    } else if (pads == 4) {
        if ((vals[3] & 15) != 0) {
            res.err = ERR_PAD_BITS;
            return res;
        }
        tail_bytes = 2;
    } else if (pads == 6) {
        if ((vals[1] & 3) != 0) {
            res.err = ERR_PAD_BITS;
            return res;
        }
        tail_bytes = 1;
    } else {
        res.err = ERR_PAD_COUNT;
        return res;
    }

    out_buf[op + 0] = (uint8_t)(((vals[0] << 3) | (vals[1] >> 2)) & BYTE_MASK);
    if (tail_bytes > 1) {
        out_buf[op + 1] = (uint8_t)(((vals[1] << 6) | (vals[2] << 1) | (vals[3] >> 4)) & BYTE_MASK);
    }
    if (tail_bytes > 2) {
        out_buf[op + 2] = (uint8_t)(((vals[3] << 4) | (vals[4] >> 1)) & BYTE_MASK);
    }
    if (tail_bytes > 3) {
        out_buf[op + 3] = (uint8_t)(((vals[4] << 7) | (vals[5] << 2) | (vals[6] >> 3)) & BYTE_MASK);
    }
    if (tail_bytes > 4) {
        out_buf[op + 4] = (uint8_t)(((vals[6] << 5) | vals[7]) & BYTE_MASK);
    }
    res.len = op + tail_bytes;
    return res;
}

static int64_t check_rfc4648_vector(const char *plain, const char *expected_enc) {
    int64_t in_len = (int64_t)strlen(plain);
    int64_t exp_len = (int64_t)strlen(expected_enc);
    uint8_t enc[32];
    uint8_t dec[32];
    int64_t elen = base32_encode((const uint8_t *)plain, in_len, enc);
    if (elen != exp_len) {
        return 0;
    }
    for (int64_t i = 0; i < exp_len; ++i) {
        if (enc[i] != (uint8_t)expected_enc[i]) {
            return 0;
        }
    }
    DecodeResult dr = base32_decode_strict(enc, elen, dec);
    if (dr.err != ERR_OK || dr.len != in_len) {
        return 0;
    }
    for (int64_t i = 0; i < in_len; ++i) {
        if (dec[i] != (uint8_t)plain[i]) {
            return 0;
        }
    }
    return 1;
}

static int64_t run_rfc4648_vectors(void) {
    int64_t passed = 0;
    passed += check_rfc4648_vector("", "");
    passed += check_rfc4648_vector("f", "MY======");
    passed += check_rfc4648_vector("fo", "MZXQ====");
    passed += check_rfc4648_vector("foo", "MZXW6===");
    passed += check_rfc4648_vector("foob", "MZXW6YQ=");
    passed += check_rfc4648_vector("fooba", "MZXW6YTB");
    passed += check_rfc4648_vector("foobar", "MZXW6YTBOI======");
    return passed;
}

static int64_t check_negative_case(const char *bad_enc, int64_t expected_err) {
    uint8_t dec[32];
    DecodeResult dr = base32_decode_strict((const uint8_t *)bad_enc, (int64_t)strlen(bad_enc), dec);
    return dr.err == expected_err ? 1 : 0;
}

static int64_t run_negative_controls(void) {
    int64_t passed = 0;
    passed += check_negative_case("MY=====", ERR_LEN);
    passed += check_negative_case("MY0=====", ERR_CHAR);
    passed += check_negative_case("MY===A==", ERR_PAD_POS);
    passed += check_negative_case("MY======MZXW6YTB", ERR_PAD_POS);
    passed += check_negative_case("MZXW6Y==", ERR_PAD_COUNT);
    passed += check_negative_case("========", ERR_PAD_COUNT);
    passed += check_negative_case("MZ======", ERR_PAD_BITS);
    passed += check_negative_case("MZXR====", ERR_PAD_BITS);
    passed += check_negative_case("MZXW7===", ERR_PAD_BITS);
    passed += check_negative_case("MZXW6YR=", ERR_PAD_BITS);
    return passed;
}

static int64_t count_mismatches(const uint8_t *a, const uint8_t *b, int64_t len) {
    int64_t diff = 0;
    for (int64_t i = 0; i < len; ++i) {
        if (a[i] != b[i]) {
            diff += 1;
        }
    }
    return diff;
}

static int64_t parse_pos_int(const char *s) {
    if (s == NULL || s[0] == '\0') {
        return 0;
    }
    int64_t a = 0;
    for (size_t i = 0; s[i] != '\0'; ++i) {
        int64_t d = (int64_t)(unsigned char)s[i] - ASCII_ZERO;
        if (d < 0 || d > 9 || a > MAX_SCALE) {
            return 0;
        }
        a = a * 10 + d;
    }
    return (a > 0 && a <= MAX_SCALE) ? a : 0;
}

static int64_t parse_scale(int argc, char **argv) {
    for (int i = 0; i < argc; ++i) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            int64_t v = parse_pos_int(argv[i + 1]);
            return v > 0 ? v : 1;
        }
    }
    if (argc > 1) {
        int64_t v = parse_pos_int(argv[1]);
        return v > 0 ? v : 1;
    }
    return 1;
}

int main(int argc, char **argv) {
    int64_t scale = parse_scale(argc, argv);
    int64_t total_bytes = (int64_t)BASE_BUF_BYTES * scale;
    int64_t enc_cap = base32_encoded_len(total_bytes);

    uint8_t *raw = (uint8_t *)malloc((size_t)total_bytes);
    uint8_t *enc = (uint8_t *)malloc((size_t)enc_cap);
    uint8_t *dec = (uint8_t *)malloc((size_t)total_bytes);
    if (raw == NULL || enc == NULL || dec == NULL) {
        free(raw);
        free(enc);
        free(dec);
        return 1;
    }

    uint32_t crc_tbl[CRC_TABLE_LEN];
    build_crc32_table(crc_tbl);
    generate_buffer(raw, total_bytes);

    int64_t enc_len = base32_encode(raw, total_bytes, enc);
    DecodeResult dr = base32_decode_strict(enc, enc_len, dec);

    uint32_t crc_in = crc32_buf(crc_tbl, raw, total_bytes);
    uint32_t crc_enc = crc32_buf(crc_tbl, enc, enc_len);
    uint32_t crc_dec = crc32_buf(crc_tbl, dec, dr.len);
    int64_t mismatches = dr.len == total_bytes ? count_mismatches(raw, dec, total_bytes) : total_bytes;
    int64_t vec_passed = run_rfc4648_vectors();
    int64_t neg_passed = run_negative_controls();

    free(raw);
    free(enc);
    free(dec);

    int ok = dr.err == ERR_OK
        && dr.len == total_bytes
        && enc_len == enc_cap
        && mismatches == 0
        && crc_dec == crc_in
        && vec_passed == 7
        && neg_passed == 10;

    printf("coreutils_base32_rfc4648_rt scale=%" PRId64 " in_bytes=%" PRId64
           " enc_len=%" PRId64 " dec_len=%" PRId64 " mismatches=%" PRId64
           " vec_passed=%" PRId64 " neg_passed=%" PRId64
           " crc32_in=%08" PRIx32 " crc32_enc=%08" PRIx32 " crc32_dec=%08" PRIx32
           " ok=%d\n",
           scale, total_bytes, enc_len, dr.len, mismatches,
           vec_passed, neg_passed, crc_in, crc_enc, crc_dec, ok ? 1 : 0);
    return ok ? 0 : 1;
}
