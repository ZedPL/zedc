/*
 * RFC 4648 Base64 Streaming Encode + Decode + Padding Validation + Wrap-76
 * (`base64` / `base64 -d`) Round-Trip & Negative-Control Benchmark (C99).
 *
 * Bit-exact C99 counterpart to `coreutils_base64_rfc4648.zed`.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BASE_PAYLOADS = 128,
    M31 = 2147483647,
    LCG_MUL = 1103515245,
    LCG_INC = 12345,
    SEED_BASE = 246813579,
    SEED_STRIDE = 19384751,
    WRAP_76 = 76,
    WRAP_64 = 64,
    WRAP_NONE = 0,
    ASCII_LF = 10,
    ASCII_CR = 13,
    ASCII_BANG = 33,
    ASCII_EQ = 61,
    ASCII_A = 65,
    ASCII_B = 66,
    DEC_INVALID = -1,
    DEC_PAD = -2,
    DEC_WS = -3,
    PAD_SENTINEL = 64,
    ERR_OK = 0,
    ERR_BAD_CHAR = 1,
    ERR_BAD_PAD_POS = 2,
    ERR_DATA_AFTER_PAD = 3,
    ERR_BAD_PAD_SEQ = 4,
    ERR_TRUNCATED = 5,
    ERR_NONZERO_PAD_BITS = 6
};

static const uint64_t M32 = 4294967295ULL;
static const uint64_t FNV_INIT_HI = 3421674724ULL;
static const uint64_t FNV_INIT_LO = 2216829733ULL;

typedef struct {
    uint64_t hi;
    uint64_t lo;
} U64;

typedef struct {
    int64_t *out;
    int64_t out_len;
    int64_t carry_len;
    int64_t carry0;
    int64_t carry1;
    int64_t col;
    int64_t lines;
    int64_t pad_chars;
} EncState;

typedef struct {
    int64_t *out;
    int64_t out_len;
    int64_t q_len;
    int64_t q0;
    int64_t q1;
    int64_t q2;
    int64_t seen_pad;
    int64_t pad_chars;
    int64_t err;
} DecState;

typedef struct {
    int64_t total_raw;
    int64_t total_enc;
    int64_t total_lines;
    int64_t total_pads;
    int64_t neg_passed;
    int64_t verify_err;
    U64 h;
} BenchSummary;

static U64 fnv_init(void) {
    U64 h;
    h.hi = FNV_INIT_HI;
    h.lo = FNV_INIT_LO;
    return h;
}

static U64 fnv_i64(U64 h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; ++k) {
        uint64_t b = (u >> (k * 8)) & 255ULL;
        uint64_t x = h.lo ^ b;
        uint64_t prod = x * 435ULL;
        uint64_t nh = (h.hi * 435ULL + (prod >> 32) + ((x & 16777215ULL) * 256ULL)) & M32;
        h.hi = nh;
        h.lo = prod & M32;
    }
    return h;
}

static U64 fnv_bytes_sampled(U64 h, const int64_t *buf, int64_t n) {
    int64_t stride = (n > 256) ? 7 : 1;
    for (int64_t i = 0; i < n; i += stride) {
        h = fnv_i64(h, buf[i] + i * 257);
    }
    if (n > 0) {
        h = fnv_i64(h, buf[n - 1]);
    }
    return h;
}

static int64_t lcg_next(int64_t s) {
    return ((s & M31) * (int64_t)LCG_MUL + (int64_t)LCG_INC) & M31;
}

static void build_enc_table(int64_t tbl[64]) {
    for (int64_t i = 0; i < 64; ++i) {
        if (i < 26) {
            tbl[i] = 65 + i;
        } else if (i < 52) {
            tbl[i] = 97 + (i - 26);
        } else if (i < 62) {
            tbl[i] = 48 + (i - 52);
        } else if (i == 62) {
            tbl[i] = 43;
        } else {
            tbl[i] = 47;
        }
    }
}

static void build_dec_table(int64_t tbl[256]) {
    for (int64_t i = 0; i < 256; ++i) {
        if (i >= 65 && i <= 90) {
            tbl[i] = i - 65;
        } else if (i >= 97 && i <= 122) {
            tbl[i] = i - 97 + 26;
        } else if (i >= 48 && i <= 57) {
            tbl[i] = i - 48 + 52;
        } else if (i == 43) {
            tbl[i] = 62;
        } else if (i == 47) {
            tbl[i] = 63;
        } else if (i == ASCII_EQ) {
            tbl[i] = DEC_PAD;
        } else if (i == ASCII_LF || i == ASCII_CR) {
            tbl[i] = DEC_WS;
        } else {
            tbl[i] = DEC_INVALID;
        }
    }
}

static int64_t enc_capacity(int64_t raw_len, int64_t wrap_cols) {
    int64_t quads = (raw_len + 2) / 3;
    int64_t chars = quads * 4;
    int64_t nl = (wrap_cols > 0 && chars > 0) ? ((chars + wrap_cols - 1) / wrap_cols) : 0;
    return chars + nl + 16;
}

static void enc_emit_char(EncState *st, int64_t ch, int64_t wrap_cols) {
    st->out[st->out_len++] = ch;
    if (wrap_cols > 0) {
        st->col += 1;
        if (st->col == wrap_cols) {
            st->out[st->out_len++] = ASCII_LF;
            st->col = 0;
            st->lines += 1;
        }
    }
}

static void enc_emit_triplet(
    EncState *st,
    const int64_t enc_tbl[64],
    int64_t b0,
    int64_t b1,
    int64_t b2,
    int64_t wrap_cols
) {
    int64_t c0 = (b0 >> 2) & 63;
    int64_t c1 = ((b0 & 3) << 4) | ((b1 >> 4) & 15);
    int64_t c2 = ((b1 & 15) << 2) | ((b2 >> 6) & 3);
    int64_t c3 = b2 & 63;
    enc_emit_char(st, enc_tbl[c0], wrap_cols);
    enc_emit_char(st, enc_tbl[c1], wrap_cols);
    enc_emit_char(st, enc_tbl[c2], wrap_cols);
    enc_emit_char(st, enc_tbl[c3], wrap_cols);
}

static void enc_feed_chunk(
    EncState *st,
    const int64_t enc_tbl[64],
    const int64_t *raw,
    int64_t start,
    int64_t end,
    int64_t wrap_cols
) {
    for (int64_t i = start; i < end; ++i) {
        int64_t b = raw[i];
        if (st->carry_len == 0) {
            st->carry0 = b;
            st->carry_len = 1;
        } else if (st->carry_len == 1) {
            st->carry1 = b;
            st->carry_len = 2;
        } else {
            enc_emit_triplet(st, enc_tbl, st->carry0, st->carry1, b, wrap_cols);
            st->carry_len = 0;
        }
    }
}

static void enc_finish(EncState *st, const int64_t enc_tbl[64], int64_t wrap_cols) {
    if (st->carry_len == 1) {
        int64_t b0 = st->carry0;
        enc_emit_char(st, enc_tbl[(b0 >> 2) & 63], wrap_cols);
        enc_emit_char(st, enc_tbl[(b0 & 3) << 4], wrap_cols);
        enc_emit_char(st, ASCII_EQ, wrap_cols);
        enc_emit_char(st, ASCII_EQ, wrap_cols);
        st->pad_chars += 2;
        st->carry_len = 0;
    } else if (st->carry_len == 2) {
        int64_t b0 = st->carry0;
        int64_t b1 = st->carry1;
        enc_emit_char(st, enc_tbl[(b0 >> 2) & 63], wrap_cols);
        enc_emit_char(st, enc_tbl[((b0 & 3) << 4) | ((b1 >> 4) & 15)], wrap_cols);
        enc_emit_char(st, enc_tbl[(b1 & 15) << 2], wrap_cols);
        enc_emit_char(st, ASCII_EQ, wrap_cols);
        st->pad_chars += 1;
        st->carry_len = 0;
    }
    if (wrap_cols > 0 && st->col > 0) {
        st->out[st->out_len++] = ASCII_LF;
        st->col = 0;
        st->lines += 1;
    }
}

static void encode_stream(
    const int64_t enc_tbl[64],
    const int64_t *raw,
    int64_t raw_len,
    int64_t chunk_sz,
    int64_t wrap_cols,
    EncState *st
) {
    int64_t cap = enc_capacity(raw_len, wrap_cols);
    st->out = (int64_t *)calloc((size_t)cap, sizeof(int64_t));
    st->out_len = 0;
    st->carry_len = 0;
    st->carry0 = 0;
    st->carry1 = 0;
    st->col = 0;
    st->lines = 0;
    st->pad_chars = 0;

    int64_t pos = 0;
    while (pos < raw_len) {
        int64_t end = pos + chunk_sz;
        if (end > raw_len) {
            end = raw_len;
        }
        enc_feed_chunk(st, enc_tbl, raw, pos, end, wrap_cols);
        pos = end;
    }
    enc_finish(st, enc_tbl, wrap_cols);
}

static int64_t verify_wrap_invariant(const int64_t *enc, int64_t enc_len, int64_t wrap_cols) {
    if (enc_len == 0) {
        return 0;
    }
    if (wrap_cols == 0) {
        for (int64_t i = 0; i < enc_len; ++i) {
            if (enc[i] == ASCII_LF) {
                return 1;
            }
        }
        return 0;
    }
    if (enc[enc_len - 1] != ASCII_LF) {
        return 1;
    }
    int64_t col = 0;
    for (int64_t i = 0; i < enc_len; ++i) {
        if (enc[i] == ASCII_LF) {
            if (col == 0 || col > wrap_cols) {
                return 1;
            }
            if (i + 1 < enc_len && col != wrap_cols) {
                return 1;
            }
            col = 0;
        } else {
            col += 1;
        }
    }
    return (col == 0) ? 0 : 1;
}

static void dec_feed_chunk(
    DecState *st,
    const int64_t dec_tbl[256],
    const int64_t *enc,
    int64_t start,
    int64_t end
) {
    for (int64_t i = start; i < end && st->err == ERR_OK; ++i) {
        int64_t b = enc[i];
        int64_t d = (b >= 0 && b < 256) ? dec_tbl[b] : DEC_INVALID;
        if (d == DEC_WS) {
            continue;
        }
        if (d == DEC_INVALID) {
            st->err = ERR_BAD_CHAR;
        } else if (st->seen_pad == 1) {
            st->err = ERR_DATA_AFTER_PAD;
        } else if (d == DEC_PAD) {
            st->pad_chars += 1;
            if (st->q_len == 0 || st->q_len == 1) {
                st->err = ERR_BAD_PAD_POS;
            } else if (st->q_len == 2) {
                st->q2 = PAD_SENTINEL;
                st->q_len = 3;
            } else if (st->q2 == PAD_SENTINEL) {
                if ((st->q1 & 15) != 0) {
                    st->err = ERR_NONZERO_PAD_BITS;
                } else {
                    st->out[st->out_len++] = (st->q0 << 2) | (st->q1 >> 4);
                    st->q_len = 0;
                    st->seen_pad = 1;
                }
            } else {
                if ((st->q2 & 3) != 0) {
                    st->err = ERR_NONZERO_PAD_BITS;
                } else {
                    st->out[st->out_len++] = (st->q0 << 2) | (st->q1 >> 4);
                    st->out[st->out_len++] = ((st->q1 & 15) << 4) | (st->q2 >> 2);
                    st->q_len = 0;
                    st->seen_pad = 1;
                }
            }
        } else {
            if (st->q_len == 0) {
                st->q0 = d;
                st->q_len = 1;
            } else if (st->q_len == 1) {
                st->q1 = d;
                st->q_len = 2;
            } else if (st->q_len == 2) {
                st->q2 = d;
                st->q_len = 3;
            } else if (st->q2 == PAD_SENTINEL) {
                st->err = ERR_BAD_PAD_SEQ;
            } else {
                st->out[st->out_len++] = (st->q0 << 2) | (st->q1 >> 4);
                st->out[st->out_len++] = ((st->q1 & 15) << 4) | (st->q2 >> 2);
                st->out[st->out_len++] = ((st->q2 & 3) << 6) | d;
                st->q_len = 0;
            }
        }
    }
}

static void decode_stream(
    const int64_t dec_tbl[256],
    const int64_t *enc,
    int64_t enc_len,
    int64_t chunk_sz,
    DecState *st
) {
    int64_t cap = (enc_len / 4) * 3 + 16;
    st->out = (int64_t *)calloc((size_t)cap, sizeof(int64_t));
    st->out_len = 0;
    st->q_len = 0;
    st->q0 = 0;
    st->q1 = 0;
    st->q2 = 0;
    st->seen_pad = 0;
    st->pad_chars = 0;
    st->err = ERR_OK;

    int64_t pos = 0;
    while (pos < enc_len && st->err == ERR_OK) {
        int64_t end = pos + chunk_sz;
        if (end > enc_len) {
            end = enc_len;
        }
        dec_feed_chunk(st, dec_tbl, enc, pos, end);
        pos = end;
    }
    if (st->err == ERR_OK && st->q_len != 0) {
        st->err = ERR_TRUNCATED;
    }
}

static int64_t find_last_non_lf(const int64_t *buf, int64_t len) {
    for (int64_t i = len - 1; i >= 0; --i) {
        if (buf[i] != ASCII_LF) {
            return i;
        }
    }
    return -1;
}

static int64_t find_last_data_before_pad(const int64_t *buf, int64_t len) {
    for (int64_t i = len - 1; i >= 0; --i) {
        if (buf[i] != ASCII_LF && buf[i] != ASCII_EQ) {
            return i;
        }
    }
    return -1;
}

static int64_t run_negative_control(
    const int64_t enc_tbl[64],
    const int64_t dec_tbl[256],
    const int64_t *enc,
    int64_t enc_len,
    int64_t raw_len,
    int64_t dec_chunk,
    int64_t kind
) {
    int64_t rem = raw_len % 3;
    int64_t max_len = enc_len + 16;
    int64_t *mut = (int64_t *)calloc((size_t)max_len, sizeof(int64_t));
    int64_t mut_len = enc_len;
    for (int64_t i = 0; i < enc_len; ++i) {
        mut[i] = enc[i];
    }

    int64_t expected = ERR_OK;
    if (kind == 0) {
        expected = ERR_BAD_CHAR;
        int64_t mid = enc_len / 2;
        if (mut[mid] == ASCII_LF && mid > 0) {
            mid -= 1;
        }
        mut[mid] = ASCII_BANG;
    } else if (kind == 1) {
        expected = ERR_TRUNCATED;
        int64_t last = find_last_non_lf(mut, enc_len);
        mut_len = (last >= 0) ? last : 0;
    } else if (kind == 2) {
        expected = ERR_BAD_PAD_POS;
        mut[0] = ASCII_EQ;
    } else if (kind == 3) {
        expected = ERR_DATA_AFTER_PAD;
        int64_t last = find_last_non_lf(mut, enc_len);
        mut_len = last + 1;
        if (rem == 0) {
            mut[mut_len++] = ASCII_A;
            mut[mut_len++] = ASCII_A;
            mut[mut_len++] = ASCII_EQ;
            mut[mut_len++] = ASCII_EQ;
        }
        mut[mut_len++] = ASCII_A;
        mut[mut_len++] = ASCII_A;
        mut[mut_len++] = ASCII_A;
        mut[mut_len++] = ASCII_A;
    } else if (kind == 4) {
        expected = ERR_NONZERO_PAD_BITS;
        if (rem == 0) {
            int64_t last = find_last_non_lf(mut, enc_len);
            mut_len = last + 1;
            mut[mut_len++] = ASCII_A;
            mut[mut_len++] = ASCII_B;
            mut[mut_len++] = ASCII_EQ;
            mut[mut_len++] = ASCII_EQ;
        } else {
            int64_t pos = find_last_data_before_pad(mut, enc_len);
            int64_t v = dec_tbl[mut[pos]];
            mut[pos] = enc_tbl[v ^ 1];
        }
    } else {
        expected = ERR_BAD_PAD_SEQ;
        int64_t pos = find_last_non_lf(mut, enc_len);
        if (rem != 0) {
            int64_t dropped = 0;
            while (pos >= 0 && dropped < 4) {
                if (mut[pos] != ASCII_LF) {
                    dropped += 1;
                }
                pos -= 1;
            }
        }
        mut_len = pos + 1;
        mut[mut_len++] = ASCII_A;
        mut[mut_len++] = ASCII_A;
        mut[mut_len++] = ASCII_EQ;
        mut[mut_len++] = ASCII_A;
    }

    DecState dst;
    decode_stream(dec_tbl, mut, mut_len, dec_chunk, &dst);
    int64_t passed = (dst.err == expected) ? 1 : 0;
    free(dst.out);
    free(mut);
    return passed;
}

static int64_t payload_length_for(int64_t idx) {
    if (idx == 0) {
        return 0;
    }
    if (idx == 1) {
        return 1;
    }
    if (idx == 2) {
        return 2;
    }
    if (idx == 3) {
        return 3;
    }
    if (idx == 4) {
        return 57;
    }
    if (idx == 5) {
        return 58;
    }
    return 2048 + ((idx * 997 + 131) % 8192);
}

static int64_t wrap_cols_for(int64_t idx) {
    int64_t m = idx % 4;
    if (m == 3) {
        return WRAP_NONE;
    }
    if (m == 2) {
        return WRAP_64;
    }
    return WRAP_76;
}

static int64_t enc_chunk_for(int64_t idx) {
    int64_t m = idx % 5;
    if (m == 0) {
        return 19;
    }
    if (m == 1) {
        return 37;
    }
    if (m == 2) {
        return 64;
    }
    if (m == 3) {
        return 127;
    }
    return 251;
}

static int64_t dec_chunk_for(int64_t idx) {
    int64_t m = idx % 5;
    if (m == 0) {
        return 23;
    }
    if (m == 1) {
        return 41;
    }
    if (m == 2) {
        return 79;
    }
    if (m == 3) {
        return 131;
    }
    return 257;
}

static void run_payload(
    int64_t idx,
    const int64_t enc_tbl[64],
    const int64_t dec_tbl[256],
    BenchSummary *sum
) {
    int64_t raw_len = payload_length_for(idx);
    int64_t wrap_cols = wrap_cols_for(idx);
    int64_t enc_chunk = enc_chunk_for(idx);
    int64_t dec_chunk = dec_chunk_for(idx);

    int64_t *raw = (int64_t *)calloc((size_t)(raw_len + 1), sizeof(int64_t));
    int64_t s = (SEED_BASE + idx * SEED_STRIDE) & M31;
    for (int64_t i = 0; i < raw_len; ++i) {
        s = lcg_next(s);
        raw[i] = (s >> 15) & 255;
    }

    EncState est;
    encode_stream(enc_tbl, raw, raw_len, enc_chunk, wrap_cols, &est);
    int64_t wrap_err = verify_wrap_invariant(est.out, est.out_len, wrap_cols);

    DecState dst;
    decode_stream(dec_tbl, est.out, est.out_len, dec_chunk, &dst);

    int64_t rt_err = (dst.err != ERR_OK || dst.out_len != raw_len || dst.pad_chars != est.pad_chars)
                         ? 1
                         : 0;
    if (rt_err == 0) {
        for (int64_t i = 0; i < raw_len; ++i) {
            if (dst.out[i] != raw[i]) {
                rt_err = 1;
                break;
            }
        }
    }

    int64_t neg_ok = 0;
    int64_t neg_err = 0;
    if (raw_len >= 3) {
        int64_t p = run_negative_control(enc_tbl, dec_tbl, est.out, est.out_len, raw_len, dec_chunk, idx % 6);
        if (p == 1) {
            neg_ok = 1;
        } else {
            neg_err = 1;
        }
    }

    U64 h = sum->h;
    h = fnv_i64(h, raw_len);
    h = fnv_i64(h, est.out_len);
    h = fnv_i64(h, est.lines);
    h = fnv_i64(h, est.pad_chars);
    h = fnv_bytes_sampled(h, est.out, est.out_len);
    h = fnv_bytes_sampled(h, dst.out, dst.out_len);

    sum->total_raw += raw_len;
    sum->total_enc += est.out_len;
    sum->total_lines += est.lines;
    sum->total_pads += est.pad_chars;
    sum->neg_passed += neg_ok;
    sum->verify_err += wrap_err + rt_err + neg_err;
    sum->h = h;

    free(dst.out);
    free(est.out);
    free(raw);
}

static int64_t parse_pos_int(const char *s) {
    if (s == NULL || s[0] == '\0') {
        return 0;
    }
    int64_t a = 0;
    for (size_t i = 0; s[i] != '\0'; ++i) {
        int64_t d = (int64_t)(unsigned char)s[i] - 48;
        if (d < 0 || d > 9 || a > 1000000) {
            return 0;
        }
        a = a * 10 + d;
    }
    return (a > 0 && a <= 1000000) ? a : 0;
}

static int64_t parse_scale(int argc, char **argv) {
    for (int i = 1; i + 1 < argc; ++i) {
        if (strcmp(argv[i], "--scale") == 0) {
            int64_t v = parse_pos_int(argv[i + 1]);
            return (v > 0) ? v : 1;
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
    int64_t total_payloads = (int64_t)BASE_PAYLOADS * scale;

    int64_t enc_tbl[64];
    int64_t dec_tbl[256];
    build_enc_table(enc_tbl);
    build_dec_table(dec_tbl);

    BenchSummary sum;
    memset(&sum, 0, sizeof(sum));
    sum.h = fnv_init();

    for (int64_t i = 0; i < total_payloads; ++i) {
        run_payload(i, enc_tbl, dec_tbl, &sum);
    }

    U64 hf = sum.h;
    hf = fnv_i64(hf, total_payloads);
    hf = fnv_i64(hf, sum.total_raw);
    hf = fnv_i64(hf, sum.total_enc);
    hf = fnv_i64(hf, sum.total_lines);
    hf = fnv_i64(hf, sum.total_pads);
    hf = fnv_i64(hf, sum.neg_passed);

    int64_t expected_neg = total_payloads - 3;
    int64_t ok = (sum.verify_err == 0 && sum.neg_passed == expected_neg && sum.total_raw > 0) ? 1 : 0;

    printf(
        "coreutils_base64_rfc4648 scale=%" PRId64 " payloads=%" PRId64
        " raw_bytes=%" PRId64 " enc_bytes=%" PRId64 " lines=%" PRId64
        " pad_chars=%" PRId64 " neg_passed=%" PRId64 " ok=%" PRId64
        " checksum=%08" PRIx32 "%08" PRIx32 "\n",
        scale,
        total_payloads,
        sum.total_raw,
        sum.total_enc,
        sum.total_lines,
        sum.total_pads,
        sum.neg_passed,
        ok,
        (uint32_t)hf.hi,
        (uint32_t)hf.lo
    );

    return ok ? 0 : 1;
}
