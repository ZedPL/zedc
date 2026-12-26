/*
 * POSIX `printf` Format-Specifier Engine (`%d`, `%x`, `%08u`, `%-12s`, `%.6f`,
 * `%%`, and backslash escapes) over 250,000 Synthetic Records (C99).
 *
 * Bit-exact C99 counterpart to `coreutils_printf_spec_fmt.zed`.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BASE_RECORDS = 250000,
    LINE_CAP = 256,
    TMP_CAP = 64,
    N_TEMPLATES = 6,
    N_STRINGS = 32,
    M31 = 2147483647,
    LCG_MUL = 1103515245,
    LCG_INC = 12345,
    SEED_INIT = 135792468
};

static const uint64_t M32 = 4294967295ULL;
static const uint64_t FNV_INIT_HI = 3421674724ULL;
static const uint64_t FNV_INIT_LO = 2216829733ULL;

typedef struct {
    uint64_t hi;
    uint64_t lo;
} U64;

typedef struct {
    int64_t records;
    int64_t out_bytes;
    int64_t spec_d;
    int64_t spec_u;
    int64_t spec_x;
    int64_t spec_s;
    int64_t spec_f;
    int64_t spec_pct;
    int64_t esc_count;
    int64_t trunc_err;
    U64 h;
} BenchSummary;

typedef struct {
    int64_t d_val;
    int64_t u_val;
    int64_t x_val;
    int64_t x2_val;
    int64_t s_idx;
    double f_val;
} RecordArgs;

static const char *const TEMPLATES[N_TEMPLATES] = {
    "REC\\t%08u\\t%-12s\\td=%d\\tx=%x\\tf=%.6f\\t(100%%)\\n",
    "[%08u] %-12.8s | d=%+09d | x=%#010x | X=%08X | f=%+12.6f%%\\r\\n",
    "\\043id\\x3d%-10u\\tname\\x3d\\\"%-12s\\\"\\tdelta\\x3d% d\\thex\\x3d%08x\\tval\\x3d%.4f\\t%%\\n",
    "log\\\\rec\\t'%12.10s'\\tu=%08u\\td=%.7d\\tx=%#.6x\\tf=%013.6f%%\\n",
    "TM:%08u:%-12s:%d:%x:%.6f:%%ok%%\\n",
    "%-12s | u=%08u | d=%10d | x=0x%08x | f=%11.6f | rate=99.5%%\\t\\\\end\\n"
};

static const char *const STR_POOL[N_STRINGS] = {
    "",
    "ok",
    "err",
    "warn",
    "info",
    "sync",
    "flush",
    "retry",
    "alpha",
    "beta",
    "gamma",
    "delta",
    "posix",
    "printf",
    "spec_fmt",
    "coreutils",
    "timeout",
    "checksum",
    "fnv1a_64",
    "payload",
    "stream_in",
    "stream_out",
    "worker_01",
    "worker_02",
    "node_west",
    "node_east",
    "cache_hit",
    "cache_miss",
    "zero_leak",
    "bit_exact",
    "posix_printf_eng",
    "zed_pure_bench"
};

static int64_t lcg_next(int64_t s) {
    return ((s & M31) * (int64_t)LCG_MUL + (int64_t)LCG_INC) & M31;
}

static U64 fnv_init(void) {
    U64 h;
    h.hi = FNV_INIT_HI;
    h.lo = FNV_INIT_LO;
    return h;
}

static U64 fnv_byte(U64 h, int64_t byte) {
    uint64_t b = (uint64_t)(byte & 255);
    uint64_t x = h.lo ^ b;
    uint64_t prod = x * 435ULL;
    uint64_t nh = (h.hi * 435ULL + (prod >> 32) + (x & 16777215ULL) * 256ULL) & M32;
    h.hi = nh;
    h.lo = prod & M32;
    return h;
}

static U64 fnv_buf(U64 h, const int64_t *buf, int64_t len) {
    for (int64_t i = 0; i < len; ++i) {
        h = fnv_byte(h, buf[i]);
    }
    return h;
}

static U64 fnv_i64(U64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; ++k) {
        h = fnv_byte(h, (int64_t)((uv >> (k * 8)) & 255ULL));
    }
    return h;
}

static int64_t hex_digit(int64_t d, int64_t upper) {
    if (d < 10) {
        return 48 + d;
    }
    return (upper ? 55 : 87) + d;
}

static int64_t hex_val(int64_t ch) {
    if (ch >= 48 && ch <= 57) {
        return ch - 48;
    }
    if (ch >= 97 && ch <= 102) {
        return ch - 87;
    }
    if (ch >= 65 && ch <= 70) {
        return ch - 55;
    }
    return -1;
}

static int64_t pow10_i(int64_t p) {
    int64_t v = 1;
    for (int64_t i = 0; i < p; ++i) {
        v *= 10;
    }
    return v;
}

static double pow10_f(int64_t p) {
    double v = 1.0;
    for (int64_t i = 0; i < p; ++i) {
        v *= 10.0;
    }
    return v;
}

static int64_t emit_byte(int64_t *out, int64_t pos, int64_t ch, int64_t *trunc_err) {
    if (pos < LINE_CAP) {
        out[pos] = ch & 255;
        return pos + 1;
    }
    *trunc_err += 1;
    return pos;
}

static int64_t emit_repeat(int64_t *out, int64_t pos, int64_t ch, int64_t count, int64_t *trunc_err) {
    for (int64_t i = 0; i < count; ++i) {
        pos = emit_byte(out, pos, ch, trunc_err);
    }
    return pos;
}

static int64_t write_u_digits_rev(int64_t *tmp, int64_t val, int64_t base, int64_t upper) {
    if (val == 0) {
        tmp[0] = 48;
        return 1;
    }
    int64_t n = 0;
    int64_t cur = val;
    while (cur > 0 && n < TMP_CAP) {
        int64_t d = cur % base;
        tmp[n] = hex_digit(d, upper);
        cur /= base;
        n += 1;
    }
    return n;
}

static int64_t fmt_signed_dec(
    int64_t *out,
    int64_t pos,
    int64_t *tmp,
    int64_t val,
    int64_t left,
    int64_t plus,
    int64_t space,
    int64_t zero_pad,
    int64_t width,
    int64_t prec,
    int64_t *trunc_err
) {
    int64_t neg = val < 0 ? 1 : 0;
    int64_t mag = neg ? -val : val;
    int64_t sign_ch = neg ? 45 : (plus ? 43 : (space ? 32 : 0));
    int64_t sign_len = sign_ch != 0 ? 1 : 0;

    int64_t ndig = (prec == 0 && mag == 0) ? 0 : write_u_digits_rev(tmp, mag, 10, 0);
    int64_t prec_zeros = (prec > ndig) ? (prec - ndig) : 0;
    int64_t body_len = sign_len + prec_zeros + ndig;
    int64_t pad = (width > body_len) ? (width - body_len) : 0;
    int64_t use_zero = (zero_pad && !left && prec < 0) ? 1 : 0;

    if (!left && !use_zero) {
        pos = emit_repeat(out, pos, 32, pad, trunc_err);
    }
    if (sign_len) {
        pos = emit_byte(out, pos, sign_ch, trunc_err);
    }
    if (use_zero) {
        pos = emit_repeat(out, pos, 48, pad, trunc_err);
    }
    if (prec_zeros > 0) {
        pos = emit_repeat(out, pos, 48, prec_zeros, trunc_err);
    }
    for (int64_t i = ndig - 1; i >= 0; --i) {
        pos = emit_byte(out, pos, tmp[i], trunc_err);
    }
    if (left) {
        pos = emit_repeat(out, pos, 32, pad, trunc_err);
    }
    return pos;
}

static int64_t fmt_unsigned(
    int64_t *out,
    int64_t pos,
    int64_t *tmp,
    int64_t val,
    int64_t base,
    int64_t upper,
    int64_t alt,
    int64_t left,
    int64_t zero_pad,
    int64_t width,
    int64_t prec,
    int64_t *trunc_err
) {
    int64_t ndig = (prec == 0 && val == 0) ? 0 : write_u_digits_rev(tmp, val, base, upper);
    int64_t prec_zeros = (prec > ndig) ? (prec - ndig) : 0;
    int64_t has_prefix = (alt && base == 16 && val != 0) ? 1 : 0;
    int64_t pref_len = has_prefix ? 2 : 0;
    int64_t body_len = pref_len + prec_zeros + ndig;
    int64_t pad = (width > body_len) ? (width - body_len) : 0;
    int64_t use_zero = (zero_pad && !left && prec < 0) ? 1 : 0;

    if (!left && !use_zero) {
        pos = emit_repeat(out, pos, 32, pad, trunc_err);
    }
    if (has_prefix) {
        pos = emit_byte(out, pos, 48, trunc_err);
        pos = emit_byte(out, pos, upper ? 88 : 120, trunc_err);
    }
    if (use_zero) {
        pos = emit_repeat(out, pos, 48, pad, trunc_err);
    }
    if (prec_zeros > 0) {
        pos = emit_repeat(out, pos, 48, prec_zeros, trunc_err);
    }
    for (int64_t i = ndig - 1; i >= 0; --i) {
        pos = emit_byte(out, pos, tmp[i], trunc_err);
    }
    if (left) {
        pos = emit_repeat(out, pos, 32, pad, trunc_err);
    }
    return pos;
}

static int64_t fmt_string(
    int64_t *out,
    int64_t pos,
    const int64_t *pool,
    int64_t off,
    int64_t slen,
    int64_t left,
    int64_t width,
    int64_t prec,
    int64_t *trunc_err
) {
    int64_t n = (prec >= 0 && prec < slen) ? prec : slen;
    int64_t pad = (width > n) ? (width - n) : 0;
    if (!left) {
        pos = emit_repeat(out, pos, 32, pad, trunc_err);
    }
    for (int64_t i = 0; i < n; ++i) {
        pos = emit_byte(out, pos, pool[off + i], trunc_err);
    }
    if (left) {
        pos = emit_repeat(out, pos, 32, pad, trunc_err);
    }
    return pos;
}

static int64_t fmt_fixed_f64(
    int64_t *out,
    int64_t pos,
    int64_t *tmp,
    double val,
    int64_t left,
    int64_t plus,
    int64_t space,
    int64_t zero_pad,
    int64_t width,
    int64_t prec_in,
    int64_t *trunc_err
) {
    int64_t prec = prec_in < 0 ? 6 : (prec_in > 9 ? 9 : prec_in);
    int64_t neg = val < 0.0 ? 1 : 0;
    double ax = neg ? (0.0 - val) : val;
    int64_t sign_ch = neg ? 45 : (plus ? 43 : (space ? 32 : 0));
    int64_t sign_len = sign_ch != 0 ? 1 : 0;

    int64_t p10_i = pow10_i(prec);
    double p10_f = pow10_f(prec);
    int64_t scaled = (int64_t)(ax * p10_f + 0.5);
    int64_t ipart = scaled / p10_i;
    int64_t fpart = scaled % p10_i;

    int64_t idig = write_u_digits_rev(tmp, ipart, 10, 0);
    int64_t dot_len = prec > 0 ? 1 : 0;
    int64_t body_len = sign_len + idig + dot_len + prec;
    int64_t pad = (width > body_len) ? (width - body_len) : 0;
    int64_t use_zero = (zero_pad && !left) ? 1 : 0;

    if (!left && !use_zero) {
        pos = emit_repeat(out, pos, 32, pad, trunc_err);
    }
    if (sign_len) {
        pos = emit_byte(out, pos, sign_ch, trunc_err);
    }
    if (use_zero) {
        pos = emit_repeat(out, pos, 48, pad, trunc_err);
    }
    for (int64_t i = idig - 1; i >= 0; --i) {
        pos = emit_byte(out, pos, tmp[i], trunc_err);
    }
    if (prec > 0) {
        pos = emit_byte(out, pos, 46, trunc_err);
        int64_t fcur = fpart;
        for (int64_t k = 0; k < prec; ++k) {
            tmp[k] = 48 + (fcur % 10);
            fcur /= 10;
        }
        for (int64_t k = prec - 1; k >= 0; --k) {
            pos = emit_byte(out, pos, tmp[k], trunc_err);
        }
    }
    if (left) {
        pos = emit_repeat(out, pos, 32, pad, trunc_err);
    }
    return pos;
}

static int64_t format_record(
    const int64_t *tpl_pool,
    int64_t tpl_off,
    int64_t tpl_len,
    const int64_t *str_pool,
    const int64_t *str_off,
    const int64_t *str_len,
    const RecordArgs *args,
    int64_t *out,
    int64_t *tmp,
    BenchSummary *sum
) {
    int64_t pos = 0;
    int64_t i = 0;

    while (i < tpl_len) {
        int64_t ch = tpl_pool[tpl_off + i];
        if (ch == 92 && i + 1 < tpl_len) {
            int64_t nx = tpl_pool[tpl_off + i + 1];
            i += 2;
            sum->esc_count += 1;
            if (nx == 110) {
                pos = emit_byte(out, pos, 10, &sum->trunc_err);
            } else if (nx == 116) {
                pos = emit_byte(out, pos, 9, &sum->trunc_err);
            } else if (nx == 114) {
                pos = emit_byte(out, pos, 13, &sum->trunc_err);
            } else if (nx == 92) {
                pos = emit_byte(out, pos, 92, &sum->trunc_err);
            } else if (nx == 34) {
                pos = emit_byte(out, pos, 34, &sum->trunc_err);
            } else if (nx == 39) {
                pos = emit_byte(out, pos, 39, &sum->trunc_err);
            } else if (nx == 97) {
                pos = emit_byte(out, pos, 7, &sum->trunc_err);
            } else if (nx == 98) {
                pos = emit_byte(out, pos, 8, &sum->trunc_err);
            } else if (nx == 102) {
                pos = emit_byte(out, pos, 12, &sum->trunc_err);
            } else if (nx == 118) {
                pos = emit_byte(out, pos, 11, &sum->trunc_err);
            } else if (nx >= 48 && nx <= 55) {
                int64_t ov = nx - 48;
                int64_t oc = 1;
                while (oc < 3 && i < tpl_len) {
                    int64_t c2 = tpl_pool[tpl_off + i];
                    if (c2 >= 48 && c2 <= 55) {
                        ov = ov * 8 + (c2 - 48);
                        i += 1;
                        oc += 1;
                    } else {
                        break;
                    }
                }
                pos = emit_byte(out, pos, ov & 255, &sum->trunc_err);
            } else if (nx == 120) {
                int64_t hv = 0;
                int64_t hc = 0;
                while (hc < 2 && i < tpl_len) {
                    int64_t d = hex_val(tpl_pool[tpl_off + i]);
                    if (d >= 0) {
                        hv = hv * 16 + d;
                        i += 1;
                        hc += 1;
                    } else {
                        break;
                    }
                }
                pos = emit_byte(out, pos, hv & 255, &sum->trunc_err);
            } else {
                pos = emit_byte(out, pos, nx, &sum->trunc_err);
            }
        } else if (ch == 37 && i + 1 < tpl_len) {
            i += 1;
            int64_t left = 0;
            int64_t plus = 0;
            int64_t space = 0;
            int64_t zero_pad = 0;
            int64_t alt = 0;
            while (i < tpl_len) {
                int64_t fc = tpl_pool[tpl_off + i];
                if (fc == 45) {
                    left = 1;
                    i += 1;
                } else if (fc == 43) {
                    plus = 1;
                    i += 1;
                } else if (fc == 32) {
                    space = 1;
                    i += 1;
                } else if (fc == 48) {
                    zero_pad = 1;
                    i += 1;
                } else if (fc == 35) {
                    alt = 1;
                    i += 1;
                } else {
                    break;
                }
            }
            int64_t width = 0;
            while (i < tpl_len) {
                int64_t wc = tpl_pool[tpl_off + i];
                if (wc >= 48 && wc <= 57) {
                    width = width * 10 + (wc - 48);
                    i += 1;
                } else {
                    break;
                }
            }
            int64_t prec = -1;
            if (i < tpl_len && tpl_pool[tpl_off + i] == 46) {
                i += 1;
                prec = 0;
                while (i < tpl_len) {
                    int64_t pc = tpl_pool[tpl_off + i];
                    if (pc >= 48 && pc <= 57) {
                        prec = prec * 10 + (pc - 48);
                        i += 1;
                    } else {
                        break;
                    }
                }
            }
            if (i < tpl_len) {
                int64_t conv = tpl_pool[tpl_off + i];
                i += 1;
                if (conv == 37) {
                    sum->spec_pct += 1;
                    pos = emit_byte(out, pos, 37, &sum->trunc_err);
                } else if (conv == 100 || conv == 105) {
                    sum->spec_d += 1;
                    pos = fmt_signed_dec(
                        out, pos, tmp, args->d_val, left, plus, space, zero_pad, width, prec, &sum->trunc_err
                    );
                } else if (conv == 117) {
                    sum->spec_u += 1;
                    pos = fmt_unsigned(
                        out, pos, tmp, args->u_val, 10, 0, 0, left, zero_pad, width, prec, &sum->trunc_err
                    );
                } else if (conv == 120) {
                    sum->spec_x += 1;
                    pos = fmt_unsigned(
                        out, pos, tmp, args->x_val, 16, 0, alt, left, zero_pad, width, prec, &sum->trunc_err
                    );
                } else if (conv == 88) {
                    sum->spec_x += 1;
                    pos = fmt_unsigned(
                        out, pos, tmp, args->x2_val, 16, 1, alt, left, zero_pad, width, prec, &sum->trunc_err
                    );
                } else if (conv == 115) {
                    sum->spec_s += 1;
                    pos = fmt_string(
                        out,
                        pos,
                        str_pool,
                        str_off[args->s_idx],
                        str_len[args->s_idx],
                        left,
                        width,
                        prec,
                        &sum->trunc_err
                    );
                } else if (conv == 102) {
                    sum->spec_f += 1;
                    pos = fmt_fixed_f64(
                        out, pos, tmp, args->f_val, left, plus, space, zero_pad, width, prec, &sum->trunc_err
                    );
                } else {
                    pos = emit_byte(out, pos, conv, &sum->trunc_err);
                }
            }
        } else {
            pos = emit_byte(out, pos, ch, &sum->trunc_err);
            i += 1;
        }
    }

    return pos;
}

static int64_t parse_pos_int(const char *s) {
    if (!s || s[0] == '\0') {
        return 0;
    }
    int64_t a = 0;
    for (size_t i = 0; s[i] != '\0'; ++i) {
        int64_t b = (int64_t)(unsigned char)s[i] - 48;
        if (b < 0 || b > 9 || a > 1000000) {
            return 0;
        }
        a = a * 10 + b;
    }
    return (a > 0 && a <= 1000000) ? a : 0;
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
    int64_t total_records = (int64_t)BASE_RECORDS * scale;

    int64_t tpl_off[N_TEMPLATES];
    int64_t tpl_len[N_TEMPLATES];
    int64_t tpl_total = 0;
    for (int64_t t = 0; t < N_TEMPLATES; ++t) {
        tpl_off[t] = tpl_total;
        tpl_len[t] = (int64_t)strlen(TEMPLATES[t]);
        tpl_total += tpl_len[t];
    }
    int64_t *tpl_pool = (int64_t *)calloc((size_t)tpl_total, sizeof(int64_t));
    if (!tpl_pool) {
        return 1;
    }
    for (int64_t t = 0; t < N_TEMPLATES; ++t) {
        for (int64_t j = 0; j < tpl_len[t]; ++j) {
            tpl_pool[tpl_off[t] + j] = (int64_t)(unsigned char)TEMPLATES[t][j];
        }
    }

    int64_t str_off[N_STRINGS];
    int64_t str_len[N_STRINGS];
    int64_t str_total = 0;
    for (int64_t k = 0; k < N_STRINGS; ++k) {
        str_off[k] = str_total;
        str_len[k] = (int64_t)strlen(STR_POOL[k]);
        str_total += str_len[k];
    }
    int64_t *str_pool = (int64_t *)calloc((size_t)str_total, sizeof(int64_t));
    if (!str_pool) {
        free(tpl_pool);
        return 1;
    }
    for (int64_t k = 0; k < N_STRINGS; ++k) {
        for (int64_t j = 0; j < str_len[k]; ++j) {
            str_pool[str_off[k] + j] = (int64_t)(unsigned char)STR_POOL[k][j];
        }
    }

    BenchSummary sum;
    memset(&sum, 0, sizeof(sum));
    sum.h = fnv_init();

    int64_t out_buf[LINE_CAP];
    int64_t tmp_buf[TMP_CAP];
    memset(out_buf, 0, sizeof(out_buf));
    memset(tmp_buf, 0, sizeof(tmp_buf));

    int64_t seed = lcg_next(SEED_INIT);

    for (int64_t rec = 0; rec < total_records; ++rec) {
        int64_t s1 = lcg_next(seed);
        int64_t s2 = lcg_next(s1);
        int64_t s3 = lcg_next(s2);
        int64_t s4 = lcg_next(s3);
        seed = s4;

        int64_t tpl_id = (rec + (s1 >> 16)) % N_TEMPLATES;
        int64_t d_raw = ((s1 >> 4) % 10000001) - 5000000;
        int64_t d_val = (rec % 97 == 0) ? ((rec % 3 == 0) ? 0 : ((rec % 3 == 1) ? -1 : -2147483647)) : d_raw;
        int64_t u_val = (rec % 113 == 0)
                            ? 0
                            : (((s2 >> 15) & 65535) * 65536 + ((s3 >> 15) & 65535));
        int64_t x_val = (rec % 127 == 0)
                            ? 0
                            : (((s3 >> 14) & 65535) * 65536 + ((s4 >> 14) & 65535));
        int64_t x2_val = ((s4 >> 13) & 65535) * 65536 + ((s1 >> 13) & 65535);
        int64_t s_idx = (s2 >> 10) & 31;
        int64_t f_raw = ((s4 >> 3) % 20000001) - 10000000;
        double f_val = (double)f_raw * 0.001 + (double)((s3 >> 8) & 1023) * 0.00000025;

        RecordArgs args;
        args.d_val = d_val;
        args.u_val = u_val;
        args.x_val = x_val;
        args.x2_val = x2_val;
        args.s_idx = s_idx;
        args.f_val = f_val;

        int64_t n_written = format_record(
            tpl_pool,
            tpl_off[tpl_id],
            tpl_len[tpl_id],
            str_pool,
            str_off,
            str_len,
            &args,
            out_buf,
            tmp_buf,
            &sum
        );

        sum.records += 1;
        sum.out_bytes += n_written;
        sum.h = fnv_buf(sum.h, out_buf, n_written);
    }

    U64 hf = sum.h;
    hf = fnv_i64(hf, sum.records);
    hf = fnv_i64(hf, sum.out_bytes);
    hf = fnv_i64(hf, sum.spec_d);
    hf = fnv_i64(hf, sum.spec_u);
    hf = fnv_i64(hf, sum.spec_x);
    hf = fnv_i64(hf, sum.spec_s);
    hf = fnv_i64(hf, sum.spec_f);
    hf = fnv_i64(hf, sum.spec_pct);
    hf = fnv_i64(hf, sum.esc_count);

    int64_t ok = (sum.trunc_err == 0 && sum.records == total_records &&
                  sum.out_bytes > 0 && sum.spec_d > 0 && sum.spec_u > 0 &&
                  sum.spec_x > 0 && sum.spec_s > 0 && sum.spec_f > 0 &&
                  sum.spec_pct > 0 && sum.esc_count > 0)
                     ? 1
                     : 0;

    printf(
        "coreutils_printf_spec_fmt scale=%" PRId64 " records=%" PRId64
        " out_bytes=%" PRId64 " spec_d=%" PRId64 " spec_u=%" PRId64
        " spec_x=%" PRId64 " spec_s=%" PRId64 " spec_f=%" PRId64
        " spec_pct=%" PRId64 " esc=%" PRId64 " ok=%" PRId64
        " checksum=%08" PRIx32 "%08" PRIx32 "\n",
        scale,
        sum.records,
        sum.out_bytes,
        sum.spec_d,
        sum.spec_u,
        sum.spec_x,
        sum.spec_s,
        sum.spec_f,
        sum.spec_pct,
        sum.esc_count,
        ok,
        (uint32_t)hf.hi,
        (uint32_t)hf.lo
    );

    free(str_pool);
    free(tpl_pool);
    return ok ? 0 : 1;
}
