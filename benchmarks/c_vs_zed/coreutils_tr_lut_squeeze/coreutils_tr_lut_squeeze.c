/*
 * Coreutils `tr` 256-Entry LUT Byte Translation, Complement Deletion, and Repeat
 * Squeezing (`tr`, `tr -s`, `tr -d`, `tr -cd`, `tr -ds`, `tr -cds`) Benchmark (C99).
 *
 * Bit-exact C99 counterpart to `coreutils_tr_lut_squeeze.zed`.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BASE_ROUNDS = 12,
    BUF_LEN = 32768,
    LUT_LEN = 256,
    M31 = 2147483647,
    LCG_MUL = 1103515245,
    LCG_INC = 12345,
    SEED_BASE = 246813579,
    SEED_STRIDE = 196613
};

static const uint64_t M32 = 4294967295ULL;
static const uint64_t FNV_INIT_HI = 3421674724ULL;
static const uint64_t FNV_INIT_LO = 2216829733ULL;

typedef struct {
    uint64_t hi;
    uint64_t lo;
} U64;

typedef struct {
    int64_t out_len;
    int64_t metric_a;
    int64_t metric_b;
} PassResult;

typedef struct {
    int64_t bytes_in;
    int64_t bytes_out;
    int64_t translated;
    int64_t deleted;
    int64_t squeezed;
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

static U64 fnv_byte(U64 h, int64_t byte_val) {
    uint64_t byte = (uint64_t)(byte_val & 255);
    uint64_t x = h.lo ^ byte;
    uint64_t prod = x * 435ULL;
    uint64_t nh = (h.hi * 435ULL + (prod >> 32) + (x & 16777215ULL) * 256ULL) & M32;
    h.hi = nh;
    h.lo = prod & M32;
    return h;
}

static U64 fnv_i64(U64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; ++k) {
        h = fnv_byte(h, (int64_t)((uv >> (k * 8)) & 255ULL));
    }
    return h;
}

static U64 fnv_buf(U64 h, const int64_t *buf, int64_t len) {
    for (int64_t i = 0; i < len; ++i) {
        h = fnv_byte(h, buf[i]);
    }
    return fnv_i64(h, len);
}

static int64_t gen_byte(int64_t s, int64_t prev, int64_t idx) {
    int64_t pick = (s >> 8) & 15;
    int64_t payload = s >> 12;
    if (idx > 0 && pick < 5) {
        return prev;
    }
    if (pick < 9) {
        return 97 + (payload % 26);
    }
    if (pick < 11) {
        return 65 + (payload % 26);
    }
    if (pick == 11) {
        int64_t ws = payload & 3;
        if (ws == 2) {
            return 9;
        }
        if (ws == 3) {
            return 10;
        }
        return 32;
    }
    if (pick == 12) {
        return 48 + (payload % 10);
    }
    if (pick == 13) {
        return 33 + (payload % 15);
    }
    if (pick == 14) {
        return payload & 31;
    }
    return 128 + (payload & 127);
}

static void fill_input_buf(int64_t *buf, int64_t len, int64_t round_id) {
    int64_t s = lcg_next((SEED_BASE + round_id * SEED_STRIDE) & M31);
    int64_t prev = 32;
    for (int64_t i = 0; i < len; ++i) {
        s = lcg_next(s);
        int64_t b = gen_byte(s, prev, i);
        buf[i] = b;
        prev = b;
    }
}

static void build_xlate_lut(int64_t *lut, int64_t variant) {
    for (int64_t b = 0; b < LUT_LEN; ++b) {
        int64_t out = b;
        if (variant == 0) {
            if (b >= 65 && b <= 90) {
                out = b + 32;
            } else if (b == 9 || b == 13) {
                out = 32;
            } else if (b == 45) {
                out = 95;
            }
        } else if (variant == 1) {
            if (b >= 65 && b <= 90) {
                out = 65 + ((b - 65 + 13) % 26);
            } else if (b >= 97 && b <= 122) {
                out = 97 + ((b - 97 + 13) % 26);
            } else if (b >= 48 && b <= 57) {
                out = 48 + ((b - 48 + 5) % 10);
            }
        } else {
            if (b >= 97 && b <= 122) {
                out = b - 32;
            } else if (b < 32 && b != 10) {
                out = 32;
            } else if (b >= 128) {
                out = 63;
            }
        }
        lut[b] = out;
    }
}

static void build_squeeze_lut(int64_t *lut, int64_t variant) {
    for (int64_t b = 0; b < LUT_LEN; ++b) {
        int64_t flag = 0;
        if (variant == 0) {
            if (b == 9 || b == 10 || b == 13 || b == 32 || b == 45 || b == 46 || b == 95) {
                flag = 1;
            }
        } else if (variant == 1) {
            if (b == 32 || b == 97 || b == 101 || b == 105 || b == 111 || b == 117 ||
                (b >= 48 && b <= 57)) {
                flag = 1;
            }
        } else {
            if (b == 10 || b == 32 || b == 63 || (b >= 65 && b <= 90)) {
                flag = 1;
            }
        }
        lut[b] = flag;
    }
}

static void build_delete_lut(int64_t *lut, int64_t variant, int64_t complement) {
    for (int64_t b = 0; b < LUT_LEN; ++b) {
        int64_t in_set = 0;
        if (variant == 0) {
            if ((b < 32 && b != 10) || b >= 128) {
                in_set = 1;
            }
        } else if (variant == 1) {
            if ((b >= 48 && b <= 57) || (b >= 33 && b <= 47)) {
                in_set = 1;
            }
        } else {
            if (b == 10 || (b >= 48 && b <= 57) || (b >= 65 && b <= 90) || (b >= 97 && b <= 122)) {
                in_set = 1;
            }
        }
        lut[b] = complement ? (1 - in_set) : in_set;
    }
}

static PassResult tr_translate(
    const int64_t *in_buf,
    int64_t *out_buf,
    int64_t len,
    const int64_t *xlate
) {
    int64_t changed = 0;
    for (int64_t i = 0; i < len; ++i) {
        int64_t b = in_buf[i];
        int64_t nb = xlate[b];
        out_buf[i] = nb;
        if (nb != b) {
            changed += 1;
        }
    }
    PassResult r = {len, changed, 0};
    return r;
}

static PassResult tr_squeeze(
    const int64_t *in_buf,
    int64_t *out_buf,
    int64_t len,
    const int64_t *sqz_lut
) {
    int64_t prev = -1;
    int64_t w = 0;
    int64_t squeezed = 0;
    for (int64_t i = 0; i < len; ++i) {
        int64_t b = in_buf[i];
        if (b == prev && sqz_lut[b] != 0) {
            squeezed += 1;
        } else {
            out_buf[w] = b;
            w += 1;
            prev = b;
        }
    }
    PassResult r = {w, squeezed, 0};
    return r;
}

static PassResult tr_translate_squeeze(
    const int64_t *in_buf,
    int64_t *out_buf,
    int64_t len,
    const int64_t *xlate,
    const int64_t *sqz_lut
) {
    int64_t prev = -1;
    int64_t w = 0;
    int64_t changed = 0;
    int64_t squeezed = 0;
    for (int64_t i = 0; i < len; ++i) {
        int64_t orig = in_buf[i];
        int64_t b = xlate[orig];
        if (b != orig) {
            changed += 1;
        }
        if (b == prev && sqz_lut[b] != 0) {
            squeezed += 1;
        } else {
            out_buf[w] = b;
            w += 1;
            prev = b;
        }
    }
    PassResult r = {w, changed, squeezed};
    return r;
}

static PassResult tr_delete(
    const int64_t *in_buf,
    int64_t *out_buf,
    int64_t len,
    const int64_t *del_lut
) {
    int64_t w = 0;
    int64_t deleted = 0;
    for (int64_t i = 0; i < len; ++i) {
        int64_t b = in_buf[i];
        if (del_lut[b] != 0) {
            deleted += 1;
        } else {
            out_buf[w] = b;
            w += 1;
        }
    }
    PassResult r = {w, deleted, 0};
    return r;
}

static PassResult tr_delete_squeeze(
    const int64_t *in_buf,
    int64_t *out_buf,
    int64_t len,
    const int64_t *del_lut,
    const int64_t *sqz_lut
) {
    int64_t prev = -1;
    int64_t w = 0;
    int64_t deleted = 0;
    int64_t squeezed = 0;
    for (int64_t i = 0; i < len; ++i) {
        int64_t b = in_buf[i];
        if (del_lut[b] != 0) {
            deleted += 1;
        } else if (b == prev && sqz_lut[b] != 0) {
            squeezed += 1;
        } else {
            out_buf[w] = b;
            w += 1;
            prev = b;
        }
    }
    PassResult r = {w, deleted, squeezed};
    return r;
}

static int64_t verify_squeeze(const int64_t *buf, int64_t len, const int64_t *sqz_lut) {
    int64_t errs = 0;
    for (int64_t i = 1; i < len; ++i) {
        int64_t b = buf[i];
        if (b == buf[i - 1] && sqz_lut[b] != 0) {
            errs += 1;
        }
    }
    return errs;
}

static int64_t verify_delete(const int64_t *buf, int64_t len, const int64_t *del_lut) {
    int64_t errs = 0;
    for (int64_t i = 0; i < len; ++i) {
        if (del_lut[buf[i]] != 0) {
            errs += 1;
        }
    }
    return errs;
}

static void run_round(
    int64_t round_id,
    int64_t *in_buf,
    int64_t *out_buf,
    int64_t *xlate,
    int64_t *sqz_lut,
    int64_t *del_lut,
    int64_t *cdel_lut,
    BenchSummary *sum
) {
    int64_t variant = round_id % 3;
    fill_input_buf(in_buf, BUF_LEN, round_id);
    build_xlate_lut(xlate, variant);
    build_squeeze_lut(sqz_lut, variant);
    build_delete_lut(del_lut, variant, 0);
    build_delete_lut(cdel_lut, variant, 1);

    PassResult r0 = tr_translate(in_buf, out_buf, BUF_LEN, xlate);
    sum->h = fnv_buf(sum->h, out_buf, r0.out_len);
    sum->bytes_in += BUF_LEN;
    sum->bytes_out += r0.out_len;
    sum->translated += r0.metric_a;
    if (r0.out_len != BUF_LEN) {
        sum->verify_err += 1;
    }

    PassResult r1 = tr_squeeze(in_buf, out_buf, BUF_LEN, sqz_lut);
    sum->h = fnv_buf(sum->h, out_buf, r1.out_len);
    sum->bytes_in += BUF_LEN;
    sum->bytes_out += r1.out_len;
    sum->squeezed += r1.metric_a;
    sum->verify_err += verify_squeeze(out_buf, r1.out_len, sqz_lut);
    if (r1.out_len + r1.metric_a != BUF_LEN) {
        sum->verify_err += 1;
    }

    PassResult r2 = tr_translate_squeeze(in_buf, out_buf, BUF_LEN, xlate, sqz_lut);
    sum->h = fnv_buf(sum->h, out_buf, r2.out_len);
    sum->bytes_in += BUF_LEN;
    sum->bytes_out += r2.out_len;
    sum->translated += r2.metric_a;
    sum->squeezed += r2.metric_b;
    sum->verify_err += verify_squeeze(out_buf, r2.out_len, sqz_lut);
    if (r2.out_len + r2.metric_b != BUF_LEN) {
        sum->verify_err += 1;
    }

    PassResult r3 = tr_delete(in_buf, out_buf, BUF_LEN, del_lut);
    sum->h = fnv_buf(sum->h, out_buf, r3.out_len);
    sum->bytes_in += BUF_LEN;
    sum->bytes_out += r3.out_len;
    sum->deleted += r3.metric_a;
    sum->verify_err += verify_delete(out_buf, r3.out_len, del_lut);
    if (r3.out_len + r3.metric_a != BUF_LEN) {
        sum->verify_err += 1;
    }

    PassResult r4 = tr_delete(in_buf, out_buf, BUF_LEN, cdel_lut);
    sum->h = fnv_buf(sum->h, out_buf, r4.out_len);
    sum->bytes_in += BUF_LEN;
    sum->bytes_out += r4.out_len;
    sum->deleted += r4.metric_a;
    sum->verify_err += verify_delete(out_buf, r4.out_len, cdel_lut);
    if (r4.out_len + r4.metric_a != BUF_LEN) {
        sum->verify_err += 1;
    }

    const int64_t *ds_lut = (round_id & 1) ? cdel_lut : del_lut;
    PassResult r5 = tr_delete_squeeze(in_buf, out_buf, BUF_LEN, ds_lut, sqz_lut);
    sum->h = fnv_buf(sum->h, out_buf, r5.out_len);
    sum->bytes_in += BUF_LEN;
    sum->bytes_out += r5.out_len;
    sum->deleted += r5.metric_a;
    sum->squeezed += r5.metric_b;
    sum->verify_err += verify_delete(out_buf, r5.out_len, ds_lut);
    sum->verify_err += verify_squeeze(out_buf, r5.out_len, sqz_lut);
    if (r5.out_len + r5.metric_a + r5.metric_b != BUF_LEN) {
        sum->verify_err += 1;
    }
}

static int64_t parse_pos_int(const char *s) {
    if (!s || !s[0]) {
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
    int64_t total_rounds = (int64_t)BASE_ROUNDS * scale;

    int64_t *in_buf = (int64_t *)calloc((size_t)BUF_LEN, sizeof(int64_t));
    int64_t *out_buf = (int64_t *)calloc((size_t)BUF_LEN, sizeof(int64_t));
    int64_t *xlate = (int64_t *)calloc((size_t)LUT_LEN, sizeof(int64_t));
    int64_t *sqz_lut = (int64_t *)calloc((size_t)LUT_LEN, sizeof(int64_t));
    int64_t *del_lut = (int64_t *)calloc((size_t)LUT_LEN, sizeof(int64_t));
    int64_t *cdel_lut = (int64_t *)calloc((size_t)LUT_LEN, sizeof(int64_t));
    if (!in_buf || !out_buf || !xlate || !sqz_lut || !del_lut || !cdel_lut) {
        free(in_buf);
        free(out_buf);
        free(xlate);
        free(sqz_lut);
        free(del_lut);
        free(cdel_lut);
        return 1;
    }

    BenchSummary sum;
    memset(&sum, 0, sizeof(sum));
    sum.h = fnv_init();

    for (int64_t r = 0; r < total_rounds; ++r) {
        run_round(r, in_buf, out_buf, xlate, sqz_lut, del_lut, cdel_lut, &sum);
    }

    free(in_buf);
    free(out_buf);
    free(xlate);
    free(sqz_lut);
    free(del_lut);
    free(cdel_lut);

    U64 hf = sum.h;
    hf = fnv_i64(hf, total_rounds);
    hf = fnv_i64(hf, sum.bytes_in);
    hf = fnv_i64(hf, sum.bytes_out);
    hf = fnv_i64(hf, sum.translated);
    hf = fnv_i64(hf, sum.deleted);
    hf = fnv_i64(hf, sum.squeezed);

    int64_t ok = (sum.verify_err == 0 && sum.bytes_in == total_rounds * 6 * (int64_t)BUF_LEN &&
                  sum.translated > 0 && sum.deleted > 0 && sum.squeezed > 0)
                     ? 1
                     : 0;

    printf(
        "coreutils_tr_lut_squeeze scale=%" PRId64 " rounds=%" PRId64
        " bytes_in=%" PRId64 " bytes_out=%" PRId64 " translated=%" PRId64
        " deleted=%" PRId64 " squeezed=%" PRId64 " ok=%" PRId64
        " checksum=%08" PRIx32 "%08" PRIx32 "\n",
        scale,
        total_rounds,
        sum.bytes_in,
        sum.bytes_out,
        sum.translated,
        sum.deleted,
        sum.squeezed,
        ok,
        (uint32_t)hf.hi,
        (uint32_t)hf.lo
    );

    return ok ? 0 : 1;
}
