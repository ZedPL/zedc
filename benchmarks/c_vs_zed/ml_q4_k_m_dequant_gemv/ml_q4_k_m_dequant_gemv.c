/* GGUF Q4_K_M Super-Block Dequantization + Fused GEMV Multi-Layer LLM Inference Benchmark (C99 Reference).
 *
 * Workload: Authentic GGUF Q4_K_M mixed-precision 4-layer Llama-style Transformer inference hot loop
 *           (D_MODEL=256, N_Q_HEADS=8, N_KV_HEADS=4, HEAD_DIM=32, D_FF=512, VOCAB=256, QK_K=256):
 *           - Q4_K super-blocks (144 B / 256 weights: FP16 d & dmin, 12-byte 6-bit packed sub-block
 *             scales/mins via exact ggml get_scale_min_k4 layout, 128-byte 4-bit nibbles) for
 *             Wq, Wk, Wo, Wgate, Wup (6,656 blocks).
 *           - Q6_K super-blocks (210 B / 256 weights: 4-bit ql + 2-bit qh + 16 signed int8 sub-block
 *             scales + FP16 d) for sensitive Wv, Wdown, and lm_head projections (2,816 blocks).
 *           - Online deterministic quantization, dequantization RMSE verification, and multi-sequence
 *             autoregressive decode (8 prefill + 24 decode = 32 tokens/seq, 2*scale sequences) with
 *             fused dequant-GEMV, RMSNorm, RoPE, GQA KV-cache attention, and SwiGLU FFN.
 * Parity:   Strict IEEE-754 bit-exact f64 parity with Pure-Zed (STDC FP_CONTRACT OFF, sqrt only).
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    QK_K = 256,
    Q4K_WORDS = 36,
    Q6K_WORDS = 53,
    N_LAYERS = 4,
    D_MODEL = 256,
    N_Q_HEADS = 8,
    N_KV_HEADS = 4,
    GQA_GROUP = N_Q_HEADS / N_KV_HEADS,
    HEAD_DIM = 32,
    HALF_HD = HEAD_DIM / 2,
    KV_DIM = N_KV_HEADS * HEAD_DIM,
    D_FF = 512,
    VOCAB = 256,
    PREFILL_LEN = 8,
    MAX_SEQ = 32,
    SEQS_PER_SCALE = 2,

    /* Q4_K super-block offsets (per-layer stride = 1664, total = 6656 blocks) */
    Q4_WQ_OFF = 0,
    Q4_WK_OFF = 256,
    Q4_WO_OFF = 384,
    Q4_WGATE_OFF = 640,
    Q4_WUP_OFF = 1152,
    Q4_LAYER_STRIDE = 1664,
    Q4_TOTAL_BLOCKS = N_LAYERS * Q4_LAYER_STRIDE,

    /* Q6_K super-block offsets (per-layer stride = 640, lm_head = 2560, total = 2816 blocks) */
    Q6_WV_OFF = 0,
    Q6_WDOWN_OFF = 128,
    Q6_LAYER_STRIDE = 640,
    Q6_LM_OFF = N_LAYERS * Q6_LAYER_STRIDE,
    Q6_TOTAL_BLOCKS = Q6_LM_OFF + VOCAB,

    /* Inference state flat arena offsets (ST_SIZE = 35360) */
    S_X = 0,
    S_XN = 256,
    S_Q = 512,
    S_K = 768,
    S_V = 896,
    S_ATT = 1024,
    S_SCORES = 1280,
    S_GATE = 1312,
    S_UP = 1824,
    S_LOGITS = 2336,
    S_KCACHE = 2592,
    S_VCACHE = 18976,
    KV_LAYER_STRIDE = N_KV_HEADS * MAX_SEQ * HEAD_DIM,
    KV_HEAD_STRIDE = MAX_SEQ * HEAD_DIM,
    ST_SIZE = 35360
};

static const double RMS_EPS = 1.0e-5;
static const double NEG_INF = -1.0e30;
static const double PIO2_HI = 1.57079632673412561417;
static const double PIO2_LO = 6.07710050650619224932e-11;
static const double INV_PIO2 = 0.63661977236758134308;
static const double LN_10000 = 9.21034037197618273607;
static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

static const double FP16_POW2[32] = {
    5.9604644775390625e-08, 5.9604644775390625e-08, 1.1920928955078125e-07, 2.384185791015625e-07,
    4.76837158203125e-07,   9.5367431640625e-07,    1.9073486328125e-06,    3.814697265625e-06,
    7.62939453125e-06,      1.52587890625e-05,      3.0517578125e-05,       6.103515625e-05,
    1.220703125e-04,        2.44140625e-04,         4.8828125e-04,          9.765625e-04,
    1.953125e-03,           3.90625e-03,            7.8125e-03,             1.5625e-02,
    3.125e-02,              6.25e-02,               1.25e-01,               2.5e-01,
    5.0e-01,                1.0,                    2.0,                    4.0,
    8.0,                    16.0,                   32.0,                   64.0
};

static int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5);
}

static int64_t clamp_i64(int64_t v, int64_t lo, int64_t hi) {
    return v < lo ? lo : (v > hi ? hi : v);
}

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static double fp16_to_f64(uint32_t h) {
    uint32_t sign = (h >> 15) & 1u;
    uint32_t exp = (h >> 10) & 31u;
    uint32_t mant = h & 1023u;
    double val;
    if (exp == 0u) {
        val = (double)mant * 5.9604644775390625e-08;
    } else if (exp == 31u) {
        val = 65504.0;
    } else {
        val = (double)(1024u + mant) * FP16_POW2[exp];
    }
    return sign ? -val : val;
}

static uint32_t f64_to_fp16(double x) {
    uint32_t sign = x < 0.0 ? 1u : 0u;
    double ax = x < 0.0 ? -x : x;
    if (ax == 0.0) {
        return 0u;
    }
    if (ax >= 65504.0) {
        return (sign << 15) | 31743u;
    }
    if (ax < 6.103515625e-5) {
        int64_t m = clamp_i64(round_i64(ax * 16777216.0), 0, 1023);
        return (sign << 15) | (uint32_t)m;
    }
    double norm = ax;
    int64_t e = 0;
    while (norm >= 2.0 && e < 16) {
        norm = norm * 0.5;
        e++;
    }
    while (norm < 1.0 && e > -14) {
        norm = norm * 2.0;
        e--;
    }
    int64_t m = round_i64((norm - 1.0) * 1024.0);
    if (m >= 1024) {
        m = 0;
        e++;
    }
    if (e > 15) {
        return (sign << 15) | 31743u;
    }
    return (sign << 15) | ((uint32_t)(e + 15) << 10) | (uint32_t)m;
}

static double fast_exp(double x) {
    if (x < -300.0) {
        return 0.0;
    }
    if (x > 300.0) {
        return 1.0e130;
    }
    int64_t k = round_i64(x * 1.4426950408889634);
    double r = x - (double)k * (2977044471.0 / 4294967296.0) - (double)k * 1.9082149292705877e-10;
    double p1 = 1.0 / 362880.0 + r * (1.0 / 3628800.0 + r * (1.0 / 39916800.0 + r * (1.0 / 479001600.0)));
    double p2 = 1.0 / 120.0 + r * (1.0 / 720.0 + r * (1.0 / 5040.0 + r * (1.0 / 40320.0 + r * p1)));
    double p = 1.0 + r * (1.0 + r * (0.5 + r * (1.0 / 6.0 + r * (1.0 / 24.0 + r * p2))));
    int64_t e = k >= 0 ? k : -k;
    double base = k >= 0 ? 2.0 : 0.5;
    double sc = 1.0;
    while (e > 0) {
        if (e & 1) {
            sc = sc * base;
        }
        e >>= 1;
        if (e > 0) {
            base = base * base;
        }
    }
    return p * sc;
}

static void fast_sincos(double theta, double *out_c, double *out_s) {
    int64_t k = round_i64(theta * INV_PIO2);
    double r = theta - (double)k * PIO2_HI - (double)k * PIO2_LO;
    double r2 = r * r;
    double sr_hi = 1.0 / 362880.0 + r2 * (-1.0 / 39916800.0 + r2 * (1.0 / 6227020800.0));
    double sr = r * (1.0 + r2 * (-1.0 / 6.0 + r2 * (1.0 / 120.0 + r2 * (-1.0 / 5040.0 + r2 * sr_hi))));
    double cr_hi = 1.0 / 40320.0 + r2 * (-1.0 / 3628800.0 + r2 * (1.0 / 479001600.0));
    double cr = 1.0 + r2 * (-0.5 + r2 * (1.0 / 24.0 + r2 * (-1.0 / 720.0 + r2 * cr_hi)));
    int64_t q = k & 3;
    if (q == 0) {
        *out_c = cr;
        *out_s = sr;
    } else if (q == 1) {
        *out_c = -sr;
        *out_s = cr;
    } else if (q == 2) {
        *out_c = -cr;
        *out_s = -sr;
    } else {
        *out_c = sr;
        *out_s = -cr;
    }
}

static uint64_t fnv64_mix(uint64_t h, uint64_t w) {
    return (h ^ w) * FNV64_PRIME;
}

static uint64_t fnv64_range(uint64_t h, const double *a, int len) {
    for (int i = 0; i < len; i++) {
        uint64_t bits = 0;
        if (a[i] != 0.0) {
            memcpy(&bits, &a[i], sizeof(bits));
        }
        h = fnv64_mix(h, bits);
    }
    return h;
}

static double l2_norm(const double *a, int len) {
    double s = 0.0;
    for (int i = 0; i < len; i++) {
        s = s + a[i] * a[i];
    }
    return sqrt(s);
}

static int64_t fill_synth_block(int64_t seed, double scale, double *w) {
    int64_t s = seed;
    for (int i = 0; i < QK_K; i++) {
        s = lcg_next(s);
        int64_t a = s & 1023;
        s = lcg_next(s);
        int64_t b = s & 1023;
        s = lcg_next(s);
        int64_t c = s & 1023;
        w[i] = ((double)(a + b + c - 1536) / 1536.0) * scale;
    }
    return s;
}

static void quantize_q4_k_block(const double *w, uint32_t *dst) {
    double sub_s[8];
    double sub_m[8];
    double max_s = 0.0;
    double max_m = 0.0;
    for (int j = 0; j < 8; j++) {
        double lo = 0.0;
        double hi = 0.0;
        int base = j * 32;
        for (int l = 0; l < 32; l++) {
            double v = w[base + l];
            if (v < lo) {
                lo = v;
            }
            if (v > hi) {
                hi = v;
            }
        }
        double s = (hi - lo) / 15.0;
        double m = -lo;
        sub_s[j] = s;
        sub_m[j] = m;
        if (s > max_s) {
            max_s = s;
        }
        if (m > max_m) {
            max_m = m;
        }
    }
    uint32_t d_fp16 = f64_to_fp16(max_s / 63.0);
    uint32_t dmin_fp16 = f64_to_fp16(max_m / 63.0);
    double d = fp16_to_f64(d_fp16);
    double dmin = fp16_to_f64(dmin_fp16);
    uint32_t sc[8];
    uint32_t mn[8];
    uint32_t qv[QK_K];
    for (int j = 0; j < 8; j++) {
        sc[j] = (uint32_t)(d > 0.0 ? clamp_i64(round_i64(sub_s[j] / d), 0, 63) : 0);
        mn[j] = (uint32_t)(dmin > 0.0 ? clamp_i64(round_i64(sub_m[j] / dmin), 0, 63) : 0);
        double dj = d * (double)sc[j];
        double mj = dmin * (double)mn[j];
        int base = j * 32;
        for (int l = 0; l < 32; l++) {
            int64_t q = dj > 0.0 ? clamp_i64(round_i64((w[base + l] + mj) / dj), 0, 15) : 0;
            qv[base + l] = (uint32_t)q;
        }
    }
    dst[0] = d_fp16 | (dmin_fp16 << 16);
    uint32_t w1 = 0u;
    uint32_t w2 = 0u;
    uint32_t w3 = 0u;
    for (int j = 0; j < 4; j++) {
        uint32_t b0 = sc[j] | ((sc[j + 4] >> 4) << 6);
        uint32_t b1 = mn[j] | ((mn[j + 4] >> 4) << 6);
        uint32_t b2 = (sc[j + 4] & 15u) | ((mn[j + 4] & 15u) << 4);
        w1 |= b0 << (j * 8);
        w2 |= b1 << (j * 8);
        w3 |= b2 << (j * 8);
    }
    dst[1] = w1;
    dst[2] = w2;
    dst[3] = w3;
    for (int c = 0; c < 4; c++) {
        int wb = c * 64;
        for (int u = 0; u < 8; u++) {
            uint32_t word = 0u;
            for (int p = 0; p < 4; p++) {
                int l = u * 4 + p;
                uint32_t byte = qv[wb + l] | (qv[wb + 32 + l] << 4);
                word |= byte << (p * 8);
            }
            dst[4 + c * 8 + u] = word;
        }
    }
}

static void quantize_q6_k_block(const double *w, uint32_t *dst) {
    double sub_s[16];
    double max_s = 0.0;
    for (int j = 0; j < 16; j++) {
        double amax = 0.0;
        int base = j * 16;
        for (int l = 0; l < 16; l++) {
            double av = w[base + l] < 0.0 ? -w[base + l] : w[base + l];
            if (av > amax) {
                amax = av;
            }
        }
        double s = amax / 31.0;
        sub_s[j] = s;
        if (s > max_s) {
            max_s = s;
        }
    }
    uint32_t d_fp16 = f64_to_fp16(max_s / 127.0);
    double d = fp16_to_f64(d_fp16);
    uint32_t sc[16];
    uint32_t qv[QK_K];
    for (int j = 0; j < 16; j++) {
        int64_t s8 = d > 0.0 ? clamp_i64(round_i64(sub_s[j] / d), -128, 127) : 0;
        sc[j] = (uint32_t)(s8 & 255);
        double dj = d * (double)s8;
        int base = j * 16;
        for (int l = 0; l < 16; l++) {
            int64_t q = dj > 0.0 ? clamp_i64(round_i64(w[base + l] / dj) + 32, 0, 63) : 32;
            qv[base + l] = (uint32_t)q;
        }
    }
    for (int c = 0; c < 2; c++) {
        int wb = c * 128;
        for (int u = 0; u < 16; u++) {
            uint32_t word = 0u;
            for (int p = 0; p < 4; p++) {
                int l = u * 4 + p;
                uint32_t byte = (qv[wb + l] & 15u) | ((qv[wb + 64 + l] & 15u) << 4);
                word |= byte << (p * 8);
            }
            dst[c * 16 + u] = word;
        }
        for (int u = 0; u < 8; u++) {
            uint32_t word = 0u;
            for (int p = 0; p < 4; p++) {
                int l = u * 4 + p;
                uint32_t b = ((qv[wb + l] >> 4) & 3u) | (((qv[wb + 32 + l] >> 4) & 3u) << 2) |
                             (((qv[wb + 64 + l] >> 4) & 3u) << 4) | (((qv[wb + 96 + l] >> 4) & 3u) << 6);
                word |= b << (p * 8);
            }
            dst[32 + c * 8 + u] = word;
        }
    }
    for (int u = 0; u < 4; u++) {
        dst[48 + u] = sc[u * 4] | (sc[u * 4 + 1] << 8) | (sc[u * 4 + 2] << 16) | (sc[u * 4 + 3] << 24);
    }
    dst[52] = d_fp16;
}

static double dot_q4_k_block(const uint32_t *q4, int blk, const double *x) {
    const uint32_t *b = q4 + blk * Q4K_WORDS;
    uint32_t hdr = b[0];
    double d = fp16_to_f64(hdr & 65535u);
    double dmin = fp16_to_f64(hdr >> 16);
    uint32_t sw0 = b[1];
    uint32_t sw1 = b[2];
    uint32_t sw2 = b[3];
    double total = 0.0;
    for (int c = 0; c < 4; c++) {
        int j0 = c * 2;
        int j1 = j0 + 1;
        uint32_t sc0, mn0, sc1, mn1;
        if (c < 2) {
            int sh0 = j0 * 8;
            int sh1 = j1 * 8;
            sc0 = (sw0 >> sh0) & 63u;
            mn0 = (sw1 >> sh0) & 63u;
            sc1 = (sw0 >> sh1) & 63u;
            mn1 = (sw1 >> sh1) & 63u;
        } else {
            int k0 = j0 - 4;
            int k1 = j1 - 4;
            int sh0 = k0 * 8;
            int sh1 = k1 * 8;
            sc0 = ((sw2 >> sh0) & 15u) | ((((sw0 >> sh0) & 255u) >> 6) << 4);
            mn0 = (((sw2 >> sh0) >> 4) & 15u) | ((((sw1 >> sh0) & 255u) >> 6) << 4);
            sc1 = ((sw2 >> sh1) & 15u) | ((((sw0 >> sh1) & 255u) >> 6) << 4);
            mn1 = (((sw2 >> sh1) >> 4) & 15u) | ((((sw1 >> sh1) & 255u) >> 6) << 4);
        }
        double d0 = d * (double)sc0;
        double m0 = dmin * (double)mn0;
        double d1 = d * (double)sc1;
        double m1 = dmin * (double)mn1;
        double sq0 = 0.0, sx0 = 0.0, sq1 = 0.0, sx1 = 0.0;
        const double *xl = x + c * 64;
        const double *xh = xl + 32;
        for (int u = 0; u < 8; u++) {
            uint32_t w = b[4 + c * 8 + u];
            int idx = u * 4;
            double a0 = xl[idx], b0 = xh[idx];
            sq0 = sq0 + (double)(w & 15u) * a0;
            sx0 = sx0 + a0;
            sq1 = sq1 + (double)((w >> 4) & 15u) * b0;
            sx1 = sx1 + b0;
            double a1 = xl[idx + 1], b1 = xh[idx + 1];
            sq0 = sq0 + (double)((w >> 8) & 15u) * a1;
            sx0 = sx0 + a1;
            sq1 = sq1 + (double)((w >> 12) & 15u) * b1;
            sx1 = sx1 + b1;
            double a2 = xl[idx + 2], b2 = xh[idx + 2];
            sq0 = sq0 + (double)((w >> 16) & 15u) * a2;
            sx0 = sx0 + a2;
            sq1 = sq1 + (double)((w >> 20) & 15u) * b2;
            sx1 = sx1 + b2;
            double a3 = xl[idx + 3], b3 = xh[idx + 3];
            sq0 = sq0 + (double)((w >> 24) & 15u) * a3;
            sx0 = sx0 + a3;
            sq1 = sq1 + (double)((w >> 28) & 15u) * b3;
            sx1 = sx1 + b3;
        }
        total = total + (d0 * sq0 - m0 * sx0) + (d1 * sq1 - m1 * sx1);
    }
    return total;
}

static int64_t sext8(uint32_t v) {
    int64_t b = (int64_t)(v & 255u);
    return b >= 128 ? b - 256 : b;
}

static double dot_q6_k_block(const uint32_t *q6, int blk, const double *x) {
    const uint32_t *b = q6 + blk * Q6K_WORDS;
    double d = fp16_to_f64(b[52] & 65535u);
    double total = 0.0;
    for (int c = 0; c < 2; c++) {
        uint32_t sc_lo = b[48 + c * 2];
        uint32_t sc_hi = b[48 + c * 2 + 1];
        const double *xc = x + c * 128;
        for (int half = 0; half < 2; half++) {
            double s0 = (double)sext8(sc_lo >> (half * 8));
            double s2 = (double)sext8(sc_lo >> ((half + 2) * 8));
            double s4 = (double)sext8(sc_hi >> (half * 8));
            double s6 = (double)sext8(sc_hi >> ((half + 2) * 8));
            double a0 = 0.0, a2 = 0.0, a4 = 0.0, a6 = 0.0;
            for (int u = 0; u < 4; u++) {
                uint32_t wl0 = b[c * 16 + half * 4 + u];
                uint32_t wl1 = b[c * 16 + 8 + half * 4 + u];
                uint32_t wh = b[32 + c * 8 + half * 4 + u];
                for (int p = 0; p < 4; p++) {
                    int l = half * 16 + u * 4 + p;
                    int sh = p * 8;
                    uint32_t bl0 = (wl0 >> sh) & 255u;
                    uint32_t bl1 = (wl1 >> sh) & 255u;
                    uint32_t bh = (wh >> sh) & 255u;
                    int64_t q1 = (int64_t)((bl0 & 15u) | ((bh & 3u) << 4)) - 32;
                    int64_t q2 = (int64_t)((bl1 & 15u) | (((bh >> 2) & 3u) << 4)) - 32;
                    int64_t q3 = (int64_t)((bl0 >> 4) | (((bh >> 4) & 3u) << 4)) - 32;
                    int64_t q4 = (int64_t)((bl1 >> 4) | (((bh >> 6) & 3u) << 4)) - 32;
                    a0 = a0 + (double)q1 * xc[l];
                    a2 = a2 + (double)q2 * xc[l + 32];
                    a4 = a4 + (double)q3 * xc[l + 64];
                    a6 = a6 + (double)q4 * xc[l + 96];
                }
            }
            total = total + (s0 * a0 + s2 * a2 + s4 * a4 + s6 * a6);
        }
    }
    return d * total;
}

static void q4_k_gemv(const uint32_t *q4, int blk_off, int rows, int n_blks, const double *x, double *y) {
    for (int r = 0; r < rows; r++) {
        double sum = 0.0;
        int rb = blk_off + r * n_blks;
        for (int b = 0; b < n_blks; b++) {
            sum = sum + dot_q4_k_block(q4, rb + b, x + b * QK_K);
        }
        y[r] = sum;
    }
}

static void q6_k_gemv(const uint32_t *q6, int blk_off, int rows, int n_blks, const double *x, double *y) {
    for (int r = 0; r < rows; r++) {
        double sum = 0.0;
        int rb = blk_off + r * n_blks;
        for (int b = 0; b < n_blks; b++) {
            sum = sum + dot_q6_k_block(q6, rb + b, x + b * QK_K);
        }
        y[r] = sum;
    }
}

static void rms_norm(const double *x, const double *g, double *y) {
    double ss = 0.0;
    for (int i = 0; i < D_MODEL; i++) {
        ss = ss + x[i] * x[i];
    }
    double inv = 1.0 / sqrt(ss / (double)D_MODEL + RMS_EPS);
    for (int i = 0; i < D_MODEL; i++) {
        y[i] = x[i] * inv * g[i];
    }
}

static void apply_rope(double *v, int n_heads, const double *rc, const double *rs) {
    for (int h = 0; h < n_heads; h++) {
        double *vh = v + h * HEAD_DIM;
        for (int p = 0; p < HALF_HD; p++) {
            double x0 = vh[p * 2];
            double x1 = vh[p * 2 + 1];
            double c = rc[p];
            double s = rs[p];
            vh[p * 2] = x0 * c - x1 * s;
            vh[p * 2 + 1] = x0 * s + x1 * c;
        }
    }
}

typedef struct {
    double *emb;
    double *rms;
    double *rcos;
    double *rsin;
    uint32_t *q4;
    uint32_t *q6;
    double q4_rmse;
    double q6_rmse;
} Model;

static void init_model(Model *m) {
    m->emb = (double *)malloc((size_t)(VOCAB * D_MODEL) * sizeof(double));
    m->rms = (double *)malloc((size_t)((N_LAYERS * 2 + 1) * D_MODEL) * sizeof(double));
    m->rcos = (double *)malloc((size_t)(MAX_SEQ * HALF_HD) * sizeof(double));
    m->rsin = (double *)malloc((size_t)(MAX_SEQ * HALF_HD) * sizeof(double));
    m->q4 = (uint32_t *)malloc((size_t)(Q4_TOTAL_BLOCKS * Q4K_WORDS) * sizeof(uint32_t));
    m->q6 = (uint32_t *)malloc((size_t)(Q6_TOTAL_BLOCKS * Q6K_WORDS) * sizeof(uint32_t));

    int64_t s = 1337421LL;
    for (int i = 0; i < VOCAB * D_MODEL; i++) {
        s = lcg_next(s);
        m->emb[i] = ((double)(s & 65535) / 32768.0 - 1.0) * 0.25;
    }
    for (int i = 0; i < (N_LAYERS * 2 + 1) * D_MODEL; i++) {
        s = lcg_next(s);
        m->rms[i] = 0.85 + ((double)(s & 4095) / 4096.0) * 0.30;
    }
    for (int pos = 0; pos < MAX_SEQ; pos++) {
        for (int p = 0; p < HALF_HD; p++) {
            double theta = (double)pos * fast_exp(-LN_10000 * ((double)(p * 2) / (double)HEAD_DIM));
            double c = 0.0, sn = 0.0;
            fast_sincos(theta, &c, &sn);
            m->rcos[pos * HALF_HD + p] = c;
            m->rsin[pos * HALF_HD + p] = sn;
        }
    }

    double tmp[QK_K];
    double probe_x[QK_K];
    for (int i = 0; i < QK_K; i++) {
        probe_x[i] = 0.0;
    }
    double q4_err2 = 0.0;
    for (int b = 0; b < Q4_TOTAL_BLOCKS; b++) {
        s = fill_synth_block(s, 0.12, tmp);
        quantize_q4_k_block(tmp, m->q4 + b * Q4K_WORDS);
        if (b == 0) {
            for (int i = 0; i < QK_K; i++) {
                probe_x[i] = 1.0;
                double dq = dot_q4_k_block(m->q4, 0, probe_x);
                double diff = dq - tmp[i];
                q4_err2 = q4_err2 + diff * diff;
                probe_x[i] = 0.0;
            }
        }
    }
    double q6_err2 = 0.0;
    for (int b = 0; b < Q6_TOTAL_BLOCKS; b++) {
        s = fill_synth_block(s, 0.12, tmp);
        quantize_q6_k_block(tmp, m->q6 + b * Q6K_WORDS);
        if (b == 0) {
            for (int i = 0; i < QK_K; i++) {
                probe_x[i] = 1.0;
                double dq = dot_q6_k_block(m->q6, 0, probe_x);
                double diff = dq - tmp[i];
                q6_err2 = q6_err2 + diff * diff;
                probe_x[i] = 0.0;
            }
        }
    }
    m->q4_rmse = sqrt(q4_err2 / (double)QK_K);
    m->q6_rmse = sqrt(q6_err2 / (double)QK_K);
}

static void decode_token_step(const Model *m, double *st, int tok, int pos, double inv_sd, int *out_tok,
                              double *out_top) {
    memcpy(st + S_X, m->emb + tok * D_MODEL, (size_t)D_MODEL * sizeof(double));
    const double *rc = m->rcos + pos * HALF_HD;
    const double *rs = m->rsin + pos * HALF_HD;
    for (int l = 0; l < N_LAYERS; l++) {
        int q4_base = l * Q4_LAYER_STRIDE;
        int q6_base = l * Q6_LAYER_STRIDE;
        rms_norm(st + S_X, m->rms + l * 512, st + S_XN);
        q4_k_gemv(m->q4, q4_base + Q4_WQ_OFF, D_MODEL, 1, st + S_XN, st + S_Q);
        q4_k_gemv(m->q4, q4_base + Q4_WK_OFF, KV_DIM, 1, st + S_XN, st + S_K);
        q6_k_gemv(m->q6, q6_base + Q6_WV_OFF, KV_DIM, 1, st + S_XN, st + S_V);
        apply_rope(st + S_Q, N_Q_HEADS, rc, rs);
        apply_rope(st + S_K, N_KV_HEADS, rc, rs);

        int kv_layer = l * KV_LAYER_STRIDE;
        for (int kh = 0; kh < N_KV_HEADS; kh++) {
            int dst_off = kv_layer + kh * KV_HEAD_STRIDE + pos * HEAD_DIM;
            memcpy(st + S_KCACHE + dst_off, st + S_K + kh * HEAD_DIM, (size_t)HEAD_DIM * sizeof(double));
            memcpy(st + S_VCACHE + dst_off, st + S_V + kh * HEAD_DIM, (size_t)HEAD_DIM * sizeof(double));
        }

        for (int qh = 0; qh < N_Q_HEADS; qh++) {
            int kh = qh / GQA_GROUP;
            int k_base = S_KCACHE + kv_layer + kh * KV_HEAD_STRIDE;
            int v_base = S_VCACHE + kv_layer + kh * KV_HEAD_STRIDE;
            const double *q_ptr = st + S_Q + qh * HEAD_DIM;
            double max_s = NEG_INF;
            for (int t = 0; t <= pos; t++) {
                double dot = 0.0;
                const double *k_ptr = st + k_base + t * HEAD_DIM;
                for (int d = 0; d < HEAD_DIM; d++) {
                    dot = dot + q_ptr[d] * k_ptr[d];
                }
                double sc = dot * inv_sd;
                st[S_SCORES + t] = sc;
                if (sc > max_s) {
                    max_s = sc;
                }
            }
            double sum_w = 0.0;
            for (int t = 0; t <= pos; t++) {
                double w = fast_exp(st[S_SCORES + t] - max_s);
                st[S_SCORES + t] = w;
                sum_w = sum_w + w;
            }
            double inv_w = 1.0 / sum_w;
            double *ao = st + S_ATT + qh * HEAD_DIM;
            for (int d = 0; d < HEAD_DIM; d++) {
                double acc = 0.0;
                for (int t = 0; t <= pos; t++) {
                    acc = acc + (st[S_SCORES + t] * inv_w) * st[v_base + t * HEAD_DIM + d];
                }
                ao[d] = acc;
            }
        }

        q4_k_gemv(m->q4, q4_base + Q4_WO_OFF, D_MODEL, 1, st + S_ATT, st + S_XN);
        for (int i = 0; i < D_MODEL; i++) {
            st[S_X + i] = st[S_X + i] + st[S_XN + i];
        }

        rms_norm(st + S_X, m->rms + l * 512 + D_MODEL, st + S_XN);
        q4_k_gemv(m->q4, q4_base + Q4_WGATE_OFF, D_FF, 1, st + S_XN, st + S_GATE);
        q4_k_gemv(m->q4, q4_base + Q4_WUP_OFF, D_FF, 1, st + S_XN, st + S_UP);
        for (int i = 0; i < D_FF; i++) {
            double g = st[S_GATE + i];
            double sig = 1.0 / (1.0 + fast_exp(-g));
            st[S_GATE + i] = (g * sig) * st[S_UP + i];
        }
        q6_k_gemv(m->q6, q6_base + Q6_WDOWN_OFF, D_MODEL, 2, st + S_GATE, st + S_XN);
        for (int i = 0; i < D_MODEL; i++) {
            st[S_X + i] = st[S_X + i] + st[S_XN + i];
        }
    }
    rms_norm(st + S_X, m->rms + N_LAYERS * 512, st + S_XN);
    q6_k_gemv(m->q6, Q6_LM_OFF, VOCAB, 1, st + S_XN, st + S_LOGITS);

    int best = 0;
    double best_v = st[S_LOGITS];
    for (int v = 1; v < VOCAB; v++) {
        if (st[S_LOGITS + v] > best_v) {
            best_v = st[S_LOGITS + v];
            best = v;
        }
    }
    *out_tok = best;
    *out_top = best_v;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) {
        return def_val;
    }
    int acc = 0;
    for (const char *p = s; *p; p++) {
        if (*p < '0' || *p > '9' || acc > 100000) {
            return def_val;
        }
        acc = acc * 10 + (*p - '0');
    }
    return (acc > 0 && acc <= 1000000) ? acc : def_val;
}

int main(int argc, char **argv) {
    int scale = argc > 1 ? parse_pos_int(argv[1], 1) : 1;
    int n_seqs = SEQS_PER_SCALE * scale;
    double inv_sd = 1.0 / sqrt((double)HEAD_DIM);
    Model m;
    init_model(&m);
    double *st = (double *)calloc((size_t)ST_SIZE, sizeof(double));

    int64_t decoded = 0;
    int64_t tok_sum = 0;
    double sum_top_logit = 0.0;
    double sum_x_norm = 0.0;
    uint64_t h = FNV64_OFFSET;

    for (int seq = 0; seq < n_seqs; seq++) {
        memset(st, 0, (size_t)ST_SIZE * sizeof(double));
        int64_t pseed = lcg_next(104729LL + (int64_t)seq * 7919LL);
        int cur_tok = (int)(pseed % VOCAB);
        for (int pos = 0; pos < MAX_SEQ; pos++) {
            int pred_tok = 0;
            double top_logit = 0.0;
            decode_token_step(&m, st, cur_tok, pos, inv_sd, &pred_tok, &top_logit);
            if (pos + 1 < PREFILL_LEN) {
                pseed = lcg_next(pseed);
                cur_tok = (int)(pseed % VOCAB);
            } else {
                h = fnv64_mix(h, (uint64_t)pred_tok);
                cur_tok = pred_tok;
                decoded++;
                tok_sum += pred_tok;
                sum_top_logit = sum_top_logit + top_logit;
            }
        }
        h = fnv64_range(h, st + S_LOGITS, VOCAB);
        h = fnv64_range(h, st + S_X, D_MODEL);
        sum_x_norm = sum_x_norm + l2_norm(st + S_X, D_MODEL);
    }

    printf("ml_q4_k_m_dequant_gemv scale=%d seqs=%d layers=%d d=%d ff=%d q4_blks=%d q6_blks=%d decoded=%lld\n",
           scale, n_seqs, N_LAYERS, D_MODEL, D_FF, Q4_TOTAL_BLOCKS, Q6_TOTAL_BLOCKS, (long long)decoded);
    printf("stats tok_sum=%lld q4_rmse_e6=%lld q6_rmse_e6=%lld top_logit_e6=%lld x_norm_e6=%lld fnv64=%016llx\n",
           (long long)tok_sum, (long long)round_i64(m.q4_rmse * 1.0e6), (long long)round_i64(m.q6_rmse * 1.0e6),
           (long long)round_i64(sum_top_logit * 1.0e6), (long long)round_i64(sum_x_norm * 1.0e6),
           (unsigned long long)h);

    free(st);
    free(m.emb);
    free(m.rms);
    free(m.rcos);
    free(m.rsin);
    free(m.q4);
    free(m.q6);
    return 0;
}
