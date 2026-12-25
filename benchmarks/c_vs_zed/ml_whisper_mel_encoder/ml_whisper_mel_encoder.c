/* Whisper-Style Log-Mel Filterbank Spectrogram + Conv1D + Transformer Encoder (C99 Reference).
 *
 * Workload: End-to-end Whisper audio encoder pipeline on deterministic 16 kHz speech-like PCM:
 *           Hann window -> 512-pt Radix-2 Cooley-Tukey FFT -> 80-bin Slaney Mel triangular
 *           filterbank + log10 dynamic-range clamp -> 2x Conv1D (k=3, stride 1 & 2) + GELU
 *           + sinusoidal positional encoding -> 2x Pre-LN Multi-Head Attention + GELU FFN
 *           Transformer encoder blocks -> Post-LayerNorm.
 * Config:   N_FFT=512, HOP=160, N_FRAMES=128, N_MELS=80, T_ENC=64, D_MODEL=64, N_HEADS=4,
 *           D_FF=256, N_LAYERS=2, chunks=8*scale, deterministic LCG init.
 * Parity:   Strict IEEE-754 bit-exact f64 parity with Pure-Zed (FP_CONTRACT OFF, sqrt only).
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    N_FFT = 512,
    LOG2_FFT = 9,
    N_BINS = 257,
    HOP = 160,
    N_FRAMES = 128,
    PCM_LEN = (N_FRAMES - 1) * HOP + N_FFT,
    N_MELS = 80,
    D_MODEL = 64,
    T_ENC = 64,
    N_HEADS = 4,
    D_HEAD = 16,
    D_FF = 256,
    N_LAYERS = 2,
    CHUNKS_PER_SCALE = 8,

    W_C1_W = 0,
    W_C1_B = 15360,
    W_C2_W = 15424,
    W_C2_B = 27712,
    W_L0 = 27776,
    L_STRIDE = 49984,
    W_L1 = W_L0 + L_STRIDE,
    W_LNP_G = W_L1 + L_STRIDE,
    W_LNP_B = W_LNP_G + D_MODEL,
    W_TOTAL = W_LNP_B + D_MODEL,

    LO_LN1_G = 0,
    LO_LN1_B = 64,
    LO_WQ = 128,
    LO_BQ = 4224,
    LO_WK = 4288,
    LO_BK = 8384,
    LO_WV = 8448,
    LO_BV = 12544,
    LO_WO = 12608,
    LO_BO = 16704,
    LO_LN2_G = 16768,
    LO_LN2_B = 16832,
    LO_W1 = 16896,
    LO_B1 = 33280,
    LO_W2 = 33536,
    LO_B2 = 49920
};

static const double SR_HZ = 16000.0;
static const double PI_VAL = 3.141592653589793;
static const double TWO_PI = 6.283185307179586;
static const double HALF_PI = 1.5707963267948966;
static const double LN2_VAL = 0.6931471805599453;
static const double INV_LN10 = 0.4342944819032518;
static const double LN10_VAL = 2.302585092994046;
static const double SQRT_2_OVER_PI = 0.7978845608028654;
static const double LN_EPS = 1.0e-5;
static const double MEL_FLOOR = 1.0e-10;
static const double ATTN_SCALE = 0.25;

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static int64_t round_i64(double x) {
    return (int64_t)((x >= 0.0) ? (x + 0.5) : (x - 0.5));
}

static int64_t floor_i64(double x) {
    int64_t k = (int64_t)x;
    return ((double)k > x) ? (k - 1) : k;
}

static double fabs_d(double x) {
    return (x < 0.0) ? (0.0 - x) : x;
}

static double max_d(double a, double b) {
    return (a > b) ? a : b;
}

static double fast_exp(double x) {
    if (x < -300.0) {
        return 0.0;
    }
    if (x > 300.0) {
        return 1.0e130;
    }
    int64_t k = round_i64(x * 1.4426950408889634);
    double r = (x - (double)k * (2977044471.0 / 4294967296.0)) - (double)k * 1.9082149292705877e-10;
    double p1 = 1.0 / 362880.0 + r * (1.0 / 3628800.0 + r * (1.0 / 39916800.0 + r * (1.0 / 479001600.0)));
    double p2 = 1.0 / 120.0 + r * (1.0 / 720.0 + r * (1.0 / 5040.0 + r * (1.0 / 40320.0 + r * p1)));
    double p = 1.0 + r * (1.0 + r * (0.5 + r * (1.0 / 6.0 + r * (1.0 / 24.0 + r * p2))));
    int64_t e = (k >= 0) ? k : (0 - k);
    double base = (k >= 0) ? 2.0 : 0.5;
    double sc = 1.0;
    while (e > 0) {
        if ((e & 1LL) != 0LL) {
            sc = sc * base;
        }
        e = e >> 1;
        if (e > 0) {
            base = base * base;
        }
    }
    return p * sc;
}

static double fast_ln(double x) {
    if (x <= 0.0) {
        return -100.0;
    }
    double m = x;
    int64_t e = 0;
    while (m >= 1.4142135623730951) {
        m = m * 0.5;
        e = e + 1;
    }
    while (m < 0.7071067811865476) {
        m = m * 2.0;
        e = e - 1;
    }
    double u = (m - 1.0) / (m + 1.0);
    double u2 = u * u;
    double p = 1.0 / 13.0 + u2 * (1.0 / 15.0 + u2 * (1.0 / 17.0));
    double q = 1.0 / 5.0 + u2 * (1.0 / 7.0 + u2 * (1.0 / 9.0 + u2 * (1.0 / 11.0 + u2 * p)));
    double poly = 2.0 * u * (1.0 + u2 * (1.0 / 3.0 + u2 * q));
    return poly + (double)e * LN2_VAL;
}

static double fast_log10(double x) {
    return fast_ln(x) * INV_LN10;
}

static double wrap_pi(double x) {
    int64_t q = floor_i64((x + PI_VAL) / TWO_PI);
    return x - (double)q * TWO_PI;
}

static double fast_sin(double x) {
    double r = wrap_pi(x);
    double a = r;
    if (a > HALF_PI) {
        a = PI_VAL - a;
    } else if (a < 0.0 - HALF_PI) {
        a = (0.0 - PI_VAL) - a;
    }
    double a2 = a * a;
    double t1 = 1.0 - a2 * (1.0 / 110.0);
    double t2 = 1.0 - a2 * (1.0 / 72.0) * t1;
    double t3 = 1.0 - a2 * (1.0 / 42.0) * t2;
    double t4 = 1.0 - a2 * (1.0 / 20.0) * t3;
    return a * (1.0 - a2 * (1.0 / 6.0) * t4);
}

static double fast_cos(double x) {
    return fast_sin(x + HALF_PI);
}

static double gelu(double x) {
    double z = SQRT_2_OVER_PI * (x + 0.044715 * x * x * x);
    double az = fabs_d(z);
    double e = fast_exp(0.0 - 2.0 * az);
    double t = (1.0 - e) / (1.0 + e);
    double th = (z >= 0.0) ? t : (0.0 - t);
    return 0.5 * x * (1.0 + th);
}

typedef struct {
    int64_t hi;
    int64_t lo;
} Hash64;

static Hash64 fnv64_range(Hash64 h, const double *a, int off, int len) {
    int64_t hi = h.hi;
    int64_t lo = h.lo;
    for (int i = 0; i < len; i++) {
        double x = a[off + i];
        double ax = fabs_d(x);
        int small = (ax < 0.0009765625 && ax > 0.0);
        double m = small ? (ax * 1024.0) : ax;
        int64_t e = small ? 1013 : 1023;
        while (m >= 2.0 && e < 2046) {
            m = m * 0.5;
            e = e + 1;
        }
        while (m > 0.0 && m < 1.0 && e > 0) {
            m = m * 2.0;
            e = e - 1;
        }
        double t = ((e > 0) ? (m - 1.0) : (m * 0.5)) * 1048576.0;
        int64_t mhi = ((int64_t)t) & 1048575LL;
        int64_t whi = (x == 0.0) ? 0LL : (((x < 0.0) ? 2147483648LL : 0LL) + e * 1048576LL + mhi);
        int64_t wlo = (x == 0.0) ? 0LL : (((int64_t)((t - (double)mhi) * 4294967296.0)) & 4294967295LL);
        int64_t xlo = lo ^ wlo;
        int64_t plo = xlo * 435LL;
        hi = ((hi ^ whi) * 435LL + (xlo & 16777215LL) * 256LL + (plo >> 32)) & 4294967295LL;
        lo = plo & 4294967295LL;
    }
    Hash64 out = {hi, lo};
    return out;
}

static double l2_norm(const double *a, int len) {
    double acc = 0.0;
    for (int i = 0; i < len; i++) {
        double v = a[i];
        acc = acc + v * v;
    }
    return sqrt(acc);
}

static int64_t fill_range(double *a, int off, int len, int64_t seed, double sc, double bias) {
    int64_t s = seed;
    for (int i = 0; i < len; i++) {
        s = lcg_next(s);
        a[off + i] = bias + (double)((s % 2001LL) - 1000LL) * 0.001 * sc;
    }
    return s;
}

static void init_weights(double *w) {
    int64_t s = fill_range(w, 0, W_TOTAL, 20260719LL, 0.06, 0.0);
    s = fill_range(w, W_L0 + LO_LN1_G, D_MODEL, s, 0.05, 1.0);
    s = fill_range(w, W_L0 + LO_LN2_G, D_MODEL, s, 0.05, 1.0);
    s = fill_range(w, W_L1 + LO_LN1_G, D_MODEL, s, 0.05, 1.0);
    s = fill_range(w, W_L1 + LO_LN2_G, D_MODEL, s, 0.05, 1.0);
    (void)fill_range(w, W_LNP_G, D_MODEL, s, 0.05, 1.0);
}

typedef struct {
    double win[N_FFT];
    int bitrev[N_FFT];
    double tw_re[N_FFT / 2];
    double tw_im[N_FFT / 2];
    double mel_fb[N_MELS * N_BINS];
    int mel_lo[N_MELS];
    int mel_hi[N_MELS];
    double pos_emb[T_ENC * D_MODEL];
} Tables;

static void init_tables(Tables *tb) {
    for (int n = 0; n < N_FFT; n++) {
        tb->win[n] = 0.5 * (1.0 - fast_cos(TWO_PI * (double)n / (double)N_FFT));
        int rev = 0;
        int x = n;
        for (int b = 0; b < LOG2_FFT; b++) {
            rev = (rev << 1) | (x & 1);
            x = x >> 1;
        }
        tb->bitrev[n] = rev;
    }
    for (int k = 0; k < N_FFT / 2; k++) {
        double ang = (0.0 - TWO_PI) * (double)k / (double)N_FFT;
        tb->tw_re[k] = fast_cos(ang);
        tb->tw_im[k] = fast_sin(ang);
    }
    double mel_max = 2595.0 * fast_log10(1.0 + (SR_HZ * 0.5) / 700.0);
    double hz_pts[N_MELS + 2];
    for (int i = 0; i < N_MELS + 2; i++) {
        double m = mel_max * (double)i / (double)(N_MELS + 1);
        hz_pts[i] = 700.0 * (fast_exp((m / 2595.0) * LN10_VAL) - 1.0);
    }
    for (int m = 0; m < N_MELS; m++) {
        double fl = hz_pts[m];
        double fc = hz_pts[m + 1];
        double fr = hz_pts[m + 2];
        double norm = 2.0 / (fr - fl);
        int lo = N_BINS;
        int hi = 0;
        for (int k = 0; k < N_BINS; k++) {
            double fk = SR_HZ * (double)k / (double)N_FFT;
            double wt = 0.0;
            if (fk > fl && fk < fc) {
                wt = (fk - fl) / (fc - fl) * norm;
            } else if (fk >= fc && fk < fr) {
                wt = (fr - fk) / (fr - fc) * norm;
            }
            tb->mel_fb[m * N_BINS + k] = wt;
            if (wt > 0.0) {
                if (k < lo) {
                    lo = k;
                }
                if (k + 1 > hi) {
                    hi = k + 1;
                }
            }
        }
        if (lo >= hi) {
            lo = 0;
            hi = 0;
        }
        tb->mel_lo[m] = lo;
        tb->mel_hi[m] = hi;
    }
    double log_ts_inc = fast_ln(10000.0) / (double)(D_MODEL / 2 - 1);
    for (int t = 0; t < T_ENC; t++) {
        for (int i = 0; i < D_MODEL / 2; i++) {
            double inv_ts = fast_exp((0.0 - (double)i) * log_ts_inc);
            double ang = (double)t * inv_ts;
            tb->pos_emb[t * D_MODEL + i] = fast_sin(ang);
            tb->pos_emb[t * D_MODEL + (D_MODEL / 2) + i] = fast_cos(ang);
        }
    }
}

static int64_t gen_pcm_chunk(double *pcm, int64_t seed, int chunk_idx) {
    int64_t s = seed;
    double ph = 0.0;
    double f_base = 135.0 + (double)(chunk_idx % 5) * 28.0;
    for (int n = 0; n < PCM_LEN; n++) {
        s = lcg_next(s);
        double noise = ((double)(s & 65535LL) / 32768.0 - 1.0) * 0.02;
        double f0 = f_base + 45.0 * fast_sin(TWO_PI * (double)n / 8000.0);
        ph = wrap_pi(ph + TWO_PI * f0 / SR_HZ);
        double env = 0.65 + 0.35 * fast_sin(TWO_PI * (double)n / 3200.0 + (double)chunk_idx * 0.4);
        double sig = env * (0.45 * fast_sin(ph) + 0.28 * fast_sin(3.0 * ph + 0.25) +
                            0.18 * fast_sin(7.0 * ph - 0.4) + 0.10 * fast_sin(11.0 * ph + 0.6)) +
                     noise;
        pcm[n] = sig;
    }
    return s;
}

static void fft_radix2(double *re, double *im, const Tables *tb) {
    int half = 1;
    for (int s = 0; s < LOG2_FFT; s++) {
        int m = half * 2;
        int step = N_FFT / m;
        for (int base = 0; base < N_FFT; base += m) {
            for (int j = 0; j < half; j++) {
                int idx = j * step;
                double wr = tb->tw_re[idx];
                double wi = tb->tw_im[idx];
                int p = base + j;
                int q = p + half;
                double qr = re[q];
                double qi = im[q];
                double tr = wr * qr - wi * qi;
                double ti = wr * qi + wi * qr;
                double pr = re[p];
                double pi = im[p];
                re[p] = pr + tr;
                im[p] = pi + ti;
                re[q] = pr - tr;
                im[q] = pi - ti;
            }
        }
        half = m;
    }
}

static void compute_log_mel(const double *pcm, double *mel, const Tables *tb) {
    double re[N_FFT];
    double im[N_FFT];
    double pwr[N_BINS];
    double max_val = -1000.0;
    for (int t = 0; t < N_FRAMES; t++) {
        int start = t * HOP;
        for (int i = 0; i < N_FFT; i++) {
            int r = tb->bitrev[i];
            re[i] = pcm[start + r] * tb->win[r];
            im[i] = 0.0;
        }
        fft_radix2(re, im, tb);
        for (int k = 0; k < N_BINS; k++) {
            pwr[k] = re[k] * re[k] + im[k] * im[k];
        }
        for (int m = 0; m < N_MELS; m++) {
            int lo = tb->mel_lo[m];
            int hi = tb->mel_hi[m];
            int row = m * N_BINS;
            double acc = 0.0;
            for (int k = lo; k < hi; k++) {
                acc = acc + tb->mel_fb[row + k] * pwr[k];
            }
            double lv = fast_log10(max_d(acc, MEL_FLOOR));
            mel[m * N_FRAMES + t] = lv;
            if (lv > max_val) {
                max_val = lv;
            }
        }
    }
    double floor_val = max_val - 8.0;
    for (int i = 0; i < N_MELS * N_FRAMES; i++) {
        double v = max_d(mel[i], floor_val);
        mel[i] = (v + 4.0) * 0.25;
    }
}

static void conv1d_gelu(const double *in, double *out, const double *w, int wo, int bo, int ic_n, int oc_n,
                        int t_in, int stride, int transpose_out, const double *pos_emb) {
    int t_out = t_in / stride;
    for (int oc = 0; oc < oc_n; oc++) {
        double b = w[bo + oc];
        for (int to = 0; to < t_out; to++) {
            int ti_base = to * stride - 1;
            double acc = b;
            for (int ic = 0; ic < ic_n; ic++) {
                int wb = wo + (oc * ic_n + ic) * 3;
                int ib = ic * t_in;
                for (int k = 0; k < 3; k++) {
                    int ti = ti_base + k;
                    if (ti >= 0 && ti < t_in) {
                        acc = acc + in[ib + ti] * w[wb + k];
                    }
                }
            }
            double v = gelu(acc);
            if (transpose_out) {
                int idx = to * oc_n + oc;
                out[idx] = v + pos_emb[idx];
            } else {
                out[oc * t_out + to] = v;
            }
        }
    }
}

static void layernorm(const double *in, double *out, const double *w, int go, int bo) {
    double inv_d = 1.0 / (double)D_MODEL;
    for (int t = 0; t < T_ENC; t++) {
        int base = t * D_MODEL;
        double s = 0.0;
        for (int d = 0; d < D_MODEL; d++) {
            s = s + in[base + d];
        }
        double mean = s * inv_d;
        double vs = 0.0;
        for (int d = 0; d < D_MODEL; d++) {
            double diff = in[base + d] - mean;
            vs = vs + diff * diff;
        }
        double inv_std = 1.0 / sqrt(vs * inv_d + LN_EPS);
        for (int d = 0; d < D_MODEL; d++) {
            out[base + d] = (in[base + d] - mean) * inv_std * w[go + d] + w[bo + d];
        }
    }
}

static void linear_proj(const double *in, double *out, const double *w, int wo, int bo, int d_in, int d_out,
                        int apply_gelu, int add_res) {
    for (int t = 0; t < T_ENC; t++) {
        int ib = t * d_in;
        int ob = t * d_out;
        for (int o = 0; o < d_out; o++) {
            int wb = wo + o * d_in;
            double acc = w[bo + o];
            for (int i = 0; i < d_in; i++) {
                acc = acc + in[ib + i] * w[wb + i];
            }
            if (apply_gelu) {
                acc = gelu(acc);
            }
            if (add_res) {
                out[ob + o] = out[ob + o] + acc;
            } else {
                out[ob + o] = acc;
            }
        }
    }
}

static void mhsa(const double *q, const double *k, const double *v, double *ctx) {
    double scores[T_ENC];
    for (int h = 0; h < N_HEADS; h++) {
        int h_off = h * D_HEAD;
        for (int i = 0; i < T_ENC; i++) {
            int qb = i * D_MODEL + h_off;
            double mx = -1.0e30;
            for (int j = 0; j < T_ENC; j++) {
                int kb = j * D_MODEL + h_off;
                double dot = 0.0;
                for (int d = 0; d < D_HEAD; d++) {
                    dot = dot + q[qb + d] * k[kb + d];
                }
                double sc = dot * ATTN_SCALE;
                scores[j] = sc;
                if (sc > mx) {
                    mx = sc;
                }
            }
            double esum = 0.0;
            for (int j = 0; j < T_ENC; j++) {
                double e = fast_exp(scores[j] - mx);
                scores[j] = e;
                esum = esum + e;
            }
            double inv_e = 1.0 / esum;
            int ob = i * D_MODEL + h_off;
            for (int d = 0; d < D_HEAD; d++) {
                double acc = 0.0;
                for (int j = 0; j < T_ENC; j++) {
                    acc = acc + (scores[j] * inv_e) * v[j * D_MODEL + h_off + d];
                }
                ctx[ob + d] = acc;
            }
        }
    }
}

static void encoder_layer(double *x, double *ln_buf, double *q, double *k, double *v, double *ctx,
                          double *ff_h, const double *w, int lo) {
    layernorm(x, ln_buf, w, lo + LO_LN1_G, lo + LO_LN1_B);
    linear_proj(ln_buf, q, w, lo + LO_WQ, lo + LO_BQ, D_MODEL, D_MODEL, 0, 0);
    linear_proj(ln_buf, k, w, lo + LO_WK, lo + LO_BK, D_MODEL, D_MODEL, 0, 0);
    linear_proj(ln_buf, v, w, lo + LO_WV, lo + LO_BV, D_MODEL, D_MODEL, 0, 0);
    mhsa(q, k, v, ctx);
    linear_proj(ctx, x, w, lo + LO_WO, lo + LO_BO, D_MODEL, D_MODEL, 0, 1);
    layernorm(x, ln_buf, w, lo + LO_LN2_G, lo + LO_LN2_B);
    linear_proj(ln_buf, ff_h, w, lo + LO_W1, lo + LO_B1, D_MODEL, D_FF, 1, 0);
    linear_proj(ff_h, x, w, lo + LO_W2, lo + LO_B2, D_FF, D_MODEL, 0, 1);
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || s[0] == '\0') {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        int d = (int)(unsigned char)s[i] - 48;
        if (d < 0 || d > 9 || acc > 100000LL) {
            return def_val;
        }
        acc = acc * 10LL + (int64_t)d;
    }
    if (acc > 0 && acc <= 1000000LL) {
        return (int)acc;
    }
    return def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int chunks = CHUNKS_PER_SCALE * scale;

    Tables *tb = (Tables *)calloc(1, sizeof(Tables));
    double *w = (double *)calloc(W_TOTAL, sizeof(double));
    double *pcm = (double *)calloc(PCM_LEN, sizeof(double));
    double *mel = (double *)calloc(N_MELS * N_FRAMES, sizeof(double));
    double *c1_out = (double *)calloc(D_MODEL * N_FRAMES, sizeof(double));
    double *x = (double *)calloc(T_ENC * D_MODEL, sizeof(double));
    double *ln_buf = (double *)calloc(T_ENC * D_MODEL, sizeof(double));
    double *q = (double *)calloc(T_ENC * D_MODEL, sizeof(double));
    double *k = (double *)calloc(T_ENC * D_MODEL, sizeof(double));
    double *v = (double *)calloc(T_ENC * D_MODEL, sizeof(double));
    double *ctx = (double *)calloc(T_ENC * D_MODEL, sizeof(double));
    double *ff_h = (double *)calloc(T_ENC * D_FF, sizeof(double));
    double *out = (double *)calloc(T_ENC * D_MODEL, sizeof(double));
    if (!tb || !w || !pcm || !mel || !c1_out || !x || !ln_buf || !q || !k || !v || !ctx || !ff_h || !out) {
        return 1;
    }

    init_tables(tb);
    init_weights(w);

    int64_t seed = 314159265LL;
    double mel_l2_sum = 0.0;
    double enc_l2_sum = 0.0;
    Hash64 h = {3421674724LL, 2216829733LL};

    for (int c = 0; c < chunks; c++) {
        seed = gen_pcm_chunk(pcm, seed, c);
        compute_log_mel(pcm, mel, tb);
        conv1d_gelu(mel, c1_out, w, W_C1_W, W_C1_B, N_MELS, D_MODEL, N_FRAMES, 1, 0, NULL);
        conv1d_gelu(c1_out, x, w, W_C2_W, W_C2_B, D_MODEL, D_MODEL, N_FRAMES, 2, 1, tb->pos_emb);
        encoder_layer(x, ln_buf, q, k, v, ctx, ff_h, w, W_L0);
        encoder_layer(x, ln_buf, q, k, v, ctx, ff_h, w, W_L1);
        layernorm(x, out, w, W_LNP_G, W_LNP_B);
        mel_l2_sum = mel_l2_sum + l2_norm(mel, N_MELS * N_FRAMES);
        enc_l2_sum = enc_l2_sum + l2_norm(out, T_ENC * D_MODEL);
        h = fnv64_range(h, mel, 0, N_MELS * N_FRAMES);
        h = fnv64_range(h, out, 0, T_ENC * D_MODEL);
    }

    double sum = 0.0;
    double mx = 0.0;
    for (int i = 0; i < T_ENC * D_MODEL; i++) {
        double val = out[i];
        double av = fabs_d(val);
        sum = sum + val;
        if (av > mx) {
            mx = av;
        }
    }

    printf("ml_whisper_mel_encoder scale=%d chunks=%d frames=%d n_fft=%d n_mels=%d d_model=%d layers=%d\n",
           scale, chunks, chunks * N_FRAMES, N_FFT, N_MELS, D_MODEL, N_LAYERS);
    printf("whisper mel_l2_e6=%lld enc_l2_e6=%lld enc_mean_e6=%lld enc_max_e6=%lld fnv64=%08llx%08llx\n",
           (long long)round_i64(mel_l2_sum * 1.0e6),
           (long long)round_i64(enc_l2_sum * 1.0e6),
           (long long)round_i64((sum / (double)(T_ENC * D_MODEL)) * 1.0e6),
           (long long)round_i64(mx * 1.0e6),
           (unsigned long long)(uint32_t)h.hi,
           (unsigned long long)(uint32_t)h.lo);

    free(out);
    free(ff_h);
    free(ctx);
    free(v);
    free(k);
    free(q);
    free(ln_buf);
    free(x);
    free(c1_out);
    free(mel);
    free(pcm);
    free(w);
    free(tb);
    return 0;
}
