/*
 * Whisper-Style Audio Mel-Filterbank DFT Spectrogram + Dual 1D Conv-GELU Stem
 * + Transformer Encoder Block (C99 bit-exact reference).
 *
 * Pipeline on deterministic 16 kHz multi-formant speech-like PCM chunks:
 *   1. Hann window + precomputed-twiddle 256-pt real DFT power spectrum (129 bins, 96 frames)
 *   2. 64-bin HTK triangular Mel filterbank + log10 dynamic-range clamping & normalization
 *   3. Dual 1D Conv-GELU stem: Conv1D(64->96, k=3, s=1) + GELU, Conv1D(96->96, k=3, s=2) + GELU
 *      + sinusoidal positional encoding (downsampling 96 -> 48 encoder frames)
 *   4. Pre-LN Multi-Head Self-Attention (d=96, h=6, dh=16) + Pre-LN GELU FFN (d_ff=192)
 *      + Post-LayerNorm
 *
 * Bit-exact IEEE-754 f64 parity with Pure Zed (`ml_whisper_mel_conv_enc.zed`).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    N_DFT = 256,
    N_BINS = 129,
    HOP = 128,
    N_FRAMES = 96,
    PCM_LEN = 12416,
    N_MELS = 64,
    D_MODEL = 96,
    T_ENC = 48,
    N_HEADS = 6,
    D_HEAD = 16,
    D_FF = 192,
    CHUNKS_PER_SCALE = 12,

    W_C1_W = 0,
    W_C1_B = 18432,
    W_C2_W = 18528,
    W_C2_B = 46176,
    W_LN1_G = 46272,
    W_LN1_B = 46368,
    W_WQ = 46464,
    W_BQ = 55680,
    W_WK = 55776,
    W_BK = 64992,
    W_WV = 65088,
    W_BV = 74304,
    W_WO = 74400,
    W_BO = 83616,
    W_LN2_G = 83712,
    W_LN2_B = 83808,
    W_FF1_W = 83904,
    W_FF1_B = 102336,
    W_FF2_W = 102528,
    W_FF2_B = 120960,
    W_LNF_G = 121056,
    W_LNF_B = 121152,
    W_TOTAL = 121248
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

typedef struct {
    double *win;
    double *dft_cos;
    double *dft_sin;
    double *mel_fb;
    int64_t *mel_lo;
    int64_t *mel_hi;
    double *pos_emb;
} Tables;

static int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5);
}

static int64_t floor_i64(double x) {
    int64_t k = (int64_t)x;
    return (double)k > x ? k - 1 : k;
}

static double fabs_d(double x) {
    return x < 0.0 ? 0.0 - x : x;
}

static double max_d(double a, double b) {
    return a > b ? a : b;
}

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static double sqrt_d(double x) {
    if (x <= 0.0) {
        return 0.0;
    }
    double m = x;
    double sc = 1.0;
    while (m >= 2.0) {
        m = m * 0.25;
        sc = sc * 2.0;
    }
    while (m < 0.5) {
        m = m * 4.0;
        sc = sc * 0.5;
    }
    double y = 0.5 * (m + 1.0);
    for (int i = 0; i < 8; i++) {
        y = 0.5 * (y + m / y);
    }
    return y * sc;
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
    int64_t e = k >= 0 ? k : 0 - k;
    double base = k >= 0 ? 2.0 : 0.5;
    double acc = 1.0;
    while (e > 0) {
        if ((e & 1LL) != 0) {
            acc = acc * base;
        }
        e = e >> 1;
        if (e > 0) {
            base = base * base;
        }
    }
    return p * acc;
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

static double fast_sin(double x) {
    int64_t q = floor_i64((x + PI_VAL) / TWO_PI);
    double r = x - (double)q * TWO_PI;
    double a = r > HALF_PI ? PI_VAL - r : (r < 0.0 - HALF_PI ? 0.0 - PI_VAL - r : r);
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
    double e2 = fast_exp(-2.0 * az);
    double t = (1.0 - e2) / (1.0 + e2);
    double th = z >= 0.0 ? t : 0.0 - t;
    return 0.5 * x * (1.0 + th);
}

static double hz_to_mel(double hz) {
    return 2595.0 * fast_log10(1.0 + hz / 700.0);
}

static double mel_to_hz(double mel) {
    return 700.0 * (fast_exp((mel / 2595.0) * LN10_VAL) - 1.0);
}

static Tables init_tables(void) {
    Tables tb;
    tb.win = (double *)calloc((size_t)N_DFT, sizeof(double));
    tb.dft_cos = (double *)calloc((size_t)(N_BINS * N_DFT), sizeof(double));
    tb.dft_sin = (double *)calloc((size_t)(N_BINS * N_DFT), sizeof(double));
    tb.mel_fb = (double *)calloc((size_t)(N_MELS * N_BINS), sizeof(double));
    tb.mel_lo = (int64_t *)calloc((size_t)N_MELS, sizeof(int64_t));
    tb.mel_hi = (int64_t *)calloc((size_t)N_MELS, sizeof(int64_t));
    tb.pos_emb = (double *)calloc((size_t)(T_ENC * D_MODEL), sizeof(double));

    for (int n = 0; n < N_DFT; n++) {
        tb.win[n] = 0.5 * (1.0 - fast_cos(TWO_PI * (double)n / (double)N_DFT));
    }
    for (int k = 0; k < N_BINS; k++) {
        double w_k = TWO_PI * (double)k / (double)N_DFT;
        int base = k * N_DFT;
        for (int n = 0; n < N_DFT; n++) {
            double ang = w_k * (double)n;
            tb.dft_cos[base + n] = fast_cos(ang);
            tb.dft_sin[base + n] = fast_sin(ang);
        }
    }

    double m_lo = hz_to_mel(0.0);
    double m_hi = hz_to_mel(SR_HZ * 0.5);
    double pts[N_MELS + 2];
    for (int i = 0; i < N_MELS + 2; i++) {
        double m = m_lo + (m_hi - m_lo) * (double)i / (double)(N_MELS + 1);
        pts[i] = mel_to_hz(m);
    }
    for (int m = 0; m < N_MELS; m++) {
        double f_l = pts[m];
        double f_c = pts[m + 1];
        double f_r = pts[m + 2];
        double norm = 2.0 / max_d(f_r - f_l, 1.0);
        int64_t lo = N_BINS;
        int64_t hi = 0;
        for (int k = 0; k < N_BINS; k++) {
            double fk = (double)k * SR_HZ / (double)N_DFT;
            double wt = 0.0;
            if (fk > f_l && fk <= f_c) {
                wt = (fk - f_l) / max_d(f_c - f_l, 1.0e-9) * norm;
            } else if (fk > f_c && fk < f_r) {
                wt = (f_r - fk) / max_d(f_r - f_c, 1.0e-9) * norm;
            }
            tb.mel_fb[m * N_BINS + k] = wt;
            if (wt > 0.0) {
                if (k < lo) {
                    lo = k;
                }
                if (k + 1 > hi) {
                    hi = k + 1;
                }
            }
        }
        tb.mel_lo[m] = lo < hi ? lo : 0;
        tb.mel_hi[m] = lo < hi ? hi : 0;
    }

    double half_d = (double)(D_MODEL / 2);
    for (int t = 0; t < T_ENC; t++) {
        for (int i = 0; i < D_MODEL / 2; i++) {
            double inv_f = fast_exp(-LN10_VAL * 4.0 * (double)i / half_d);
            double ang = (double)t * inv_f;
            tb.pos_emb[t * D_MODEL + 2 * i] = fast_sin(ang);
            tb.pos_emb[t * D_MODEL + 2 * i + 1] = fast_cos(ang);
        }
    }
    return tb;
}

static double *init_weights(void) {
    double *w = (double *)calloc((size_t)W_TOTAL, sizeof(double));
    int64_t s = 135792468;
    for (int i = 0; i < W_TOTAL; i++) {
        s = lcg_next(s);
        double u = (double)s / 1073741824.0 - 1.0;
        w[i] = u * 0.08;
    }
    for (int i = 0; i < D_MODEL; i++) {
        w[W_LN1_G + i] = 1.0 + w[W_LN1_G + i] * 0.1;
        w[W_LN1_B + i] = w[W_LN1_B + i] * 0.05;
        w[W_LN2_G + i] = 1.0 + w[W_LN2_G + i] * 0.1;
        w[W_LN2_B + i] = w[W_LN2_B + i] * 0.05;
        w[W_LNF_G + i] = 1.0 + w[W_LNF_G + i] * 0.1;
        w[W_LNF_B + i] = w[W_LNF_B + i] * 0.05;
    }
    return w;
}

static int64_t gen_pcm_chunk(double *pcm, int64_t seed, int chunk_idx) {
    double f0 = 110.0 + (double)(chunk_idx % 7) * 18.5;
    double f1 = 520.0 + (double)((chunk_idx * 3) % 5) * 95.0;
    double f2 = 1480.0 + (double)((chunk_idx * 5) % 6) * 140.0;
    double f3 = 2650.0 + (double)((chunk_idx * 2) % 4) * 110.0;
    int64_t s = seed;
    for (int i = 0; i < PCM_LEN; i++) {
        s = lcg_next(s);
        double t = (double)i / SR_HZ;
        double env = 0.55 + 0.45 * fast_sin(TWO_PI * 2.5 * t + (double)chunk_idx * 0.4);
        double sig = 0.42 * fast_sin(TWO_PI * f0 * t)
            + 0.28 * fast_sin(TWO_PI * f1 * t + 0.3)
            + 0.18 * fast_sin(TWO_PI * f2 * t + 0.7)
            + 0.10 * fast_sin(TWO_PI * f3 * t + 1.1);
        double noise = ((double)s / 1073741824.0 - 1.0) * 0.03;
        pcm[i] = env * sig + noise;
    }
    return s;
}

static void compute_log_mel_dft(const double *pcm, double *mel, double *wbuf, double *pwr, const Tables *tb) {
    double max_log = -1.0e9;
    for (int f = 0; f < N_FRAMES; f++) {
        int off = f * HOP;
        for (int n = 0; n < N_DFT; n++) {
            wbuf[n] = pcm[off + n] * tb->win[n];
        }
        for (int k = 0; k < N_BINS; k++) {
            int base = k * N_DFT;
            double re = 0.0;
            double im = 0.0;
            for (int n = 0; n < N_DFT; n++) {
                double x = wbuf[n];
                re = re + x * tb->dft_cos[base + n];
                im = im - x * tb->dft_sin[base + n];
            }
            pwr[k] = re * re + im * im;
        }
        for (int m = 0; m < N_MELS; m++) {
            int64_t lo = tb->mel_lo[m];
            int64_t hi = tb->mel_hi[m];
            double e = 0.0;
            for (int64_t k = lo; k < hi; k++) {
                e = e + tb->mel_fb[m * N_BINS + k] * pwr[k];
            }
            double lv = fast_log10(max_d(e, MEL_FLOOR));
            mel[m * N_FRAMES + f] = lv;
            if (lv > max_log) {
                max_log = lv;
            }
        }
    }
    double floor_val = max_log - 8.0;
    for (int i = 0; i < N_MELS * N_FRAMES; i++) {
        double v = max_d(mel[i], floor_val);
        mel[i] = (v + 4.0) * 0.25;
    }
}

static void conv1d_gelu(
    const double *inp,
    double *out,
    const double *w,
    int w_off,
    int b_off,
    int c_in,
    int c_out,
    int t_in,
    int stride,
    int add_pos,
    const double *pos_emb
) {
    int t_out = t_in / stride;
    for (int oc = 0; oc < c_out; oc++) {
        double bias = w[b_off + oc];
        int oc_w = w_off + oc * c_in * 3;
        for (int to = 0; to < t_out; to++) {
            int tc = to * stride;
            double acc = bias;
            for (int ic = 0; ic < c_in; ic++) {
                int iw = oc_w + ic * 3;
                int ib = ic * t_in;
                if (tc > 0) {
                    acc = acc + inp[ib + tc - 1] * w[iw];
                }
                acc = acc + inp[ib + tc] * w[iw + 1];
                if (tc + 1 < t_in) {
                    acc = acc + inp[ib + tc + 1] * w[iw + 2];
                }
            }
            double val = gelu(acc);
            if (add_pos != 0) {
                out[to * c_out + oc] = val + pos_emb[to * c_out + oc];
            } else {
                out[oc * t_out + to] = val;
            }
        }
    }
}

static void layernorm(const double *inp, double *out, const double *w, int g_off, int b_off) {
    double inv_d = 1.0 / (double)D_MODEL;
    for (int t = 0; t < T_ENC; t++) {
        int base = t * D_MODEL;
        double sum = 0.0;
        for (int d = 0; d < D_MODEL; d++) {
            sum = sum + inp[base + d];
        }
        double mean = sum * inv_d;
        double vs = 0.0;
        for (int d = 0; d < D_MODEL; d++) {
            double diff = inp[base + d] - mean;
            vs = vs + diff * diff;
        }
        double inv_std = 1.0 / sqrt_d(vs * inv_d + LN_EPS);
        for (int d = 0; d < D_MODEL; d++) {
            double n = (inp[base + d] - mean) * inv_std;
            out[base + d] = n * w[g_off + d] + w[b_off + d];
        }
    }
}

static void linear_proj(
    const double *inp,
    double *out,
    const double *w,
    int w_off,
    int b_off,
    int d_in,
    int d_out,
    int use_gelu
) {
    for (int t = 0; t < T_ENC; t++) {
        int ib = t * d_in;
        int ob = t * d_out;
        for (int o = 0; o < d_out; o++) {
            int wb = w_off + o * d_in;
            double acc = w[b_off + o];
            for (int i = 0; i < d_in; i++) {
                acc = acc + inp[ib + i] * w[wb + i];
            }
            out[ob + o] = use_gelu != 0 ? gelu(acc) : acc;
        }
    }
}

static void mhsa_core(const double *q, const double *k, const double *v, double *ctx, double *scores) {
    for (int h = 0; h < N_HEADS; h++) {
        int hd = h * D_HEAD;
        for (int tq = 0; tq < T_ENC; tq++) {
            int qb = tq * D_MODEL + hd;
            double mx = -1.0e9;
            for (int tk = 0; tk < T_ENC; tk++) {
                int kb = tk * D_MODEL + hd;
                double dot = 0.0;
                for (int d = 0; d < D_HEAD; d++) {
                    dot = dot + q[qb + d] * k[kb + d];
                }
                double sc = dot * ATTN_SCALE;
                scores[tk] = sc;
                if (sc > mx) {
                    mx = sc;
                }
            }
            double sum_e = 0.0;
            for (int tk = 0; tk < T_ENC; tk++) {
                double ev = fast_exp(scores[tk] - mx);
                scores[tk] = ev;
                sum_e = sum_e + ev;
            }
            double inv_s = 1.0 / sum_e;
            for (int d = 0; d < D_HEAD; d++) {
                double acc = 0.0;
                for (int tk = 0; tk < T_ENC; tk++) {
                    acc = acc + (scores[tk] * inv_s) * v[tk * D_MODEL + hd + d];
                }
                ctx[qb + d] = acc;
            }
        }
    }
}

static void encoder_block(
    double *x,
    double *ln_b,
    double *q,
    double *k,
    double *v,
    double *ctx,
    double *proj,
    double *ff_h,
    double *scores,
    const double *w
) {
    layernorm(x, ln_b, w, W_LN1_G, W_LN1_B);
    linear_proj(ln_b, q, w, W_WQ, W_BQ, D_MODEL, D_MODEL, 0);
    linear_proj(ln_b, k, w, W_WK, W_BK, D_MODEL, D_MODEL, 0);
    linear_proj(ln_b, v, w, W_WV, W_BV, D_MODEL, D_MODEL, 0);
    mhsa_core(q, k, v, ctx, scores);
    linear_proj(ctx, proj, w, W_WO, W_BO, D_MODEL, D_MODEL, 0);
    for (int i = 0; i < T_ENC * D_MODEL; i++) {
        x[i] = x[i] + proj[i];
    }
    layernorm(x, ln_b, w, W_LN2_G, W_LN2_B);
    linear_proj(ln_b, ff_h, w, W_FF1_W, W_FF1_B, D_MODEL, D_FF, 1);
    linear_proj(ff_h, proj, w, W_FF2_W, W_FF2_B, D_FF, D_MODEL, 0);
    for (int i = 0; i < T_ENC * D_MODEL; i++) {
        x[i] = x[i] + proj[i];
    }
}

static double l2_norm(const double *a, int n) {
    double s = 0.0;
    for (int i = 0; i < n; i++) {
        s = s + a[i] * a[i];
    }
    return sqrt_d(s);
}

static void fnv64_byte(uint64_t *hi, uint64_t *lo, uint64_t b) {
    uint64_t xlo = (*lo) ^ (b & 255ULL);
    uint64_t prod_lo = xlo * 435ULL;
    uint64_t nlo = prod_lo & 4294967295ULL;
    uint64_t carry = prod_lo >> 32;
    uint64_t nhi = ((*hi) * 435ULL + xlo * 256ULL + carry) & 4294967295ULL;
    *hi = nhi;
    *lo = nlo;
}

static void fnv64_range(uint64_t *hi, uint64_t *lo, const double *a, int n) {
    for (int i = 0; i < n; i++) {
        int64_t q = round_i64(a[i] * 1.0e6);
        uint64_t u = (uint64_t)q;
        fnv64_byte(hi, lo, u & 255ULL);
        fnv64_byte(hi, lo, (u >> 8) & 255ULL);
        fnv64_byte(hi, lo, (u >> 16) & 255ULL);
        fnv64_byte(hi, lo, (u >> 24) & 255ULL);
    }
}

static int parse_pos_int(const char *s, int def_val) {
    int64_t acc = 0;
    int ok = s[0] != '\0';
    for (int i = 0; s[i] != '\0' && ok; i++) {
        int c = (unsigned char)s[i];
        if (c >= 48 && c <= 57 && acc <= 100000) {
            acc = acc * 10 + (c - 48);
        } else {
            ok = 0;
        }
    }
    return (ok && acc > 0 && acc <= 1000000) ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = argc > 1 ? parse_pos_int(argv[1], 1) : 1;
    int chunks = CHUNKS_PER_SCALE * scale;
    Tables tb = init_tables();
    double *w = init_weights();

    double *pcm = (double *)calloc((size_t)PCM_LEN, sizeof(double));
    double *wbuf = (double *)calloc((size_t)N_DFT, sizeof(double));
    double *pwr = (double *)calloc((size_t)N_BINS, sizeof(double));
    double *mel = (double *)calloc((size_t)(N_MELS * N_FRAMES), sizeof(double));
    double *c1 = (double *)calloc((size_t)(D_MODEL * N_FRAMES), sizeof(double));
    double *x = (double *)calloc((size_t)(T_ENC * D_MODEL), sizeof(double));
    double *ln_b = (double *)calloc((size_t)(T_ENC * D_MODEL), sizeof(double));
    double *q = (double *)calloc((size_t)(T_ENC * D_MODEL), sizeof(double));
    double *k = (double *)calloc((size_t)(T_ENC * D_MODEL), sizeof(double));
    double *v = (double *)calloc((size_t)(T_ENC * D_MODEL), sizeof(double));
    double *ctx = (double *)calloc((size_t)(T_ENC * D_MODEL), sizeof(double));
    double *proj = (double *)calloc((size_t)(T_ENC * D_MODEL), sizeof(double));
    double *ff_h = (double *)calloc((size_t)(T_ENC * D_FF), sizeof(double));
    double *scores = (double *)calloc((size_t)T_ENC, sizeof(double));
    double *out = (double *)calloc((size_t)(T_ENC * D_MODEL), sizeof(double));

    int64_t seed = 271828182;
    double mel_l2 = 0.0;
    double stem_l2 = 0.0;
    double enc_l2 = 0.0;
    uint64_t h_hi = 3421674724ULL;
    uint64_t h_lo = 2216829733ULL;

    for (int c = 0; c < chunks; c++) {
        seed = gen_pcm_chunk(pcm, seed, c);
        compute_log_mel_dft(pcm, mel, wbuf, pwr, &tb);
        conv1d_gelu(mel, c1, w, W_C1_W, W_C1_B, N_MELS, D_MODEL, N_FRAMES, 1, 0, tb.pos_emb);
        conv1d_gelu(c1, x, w, W_C2_W, W_C2_B, D_MODEL, D_MODEL, N_FRAMES, 2, 1, tb.pos_emb);
        stem_l2 = stem_l2 + l2_norm(x, T_ENC * D_MODEL);
        fnv64_range(&h_hi, &h_lo, mel, N_MELS * N_FRAMES);
        fnv64_range(&h_hi, &h_lo, x, T_ENC * D_MODEL);
        encoder_block(x, ln_b, q, k, v, ctx, proj, ff_h, scores, w);
        layernorm(x, out, w, W_LNF_G, W_LNF_B);
        mel_l2 = mel_l2 + l2_norm(mel, N_MELS * N_FRAMES);
        enc_l2 = enc_l2 + l2_norm(out, T_ENC * D_MODEL);
        fnv64_range(&h_hi, &h_lo, out, T_ENC * D_MODEL);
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

    printf(
        "ml_whisper_mel_conv_enc scale=%d chunks=%d frames=%d n_dft=%d n_mels=%d d_model=%d t_enc=%d\n"
        "metrics mel_l2_e6=%lld stem_l2_e6=%lld enc_l2_e6=%lld enc_mean_e6=%lld enc_max_e6=%lld "
        "fnv64=%08llx%08llx\n",
        scale,
        chunks,
        chunks * N_FRAMES,
        N_DFT,
        N_MELS,
        D_MODEL,
        T_ENC,
        (long long)round_i64(mel_l2 * 1.0e6),
        (long long)round_i64(stem_l2 * 1.0e6),
        (long long)round_i64(enc_l2 * 1.0e6),
        (long long)round_i64(sum / (double)(T_ENC * D_MODEL) * 1.0e6),
        (long long)round_i64(mx * 1.0e6),
        (unsigned long long)h_hi,
        (unsigned long long)h_lo
    );

    free(tb.win);
    free(tb.dft_cos);
    free(tb.dft_sin);
    free(tb.mel_fb);
    free(tb.mel_lo);
    free(tb.mel_hi);
    free(tb.pos_emb);
    free(w);
    free(pcm);
    free(wbuf);
    free(pwr);
    free(mel);
    free(c1);
    free(x);
    free(ln_b);
    free(q);
    free(k);
    free(v);
    free(ctx);
    free(proj);
    free(ff_h);
    free(scores);
    free(out);
    return 0;
}
