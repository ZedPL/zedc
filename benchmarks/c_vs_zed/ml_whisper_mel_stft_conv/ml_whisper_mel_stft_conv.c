/* Whisper-Style Audio Preprocessing: Hann-Windowed Radix-2 STFT + Triangular Mel Filterbank
 * + Log-Compression + 2-Layer 1D Conv Stem (C99 Reference).
 *
 * Bit-exact C99 counterpart to `ml_whisper_mel_stft_conv.zed` (`-ffp-contract=off`).
 */

#include <inttypes.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    N_FFT = 512,
    LOG2_FFT = 9,
    HALF_FFT = 256,
    N_BINS = 257,
    HOP_LEN = 160,
    N_FRAMES = 160,
    PCM_LEN = (N_FRAMES - 1) * HOP_LEN + N_FFT,
    N_MELS = 80,
    MEL_LEN = N_MELS * N_FRAMES,
    C_HIDDEN = 64,
    C_OUT = 64,
    T_OUT = 80,
    C1_LEN = C_HIDDEN * N_FRAMES,
    STEM_LEN = C_OUT * T_OUT,
    CHUNKS_PER_SCALE = 12,
    W_C1_W = 0,
    W_C1_B = 15360,
    W_C2_W = 15424,
    W_C2_B = 27712,
    W_TOTAL = 27776
};

static const double SR_HZ = 16000.0;
static const double PI_VAL = 3.141592653589793;
static const double TWO_PI = 6.283185307179586;
static const double HALF_PI = 1.5707963267948966;
static const double LN2_VAL = 0.6931471805599453;
static const double INV_LN10 = 0.4342944819032518;
static const double SQRT_2_OVER_PI = 0.7978845608028654;
static const double MEL_FLOOR = 1.0e-10;
static const double SLANEY_F_SP = 200.0 / 3.0;
static const double SLANEY_MIN_LOG_HZ = 1000.0;
static const double SLANEY_MIN_LOG_MEL = 15.0;
static const double SLANEY_LOGSTEP = 0.06875177742094912;

typedef struct {
    double win[N_FFT];
    int bitrev[N_FFT];
    double tw_re[HALF_FFT];
    double tw_im[HALF_FFT];
    double mel_fb[N_MELS * N_BINS];
    int mel_lo[N_MELS];
    int mel_hi[N_MELS];
} Tables;

typedef struct {
    int64_t hi;
    int64_t lo;
} Hash64;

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
    double r = (x - (double)k * (2977044471.0 / 4294967296.0))
               - (double)k * 1.9082149292705877e-10;
    double p1 = 1.0 / 362880.0
                + r * (1.0 / 3628800.0 + r * (1.0 / 39916800.0 + r * (1.0 / 479001600.0)));
    double p2 = 1.0 / 120.0
                + r * (1.0 / 720.0 + r * (1.0 / 5040.0 + r * (1.0 / 40320.0 + r * p1)));
    double p = 1.0 + r * (1.0 + r * (0.5 + r * (1.0 / 6.0 + r * (1.0 / 24.0 + r * p2))));
    int64_t e = (k >= 0) ? k : (0 - k);
    double base = (k >= 0) ? 2.0 : 0.5;
    double acc = 1.0;
    while (e > 0) {
        if ((e & 1LL) != 0LL) {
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

static double hz_to_mel(double hz) {
    if (hz < SLANEY_MIN_LOG_HZ) {
        return hz / SLANEY_F_SP;
    }
    return SLANEY_MIN_LOG_MEL + fast_ln(hz / SLANEY_MIN_LOG_HZ) / SLANEY_LOGSTEP;
}

static double mel_to_hz(double mel) {
    if (mel < SLANEY_MIN_LOG_MEL) {
        return mel * SLANEY_F_SP;
    }
    return SLANEY_MIN_LOG_HZ * fast_exp((mel - SLANEY_MIN_LOG_MEL) * SLANEY_LOGSTEP);
}

static Hash64 fnv64_range(Hash64 h, const double *a, int len) {
    int64_t hi = h.hi;
    int64_t lo = h.lo;
    for (int i = 0; i < len; i++) {
        double x = a[i];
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
    for (int k = 0; k < HALF_FFT; k++) {
        double ang = (0.0 - TWO_PI) * (double)k / (double)N_FFT;
        tb->tw_re[k] = fast_cos(ang);
        tb->tw_im[k] = fast_sin(ang);
    }

    double mel_min = hz_to_mel(0.0);
    double mel_max = hz_to_mel(SR_HZ * 0.5);
    double hz_pts[N_MELS + 2];
    for (int m = 0; m < N_MELS + 2; m++) {
        double mv = mel_min + (mel_max - mel_min) * (double)m / (double)(N_MELS + 1);
        hz_pts[m] = mel_to_hz(mv);
    }

    for (int m = 0; m < N_MELS; m++) {
        double f_lo = hz_pts[m];
        double f_mid = hz_pts[m + 1];
        double f_hi = hz_pts[m + 2];
        double enorm = 2.0 / (f_hi - f_lo);
        int lo_k = N_BINS;
        int hi_k = 0;
        for (int k = 0; k < N_BINS; k++) {
            double fk = SR_HZ * (double)k / (double)N_FFT;
            double wt = 0.0;
            if (fk >= f_lo && fk <= f_mid && f_mid > f_lo) {
                wt = ((fk - f_lo) / (f_mid - f_lo)) * enorm;
            } else if (fk > f_mid && fk <= f_hi && f_hi > f_mid) {
                wt = ((f_hi - fk) / (f_hi - f_mid)) * enorm;
            }
            tb->mel_fb[m * N_BINS + k] = wt;
            if (wt > 0.0) {
                if (k < lo_k) {
                    lo_k = k;
                }
                if (k + 1 > hi_k) {
                    hi_k = k + 1;
                }
            }
        }
        if (lo_k >= hi_k) {
            lo_k = 0;
            hi_k = 0;
        }
        tb->mel_lo[m] = lo_k;
        tb->mel_hi[m] = hi_k;
    }
}

static int64_t fill_weights(double *w, int off, int len, int64_t seed, double sc) {
    int64_t s = seed;
    for (int i = 0; i < len; i++) {
        s = lcg_next(s);
        w[off + i] = (double)((s % 2001LL) - 1000LL) * 0.001 * sc;
    }
    return s;
}

static void init_weights(double *w) {
    int64_t s = 123456789LL;
    s = fill_weights(w, W_C1_W, C_HIDDEN * N_MELS * 3, s, 0.08);
    s = fill_weights(w, W_C1_B, C_HIDDEN, s, 0.01);
    s = fill_weights(w, W_C2_W, C_OUT * C_HIDDEN * 3, s, 0.09);
    (void)fill_weights(w, W_C2_B, C_OUT, s, 0.01);
}

static int64_t gen_pcm_chunk(double *pcm, int64_t seed, int chunk_idx) {
    int64_t s = seed;
    double f0 = 110.0 + (double)((chunk_idx * 29) % 140);
    double f1 = 480.0 + (double)((chunk_idx * 97) % 620);
    double f2 = 1450.0 + (double)((chunk_idx * 173) % 1100);
    double w0 = TWO_PI * f0 / SR_HZ;
    double w1 = TWO_PI * f1 / SR_HZ;
    double w2 = TWO_PI * f2 / SR_HZ;
    double w_env = TWO_PI * (2.5 + (double)(chunk_idx % 5) * 0.7) / SR_HZ;
    for (int i = 0; i < PCM_LEN; i++) {
        s = lcg_next(s);
        double noise = (double)((s % 2001LL) - 1000LL) * 0.00004;
        double fi = (double)i;
        double env = 0.55 + 0.45 * fast_sin(w_env * fi);
        double sig = 0.45 * fast_sin(w0 * fi)
                     + 0.30 * fast_sin(w1 * fi)
                     + 0.18 * fast_sin(w2 * fi);
        pcm[i] = env * sig + noise;
    }
    return s;
}

static void compute_log_mel(
    const double *pcm,
    double *mel,
    double *re,
    double *im,
    double *pow_spec,
    const Tables *tb
) {
    for (int f = 0; f < N_FRAMES; f++) {
        int base = f * HOP_LEN;
        for (int n = 0; n < N_FFT; n++) {
            int br = tb->bitrev[n];
            re[br] = pcm[base + n] * tb->win[n];
            im[br] = 0.0;
        }
        int half = 1;
        int step = HALF_FFT;
        for (int stage = 0; stage < LOG2_FFT; stage++) {
            int span = half << 1;
            for (int start = 0; start < N_FFT; start += span) {
                for (int j = 0; j < half; j++) {
                    int tw_idx = j * step;
                    double wr = tb->tw_re[tw_idx];
                    double wi = tb->tw_im[tw_idx];
                    int i0 = start + j;
                    int i1 = i0 + half;
                    double xr = re[i1];
                    double xi = im[i1];
                    double tr = wr * xr - wi * xi;
                    double ti = wr * xi + wi * xr;
                    double ur = re[i0];
                    double ui = im[i0];
                    re[i0] = ur + tr;
                    im[i0] = ui + ti;
                    re[i1] = ur - tr;
                    im[i1] = ui - ti;
                }
            }
            half = span;
            step = step >> 1;
        }
        for (int k = 0; k < N_BINS; k++) {
            double r = re[k];
            double q = im[k];
            pow_spec[k] = r * r + q * q;
        }
        for (int m = 0; m < N_MELS; m++) {
            int lo_k = tb->mel_lo[m];
            int hi_k = tb->mel_hi[m];
            int row = m * N_BINS;
            double acc = 0.0;
            for (int k = lo_k; k < hi_k; k++) {
                acc = acc + tb->mel_fb[row + k] * pow_spec[k];
            }
            mel[m * N_FRAMES + f] = acc;
        }
    }

    double max_log = -100.0;
    for (int i = 0; i < MEL_LEN; i++) {
        double v = fast_log10(max_d(mel[i], MEL_FLOOR));
        mel[i] = v;
        if (v > max_log) {
            max_log = v;
        }
    }
    double floor_lim = max_log - 8.0;
    for (int i = 0; i < MEL_LEN; i++) {
        double clamped = max_d(mel[i], floor_lim);
        mel[i] = (clamped + 4.0) * 0.25;
    }
}

static void conv1d_gelu(
    const double *in_buf,
    double *out_buf,
    const double *w,
    int w_off,
    int b_off,
    int c_in,
    int c_out,
    int t_in,
    int stride
) {
    int t_out = t_in / stride;
    for (int oc = 0; oc < c_out; oc++) {
        double bias = w[b_off + oc];
        int w_oc = w_off + oc * c_in * 3;
        int out_row = oc * t_out;
        for (int t = 0; t < t_out; t++) {
            int tc = t * stride;
            double acc = bias;
            for (int ic = 0; ic < c_in; ic++) {
                int in_row = ic * t_in;
                int wk = w_oc + ic * 3;
                if (tc > 0) {
                    acc = acc + in_buf[in_row + tc - 1] * w[wk];
                }
                acc = acc + in_buf[in_row + tc] * w[wk + 1];
                if (tc + 1 < t_in) {
                    acc = acc + in_buf[in_row + tc + 1] * w[wk + 2];
                }
            }
            out_buf[out_row + t] = gelu(acc);
        }
    }
}

static int parse_pos_int(const char *s) {
    if (!s || !s[0]) {
        return 0;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        int d = (int)s[i] - 48;
        if (d < 0 || d > 9 || acc > 1000000LL) {
            return 0;
        }
        acc = acc * 10LL + (int64_t)d;
    }
    if (acc > 0 && acc <= 1000000LL) {
        return (int)acc;
    }
    return 0;
}

static int parse_scale(int argc, char **argv) {
    for (int i = 1; i + 1 < argc; i++) {
        if (argv[i][0] == '-' && argv[i][1] == '-' && argv[i][2] == 's'
            && argv[i][3] == 'c' && argv[i][4] == 'a' && argv[i][5] == 'l'
            && argv[i][6] == 'e' && argv[i][7] == '\0') {
            int v = parse_pos_int(argv[i + 1]);
            return (v > 0) ? v : 1;
        }
    }
    if (argc > 1) {
        int v = parse_pos_int(argv[1]);
        if (v > 0) {
            return v;
        }
    }
    return 1;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    int chunks = CHUNKS_PER_SCALE * scale;

    Tables *tb = (Tables *)calloc(1, sizeof(Tables));
    double *w = (double *)calloc(W_TOTAL, sizeof(double));
    double *pcm = (double *)calloc(PCM_LEN, sizeof(double));
    double *re = (double *)calloc(N_FFT, sizeof(double));
    double *im = (double *)calloc(N_FFT, sizeof(double));
    double *pow_spec = (double *)calloc(N_BINS, sizeof(double));
    double *mel = (double *)calloc(MEL_LEN, sizeof(double));
    double *c1 = (double *)calloc(C1_LEN, sizeof(double));
    double *stem = (double *)calloc(STEM_LEN, sizeof(double));
    if (!tb || !w || !pcm || !re || !im || !pow_spec || !mel || !c1 || !stem) {
        free(stem);
        free(c1);
        free(mel);
        free(pow_spec);
        free(im);
        free(re);
        free(pcm);
        free(w);
        free(tb);
        return 1;
    }

    init_tables(tb);
    init_weights(w);

    int64_t seed = 314159265LL;
    double mel_l2_sum = 0.0;
    double stem_l2_sum = 0.0;
    Hash64 h = {3421674724LL, 2216829733LL};

    for (int c = 0; c < chunks; c++) {
        seed = gen_pcm_chunk(pcm, seed, c);
        compute_log_mel(pcm, mel, re, im, pow_spec, tb);
        conv1d_gelu(mel, c1, w, W_C1_W, W_C1_B, N_MELS, C_HIDDEN, N_FRAMES, 1);
        conv1d_gelu(c1, stem, w, W_C2_W, W_C2_B, C_HIDDEN, C_OUT, N_FRAMES, 2);
        mel_l2_sum = mel_l2_sum + l2_norm(mel, MEL_LEN);
        stem_l2_sum = stem_l2_sum + l2_norm(stem, STEM_LEN);
        h = fnv64_range(h, mel, MEL_LEN);
        h = fnv64_range(h, stem, STEM_LEN);
    }

    double sum = 0.0;
    double mx = 0.0;
    for (int i = 0; i < STEM_LEN; i++) {
        double val = stem[i];
        double av = fabs_d(val);
        sum = sum + val;
        if (av > mx) {
            mx = av;
        }
    }

    printf(
        "ml_whisper_mel_stft_conv scale=%d chunks=%d frames=%d n_fft=%d n_mels=%d c_out=%d t_out=%d\n",
        scale,
        chunks,
        chunks * N_FRAMES,
        N_FFT,
        N_MELS,
        C_OUT,
        T_OUT
    );
    printf(
        "whisper_stem mel_l2_e6=%" PRId64 " stem_l2_e6=%" PRId64
        " stem_mean_e6=%" PRId64 " stem_max_e6=%" PRId64
        " fnv64=%08" PRIx32 "%08" PRIx32 "\n",
        round_i64(mel_l2_sum * 1.0e6),
        round_i64(stem_l2_sum * 1.0e6),
        round_i64((sum / (double)STEM_LEN) * 1.0e6),
        round_i64(mx * 1.0e6),
        (uint32_t)h.hi,
        (uint32_t)h.lo
    );

    free(stem);
    free(c1);
    free(mel);
    free(pow_spec);
    free(im);
    free(re);
    free(pcm);
    free(w);
    free(tb);
    return 0;
}
