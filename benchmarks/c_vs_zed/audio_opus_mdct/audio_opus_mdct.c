/* Deterministic CELT/Opus IMDCT/MDCT + PVQ Band Coding + Pitch Prefilter Benchmark (C99). */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define N_BINS 256
#define N_WIN 512
#define N_FFT 128
#define HIST_LEN 128
#define PITCH_MIN 24
#define PITCH_MAX 112
#define N_BANDS 16
#define FRAMES_PER_SCALE 256

#define PI_VAL 3.14159265358979323846
#define TWO_PI 6.28318530717958647692
#define HALF_PI 1.57079632679489661923

static const int BAND_OFF[N_BANDS + 1] = {
    0, 4, 8, 12, 16, 24, 32, 40, 48, 60, 72, 88, 104, 128, 160, 208, 256
};

static const int BAND_BASE_K[N_BANDS] = {
    14, 14, 14, 14, 16, 16, 16, 14, 14, 12, 12, 10, 10, 8, 8, 6
};

static inline double abs_f64(double x) {
    return x < 0.0 ? (0.0 - x) : x;
}

static inline int64_t quant_round(double x, double sc) {
    double v = x * sc;
    return (int64_t)(v >= 0.0 ? (v + 0.5) : (v - 0.5));
}

static inline uint32_t lcg_next(uint32_t s) {
    return (uint32_t)((((uint64_t)(s & 0x7fffffffU) * 1103515245ULL) + 12345ULL) & 0x7fffffffULL);
}

static inline uint64_t fnv64_byte(uint64_t h, uint32_t b) {
    h ^= (uint64_t)(b & 0xffU);
    return h * 1099511628211ULL;
}

static inline uint64_t fnv64_u32(uint64_t h, uint32_t v) {
    h = fnv64_byte(h, v);
    h = fnv64_byte(h, v >> 8);
    h = fnv64_byte(h, v >> 16);
    h = fnv64_byte(h, v >> 24);
    return h;
}

static inline uint64_t fnv64_i64(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    h = fnv64_u32(h, (uint32_t)(u & 0xffffffffULL));
    return fnv64_u32(h, (uint32_t)((u >> 32) & 0xffffffffULL));
}

static inline uint64_t fnv64_f64(uint64_t h, double x) {
    uint64_t bits = 0ULL;
    if (x != 0.0) {
        memcpy(&bits, &x, sizeof(bits));
    }
    h = fnv64_u32(h, (uint32_t)(bits & 0xffffffffULL));
    return fnv64_u32(h, (uint32_t)((bits >> 32) & 0xffffffffULL));
}

static void fnv64_hex(uint64_t h, char out[17]) {
    static const char HEX[] = "0123456789abcdef";
    for (int i = 0; i < 16; i++) {
        out[i] = HEX[(h >> ((15 - i) * 4)) & 15ULL];
    }
    out[16] = '\0';
}

/* Deterministic range-reduced Taylor sin/cos (bit-identical with Pure-Zed, zero libm drift). */
static double sin_poly(double t) {
    double t2 = t * t;
    double p = 1.0 / 6227020800.0;
    p = (0.0 - (1.0 / 39916800.0)) + t2 * p;
    p = (1.0 / 362880.0) + t2 * p;
    p = (0.0 - (1.0 / 5040.0)) + t2 * p;
    p = (1.0 / 120.0) + t2 * p;
    p = (0.0 - (1.0 / 6.0)) + t2 * p;
    return t * (1.0 + t2 * p);
}

static double cos_poly(double t) {
    double t2 = t * t;
    double p = 1.0 / 479001600.0;
    p = (0.0 - (1.0 / 3628800.0)) + t2 * p;
    p = (1.0 / 40320.0) + t2 * p;
    p = (0.0 - (1.0 / 720.0)) + t2 * p;
    p = (1.0 / 24.0) + t2 * p;
    p = (0.0 - 0.5) + t2 * p;
    return 1.0 + t2 * p;
}

static double sin_approx(double x) {
    double r = x;
    int64_t k = (int64_t)(r / TWO_PI);
    r = r - ((double)k * TWO_PI);
    while (r > PI_VAL) {
        r = r - TWO_PI;
    }
    while (r < (0.0 - PI_VAL)) {
        r = r + TWO_PI;
    }
    double s = 1.0;
    if (r < 0.0) {
        r = 0.0 - r;
        s = -1.0;
    }
    if (r > HALF_PI) {
        r = PI_VAL - r;
    }
    double v = (r <= (HALF_PI * 0.5)) ? sin_poly(r) : cos_poly(HALF_PI - r);
    return s * v;
}

static double cos_approx(double x) {
    return sin_approx(x + HALF_PI);
}

typedef struct {
    double win[N_WIN];
    double tw_re[N_FFT];
    double tw_im[N_FFT];
    double fft_re[N_FFT];
    double fft_im[N_FFT];
    int bitrev[N_FFT];
} CodecTables;

static void init_tables(CodecTables *tb) {
    for (int n = 0; n < N_WIN; n++) {
        double s = sin_approx((PI_VAL * ((double)n + 0.5)) / (double)N_WIN);
        tb->win[n] = sin_approx((HALF_PI * s) * s);
    }
    for (int j = 0; j < N_FFT; j++) {
        double ang = (0.0 - PI_VAL) * (((double)j + 0.125) / (double)N_BINS);
        tb->tw_re[j] = cos_approx(ang);
        tb->tw_im[j] = sin_approx(ang);
    }
    for (int k = 0; k < N_FFT; k++) {
        double ang = (0.0 - TWO_PI) * ((double)k / (double)N_FFT);
        tb->fft_re[k] = cos_approx(ang);
        tb->fft_im[k] = sin_approx(ang);
    }
    for (int i = 0; i < N_FFT; i++) {
        int r = 0;
        int x = i;
        for (int b = 0; b < 7; b++) {
            r = (r << 1) | (x & 1);
            x >>= 1;
        }
        tb->bitrev[i] = r;
    }
}

/* 128-point radix-2 Cooley-Tukey complex FFT (in-place). */
static void fft_128(const CodecTables *tb, double re[N_FFT], double im[N_FFT]) {
    for (int i = 0; i < N_FFT; i++) {
        int j = tb->bitrev[i];
        if (i < j) {
            double tr = re[i];
            double ti = im[i];
            re[i] = re[j];
            im[i] = im[j];
            re[j] = tr;
            im[j] = ti;
        }
    }
    for (int half = 1; half < N_FFT; half <<= 1) {
        int step = half << 1;
        int tw_stride = N_FFT / step;
        for (int base = 0; base < N_FFT; base += step) {
            for (int k = 0; k < half; k++) {
                int tw_i = k * tw_stride;
                double wr = tb->fft_re[tw_i];
                double wi = tb->fft_im[tw_i];
                int i0 = base + k;
                int i1 = i0 + half;
                double vr = (re[i1] * wr) - (im[i1] * wi);
                double vi = (re[i1] * wi) + (im[i1] * wr);
                double ur = re[i0];
                double ui = im[i0];
                re[i0] = ur + vr;
                im[i0] = ui + vi;
                re[i1] = ur - vr;
                im[i1] = ui - vi;
            }
        }
    }
}

/* Fast length-256 DCT-IV via 128-point complex FFT. */
static void dct4_256(
    const CodecTables *tb,
    const double u[N_BINS],
    double out[N_BINS],
    double re[N_FFT],
    double im[N_FFT]
) {
    for (int j = 0; j < N_FFT; j++) {
        double a = u[2 * j];
        double b = u[(N_BINS - 1) - (2 * j)];
        double wr = tb->tw_re[j];
        double wi = tb->tw_im[j];
        re[j] = (a * wr) - (b * wi);
        im[j] = (a * wi) + (b * wr);
    }
    fft_128(tb, re, im);
    for (int r = 0; r < N_FFT; r++) {
        double zr = re[r];
        double zi = im[r];
        double wr = tb->tw_re[r];
        double wi = tb->tw_im[r];
        out[2 * r] = (zr * wr) - (zi * wi);
        out[(N_BINS - 1) - (2 * r)] = 0.0 - ((zr * wi) + (zi * wr));
    }
}

static void mdct_256(
    const CodecTables *tb,
    const double x[N_WIN],
    double out[N_BINS],
    double u[N_BINS],
    double re[N_FFT],
    double im[N_FFT]
) {
    int m3 = 3 * N_FFT;
    for (int m = 0; m < N_FFT; m++) {
        u[m] = (0.0 - x[m + m3]) - x[(m3 - 1) - m];
    }
    for (int m = N_FFT; m < N_BINS; m++) {
        u[m] = x[m - N_FFT] - x[(m3 - 1) - m];
    }
    dct4_256(tb, u, out, re, im);
}

static void imdct_256(
    const CodecTables *tb,
    const double spec[N_BINS],
    double out[N_WIN],
    double v[N_BINS],
    double re[N_FFT],
    double im[N_FFT]
) {
    dct4_256(tb, spec, v, re, im);
    double sc = 2.0 / (double)N_BINS;
    int m3 = 3 * N_FFT;
    for (int n = 0; n < N_FFT; n++) {
        out[n] = sc * v[n + N_FFT];
    }
    for (int n = N_FFT; n < m3; n++) {
        out[n] = (0.0 - sc) * v[(m3 - 1) - n];
    }
    for (int n = m3; n < N_WIN; n++) {
        out[n] = (0.0 - sc) * v[n - m3];
    }
}

/* Deterministic voiced + harmonic + transient + noise frame synthesizer. */
static uint32_t gen_frame(int f, uint32_t seed, double *phase_io, double out[N_BINS]) {
    double period = 48.0 + (20.0 * sin_approx((double)f * 0.17));
    double dphi = TWO_PI / period;
    int is_trans = (f % 16) == 7;
    double ph = *phase_io;
    uint32_t s = seed;
    for (int i = 0; i < N_BINS; i++) {
        s = lcg_next(s);
        double noise = (((double)((s >> 16) & 32767U) / 16384.0) - 1.0) * 0.04;
        double env = 0.72 + (0.25 * cos_approx(((double)(f * N_BINS + i)) * 0.0023));
        double h1 = 0.55 * sin_approx(ph);
        double h2 = 0.28 * sin_approx(ph * 2.0 + 0.4);
        double h3 = 0.14 * sin_approx(ph * 3.0 + 1.1);
        double h4 = 0.07 * sin_approx(ph * 4.0 + 2.0);
        double trans = 0.0;
        if (is_trans && i >= 64 && i < 128) {
            double td = (double)(i - 64) / 64.0;
            trans = (0.55 * (1.0 - td)) * sin_approx((double)i * 0.85);
        }
        out[i] = (env * (((h1 + h2) + h3) + h4)) + noise + trans;
        ph = ph + dphi;
        if (ph >= TWO_PI) {
            ph = ph - TWO_PI;
        }
    }
    *phase_io = ph;
    return s;
}

typedef struct {
    int lag;
    double gain;
} PitchInfo;

/* CELT normalized pitch autocorrelation search (coarse stride-2 + fine refinement). */
static PitchInfo pitch_search(const double hist[HIST_LEN + N_BINS]) {
    double e0 = 0.0;
    for (int i = 0; i < N_BINS; i++) {
        double v = hist[HIST_LEN + i];
        e0 = e0 + (v * v);
    }
    int best_lag = PITCH_MIN;
    double best_r = -1.0;
    for (int lag = PITCH_MIN; lag <= PITCH_MAX; lag += 2) {
        double xy = 0.0;
        double yy = 0.0;
        for (int i = 0; i < N_BINS; i++) {
            double a = hist[HIST_LEN + i];
            double b = hist[(HIST_LEN + i) - lag];
            xy = xy + (a * b);
            yy = yy + (b * b);
        }
        double r = xy / sqrt((e0 * yy) + 1.0e-12);
        if (r > best_r) {
            best_r = r;
            best_lag = lag;
        }
    }
    int lo = best_lag > PITCH_MIN ? (best_lag - 1) : PITCH_MIN;
    int hi = best_lag < PITCH_MAX ? (best_lag + 1) : PITCH_MAX;
    int fine_lag = best_lag;
    double fine_r = -1.0;
    double fine_g = 0.0;
    for (int lag = lo; lag <= hi; lag++) {
        double xy = 0.0;
        double yy = 0.0;
        for (int i = 0; i < N_BINS; i++) {
            double a = hist[HIST_LEN + i];
            double b = hist[(HIST_LEN + i) - lag];
            xy = xy + (a * b);
            yy = yy + (b * b);
        }
        double r = xy / sqrt((e0 * yy) + 1.0e-12);
        if (r > fine_r) {
            fine_r = r;
            fine_lag = lag;
            fine_g = xy / (yy + 1.0e-9);
        }
    }
    double g = fine_r < 0.35 ? 0.0 : (fine_g < 0.0 ? 0.0 : (fine_g > 0.72 ? 0.72 : fine_g));
    PitchInfo pi;
    pi.lag = fine_lag;
    pi.gain = g;
    return pi;
}

static inline double comb_tap(const double buf[HIST_LEN + N_BINS], int idx, int lag) {
    return ((0.1875 * buf[(idx - lag) - 1]) + (0.625 * buf[idx - lag])) + (0.1875 * buf[(idx - lag) + 1]);
}

static void pitch_prefilter(
    const double hist[HIST_LEN + N_BINS],
    int prev_lag,
    double prev_g,
    int cur_lag,
    double cur_g,
    double out[N_BINS]
) {
    for (int i = 0; i < N_BINS; i++) {
        int idx = HIST_LEN + i;
        double t_new = comb_tap(hist, idx, cur_lag);
        if (i < 64) {
            double alpha = ((double)i + 0.5) / 64.0;
            double t_old = comb_tap(hist, idx, prev_lag);
            out[i] = (hist[idx] - (((1.0 - alpha) * prev_g) * t_old)) - ((alpha * cur_g) * t_new);
        } else {
            out[i] = hist[idx] - (cur_g * t_new);
        }
    }
}

static void pitch_postfilter(
    const double in_pre[N_BINS],
    int prev_lag,
    double prev_g,
    int cur_lag,
    double cur_g,
    double dec_hist[HIST_LEN + N_BINS],
    double out[N_BINS]
) {
    for (int i = 0; i < N_BINS; i++) {
        int idx = HIST_LEN + i;
        double t_new = comb_tap(dec_hist, idx, cur_lag);
        double v;
        if (i < 64) {
            double alpha = ((double)i + 0.5) / 64.0;
            double t_old = comb_tap(dec_hist, idx, prev_lag);
            v = (in_pre[i] + (((1.0 - alpha) * prev_g) * t_old)) + ((alpha * cur_g) * t_new);
        } else {
            v = in_pre[i] + (cur_g * t_new);
        }
        dec_hist[idx] = v;
        out[i] = v;
    }
}

/* CELT Pyramid Vector Quantization (PVQ) for one critical band. */
static uint64_t pvq_code_band(
    const double spec[N_BINS],
    int lo,
    int hi,
    int k_budget,
    double recon[N_BINS],
    int64_t *pulses_acc,
    uint64_t h
) {
    int bw = hi - lo;
    double e2 = 0.0;
    for (int j = 0; j < bw; j++) {
        double v = spec[lo + j];
        e2 = e2 + (v * v);
    }
    double eb = sqrt(e2);
    if (eb < 1.0e-9) {
        for (int j = 0; j < bw; j++) {
            recon[lo + j] = 0.0;
        }
        return fnv64_u32(h, 0U);
    }
    double qe = (double)quant_round(eb, 1024.0) / 1024.0;
    double u[48];
    int iy[48];
    double l1 = 0.0;
    for (int j = 0; j < bw; j++) {
        u[j] = spec[lo + j] / eb;
        l1 = l1 + abs_f64(u[j]);
    }
    double rcp = (double)k_budget / (l1 + 1.0e-12);
    int pulses = 0;
    double xy = 0.0;
    double yy = 0.0;
    for (int j = 0; j < bw; j++) {
        int q = (int)(u[j] * rcp);
        iy[j] = q;
        pulses += q < 0 ? -q : q;
        xy = xy + (u[j] * (double)q);
        yy = yy + ((double)q * (double)q);
    }
    while (pulses < k_budget) {
        int best_j = 0;
        double best_sc = -1.0;
        for (int j = 0; j < bw; j++) {
            double au = abs_f64(u[j]);
            int ay = iy[j] < 0 ? -iy[j] : iy[j];
            double num = xy + au;
            double den = (yy + (2.0 * (double)ay)) + 1.0;
            double sc = (num * num) / den;
            if (sc > best_sc) {
                best_sc = sc;
                best_j = j;
            }
        }
        int ay = iy[best_j] < 0 ? -iy[best_j] : iy[best_j];
        int sgn = u[best_j] < 0.0 ? -1 : 1;
        iy[best_j] = iy[best_j] + sgn;
        xy = xy + abs_f64(u[best_j]);
        yy = (yy + (2.0 * (double)ay)) + 1.0;
        pulses++;
    }
    while (pulses > k_budget) {
        int best_j = -1;
        double best_sc = -1.0;
        for (int j = 0; j < bw; j++) {
            if (iy[j] != 0) {
                double au = abs_f64(u[j]);
                int ay = iy[j] < 0 ? -iy[j] : iy[j];
                double num = xy - au;
                double den = (yy - (2.0 * (double)ay)) + 1.0;
                double sc = den > 1.0e-12 ? ((num * num) / den) : 0.0;
                if (best_j < 0 || sc > best_sc) {
                    best_sc = sc;
                    best_j = j;
                }
            }
        }
        if (best_j < 0) {
            break;
        }
        int ay = iy[best_j] < 0 ? -iy[best_j] : iy[best_j];
        int sgn = iy[best_j] > 0 ? 1 : -1;
        iy[best_j] = iy[best_j] - sgn;
        xy = xy - abs_f64(u[best_j]);
        yy = (yy - (2.0 * (double)ay)) + 1.0;
        pulses--;
    }
    double inv_n = yy > 0.0 ? (qe / sqrt(yy)) : 0.0;
    for (int j = 0; j < bw; j++) {
        recon[lo + j] = (double)iy[j] * inv_n;
        h = fnv64_u32(h, (uint32_t)(iy[j] + 1024));
    }
    *pulses_acc += (int64_t)pulses;
    return fnv64_f64(h, qe);
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) {
        return def_val;
    }
    int acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        int d = (int)(unsigned char)s[i] - 48;
        if (d < 0 || d > 9 || acc > 1000000) {
            return def_val;
        }
        acc = (acc * 10) + d;
    }
    return (acc > 0 && acc <= 1000000) ? acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? (parse_pos_int(argv[1], 1) & 1048575) : 1;
    int n_frames = FRAMES_PER_SCALE * scale;
    CodecTables tb;
    init_tables(&tb);

    double hist_x[HIST_LEN + N_BINS];
    double dec_hist[HIST_LEN + N_BINS];
    double ana_buf[N_WIN];
    double ola_buf[N_BINS];
    double prev_raw[N_BINS];
    double cur_raw[N_BINS];
    double pre_buf[N_BINS];
    double win_x[N_WIN];
    double spec[N_BINS];
    double recon_spec[N_BINS];
    double synth[N_WIN];
    double out_pre[N_BINS];
    double out_pcm[N_BINS];
    double tmp_uv[N_BINS];
    double fft_r[N_FFT];
    double fft_i[N_FFT];

    memset(hist_x, 0, sizeof(hist_x));
    memset(dec_hist, 0, sizeof(dec_hist));
    memset(ana_buf, 0, sizeof(ana_buf));
    memset(ola_buf, 0, sizeof(ola_buf));
    memset(prev_raw, 0, sizeof(prev_raw));

    uint32_t seed = 135792468U;
    double phase = 0.0;
    int prev_lag = 48;
    double prev_g = 0.0;
    int d_prev_lag = 48;
    double d_prev_g = 0.0;
    int d_cur_lag = 48;
    double d_cur_g = 0.0;

    int64_t total_pulses = 0;
    int64_t pitch_lag_sum = 0;
    double pitch_gain_sum = 0.0;
    double sig_sq = 0.0;
    double err_sq = 0.0;
    double pcm_abs_sum = 0.0;
    uint64_t h = 14695981039346656037ULL;

    for (int f = 0; f < n_frames; f++) {
        seed = gen_frame(f, seed, &phase, cur_raw);
        for (int i = 0; i < N_BINS; i++) {
            hist_x[HIST_LEN + i] = cur_raw[i];
        }
        PitchInfo pi = pitch_search(hist_x);
        pitch_lag_sum += (int64_t)pi.lag;
        pitch_gain_sum = pitch_gain_sum + pi.gain;
        pitch_prefilter(hist_x, prev_lag, prev_g, pi.lag, pi.gain, pre_buf);

        for (int i = 0; i < HIST_LEN; i++) {
            hist_x[i] = hist_x[N_BINS + i];
        }
        for (int i = 0; i < N_BINS; i++) {
            ana_buf[i] = ana_buf[N_BINS + i];
            ana_buf[N_BINS + i] = pre_buf[i];
        }
        for (int i = 0; i < N_WIN; i++) {
            win_x[i] = ana_buf[i] * tb.win[i];
        }
        mdct_256(&tb, win_x, spec, tmp_uv, fft_r, fft_i);

        double tot_e = 0.0;
        double band_e[N_BANDS];
        for (int b = 0; b < N_BANDS; b++) {
            double s2 = 0.0;
            for (int j = BAND_OFF[b]; j < BAND_OFF[b + 1]; j++) {
                s2 = s2 + (spec[j] * spec[j]);
            }
            band_e[b] = sqrt(s2);
            tot_e = tot_e + band_e[b];
        }
        for (int b = 0; b < N_BANDS; b++) {
            int extra = (int)((band_e[b] / (tot_e + 1.0e-9)) * 24.0);
            if (extra > 6) {
                extra = 6;
            }
            h = pvq_code_band(
                spec, BAND_OFF[b], BAND_OFF[b + 1], BAND_BASE_K[b] + extra,
                recon_spec, &total_pulses, h
            );
        }

        imdct_256(&tb, recon_spec, synth, tmp_uv, fft_r, fft_i);
        for (int i = 0; i < N_BINS; i++) {
            out_pre[i] = (synth[i] * tb.win[i]) + ola_buf[i];
            ola_buf[i] = synth[N_BINS + i] * tb.win[N_BINS + i];
        }
        pitch_postfilter(out_pre, d_prev_lag, d_prev_g, d_cur_lag, d_cur_g, dec_hist, out_pcm);
        for (int i = 0; i < HIST_LEN; i++) {
            dec_hist[i] = dec_hist[N_BINS + i];
        }

        if (f >= 2) {
            double f_ss = 0.0;
            double f_es = 0.0;
            double f_pa = 0.0;
            for (int i = 0; i < N_BINS; i++) {
                double ref = prev_raw[i];
                double d = out_pcm[i] - ref;
                f_ss = f_ss + (ref * ref);
                f_es = f_es + (d * d);
                f_pa = f_pa + abs_f64(out_pcm[i]);
            }
            sig_sq = sig_sq + f_ss;
            err_sq = err_sq + f_es;
            pcm_abs_sum = pcm_abs_sum + f_pa;
            h = fnv64_f64(h, out_pcm[0]);
            h = fnv64_f64(h, out_pcm[63]);
            h = fnv64_f64(h, out_pcm[127]);
            h = fnv64_f64(h, out_pcm[255]);
        }
        h = fnv64_u32(h, (uint32_t)pi.lag);

        for (int i = 0; i < N_BINS; i++) {
            prev_raw[i] = cur_raw[i];
        }
        d_prev_lag = d_cur_lag;
        d_prev_g = d_cur_g;
        d_cur_lag = pi.lag;
        d_cur_g = pi.gain;
        prev_lag = pi.lag;
        prev_g = pi.gain;
    }

    double rms_err = sqrt(err_sq / (double)((n_frames - 2) * N_BINS));
    double snr_ratio = sqrt(sig_sq / (err_sq + 1.0e-12));
    h = fnv64_i64(h, total_pulses);
    h = fnv64_i64(h, pitch_lag_sum);
    h = fnv64_f64(h, rms_err);
    h = fnv64_f64(h, snr_ratio);

    char hex[17];
    fnv64_hex(h, hex);
    printf(
        "audio_opus_mdct scale=%d frames=%d bins=%d bands=%d\n"
        "result total_pulses=%lld pitch_lag_sum=%lld pitch_gain_e6=%lld "
        "rms_err_e9=%lld snr_ratio_e6=%lld pcm_abs_e6=%lld fnv64=%s\n",
        scale, n_frames, N_BINS, N_BANDS,
        (long long)total_pulses, (long long)pitch_lag_sum,
        (long long)quant_round(pitch_gain_sum, 1.0e6),
        (long long)quant_round(rms_err, 1.0e9),
        (long long)quant_round(snr_ratio, 1.0e6),
        (long long)quant_round(pcm_abs_sum, 1.0e6),
        hex
    );
    return 0;
}
