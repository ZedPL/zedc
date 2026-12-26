/*
 * Opus CELT-style Windowed MDCT/IMDCT Overlap-Add Filterbank +
 * Bark-Band Psychoacoustic Masking & Pyramid Vector Quantization (PVQ) Benchmark (C99).
 *
 * Bit-exact C99 counterpart to `audio_mdct_psycho_quant.zed`.
 * Compile: gcc -O3 -ffp-contract=off -Wall -Wextra audio_mdct_psycho_quant.c -o c.bin -lm
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MDCT_N 256
#define FRAME_M 512
#define FFT_N 128
#define FFT_LOG2 7
#define NBANDS 18
#define BASE_FRAMES 768
#define PR_FRAMES 4
#define FRAME_PULSE_BUDGET 168

#define TWO_PI 6.28318530717958647692
#define PI_VAL 3.14159265358979323846
#define HALF_PI 1.57079632679489661923
#define QTR_PI 0.78539816339744830962

typedef struct {
    double win[FRAME_M];
    double tw_re[FFT_N];
    double tw_im[FFT_N];
    double fft_re[FFT_N];
    double fft_im[FFT_N];
    int bitrev[FFT_N];
    int band_edges[NBANDS + 1];
    double ath[NBANDS];
    double spread[NBANDS * NBANDS];
} Tables;

typedef struct {
    double prev_in[MDCT_N];
    double ola_tail[MDCT_N];
    double prev_energy[NBANDS];
    double prev_log_e[NBANDS];
    double osc_phase;
    double pcm_sig_e;
    double pcm_err_e;
    uint32_t seed;
    int64_t total_pulses;
    int64_t nz_bins;
    int64_t masked_bands;
    int64_t pvq_l1_ok;
    uint64_t hash;
} CodecState;

static inline double abs_f(double x) {
    return x < 0.0 ? 0.0 - x : x;
}

static inline double clamp_f(double x, double lo, double hi) {
    if (x < lo) {
        return lo;
    }
    if (x > hi) {
        return hi;
    }
    return x;
}

static inline int64_t f2i(double x) {
    return (int64_t)x;
}

static inline uint64_t fnv_byte(uint64_t h, uint32_t b) {
    h ^= (uint64_t)(b & 255u);
    return h * 1099511628211ULL;
}

static inline uint64_t fnv_i64(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h = fnv_byte(h, (uint32_t)((u >> (k * 8)) & 255ULL));
    }
    return h;
}

/* Pure-arithmetic trig/sqrt/log2/exp2 matching Zed bit-for-bit without libm drift. */
static double sin_f(double x) {
    double r = x - (double)f2i(x / TWO_PI) * TWO_PI;
    while (r > PI_VAL || r < 0.0 - PI_VAL) {
        r = (r > PI_VAL) ? (r - TWO_PI) : (r + TWO_PI);
    }
    double s = (r < 0.0) ? -1.0 : 1.0;
    double r3 = abs_f(r);
    double r4 = (r3 > HALF_PI) ? (PI_VAL - r3) : r3;
    if (r4 <= QTR_PI) {
        double t2 = r4 * r4;
        double p = 0.0 - 1.0 / 39916800.0 + t2 * (1.0 / 6227020800.0);
        double p2 = 0.0 - 1.0 / 5040.0 + t2 * (1.0 / 362880.0 + t2 * p);
        return s * (r4 * (1.0 + t2 * (0.0 - 1.0 / 6.0 + t2 * (1.0 / 120.0 + t2 * p2))));
    }
    double t = HALF_PI - r4;
    double t2 = t * t;
    double p = 0.0 - 1.0 / 3628800.0 + t2 * (1.0 / 479001600.0);
    double p2 = 0.0 - 1.0 / 720.0 + t2 * (1.0 / 40320.0 + t2 * p);
    return s * (1.0 + t2 * (0.0 - 0.5 + t2 * (1.0 / 24.0 + t2 * p2)));
}

static inline double cos_f(double x) {
    return sin_f(x + HALF_PI);
}

static double sqrt_f(double x) {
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
    double g = 0.5 * (m + 1.0);
    for (int i = 0; i < 6; i++) {
        g = 0.5 * (g + m / g);
    }
    return g * sc;
}

static double log2_f(double x) {
    if (x <= 1.0e-30) {
        return -100.0;
    }
    double m = x;
    int e = 0;
    while (m >= 2.0) {
        m = m * 0.5;
        e++;
    }
    while (m < 1.0) {
        m = m * 2.0;
        e--;
    }
    double u = (m - 1.0) / (m + 1.0);
    double u2 = u * u;
    double poly = 1.0 + u2 * (1.0 / 3.0 + u2 * (1.0 / 5.0 + u2 * (1.0 / 7.0 + u2 * (1.0 / 9.0))));
    return (double)e + 2.0 * u * poly * 1.44269504088896340736;
}

static double exp2_f(double x) {
    double xc = clamp_f(x, -40.0, 40.0);
    int64_t k = f2i(xc >= 0.0 ? (xc + 0.5) : (xc - 0.5));
    double f = (xc - (double)k) * 0.69314718055994530942;
    double p = 1.0 + f * (1.0 + f * (0.5 + f * (1.0 / 6.0 + f * (1.0 / 24.0 + f * (1.0 / 120.0)))));
    double scale = 1.0;
    if (k > 0) {
        for (int64_t i = 0; i < k; i++) {
            scale = scale * 2.0;
        }
    } else if (k < 0) {
        for (int64_t i = 0; i < -k; i++) {
            scale = scale * 0.5;
        }
    }
    return p * scale;
}

static void init_tables(Tables *tb) {
    static const int edges[NBANDS + 1] = {
        0, 2, 4, 6, 8, 10, 12, 15, 18, 22, 27, 33, 41, 51, 64, 82, 108, 152, 256
    };
    static const double ath_vals[NBANDS] = {
        2.5e-4, 1.2e-4, 7.0e-5, 4.5e-5, 3.0e-5, 2.2e-5,
        1.8e-5, 1.5e-5, 1.2e-5, 1.0e-5, 9.0e-6, 1.0e-5,
        1.3e-5, 2.0e-5, 3.5e-5, 8.0e-5, 2.5e-4, 9.0e-4
    };
    for (int i = 0; i <= NBANDS; i++) {
        tb->band_edges[i] = edges[i];
    }
    for (int i = 0; i < NBANDS; i++) {
        tb->ath[i] = ath_vals[i];
    }
    /* Princen-Bradley Vorbis/CELT sine-squared window: w[n]^2 + w[n+N]^2 == 1. */
    for (int n = 0; n < FRAME_M; n++) {
        double s = sin_f(PI_VAL * ((double)n + 0.5) / (double)FRAME_M);
        tb->win[n] = sin_f(HALF_PI * s * s);
    }
    for (int k = 0; k < FFT_N; k++) {
        double a = PI_VAL * ((double)k + 0.125) / (double)MDCT_N;
        tb->tw_re[k] = cos_f(a);
        tb->tw_im[k] = sin_f(a);
        double fa = TWO_PI * (double)k / (double)FFT_N;
        tb->fft_re[k] = cos_f(fa);
        tb->fft_im[k] = 0.0 - sin_f(fa);
        int rev = 0;
        int v = k;
        for (int b = 0; b < FFT_LOG2; b++) {
            rev = (rev << 1) | (v & 1);
            v >>= 1;
        }
        tb->bitrev[k] = rev;
    }
    /* Bark-band asymmetric masking spreading matrix. */
    for (int b = 0; b < NBANDS; b++) {
        double row_sum = 0.0;
        for (int j = 0; j < NBANDS; j++) {
            double dz = (double)(b - j);
            double db = (dz >= 0.0) ? (0.0 - 2.6 * dz) : (4.8 * dz);
            double w = exp2_f(db * 0.33219280948873623);
            tb->spread[b * NBANDS + j] = w;
            row_sum += w;
        }
        double inv = 1.0 / row_sum;
        for (int j = 0; j < NBANDS; j++) {
            tb->spread[b * NBANDS + j] *= inv;
        }
    }
}

static void fft_radix2(const Tables *tb, double *re, double *im) {
    for (int i = 0; i < FFT_N; i++) {
        int j = tb->bitrev[i];
        if (i < j) {
            double tr = re[i];
            re[i] = re[j];
            re[j] = tr;
            double ti = im[i];
            im[i] = im[j];
            im[j] = ti;
        }
    }
    for (int len = 2; len <= FFT_N; len <<= 1) {
        int half = len >> 1;
        int step = FFT_N / len;
        for (int start = 0; start < FFT_N; start += len) {
            for (int k = 0; k < half; k++) {
                double wr = tb->fft_re[k * step];
                double wi = tb->fft_im[k * step];
                int i0 = start + k;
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
    }
}

/* Exact length-256 DCT-IV via 128-point radix-2 complex FFT. */
static void dct4_fft(const Tables *tb, const double *u, double *out256) {
    double re[FFT_N];
    double im[FFT_N];
    for (int m = 0; m < FFT_N; m++) {
        double c = tb->tw_re[m];
        double s = tb->tw_im[m];
        double a = u[2 * m];
        double b = u[MDCT_N - 1 - 2 * m];
        re[m] = a * c + b * s;
        im[m] = b * c - a * s;
    }
    fft_radix2(tb, re, im);
    for (int k = 0; k < FFT_N; k++) {
        double c = tb->tw_re[k];
        double s = tb->tw_im[k];
        double yr = re[k] * c + im[k] * s;
        double yi = im[k] * c - re[k] * s;
        out256[2 * k] = yr;
        out256[MDCT_N - 1 - 2 * k] = 0.0 - yi;
    }
}

/* Forward MDCT of 512 windowed samples -> 256 spectral bins. */
static void mdct_forward(const Tables *tb, const double *in512, double *out256) {
    double wbuf[FRAME_M];
    double u[MDCT_N];
    for (int n = 0; n < FRAME_M; n++) {
        wbuf[n] = in512[n] * tb->win[n];
    }
    for (int n = 0; n < FFT_N; n++) {
        u[n] = 0.0 - wbuf[3 * FFT_N - 1 - n] - wbuf[3 * FFT_N + n];
        u[FFT_N + n] = wbuf[n] - wbuf[MDCT_N - 1 - n];
    }
    dct4_fft(tb, u, out256);
}

/* Inverse MDCT of 256 spectral bins -> 512 windowed synthesis samples. */
static void imdct_inverse(const Tables *tb, const double *spec256, double *out512) {
    double v[MDCT_N];
    dct4_fft(tb, spec256, v);
    double sc = 2.0 / (double)MDCT_N;
    for (int n = 0; n < FFT_N; n++) {
        double a = v[n] * sc;
        double b = v[FFT_N + n] * sc;
        out512[n] = b * tb->win[n];
        out512[MDCT_N - 1 - n] = (0.0 - b) * tb->win[MDCT_N - 1 - n];
        out512[3 * FFT_N - 1 - n] = (0.0 - a) * tb->win[3 * FFT_N - 1 - n];
        out512[3 * FFT_N + n] = (0.0 - a) * tb->win[3 * FFT_N + n];
    }
}

static int verify_ola_pr(const Tables *tb) {
    double prev[MDCT_N];
    double tail[MDCT_N];
    double in512[FRAME_M];
    double spec[MDCT_N];
    double syn512[FRAME_M];
    memset(prev, 0, sizeof(prev));
    memset(tail, 0, sizeof(tail));
    double max_err = 0.0;
    for (int f = 0; f < PR_FRAMES; f++) {
        double cur[MDCT_N];
        for (int n = 0; n < MDCT_N; n++) {
            double t = (double)(f * MDCT_N + n);
            cur[n] = 0.55 * sin_f(t * 0.071) + 0.30 * cos_f(t * 0.193) + 0.15 * sin_f(t * 0.431);
            in512[n] = prev[n];
            in512[MDCT_N + n] = cur[n];
        }
        mdct_forward(tb, in512, spec);
        imdct_inverse(tb, spec, syn512);
        if (f >= 1) {
            for (int n = 0; n < MDCT_N; n++) {
                double rec = tail[n] + syn512[n];
                double err = abs_f(rec - prev[n]);
                if (err > max_err) {
                    max_err = err;
                }
            }
        }
        for (int n = 0; n < MDCT_N; n++) {
            prev[n] = cur[n];
            tail[n] = syn512[MDCT_N + n];
        }
    }
    return (max_err < 1.0e-10) ? 1 : 0;
}

static inline uint32_t xorshift32(uint32_t s) {
    s ^= s << 13;
    s ^= s >> 17;
    s ^= s << 5;
    return s;
}

static void synth_pcm_frame(int frame_idx, CodecState *st, double *cur_pcm) {
    double f0 = 0.045 + 0.018 * sin_f((double)frame_idx * 0.031);
    double f1 = 0.163 + 0.025 * cos_f((double)frame_idx * 0.019);
    double f2 = 0.417;
    double transient = ((frame_idx & 15) == 7) ? 0.45 : 0.0;
    double ph = st->osc_phase;
    uint32_t sd = st->seed;
    for (int n = 0; n < MDCT_N; n++) {
        sd = xorshift32(sd);
        double noise = ((double)(int32_t)(sd & 65535u) - 32768.0) * (1.0 / 32768.0);
        double env = (transient > 0.0 && n >= 64 && n < 128) ? transient : 0.0;
        double s = 0.42 * sin_f(ph) + 0.24 * sin_f(ph * (f1 / f0) + 0.7)
            + 0.14 * cos_f((double)n * f2 + (double)frame_idx * 0.23)
            + (0.04 + env * 0.35) * noise;
        cur_pcm[n] = clamp_f(s, -0.99, 0.99);
        ph += f0;
        if (ph > TWO_PI) {
            ph -= TWO_PI;
        }
    }
    st->osc_phase = ph;
    st->seed = sd;
}

/*
 * Opus CELT Pyramid Vector Quantization (PVQ) for one critical band.
 * Quantizes unit-sphere shape vector x_hat[0..n-1] onto the L1 pyramid ||y||_1 == K
 * maximizing cosine similarity (x_hat . y) / ||y||_2, then dequantizes onto the unit sphere.
 */
static void pvq_quant_band(
    const double *x_hat,
    int n,
    int k_pulses,
    double q_energy,
    double *out_band,
    int *y_out,
    int64_t *nz_acc,
    int64_t *l1_ok_acc
) {
    double ax[MDCT_N];
    int sgn[MDCT_N];
    int y[MDCT_N];
    double l1_x = 0.0;
    for (int i = 0; i < n; i++) {
        double v = x_hat[i];
        sgn[i] = (v < 0.0) ? -1 : 1;
        ax[i] = abs_f(v);
        l1_x += ax[i];
        y[i] = 0;
    }
    if (k_pulses <= 0 || l1_x <= 1.0e-12) {
        for (int i = 0; i < n; i++) {
            y_out[i] = 0;
            out_band[i] = 0.0;
        }
        return;
    }

    /* Initial L1 projection onto the pyramid. */
    double rcp = (double)k_pulses / (l1_x + 1.0e-15);
    int pulses = 0;
    double xy = 0.0;
    double yy = 0.0;
    for (int i = 0; i < n; i++) {
        int yi = (int)f2i(ax[i] * rcp);
        y[i] = yi;
        pulses += yi;
        xy += ax[i] * (double)yi;
        yy += (double)(yi * yi);
    }

    /* Greedy pulse addition maximizing (xy + ax[i])^2 / (yy + 2*y[i] + 1). */
    while (pulses < k_pulses) {
        int best_i = 0;
        double best_num = -1.0;
        double best_den = 1.0;
        for (int i = 0; i < n; i++) {
            double num = xy + ax[i];
            double num2 = num * num;
            double den = yy + (double)(2 * y[i] + 1);
            if (num2 * best_den > best_num * den) {
                best_num = num2;
                best_den = den;
                best_i = i;
            }
        }
        xy += ax[best_i];
        yy += (double)(2 * y[best_i] + 1);
        y[best_i] += 1;
        pulses += 1;
    }

    /* Greedy pulse removal if initial projection ever exceeded k_pulses. */
    while (pulses > k_pulses) {
        int best_i = -1;
        double best_num = -1.0;
        double best_den = 1.0;
        for (int i = 0; i < n; i++) {
            if (y[i] > 0) {
                double num = xy - ax[i];
                double num2 = (num > 0.0) ? (num * num) : 0.0;
                double den = yy - (double)(2 * y[i] - 1);
                if (den < 1.0) {
                    den = 1.0;
                }
                if (best_i < 0 || num2 * best_den > best_num * den) {
                    best_num = num2;
                    best_den = den;
                    best_i = i;
                }
            }
        }
        if (best_i < 0) {
            break;
        }
        xy -= ax[best_i];
        yy -= (double)(2 * y[best_i] - 1);
        y[best_i] -= 1;
        pulses -= 1;
    }

    int l1_sum = 0;
    int64_t nz = 0;
    double norm_sq = 0.0;
    for (int i = 0; i < n; i++) {
        int yi = y[i];
        l1_sum += yi;
        if (yi > 0) {
            nz++;
        }
        int sy = (sgn[i] < 0) ? -yi : yi;
        y_out[i] = sy;
        norm_sq += (double)(yi * yi);
    }
    if (l1_sum == k_pulses) {
        *l1_ok_acc += 1;
    }
    *nz_acc += nz;

    double inv_norm = (norm_sq > 0.0) ? (q_energy / sqrt_f(norm_sq)) : 0.0;
    for (int i = 0; i < n; i++) {
        out_band[i] = (double)y_out[i] * inv_norm;
    }
}

static void process_frame(const Tables *tb, int frame_idx, CodecState *st) {
    double cur_pcm[MDCT_N];
    double in512[FRAME_M];
    double spec[MDCT_N];
    double spec_q[MDCT_N];
    double syn512[FRAME_M];

    synth_pcm_frame(frame_idx, st, cur_pcm);
    for (int n = 0; n < MDCT_N; n++) {
        in512[n] = st->prev_in[n];
        in512[MDCT_N + n] = cur_pcm[n];
    }

    mdct_forward(tb, in512, spec);

    /* 1. Critical band energy & unit-sphere normalization. */
    double band_e[NBANDS];
    double x_hat[MDCT_N];
    for (int b = 0; b < NBANDS; b++) {
        int s0 = tb->band_edges[b];
        int s1 = tb->band_edges[b + 1];
        double e = 0.0;
        for (int k = s0; k < s1; k++) {
            e += spec[k] * spec[k];
        }
        band_e[b] = e;
        double inv = 1.0 / sqrt_f(e + 1.0e-18);
        for (int k = s0; k < s1; k++) {
            x_hat[k] = spec[k] * inv;
        }
    }

    /* 2. Bark spreading + temporal masking threshold + coarse log-energy quantization. */
    double smr[NBANDS];
    double q_norm[NBANDS];
    int k_alloc[NBANDS];
    int masked_cnt = 0;
    for (int b = 0; b < NBANDS; b++) {
        double spread_e = 0.0;
        for (int j = 0; j < NBANDS; j++) {
            spread_e += tb->spread[b * NBANDS + j] * band_e[j];
        }
        double temporal = 0.18 * st->prev_energy[b];
        double thresh = spread_e * 0.035 + temporal * 0.08 + tb->ath[b];
        st->prev_energy[b] = band_e[b];

        /* Coarse band log2 energy quantization with 0.25-bit step & inter-frame prediction. */
        double log_e = 0.5 * log2_f(band_e[b] + 1.0e-12);
        double pred = 0.65 * st->prev_log_e[b];
        double diff = log_e - pred;
        int64_t q_step = f2i(diff >= 0.0 ? (diff * 4.0 + 0.5) : (diff * 4.0 - 0.5));
        double q_log_e = pred + (double)q_step * 0.25;
        st->prev_log_e[b] = clamp_f(q_log_e, -18.0, 12.0);
        q_norm[b] = exp2_f(q_log_e);

        double ratio = (band_e[b] + 1.0e-15) / (thresh + 1.0e-15);
        if (ratio <= 1.0) {
            smr[b] = 0.0;
            k_alloc[b] = 0;
            masked_cnt++;
        } else {
            smr[b] = log2_f(ratio);
            k_alloc[b] = 0;
        }
    }
    st->masked_bands += masked_cnt;

    /* 3. Greedy water-filling pulse allocation across active bands. */
    int rem_pulses = FRAME_PULSE_BUDGET;
    while (rem_pulses > 0) {
        int best_b = -1;
        double best_score = 0.0;
        for (int b = 0; b < NBANDS; b++) {
            int bw = tb->band_edges[b + 1] - tb->band_edges[b];
            int cap = bw * 3;
            if (cap > 32) {
                cap = 32;
            }
            if (smr[b] > 0.0 && k_alloc[b] < cap) {
                double sc = smr[b] / (double)(k_alloc[b] + 1);
                if (sc > best_score) {
                    best_score = sc;
                    best_b = b;
                }
            }
        }
        if (best_b < 0) {
            break;
        }
        k_alloc[best_b] += 1;
        rem_pulses -= 1;
    }

    /* 4. Per-band PVQ search & dequantization. */
    int y_code[MDCT_N];
    uint64_t h = st->hash;
    for (int b = 0; b < NBANDS; b++) {
        int s0 = tb->band_edges[b];
        int s1 = tb->band_edges[b + 1];
        int bw = s1 - s0;
        int kb = k_alloc[b];
        st->total_pulses += kb;
        pvq_quant_band(
            x_hat + s0, bw, kb, q_norm[b], spec_q + s0, y_code + s0,
            &st->nz_bins, &st->pvq_l1_ok
        );
        for (int k = s0; k < s1; k++) {
            if (y_code[k] != 0) {
                h = fnv_i64(h, (int64_t)y_code[k] + (int64_t)k * 131);
            }
        }
    }

    /* 5. IMDCT + Overlap-Add synthesis & PCM telemetry. */
    imdct_inverse(tb, spec_q, syn512);
    double sig_add = 0.0;
    double err_add = 0.0;
    for (int n = 0; n < MDCT_N; n++) {
        double rec = st->ola_tail[n] + syn512[n];
        double ref = st->prev_in[n];
        if (frame_idx >= 1) {
            sig_add += ref * ref;
            double d = rec - ref;
            err_add += d * d;
        }
        int64_t qpcm = f2i(clamp_f(rec, -1.0, 1.0) * 32768.0);
        h = fnv_i64(h, qpcm);
        st->prev_in[n] = cur_pcm[n];
        st->ola_tail[n] = syn512[MDCT_N + n];
    }
    st->pcm_sig_e += sig_add;
    st->pcm_err_e += err_add;
    st->hash = h;
}

static int parse_pos_int(const char *s) {
    if (!s || !s[0]) {
        return 0;
    }
    int64_t a = 0;
    for (int i = 0; s[i]; i++) {
        int d = (unsigned char)s[i] - 48;
        if (d < 0 || d > 9 || a > 1000000) {
            return 0;
        }
        a = a * 10 + d;
    }
    return (a > 0 && a <= 1000000) ? (int)a : 0;
}

static int parse_scale(int argc, char **argv) {
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            int v = parse_pos_int(argv[i + 1]);
            return v > 0 ? v : 1;
        }
    }
    if (argc > 1) {
        int v = parse_pos_int(argv[1]);
        return v > 0 ? v : 1;
    }
    return 1;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    int total_frames = BASE_FRAMES * scale;
    Tables tb;
    init_tables(&tb);
    int pr_ok = verify_ola_pr(&tb);

    CodecState st;
    memset(&st, 0, sizeof(st));
    st.seed = 1592594996u;
    st.hash = 14695981039346656037ULL;

    for (int f = 0; f < total_frames; f++) {
        process_frame(&tb, f, &st);
    }

    int64_t total_samples = (int64_t)total_frames * MDCT_N;
    int64_t snr_x100 = f2i(st.pcm_sig_e / (st.pcm_err_e + 1.0e-12) * 100.0 + 0.5);
    uint64_t hf = st.hash;
    hf = fnv_i64(hf, total_frames);
    hf = fnv_i64(hf, st.total_pulses);
    hf = fnv_i64(hf, st.nz_bins);
    hf = fnv_i64(hf, st.masked_bands);
    hf = fnv_i64(hf, st.pvq_l1_ok);
    hf = fnv_i64(hf, snr_x100);
    hf = fnv_i64(hf, pr_ok);

    int ok = (pr_ok == 1 && st.total_pulses > 0 && st.nz_bins > 0 && st.pvq_l1_ok > 0 && snr_x100 >= 1000) ? 1 : 0;
    printf(
        "audio_mdct_psycho_quant scale=%d frames=%d samples=%lld bands=%d"
        " pulses=%lld nz_bins=%lld masked=%lld pvq_ok=%lld snr_x100=%lld"
        " pr_ok=%d ok=%d checksum=%016llx\n",
        scale,
        total_frames,
        (long long)total_samples,
        NBANDS,
        (long long)st.total_pulses,
        (long long)st.nz_bins,
        (long long)st.masked_bands,
        (long long)st.pvq_l1_ok,
        (long long)snr_x100,
        pr_ok,
        ok,
        (unsigned long long)hf
    );
    return ok ? 0 : 1;
}
