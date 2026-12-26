/*
 * Audio MFCC Mel-Filterbank Feature Extraction Benchmark (Strict C99).
 *
 * Deterministic workload (fixed LCG seed, zero external inputs):
 *   - 16 kHz speech-like PCM synthesis with pre-emphasis (y[n] = x[n] - 0.97 * x[n-1])
 *   - 64 overlapping 512-sample Hann-windowed frames per utterance (hop = 160)
 *   - 512-point radix-2 Cooley-Tukey FFT -> 257-bin power spectrum
 *   - 26-band HTK triangular Mel filterbank (80 Hz .. 7600 Hz)
 *   - Natural log energy compression (floor 1.0e-10)
 *   - 13-coefficient liftered orthogonal DCT-II cepstral projection
 *   - Strict IEEE-754 non-contracting f64 arithmetic (-ffp-contract=off)
 *   - Exact IEEE-754 bit-cast uint64 FNV-1a checksum and telemetry bits
 *
 * Bit-exact parity with Pure Zed (`dsp_mfcc_mel_filterbank.zed`).
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    N_UTTERANCES = 64,
    N_FRAMES = 64,
    FFT_N = 512,
    LOG2_N = 9,
    N_BINS = 257,
    HOP_N = 160,
    PCM_LEN = (N_FRAMES - 1) * HOP_N + FFT_N,
    N_MELS = 26,
    N_MFCC = 13,
    MEL_FB_LEN = N_MELS * N_BINS,
    DCT_LEN = N_MFCC * N_MELS
};

static const double SR_HZ = 16000.0;
static const double F_MIN_HZ = 80.0;
static const double F_MAX_HZ = 7600.0;
static const double PRE_EMPH = 0.97;
static const double MEL_FLOOR = 1.0e-10;
static const double LIFTER_L = 22.0;
static const double PI_VAL = 3.14159265358979323846;
static const double TWO_PI = 6.28318530717958647692;
static const double HALF_PI = 1.57079632679489661923;
static const double LN2_VAL = 0.6931471805599453;
static const double INV_LN10 = 0.4342944819032518;
static const double LN10_VAL = 2.302585092994046;
static const uint64_t FNV64_OFFSET = 0xcbf29ce484222325ULL;
static const uint64_t FNV64_PRIME = 0x00000100000001b3ULL;
static const int64_t INIT_SEED = 75109LL;

typedef struct {
    double *win;
    int *bitrev;
    double *tw_re;
    double *tw_im;
    double *mel_fb;
    int *mel_lo;
    int *mel_hi;
    double *dct_mat;
} MfccTables;

typedef struct {
    double *pcm;
    double *re;
    double *im;
    double *power;
    double *log_mel;
    double *mfcc;
} MfccScratch;

static int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5);
}

static int64_t floor_i64(double x) {
    int64_t k = (int64_t)x;
    return (double)k > x ? k - 1 : k;
}

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static double wrap_pi(double x) {
    int64_t q = floor_i64((x + PI_VAL) / TWO_PI);
    return x - (double)q * TWO_PI;
}

static double fast_sin(double x) {
    double r = wrap_pi(x);
    double u = r > HALF_PI ? PI_VAL - r : (r < 0.0 - HALF_PI ? 0.0 - PI_VAL - r : r);
    double u2 = u * u;
    double p1 = 1.0 / 6227020800.0;
    double p2 = (0.0 - 1.0) / 39916800.0 + u2 * p1;
    double p3 = 1.0 / 362880.0 + u2 * p2;
    double p4 = (0.0 - 1.0) / 5040.0 + u2 * p3;
    double p5 = 1.0 / 120.0 + u2 * p4;
    double p6 = (0.0 - 1.0) / 6.0 + u2 * p5;
    return u * (1.0 + u2 * p6);
}

static double fast_cos(double x) {
    return fast_sin(x + HALF_PI);
}

static double fast_exp(double x) {
    if (x < -300.0) {
        return 0.0;
    }
    if (x > 300.0) {
        return 1.0e130;
    }
    int64_t k = round_i64(x * 1.4426950408889634);
    double r = x - (double)k * (2977044471.0 / 4294967296.0)
               - (double)k * 1.9082149292705877e-10;
    double p1 = 1.0 / 362880.0
                + r * (1.0 / 3628800.0
                       + r * (1.0 / 39916800.0 + r * (1.0 / 479001600.0)));
    double p2 = 1.0 / 120.0
                + r * (1.0 / 720.0
                       + r * (1.0 / 5040.0 + r * (1.0 / 40320.0 + r * p1)));
    double p = 1.0
               + r * (1.0 + r * (0.5 + r * (1.0 / 6.0 + r * (1.0 / 24.0 + r * p2))));
    int64_t e = k >= 0 ? k : -k;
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

static double hz_to_mel(double hz) {
    return 2595.0 * (fast_ln(1.0 + hz / 700.0) * INV_LN10);
}

static double mel_to_hz(double mel) {
    return 700.0 * (fast_exp((mel / 2595.0) * LN10_VAL) - 1.0);
}

static uint64_t f64_to_u64_bits(double x) {
    if (x == 0.0) {
        return 0ULL;
    }
    uint64_t bits = 0ULL;
    memcpy(&bits, &x, sizeof(bits));
    return bits;
}

static uint64_t fnv64_mix_u64(uint64_t h, uint64_t w) {
    return (h ^ w) * FNV64_PRIME;
}

static int rev_bits(int x0) {
    int rev = 0;
    int x = x0;
    for (int b = 0; b < LOG2_N; b++) {
        rev = rev * 2 + (x & 1);
        x = x >> 1;
    }
    return rev;
}

static int build_tables(MfccTables *tb) {
    tb->win = (double *)calloc((size_t)FFT_N, sizeof(double));
    tb->bitrev = (int *)calloc((size_t)FFT_N, sizeof(int));
    tb->tw_re = (double *)calloc((size_t)(FFT_N / 2), sizeof(double));
    tb->tw_im = (double *)calloc((size_t)(FFT_N / 2), sizeof(double));
    tb->mel_fb = (double *)calloc((size_t)MEL_FB_LEN, sizeof(double));
    tb->mel_lo = (int *)calloc((size_t)N_MELS, sizeof(int));
    tb->mel_hi = (int *)calloc((size_t)N_MELS, sizeof(int));
    tb->dct_mat = (double *)calloc((size_t)DCT_LEN, sizeof(double));
    if (!tb->win || !tb->bitrev || !tb->tw_re || !tb->tw_im
        || !tb->mel_fb || !tb->mel_lo || !tb->mel_hi || !tb->dct_mat) {
        return 0;
    }

    for (int i = 0; i < FFT_N; i++) {
        tb->win[i] = 0.5 * (1.0 - fast_cos(TWO_PI * (double)i / (double)FFT_N));
        tb->bitrev[i] = rev_bits(i);
    }
    for (int k = 0; k < FFT_N / 2; k++) {
        double ang = (0.0 - TWO_PI) * (double)k / (double)FFT_N;
        tb->tw_re[k] = fast_cos(ang);
        tb->tw_im[k] = fast_sin(ang);
    }

    double mel_min = hz_to_mel(F_MIN_HZ);
    double mel_max = hz_to_mel(F_MAX_HZ);
    double mel_step = (mel_max - mel_min) / (double)(N_MELS + 1);
    double hz_pts[N_MELS + 2];
    for (int i = 0; i < N_MELS + 2; i++) {
        hz_pts[i] = mel_to_hz(mel_min + mel_step * (double)i);
    }

    double bin_hz = SR_HZ / (double)FFT_N;
    for (int m = 0; m < N_MELS; m++) {
        double f_left = hz_pts[m];
        double f_center = hz_pts[m + 1];
        double f_right = hz_pts[m + 2];
        double inv_up = 1.0 / (f_center - f_left);
        double inv_dn = 1.0 / (f_right - f_center);
        int lo = N_BINS;
        int hi = -1;
        for (int k = 0; k < N_BINS; k++) {
            double fk = (double)k * bin_hz;
            double w = 0.0;
            if (fk > f_left && fk <= f_center) {
                w = (fk - f_left) * inv_up;
            } else if (fk > f_center && fk < f_right) {
                w = (f_right - fk) * inv_dn;
            }
            tb->mel_fb[m * N_BINS + k] = w;
            if (w > 0.0) {
                if (k < lo) {
                    lo = k;
                }
                if (k > hi) {
                    hi = k;
                }
            }
        }
        if (hi < lo) {
            lo = 0;
            hi = 0;
        }
        tb->mel_lo[m] = lo;
        tb->mel_hi[m] = hi;
    }

    double s0 = sqrt(1.0 / (double)N_MELS);
    double sk = sqrt(2.0 / (double)N_MELS);
    for (int c = 0; c < N_MFCC; c++) {
        double scale = c == 0 ? s0 : sk;
        double lift = c == 0 ? 1.0 : 1.0 + 0.5 * LIFTER_L * fast_sin(PI_VAL * (double)c / LIFTER_L);
        double factor = scale * lift;
        for (int m = 0; m < N_MELS; m++) {
            double ang = PI_VAL * (double)c * ((double)m + 0.5) / (double)N_MELS;
            tb->dct_mat[c * N_MELS + m] = factor * fast_cos(ang);
        }
    }
    return 1;
}

static void free_tables(MfccTables *tb) {
    free(tb->win);
    free(tb->bitrev);
    free(tb->tw_re);
    free(tb->tw_im);
    free(tb->mel_fb);
    free(tb->mel_lo);
    free(tb->mel_hi);
    free(tb->dct_mat);
}

static int64_t synth_utterance_pcm(double *pcm, int64_t seed, int utt_idx) {
    int64_t s = seed;
    double f0 = 115.0 + (double)(utt_idx & 15) * 9.5;
    double f1 = 520.0 + (double)((utt_idx * 7) & 15) * 28.0;
    double f2 = 1650.0 + (double)((utt_idx * 11) & 15) * 65.0;
    double prev_x = 0.0;
    double ph0 = 0.0;
    double ph1 = 0.0;
    double ph2 = 0.0;
    double dph1 = TWO_PI * f1 / SR_HZ;
    double dph2 = TWO_PI * f2 / SR_HZ;

    for (int n = 0; n < PCM_LEN; n++) {
        s = lcg_next(s);
        double noise = ((double)(s & 65535LL) * (1.0 / 32768.0) - 1.0) * 0.025;
        double f0_inst = f0 + 18.0 * fast_sin(TWO_PI * (double)n * (1.0 / 4096.0));
        ph0 = wrap_pi(ph0 + TWO_PI * f0_inst / SR_HZ);
        ph1 = wrap_pi(ph1 + dph1);
        ph2 = wrap_pi(ph2 + dph2);
        double env = 0.65 + 0.35 * fast_sin(TWO_PI * (double)n * (1.0 / 2648.0));
        double raw = env * (0.45 * fast_sin(ph0)
                            + 0.28 * fast_sin(2.0 * ph0 + 0.3)
                            + 0.16 * fast_sin(ph1)
                            + 0.09 * fast_sin(ph2))
                     + noise;
        pcm[n] = raw - PRE_EMPH * prev_x;
        prev_x = raw;
    }
    return s;
}

static void fft_radix2(double *re, double *im, const MfccTables *tb) {
    int half = 1;
    for (int s = 0; s < LOG2_N; s++) {
        int m = half * 2;
        int step = FFT_N / m;
        for (int base = 0; base < FFT_N; base += m) {
            for (int j = 0; j < half; j++) {
                int idx = j * step;
                double wr = tb->tw_re[idx];
                double wi = tb->tw_im[idx];
                int p = base + j;
                int q = p + half;
                double ur = re[p];
                double ui = im[p];
                double vr = re[q];
                double vi = im[q];
                double tr = wr * vr - wi * vi;
                double ti = wr * vi + wi * vr;
                re[p] = ur + tr;
                im[p] = ui + ti;
                re[q] = ur - tr;
                im[q] = ui - ti;
            }
        }
        half = m;
    }
}

static void extract_frame_mfcc(
    const double *pcm,
    int frame_off,
    const MfccTables *tb,
    MfccScratch *sc
) {
    for (int i = 0; i < FFT_N; i++) {
        int r = tb->bitrev[i];
        sc->re[i] = pcm[frame_off + r] * tb->win[r];
        sc->im[i] = 0.0;
    }

    fft_radix2(sc->re, sc->im, tb);

    double inv_n = 1.0 / (double)FFT_N;
    for (int k = 0; k < N_BINS; k++) {
        double rk = sc->re[k];
        double ik = sc->im[k];
        sc->power[k] = (rk * rk + ik * ik) * inv_n;
    }

    for (int m = 0; m < N_MELS; m++) {
        int lo = tb->mel_lo[m];
        int hi = tb->mel_hi[m];
        int row = m * N_BINS;
        double e = 0.0;
        for (int k = lo; k <= hi; k++) {
            e = e + tb->mel_fb[row + k] * sc->power[k];
        }
        double clamped = e > MEL_FLOOR ? e : MEL_FLOOR;
        sc->log_mel[m] = fast_ln(clamped);
    }

    for (int c = 0; c < N_MFCC; c++) {
        int row = c * N_MELS;
        double acc = 0.0;
        for (int m = 0; m < N_MELS; m++) {
            acc = acc + tb->dct_mat[row + m] * sc->log_mel[m];
        }
        sc->mfcc[c] = acc;
    }
}

int main(void) {
    MfccTables tb;
    if (!build_tables(&tb)) {
        return 1;
    }

    MfccScratch sc;
    sc.pcm = (double *)calloc((size_t)PCM_LEN, sizeof(double));
    sc.re = (double *)calloc((size_t)FFT_N, sizeof(double));
    sc.im = (double *)calloc((size_t)FFT_N, sizeof(double));
    sc.power = (double *)calloc((size_t)N_BINS, sizeof(double));
    sc.log_mel = (double *)calloc((size_t)N_MELS, sizeof(double));
    sc.mfcc = (double *)calloc((size_t)N_MFCC, sizeof(double));
    if (!sc.pcm || !sc.re || !sc.im || !sc.power || !sc.log_mel || !sc.mfcc) {
        free_tables(&tb);
        return 1;
    }

    int64_t seed = INIT_SEED;
    uint64_t fnv = FNV64_OFFSET;
    double energy_sum = 0.0;
    double c0_sum = 0.0;

    for (int u = 0; u < N_UTTERANCES; u++) {
        seed = synth_utterance_pcm(sc.pcm, seed, u);
        for (int f = 0; f < N_FRAMES; f++) {
            extract_frame_mfcc(sc.pcm, f * HOP_N, &tb, &sc);
            c0_sum = c0_sum + sc.mfcc[0];
            for (int c = 0; c < N_MFCC; c++) {
                double val = sc.mfcc[c];
                energy_sum = energy_sum + val * val;
                fnv = fnv64_mix_u64(fnv, f64_to_u64_bits(val));
            }
        }
    }

    uint64_t e_bits = f64_to_u64_bits(energy_sum);
    uint64_t c0_bits = f64_to_u64_bits(c0_sum);
    printf("dsp_mfcc_mel_filterbank utterances=%d frames=%d fft_n=%d hop=%d mels=%d mfcc=%d "
           "energy_bits=%016llx c0_bits=%016llx checksum=%016llx\n",
           N_UTTERANCES, N_FRAMES, FFT_N, HOP_N, N_MELS, N_MFCC,
           (unsigned long long)e_bits,
           (unsigned long long)c0_bits,
           (unsigned long long)fnv);

    free(sc.pcm);
    free(sc.re);
    free(sc.im);
    free(sc.power);
    free(sc.log_mel);
    free(sc.mfcc);
    free_tables(&tb);
    return 0;
}
