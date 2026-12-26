/*
 * Windowed MDCT/IMDCT Overlap-Add Filterbank + Bark-Band Energy Masking &
 * Dead-Zone Scalar Quantization Round-Trip Benchmark (C99, IEEE-754 f64).
 *
 * Bit-exact C99 counterpart to `dsp_opus_mdct_psychoacoustic.zed`.
 * Compile with: gcc -O3 -march=native -ffp-contract=off -Wall -Wextra -Werror ... -lm
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    MDCT_N = 256,
    FRAME_M = 512,
    FFT_N = 128,
    FFT_LOG2 = 7,
    NBANDS = 18,
    BASE_FRAMES = 512,
    PR_FRAMES = 4
};

static const double TWO_PI = 6.28318530717958647692;
static const double PI_VAL = 3.14159265358979323846;
static const double HALF_PI = 1.57079632679489661923;
static const double QTR_PI = 0.78539816339744830962;

static const int BAND_EDGES[NBANDS + 1] = {
    0, 2, 4, 6, 8, 10, 12, 15, 18, 22, 27, 33, 41, 51, 64, 82, 108, 152, 256
};

/* Absolute Threshold of Hearing (ATH) per Bark band in linear energy units. */
static const double ATH_LIN[NBANDS] = {
    2.5e-4, 1.2e-4, 7.0e-5, 4.5e-5, 3.0e-5, 2.2e-5,
    1.8e-5, 1.5e-5, 1.2e-5, 1.0e-5, 9.0e-6, 1.0e-5,
    1.3e-5, 2.0e-5, 3.5e-5, 8.0e-5, 2.5e-4, 9.0e-4
};

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

typedef struct {
    double win[FRAME_M];
    double tw_re[FFT_N];
    double tw_im[FFT_N];
    double fft_re[FFT_N];
    double fft_im[FFT_N];
    int bitrev[FFT_N];
    double spread[NBANDS * NBANDS];
} Tables;

typedef struct {
    double prev_in[MDCT_N];
    double ola_tail[MDCT_N];
    double prev_energy[NBANDS];
    double rate_gain;
    double osc_phase;
    double pcm_sig_e;
    double pcm_err_e;
    int64_t seed;
    int64_t nz_bins;
    int64_t masked_bands;
    int64_t qsum;
    Hash64 hash;
} CodecState;

static inline double abs_f(double x) {
    return x < 0.0 ? 0.0 - x : x;
}

static inline double clamp_f(double x, double lo, double hi) {
    if (x < lo) return lo;
    if (x > hi) return hi;
    return x;
}

static inline int64_t f2i(double x) {
    return (int64_t)x;
}

static Hash64 fnv_init(void) {
    Hash64 h;
    h.hi = 3421674724u;
    h.lo = 2216829733u;
    return h;
}

static Hash64 fnv_byte(Hash64 h, int64_t b) {
    uint64_t lo = (uint64_t)(h.lo ^ (uint32_t)(b & 255));
    uint64_t lp = lo * 435ull;
    uint64_t hi = (uint64_t)h.hi * 435ull + lo * 256ull + (lp >> 32);
    Hash64 r;
    r.hi = (uint32_t)(hi & 0xffffffffu);
    r.lo = (uint32_t)(lp & 0xffffffffu);
    return r;
}

static Hash64 fnv_u32(Hash64 h, int64_t v) {
    h = fnv_byte(h, v);
    h = fnv_byte(h, v >> 8);
    h = fnv_byte(h, v >> 16);
    h = fnv_byte(h, v >> 24);
    return h;
}

static Hash64 fnv_i64(Hash64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h = fnv_byte(h, (int64_t)((uv >> (k * 8)) & 255u));
    }
    return h;
}

static Hash64 fnv_f64(Hash64 h, double x) {
    if (x == 0.0) {
        return fnv_u32(fnv_u32(h, 0), 0);
    }
    int64_t sign = x < 0.0 ? 1 : 0;
    double m = abs_f(x);
    int64_t e = 1023;
    while ((m >= 2.0 && e < 2046) || (m < 1.0 && e > 0)) {
        if (m >= 2.0) {
            m = m * 0.5;
            e = (e & 2047) + 1;
        } else {
            m = m * 2.0;
            e = (e & 2047) - 1;
        }
    }
    int64_t eu = e & 2047;
    double t = (eu > 0 ? (m - 1.0) : (m * 0.5)) * 1048576.0;
    int64_t mh = f2i(t) & 1048575;
    int64_t ml = f2i((t - (double)mh) * 4294967296.0) & 0xffffffffll;
    int64_t hi_w = sign * 2147483648ll + eu * 1048576ll + mh;
    return fnv_u32(fnv_u32(h, ml), hi_w);
}

static double sin_f(double x) {
    double r = x - (double)f2i(x / TWO_PI) * TWO_PI;
    while (r > PI_VAL || r < 0.0 - PI_VAL) {
        if (r > PI_VAL) {
            r = r - TWO_PI;
        } else {
            r = r + TWO_PI;
        }
    }
    double s = r < 0.0 ? -1.0 : 1.0;
    double r3 = abs_f(r);
    double r4 = r3 > HALF_PI ? PI_VAL - r3 : r3;
    if (r4 <= QTR_PI) {
        double t2 = r4 * r4;
        double p = 0.0 - 1.0 / 39916800.0 + t2 * (1.0 / 6227020800.0);
        double p2 = 0.0 - 1.0 / 5040.0 + t2 * (1.0 / 362880.0 + t2 * p);
        return s * (r4 * (1.0 + t2 * (0.0 - 1.0 / 6.0 + t2 * (1.0 / 120.0 + t2 * p2))));
    } else {
        double t = HALF_PI - r4;
        double t2 = t * t;
        double p = 0.0 - 1.0 / 3628800.0 + t2 * (1.0 / 479001600.0);
        double p2 = 0.0 - 1.0 / 720.0 + t2 * (1.0 / 40320.0 + t2 * p);
        return s * (1.0 + t2 * (0.0 - 0.5 + t2 * (1.0 / 24.0 + t2 * p2)));
    }
}

static double cos_f(double x) {
    return sin_f(x + HALF_PI);
}

static double sqrt_f(double x) {
    if (x <= 0.0) return 0.0;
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

static void init_tables(Tables *tb) {
    for (int n = 0; n < FRAME_M; n++) {
        double s = sin_f(PI_VAL * ((double)n + 0.5) / (double)FRAME_M);
        tb->win[n] = sin_f(HALF_PI * s * s);
    }
    for (int j = 0; j < FFT_N; j++) {
        double a = (0.0 - PI_VAL) * (((double)j + 0.125) / (double)MDCT_N);
        tb->tw_re[j] = cos_f(a);
        tb->tw_im[j] = sin_f(a);
        double fa = (0.0 - TWO_PI) * ((double)j / (double)FFT_N);
        tb->fft_re[j] = cos_f(fa);
        tb->fft_im[j] = sin_f(fa);
        int r = 0;
        for (int b = 0; b < FFT_LOG2; b++) {
            r = (r << 1) | ((j >> b) & 1);
        }
        tb->bitrev[j] = r;
    }
    /* Asymmetric Bark spreading matrix: 15 dB/Bark upward, 27 dB/Bark downward. */
    const double r_up = 0.03162277660168379332;
    const double r_dn = 0.00199526231496887960;
    for (int b = 0; b < NBANDS; b++) {
        double row_sum = 0.0;
        for (int j = 0; j < NBANDS; j++) {
            double v = 1.0;
            if (b > j) {
                for (int d = 0; d < b - j; d++) v = v * r_up;
            } else if (b < j) {
                for (int d = 0; d < j - b; d++) v = v * r_dn;
            }
            tb->spread[b * NBANDS + j] = v;
            row_sum = row_sum + v;
        }
        double inv = 1.0 / row_sum;
        for (int j = 0; j < NBANDS; j++) {
            tb->spread[b * NBANDS + j] = tb->spread[b * NBANDS + j] * inv;
        }
    }
}

static void fft_128(const Tables *tb, const double *re_in, const double *im_in,
                    double *ar, double *ai) {
    for (int i = 0; i < FFT_N; i++) {
        int r = tb->bitrev[i];
        ar[i] = re_in[r];
        ai[i] = im_in[r];
    }
    int half = 1;
    while (half < FFT_N) {
        int step = half * 2;
        int stride = FFT_N / step;
        for (int start = 0; start < FFT_N; start += step) {
            for (int j = 0; j < half; j++) {
                int idx = j * stride;
                double wr = tb->fft_re[idx];
                double wi = tb->fft_im[idx];
                int u = start + j;
                int v = u + half;
                double tr = wr * ar[v] - wi * ai[v];
                double ti = wr * ai[v] + wi * ar[v];
                ar[v] = ar[u] - tr;
                ai[v] = ai[u] - ti;
                ar[u] = ar[u] + tr;
                ai[u] = ai[u] + ti;
            }
        }
        half = step;
    }
}

static void dct4_fast(const Tables *tb, const double *u, double *out) {
    double re[FFT_N], im[FFT_N], ar[FFT_N], ai[FFT_N];
    for (int j = 0; j < FFT_N; j++) {
        double a = u[2 * j];
        double b = u[MDCT_N - 1 - 2 * j];
        double cr = tb->tw_re[j];
        double ci = tb->tw_im[j];
        re[j] = a * cr - b * ci;
        im[j] = a * ci + b * cr;
    }
    fft_128(tb, re, im, ar, ai);
    for (int k = 0; k < FFT_N; k++) {
        double cr = tb->tw_re[k];
        double ci = tb->tw_im[k];
        double yr = ar[k] * cr - ai[k] * ci;
        double yi = ar[k] * ci + ai[k] * cr;
        out[2 * k] = yr;
        out[MDCT_N - 1 - 2 * k] = 0.0 - yi;
    }
}

static void mdct_fast(const Tables *tb, const double *xw, double *spec) {
    double u[MDCT_N];
    for (int m = 0; m < FFT_N; m++) {
        u[m] = 0.0 - xw[MDCT_N + FFT_N - 1 - m] - xw[MDCT_N + FFT_N + m];
    }
    for (int m = FFT_N; m < MDCT_N; m++) {
        u[m] = xw[m - FFT_N] - xw[MDCT_N + FFT_N - 1 - m];
    }
    dct4_fast(tb, u, spec);
}

static void imdct_fast(const Tables *tb, const double *spec, double *y) {
    double u[MDCT_N];
    dct4_fast(tb, spec, u);
    const double sc = 2.0 / (double)MDCT_N;
    for (int n = 0; n < FFT_N; n++) {
        y[n] = u[n + FFT_N] * sc;
    }
    for (int n = FFT_N; n < MDCT_N + FFT_N; n++) {
        y[n] = (0.0 - u[MDCT_N + FFT_N - 1 - n]) * sc;
    }
    for (int n = MDCT_N + FFT_N; n < FRAME_M; n++) {
        y[n] = (0.0 - u[n - (MDCT_N + FFT_N)]) * sc;
    }
}

static void gen_frame_pcm(int frame_idx, int64_t *seed, double *osc_phase, double *cur) {
    double f_mod = 440.0 + 380.0 * (double)(frame_idx & 31) / 31.0;
    double inc = TWO_PI * f_mod / 48000.0;
    double env = 0.35 + 0.55 * abs_f(sin_f((double)(frame_idx + 1) * 0.43));
    int64_t s = *seed;
    double ph = *osc_phase;
    for (int n = 0; n < MDCT_N; n++) {
        s = (s * 1103515245ll + 12345ll) & 2147483647ll;
        double noise = ((double)s / 1073741824.0 - 1.0) * 0.04;
        double t1 = 0.55 * sin_f(ph);
        double t2 = 0.28 * sin_f(ph * 3.0 + 0.7);
        double t3 = 0.14 * cos_f(ph * 7.25 - 0.3);
        cur[n] = env * (t1 + t2 + t3) + noise;
        ph = ph + inc;
        if (ph >= TWO_PI) ph = ph - TWO_PI;
    }
    *seed = s;
    *osc_phase = ph;
}

static int verify_ola_pr(const Tables *tb) {
    double prev_in[MDCT_N];
    double ola_tail[MDCT_N];
    double cur[MDCT_N];
    double xw[FRAME_M];
    double spec[MDCT_N];
    double y[FRAME_M];
    for (int i = 0; i < MDCT_N; i++) {
        prev_in[i] = 0.0;
        ola_tail[i] = 0.0;
    }
    int64_t seed = 987654321ll;
    double ph = 0.0;
    double max_err = 0.0;
    for (int f = 0; f < PR_FRAMES; f++) {
        gen_frame_pcm(f, &seed, &ph, cur);
        for (int n = 0; n < MDCT_N; n++) {
            xw[n] = prev_in[n] * tb->win[n];
            xw[n + MDCT_N] = cur[n] * tb->win[n + MDCT_N];
        }
        mdct_fast(tb, xw, spec);
        imdct_fast(tb, spec, y);
        for (int n = 0; n < MDCT_N; n++) {
            double out_n = ola_tail[n] + y[n] * tb->win[n];
            if (f >= 1) {
                double e = abs_f(out_n - prev_in[n]);
                if (e > max_err) max_err = e;
            }
            ola_tail[n] = y[n + MDCT_N] * tb->win[n + MDCT_N];
            prev_in[n] = cur[n];
        }
    }
    return max_err < 1.0e-11 ? 1 : 0;
}

static void process_frame(const Tables *tb, int frame_idx, CodecState *st) {
    double cur[MDCT_N];
    double xw[FRAME_M];
    double spec[MDCT_N];
    double spec_q[MDCT_N];
    double y[FRAME_M];
    double band_e[NBANDS];
    double tonal[NBANDS];
    double thresh[NBANDS];
    double step_sz[NBANDS];

    gen_frame_pcm(frame_idx, &st->seed, &st->osc_phase, cur);
    for (int n = 0; n < MDCT_N; n++) {
        xw[n] = st->prev_in[n] * tb->win[n];
        xw[n + MDCT_N] = cur[n] * tb->win[n + MDCT_N];
    }
    mdct_fast(tb, xw, spec);

    /* 1. Bark-band energy & tonality estimation. */
    for (int b = 0; b < NBANDS; b++) {
        int lo = BAND_EDGES[b];
        int hi = BAND_EDGES[b + 1];
        double w_b = (double)(hi - lo);
        double e = 0.0;
        double pk = 0.0;
        for (int k = lo; k < hi; k++) {
            double p = spec[k] * spec[k];
            e = e + p;
            if (p > pk) pk = p;
        }
        band_e[b] = e;
        double mean_p = e / w_b;
        double papr = pk / (mean_p + 1.0e-12);
        tonal[b] = clamp_f((papr - 1.0) / (w_b - 1.0 + 1.0e-6), 0.0, 1.0);
    }

    /* 2. Bark spreading + temporal forward masking + ATH threshold + step size. */
    int64_t frame_masked = 0;
    for (int b = 0; b < NBANDS; b++) {
        double sp = 0.0;
        int row = b * NBANDS;
        for (int j = 0; j < NBANDS; j++) {
            sp = sp + tb->spread[row + j] * band_e[j];
        }
        double comb = sp + 0.20 * st->prev_energy[b];
        double offset = 0.06 + 0.20 * (1.0 - tonal[b]);
        double th = comb * offset;
        if (th < ATH_LIN[b]) th = ATH_LIN[b];
        thresh[b] = th;
        if (band_e[b] <= th) frame_masked = frame_masked + 1;
        double w_b = (double)(BAND_EDGES[b + 1] - BAND_EDGES[b]);
        double raw_step = sqrt_f(12.0 * th / w_b) * st->rate_gain;
        step_sz[b] = clamp_f(raw_step, 1.0e-4, 2.5);
    }

    /* 3. Dead-zone scalar quantization & dequantization round-trip. */
    int64_t frame_nz = 0;
    int64_t frame_qsum = 0;
    Hash64 h = st->hash;
    for (int b = 0; b < NBANDS; b++) {
        int lo = BAND_EDGES[b];
        int hi = BAND_EDGES[b + 1];
        double stp = step_sz[b];
        for (int k = lo; k < hi; k++) {
            double x = spec[k];
            double ax = abs_f(x);
            double mag = ax / stp - 0.15;
            int64_t qm = mag > 0.0 ? f2i(mag + 0.5) : 0;
            if (qm > 32767) qm = 32767;
            int64_t q = x < 0.0 ? (0 - qm) : qm;
            if (qm > 0) {
                frame_nz = frame_nz + 1;
                frame_qsum = frame_qsum + qm;
                double rec = ((double)q + (q > 0 ? 0.12 : -0.12)) * stp;
                spec_q[k] = rec;
            } else {
                spec_q[k] = 0.0;
            }
            if ((k & 7) == 0) {
                h = fnv_u32(h, q);
            }
        }
        st->prev_energy[b] = band_e[b];
        h = fnv_f64(h, thresh[b]);
    }

    /* Smooth deterministic rate-control gain update. */
    double err_nz = (double)(frame_nz - 96) / 256.0;
    st->rate_gain = clamp_f(st->rate_gain * (1.0 + 0.18 * err_nz), 0.55, 1.85);

    /* 4. Inverse MDCT + overlap-add synthesis + fidelity accounting. */
    imdct_fast(tb, spec_q, y);
    double sig_add = 0.0;
    double err_add = 0.0;
    for (int n = 0; n < MDCT_N; n++) {
        double out_n = st->ola_tail[n] + y[n] * tb->win[n];
        if (frame_idx >= 1) {
            double ref_n = st->prev_in[n];
            double d = out_n - ref_n;
            sig_add = sig_add + ref_n * ref_n;
            err_add = err_add + d * d;
        }
        if ((n & 7) == 0) {
            h = fnv_f64(h, out_n);
        }
        st->ola_tail[n] = y[n + MDCT_N] * tb->win[n + MDCT_N];
        st->prev_in[n] = cur[n];
    }

    st->pcm_sig_e = st->pcm_sig_e + sig_add;
    st->pcm_err_e = st->pcm_err_e + err_add;
    st->nz_bins = st->nz_bins + frame_nz;
    st->masked_bands = st->masked_bands + frame_masked;
    st->qsum = st->qsum + frame_qsum;
    st->hash = h;
}

static int parse_pos_int(const char *s) {
    if (!s || !s[0]) return 0;
    int64_t a = 0;
    for (int i = 0; s[i]; i++) {
        int d = (int)(unsigned char)s[i] - 48;
        if (d < 0 || d > 9 || a > 1000000) return 0;
        a = a * 10 + d;
    }
    return (a > 0 && a <= 1000000) ? (int)a : 0;
}

static int parse_scale(int argc, char **argv) {
    int found = 0;
    for (int i = 0; i < argc && found == 0; i++) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            int v = parse_pos_int(argv[i + 1]);
            found = v > 0 ? v : 1;
        }
    }
    int v1 = found > 0 ? found : (argc > 1 ? parse_pos_int(argv[1]) : 1);
    return v1 > 0 ? v1 : 1;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    int total_frames = BASE_FRAMES * scale;
    Tables tb;
    init_tables(&tb);

    int pr_ok = verify_ola_pr(&tb);

    CodecState st;
    memset(&st, 0, sizeof(st));
    st.rate_gain = 1.0;
    st.seed = 135792468ll;
    st.hash = fnv_init();

    for (int f = 0; f < total_frames; f++) {
        process_frame(&tb, f, &st);
    }

    int64_t total_samples = (int64_t)total_frames * (int64_t)MDCT_N;
    int64_t snr_x100 = f2i((st.pcm_sig_e / (st.pcm_err_e + 1.0e-12)) * 100.0 + 0.5);

    Hash64 hf = fnv_i64(fnv_i64(fnv_i64(st.hash, total_frames), st.nz_bins), st.masked_bands);
    hf = fnv_i64(fnv_i64(fnv_i64(hf, st.qsum), snr_x100), pr_ok);

    int ok = (pr_ok == 1 && st.nz_bins > 0 && st.masked_bands > 0 && snr_x100 >= 1000) ? 1 : 0;
    printf("dsp_opus_mdct_psychoacoustic scale=%d frames=%d samples=%lld bands=%d"
           " nz_bins=%lld masked=%lld qsum=%lld snr_x100=%lld pr_ok=%d ok=%d"
           " checksum=%08x%08x\n",
           scale, total_frames, (long long)total_samples, NBANDS,
           (long long)st.nz_bins, (long long)st.masked_bands, (long long)st.qsum,
           (long long)snr_x100, pr_ok, ok, hf.hi, hf.lo);
    return ok ? 0 : 1;
}
