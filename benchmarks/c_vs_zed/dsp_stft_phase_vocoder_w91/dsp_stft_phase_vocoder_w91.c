/* Deterministic Radix-4 Split FFT STFT Phase Vocoder Benchmark (C99 Reference).
 *
 * 1024-point (4^5) split-complex Radix-4 DIT FFT/IFFT, 75% analysis overlap (hop=256),
 * 1.5x time-stretch synthesis (hop=384), phase unwrapping, Laroche-Dolson rigid identity
 * phase-locking around local spectral peaks, Hann-windowed weighted overlap-add (WOLA),
 * and bit-exact 64-bit FNV-1a checksum parity with the Pure-Zed counterpart.
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define FFT_N 1024
#define RADIX4_STAGES 5
#define N_BINS 513
#define HOP_A 256
#define HOP_S 384
#define FRAMES_PER_SCALE 256

static const double SR = 48000.0;
static const double RATIO = 1.5;
static const double PI_VAL = 3.14159265358979323846;
static const double TWO_PI = 6.28318530717958647692;
static const double HALF_PI = 1.57079632679489661923;
static const double PEAK_THRESH = 0.05;
static const double EPS_W = 1.0e-2;
static const double INV_FFT_N = 1.0 / 1024.0;

typedef struct {
    double win[FFT_N];
    double tw_re[FFT_N];
    double tw_im[FFT_N];
    double omega[N_BINS];
    int rev4[FFT_N];
} Tables;

typedef struct {
    double in_buf[FFT_N];
    double re[FFT_N];
    double im[FFT_N];
    double mag[N_BINS];
    double ph[N_BINS];
    double base_syn[N_BINS];
    double prev_ph[N_BINS];
    double prev_mag[N_BINS];
    double syn_ph[N_BINS];
    double ola[FFT_N];
    double wsum[FFT_N];
    int is_peak[N_BINS];
    int left_pk[N_BINS];
    int right_pk[N_BINS];
    int64_t seed;
    int64_t sample_idx;
    double osc_ph;
    double prev_y;
    double ssq;
    double peak_amp;
    double cent_sum;
    double flux_sum;
    int64_t zcr;
    int64_t peak_bins;
    uint64_t pcm_hash;
    uint64_t spec_hash;
} Vocoder;

static inline int64_t round_i64(double v) {
    return (int64_t)(v >= 0.0 ? v + 0.5 : v - 0.5);
}

static inline int64_t floor_i64(double v) {
    int64_t k = (int64_t)v;
    return ((double)k > v) ? (k - 1) : k;
}

static inline double abs_f(double v) { return v < 0.0 ? (0.0 - v) : v; }

static inline uint64_t fnv64_step(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h ^= (u >> (k * 8)) & 0xffULL;
        h *= 1099511628211ULL;
    }
    return h;
}

static inline double wrap_pi(double x) {
    int64_t q = floor_i64((x + PI_VAL) / TWO_PI);
    return x - (double)q * TWO_PI;
}

static inline double sin_a(double x) {
    double r = wrap_pi(x);
    double u = (r > HALF_PI) ? (PI_VAL - r) : ((r < 0.0 - HALF_PI) ? (0.0 - PI_VAL - r) : r);
    double u2 = u * u;
    double p3 = 1.0 / 362880.0 + u2 * ((0.0 - 1.0) / 39916800.0 + u2 * (1.0 / 6227020800.0));
    double p6 = (0.0 - 1.0) / 6.0 + u2 * (1.0 / 120.0 + u2 * ((0.0 - 1.0) / 5040.0 + u2 * p3));
    return u * (1.0 + u2 * p6);
}

static inline double cos_a(double x) { return sin_a(x + HALF_PI); }

static inline double atan_core(double z) {
    double z2 = z * z;
    double p3 = 1.0 / 9.0 + z2 * ((0.0 - 1.0) / 11.0 + z2 * (1.0 / 13.0));
    double p6 = (0.0 - 1.0) / 3.0 + z2 * (1.0 / 5.0 + z2 * ((0.0 - 1.0) / 7.0 + z2 * p3));
    return z * (1.0 + z2 * p6);
}

static inline double atan_pos(double t) {
    if (t <= 0.41421356237309504880) return atan_core(t);
    if (t <= 2.41421356237309504880) return 0.78539816339744830962 + atan_core((t - 1.0) / (t + 1.0));
    return HALF_PI - atan_core(1.0 / t);
}

static inline double atan2_a(double y, double x) {
    if (x > 0.0) {
        double a = atan_pos(abs_f(y) / x);
        return y < 0.0 ? (0.0 - a) : a;
    }
    if (x < 0.0) {
        double a = PI_VAL - atan_pos(abs_f(y) / (0.0 - x));
        return y < 0.0 ? (0.0 - a) : a;
    }
    if (y > 0.0) return HALF_PI;
    if (y < 0.0) return 0.0 - HALF_PI;
    return 0.0;
}

static int rev_base4(int x0) {
    int rev = 0;
    int x = x0;
    for (int s = 0; s < RADIX4_STAGES; s++) {
        rev = rev * 4 + (x & 3);
        x >>= 2;
    }
    return rev;
}

static void build_tables(Tables *tb) {
    for (int i = 0; i < FFT_N; i++) {
        tb->win[i] = 0.5 * (1.0 - cos_a(TWO_PI * (double)i / (double)FFT_N));
        tb->rev4[i] = rev_base4(i);
        double ang = (0.0 - TWO_PI) * (double)i / (double)FFT_N;
        tb->tw_re[i] = cos_a(ang);
        tb->tw_im[i] = sin_a(ang);
    }
    for (int k = 0; k < N_BINS; k++) {
        tb->omega[k] = TWO_PI * (double)k * (double)HOP_A / (double)FFT_N;
    }
}

static void gen_input_hop(Vocoder *st) {
    for (int i = 0; i < FFT_N - HOP_A; i++) {
        st->in_buf[i] = st->in_buf[i + HOP_A];
    }
    int64_t seed = st->seed;
    int64_t n = st->sample_idx;
    double ph = st->osc_ph;
    for (int j = 0; j < HOP_A; j++) {
        seed = (seed * 1103515245LL + 12345LL) & 2147483647LL;
        double noise = ((double)(seed & 65535LL) / 32768.0 - 1.0) * 0.015;
        double f0 = 220.0 + 110.0 * sin_a(TWO_PI * (double)n / 24000.0);
        ph = wrap_pi(ph + TWO_PI * f0 / SR);
        double sig = 0.45 * sin_a(ph)
            + 0.25 * sin_a(2.0 * ph + 0.3)
            + 0.14 * sin_a(3.0 * ph - 0.5)
            + 0.08 * sin_a(5.0 * ph + 0.7)
            + noise;
        st->in_buf[FFT_N - HOP_A + j] = sig;
        n++;
    }
    st->seed = seed;
    st->sample_idx = n;
    st->osc_ph = ph;
}

static void fft_radix4_split(double *re, double *im, const Tables *tb) {
    int q = 1;
    for (int s = 0; s < RADIX4_STAGES; s++) {
        int m = q * 4;
        int step = FFT_N / m;
        for (int g = 0; g < FFT_N; g += m) {
            for (int j = 0; j < q; j++) {
                int i0 = g + j;
                int i1 = i0 + q;
                int i2 = i1 + q;
                int i3 = i2 + q;

                int tw1 = j * step;
                int tw2 = tw1 + tw1;
                int tw3 = tw2 + tw1;

                double w1r = tb->tw_re[tw1];
                double w1i = tb->tw_im[tw1];
                double w2r = tb->tw_re[tw2];
                double w2i = tb->tw_im[tw2];
                double w3r = tb->tw_re[tw3];
                double w3i = tb->tw_im[tw3];

                double t0r = re[i0];
                double t0i = im[i0];

                double x1r = re[i1];
                double x1i = im[i1];
                double t1r = x1r * w1r - x1i * w1i;
                double t1i = x1r * w1i + x1i * w1r;

                double x2r = re[i2];
                double x2i = im[i2];
                double t2r = x2r * w2r - x2i * w2i;
                double t2i = x2r * w2i + x2i * w2r;

                double x3r = re[i3];
                double x3i = im[i3];
                double t3r = x3r * w3r - x3i * w3i;
                double t3i = x3r * w3i + x3i * w3r;

                double a0r = t0r + t2r;
                double a0i = t0i + t2i;
                double a1r = t0r - t2r;
                double a1i = t0i - t2i;

                double b0r = t1r + t3r;
                double b0i = t1i + t3i;
                double b1r = t1r - t3r;
                double b1i = t1i - t3i;

                re[i0] = a0r + b0r;
                im[i0] = a0i + b0i;
                re[i1] = a1r + b1i;
                im[i1] = a1i - b1r;
                re[i2] = a0r - b0r;
                im[i2] = a0i - b0i;
                re[i3] = a1r - b1i;
                im[i3] = a1i + b1r;
            }
        }
        q = m;
    }
}

static void analyze_and_unwrap(Vocoder *st, const Tables *tb) {
    double mag_sum = 0.0;
    double w_sum = 0.0;
    double flux = 0.0;
    for (int k = 0; k < N_BINS; k++) {
        double rk = st->re[k];
        double ik = st->im[k];
        double m = sqrt(rk * rk + ik * ik);
        double p = atan2_a(ik, rk);
        double dphi = wrap_pi(p - st->prev_ph[k] - tb->omega[k]);
        double true_freq = tb->omega[k] + dphi;
        double bs = wrap_pi(st->syn_ph[k] + true_freq * RATIO);

        double dm = m - st->prev_mag[k];
        if (dm > 0.0) flux += dm;
        mag_sum += m;
        w_sum += (double)k * m;

        st->mag[k] = m;
        st->ph[k] = p;
        st->base_syn[k] = bs;
        st->prev_ph[k] = p;
        st->prev_mag[k] = m;
        st->is_peak[k] = 0;
    }
    if (mag_sum > 1.0e-12) {
        st->cent_sum += w_sum / mag_sum;
    }
    st->flux_sum += flux;
}

static void phase_lock_and_reconstruct(Vocoder *st) {
    int64_t npks = 0;
    for (int k = 2; k < N_BINS - 2; k++) {
        double mk = st->mag[k];
        if (mk > PEAK_THRESH
            && mk >= st->mag[k - 2]
            && mk >= st->mag[k - 1]
            && mk >= st->mag[k + 1]
            && mk >= st->mag[k + 2]) {
            st->is_peak[k] = 1;
            npks++;
        }
    }
    st->peak_bins += npks;

    int last_l = -1;
    for (int k = 0; k < N_BINS; k++) {
        if (st->is_peak[k] != 0) last_l = k;
        st->left_pk[k] = last_l;
    }
    int last_r = -1;
    for (int k = N_BINS - 1; k >= 0; k--) {
        if (st->is_peak[k] != 0) last_r = k;
        st->right_pk[k] = last_r;
    }

    uint64_t sh = st->spec_hash;
    for (int k = 0; k < N_BINS; k++) {
        int lp = st->left_pk[k];
        int rp = st->right_pk[k];
        int best_p = -1;
        if (lp >= 0 && rp >= 0) {
            best_p = ((k - lp) <= (rp - k)) ? lp : rp;
        } else if (lp >= 0) {
            best_p = lp;
        } else if (rp >= 0) {
            best_p = rp;
        }

        double sp = (best_p >= 0)
            ? wrap_pi(st->base_syn[best_p] + (st->ph[k] - st->ph[best_p]))
            : st->base_syn[k];
        st->syn_ph[k] = sp;

        double mk = st->mag[k];
        double rk = mk * cos_a(sp);
        double ik = (k == 0 || k == N_BINS - 1) ? 0.0 : (mk * sin_a(sp));
        st->re[k] = rk;
        st->im[k] = ik;
        if ((k & 7) == 0) {
            sh = fnv64_step(sh, round_i64(mk * 10000.0));
        }
    }
    st->spec_hash = sh;

    for (int k = 1; k < N_BINS - 1; k++) {
        st->re[FFT_N - k] = st->re[k];
        st->im[FFT_N - k] = 0.0 - st->im[k];
    }
}

static void overlap_add_step(Vocoder *st, const Tables *tb) {
    for (int i = 0; i < FFT_N; i++) {
        double w = tb->win[i];
        double x = st->re[i] * INV_FFT_N;
        st->ola[i] += x * w;
        st->wsum[i] += w * w;
    }

    double prev_y = st->prev_y;
    double ssq = st->ssq;
    double peak = st->peak_amp;
    int64_t zcr = st->zcr;
    uint64_t h = st->pcm_hash;

    for (int i = 0; i < HOP_S; i++) {
        double ws = st->wsum[i];
        double y = (ws > EPS_W) ? (st->ola[i] / ws) : st->ola[i];
        ssq += y * y;
        double ay = abs_f(y);
        if (ay > peak) peak = ay;
        if ((prev_y < 0.0 && y >= 0.0) || (prev_y >= 0.0 && y < 0.0)) {
            zcr++;
        }
        prev_y = y;
        h = fnv64_step(h, round_i64(y * 1000000.0));
    }

    st->prev_y = prev_y;
    st->ssq = ssq;
    st->peak_amp = peak;
    st->zcr = zcr;
    st->pcm_hash = h;

    for (int i = 0; i < FFT_N - HOP_S; i++) {
        st->ola[i] = st->ola[i + HOP_S];
        st->wsum[i] = st->wsum[i + HOP_S];
    }
    for (int i = FFT_N - HOP_S; i < FFT_N; i++) {
        st->ola[i] = 0.0;
        st->wsum[i] = 0.0;
    }
}

static void run_frame(Vocoder *st, const Tables *tb) {
    gen_input_hop(st);

    for (int i = 0; i < FFT_N; i++) {
        int r = tb->rev4[i];
        st->re[i] = st->in_buf[r] * tb->win[r];
        st->im[i] = 0.0;
    }
    fft_radix4_split(st->re, st->im, tb);

    analyze_and_unwrap(st, tb);
    phase_lock_and_reconstruct(st);

    /* Inverse FFT via conjugate-FFT using digit-reversed load from re/im */
    double tmp_re[FFT_N];
    double tmp_im[FFT_N];
    for (int i = 0; i < FFT_N; i++) {
        int r = tb->rev4[i];
        tmp_re[i] = st->re[r];
        tmp_im[i] = 0.0 - st->im[r];
    }
    for (int i = 0; i < FFT_N; i++) {
        st->re[i] = tmp_re[i];
        st->im[i] = tmp_im[i];
    }
    fft_radix4_split(st->re, st->im, tb);

    overlap_add_step(st, tb);
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        long v = strtol(argv[1], NULL, 10);
        if (v > 0 && v <= 1000000) scale = (int)v;
    }
    int frames = FRAMES_PER_SCALE * scale;

    Tables *tb = (Tables *)calloc(1, sizeof(Tables));
    Vocoder *st = (Vocoder *)calloc(1, sizeof(Vocoder));
    if (!tb || !st) return 1;

    build_tables(tb);
    st->seed = 135792468LL;
    st->pcm_hash = 14695981039346656037ULL;
    st->spec_hash = 14695981039346656037ULL;

    for (int f = 0; f < frames; f++) {
        run_frame(st, tb);
    }

    int64_t out_samples = (int64_t)frames * (int64_t)HOP_S;
    double rms = sqrt(st->ssq / (double)out_samples);
    double mean_cent = st->cent_sum / (double)frames;
    double mean_flux = st->flux_sum / (double)frames;

    printf("dsp_stft_phase_vocoder_w91 scale=%d fft=%d hop_a=%d hop_s=%d frames=%d out_samples=%lld\n",
           scale, FFT_N, HOP_A, HOP_S, frames, (long long)out_samples);
    printf("stats rms_e6=%lld peak_e6=%lld zcr=%lld peak_bins=%lld mean_cent_e4=%lld mean_flux_e4=%lld\n",
           (long long)round_i64(rms * 1000000.0),
           (long long)round_i64(st->peak_amp * 1000000.0),
           (long long)st->zcr,
           (long long)st->peak_bins,
           (long long)round_i64(mean_cent * 10000.0),
           (long long)round_i64(mean_flux * 10000.0));
    printf("result pcm_fnv64=%016llx spec_fnv64=%016llx\n",
           (unsigned long long)st->pcm_hash,
           (unsigned long long)st->spec_hash);

    free(st);
    free(tb);
    return 0;
}
