/*
 * Deterministic Radix-2 STFT Overlap-Add Phase-Vocoder Benchmark (C99 Reference).
 *
 * Streaming 1024-point Hann-windowed STFT phase vocoder (75% analysis overlap,
 * 1.5x time-stretch synthesis hop) with radix-2 Cooley-Tukey FFT/IFFT,
 * Laroche-Dolson identity phase-locking around local spectral peaks, spectral
 * flux/centroid telemetry, and weighted overlap-add (WOLA) synthesis.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define FFT_N 1024
#define LOG2_N 10
#define N_BINS 513
#define HOP_A 256
#define HOP_S 384
#define FRAMES_PER_SCALE 128

static const double SR = 48000.0;
static const double RATIO = 1.5;
static const double PI_VAL = 3.14159265358979323846;
static const double TWO_PI = 6.28318530717958647692;
static const double HALF_PI = 1.57079632679489661923;
static const double QTR_PI = 0.78539816339744830962;
static const double TAN_PI_8 = 0.41421356237309504880;
static const double TAN_3PI_8 = 2.41421356237309504880;
static const double PEAK_THRESH = 0.05;
static const double EPS_W = 1.0e-2;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

typedef struct {
    double win[FFT_N];
    double tw_re[FFT_N / 2];
    double tw_im[FFT_N / 2];
    double omega[N_BINS];
    int bitrev[FFT_N];
} Tables;

typedef struct {
    double in_buf[FFT_N];
    double prev_ph[N_BINS];
    double prev_mag[N_BINS];
    double syn_ph[N_BINS];
    double ola[FFT_N];
    double wsum[FFT_N];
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
    Hash64 hash;
} Vocoder;

static int64_t round_i64(double v) {
    return (int64_t)(v >= 0.0 ? v + 0.5 : v - 0.5);
}

static int64_t floor_i64(double v) {
    int64_t k = (int64_t)v;
    return ((double)k > v) ? (k - 1) : k;
}

static double abs_f(double v) {
    return v < 0.0 ? -v : v;
}

static Hash64 fnv64_byte(Hash64 h, int b) {
    uint64_t xlo = (uint64_t)(h.lo ^ (uint32_t)(b & 255));
    uint64_t plo = xlo * 435ULL;
    uint64_t nhi = ((uint64_t)h.hi * 435ULL + (xlo & 0xFFFFFFULL) * 256ULL + (plo >> 32)) & 0xFFFFFFFFULL;
    Hash64 out;
    out.hi = (uint32_t)nhi;
    out.lo = (uint32_t)(plo & 0xFFFFFFFFULL);
    return out;
}

static Hash64 fnv64_i64(Hash64 h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h = fnv64_byte(h, (int)((u >> (k * 8)) & 255ULL));
    }
    return h;
}

static int parse_scale(const char *s) {
    if (!s || !s[0]) return 1;
    int64_t acc = 0;
    for (const char *p = s; *p; p++) {
        int d = (int)(unsigned char)(*p) - 48;
        if (d < 0 || d > 9 || acc > 1000000) return 1;
        acc = acc * 10 + d;
    }
    return (acc > 0 && acc <= 1000000) ? (int)acc : 1;
}

static double wrap_pi(double x) {
    int64_t q = floor_i64((x + PI_VAL) / TWO_PI);
    return x - (double)q * TWO_PI;
}

static double sin_a(double x) {
    double r = wrap_pi(x);
    double u = r;
    if (r > HALF_PI) {
        u = PI_VAL - r;
    } else if (r < -HALF_PI) {
        u = -PI_VAL - r;
    }
    double u2 = u * u;
    double p = 1.0 / 6227020800.0;
    p = -1.0 / 39916800.0 + u2 * p;
    p = 1.0 / 362880.0 + u2 * p;
    p = -1.0 / 5040.0 + u2 * p;
    p = 1.0 / 120.0 + u2 * p;
    p = -1.0 / 6.0 + u2 * p;
    return u * (1.0 + u2 * p);
}

static double cos_a(double x) {
    return sin_a(x + HALF_PI);
}

static double atan_core(double z) {
    double z2 = z * z;
    double p = 1.0 / 13.0;
    p = -1.0 / 11.0 + z2 * p;
    p = 1.0 / 9.0 + z2 * p;
    p = -1.0 / 7.0 + z2 * p;
    p = 1.0 / 5.0 + z2 * p;
    p = -1.0 / 3.0 + z2 * p;
    return z * (1.0 + z2 * p);
}

static double atan_pos(double t) {
    if (t <= TAN_PI_8) {
        return atan_core(t);
    } else if (t <= TAN_3PI_8) {
        return QTR_PI + atan_core((t - 1.0) / (t + 1.0));
    } else {
        return HALF_PI - atan_core(1.0 / t);
    }
}

static double atan2_a(double y, double x) {
    if (x > 0.0) {
        double ay = abs_f(y);
        double a = atan_pos(ay / x);
        return y < 0.0 ? -a : a;
    } else if (x < 0.0) {
        double ay = abs_f(y);
        double a = PI_VAL - atan_pos(ay / (-x));
        return y < 0.0 ? -a : a;
    } else {
        if (y > 0.0) return HALF_PI;
        if (y < 0.0) return -HALF_PI;
        return 0.0;
    }
}

static void build_tables(Tables *tb) {
    for (int i = 0; i < FFT_N; i++) {
        tb->win[i] = 0.5 * (1.0 - cos_a(TWO_PI * (double)i / (double)FFT_N));
        int rev = 0;
        int x = i;
        for (int b = 0; b < LOG2_N; b++) {
            rev = (rev << 1) | (x & 1);
            x >>= 1;
        }
        tb->bitrev[i] = rev;
    }
    for (int k = 0; k < FFT_N / 2; k++) {
        double ang = -TWO_PI * (double)k / (double)FFT_N;
        tb->tw_re[k] = cos_a(ang);
        tb->tw_im[k] = sin_a(ang);
    }
    for (int k = 0; k < N_BINS; k++) {
        tb->omega[k] = TWO_PI * (double)k * (double)HOP_A / (double)FFT_N;
    }
}

static void init_vocoder(Vocoder *st) {
    memset(st, 0, sizeof(*st));
    st->seed = 135792468;
    st->hash.hi = 3421674724U;
    st->hash.lo = 2216829733U;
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

static void fft_radix2(double *re, double *im, const Tables *tb) {
    for (int s = 0; s < LOG2_N; s++) {
        int half = 1 << s;
        int m = half << 1;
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
    }
}

static void phase_vocoder_step(Vocoder *st, const Tables *tb, double *re, double *im) {
    double mag[N_BINS];
    double ph[N_BINS];
    double base_syn[N_BINS];
    int is_peak[N_BINS];
    int left_pk[N_BINS];

    double cent_num = 0.0;
    double cent_den = 0.0;
    double flux = 0.0;

    for (int k = 0; k < N_BINS; k++) {
        double rk = re[k];
        double ik = im[k];
        double mk = sqrt(rk * rk + ik * ik);
        double pk = atan2_a(ik, rk);
        double dphi = wrap_pi(pk - st->prev_ph[k] - tb->omega[k]);
        double tf = tb->omega[k] + dphi;
        mag[k] = mk;
        ph[k] = pk;
        base_syn[k] = wrap_pi(st->syn_ph[k] + tf * RATIO);
        double dm = mk - st->prev_mag[k];
        if (dm > 0.0) flux += dm;
        cent_num += (double)k * mk;
        cent_den += mk;
        st->prev_ph[k] = pk;
        st->prev_mag[k] = mk;
    }

    int last_pk = -1;
    int64_t npks = 0;
    for (int k = 0; k < N_BINS; k++) {
        int pk_flag = 0;
        if (k > 0 && k < N_BINS - 1 && mag[k] > PEAK_THRESH
            && mag[k] >= mag[k - 1] && mag[k] >= mag[k + 1]) {
            pk_flag = 1;
            last_pk = k;
            npks++;
        }
        is_peak[k] = pk_flag;
        left_pk[k] = last_pk;
    }

    int next_pk = -1;
    for (int k = N_BINS - 1; k >= 0; k--) {
        if (is_peak[k]) next_pk = k;
        int lp = left_pk[k];
        int best = -1;
        if (lp >= 0 && next_pk >= 0) {
            best = (k - lp <= next_pk - k) ? lp : next_pk;
        } else if (lp >= 0) {
            best = lp;
        } else if (next_pk >= 0) {
            best = next_pk;
        }
        double fph = (best >= 0 && best != k)
            ? wrap_pi(base_syn[best] + (ph[k] - ph[best]))
            : base_syn[k];
        st->syn_ph[k] = fph;
        double cr = mag[k] * cos_a(fph);
        double ci = mag[k] * sin_a(fph);
        re[k] = cr;
        im[k] = ci;
        if (k > 0 && k < N_BINS - 1) {
            re[FFT_N - k] = cr;
            im[FFT_N - k] = -ci;
        }
    }

    st->peak_bins += npks;
    if (cent_den > EPS_W) {
        st->cent_sum += cent_num / cent_den;
    }
    st->flux_sum += flux;
}

static void wola_drain(Vocoder *st, const Tables *tb, const double *inv_re) {
    for (int i = 0; i < FFT_N; i++) {
        double w = tb->win[i];
        st->ola[i] += inv_re[i] * w;
        st->wsum[i] += w * w;
    }
    double prev_y = st->prev_y;
    double ssq = st->ssq;
    double peak = st->peak_amp;
    int64_t zcr = st->zcr;
    Hash64 h = st->hash;
    for (int i = 0; i < HOP_S; i++) {
        double ws = st->wsum[i];
        double y = (ws > EPS_W) ? (st->ola[i] / ws) : 0.0;
        ssq += y * y;
        double ay = abs_f(y);
        if (ay > peak) peak = ay;
        if ((prev_y < 0.0 && y >= 0.0) || (prev_y >= 0.0 && y < 0.0)) {
            zcr++;
        }
        prev_y = y;
        h = fnv64_i64(h, round_i64(y * 1000000.0));
    }
    for (int i = 0; i < FFT_N - HOP_S; i++) {
        st->ola[i] = st->ola[i + HOP_S];
        st->wsum[i] = st->wsum[i + HOP_S];
    }
    for (int i = FFT_N - HOP_S; i < FFT_N; i++) {
        st->ola[i] = 0.0;
        st->wsum[i] = 0.0;
    }
    st->prev_y = prev_y;
    st->ssq = ssq;
    st->peak_amp = peak;
    st->zcr = zcr;
    st->hash = h;
}

static void run_frame(Vocoder *st, const Tables *tb) {
    double re[FFT_N];
    double im[FFT_N];
    double ire[FFT_N];
    double iim[FFT_N];

    gen_input_hop(st);
    for (int i = 0; i < FFT_N; i++) {
        int r = tb->bitrev[i];
        re[r] = st->in_buf[i] * tb->win[i];
        im[r] = 0.0;
    }
    fft_radix2(re, im, tb);
    phase_vocoder_step(st, tb, re, im);

    for (int i = 0; i < FFT_N; i++) {
        int r = tb->bitrev[i];
        ire[r] = re[i];
        iim[r] = -im[i];
    }
    fft_radix2(ire, iim, tb);
    double inv_n = 1.0 / (double)FFT_N;
    for (int i = 0; i < FFT_N; i++) {
        ire[i] *= inv_n;
    }
    wola_drain(st, tb, ire);
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_scale(argv[1]) : 1;
    int frames = FRAMES_PER_SCALE * scale;
    int64_t total_out = (int64_t)frames * (int64_t)HOP_S;

    Tables tb;
    Vocoder st;
    build_tables(&tb);
    init_vocoder(&st);

    for (int f = 0; f < frames; f++) {
        run_frame(&st, &tb);
    }

    double rms = sqrt(st.ssq / (double)total_out);
    int64_t rms_e6 = round_i64(rms * 1000000.0);
    int64_t peak_e6 = round_i64(st.peak_amp * 1000000.0);
    int64_t cent_e4 = round_i64((st.cent_sum / (double)frames) * 10000.0);
    int64_t flux_e4 = round_i64((st.flux_sum / (double)frames) * 10000.0);

    printf("dsp_stft_phase_vocoder scale=%d fft_n=%d hop_a=%d hop_s=%d frames=%d samples=%lld\n",
           scale, FFT_N, HOP_A, HOP_S, frames, (long long)total_out);
    printf("result rms_e6=%lld peak_e6=%lld zcr=%lld peaks=%lld centroid_e4=%lld flux_e4=%lld out_fnv64=%08x%08x\n",
           (long long)rms_e6, (long long)peak_e6, (long long)st.zcr, (long long)st.peak_bins,
           (long long)cent_e4, (long long)flux_e4, st.hash.hi, st.hash.lo);
    return 0;
}
