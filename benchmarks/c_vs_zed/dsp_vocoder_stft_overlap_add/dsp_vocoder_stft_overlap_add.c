/*
 * Phase Vocoder STFT Analysis + Hann Window + Weighted Overlap-Add Synthesis Benchmark (C99).
 *
 * Streaming 512-point Hann-windowed STFT phase vocoder (75% analysis overlap, 1.5x time-stretch
 * synthesis hop) with radix-2 Cooley-Tukey FFT/IFFT, moving-average spectral envelope shaping,
 * spectral-flux transient phase reset, identity phase-locking around local magnitude peaks,
 * and weighted overlap-add (WOLA) synthesis checksum.
 *
 * Bit-exact IEEE-754 double parity with Zed (dsp_vocoder_stft_overlap_add.zed).
 */

#include <inttypes.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    FFT_N = 512,
    LOG2_N = 9,
    N_BINS = 257,
    HOP_A = 128,
    HOP_S = 192,
    FRAMES_PER_SCALE = 640
};

static const double SR = 44100.0;
static const double RATIO = 1.5;
static const double PI_VAL = 3.14159265358979323846;
static const double TWO_PI = 6.28318530717958647692;
static const double HALF_PI = 1.57079632679489661923;
static const double QTR_PI = 0.78539816339744830962;
static const double TAN_PI_8 = 0.41421356237309504880;
static const double TAN_3PI_8 = 2.41421356237309504880;
static const double PEAK_THRESH = 0.04;
static const double TRANSIENT_THRESH = 38.0;
static const double EPS_W = 1.0e-2;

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
    int64_t transient_frames;
    uint64_t hash;
} Vocoder;

static inline int64_t round_i64(double v) {
    return (int64_t)(v >= 0.0 ? v + 0.5 : v - 0.5);
}

static inline int64_t floor_i64(double v) {
    int64_t k = (int64_t)v;
    return ((double)k > v) ? (k - 1) : k;
}

static inline double abs_f(double v) {
    return v < 0.0 ? -v : v;
}

static inline uint64_t fnv64_byte(uint64_t h, uint8_t b) {
    h ^= (uint64_t)b;
    h *= 0x100000001b3ULL;
    return h;
}

static inline uint64_t fnv64_i64(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h = fnv64_byte(h, (uint8_t)((u >> (k * 8)) & 0xffULL));
    }
    return h;
}

static inline double wrap_pi(double x) {
    int64_t q = floor_i64((x + PI_VAL) / TWO_PI);
    return x - (double)q * TWO_PI;
}

static double sin_a(double x) {
    double r = wrap_pi(x);
    double u = r > HALF_PI ? (PI_VAL - r) : (r < -HALF_PI ? (-PI_VAL - r) : r);
    double u2 = u * u;
    double p1 = 1.0 / 6227020800.0;
    double p2 = -1.0 / 39916800.0 + u2 * p1;
    double p3 = 1.0 / 362880.0 + u2 * p2;
    double p4 = -1.0 / 5040.0 + u2 * p3;
    double p5 = 1.0 / 120.0 + u2 * p4;
    double p6 = -1.0 / 6.0 + u2 * p5;
    return u * (1.0 + u2 * p6);
}

static inline double cos_a(double x) {
    return sin_a(x + HALF_PI);
}

static double atan_core(double z) {
    double z2 = z * z;
    double p1 = 1.0 / 13.0;
    double p2 = -1.0 / 11.0 + z2 * p1;
    double p3 = 1.0 / 9.0 + z2 * p2;
    double p4 = -1.0 / 7.0 + z2 * p3;
    double p5 = 1.0 / 5.0 + z2 * p4;
    double p6 = -1.0 / 3.0 + z2 * p5;
    return z * (1.0 + z2 * p6);
}

static double atan_pos(double t) {
    if (t <= TAN_PI_8) {
        return atan_core(t);
    }
    if (t <= TAN_3PI_8) {
        return QTR_PI + atan_core((t - 1.0) / (t + 1.0));
    }
    return HALF_PI - atan_core(1.0 / t);
}

static double atan2_a(double y, double x) {
    if (x > 0.0) {
        double a = atan_pos(abs_f(y) / x);
        return y < 0.0 ? -a : a;
    }
    if (x < 0.0) {
        double a = PI_VAL - atan_pos(abs_f(y) / (-x));
        return y < 0.0 ? -a : a;
    }
    if (y > 0.0) {
        return HALF_PI;
    }
    if (y < 0.0) {
        return -HALF_PI;
    }
    return 0.0;
}

static int rev_bits(int x) {
    int rev = 0;
    for (int b = 0; b < LOG2_N; b++) {
        rev = rev * 2 + (x & 1);
        x >>= 1;
    }
    return rev;
}

static void build_tables(Tables *tb) {
    for (int i = 0; i < FFT_N; i++) {
        tb->win[i] = 0.5 * (1.0 - cos_a(TWO_PI * (double)i / (double)FFT_N));
        tb->bitrev[i] = rev_bits(i);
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
    st->seed = 246813579LL;
    st->hash = 0xcbf29ce484222325ULL;
}

static void gen_input_hop(Vocoder *st, int frame_idx) {
    for (int i = 0; i < FFT_N - HOP_A; i++) {
        st->in_buf[i] = st->in_buf[i + HOP_A];
    }
    int is_burst = (frame_idx % 24 == 7) ? 1 : 0;
    for (int j = 0; j < HOP_A; j++) {
        st->seed = (st->seed * 1103515245LL + 12345LL) & 2147483647LL;
        double noise = ((double)(st->seed & 65535LL) / 32768.0 - 1.0) * 0.018;
        double n = (double)st->sample_idx;
        double f0 = 196.0 + 74.0 * sin_a(TWO_PI * n / 18000.0);
        st->osc_ph = wrap_pi(st->osc_ph + TWO_PI * f0 / SR);
        double sig = 0.42 * sin_a(st->osc_ph)
            + 0.24 * sin_a(2.0 * st->osc_ph + 0.35)
            + 0.15 * sin_a(3.0 * st->osc_ph - 0.45)
            + 0.09 * sin_a(5.0 * st->osc_ph + 0.65)
            + noise;
        if (is_burst) {
            double env = 1.0 - (double)j / (double)HOP_A;
            sig += 0.35 * env * env * sin_a(TWO_PI * 1760.0 * (double)j / SR);
        }
        st->in_buf[FFT_N - HOP_A + j] = sig;
        st->sample_idx++;
    }
}

static void fft_radix2(double *re, double *im, const Tables *tb) {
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

static void process_frame(Vocoder *st, const Tables *tb, int frame_idx) {
    double re[FFT_N];
    double im[FFT_N];
    double mag[N_BINS];
    double ph[N_BINS];
    double base_syn[N_BINS];
    double env[N_BINS];
    int is_peak[N_BINS];
    int left_pk[N_BINS];
    int right_pk[N_BINS];

    gen_input_hop(st, frame_idx);

    for (int i = 0; i < FFT_N; i++) {
        int r = tb->bitrev[i];
        re[i] = st->in_buf[r] * tb->win[r];
        im[i] = 0.0;
    }
    fft_radix2(re, im, tb);

    double cnum = 0.0;
    double cden = 0.0;
    double flux = 0.0;
    for (int k = 0; k < N_BINS; k++) {
        double rk = re[k];
        double ik = im[k];
        double mk = sqrt(rk * rk + ik * ik);
        double pk = atan2_a(ik, rk);
        double om = tb->omega[k];
        double dphi = wrap_pi(pk - st->prev_ph[k] - om);
        double tf = om + dphi;
        double dm = mk - st->prev_mag[k];
        mag[k] = mk;
        ph[k] = pk;
        base_syn[k] = wrap_pi(st->syn_ph[k] + tf * RATIO);
        st->prev_ph[k] = pk;
        st->prev_mag[k] = mk;
        cnum += (double)k * mk;
        cden += mk;
        if (dm > 0.0) {
            flux += dm;
        }
    }

    double cent = cden > 1.0e-12 ? (cnum / cden) : 0.0;
    st->cent_sum += cent;
    st->flux_sum += flux;
    st->hash = fnv64_i64(st->hash, round_i64(flux * 1.0e6));
    st->hash = fnv64_i64(st->hash, round_i64(cent * 1.0e6));

    /* 5-bin triangular moving-average spectral envelope */
    for (int k = 0; k < N_BINS; k++) {
        double m0 = k >= 2 ? mag[k - 2] : mag[0];
        double m1 = k >= 1 ? mag[k - 1] : mag[0];
        double m2 = mag[k];
        double m3 = (k + 1 < N_BINS) ? mag[k + 1] : mag[N_BINS - 1];
        double m4 = (k + 2 < N_BINS) ? mag[k + 2] : mag[N_BINS - 1];
        env[k] = (m0 + 2.0 * m1 + 3.0 * m2 + 2.0 * m3 + m4) / 9.0;
    }

    int is_transient = (frame_idx > 0 && flux > TRANSIENT_THRESH) ? 1 : 0;
    if (is_transient) {
        st->transient_frames++;
        for (int k = 0; k < N_BINS; k++) {
            st->syn_ph[k] = ph[k];
        }
    } else {
        int last_l = -1;
        for (int k = 0; k < N_BINS; k++) {
            int pk_flag = 0;
            if (k >= 2 && k <= N_BINS - 3) {
                double mk = mag[k];
                if (mk > PEAK_THRESH && mk >= mag[k - 1] && mk >= mag[k + 1]) {
                    pk_flag = 1;
                }
            }
            is_peak[k] = pk_flag;
            if (pk_flag) {
                last_l = k;
                st->peak_bins++;
            }
            left_pk[k] = last_l;
        }
        int last_r = -1;
        for (int k = N_BINS - 1; k >= 0; k--) {
            if (is_peak[k]) {
                last_r = k;
            }
            right_pk[k] = last_r;
        }
        for (int k = 0; k < N_BINS; k++) {
            int lp = left_pk[k];
            int rp = right_pk[k];
            int chosen = -1;
            if (lp >= 0 && rp >= 0) {
                chosen = (k - lp <= rp - k) ? lp : rp;
            } else if (lp >= 0) {
                chosen = lp;
            } else if (rp >= 0) {
                chosen = rp;
            }
            if (chosen >= 0) {
                st->syn_ph[k] = wrap_pi(base_syn[chosen] + (ph[k] - ph[chosen]));
            } else {
                st->syn_ph[k] = base_syn[k];
            }
        }
    }

    /* Rebuild Hermitian-symmetric spectrum with soft spectral-envelope shaping */
    double sre[FFT_N];
    double sim[FFT_N];
    for (int k = 0; k < N_BINS; k++) {
        double smag = 0.85 * mag[k] + 0.15 * env[k];
        double sp = st->syn_ph[k];
        sre[k] = smag * cos_a(sp);
        sim[k] = smag * sin_a(sp);
    }
    for (int k = 1; k < FFT_N / 2; k++) {
        sre[FFT_N - k] = sre[k];
        sim[FFT_N - k] = -sim[k];
    }

    /* Inverse FFT via conjugate forward FFT */
    for (int i = 0; i < FFT_N; i++) {
        int r = tb->bitrev[i];
        re[i] = sre[r];
        im[i] = -sim[r];
    }
    fft_radix2(re, im, tb);

    double inv_n = 1.0 / (double)FFT_N;
    for (int i = 0; i < FFT_N; i++) {
        double y = re[i] * inv_n;
        double w = tb->win[i];
        st->ola[i] += y * w;
        st->wsum[i] += w * w;
    }

    /* Drain HOP_S normalized samples & update telemetry/checksum */
    for (int i = 0; i < HOP_S; i++) {
        double denom = st->wsum[i] > EPS_W ? st->wsum[i] : 1.0;
        double y = st->ola[i] / denom;
        double ay = abs_f(y);
        st->ssq += y * y;
        if (ay > st->peak_amp) {
            st->peak_amp = ay;
        }
        if ((st->prev_y < 0.0 && y >= 0.0) || (st->prev_y >= 0.0 && y < 0.0)) {
            st->zcr++;
        }
        st->prev_y = y;
        st->hash = fnv64_i64(st->hash, round_i64(y * 1.0e6));
    }

    for (int i = 0; i < FFT_N - HOP_S; i++) {
        st->ola[i] = st->ola[i + HOP_S];
        st->wsum[i] = st->wsum[i + HOP_S];
    }
    for (int i = FFT_N - HOP_S; i < FFT_N; i++) {
        st->ola[i] = 0.0;
        st->wsum[i] = 0.0;
    }
}

static int parse_pos_int(const char *s, int def_val) {
    if (s == NULL || s[0] == '\0') {
        return def_val;
    }
    int64_t acc = 0;
    for (size_t i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9' || acc > 1000000) {
            return def_val;
        }
        acc = acc * 10 + (s[i] - '0');
    }
    if (acc > 0 && acc <= 1000000) {
        return (int)acc;
    }
    return def_val;
}

static int parse_cli_scale(int argc, char **argv) {
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            return parse_pos_int(argv[i + 1], 1);
        }
        if (strncmp(argv[i], "--scale=", 8) == 0) {
            return parse_pos_int(argv[i] + 8, 1);
        }
    }
    if (argc > 1 && argv[1][0] != '-') {
        return parse_pos_int(argv[1], 1);
    }
    return 1;
}

int main(int argc, char **argv) {
    int scale = parse_cli_scale(argc, argv);
    int frames = FRAMES_PER_SCALE * scale;

    Tables tb;
    build_tables(&tb);

    Vocoder st;
    init_vocoder(&st);

    for (int f = 0; f < frames; f++) {
        process_frame(&st, &tb, f);
    }

    int64_t out_samples = (int64_t)frames * (int64_t)HOP_S;
    double rms = sqrt(st.ssq / (double)out_samples);
    double mean_cent = st.cent_sum / (double)frames;
    double mean_flux = st.flux_sum / (double)frames;

    printf(
        "dsp_vocoder_stft_overlap_add scale=%d frames=%d fft_n=%d hop_a=%d hop_s=%d out_samples=%" PRId64 "\n",
        scale,
        frames,
        FFT_N,
        HOP_A,
        HOP_S,
        out_samples);
    printf(
        "metrics rms_e6=%" PRId64 " peak_e6=%" PRId64 " cent_e6=%" PRId64
        " flux_e6=%" PRId64 " zcr=%" PRId64 " peaks=%" PRId64 " transients=%" PRId64
        " fnv64=%016" PRIx64 "\n",
        round_i64(rms * 1.0e6),
        round_i64(st.peak_amp * 1.0e6),
        round_i64(mean_cent * 1.0e6),
        round_i64(mean_flux * 1.0e6),
        st.zcr,
        st.peak_bins,
        st.transient_frames,
        st.hash);
    return 0;
}
