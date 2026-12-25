/* Deterministic STFT Phase-Vocoder Pitch-Shift Audio DSP Benchmark (C99). */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define FFT_N 512
#define LOG2_N 9
#define N_BINS 257
#define HOP_A 128
#define HOP_S 192
#define FRAMES_PER_SCALE 128
#define SR 48000.0

#define PI_VAL 3.14159265358979323846
#define TWO_PI 6.28318530717958647692
#define HALF_PI 1.57079632679489661923
#define QTR_PI 0.78539816339744830962
#define TAN_PI_8 0.41421356237309504880

typedef struct {
    double win[FFT_N];
    double fr[FFT_N / 2];
    double fi[FFT_N / 2];
    double omega[N_BINS];
    int br[FFT_N];
} Tables;

typedef struct {
    double in_buf[FFT_N];
    double prev_ph[N_BINS];
    double syn_ph[N_BINS];
    double ola[FFT_N];
    double wsum[FFT_N];
    uint32_t seed;
    double osc_ph;
    double ssq;
    double peak;
    double pdev;
    uint64_t hash;
} VocoderState;

static inline double abs_f64(double x) {
    return x < 0.0 ? (0.0 - x) : x;
}

static inline double clamp_f64(double x, double lo, double hi) {
    if (x < lo) {
        return lo;
    }
    if (x > hi) {
        return hi;
    }
    return x;
}

static inline int64_t qround(double x, double sc) {
    double v = x * sc;
    return (int64_t)(v >= 0.0 ? (v + 0.5) : (v - 0.5));
}

static inline uint32_t lcg_next(uint32_t s) {
    return (uint32_t)((((uint64_t)(s & 0x7fffffffU) * 1103515245ULL) + 12345ULL) & 0x7fffffffULL);
}

static inline uint64_t fnv_b(uint64_t h, uint32_t b) {
    h ^= (uint64_t)(b & 0xffU);
    return h * 1099511628211ULL;
}

static inline uint64_t fnv_u32(uint64_t h, uint32_t v) {
    h = fnv_b(h, v);
    h = fnv_b(h, v >> 8);
    h = fnv_b(h, v >> 16);
    h = fnv_b(h, v >> 24);
    return h;
}

static inline uint64_t fnv_f64(uint64_t h, double x) {
    uint64_t bits = 0ULL;
    if (x != 0.0) {
        memcpy(&bits, &x, sizeof(bits));
    }
    h = fnv_u32(h, (uint32_t)(bits & 0xffffffffULL));
    return fnv_u32(h, (uint32_t)((bits >> 32) & 0xffffffffULL));
}

static inline uint32_t pcm16_u16(double sample) {
    int64_t q0 = qround(clamp_f64(sample, -1.0, 1.0), 32767.0);
    int64_t q = q0 < -32768 ? -32768 : (q0 > 32767 ? 32767 : q0);
    return (uint32_t)(q < 0 ? (q + 65536) : q);
}

static void fnv_hex(uint64_t h, char out[17]) {
    static const char HEX[] = "0123456789abcdef";
    for (int i = 0; i < 16; i++) {
        out[i] = HEX[(h >> ((15 - i) * 4)) & 15ULL];
    }
    out[16] = '\0';
}

static double sin_a(double x) {
    double r = x - (double)((int64_t)(x / TWO_PI)) * TWO_PI;
    while (r > PI_VAL || r < (0.0 - PI_VAL)) {
        r = (r > PI_VAL) ? (r - TWO_PI) : (r + TWO_PI);
    }
    double s = (r < 0.0) ? -1.0 : 1.0;
    double r3 = abs_f64(r);
    double r4 = (r3 > HALF_PI) ? (PI_VAL - r3) : r3;
    if (r4 <= HALF_PI * 0.5) {
        double t2 = r4 * r4;
        double p = (0.0 - 1.0 / 39916800.0) + t2 * (1.0 / 6227020800.0);
        double p2 = (0.0 - 1.0 / 5040.0) + t2 * (1.0 / 362880.0 + t2 * p);
        return s * (r4 * (1.0 + t2 * ((0.0 - 1.0 / 6.0) + t2 * (1.0 / 120.0 + t2 * p2))));
    } else {
        double t = HALF_PI - r4;
        double t2 = t * t;
        double p = (0.0 - 1.0 / 3628800.0) + t2 * (1.0 / 479001600.0);
        double p2 = (0.0 - 1.0 / 720.0) + t2 * (1.0 / 40320.0 + t2 * p);
        return s * (1.0 + t2 * ((0.0 - 0.5) + t2 * (1.0 / 24.0 + t2 * p2)));
    }
}

static inline double cos_a(double x) {
    return sin_a(x + HALF_PI);
}

static double atan2_a(double y, double x) {
    if (x == 0.0 && y == 0.0) {
        return 0.0;
    }
    double ax = abs_f64(x);
    double ay = abs_f64(y);
    int swap = (ay > ax) ? 1 : 0;
    double z = swap ? (ax / ay) : (ay / ax);
    double base = (z > TAN_PI_8) ? QTR_PI : 0.0;
    double u = (z > TAN_PI_8) ? ((z - 1.0) / (z + 1.0)) : z;
    double u2 = u * u;
    double p = (1.0 / 13.0) + u2 * ((0.0 - 1.0 / 15.0) + u2 * (1.0 / 17.0));
    double p2 = (1.0 / 9.0) + u2 * ((0.0 - 1.0 / 11.0) + u2 * p);
    double p3 = (1.0 / 5.0) + u2 * ((0.0 - 1.0 / 7.0) + u2 * p2);
    double a0 = base + u * (1.0 + u2 * ((0.0 - 1.0 / 3.0) + u2 * p3));
    double a1 = swap ? (HALF_PI - a0) : a0;
    double a2 = (x < 0.0) ? (PI_VAL - a1) : a1;
    return (y < 0.0) ? (0.0 - a2) : a2;
}

static inline double wrap_pi(double x) {
    double r0 = x - (double)((int64_t)(x / TWO_PI)) * TWO_PI;
    double r1 = (r0 > PI_VAL) ? (r0 - TWO_PI) : ((r0 <= (0.0 - PI_VAL)) ? (r0 + TWO_PI) : r0);
    return (r1 > PI_VAL) ? (r1 - TWO_PI) : ((r1 <= (0.0 - PI_VAL)) ? (r1 + TWO_PI) : r1);
}

static void init_tables(Tables *tb) {
    for (int n = 0; n < FFT_N; n++) {
        tb->win[n] = 0.5 * (1.0 - cos_a(TWO_PI * (double)n / (double)FFT_N));
    }
    for (int k = 0; k < FFT_N / 2; k++) {
        double ang = (0.0 - TWO_PI) * ((double)k / (double)FFT_N);
        tb->fr[k] = cos_a(ang);
        tb->fi[k] = sin_a(ang);
    }
    for (int k = 0; k < N_BINS; k++) {
        tb->omega[k] = TWO_PI * (double)k * ((double)HOP_A / (double)FFT_N);
    }
    for (int i = 0; i < FFT_N; i++) {
        int r = 0;
        for (int b = 0; b < LOG2_N; b++) {
            r = (r << 1) | ((i >> b) & 1);
        }
        tb->br[i] = r;
    }
}

static void fft_512(const Tables *tb, const double *re0, const double *im0,
                    double *re, double *im, int inv) {
    for (int i = 0; i < FFT_N; i++) {
        int j = tb->br[i];
        re[i] = re0[j];
        im[i] = im0[j];
    }
    for (int half = 1; half < FFT_N; half <<= 1) {
        int step = half << 1;
        int tws = FFT_N / step;
        for (int base = 0; base < FFT_N; base += step) {
            for (int k = 0; k < half; k++) {
                double wr = tb->fr[k * tws];
                double wi0 = tb->fi[k * tws];
                double wi = inv ? (0.0 - wi0) : wi0;
                int i0 = base + k;
                int i1 = i0 + half;
                double ur = re[i0];
                double ui = im[i0];
                double vr = re[i1] * wr - im[i1] * wi;
                double vi = re[i1] * wi + im[i1] * wr;
                re[i0] = ur + vr;
                re[i1] = ur - vr;
                im[i0] = ui + vi;
                im[i1] = ui - vi;
            }
        }
    }
    if (inv) {
        double sc = 1.0 / (double)FFT_N;
        for (int i = 0; i < FFT_N; i++) {
            re[i] = re[i] * sc;
            im[i] = im[i] * sc;
        }
    }
}

static void gen_hop(VocoderState *st, int f) {
    for (int i = 0; i < FFT_N - HOP_A; i++) {
        st->in_buf[i] = st->in_buf[i + HOP_A];
    }
    double f0 = 220.0 * (1.0 + 0.15 * sin_a((double)f * 0.11));
    double dphi = TWO_PI * f0 / SR;
    int is_tr = ((f % 16) == 5) ? 1 : 0;
    uint32_t s = st->seed;
    double ph = st->osc_ph;
    for (int i = 0; i < HOP_A; i++) {
        uint32_t s1 = lcg_next(s);
        double ns = ((double)((s1 >> 16) & 32767U) / 16384.0 - 1.0) * 0.015;
        double env = 0.75 + 0.20 * sin_a((double)(f * HOP_A + i) * 0.0019 + HALF_PI);
        double harm = 0.50 * sin_a(ph)
            + 0.26 * sin_a(ph * 2.0 + 0.35)
            + 0.14 * sin_a(ph * 3.0 + 0.90)
            + 0.07 * sin_a(ph * 4.0 + 1.55)
            + 0.03 * sin_a(ph * 5.0 + 2.20);
        double tr = (is_tr && i < 64)
            ? (0.35 * (1.0 - (double)i / 64.0) * sin_a((double)i * 0.75))
            : 0.0;
        st->in_buf[(FFT_N - HOP_A) + i] = env * harm + ns + tr;
        double ph1 = ph + dphi;
        ph = (ph1 >= TWO_PI) ? (ph1 - TWO_PI) : ph1;
        s = s1;
    }
    st->seed = s;
    st->osc_ph = ph;
}

static void process_frame(const Tables *tb, VocoderState *st, int f) {
    double win_re[FFT_N], win_im[FFT_N];
    double fre[FFT_N], fim[FFT_N];
    double sre[FFT_N], sim[FFT_N];
    double tre[FFT_N], tim[FFT_N];
    double stretched[HOP_S];

    gen_hop(st, f);
    for (int n = 0; n < FFT_N; n++) {
        win_re[n] = st->in_buf[n] * tb->win[n];
        win_im[n] = 0.0;
    }
    fft_512(tb, win_re, win_im, fre, fim, 0);

    double pdev_f = 0.0;
    for (int k = 0; k < N_BINS; k++) {
        double rk = fre[k];
        double ik = fim[k];
        double mag = sqrt(rk * rk + ik * ik);
        double ph = atan2_a(ik, rk);
        double exp_adv = tb->omega[k];
        double dphi = wrap_pi(ph - st->prev_ph[k] - exp_adv);
        double inst_freq = (exp_adv + dphi) / (double)HOP_A;
        double sph = wrap_pi(st->syn_ph[k] + inst_freq * (double)HOP_S);
        st->prev_ph[k] = ph;
        st->syn_ph[k] = sph;
        pdev_f = pdev_f + abs_f64(dphi);
        if (k == 0 || k == (FFT_N / 2)) {
            sre[k] = mag * cos_a(sph);
            sim[k] = 0.0;
        } else {
            double vr = mag * cos_a(sph);
            double vi = mag * sin_a(sph);
            sre[k] = vr;
            sim[k] = vi;
            sre[FFT_N - k] = vr;
            sim[FFT_N - k] = 0.0 - vi;
        }
    }
    st->pdev = st->pdev + pdev_f;

    fft_512(tb, sre, sim, tre, tim, 1);

    for (int n = 0; n < FFT_N; n++) {
        double wn = tb->win[n];
        st->ola[n] = st->ola[n] + tre[n] * wn;
        st->wsum[n] = st->wsum[n] + wn * wn;
    }
    for (int i = 0; i < HOP_S; i++) {
        double ws = st->wsum[i];
        stretched[i] = (ws > 1.0e-9) ? (st->ola[i] / ws) : 0.0;
    }
    for (int n = 0; n < FFT_N - HOP_S; n++) {
        st->ola[n] = st->ola[n + HOP_S];
        st->wsum[n] = st->wsum[n + HOP_S];
    }
    for (int n = FFT_N - HOP_S; n < FFT_N; n++) {
        st->ola[n] = 0.0;
        st->wsum[n] = 0.0;
    }

    for (int i = 0; i < HOP_A; i++) {
        double pos = (double)i * 1.5;
        int idx = (int)pos;
        double frac = pos - (double)idx;
        double s0 = stretched[idx];
        double s1 = (idx + 1 < HOP_S) ? stretched[idx + 1] : s0;
        double y = s0 + (s1 - s0) * frac;
        st->ssq = st->ssq + y * y;
        double ay = abs_f64(y);
        if (ay > st->peak) {
            st->peak = ay;
        }
        uint32_t q = pcm16_u16(y);
        st->hash = fnv_b(fnv_b(st->hash, q), q >> 8);
    }
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) {
        return def_val;
    }
    int64_t acc = 0;
    for (size_t i = 0; s[i] != '\0'; i++) {
        int d = (int)(unsigned char)s[i] - 48;
        if (d < 0 || d > 9 || acc > 1000000) {
            return def_val;
        }
        acc = acc * 10 + d;
    }
    return (acc > 0 && acc <= 1000000) ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int nf = FRAMES_PER_SCALE * scale;
    int nsamp = nf * HOP_A;
    Tables tb;
    VocoderState st;
    memset(&st, 0, sizeof(st));
    st.seed = 246813579U;
    st.hash = 14695981039346656037ULL;
    init_tables(&tb);

    for (int f = 0; f < nf; f++) {
        process_frame(&tb, &st, f);
    }

    double rms = sqrt(st.ssq / (double)nsamp);
    double pdev_avg = st.pdev / (double)(nf * N_BINS);
    uint64_t hf = fnv_f64(fnv_f64(fnv_f64(st.hash, rms), st.peak), pdev_avg);
    char hex[17];
    fnv_hex(hf, hex);

    printf("audio_pitch_phase_vocoder scale=%d frames=%d fft=%d hop_a=%d hop_s=%d samples=%d\n",
           scale, nf, FFT_N, HOP_A, HOP_S, nsamp);
    printf("result rms_e6=%lld peak_e6=%lld phase_dev_e6=%lld fnv64=%s\n",
           (long long)qround(rms, 1.0e6),
           (long long)qround(st.peak, 1.0e6),
           (long long)qround(pdev_avg, 1.0e6),
           hex);
    return 0;
}
