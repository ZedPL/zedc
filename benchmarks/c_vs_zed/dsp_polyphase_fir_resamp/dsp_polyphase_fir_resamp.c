/*
 * Deterministic Multi-Rate Polyphase FIR Rational Sample-Rate Converter (C99 Reference).
 *
 * Two-stage cascaded rational sample-rate conversion over deterministic stereo
 * multi-tone PCM streams (scale = 1..8):
 *   Stage 1: 44.1 kHz -> 48.0 kHz (L=160, M=147, K=32 taps/phase, 5120-tap Kaiser sinc)
 *   Stage 2: 48.0 kHz -> 32.0 kHz (L=2,   M=3,   K=48 taps/phase,   96-tap Kaiser sinc)
 *
 * Uses identical pure IEEE-754 double polynomial/series trig and Bessel I0 helpers
 * (zero libm transcendental drift) for bit-exact parity with dsp_polyphase_fir_resamp.zed.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define L1 160
#define M1 147
#define K1 32
#define NTAPS1 (L1 * K1)

#define L2 2
#define M2 3
#define K2 48
#define NTAPS2 (L2 * K2)

#define BLK_IN 1024
#define BLOCKS_PER_SCALE 32
#define NUM_CH 2

static const double PI_VAL = 3.14159265358979323846;
static const double TWO_PI = 6.28318530717958647692;
static const double HALF_PI = 1.57079632679489661923;
static const double FS_IN = 44100.0;
static const double BETA1 = 8.6;
static const double FC1 = 0.92 / (2.0 * 160.0);
static const double BETA2 = 9.0;
static const double FC2 = 0.90 / (2.0 * 3.0);

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

typedef struct {
    double hist[K1];
    int wr;
    int phase;
} Resamp1;

typedef struct {
    double hist[K2];
    int wr;
    int phase;
} Resamp2;

typedef struct {
    int64_t out1_cnt;
    int64_t out2_cnt;
    double ssq1;
    double ssq2;
    double peak1;
    double peak2;
    double dc1;
    Hash64 hash;
} Telemetry;

static int64_t round_i64(double v) {
    return (int64_t)(v >= 0.0 ? v + 0.5 : v - 0.5);
}

static int64_t floor_i64(double v) {
    int64_t k = (int64_t)v;
    return (double)k > v ? k - 1 : k;
}

static double abs_f(double v) {
    return v < 0.0 ? 0.0 - v : v;
}

static double clamp_pcm(double v) {
    if (v > 1.0) {
        return 1.0;
    }
    if (v < -1.0) {
        return -1.0;
    }
    return v;
}

static double wrap_pi(double x) {
    int64_t q = floor_i64((x + PI_VAL) / TWO_PI);
    return x - (double)q * TWO_PI;
}

static double sin_a(double x) {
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

static double sinc_norm(double x) {
    double ax = abs_f(x);
    if (ax < 1.0e-12) {
        return 1.0;
    }
    double px = PI_VAL * x;
    return sin_a(px) / px;
}

static double bessel_i0(double x) {
    double half_x = 0.5 * x;
    double h2 = half_x * half_x;
    double sum = 1.0;
    double term = 1.0;
    for (int k = 1; k <= 28; k++) {
        double dk = (double)k;
        term = term * h2 / (dk * dk);
        sum += term;
    }
    return sum;
}

static void build_polyphase(double *poly, int l_fac, int k_taps, double fc, double beta) {
    int n_taps = l_fac * k_taps;
    double half_n = 0.5 * (double)(n_taps - 1);
    double inv_i0 = 1.0 / bessel_i0(beta);
    double gain = (double)l_fac * 2.0 * fc;
    for (int p = 0; p < l_fac; p++) {
        double bsum = 0.0;
        for (int k = 0; k < k_taps; k++) {
            int n = k * l_fac + p;
            double t = (double)n - half_n;
            double r = half_n > 0.0 ? t / half_n : 0.0;
            double arg = 1.0 - r * r;
            double w = bessel_i0(beta * sqrt(arg > 0.0 ? arg : 0.0)) * inv_i0;
            double h = gain * sinc_norm(2.0 * fc * t) * w;
            poly[p * k_taps + k] = h;
            bsum += h;
        }
        double inv_s = abs_f(bsum) > 1.0e-15 ? 1.0 / bsum : 1.0;
        for (int k = 0; k < k_taps; k++) {
            poly[p * k_taps + k] *= inv_s;
        }
    }
}

static Hash64 fnv64_byte(Hash64 h, int64_t b) {
    uint64_t xlo = (uint64_t)(h.lo ^ (uint32_t)(b & 255));
    uint64_t plo = xlo * 435ULL;
    uint64_t nhi = ((uint64_t)h.hi * 435ULL + (xlo & 16777215ULL) * 256ULL + (plo >> 32))
                   & 4294967295ULL;
    Hash64 out;
    out.hi = (uint32_t)nhi;
    out.lo = (uint32_t)(plo & 4294967295ULL);
    return out;
}

static Hash64 fnv64_i64(Hash64 h, int64_t v) {
    for (int k = 0; k < 8; k++) {
        h = fnv64_byte(h, (v >> (k * 8)) & 255);
    }
    return h;
}

static void u32_hex(uint32_t v, char *buf) {
    static const char HEX[] = "0123456789abcdef";
    for (int k = 0; k < 8; k++) {
        buf[k] = HEX[(v >> ((7 - k) * 4)) & 15U];
    }
    buf[8] = '\0';
}

static int64_t lcg_next(int64_t seed) {
    return (seed * 1103515245LL + 12345LL) & 2147483647LL;
}

static double synth_sample(int64_t idx, int ch, int64_t seed) {
    double t = (double)idx / FS_IN;
    double ph_off = ch == 0 ? 0.0 : 0.78539816339744830962;
    double env = 0.65 + 0.35 * sin_a(TWO_PI * 2.5 * t + ph_off);
    double s1 = 0.34 * sin_a(TWO_PI * 440.0 * t + ph_off);
    double s2 = 0.24 * sin_a(TWO_PI * 1320.0 * t + 0.5 * ph_off);
    double s3 = 0.18 * sin_a(TWO_PI * 3520.0 * t);
    double s4 = 0.14 * sin_a(TWO_PI * 8820.0 * t + ph_off);
    double s5 = 0.10 * sin_a(TWO_PI * 16500.0 * t);
    double dither = ((double)seed / 2147483648.0 - 0.5) * 0.002;
    return env * (s1 + s2 + s3 + s4 + s5) + dither;
}

static double dot_ring(const double *poly, int base, const double *hist, int wr, int k_taps) {
    double acc = 0.0;
    for (int k = 0; k < k_taps; k++) {
        int idx = wr - k;
        if (idx < 0) {
            idx += k_taps;
        }
        acc += poly[base + k] * hist[idx];
    }
    return acc;
}

static void push_stage2(const double *poly2, Resamp2 *r2, Telemetry *tel, double x) {
    r2->hist[r2->wr] = x;
    while (r2->phase < L2) {
        double y2 = dot_ring(poly2, r2->phase * K2, r2->hist, r2->wr, K2);
        double ay2 = abs_f(y2);
        tel->out2_cnt += 1;
        tel->ssq2 += y2 * y2;
        if (ay2 > tel->peak2) {
            tel->peak2 = ay2;
        }
        int64_t q2 = round_i64(clamp_pcm(y2) * 32767.0);
        tel->hash = fnv64_i64(tel->hash, q2);
        r2->phase += M2;
    }
    r2->phase -= L2;
    r2->wr = r2->wr + 1 == K2 ? 0 : r2->wr + 1;
}

static void push_stage1(const double *poly1, const double *poly2, Resamp1 *r1, Resamp2 *r2,
                        Telemetry *tel, double x) {
    r1->hist[r1->wr] = x;
    while (r1->phase < L1) {
        double y1 = dot_ring(poly1, r1->phase * K1, r1->hist, r1->wr, K1);
        double ay1 = abs_f(y1);
        tel->out1_cnt += 1;
        tel->ssq1 += y1 * y1;
        tel->dc1 += y1;
        if (ay1 > tel->peak1) {
            tel->peak1 = ay1;
        }
        int64_t q1 = round_i64(clamp_pcm(y1) * 32767.0);
        tel->hash = fnv64_i64(tel->hash, q1);
        push_stage2(poly2, r2, tel, y1);
        r1->phase += M1;
    }
    r1->phase -= L1;
    r1->wr = r1->wr + 1 == K1 ? 0 : r1->wr + 1;
}

static int parse_scale(const char *s) {
    int acc = 0;
    if (s == NULL || s[0] == '\0') {
        return 1;
    }
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9') {
            return 1;
        }
        acc = acc * 10 + (s[i] - '0');
        if (acc > 8) {
            return 8;
        }
    }
    return acc >= 1 ? acc : 1;
}

int main(int argc, char **argv) {
    int scale = argc > 1 ? parse_scale(argv[1]) : 1;
    double *poly1 = (double *)calloc((size_t)NTAPS1, sizeof(double));
    double *poly2 = (double *)calloc((size_t)NTAPS2, sizeof(double));
    if (poly1 == NULL || poly2 == NULL) {
        free(poly1);
        free(poly2);
        return 1;
    }
    build_polyphase(poly1, L1, K1, FC1, BETA1);
    build_polyphase(poly2, L2, K2, FC2, BETA2);

    Telemetry tel;
    tel.out1_cnt = 0;
    tel.out2_cnt = 0;
    tel.ssq1 = 0.0;
    tel.ssq2 = 0.0;
    tel.peak1 = 0.0;
    tel.peak2 = 0.0;
    tel.dc1 = 0.0;
    tel.hash.hi = 3421674724U;
    tel.hash.lo = 2216829733U;

    int total_blocks = BLOCKS_PER_SCALE * scale;
    for (int ch = 0; ch < NUM_CH; ch++) {
        Resamp1 r1;
        Resamp2 r2;
        for (int i = 0; i < K1; i++) {
            r1.hist[i] = 0.0;
        }
        r1.wr = 0;
        r1.phase = 0;
        for (int i = 0; i < K2; i++) {
            r2.hist[i] = 0.0;
        }
        r2.wr = 0;
        r2.phase = 0;

        int64_t seed = ch == 0 ? 135792468LL : 987654321LL;
        for (int blk = 0; blk < total_blocks; blk++) {
            int64_t base_idx = (int64_t)blk * BLK_IN;
            for (int i = 0; i < BLK_IN; i++) {
                seed = lcg_next(seed);
                double x = synth_sample(base_idx + i, ch, seed);
                push_stage1(poly1, poly2, &r1, &r2, &tel, x);
            }
        }
    }

    double rms1 = sqrt(tel.ssq1 / (double)tel.out1_cnt);
    double rms2 = sqrt(tel.ssq2 / (double)tel.out2_cnt);
    int64_t rms1_e6 = round_i64(rms1 * 1000000.0);
    int64_t rms2_e6 = round_i64(rms2 * 1000000.0);
    int64_t peak1_e6 = round_i64(tel.peak1 * 1000000.0);
    int64_t peak2_e6 = round_i64(tel.peak2 * 1000000.0);
    int64_t dc1_e6 = round_i64((tel.dc1 / (double)tel.out1_cnt) * 1000000.0);

    Hash64 hf = fnv64_i64(tel.hash, rms1_e6);
    hf = fnv64_i64(hf, rms2_e6);
    hf = fnv64_i64(hf, peak1_e6);
    hf = fnv64_i64(hf, peak2_e6);
    hf = fnv64_i64(hf, dc1_e6);

    char hex_hi[9];
    char hex_lo[9];
    u32_hex(hf.hi, hex_hi);
    u32_hex(hf.lo, hex_lo);

    printf("dsp_polyphase_fir_resamp scale=%d out48k=%lld out32k=%lld rms48k_e6=%lld "
           "rms32k_e6=%lld peak48k_e6=%lld peak32k_e6=%lld dc48k_e6=%lld fnv64=%s%s\n",
           scale, (long long)tel.out1_cnt, (long long)tel.out2_cnt, (long long)rms1_e6,
           (long long)rms2_e6, (long long)peak1_e6, (long long)peak2_e6, (long long)dc1_e6,
           hex_hi, hex_lo);

    free(poly1);
    free(poly2);
    return 0;
}
