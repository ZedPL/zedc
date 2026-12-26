/*
 * Iterative In-Place Radix-4 Cooley-Tukey 1D Complex FFT Benchmark (C99 Reference).
 *
 * Computes 16 iterations of an in-place N = 16384 (4^7) Radix-4 DIT Cooley-Tukey
 * complex f64 FFT with:
 *   - Deterministic 19th-order polynomial trigonometric twiddle table (zero libm drift)
 *   - Base-4 digit-reversal in-place permutation
 *   - Specialized twiddle-free Stage 0 + 6 twiddled Radix-4 butterfly stages
 *   - Per-iteration Parseval energy conservation check (rel_err <= 1e-12)
 *   - Bit-exact IEEE-754 64-bit FNV-1a hex checksum over spectrum and energy
 *
 * Compiled with: gcc -O3 -ffp-contract=off bench.c -o /tmp/c_bin -lm
 * Bit-for-bit identical stdout with benchmarks/c_vs_zed/w96_fft_radix4_1d/bench.zed.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define FFT_N 16384
#define FFT_MASK 16383
#define RADIX4_STAGES 7
#define FFT_ITERS 16

static const double PI_VAL = 3.14159265358979323846;
static const double TWO_PI = 6.28318530717958647692;
static const double HALF_PI = 1.57079632679489661923;
static const double INV_FFT_N = 1.0 / 16384.0;
static const char HEX_CHARS[] = "0123456789abcdef";

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

static inline int64_t floor_i64(double v) {
    int64_t k = (int64_t)v;
    return ((double)k > v) ? (k - 1) : k;
}

static inline double abs_f64(double v) {
    return v < 0.0 ? (0.0 - v) : v;
}

static inline double wrap_pi(double x) {
    int64_t q = floor_i64((x + PI_VAL) / TWO_PI);
    return x - (double)q * TWO_PI;
}

static double sin_poly(double x) {
    double r = wrap_pi(x);
    double u = (r > HALF_PI) ? (PI_VAL - r)
                             : ((r < (0.0 - HALF_PI)) ? ((0.0 - PI_VAL) - r) : r);
    double u2 = u * u;
    double p0 = (1.0 / 355687428096000.0) + u2 * ((0.0 - 1.0) / 121645100408832000.0);
    double p1 = (1.0 / 6227020800.0) + u2 * (((0.0 - 1.0) / 1307674368000.0) + u2 * p0);
    double p3 = (1.0 / 362880.0) + u2 * (((0.0 - 1.0) / 39916800.0) + u2 * p1);
    double p6 = ((0.0 - 1.0) / 6.0) +
                u2 * ((1.0 / 120.0) + u2 * (((0.0 - 1.0) / 5040.0) + u2 * p3));
    return u * (1.0 + u2 * p6);
}

static double cos_poly(double x) {
    return sin_poly(x + HALF_PI);
}

static inline int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static inline Hash64 fnv64_init(void) {
    Hash64 h;
    h.hi = 3421674724U;
    h.lo = 2216829733U;
    return h;
}

static inline Hash64 fnv64_byte(Hash64 h, int64_t b) {
    int64_t xlo = (int64_t)(h.lo ^ (uint32_t)(b & 255));
    int64_t plo = xlo * 435LL;
    int64_t nhi = ((int64_t)h.hi * 435LL + (xlo & 16777215LL) * 256LL + (plo >> 32)) & 4294967295LL;
    Hash64 out;
    out.hi = (uint32_t)nhi;
    out.lo = (uint32_t)(plo & 4294967295LL);
    return out;
}

static Hash64 fnv64_u32(Hash64 h, uint32_t v) {
    for (int k = 0; k < 4; k++) {
        h = fnv64_byte(h, (int64_t)((v >> (k * 8)) & 255U));
    }
    return h;
}

static Hash64 fnv64_i64(Hash64 h, int64_t v) {
    for (int k = 0; k < 8; k++) {
        h = fnv64_byte(h, (v >> (k * 8)) & 255LL);
    }
    return h;
}

static Hash64 fnv64_f64_bits(Hash64 h, double x) {
    uint32_t hi = 0U;
    uint32_t lo = 0U;
    if (x != 0.0) {
        int64_t sign = (x < 0.0) ? 1 : 0;
        double m = abs_f64(x);
        int64_t e = 1023;
        while (m >= 2.0 && e < 2046) {
            m = m * 0.5;
            e = (e & 2047) + 1;
        }
        while (m < 1.0 && e > 0) {
            m = m * 2.0;
            e = (e & 2047) - 1;
        }
        int64_t eu = e & 2047;
        double t = (eu > 0 ? (m - 1.0) : (m * 0.5)) * 1048576.0;
        int64_t m_hi = ((int64_t)t) & 1048575LL;
        int64_t m_lo = ((int64_t)((t - (double)m_hi) * 4294967296.0)) & 4294967295LL;
        hi = (uint32_t)(sign * 2147483648LL + eu * 1048576LL + m_hi);
        lo = (uint32_t)m_lo;
    }
    h = fnv64_u32(h, lo);
    return fnv64_u32(h, hi);
}

static void fnv_hex(Hash64 h, char out[17]) {
    for (int i = 0; i < 16; i++) {
        uint32_t w = (i < 8) ? h.hi : h.lo;
        uint32_t d = (w >> ((7 - (i & 7)) * 4)) & 15U;
        out[i] = HEX_CHARS[d];
    }
    out[16] = '\0';
}

static int rev_base4(int x) {
    int rev = 0;
    for (int s = 0; s < RADIX4_STAGES; s++) {
        rev = rev * 4 + (x & 3);
        x >>= 2;
    }
    return rev;
}

static void fft_radix4_inplace(
    double *re,
    double *im,
    const double *tw_re,
    const double *tw_im,
    const int *rev4
) {
    for (int i = 0; i < FFT_N; i++) {
        int j = rev4[i];
        if (i < j) {
            double tr = re[i];
            double ti = im[i];
            re[i] = re[j];
            im[i] = im[j];
            re[j] = tr;
            im[j] = ti;
        }
    }

    for (int g_idx = 0; g_idx < 4096; g_idx++) {
        int g = g_idx * 4;
        double t0r = re[g];
        double t0i = im[g];
        double t1r = re[g + 1];
        double t1i = im[g + 1];
        double t2r = re[g + 2];
        double t2i = im[g + 2];
        double t3r = re[g + 3];
        double t3i = im[g + 3];

        double a0r = t0r + t2r;
        double a0i = t0i + t2i;
        double a1r = t0r - t2r;
        double a1i = t0i - t2i;
        double b0r = t1r + t3r;
        double b0i = t1i + t3i;
        double b1r = t1r - t3r;
        double b1i = t1i - t3i;

        re[g] = a0r + b0r;
        im[g] = a0i + b0i;
        re[g + 1] = a1r + b1i;
        im[g + 1] = a1i - b1r;
        re[g + 2] = a0r - b0r;
        im[g + 2] = a0i - b0i;
        re[g + 3] = a1r - b1i;
        im[g + 3] = a1i + b1r;
    }

    int q = 4;
    for (int s = 0; s < RADIX4_STAGES - 1; s++) {
        int m = q * 4;
        int step = FFT_N / m;
        for (int g_idx = 0; g_idx < step; g_idx++) {
            int g = g_idx * m;
            for (int j = 0; j < q; j++) {
                int i0 = g + j;
                int i1 = i0 + q;
                int i2 = i1 + q;
                int i3 = i2 + q;

                int tw1 = j * step;
                int tw2 = tw1 + tw1;
                int tw3 = tw2 + tw1;
                double w1r = tw_re[tw1];
                double w1i = tw_im[tw1];
                double w2r = tw_re[tw2];
                double w2i = tw_im[tw2];
                double w3r = tw_re[tw3];
                double w3i = tw_im[tw3];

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

int main(void) {
    double *tw_re = (double *)malloc((size_t)FFT_N * sizeof(double));
    double *tw_im = (double *)malloc((size_t)FFT_N * sizeof(double));
    int *rev4 = (int *)malloc((size_t)FFT_N * sizeof(int));
    double *re = (double *)malloc((size_t)FFT_N * sizeof(double));
    double *im = (double *)malloc((size_t)FFT_N * sizeof(double));
    if (!tw_re || !tw_im || !rev4 || !re || !im) {
        free(tw_re);
        free(tw_im);
        free(rev4);
        free(re);
        free(im);
        return 1;
    }

    for (int i = 0; i < FFT_N; i++) {
        double angle = (0.0 - TWO_PI) * (double)i * INV_FFT_N;
        tw_re[i] = cos_poly(angle);
        tw_im[i] = sin_poly(angle);
        rev4[i] = rev_base4(i);
    }

    int64_t seed = 324508639LL;
    int64_t parseval_fails = 0;
    int64_t peak_xor = 0;
    Hash64 checksum = fnv64_init();

    for (int iter = 0; iter < FFT_ITERS; iter++) {
        int f1 = 17 + ((iter * 113) & 1023);
        int f2 = 257 + ((iter * 389) & 2047);
        int f3 = 1021 + ((iter * 733) & 4095);
        double time_e = 0.0;

        for (int n = 0; n < FFT_N; n++) {
            int64_t s1 = lcg_next(seed);
            double nr = ((double)(s1 & 65535LL) / 32768.0 - 1.0) * 0.125;
            int64_t s2 = lcg_next(s1);
            double ni = ((double)(s2 & 65535LL) / 32768.0 - 1.0) * 0.125;
            int idx1 = (n * f1) & FFT_MASK;
            int idx2 = (n * f2) & FFT_MASK;
            int idx3 = (n * f3) & FFT_MASK;
            double xr = 0.75 * tw_re[idx1] - 0.40 * tw_im[idx2] + 0.25 * tw_re[idx3] + nr;
            double xi = (0.0 - 0.75) * tw_im[idx1] + 0.40 * tw_re[idx2] + 0.25 * tw_im[idx3] + ni;
            re[n] = xr;
            im[n] = xi;
            seed = s2;
            time_e = time_e + (xr * xr + xi * xi);
        }

        fft_radix4_inplace(re, im, tw_re, tw_im, rev4);

        double fsum = 0.0;
        double peak_pow = 0.0 - 1.0;
        int64_t peak_bin = 0;
        for (int k = 0; k < FFT_N; k++) {
            double rk = re[k];
            double ik = im[k];
            double p = rk * rk + ik * ik;
            fsum = fsum + p;
            if (p > peak_pow) {
                peak_pow = p;
                peak_bin = k;
            }
            if ((k & 63) == 0) {
                checksum = fnv64_f64_bits(checksum, rk);
                checksum = fnv64_f64_bits(checksum, ik);
            }
        }

        double freq_e = fsum * INV_FFT_N;
        double rel_err = abs_f64(freq_e - time_e) / time_e;
        if (rel_err > 1.0e-12) {
            parseval_fails++;
        }
        peak_xor ^= peak_bin;
        checksum = fnv64_f64_bits(checksum, freq_e);
        checksum = fnv64_f64_bits(checksum, peak_pow);
        checksum = fnv64_i64(checksum, peak_bin);
    }

    char hex[17];
    fnv_hex(checksum, hex);
    printf(
        "w96_fft_radix4_1d n=%d stages=%d iters=%d parseval_fails=%lld peak_xor=%lld checksum=%s\n",
        FFT_N,
        RADIX4_STAGES,
        FFT_ITERS,
        (long long)parseval_fails,
        (long long)peak_xor,
        hex
    );

    free(tw_re);
    free(tw_im);
    free(rev4);
    free(re);
    free(im);
    return 0;
}
