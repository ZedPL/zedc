/*
 * Deterministic In-Place Radix-4 Cooley-Tukey Complex f64 FFT Benchmark (C99 Reference).
 *
 * Computes 32 rounds (scaled by optional CLI arg) of an in-place 16384-point (4^7)
 * Radix-4 Decimation-In-Time (DIT) Cooley-Tukey complex f64 FFT with:
 *   - Deterministic 19th-order polynomial trigonometric twiddle table (full f64 precision,
 *     zero libm sin/cos drift)
 *   - Base-4 digit-reversal in-place permutation
 *   - Specialized twiddle-free Stage 0 + 6 twiddled Radix-4 butterfly stages
 *   - Per-round Parseval energy conservation check (|E_freq - E_time| / E_time < 1e-12)
 *   - Bit-exact spectral energy FNV-1a 64-bit checksum
 *
 * Strict IEEE-754 f64 arithmetic (-O3 -ffp-contract=off) for 100% byte-for-byte
 * stdout parity with benchmarks/c_vs_zed/dsp_fft_radix4_f64/dsp_fft_radix4_f64.zed.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define FFT_N 16384
#define RADIX4_STAGES 7
#define BASE_ROUNDS 32

static const double PI_VAL = 3.14159265358979323846;
static const double TWO_PI = 6.28318530717958647692;
static const double HALF_PI = 1.57079632679489661923;
static const double INV_FFT_N = 1.0 / 16384.0;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

static inline int64_t round_i64(double v) {
    return (int64_t)(v >= 0.0 ? (v + 0.5) : (v - 0.5));
}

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

static double sin_a(double x) {
    double r = wrap_pi(x);
    double u = (r > HALF_PI) ? (PI_VAL - r) : ((r < (0.0 - HALF_PI)) ? ((0.0 - PI_VAL) - r) : r);
    double u2 = u * u;
    double p0 = (1.0 / 355687428096000.0) + u2 * ((0.0 - 1.0) / 121645100408832000.0);
    double p1 = (1.0 / 6227020800.0) + u2 * (((0.0 - 1.0) / 1307674368000.0) + u2 * p0);
    double p3 = (1.0 / 362880.0) + u2 * (((0.0 - 1.0) / 39916800.0) + u2 * p1);
    double p6 = ((0.0 - 1.0) / 6.0) + u2 * ((1.0 / 120.0) + u2 * (((0.0 - 1.0) / 5040.0) + u2 * p3));
    return u * (1.0 + u2 * p6);
}

static double cos_a(double x) {
    return sin_a(x + HALF_PI);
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

static Hash64 fnv64_i64(Hash64 h, int64_t v) {
    for (int k = 0; k < 8; k++) {
        h = fnv64_byte(h, (v >> (k * 8)) & 255LL);
    }
    return h;
}

static Hash64 fnv64_f64_bits(Hash64 h, double x) {
    int64_t hi = 0;
    int64_t lo = 0;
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
        int64_t m_hi = ((int64_t)t) & 1048575;
        int64_t m_lo = ((int64_t)((t - (double)m_hi) * 4294967296.0)) & 4294967295LL;
        hi = sign * 2147483648LL + eu * 1048576LL + m_hi;
        lo = m_lo;
    }
    for (int k = 0; k < 4; k++) {
        h = fnv64_byte(h, (lo >> (k * 8)) & 255LL);
    }
    for (int k = 0; k < 4; k++) {
        h = fnv64_byte(h, (hi >> (k * 8)) & 255LL);
    }
    return h;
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

    /* Stage 0: q = 1, m = 4, all twiddle factors are (1.0, 0.0). */
    for (int g = 0; g < FFT_N; g += 4) {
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

    /* Stages 1..6: q = 4, 16, 64, 256, 1024, 4096. */
    int q = 4;
    for (int s = 1; s < RADIX4_STAGES; s++) {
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

static int parse_scale(int argc, char **argv) {
    if (argc <= 1) {
        return 1;
    }
    const char *s = argv[1];
    int64_t acc = 0;
    int ok = (s[0] != '\0');
    for (int i = 0; s[i] != '\0' && ok; i++) {
        int d = (int)(unsigned char)s[i] - 48;
        if (d >= 0 && d <= 9 && acc <= 1000000) {
            acc = acc * 10 + d;
        } else {
            ok = 0;
        }
    }
    return (ok && acc > 0 && acc <= 1000000) ? (int)acc : 1;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    int rounds = BASE_ROUNDS * scale;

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
        double ang = (0.0 - TWO_PI) * (double)i * INV_FFT_N;
        tw_re[i] = cos_a(ang);
        tw_im[i] = sin_a(ang);
        rev4[i] = rev_base4(i);
    }

    int64_t seed = 940316384LL;
    double total_time_e = 0.0;
    double total_freq_e = 0.0;
    double max_parseval_err = 0.0;
    int parseval_fails = 0;
    int64_t peak_bin_xor = 0;
    Hash64 energy_hash = fnv64_init();

    for (int r = 0; r < rounds; r++) {
        int f1 = 17 + (r * 37) % 1024;
        int f2 = 211 + (r * 97) % 2048;
        int f3 = 1301 + (r * 131) % 3072;
        double time_e = 0.0;

        for (int n = 0; n < FFT_N; n++) {
            seed = lcg_next(seed);
            double nr = ((double)(seed & 65535LL) / 32768.0 - 1.0) * 0.125;
            seed = lcg_next(seed);
            double ni = ((double)(seed & 65535LL) / 32768.0 - 1.0) * 0.125;

            int idx1 = (n * f1) & (FFT_N - 1);
            int idx2 = (n * f2) & (FFT_N - 1);
            int idx3 = (n * f3) & (FFT_N - 1);

            double xr = 0.75 * tw_re[idx1] - 0.40 * tw_im[idx2] + 0.25 * tw_re[idx3] + nr;
            double xi = (0.0 - 0.75) * tw_im[idx1] + 0.40 * tw_re[idx2] + 0.25 * tw_im[idx3] + ni;

            re[n] = xr;
            im[n] = xi;
            time_e += xr * xr + xi * xi;
        }

        fft_radix4_inplace(re, im, tw_re, tw_im, rev4);

        double freq_sum = 0.0;
        double peak_pow = (0.0 - 1.0);
        int peak_bin = 0;
        for (int k = 0; k < FFT_N; k++) {
            double rk = re[k];
            double ik = im[k];
            double p = rk * rk + ik * ik;
            freq_sum += p;
            if (p > peak_pow) {
                peak_pow = p;
                peak_bin = k;
            }
            if ((k & 63) == 0) {
                energy_hash = fnv64_i64(energy_hash, round_i64(p * 1000.0));
            }
        }

        double freq_e = freq_sum * INV_FFT_N;
        double rel_err = abs_f64(freq_e - time_e) / time_e;
        if (rel_err > max_parseval_err) {
            max_parseval_err = rel_err;
        }
        if (rel_err > 1.0e-12) {
            parseval_fails += 1;
        }

        total_time_e += time_e;
        total_freq_e += freq_e;
        peak_bin_xor ^= (int64_t)peak_bin;
        energy_hash = fnv64_f64_bits(energy_hash, freq_e);
        energy_hash = fnv64_f64_bits(energy_hash, peak_pow);
        energy_hash = fnv64_i64(energy_hash, (int64_t)peak_bin);
    }

    printf(
        "dsp_fft_radix4_f64 scale=%d n=%d stages=%d rounds=%d\n"
        "energy time_e4=%lld freq_e4=%lld parseval_max_e15=%lld parseval_fails=%d peak_bin_xor=%lld\n"
        "result energy_fnv64=%08x%08x\n",
        scale,
        FFT_N,
        RADIX4_STAGES,
        rounds,
        (long long)round_i64(total_time_e * 10000.0),
        (long long)round_i64(total_freq_e * 10000.0),
        (long long)round_i64(max_parseval_err * 1.0e15),
        parseval_fails,
        (long long)peak_bin_xor,
        energy_hash.hi,
        energy_hash.lo
    );

    free(tw_re);
    free(tw_im);
    free(rev4);
    free(re);
    free(im);
    return 0;
}
