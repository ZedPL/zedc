/*
 * Bluestein Chirp-Z Arbitrary-Length FFT + Inverse FFT + Circular Convolution
 * Benchmark (C99 Reference).
 *
 * Exercises prime and composite non-power-of-2 lengths with direct O(N^2) DFT /
 * convolution cross-checks, Parseval energy checks, FFT->IFFT round-trip checks,
 * and IEEE-754 bit-exact f64 FNV-1a verification.
 *
 * Bit-exact parity with Pure-Zed (`math_fft_bluestein_arbitrary.zed`).
 * Compiles with: gcc -O3 -march=native -ffp-contract=off -Wall -Wextra -Werror -lm
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define NUM_DIRECT_CASES 3
#define NUM_LENGTHS 8
#define BASE_REPS 24

static const double PI_V = 3.14159265358979323846;
static const double TWO_PI_V = 6.28318530717958647692;
static const double HALF_PI_V = 1.57079632679489661923;

static const int64_t U32_MASK = 4294967295LL;
static const int64_t LCG_MASK = 2147483647LL;

static const int DIRECT_LENGTHS[NUM_DIRECT_CASES] = {17, 37, 45};
static const int BENCH_LENGTHS[NUM_LENGTHS] = {97, 105, 251, 300, 509, 720, 999, 1021};

typedef struct {
    int64_t hi;
    int64_t lo;
} Hash64;

typedef struct {
    int n;
    int m;
    int bits;
    int *rev;
    double *tw_re;
    double *tw_im;
    double *chirp_re;
    double *chirp_im;
    double *b_fft_re;
    double *b_fft_im;
} BluesteinPlan;

static int64_t floor_i64(double x) {
    int64_t k = (int64_t)x;
    return ((double)k > x) ? (k - 1) : k;
}

static int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? (x + 0.5) : (x - 0.5));
}

static double abs_f64(double x) {
    return x < 0.0 ? (0.0 - x) : x;
}

static double max_f64(double a, double b) {
    return a > b ? a : b;
}

static double sin_pure(double x) {
    double r = x - (double)floor_i64((x + PI_V) / TWO_PI_V) * TWO_PI_V;
    double r2 = r * r;
    double term = r;
    double sum = r;
    for (int i = 1; i <= 16; ++i) {
        double nt = term * (0.0 - r2) / (double)(2 * i * (2 * i + 1));
        term = nt;
        sum = sum + nt;
    }
    return sum;
}

static double cos_pure(double x) {
    return sin_pure(x + HALF_PI_V);
}

static int64_t lcg_next(int64_t s) {
    return ((s & LCG_MASK) * 1103515245LL + 12345LL) & LCG_MASK;
}

static Hash64 fnv64_mix(Hash64 h, int64_t whi, int64_t wlo) {
    int64_t xlo = h.lo ^ wlo;
    int64_t xhi = h.hi ^ whi;
    int64_t plo = xlo * 435LL;
    int64_t nhi = (xhi * 435LL + (xlo & 16777215LL) * 256LL + (plo >> 32)) & U32_MASK;
    Hash64 out = {nhi, plo & U32_MASK};
    return out;
}

static Hash64 fnv64_i64(Hash64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    int64_t whi = (int64_t)((uv >> 32) & 0xFFFFFFFFULL);
    int64_t wlo = (int64_t)(uv & 0xFFFFFFFFULL);
    return fnv64_mix(h, whi, wlo);
}

static Hash64 fnv64_f64_bits(Hash64 h, double x) {
    double ax = abs_f64(x);
    int small = (ax < 0.0009765625 && ax > 0.0);
    double m = small ? (ax * 1024.0) : ax;
    int64_t e = small ? 1013 : 1023;
    while (m >= 2.0 && e < 2046) {
        m = m * 0.5;
        e = e + 1;
    }
    while (m > 0.0 && m < 1.0 && e > 0) {
        m = m * 2.0;
        e = e - 1;
    }
    double t = (e > 0 ? (m - 1.0) : (m * 0.5)) * 1048576.0;
    int64_t mhi = ((int64_t)t) & 1048575LL;
    int64_t whi = 0;
    int64_t wlo = 0;
    if (x != 0.0) {
        whi = (x < 0.0 ? 2147483648LL : 0LL) + e * 1048576LL + mhi;
        wlo = ((int64_t)((t - (double)mhi) * 4294967296.0)) & U32_MASK;
    }
    return fnv64_mix(h, whi, wlo);
}

static int bit_reverse(int x, int bits) {
    int r = 0;
    int v = x;
    for (int i = 0; i < bits; ++i) {
        r = (r << 1) | (v & 1);
        v = v >> 1;
    }
    return r;
}

static void fft_radix2(
    const double *in_re,
    const double *in_im,
    double *re,
    double *im,
    const int *rev,
    const double *tw_re,
    const double *tw_im,
    int m,
    int bits,
    int inv
) {
    int half_m = m >> 1;
    for (int i = 0; i < m; ++i) {
        int j = rev[i];
        re[i] = in_re[j];
        im[i] = in_im[j];
    }
    for (int stage = 0; stage < bits; ++stage) {
        int half = 1 << stage;
        int step = half << 1;
        int tw_stride = half_m >> stage;
        for (int base = 0; base < m; base += step) {
            for (int j = 0; j < half; ++j) {
                int tw_idx = j * tw_stride;
                double wr = tw_re[tw_idx];
                double wi = inv ? (0.0 - tw_im[tw_idx]) : tw_im[tw_idx];
                int i0 = base + j;
                int i1 = i0 + half;
                double ur = re[i0];
                double ui = im[i0];
                double vr = re[i1];
                double vi = im[i1];
                double tr = wr * vr - wi * vi;
                double ti = wr * vi + wi * vr;
                re[i0] = ur + tr;
                im[i0] = ui + ti;
                re[i1] = ur - tr;
                im[i1] = ui - ti;
            }
        }
    }
    if (inv) {
        double inv_m = 1.0 / (double)m;
        for (int i = 0; i < m; ++i) {
            re[i] = re[i] * inv_m;
            im[i] = im[i] * inv_m;
        }
    }
}

static BluesteinPlan make_bluestein_plan(int n) {
    int min_m = 2 * n - 1;
    int m = 1;
    int bits = 0;
    while (m < min_m) {
        m = m << 1;
        bits = bits + 1;
    }
    int half_m = m >> 1;

    BluesteinPlan p;
    p.n = n;
    p.m = m;
    p.bits = bits;
    p.rev = (int *)calloc((size_t)m, sizeof(int));
    p.tw_re = (double *)calloc((size_t)half_m, sizeof(double));
    p.tw_im = (double *)calloc((size_t)half_m, sizeof(double));
    p.chirp_re = (double *)calloc((size_t)n, sizeof(double));
    p.chirp_im = (double *)calloc((size_t)n, sizeof(double));
    p.b_fft_re = (double *)calloc((size_t)m, sizeof(double));
    p.b_fft_im = (double *)calloc((size_t)m, sizeof(double));

    for (int i = 0; i < m; ++i) {
        p.rev[i] = bit_reverse(i, bits);
    }
    for (int k = 0; k < half_m; ++k) {
        double ang = (0.0 - TWO_PI_V) * (double)k / (double)m;
        p.tw_re[k] = cos_pure(ang);
        p.tw_im[k] = sin_pure(ang);
    }
    int64_t two_n = (int64_t)2 * (int64_t)n;
    for (int k = 0; k < n; ++k) {
        int64_t kk = ((int64_t)k * (int64_t)k) % two_n;
        double ang = (0.0 - PI_V) * (double)kk / (double)n;
        p.chirp_re[k] = cos_pure(ang);
        p.chirp_im[k] = sin_pure(ang);
    }

    double *b_re = (double *)calloc((size_t)m, sizeof(double));
    double *b_im = (double *)calloc((size_t)m, sizeof(double));
    b_re[0] = p.chirp_re[0];
    b_im[0] = 0.0 - p.chirp_im[0];
    for (int k = 1; k < n; ++k) {
        double cr = p.chirp_re[k];
        double ci = 0.0 - p.chirp_im[k];
        b_re[k] = cr;
        b_im[k] = ci;
        b_re[m - k] = cr;
        b_im[m - k] = ci;
    }

    fft_radix2(b_re, b_im, p.b_fft_re, p.b_fft_im, p.rev, p.tw_re, p.tw_im, m, bits, 0);
    free(b_re);
    free(b_im);
    return p;
}

static void free_bluestein_plan(BluesteinPlan *p) {
    free(p->rev);
    free(p->tw_re);
    free(p->tw_im);
    free(p->chirp_re);
    free(p->chirp_im);
    free(p->b_fft_re);
    free(p->b_fft_im);
}

static void bluestein_fft(
    const BluesteinPlan *p,
    const double *in_re,
    const double *in_im,
    double *a_re,
    double *a_im,
    double *t_re,
    double *t_im,
    double *out_re,
    double *out_im
) {
    int n = p->n;
    int m = p->m;
    for (int k = 0; k < n; ++k) {
        double xr = in_re[k];
        double xi = in_im[k];
        double cr = p->chirp_re[k];
        double ci = p->chirp_im[k];
        a_re[k] = xr * cr - xi * ci;
        a_im[k] = xr * ci + xi * cr;
    }
    for (int k = n; k < m; ++k) {
        a_re[k] = 0.0;
        a_im[k] = 0.0;
    }
    fft_radix2(a_re, a_im, t_re, t_im, p->rev, p->tw_re, p->tw_im, m, p->bits, 0);
    for (int k = 0; k < m; ++k) {
        double ar = t_re[k];
        double ai = t_im[k];
        double br = p->b_fft_re[k];
        double bi = p->b_fft_im[k];
        a_re[k] = ar * br - ai * bi;
        a_im[k] = ar * bi + ai * br;
    }
    fft_radix2(a_re, a_im, t_re, t_im, p->rev, p->tw_re, p->tw_im, m, p->bits, 1);
    for (int k = 0; k < n; ++k) {
        double tr = t_re[k];
        double ti = t_im[k];
        double cr = p->chirp_re[k];
        double ci = p->chirp_im[k];
        out_re[k] = tr * cr - ti * ci;
        out_im[k] = tr * ci + ti * cr;
    }
}

static void bluestein_ifft(
    const BluesteinPlan *p,
    const double *in_re,
    const double *in_im,
    double *conj_re,
    double *conj_im,
    double *a_re,
    double *a_im,
    double *t_re,
    double *t_im,
    double *out_re,
    double *out_im
) {
    int n = p->n;
    for (int k = 0; k < n; ++k) {
        conj_re[k] = in_re[k];
        conj_im[k] = 0.0 - in_im[k];
    }
    bluestein_fft(p, conj_re, conj_im, a_re, a_im, t_re, t_im, out_re, out_im);
    double inv_n = 1.0 / (double)n;
    for (int k = 0; k < n; ++k) {
        out_re[k] = out_re[k] * inv_n;
        out_im[k] = (0.0 - out_im[k]) * inv_n;
    }
}

static int64_t fill_signal(double *re, double *im, int n, int64_t seed) {
    int64_t s = seed;
    for (int i = 0; i < n; ++i) {
        s = lcg_next(s);
        double u = (double)s / 2147483648.0 - 0.5;
        s = lcg_next(s);
        double v = (double)s / 2147483648.0 - 0.5;
        re[i] = u * 2.0;
        im[i] = v * 2.0;
    }
    return s;
}

static void verify_direct_case(
    int n,
    int64_t *seed_io,
    Hash64 *h_io,
    double *max_dft_err_io,
    double *max_conv_err_io
) {
    BluesteinPlan p = make_bluestein_plan(n);
    double *x_re = (double *)calloc((size_t)n, sizeof(double));
    double *x_im = (double *)calloc((size_t)n, sizeof(double));
    double *y_re = (double *)calloc((size_t)n, sizeof(double));
    double *y_im = (double *)calloc((size_t)n, sizeof(double));
    double *fx_re = (double *)calloc((size_t)n, sizeof(double));
    double *fx_im = (double *)calloc((size_t)n, sizeof(double));
    double *fy_re = (double *)calloc((size_t)n, sizeof(double));
    double *fy_im = (double *)calloc((size_t)n, sizeof(double));
    double *prod_re = (double *)calloc((size_t)n, sizeof(double));
    double *prod_im = (double *)calloc((size_t)n, sizeof(double));
    double *conv_re = (double *)calloc((size_t)n, sizeof(double));
    double *conv_im = (double *)calloc((size_t)n, sizeof(double));
    double *conj_re = (double *)calloc((size_t)n, sizeof(double));
    double *conj_im = (double *)calloc((size_t)n, sizeof(double));
    double *a_re = (double *)calloc((size_t)p.m, sizeof(double));
    double *a_im = (double *)calloc((size_t)p.m, sizeof(double));
    double *t_re = (double *)calloc((size_t)p.m, sizeof(double));
    double *t_im = (double *)calloc((size_t)p.m, sizeof(double));

    int64_t s = fill_signal(x_re, x_im, n, *seed_io);
    s = fill_signal(y_re, y_im, n, s);
    *seed_io = s;

    bluestein_fft(&p, x_re, x_im, a_re, a_im, t_re, t_im, fx_re, fx_im);
    bluestein_fft(&p, y_re, y_im, a_re, a_im, t_re, t_im, fy_re, fy_im);
    for (int k = 0; k < n; ++k) {
        prod_re[k] = fx_re[k] * fy_re[k] - fx_im[k] * fy_im[k];
        prod_im[k] = fx_re[k] * fy_im[k] + fx_im[k] * fy_re[k];
    }
    bluestein_ifft(&p, prod_re, prod_im, conj_re, conj_im, a_re, a_im, t_re, t_im, conv_re, conv_im);

    double dft_err = *max_dft_err_io;
    double conv_err = *max_conv_err_io;
    Hash64 h = *h_io;

    for (int k = 0; k < n; ++k) {
        double sr = 0.0;
        double si = 0.0;
        for (int j = 0; j < n; ++j) {
            int64_t kj = ((int64_t)k * (int64_t)j) % (int64_t)n;
            double ang = (0.0 - TWO_PI_V) * (double)kj / (double)n;
            double c = cos_pure(ang);
            double sn = sin_pure(ang);
            sr = sr + (x_re[j] * c - x_im[j] * sn);
            si = si + (x_re[j] * sn + x_im[j] * c);
        }
        dft_err = max_f64(dft_err, abs_f64(fx_re[k] - sr));
        dft_err = max_f64(dft_err, abs_f64(fx_im[k] - si));

        double cr = 0.0;
        double ci = 0.0;
        for (int j = 0; j < n; ++j) {
            int idx = k - j;
            if (idx < 0) {
                idx = idx + n;
            }
            cr = cr + (x_re[j] * y_re[idx] - x_im[j] * y_im[idx]);
            ci = ci + (x_re[j] * y_im[idx] + x_im[j] * y_re[idx]);
        }
        conv_err = max_f64(conv_err, abs_f64(conv_re[k] - cr));
        conv_err = max_f64(conv_err, abs_f64(conv_im[k] - ci));
        h = fnv64_f64_bits(fnv64_f64_bits(h, conv_re[k]), conv_im[k]);
    }

    *max_dft_err_io = dft_err;
    *max_conv_err_io = conv_err;
    *h_io = h;

    free(x_re);
    free(x_im);
    free(y_re);
    free(y_im);
    free(fx_re);
    free(fx_im);
    free(fy_re);
    free(fy_im);
    free(prod_re);
    free(prod_im);
    free(conv_re);
    free(conv_im);
    free(conj_re);
    free(conj_im);
    free(a_re);
    free(a_im);
    free(t_re);
    free(t_im);
    free_bluestein_plan(&p);
}

static void run_length_bench(
    int n,
    int reps,
    int64_t *seed_io,
    Hash64 *h_io,
    double *max_rt_err_io,
    double *max_parseval_err_io
) {
    BluesteinPlan p = make_bluestein_plan(n);
    double *x_re = (double *)calloc((size_t)n, sizeof(double));
    double *x_im = (double *)calloc((size_t)n, sizeof(double));
    double *y_re = (double *)calloc((size_t)n, sizeof(double));
    double *y_im = (double *)calloc((size_t)n, sizeof(double));
    double *fx_re = (double *)calloc((size_t)n, sizeof(double));
    double *fx_im = (double *)calloc((size_t)n, sizeof(double));
    double *fy_re = (double *)calloc((size_t)n, sizeof(double));
    double *fy_im = (double *)calloc((size_t)n, sizeof(double));
    double *rec_re = (double *)calloc((size_t)n, sizeof(double));
    double *rec_im = (double *)calloc((size_t)n, sizeof(double));
    double *prod_re = (double *)calloc((size_t)n, sizeof(double));
    double *prod_im = (double *)calloc((size_t)n, sizeof(double));
    double *conv_re = (double *)calloc((size_t)n, sizeof(double));
    double *conv_im = (double *)calloc((size_t)n, sizeof(double));
    double *conj_re = (double *)calloc((size_t)n, sizeof(double));
    double *conj_im = (double *)calloc((size_t)n, sizeof(double));
    double *a_re = (double *)calloc((size_t)p.m, sizeof(double));
    double *a_im = (double *)calloc((size_t)p.m, sizeof(double));
    double *t_re = (double *)calloc((size_t)p.m, sizeof(double));
    double *t_im = (double *)calloc((size_t)p.m, sizeof(double));

    int64_t s = *seed_io;
    Hash64 h = *h_io;
    double rt_err = *max_rt_err_io;
    double pv_err = *max_parseval_err_io;

    for (int rep = 0; rep < reps; ++rep) {
        s = fill_signal(x_re, x_im, n, s);
        s = fill_signal(y_re, y_im, n, s);

        bluestein_fft(&p, x_re, x_im, a_re, a_im, t_re, t_im, fx_re, fx_im);
        bluestein_ifft(&p, fx_re, fx_im, conj_re, conj_im, a_re, a_im, t_re, t_im, rec_re, rec_im);
        bluestein_fft(&p, y_re, y_im, a_re, a_im, t_re, t_im, fy_re, fy_im);

        double time_e = 0.0;
        double freq_e = 0.0;
        for (int k = 0; k < n; ++k) {
            time_e = time_e + (x_re[k] * x_re[k] + x_im[k] * x_im[k]);
            freq_e = freq_e + (fx_re[k] * fx_re[k] + fx_im[k] * fx_im[k]);
            rt_err = max_f64(rt_err, abs_f64(rec_re[k] - x_re[k]));
            rt_err = max_f64(rt_err, abs_f64(rec_im[k] - x_im[k]));
            prod_re[k] = fx_re[k] * fy_re[k] - fx_im[k] * fy_im[k];
            prod_im[k] = fx_re[k] * fy_im[k] + fx_im[k] * fy_re[k];
        }
        double rel_pv = abs_f64(freq_e / (double)n - time_e) / (1.0 + time_e);
        pv_err = max_f64(pv_err, rel_pv);

        bluestein_ifft(&p, prod_re, prod_im, conj_re, conj_im, a_re, a_im, t_re, t_im, conv_re, conv_im);

        for (int k = 0; k < n; ++k) {
            h = fnv64_f64_bits(fnv64_f64_bits(h, rec_re[k]), rec_im[k]);
            h = fnv64_f64_bits(fnv64_f64_bits(h, conv_re[k]), conv_im[k]);
        }
    }

    *seed_io = s;
    *h_io = h;
    *max_rt_err_io = rt_err;
    *max_parseval_err_io = pv_err;

    free(x_re);
    free(x_im);
    free(y_re);
    free(y_im);
    free(fx_re);
    free(fx_im);
    free(fy_re);
    free(fy_im);
    free(rec_re);
    free(rec_im);
    free(prod_re);
    free(prod_im);
    free(conv_re);
    free(conv_im);
    free(conj_re);
    free(conj_im);
    free(a_re);
    free(a_im);
    free(t_re);
    free(t_im);
    free_bluestein_plan(&p);
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || s[0] == '\0') {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; ++i) {
        unsigned char c = (unsigned char)s[i];
        if (c < '0' || c > '9') {
            return def_val;
        }
        acc = acc * 10 + (int64_t)(c - '0');
        if (acc > 1000000) {
            return def_val;
        }
    }
    return acc > 0 ? (int)acc : def_val;
}

static int parse_cli_scale(int argc, char **argv) {
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            return parse_pos_int(argv[i + 1], 1);
        }
        if (argv[i][0] != '-') {
            return parse_pos_int(argv[i], 1);
        }
    }
    return 1;
}

int main(int argc, char **argv) {
    int scale = parse_cli_scale(argc, argv);
    int reps = BASE_REPS * scale;

    int64_t seed = 20261226LL;
    Hash64 h = {3421674724LL, 2216829733LL};
    double max_dft_err = 0.0;
    double max_conv_err = 0.0;
    double max_rt_err = 0.0;
    double max_parseval_err = 0.0;
    int64_t total_transforms = 0;
    int64_t total_pts = 0;

    for (int i = 0; i < NUM_DIRECT_CASES; ++i) {
        int n = DIRECT_LENGTHS[i];
        verify_direct_case(n, &seed, &h, &max_dft_err, &max_conv_err);
        total_transforms = total_transforms + 3;
        total_pts = total_pts + (int64_t)n * 3LL;
    }

    for (int i = 0; i < NUM_LENGTHS; ++i) {
        int n = BENCH_LENGTHS[i];
        run_length_bench(n, reps, &seed, &h, &max_rt_err, &max_parseval_err);
        total_transforms = total_transforms + (int64_t)reps * 4LL;
        total_pts = total_pts + (int64_t)reps * (int64_t)n * 4LL;
    }

    int64_t dft_err_e12 = round_i64(max_dft_err * 1000000000000.0);
    int64_t conv_err_e12 = round_i64(max_conv_err * 1000000000000.0);
    int64_t rt_err_e12 = round_i64(max_rt_err * 1000000000000.0);
    int64_t pv_err_e12 = round_i64(max_parseval_err * 1000000000000.0);

    h = fnv64_f64_bits(h, max_dft_err);
    h = fnv64_f64_bits(h, max_conv_err);
    h = fnv64_f64_bits(h, max_rt_err);
    h = fnv64_f64_bits(h, max_parseval_err);
    h = fnv64_i64(h, total_transforms);
    h = fnv64_i64(h, total_pts);

    int ok = (max_dft_err < 1e-10 && max_conv_err < 1e-10
        && max_rt_err < 1e-10 && max_parseval_err < 1e-10
        && total_transforms > 0) ? 1 : 0;

    printf(
        "math_fft_bluestein_arbitrary scale=%d lengths=%d transforms=%lld total_pts=%lld"
        " dft_err_e12=%lld conv_err_e12=%lld rt_err_e12=%lld pv_err_e12=%lld ok=%d checksum=%08x%08x\n",
        scale,
        NUM_LENGTHS,
        (long long)total_transforms,
        (long long)total_pts,
        (long long)dft_err_e12,
        (long long)conv_err_e12,
        (long long)rt_err_e12,
        (long long)pv_err_e12,
        ok,
        (unsigned int)(h.hi & U32_MASK),
        (unsigned int)(h.lo & U32_MASK)
    );

    return ok ? 0 : 1;
}
