/*
 * Edge-Preserving 5x5 Separable & 2D Bilateral Filter Benchmark (C99).
 *
 * Deterministic workload (fixed split-32 Xorshift64 seed, zero external inputs):
 *   - Synthetic 256x256 grayscale f64 image (65,536 pixels) combining smooth
 *     gradients, a sharp step-edge rectangle, a circular disc, a 16x16
 *     checkerboard patch, a diagonal ridge, and additive Irwin-Hall noise.
 *   - Stage 1: 2 iterations of separable 5-tap (horizontal + vertical)
 *     edge-preserving bilateral filter (sigma_s = 1.5, sigma_r = 0.12).
 *   - Stage 2: 2 iterations of full 2D 5x5 (25-tap) edge-preserving bilateral
 *     filter (sigma_s = 1.5, sigma_r = 0.12) on the noisy input image.
 *   - Strict IEEE-754 non-contracting binary64 arithmetic (-ffp-contract=off)
 *     with exact bit-cast uint64 FNV-1a checksums and edge-gradient energy.
 *
 * Bit-exact parity with Pure-Zed (img_bilateral_filter.zed).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define IMG_W 256
#define IMG_H 256
#define PIXELS (IMG_W * IMG_H)
#define SEP_ITERS 2
#define FULL_ITERS 2

static const double SW0 = 1.0;
static const double SW1 = 0.8007374029168081;
static const double SW2 = 0.41111229050718745;
static const double INV_2SR2 = 34.72222222222222;
static const double LN2_HI = 0.6931471803691238;
static const double LN2_LO = 1.9082149292705877e-10;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} U64;

static inline double fclamp(double x, double lo, double hi) {
    if (x < lo) return lo;
    if (x > hi) return hi;
    return x;
}

static inline double fabs_d(double x) {
    return x < 0.0 ? (0.0 - x) : x;
}

static inline int clamp_i(int v, int lo, int hi) {
    if (v < lo) return lo;
    if (v > hi) return hi;
    return v;
}

static inline double fast_exp_neg(double x) {
    if (x <= -40.0) return 0.0;
    int64_t k = (int64_t)((0.0 - x) * 1.4426950408889634 + 0.5);
    double fk = (double)k;
    double r = (x + fk * LN2_HI) + fk * LN2_LO;
    double p1 = 0.0001984126984126984 +
                r * (2.48015873015873e-5 + r * 2.7557319223985893e-6);
    double p2 = 0.041666666666666664 +
                r * (0.008333333333333333 + r * (0.001388888888888889 + r * p1));
    double p = 1.0 + r * (1.0 + r * (0.5 + r * (0.16666666666666666 + r * p2)));
    double s1 = (k & 1) != 0 ? (p * 0.5) : p;
    double s2 = (k & 2) != 0 ? (s1 * 0.25) : s1;
    double s3 = (k & 4) != 0 ? (s2 * 0.0625) : s2;
    double s4 = (k & 8) != 0 ? (s3 * 0.00390625) : s3;
    double s5 = (k & 16) != 0 ? (s4 * 1.52587890625e-5) : s4;
    return (k & 32) != 0 ? (s5 * 2.3283064365386963e-10) : s5;
}

static inline U64 xorshift64_step(U64 s) {
    uint32_t sh_hi1 = ((s.hi & 524287u) << 13) | (s.lo >> 19);
    uint32_t sh_lo1 = (s.lo & 524287u) << 13;
    uint32_t hi1 = s.hi ^ sh_hi1;
    uint32_t lo1 = s.lo ^ sh_lo1;

    uint32_t sh_hi2 = hi1 >> 7;
    uint32_t sh_lo2 = (lo1 >> 7) | ((hi1 & 127u) << 25);
    uint32_t hi2 = hi1 ^ sh_hi2;
    uint32_t lo2 = lo1 ^ sh_lo2;

    uint32_t sh_hi3 = ((hi2 & 32767u) << 17) | (lo2 >> 15);
    uint32_t sh_lo3 = (lo2 & 32767u) << 17;
    U64 out;
    out.hi = hi2 ^ sh_hi3;
    out.lo = lo2 ^ sh_lo3;
    return out;
}

static inline double rng_to_f64(U64 s) {
    return ((double)s.hi * 2097152.0 + (double)(s.lo >> 11)) * 1.1102230246251565e-16;
}

static inline U64 f64_to_u64_bits(double x) {
    uint64_t u = 0;
    if (x == 0.0) {
        U64 z = {0u, 0u};
        return z;
    }
    memcpy(&u, &x, sizeof(u));
    U64 out;
    out.hi = (uint32_t)(u >> 32);
    out.lo = (uint32_t)(u & 0xFFFFFFFFu);
    return out;
}

static inline U64 fnv64_mix(U64 h, U64 v) {
    uint64_t xlo = (uint64_t)(h.lo ^ v.lo);
    uint64_t plo = xlo * 435ULL;
    uint64_t nhi = ((uint64_t)(h.hi ^ v.hi) * 435ULL +
                    (xlo & 16777215ULL) * 256ULL + (plo >> 32)) &
                   0xFFFFFFFFULL;
    U64 out;
    out.hi = (uint32_t)nhi;
    out.lo = (uint32_t)(plo & 0xFFFFFFFFULL);
    return out;
}

static U64 fnv64_slice(U64 h, const double *a, int n) {
    U64 acc = h;
    for (int i = 0; i < n; i++) {
        acc = fnv64_mix(acc, f64_to_u64_bits(a[i]));
    }
    return acc;
}

static void generate_synthetic_image(double *img) {
    U64 rng = {2654435769u, 2246822507u};
    for (int y = 0; y < IMG_H; y++) {
        double fy = (double)y * (1.0 / 255.0);
        int row = y * IMG_W;
        for (int x = 0; x < IMG_W; x++) {
            double fx = (double)x * (1.0 / 255.0);
            double base = 0.14 + 0.24 * fx + 0.18 * fy;

            double rect = (x >= 48 && x <= 140 && y >= 44 && y <= 148) ? 0.40 : 0.0;

            int dx_c = x - 176;
            int dy_c = y - 152;
            double disc = (dx_c * dx_c + dy_c * dy_c <= 2116) ? 0.34 : 0.0;

            double chk = 0.0;
            if (x >= 24 && x < 88 && y >= 168 && y < 232) {
                int tx = (x - 24) >> 4;
                int ty = (y - 168) >> 4;
                chk = (((tx + ty) & 1) == 0) ? 0.20 : -0.14;
            }

            int d_diag = x - y;
            int ad = d_diag < 0 ? (0 - d_diag) : d_diag;
            double ridge = (x >= 152 && x <= 232 && ad <= 6) ? 0.26 : 0.0;

            U64 r1 = xorshift64_step(rng);
            U64 r2 = xorshift64_step(r1);
            U64 r3 = xorshift64_step(r2);
            rng = r3;
            double noise = (rng_to_f64(r1) + rng_to_f64(r2) + rng_to_f64(r3) - 1.5) * 0.055;

            img[row + x] = fclamp(base + rect + disc + chk + ridge + noise, 0.0, 1.0);
        }
    }
}

static void bilateral_sep_h(const double *src, double *dst) {
    for (int y = 0; y < IMG_H; y++) {
        int row = y * IMG_W;
        for (int x = 0; x < IMG_W; x++) {
            int idx = row + x;
            double vc = src[idx];

            double v0 = src[row + clamp_i(x - 2, 0, IMG_W - 1)];
            double d0 = v0 - vc;
            double w0 = SW2 * fast_exp_neg((0.0 - d0 * d0) * INV_2SR2);

            double v1 = src[row + clamp_i(x - 1, 0, IMG_W - 1)];
            double d1 = v1 - vc;
            double w1 = SW1 * fast_exp_neg((0.0 - d1 * d1) * INV_2SR2);

            double v3 = src[row + clamp_i(x + 1, 0, IMG_W - 1)];
            double d3 = v3 - vc;
            double w3 = SW1 * fast_exp_neg((0.0 - d3 * d3) * INV_2SR2);

            double v4 = src[row + clamp_i(x + 2, 0, IMG_W - 1)];
            double d4 = v4 - vc;
            double w4 = SW2 * fast_exp_neg((0.0 - d4 * d4) * INV_2SR2);

            double ws = (((w0 + w1) + SW0) + w3) + w4;
            double vs = (((v0 * w0 + v1 * w1) + vc * SW0) + v3 * w3) + v4 * w4;
            dst[idx] = vs / ws;
        }
    }
}

static void bilateral_sep_v(const double *src, double *dst) {
    for (int y = 0; y < IMG_H; y++) {
        int row = y * IMG_W;
        int r0 = clamp_i(y - 2, 0, IMG_H - 1) * IMG_W;
        int r1 = clamp_i(y - 1, 0, IMG_H - 1) * IMG_W;
        int r3 = clamp_i(y + 1, 0, IMG_H - 1) * IMG_W;
        int r4 = clamp_i(y + 2, 0, IMG_H - 1) * IMG_W;
        for (int x = 0; x < IMG_W; x++) {
            int idx = row + x;
            double vc = src[idx];

            double v0 = src[r0 + x];
            double d0 = v0 - vc;
            double w0 = SW2 * fast_exp_neg((0.0 - d0 * d0) * INV_2SR2);

            double v1 = src[r1 + x];
            double d1 = v1 - vc;
            double w1 = SW1 * fast_exp_neg((0.0 - d1 * d1) * INV_2SR2);

            double v3 = src[r3 + x];
            double d3 = v3 - vc;
            double w3 = SW1 * fast_exp_neg((0.0 - d3 * d3) * INV_2SR2);

            double v4 = src[r4 + x];
            double d4 = v4 - vc;
            double w4 = SW2 * fast_exp_neg((0.0 - d4 * d4) * INV_2SR2);

            double ws = (((w0 + w1) + SW0) + w3) + w4;
            double vs = (((v0 * w0 + v1 * w1) + vc * SW0) + v3 * w3) + v4 * w4;
            dst[idx] = vs / ws;
        }
    }
}

static inline double sw_1d(int d) {
    if (d == 0) return SW0;
    if (d == 1 || d == -1) return SW1;
    return SW2;
}

static void bilateral_2d_5x5(const double *src, double *dst) {
    for (int y = 0; y < IMG_H; y++) {
        int row = y * IMG_W;
        for (int x = 0; x < IMG_W; x++) {
            int idx = row + x;
            double vc = src[idx];
            int xm2 = clamp_i(x - 2, 0, IMG_W - 1);
            int xm1 = clamp_i(x - 1, 0, IMG_W - 1);
            int xp1 = clamp_i(x + 1, 0, IMG_W - 1);
            int xp2 = clamp_i(x + 2, 0, IMG_W - 1);
            double w_sum = 0.0;
            double v_sum = 0.0;

            for (int ky = 0; ky < 5; ky++) {
                int dy = ky - 2;
                int qrow = clamp_i(y + dy, 0, IMG_H - 1) * IMG_W;
                double sy = sw_1d(dy);

                double v0 = src[qrow + xm2];
                double d0 = v0 - vc;
                double w0 = (sy * SW2) * fast_exp_neg((0.0 - d0 * d0) * INV_2SR2);

                double v1 = src[qrow + xm1];
                double d1 = v1 - vc;
                double w1 = (sy * SW1) * fast_exp_neg((0.0 - d1 * d1) * INV_2SR2);

                double v2 = src[qrow + x];
                double d2 = v2 - vc;
                double w2 = (sy * SW0) * fast_exp_neg((0.0 - d2 * d2) * INV_2SR2);

                double v3 = src[qrow + xp1];
                double d3 = v3 - vc;
                double w3 = (sy * SW1) * fast_exp_neg((0.0 - d3 * d3) * INV_2SR2);

                double v4 = src[qrow + xp2];
                double d4 = v4 - vc;
                double w4 = (sy * SW2) * fast_exp_neg((0.0 - d4 * d4) * INV_2SR2);

                w_sum = w_sum + ((((w0 + w1) + w2) + w3) + w4);
                v_sum = v_sum +
                        ((((v0 * w0 + v1 * w1) + v2 * w2) + v3 * w3) + v4 * w4);
            }
            dst[idx] = v_sum / w_sum;
        }
    }
}

static double sum_pixels(const double *a, int n) {
    double s = 0.0;
    for (int i = 0; i < n; i++) {
        s = s + a[i];
    }
    return s;
}

static double edge_gradient_sum(const double *a) {
    double acc = 0.0;
    for (int y = 1; y < IMG_H - 1; y++) {
        int row = y * IMG_W;
        for (int x = 1; x < IMG_W - 1; x++) {
            double c = a[row + x];
            double gx = fabs_d(c - a[row + x - 1]);
            double gy = fabs_d(c - a[row - IMG_W + x]);
            acc = acc + (gx + gy);
        }
    }
    return acc;
}

int main(void) {
    double *orig = (double *)malloc((size_t)PIXELS * sizeof(double));
    double *buf_a = (double *)malloc((size_t)PIXELS * sizeof(double));
    double *buf_b = (double *)malloc((size_t)PIXELS * sizeof(double));
    double *sep_out = (double *)malloc((size_t)PIXELS * sizeof(double));
    if (!orig || !buf_a || !buf_b || !sep_out) {
        free(orig);
        free(buf_a);
        free(buf_b);
        free(sep_out);
        return 1;
    }

    generate_synthetic_image(orig);

    /* Stage 1: Separable 5-tap (H + V) bilateral filter */
    memcpy(buf_a, orig, (size_t)PIXELS * sizeof(double));
    for (int it = 0; it < SEP_ITERS; it++) {
        bilateral_sep_h(buf_a, buf_b);
        bilateral_sep_v(buf_b, buf_a);
    }
    memcpy(sep_out, buf_a, (size_t)PIXELS * sizeof(double));

    /* Stage 2: Full 2D 5x5 bilateral filter */
    memcpy(buf_a, orig, (size_t)PIXELS * sizeof(double));
    for (int it = 0; it < FULL_ITERS; it++) {
        bilateral_2d_5x5(buf_a, buf_b);
        double *tmp = buf_a;
        buf_a = buf_b;
        buf_b = tmp;
    }

    double sep_sum = sum_pixels(sep_out, PIXELS);
    double full_sum = sum_pixels(buf_a, PIXELS);
    double edge_sum = edge_gradient_sum(buf_a);

    U64 fnv = {3421674724u, 2216829733u};
    fnv = fnv64_slice(fnv, sep_out, PIXELS);
    fnv = fnv64_slice(fnv, buf_a, PIXELS);

    U64 sep_b = f64_to_u64_bits(sep_sum);
    U64 full_b = f64_to_u64_bits(full_sum);
    U64 edge_b = f64_to_u64_bits(edge_sum);

    printf("img_bilateral_filter w=%d h=%d k=5x5 sep_iters=%d full_iters=%d "
           "sep_bits=%08x%08x full_bits=%08x%08x edge_bits=%08x%08x fnv64=%08x%08x\n",
           IMG_W, IMG_H, SEP_ITERS, FULL_ITERS, sep_b.hi, sep_b.lo, full_b.hi,
           full_b.lo, edge_b.hi, edge_b.lo, fnv.hi, fnv.lo);

    free(orig);
    free(buf_a);
    free(buf_b);
    free(sep_out);
    return 0;
}
