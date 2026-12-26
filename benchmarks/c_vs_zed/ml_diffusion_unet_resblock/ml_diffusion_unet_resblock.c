/* 2D Diffusion UNet ResBlock + GroupNorm + SiLU + Residual Skip Connection Benchmark (C99).
 *
 * Runs a 4-stage 2D Diffusion UNet ResBlock cascade (8->16 proj, 16->16 identity,
 * 16->24 proj, 24->8 proj at 16x16 with G=4 groups) with ADM-style sinusoidal timestep
 * MLP + FiLM scale/shift conditioning, GroupNorm, SiLU, 3x3 convolutions, and 1x1/identity
 * residual skip connections. Bit-exact IEEE-754 parity with ml_diffusion_unet_resblock.zed.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define PI_VAL 3.141592653589793
#define TWO_PI 6.283185307179586
#define HALF_PI 1.5707963267948966

#define IMG_SZ 16
#define IMG_HW 256
#define N_GROUPS 4
#define T_DIM 16
#define C_BASE 8
#define BASE_ELEMS (C_BASE * IMG_HW)

#define OFF_X 0
#define OFF_H1 6144
#define OFF_H2 12288
#define OFF_SKIP 18432
#define OFF_TEMB 24576
#define OFF_FILM 24592
#define ACT_LEN 24640

#define W_B0 0
#define W_B1 4224
#define W_B2 9472
#define W_B3 19464
#define W_TMLP 22320
#define W_LEN 22736

static int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5);
}

static double fabs_d(double x) {
    return x < 0.0 ? 0.0 - x : x;
}

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static double fast_exp(double x) {
    if (x < -300.0) return 0.0;
    if (x > 300.0) return 1.0e130;
    int64_t k = round_i64(x * 1.4426950408889634);
    double r = x - (double)k * (2977044471.0 / 4294967296.0)
               - (double)k * 1.9082149292705877e-10;
    double p1 = 1.0 / 362880.0
                + r * (1.0 / 3628800.0
                       + r * (1.0 / 39916800.0 + r * (1.0 / 479001600.0)));
    double p2 = 1.0 / 120.0
                + r * (1.0 / 720.0 + r * (1.0 / 5040.0 + r * (1.0 / 40320.0 + r * p1)));
    double p = 1.0 + r * (1.0 + r * (0.5 + r * (1.0 / 6.0 + r * (1.0 / 24.0 + r * p2))));
    int64_t e = k >= 0 ? k : 0 - k;
    double base = k >= 0 ? 2.0 : 0.5;
    double acc = 1.0;
    while (e > 0) {
        if ((e & 1LL) != 0) acc *= base;
        e >>= 1;
        if (e > 0) base *= base;
    }
    return p * acc;
}

static double fast_sin(double x) {
    double v = x;
    while (v > PI_VAL) v -= TWO_PI;
    while (v < 0.0 - PI_VAL) v += TWO_PI;
    double a = v > HALF_PI ? PI_VAL - v : (v < 0.0 - HALF_PI ? 0.0 - PI_VAL - v : v);
    double a2 = a * a;
    double t1 = 1.0 - a2 * (1.0 / 110.0);
    double t2 = 1.0 - a2 * (1.0 / 72.0) * t1;
    double t3 = 1.0 - a2 * (1.0 / 42.0) * t2;
    double t4 = 1.0 - a2 * (1.0 / 20.0) * t3;
    return a * (1.0 - a2 * (1.0 / 6.0) * t4);
}

static double silu(double x) {
    return x / (1.0 + fast_exp(0.0 - x));
}

static void fnv64_range(uint32_t *hi_p, uint32_t *lo_p, const double *a, int off, int len) {
    uint64_t hi = *hi_p;
    uint64_t lo = *lo_p;
    for (int i = 0; i < len; i++) {
        double x = a[off + i];
        double ax = fabs_d(x);
        int small = (ax < 0.0009765625 && ax > 0.0);
        double m = small ? ax * 1024.0 : ax;
        int64_t e = small ? 1013 : 1023;
        while (m >= 2.0 && e < 2046) {
            m *= 0.5;
            e++;
        }
        while (m > 0.0 && m < 1.0 && e > 0) {
            m *= 2.0;
            e--;
        }
        double t = (e > 0 ? m - 1.0 : m * 0.5) * 1048576.0;
        uint64_t mhi = (uint64_t)((int64_t)t) & 1048575ULL;
        uint64_t whi = (x == 0.0)
            ? 0ULL
            : ((x < 0.0 ? 2147483648ULL : 0ULL) + (uint64_t)e * 1048576ULL + mhi);
        uint64_t wlo = (x == 0.0)
            ? 0ULL
            : ((uint64_t)((int64_t)((t - (double)mhi) * 4294967296.0)) & 4294967295ULL);
        uint64_t xlo = lo ^ wlo;
        uint64_t plo = xlo * 435ULL;
        hi = ((hi ^ whi) * 435ULL + (xlo & 16777215ULL) * 256ULL + (plo >> 32)) & 4294967295ULL;
        lo = plo & 4294967295ULL;
    }
    *hi_p = (uint32_t)hi;
    *lo_p = (uint32_t)lo;
}

static double l2_norm(const double *a, int off, int len) {
    double acc = 0.0;
    for (int i = 0; i < len; i++) {
        double v = a[off + i];
        acc += v * v;
    }
    return sqrt(acc);
}

static int64_t fill_range(double *a, int off, int len, int64_t seed, double sc, double bias) {
    int64_t s = seed;
    for (int i = 0; i < len; i++) {
        s = lcg_next(s);
        a[off + i] = bias + (double)((s % 2001LL) - 1000LL) * 0.001 * sc;
    }
    return s;
}

static int64_t init_block_gammas(double *w, int woff, int cin, int cout, int64_t seed) {
    int64_t s = fill_range(w, woff, cin, seed, 0.05, 1.0);
    int gn2_off = woff + 2 * cin + cout * cin * 9 + cout + 2 * cout * T_DIM + 2 * cout;
    return fill_range(w, gn2_off, cout, s, 0.05, 1.0);
}

static void init_weights(double *w) {
    int64_t s = fill_range(w, 0, W_LEN, 20261225LL, 0.075, 0.0);
    s = init_block_gammas(w, W_B0, 8, 16, s);
    s = init_block_gammas(w, W_B1, 16, 16, s);
    s = init_block_gammas(w, W_B2, 16, 24, s);
    (void)init_block_gammas(w, W_B3, 24, 8, s);
}

static void compute_temb(double *act, const double *w, int step_id) {
    double tf = (double)step_id * 0.03125;
    double feat[8];
    for (int k = 0; k < 4; k++) {
        double ang = tf * (1.0 + (double)k * 2.25) * PI_VAL;
        feat[2 * k] = fast_sin(ang);
        feat[2 * k + 1] = fast_sin(ang + HALF_PI);
    }
    double h1[16];
    int tw1 = W_TMLP;
    int tb1 = W_TMLP + 128;
    int tw2 = W_TMLP + 144;
    int tb2 = W_TMLP + 400;
    for (int j = 0; j < 16; j++) {
        double acc = w[tb1 + j];
        for (int k = 0; k < 8; k++) {
            acc += feat[k] * w[tw1 + j * 8 + k];
        }
        h1[j] = silu(acc);
    }
    for (int j = 0; j < 16; j++) {
        double acc = w[tb2 + j];
        for (int k = 0; k < 16; k++) {
            acc += h1[k] * w[tw2 + j * 16 + k];
        }
        act[OFF_TEMB + j] = acc;
    }
}

static void gn_silu(double *act, const double *w, int io, int oo, int c, int go, int bo) {
    int cpg = c / N_GROUPS;
    double inv_ng = 1.0 / (double)(cpg * IMG_HW);
    for (int g = 0; g < N_GROUPS; g++) {
        int c0 = g * cpg;
        double gsum = 0.0;
        for (int ci = 0; ci < cpg; ci++) {
            int base = io + (c0 + ci) * IMG_HW;
            for (int p = 0; p < IMG_HW; p++) gsum += act[base + p];
        }
        double mean = gsum * inv_ng;
        double vsum = 0.0;
        for (int ci = 0; ci < cpg; ci++) {
            int base = io + (c0 + ci) * IMG_HW;
            for (int p = 0; p < IMG_HW; p++) {
                double d = act[base + p] - mean;
                vsum += d * d;
            }
        }
        double inv_std = 1.0 / sqrt(vsum * inv_ng + 1.0e-5);
        for (int ci = 0; ci < cpg; ci++) {
            int ch = c0 + ci;
            double gam = w[go + ch];
            double bet = w[bo + ch];
            int ib = io + ch * IMG_HW;
            int ob = oo + ch * IMG_HW;
            for (int p = 0; p < IMG_HW; p++) {
                act[ob + p] = silu((act[ib + p] - mean) * inv_std * gam + bet);
            }
        }
    }
}

static double conv3x3_px(
    const double *act,
    const double *w,
    int io,
    int ic_n,
    int oc,
    int y,
    int x,
    int wo,
    double bb
) {
    double acc = bb;
    for (int ic = 0; ic < ic_n; ic++) {
        int wb = wo + (oc * ic_n + ic) * 9;
        int ib = io + ic * IMG_HW;
        for (int ky = 0; ky < 3; ky++) {
            int iy = y + ky - 1;
            if (iy >= 0 && iy < IMG_SZ) {
                int wrow = wb + ky * 3;
                int irow = ib + iy * IMG_SZ;
                for (int kx = 0; kx < 3; kx++) {
                    int ix = x + kx - 1;
                    if (ix >= 0 && ix < IMG_SZ) {
                        acc += act[irow + ix] * w[wrow + kx];
                    }
                }
            }
        }
    }
    return acc;
}

static void conv3x3(
    double *act,
    const double *w,
    int io,
    int oo,
    int ic_n,
    int oc_n,
    int wo,
    int bo
) {
    for (int oc = 0; oc < oc_n; oc++) {
        double bb = w[bo + oc];
        int ob = oo + oc * IMG_HW;
        for (int y = 0; y < IMG_SZ; y++) {
            for (int x = 0; x < IMG_SZ; x++) {
                act[ob + y * IMG_SZ + x] = conv3x3_px(act, w, io, ic_n, oc, y, x, wo, bb);
            }
        }
    }
}

static void apply_film(double *act, const double *w, int buf_o, int cout, int fwo, int fbo) {
    int n2 = 2 * cout;
    for (int j = 0; j < n2; j++) {
        double acc = w[fbo + j];
        for (int k = 0; k < T_DIM; k++) {
            acc += silu(act[OFF_TEMB + k]) * w[fwo + j * T_DIM + k];
        }
        act[OFF_FILM + j] = acc;
    }
    for (int oc = 0; oc < cout; oc++) {
        double sc = 1.0 + act[OFF_FILM + oc];
        double sh = act[OFF_FILM + cout + oc];
        int base = buf_o + oc * IMG_HW;
        for (int p = 0; p < IMG_HW; p++) {
            act[base + p] = act[base + p] * sc + sh;
        }
    }
}

static void add_residual_skip(
    double *act,
    const double *w,
    int xo,
    int h2o,
    int oo,
    int cin,
    int cout,
    int swo,
    int sbo,
    int has_proj
) {
    if (!has_proj) {
        int n = cout * IMG_HW;
        for (int i = 0; i < n; i++) {
            act[oo + i] = act[h2o + i] + act[xo + i];
        }
    } else {
        for (int oc = 0; oc < cout; oc++) {
            double bb = w[sbo + oc];
            int ob = oo + oc * IMG_HW;
            int hb = h2o + oc * IMG_HW;
            for (int p = 0; p < IMG_HW; p++) {
                double sk = bb;
                for (int ic = 0; ic < cin; ic++) {
                    sk += act[xo + ic * IMG_HW + p] * w[swo + oc * cin + ic];
                }
                act[ob + p] = act[hb + p] + sk;
            }
        }
    }
}

static double resblock_forward(
    double *act,
    const double *w,
    int cin,
    int cout,
    int woff,
    int has_proj,
    double *gn_rms_out
) {
    int gn1_g = woff;
    int gn1_b = gn1_g + cin;
    int c1_w = gn1_b + cin;
    int c1_b = c1_w + cout * cin * 9;
    int fm_w = c1_b + cout;
    int fm_b = fm_w + 2 * cout * T_DIM;
    int gn2_g = fm_b + 2 * cout;
    int gn2_b = gn2_g + cout;
    int c2_w = gn2_b + cout;
    int c2_b = c2_w + cout * cout * 9;
    int sk_w = c2_b + cout;
    int sk_b = sk_w + cout * cin;

    gn_silu(act, w, OFF_X, OFF_H1, cin, gn1_g, gn1_b);
    conv3x3(act, w, OFF_H1, OFF_H2, cin, cout, c1_w, c1_b);
    apply_film(act, w, OFF_H2, cout, fm_w, fm_b);
    gn_silu(act, w, OFF_H2, OFF_H1, cout, gn2_g, gn2_b);
    *gn_rms_out = l2_norm(act, OFF_H1, cout * IMG_HW) / sqrt((double)(cout * IMG_HW));
    conv3x3(act, w, OFF_H1, OFF_H2, cout, cout, c2_w, c2_b);
    add_residual_skip(act, w, OFF_X, OFF_H2, OFF_SKIP, cin, cout, sk_w, sk_b, has_proj);

    int out_n = cout * IMG_HW;
    double skip_delta = l2_norm(act, OFF_H2, out_n);
    for (int i = 0; i < out_n; i++) {
        act[OFF_X + i] = act[OFF_SKIP + i];
    }
    return skip_delta;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (int i = 0; s[i]; i++) {
        unsigned char b = (unsigned char)s[i];
        if (b < '0' || b > '9' || acc > 100000) return def_val;
        acc = acc * 10 + (int64_t)(b - '0');
    }
    return (acc > 0 && acc <= 1000000) ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = 1;
    int arg_i = 1;
    while (arg_i < argc) {
        if (strcmp(argv[arg_i], "--scale") == 0 && arg_i + 1 < argc) {
            scale = parse_pos_int(argv[arg_i + 1], 1);
            arg_i += 2;
        } else if (arg_i == 1) {
            scale = parse_pos_int(argv[arg_i], 1);
            arg_i += 1;
        } else {
            arg_i += 1;
        }
    }

    int steps = 8 * scale;
    double *w = (double *)calloc(W_LEN, sizeof(double));
    double *act = (double *)calloc(ACT_LEN, sizeof(double));
    if (!w || !act) {
        free(w);
        free(act);
        return 1;
    }

    init_weights(w);
    (void)fill_range(act, OFF_X, BASE_ELEMS, 73856093LL, 0.85, 0.0);

    double out_l2_sum = 0.0;
    double gn_rms_sum = 0.0;
    double skip_l2_sum = 0.0;
    int total_blocks = 0;

    for (int s = 0; s < steps; s++) {
        compute_temb(act, w, s + 1);
        double g0 = 0.0, g1 = 0.0, g2 = 0.0, g3 = 0.0;
        double d0 = resblock_forward(act, w, 8, 16, W_B0, 1, &g0);
        double d1 = resblock_forward(act, w, 16, 16, W_B1, 0, &g1);
        double d2 = resblock_forward(act, w, 16, 24, W_B2, 1, &g2);
        double d3 = resblock_forward(act, w, 24, 8, W_B3, 1, &g3);
        out_l2_sum += l2_norm(act, OFF_X, BASE_ELEMS);
        gn_rms_sum += g0 + g1 + g2 + g3;
        skip_l2_sum += d0 + d1 + d2 + d3;
        total_blocks += 4;
    }

    double sum_x = 0.0;
    double max_x = 0.0;
    for (int i = 0; i < BASE_ELEMS; i++) {
        double v = act[OFF_X + i];
        double av = fabs_d(v);
        sum_x += v;
        if (av > max_x) max_x = av;
    }

    uint32_t hi = 3421674724U;
    uint32_t lo = 2216829733U;
    fnv64_range(&hi, &lo, act, OFF_X, BASE_ELEMS);
    fnv64_range(&hi, &lo, act, OFF_H1, BASE_ELEMS);
    fnv64_range(&hi, &lo, act, OFF_TEMB, T_DIM);

    printf(
        "ml_diffusion_unet_resblock scale=%d steps=%d blocks=%d H=%d W=%d G=%d\n"
        "stats out_l2_e6=%lld out_mean_e6=%lld out_max_e6=%lld"
        " gn_rms_e6=%lld skip_l2_e6=%lld fnv64=%08x%08x\n",
        scale,
        steps,
        total_blocks,
        IMG_SZ,
        IMG_SZ,
        N_GROUPS,
        (long long)round_i64(out_l2_sum * 1.0e6),
        (long long)round_i64((sum_x / (double)BASE_ELEMS) * 1.0e6),
        (long long)round_i64(max_x * 1.0e6),
        (long long)round_i64(gn_rms_sum * 1.0e6),
        (long long)round_i64(skip_l2_sum * 1.0e6),
        hi,
        lo
    );

    free(w);
    free(act);
    return 0;
}
