/* 2D Diffusion UNet Residual Block + Deterministic DDIM Denoising Sampler Step (C99 Reference).
 *
 * Workload: Multi-scale 2D Diffusion UNet (Encoder ResBlock -> 2x2 Stride-2 Downsample ->
 *           Bottleneck ResBlock -> 2x Nearest Upsample + Skip Concat -> Decoder ResBlock ->
 *           GroupNorm + SiLU + Conv3x3 Head) with sinusoidal timestep MLP conditioning and
 *           deterministic DDIM (eta = 0) denoising sampler steps over a linear beta schedule.
 * Config:   C0=8, C1=16, H=16, W=16, G=4, T=1000, steps=4*scale, deterministic LCG init.
 * Parity:   Strict IEEE-754 bit-exact f64 parity with Pure-Zed (-ffp-contract=off, sqrt only).
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    H0 = 16,
    W0 = 16,
    H1 = 8,
    W1 = 8,
    C0 = 8,
    C1 = 16,
    CCAT = 24,
    GROUPS = 4,
    T_MAX = 1000,
    STEPS_PER_SCALE = 4,
    OFF_XT = 0,
    OFF_EPS = 2048,
    OFF_X0P = 4096,
    OFF_SKIP0 = 6144,
    OFF_BUFA = 8192,
    OFF_BUFB = 14336,
    OFF_BUFC = 20480,
    OFF_TEMB = 24576,
    ACT_TOTAL = 24592,
    OFF_WIN_W = 0,
    OFF_WIN_B = 576,
    OFF_R0 = 584,
    OFF_DN_W = 1784,
    OFF_DN_B = 2296,
    OFF_R1 = 2312,
    OFF_R2 = 7016,
    OFF_OUT_G = 9600,
    OFF_OUT_B = 9608,
    OFF_OUT_W = 9616,
    OFF_OUT_CB = 10192,
    OFF_TW1 = 10200,
    OFF_TB1 = 10328,
    OFF_TW2 = 10344,
    OFF_TB2 = 10600,
    W_TOTAL = 10616
};

static const double PI_VAL = 3.141592653589793;
static const double TWO_PI = 6.283185307179586;
static const double HALF_PI = 1.5707963267948966;
static const double GN_EPS = 1.0e-5;
static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static int64_t round_i64(double x) {
    return (int64_t)((x >= 0.0) ? (x + 0.5) : (x - 0.5));
}

static double fabs_d(double x) {
    return (x < 0.0) ? (0.0 - x) : x;
}

static double clamp_d(double x, double lo, double hi) {
    if (x < lo) {
        return lo;
    }
    if (x > hi) {
        return hi;
    }
    return x;
}

static double fast_exp(double x) {
    if (x < -300.0) {
        return 0.0;
    }
    if (x > 300.0) {
        return 1.0e130;
    }
    int64_t k = round_i64(x * 1.4426950408889634);
    double r = (x - (double)k * (2977044471.0 / 4294967296.0)) - (double)k * 1.9082149292705877e-10;
    double p1 = 1.0 / 362880.0 + r * (1.0 / 3628800.0 + r * (1.0 / 39916800.0 + r * (1.0 / 479001600.0)));
    double p2 = 1.0 / 120.0 + r * (1.0 / 720.0 + r * (1.0 / 5040.0 + r * (1.0 / 40320.0 + r * p1)));
    double p = 1.0 + r * (1.0 + r * (0.5 + r * (1.0 / 6.0 + r * (1.0 / 24.0 + r * p2))));
    int64_t e = (k >= 0) ? k : (0 - k);
    double base = (k >= 0) ? 2.0 : 0.5;
    double sc = 1.0;
    while (e > 0) {
        if ((e & 1LL) != 0LL) {
            sc = sc * base;
        }
        e = e >> 1;
        if (e > 0) {
            base = base * base;
        }
    }
    return p * sc;
}

static double fast_sin(double x) {
    double a = x;
    while (a > PI_VAL) {
        a = a - TWO_PI;
    }
    while (a < 0.0 - PI_VAL) {
        a = a + TWO_PI;
    }
    if (a > HALF_PI) {
        a = PI_VAL - a;
    } else if (a < 0.0 - HALF_PI) {
        a = (0.0 - PI_VAL) - a;
    }
    double a2 = a * a;
    double t = 1.0 - a2 * (1.0 / 110.0);
    t = 1.0 - a2 * (1.0 / 72.0) * t;
    t = 1.0 - a2 * (1.0 / 42.0) * t;
    t = 1.0 - a2 * (1.0 / 20.0) * t;
    t = 1.0 - a2 * (1.0 / 6.0) * t;
    return a * t;
}

static double silu(double x) {
    return x / (1.0 + fast_exp(0.0 - x));
}

static uint64_t fnv64_range(uint64_t h, const double *a, int off, int len) {
    for (int i = 0; i < len; i++) {
        uint64_t bits = 0;
        double x = a[off + i];
        if (x != 0.0) {
            memcpy(&bits, &x, sizeof(bits));
        }
        h = (h ^ bits) * FNV64_PRIME;
    }
    return h;
}

static double l2_norm(const double *a, int off, int len) {
    double acc = 0.0;
    for (int i = 0; i < len; i++) {
        double v = a[off + i];
        acc = acc + v * v;
    }
    return sqrt(acc);
}

static int64_t fill_range(double *a, int off, int len, int64_t seed, double scale, double bias) {
    int64_t s = seed;
    for (int i = 0; i < len; i++) {
        s = lcg_next(s);
        double u = (double)(s % 2001LL - 1000LL) * 0.001;
        a[off + i] = bias + u * scale;
    }
    return s;
}

static void init_weights(double *w) {
    int64_t s = fill_range(w, 0, W_TOTAL, 20261224LL, 0.08, 0.0);
    s = fill_range(w, OFF_R0, C0, s, 0.05, 1.0);
    s = fill_range(w, OFF_R0 + 600, C0, s, 0.05, 1.0);
    s = fill_range(w, OFF_R1, C1, s, 0.05, 1.0);
    s = fill_range(w, OFF_R1 + 2352, C1, s, 0.05, 1.0);
    s = fill_range(w, OFF_R2, CCAT, s, 0.05, 1.0);
    s = fill_range(w, OFF_R2 + 1784, C0, s, 0.05, 1.0);
    (void)fill_range(w, OFF_OUT_G, C0, s, 0.05, 1.0);
}

static void init_alphas_bar(double *ab) {
    ab[0] = 1.0;
    double prod = 1.0;
    for (int k = 1; k <= T_MAX; k++) {
        double frac = (double)(k - 1) / (double)(T_MAX - 1);
        double beta = 0.00085 + (0.012 - 0.00085) * frac;
        prod = prod * (1.0 - beta);
        ab[k] = prod;
    }
}

static void compute_temb(double *act, const double *w, int t) {
    double tf = (double)t * 0.001;
    double feat[8];
    for (int k = 0; k < 4; k++) {
        double ang = tf * (1.0 + (double)k * 2.5) * PI_VAL;
        feat[2 * k] = fast_sin(ang);
        feat[2 * k + 1] = fast_sin(ang + HALF_PI);
    }
    double h1[16];
    for (int j = 0; j < 16; j++) {
        double acc = w[OFF_TB1 + j];
        for (int k = 0; k < 8; k++) {
            acc = acc + feat[k] * w[OFF_TW1 + j * 8 + k];
        }
        h1[j] = silu(acc);
    }
    for (int j = 0; j < 16; j++) {
        double acc = w[OFF_TB2 + j];
        for (int k = 0; k < 16; k++) {
            acc = acc + h1[k] * w[OFF_TW2 + j * 16 + k];
        }
        act[OFF_TEMB + j] = acc;
    }
}

static void group_norm_silu(double *act, const double *w, int in_off, int out_off,
                            int c, int h, int wd, int g_off, int b_off) {
    int hw = h * wd;
    int cpg = c / GROUPS;
    int ng = cpg * hw;
    double inv_ng = 1.0 / (double)ng;
    for (int g = 0; g < GROUPS; g++) {
        int c0 = g * cpg;
        double sum = 0.0;
        for (int ci = 0; ci < cpg; ci++) {
            int base = in_off + (c0 + ci) * hw;
            for (int p = 0; p < hw; p++) {
                sum = sum + act[base + p];
            }
        }
        double mean = sum * inv_ng;
        double var_sum = 0.0;
        for (int ci = 0; ci < cpg; ci++) {
            int base = in_off + (c0 + ci) * hw;
            for (int p = 0; p < hw; p++) {
                double d = act[base + p] - mean;
                var_sum = var_sum + d * d;
            }
        }
        double inv_std = 1.0 / sqrt(var_sum * inv_ng + GN_EPS);
        for (int ci = 0; ci < cpg; ci++) {
            int ch = c0 + ci;
            double gam = w[g_off + ch];
            double bet = w[b_off + ch];
            int ib = in_off + ch * hw;
            int ob = out_off + ch * hw;
            for (int p = 0; p < hw; p++) {
                double v = (act[ib + p] - mean) * inv_std * gam + bet;
                act[ob + p] = silu(v);
            }
        }
    }
}

static void conv3x3(double *act, const double *w, int in_off, int out_off,
                    int in_c, int out_c, int h, int wd, int w_off, int b_off, int add_t) {
    int hw = h * wd;
    for (int oc = 0; oc < out_c; oc++) {
        double base_b = w[b_off + oc] + (add_t ? act[OFF_TEMB + oc] : 0.0);
        for (int y = 0; y < h; y++) {
            for (int x = 0; x < wd; x++) {
                double acc = base_b;
                for (int ic = 0; ic < in_c; ic++) {
                    int wbase = w_off + (oc * in_c + ic) * 9;
                    int ibase = in_off + ic * hw;
                    for (int ky = 0; ky < 3; ky++) {
                        int iy = y + ky - 1;
                        if (iy >= 0 && iy < h) {
                            for (int kx = 0; kx < 3; kx++) {
                                int ix = x + kx - 1;
                                if (ix >= 0 && ix < wd) {
                                    acc = acc + act[ibase + iy * wd + ix] * w[wbase + ky * 3 + kx];
                                }
                            }
                        }
                    }
                }
                act[out_off + oc * hw + y * wd + x] = acc;
            }
        }
    }
}

static void add_residual(double *act, const double *w, int in_off, int out_off,
                         int in_c, int out_c, int hw, int sw_off, int sb_off, int has_sc) {
    if (!has_sc) {
        int n = out_c * hw;
        for (int i = 0; i < n; i++) {
            act[out_off + i] = act[out_off + i] + act[in_off + i];
        }
        return;
    }
    for (int oc = 0; oc < out_c; oc++) {
        double bv = w[sb_off + oc];
        for (int p = 0; p < hw; p++) {
            double acc = bv;
            for (int ic = 0; ic < in_c; ic++) {
                acc = acc + act[in_off + ic * hw + p] * w[sw_off + oc * in_c + ic];
            }
            act[out_off + oc * hw + p] = act[out_off + oc * hw + p] + acc;
        }
    }
}

static void resblock(double *act, const double *w, int in_off, int out_off,
                     int tmp1_off, int tmp2_off, int in_c, int out_c,
                     int h, int wd, int base_w, int has_sc) {
    int g1 = base_w;
    int b1 = g1 + in_c;
    int w1 = b1 + in_c;
    int cb1 = w1 + out_c * in_c * 9;
    int g2 = cb1 + out_c;
    int b2 = g2 + out_c;
    int w2 = b2 + out_c;
    int cb2 = w2 + out_c * out_c * 9;
    int sw = cb2 + out_c;
    int sb = sw + out_c * in_c;
    group_norm_silu(act, w, in_off, tmp1_off, in_c, h, wd, g1, b1);
    conv3x3(act, w, tmp1_off, tmp2_off, in_c, out_c, h, wd, w1, cb1, 1);
    group_norm_silu(act, w, tmp2_off, tmp1_off, out_c, h, wd, g2, b2);
    conv3x3(act, w, tmp1_off, out_off, out_c, out_c, h, wd, w2, cb2, 0);
    add_residual(act, w, in_off, out_off, in_c, out_c, h * wd, sw, sb, has_sc);
}

static void downsample_2x(double *act, const double *w, int in_off, int out_off) {
    int hw_in = H0 * W0;
    int hw_out = H1 * W1;
    for (int oc = 0; oc < C1; oc++) {
        double bv = w[OFF_DN_B + oc];
        for (int y = 0; y < H1; y++) {
            for (int x = 0; x < W1; x++) {
                double acc = bv;
                for (int ic = 0; ic < C0; ic++) {
                    int wb = OFF_DN_W + (oc * C0 + ic) * 4;
                    int ib = in_off + ic * hw_in;
                    acc = acc + act[ib + (2 * y) * W0 + (2 * x)] * w[wb];
                    acc = acc + act[ib + (2 * y) * W0 + (2 * x + 1)] * w[wb + 1];
                    acc = acc + act[ib + (2 * y + 1) * W0 + (2 * x)] * w[wb + 2];
                    acc = acc + act[ib + (2 * y + 1) * W0 + (2 * x + 1)] * w[wb + 3];
                }
                act[out_off + oc * hw_out + y * W1 + x] = acc;
            }
        }
    }
}

static void upsample_concat(double *act, int up_in, int skip_in, int out_off) {
    int hw_in = H1 * W1;
    int hw_out = H0 * W0;
    for (int c = 0; c < C1; c++) {
        for (int y = 0; y < H0; y++) {
            int sy = y / 2;
            for (int x = 0; x < W0; x++) {
                int sx = x / 2;
                act[out_off + c * hw_out + y * W0 + x] = act[up_in + c * hw_in + sy * W1 + sx];
            }
        }
    }
    int skip_sz = C0 * hw_out;
    int skip_dst = out_off + C1 * hw_out;
    for (int i = 0; i < skip_sz; i++) {
        act[skip_dst + i] = act[skip_in + i];
    }
}

static void unet_forward(double *act, const double *w, int t) {
    compute_temb(act, w, t);
    conv3x3(act, w, OFF_XT, OFF_BUFB, C0, C0, H0, W0, OFF_WIN_W, OFF_WIN_B, 0);
    resblock(act, w, OFF_BUFB, OFF_SKIP0, OFF_BUFA, OFF_BUFC, C0, C0, H0, W0, OFF_R0, 0);
    downsample_2x(act, w, OFF_SKIP0, OFF_BUFB);
    resblock(act, w, OFF_BUFB, OFF_BUFC, OFF_BUFA, OFF_BUFA + 2048, C1, C1, H1, W1, OFF_R1, 0);
    upsample_concat(act, OFF_BUFC, OFF_SKIP0, OFF_BUFA);
    resblock(act, w, OFF_BUFA, OFF_BUFC, OFF_BUFB, OFF_BUFC + 2048, CCAT, C0, H0, W0, OFF_R2, 1);
    group_norm_silu(act, w, OFF_BUFC, OFF_BUFB, C0, H0, W0, OFF_OUT_G, OFF_OUT_B);
    conv3x3(act, w, OFF_BUFB, OFF_EPS, C0, C0, H0, W0, OFF_OUT_W, OFF_OUT_CB, 0);
}

static void ddim_step(double *act, double ab_t, double ab_prev) {
    double sq_at = sqrt(ab_t);
    double sq_1mat = sqrt(1.0 - ab_t);
    double sq_ap = sqrt(ab_prev);
    double sq_1map = sqrt(1.0 - ab_prev);
    double inv_sq_at = 1.0 / sq_at;
    int n = C0 * H0 * W0;
    for (int i = 0; i < n; i++) {
        double xt = act[OFF_XT + i];
        double eps = act[OFF_EPS + i];
        double x0 = clamp_d((xt - sq_1mat * eps) * inv_sq_at, -3.0, 3.0);
        act[OFF_X0P + i] = x0;
        act[OFF_XT + i] = sq_ap * x0 + sq_1map * eps;
    }
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9' || acc > 100000) {
            return def_val;
        }
        acc = acc * 10 + (s[i] - '0');
    }
    return (acc > 0 && acc <= 1000000) ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int steps = STEPS_PER_SCALE * scale;
    static double act[ACT_TOTAL];
    static double w[W_TOTAL];
    static double ab[T_MAX + 1];
    memset(act, 0, sizeof(act));
    init_weights(w);
    init_alphas_bar(ab);
    (void)fill_range(act, OFF_XT, C0 * H0 * W0, 99173LL, 1.0, 0.0);

    int dt = T_MAX / steps;
    double sum_eps_l2 = 0.0;
    double sum_x0_l2 = 0.0;
    int resblocks = 0;
    for (int s = 0; s < steps; s++) {
        int t = T_MAX - s * dt;
        int t_prev = t - dt;
        if (t_prev < 0) {
            t_prev = 0;
        }
        unet_forward(act, w, t);
        ddim_step(act, ab[t], ab[t_prev]);
        sum_eps_l2 = sum_eps_l2 + l2_norm(act, OFF_EPS, C0 * H0 * W0);
        sum_x0_l2 = sum_x0_l2 + l2_norm(act, OFF_X0P, C0 * H0 * W0);
        resblocks = resblocks + 3;
    }

    int n = C0 * H0 * W0;
    double xt_l2 = l2_norm(act, OFF_XT, n);
    double xt_sum = 0.0;
    double xt_max = 0.0;
    for (int i = 0; i < n; i++) {
        double v = act[OFF_XT + i];
        xt_sum = xt_sum + v;
        double av = fabs_d(v);
        if (av > xt_max) {
            xt_max = av;
        }
    }
    double xt_mean = xt_sum / (double)n;
    uint64_t h = FNV64_OFFSET;
    h = fnv64_range(h, act, OFF_XT, n);
    h = fnv64_range(h, act, OFF_EPS, n);
    h = fnv64_range(h, act, OFF_X0P, n);

    printf("ml_diffusion_unet_step scale=%d steps=%d resblocks=%d C0=%d C1=%d H=%d W=%d G=%d\n",
           scale, steps, resblocks, C0, C1, H0, W0, GROUPS);
    printf("ddim eps_l2_e6=%lld x0_l2_e6=%lld xt_l2_e6=%lld xt_mean_e6=%lld xt_max_e6=%lld fnv64=%016llx\n",
           (long long)round_i64(sum_eps_l2 * 1.0e6),
           (long long)round_i64(sum_x0_l2 * 1.0e6),
           (long long)round_i64(xt_l2 * 1.0e6),
           (long long)round_i64(xt_mean * 1.0e6),
           (long long)round_i64(xt_max * 1.0e6),
           (unsigned long long)h);
    return 0;
}
