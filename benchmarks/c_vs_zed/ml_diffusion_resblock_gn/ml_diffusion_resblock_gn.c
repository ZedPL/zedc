/*
 * 2D Diffusion U-Net ResBlock with GroupNorm, SiLU, Time-Embedding Projection (FiLM),
 * 3x3 Convolutions, and Residual Skip Connections Benchmark (C99).
 *
 * Executes a 3-block 2D Diffusion U-Net ResBlock cascade per denoising step
 * (16->32 with 1x1 skip, 32->32 identity skip, 32->16 with 1x1 skip at 24x24, G=4 groups)
 * conditioned on a sinusoidal timestep embedding + 2-layer SiLU MLP (32->64->32) projected
 * into per-channel FiLM scale & shift parameters.
 *
 * Bit-exact IEEE-754 parity with pure Zed (`ml_diffusion_resblock_gn.zed`) under
 * `gcc -O3 -ffp-contract=off -Wall -Wextra -lm`.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    IMG_H = 24,
    IMG_W = 24,
    IMG_HW = 576,
    N_GROUPS = 4,
    T_DIM = 32,
    T_HALF = 16,
    T_HID = 64,
    BASE_CH = 16,
    MAX_CH = 32,
    BASE_ELEMS = 9216,  /* 16 * 24 * 24 */
    MAX_ELEMS = 18432,  /* 32 * 24 * 24 */

    W_BLK0_OFF = 0,     /* 16->32 with skip: 16640 */
    W_BLK1_OFF = 16640, /* 32->32 identity:  20736 */
    W_BLK2_OFF = 37376, /* 32->16 with skip:  8624 */
    W_TMLP_OFF = 46000, /* 32->64->32 MLP:    4192 */
    W_TOTAL = 50192
};

static const double PI_VAL = 3.14159265358979323846;
static const double TWO_PI = 6.28318530717958647692;
static const double HALF_PI = 1.57079632679489661923;
static const double GN_EPS = 1.0e-5;
static const double LOG_10000 = 9.210340371976184;

static int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5);
}

static double fabs_d(double x) {
    return x < 0.0 ? 0.0 - x : x;
}

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

/* Deterministic pure-arithmetic exp(x) matching Zed bit-for-bit. */
static double fast_exp(double x) {
    if (x < -300.0) {
        return 0.0;
    }
    if (x > 300.0) {
        return 1.0e130;
    }
    int64_t k = round_i64(x * 1.4426950408889634);
    double r = x - (double)k * (2977044471.0 / 4294967296.0) - (double)k * 1.9082149292705877e-10;
    double p1 = 1.0 / 362880.0
        + r * (1.0 / 3628800.0 + r * (1.0 / 39916800.0 + r * (1.0 / 479001600.0)));
    double p2 = 1.0 / 120.0 + r * (1.0 / 720.0 + r * (1.0 / 5040.0 + r * (1.0 / 40320.0 + r * p1)));
    double p = 1.0 + r * (1.0 + r * (0.5 + r * (1.0 / 6.0 + r * (1.0 / 24.0 + r * p2))));
    int64_t e = k >= 0 ? k : -k;
    double base = k >= 0 ? 2.0 : 0.5;
    double sc = 1.0;
    while (e > 0) {
        if ((e & 1LL) != 0) {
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
    double v = x;
    while (v > PI_VAL) {
        v = v - TWO_PI;
    }
    while (v < 0.0 - PI_VAL) {
        v = v + TWO_PI;
    }
    double a = v > HALF_PI ? PI_VAL - v : (v < 0.0 - HALF_PI ? 0.0 - PI_VAL - v : v);
    double a2 = a * a;
    double t1 = 1.0 - a2 * (1.0 / 110.0);
    double t2 = 1.0 - a2 * (1.0 / 72.0) * t1;
    double t3 = 1.0 - a2 * (1.0 / 42.0) * t2;
    double t4 = 1.0 - a2 * (1.0 / 20.0) * t3;
    return a * (1.0 - a2 * (1.0 / 6.0) * t4);
}

static double fast_cos(double x) {
    return fast_sin(x + HALF_PI);
}

static double silu(double x) {
    return x / (1.0 + fast_exp(0.0 - x));
}

static int64_t fill_range(double *arr, int64_t off, int64_t count, int64_t seed, double amp, double bias) {
    int64_t s = seed;
    for (int64_t i = 0; i < count; i++) {
        s = lcg_next(s);
        double u = ((double)s / 1073741824.0) - 1.0;
        arr[off + i] = u * amp + bias;
    }
    return s;
}

static int64_t init_block_weights(double *w, int64_t off, int64_t cin, int64_t cout, int has_skip, int64_t seed) {
    int64_t s = seed;
    int64_t pos = off;
    /* gn1 gamma & beta */
    s = fill_range(w, pos, cin, s, 0.08, 1.0);
    pos += cin;
    s = fill_range(w, pos, cin, s, 0.04, 0.0);
    pos += cin;
    /* conv1 weights & bias */
    double sc1 = 0.35 / sqrt((double)(cin * 9));
    s = fill_range(w, pos, cout * cin * 9, s, sc1, 0.0);
    pos += cout * cin * 9;
    s = fill_range(w, pos, cout, s, 0.02, 0.0);
    pos += cout;
    /* temb projection weights & bias (T_DIM -> 2 * cout) */
    double sct = 0.25 / sqrt((double)T_DIM);
    s = fill_range(w, pos, 2 * cout * T_DIM, s, sct, 0.0);
    pos += 2 * cout * T_DIM;
    s = fill_range(w, pos, 2 * cout, s, 0.02, 0.0);
    pos += 2 * cout;
    /* gn2 gamma & beta */
    s = fill_range(w, pos, cout, s, 0.08, 1.0);
    pos += cout;
    s = fill_range(w, pos, cout, s, 0.04, 0.0);
    pos += cout;
    /* conv2 weights & bias */
    double sc2 = 0.35 / sqrt((double)(cout * 9));
    s = fill_range(w, pos, cout * cout * 9, s, sc2, 0.0);
    pos += cout * cout * 9;
    s = fill_range(w, pos, cout, s, 0.02, 0.0);
    pos += cout;
    /* optional 1x1 skip projection */
    if (has_skip) {
        double scs = 0.45 / sqrt((double)cin);
        s = fill_range(w, pos, cout * cin, s, scs, 0.0);
        pos += cout * cin;
        s = fill_range(w, pos, cout, s, 0.01, 0.0);
        pos += cout;
    }
    return s;
}

static void init_all_weights(double *w) {
    int64_t s = 1357924681LL;
    s = init_block_weights(w, W_BLK0_OFF, 16, 32, 1, s);
    s = init_block_weights(w, W_BLK1_OFF, 32, 32, 0, s);
    s = init_block_weights(w, W_BLK2_OFF, 32, 16, 1, s);
    /* Time-embedding MLP: 32 -> 64 -> 32 */
    int64_t pos = W_TMLP_OFF;
    double sc_m1 = 0.40 / sqrt((double)T_DIM);
    s = fill_range(w, pos, T_HID * T_DIM, s, sc_m1, 0.0);
    pos += T_HID * T_DIM;
    s = fill_range(w, pos, T_HID, s, 0.02, 0.0);
    pos += T_HID;
    double sc_m2 = 0.40 / sqrt((double)T_HID);
    s = fill_range(w, pos, T_DIM * T_HID, s, sc_m2, 0.0);
    pos += T_DIM * T_HID;
    (void)fill_range(w, pos, T_DIM, s, 0.02, 0.0);
}

static void compute_time_embedding(const double *w, int64_t timestep, double *t_hid, double *t_emb) {
    double sin_in[T_DIM];
    double t_f = (double)timestep;
    for (int64_t k = 0; k < T_HALF; k++) {
        double freq = fast_exp(0.0 - LOG_10000 * ((double)k / (double)T_HALF));
        double arg = t_f * freq;
        sin_in[k] = fast_sin(arg);
        sin_in[k + T_HALF] = fast_cos(arg);
    }
    int64_t w1_off = W_TMLP_OFF;
    int64_t b1_off = w1_off + T_HID * T_DIM;
    int64_t w2_off = b1_off + T_HID;
    int64_t b2_off = w2_off + T_DIM * T_HID;
    for (int64_t o = 0; o < T_HID; o++) {
        double acc = w[b1_off + o];
        int64_t row = w1_off + o * T_DIM;
        for (int64_t i = 0; i < T_DIM; i++) {
            acc = acc + w[row + i] * sin_in[i];
        }
        t_hid[o] = silu(acc);
    }
    for (int64_t o = 0; o < T_DIM; o++) {
        double acc = w[b2_off + o];
        int64_t row = w2_off + o * T_HID;
        for (int64_t i = 0; i < T_HID; i++) {
            acc = acc + w[row + i] * t_hid[i];
        }
        t_emb[o] = acc;
    }
}

static double group_norm_silu(
    const double *in_buf,
    double *out_buf,
    const double *w,
    int64_t gamma_off,
    int64_t beta_off,
    int64_t ch
) {
    int64_t cpg = ch / N_GROUPS;
    int64_t g_elems = cpg * IMG_HW;
    double inv_n = 1.0 / (double)g_elems;
    double rms_sum = 0.0;
    for (int64_t g = 0; g < N_GROUPS; g++) {
        int64_t c0 = g * cpg;
        double sum = 0.0;
        for (int64_t c = c0; c < c0 + cpg; c++) {
            int64_t base = c * IMG_HW;
            for (int64_t p = 0; p < IMG_HW; p++) {
                sum = sum + in_buf[base + p];
            }
        }
        double mean = sum * inv_n;
        double var_sum = 0.0;
        for (int64_t c = c0; c < c0 + cpg; c++) {
            int64_t base = c * IMG_HW;
            for (int64_t p = 0; p < IMG_HW; p++) {
                double d = in_buf[base + p] - mean;
                var_sum = var_sum + d * d;
            }
        }
        double var = var_sum * inv_n;
        double std_val = sqrt(var + GN_EPS);
        double inv_std = 1.0 / std_val;
        rms_sum = rms_sum + std_val;
        for (int64_t c = c0; c < c0 + cpg; c++) {
            double gm = w[gamma_off + c];
            double bt = w[beta_off + c];
            int64_t base = c * IMG_HW;
            for (int64_t p = 0; p < IMG_HW; p++) {
                double z = (in_buf[base + p] - mean) * inv_std * gm + bt;
                out_buf[base + p] = silu(z);
            }
        }
    }
    return rms_sum;
}

static double group_norm_film_silu(
    const double *in_buf,
    double *out_buf,
    const double *w,
    int64_t gamma_off,
    int64_t beta_off,
    const double *t_proj,
    int64_t ch
) {
    int64_t cpg = ch / N_GROUPS;
    int64_t g_elems = cpg * IMG_HW;
    double inv_n = 1.0 / (double)g_elems;
    double rms_sum = 0.0;
    for (int64_t g = 0; g < N_GROUPS; g++) {
        int64_t c0 = g * cpg;
        double sum = 0.0;
        for (int64_t c = c0; c < c0 + cpg; c++) {
            int64_t base = c * IMG_HW;
            for (int64_t p = 0; p < IMG_HW; p++) {
                sum = sum + in_buf[base + p];
            }
        }
        double mean = sum * inv_n;
        double var_sum = 0.0;
        for (int64_t c = c0; c < c0 + cpg; c++) {
            int64_t base = c * IMG_HW;
            for (int64_t p = 0; p < IMG_HW; p++) {
                double d = in_buf[base + p] - mean;
                var_sum = var_sum + d * d;
            }
        }
        double var = var_sum * inv_n;
        double std_val = sqrt(var + GN_EPS);
        double inv_std = 1.0 / std_val;
        rms_sum = rms_sum + std_val;
        for (int64_t c = c0; c < c0 + cpg; c++) {
            double gm = w[gamma_off + c];
            double bt = w[beta_off + c];
            double sc = 1.0 + t_proj[c];
            double sh = t_proj[ch + c];
            int64_t base = c * IMG_HW;
            for (int64_t p = 0; p < IMG_HW; p++) {
                double gn = (in_buf[base + p] - mean) * inv_std * gm + bt;
                out_buf[base + p] = silu(gn * sc + sh);
            }
        }
    }
    return rms_sum;
}

static void conv3x3_forward(
    const double *in_buf,
    double *out_buf,
    const double *w,
    int64_t w_off,
    int64_t b_off,
    int64_t cin,
    int64_t cout
) {
    for (int64_t oc = 0; oc < cout; oc++) {
        double bias = w[b_off + oc];
        int64_t oc_w_base = w_off + oc * cin * 9;
        int64_t oc_out_base = oc * IMG_HW;
        for (int64_t y = 0; y < IMG_H; y++) {
            int64_t iy0 = y > 0 ? y - 1 : 0;
            int64_t iy1 = y + 1 < IMG_H ? y + 1 : IMG_H - 1;
            int64_t row_out = oc_out_base + y * IMG_W;
            for (int64_t x = 0; x < IMG_W; x++) {
                int64_t ix0 = x > 0 ? x - 1 : 0;
                int64_t ix1 = x + 1 < IMG_W ? x + 1 : IMG_W - 1;
                double acc = bias;
                for (int64_t ic = 0; ic < cin; ic++) {
                    int64_t w_ic = oc_w_base + ic * 9;
                    int64_t in_ic = ic * IMG_HW;
                    for (int64_t iy = iy0; iy <= iy1; iy++) {
                        int64_t ky = iy - y + 1;
                        int64_t w_ky = w_ic + ky * 3;
                        int64_t in_row = in_ic + iy * IMG_W;
                        for (int64_t ix = ix0; ix <= ix1; ix++) {
                            int64_t kx = ix - x + 1;
                            acc = acc + in_buf[in_row + ix] * w[w_ky + kx];
                        }
                    }
                }
                out_buf[row_out + x] = acc;
            }
        }
    }
}

typedef struct {
    double gn_rms;
    double film_l2;
    double skip_l2;
} BlockStats;

static BlockStats resblock_forward(
    double *buf_x,
    double *buf_a,
    double *buf_b,
    const double *t_emb,
    double *t_proj,
    const double *w,
    int64_t w_off,
    int64_t cin,
    int64_t cout,
    int has_skip
) {
    int64_t gn1_g = w_off;
    int64_t gn1_b = gn1_g + cin;
    int64_t c1_w = gn1_b + cin;
    int64_t c1_b = c1_w + cout * cin * 9;
    int64_t tp_w = c1_b + cout;
    int64_t tp_b = tp_w + 2 * cout * T_DIM;
    int64_t gn2_g = tp_b + 2 * cout;
    int64_t gn2_b = gn2_g + cout;
    int64_t c2_w = gn2_b + cout;
    int64_t c2_b = c2_w + cout * cout * 9;
    int64_t sk_w = c2_b + cout;
    int64_t sk_b = sk_w + cout * cin;

    /* Stage 1: GroupNorm1 + SiLU (buf_x -> buf_a) */
    double gn1_rms = group_norm_silu(buf_x, buf_a, w, gn1_g, gn1_b, cin);

    /* Stage 2: 3x3 Conv1 (buf_a -> buf_b) */
    conv3x3_forward(buf_a, buf_b, w, c1_w, c1_b, cin, cout);

    /* Stage 3: Time-embedding projection SiLU(t_emb) -> FiLM scale & shift (2 * cout) */
    double t_act[T_DIM];
    for (int64_t i = 0; i < T_DIM; i++) {
        t_act[i] = silu(t_emb[i]);
    }
    double film_sq = 0.0;
    for (int64_t o = 0; o < 2 * cout; o++) {
        double acc = w[tp_b + o];
        int64_t row = tp_w + o * T_DIM;
        for (int64_t i = 0; i < T_DIM; i++) {
            acc = acc + w[row + i] * t_act[i];
        }
        t_proj[o] = acc;
        film_sq = film_sq + acc * acc;
    }

    /* Stage 4: GroupNorm2 + FiLM scale/shift + SiLU (buf_b -> buf_a) */
    double gn2_rms = group_norm_film_silu(buf_b, buf_a, w, gn2_g, gn2_b, t_proj, cout);

    /* Stage 5: 3x3 Conv2 (buf_a -> buf_b) */
    conv3x3_forward(buf_a, buf_b, w, c2_w, c2_b, cout, cout);

    /* Stage 6: Residual skip connection -> write final output into buf_x */
    double skip_sq = 0.0;
    if (has_skip) {
        /* Compute 1x1 projection from buf_x into buf_a, then add buf_b -> buf_x */
        for (int64_t oc = 0; oc < cout; oc++) {
            double bias = w[sk_b + oc];
            int64_t w_row = sk_w + oc * cin;
            int64_t out_base = oc * IMG_HW;
            for (int64_t p = 0; p < IMG_HW; p++) {
                double acc = bias;
                for (int64_t ic = 0; ic < cin; ic++) {
                    acc = acc + buf_x[ic * IMG_HW + p] * w[w_row + ic];
                }
                buf_a[out_base + p] = acc;
            }
        }
        for (int64_t i = 0; i < cout * IMG_HW; i++) {
            double sk = buf_a[i];
            skip_sq = skip_sq + sk * sk;
            buf_x[i] = buf_b[i] + sk;
        }
    } else {
        for (int64_t i = 0; i < cout * IMG_HW; i++) {
            double sk = buf_x[i];
            skip_sq = skip_sq + sk * sk;
            buf_x[i] = buf_b[i] + sk;
        }
    }

    BlockStats st;
    st.gn_rms = gn1_rms + gn2_rms;
    st.film_l2 = sqrt(film_sq);
    st.skip_l2 = sqrt(skip_sq);
    return st;
}

static double l2_norm(const double *a, int64_t n) {
    double s = 0.0;
    for (int64_t i = 0; i < n; i++) {
        s = s + a[i] * a[i];
    }
    return sqrt(s);
}

static uint64_t fnv64_step(uint64_t h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h ^= (uv >> (k * 8)) & 0xFFULL;
        h *= 1099511628211ULL;
    }
    return h;
}

static uint64_t fnv64_f64_array(uint64_t h, const double *a, int64_t n) {
    for (int64_t i = 0; i < n; i++) {
        h = fnv64_step(h, round_i64(a[i] * 1.0e6));
    }
    return h;
}

static int parse_scale(int argc, char **argv) {
    int scale = 1;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            int v = atoi(argv[i + 1]);
            if (v > 0) {
                scale = v;
            }
            i++;
        } else if (i == 1) {
            int v = atoi(argv[i]);
            if (v > 0) {
                scale = v;
            }
        }
    }
    return scale;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    int64_t steps = (int64_t)(2 * scale);

    double *weights = (double *)calloc(W_TOTAL, sizeof(double));
    double *buf_x = (double *)calloc(MAX_ELEMS, sizeof(double));
    double *buf_a = (double *)calloc(MAX_ELEMS, sizeof(double));
    double *buf_b = (double *)calloc(MAX_ELEMS, sizeof(double));
    double *t_hid = (double *)calloc(T_HID, sizeof(double));
    double *t_emb = (double *)calloc(T_DIM, sizeof(double));
    double *t_proj = (double *)calloc(2 * MAX_CH, sizeof(double));
    if (!weights || !buf_x || !buf_a || !buf_b || !t_hid || !t_emb || !t_proj) {
        free(weights);
        free(buf_x);
        free(buf_a);
        free(buf_b);
        free(t_hid);
        free(t_emb);
        free(t_proj);
        return 1;
    }

    init_all_weights(weights);
    (void)fill_range(buf_x, 0, BASE_ELEMS, 987654321LL, 0.75, 0.0);

    double out_l2 = 0.0;
    double gn_rms = 0.0;
    double film_l2 = 0.0;
    double skip_l2 = 0.0;
    int64_t total_blocks = 0;

    for (int64_t s = 0; s < steps; s++) {
        int64_t timestep = 999 - s * 47;
        if (timestep < 1) {
            timestep = 1 + (s * 31) % 997;
        }
        compute_time_embedding(weights, timestep, t_hid, t_emb);

        BlockStats b0 = resblock_forward(buf_x, buf_a, buf_b, t_emb, t_proj, weights, W_BLK0_OFF, 16, 32, 1);
        BlockStats b1 = resblock_forward(buf_x, buf_a, buf_b, t_emb, t_proj, weights, W_BLK1_OFF, 32, 32, 0);
        BlockStats b2 = resblock_forward(buf_x, buf_a, buf_b, t_emb, t_proj, weights, W_BLK2_OFF, 32, 16, 1);

        out_l2 = out_l2 + l2_norm(buf_x, BASE_ELEMS);
        gn_rms = gn_rms + b0.gn_rms + b1.gn_rms + b2.gn_rms;
        film_l2 = film_l2 + b0.film_l2 + b1.film_l2 + b2.film_l2;
        skip_l2 = skip_l2 + b0.skip_l2 + b1.skip_l2 + b2.skip_l2;
        total_blocks += 3;
    }

    double sum = 0.0;
    double mx = 0.0;
    for (int64_t i = 0; i < BASE_ELEMS; i++) {
        double v = buf_x[i];
        double av = fabs_d(v);
        sum = sum + v;
        if (av > mx) {
            mx = av;
        }
    }

    uint64_t h_out = fnv64_f64_array(14695981039346656037ULL, buf_x, BASE_ELEMS);
    uint64_t h_hid = fnv64_f64_array(14695981039346656037ULL, buf_b, BASE_ELEMS);
    uint64_t h_temb = fnv64_f64_array(14695981039346656037ULL, t_emb, T_DIM);

    printf("ml_diffusion_resblock_gn scale=%d steps=%lld blocks=%lld H=%d W=%d G=%d t_dim=%d\n",
           scale, (long long)steps, (long long)total_blocks, IMG_H, IMG_W, N_GROUPS, T_DIM);
    printf("stats out_l2_e6=%lld out_mean_e6=%lld out_max_e6=%lld gn_rms_e6=%lld film_l2_e6=%lld skip_l2_e6=%lld\n",
           (long long)round_i64(out_l2 * 1.0e6),
           (long long)round_i64((sum / (double)BASE_ELEMS) * 1.0e6),
           (long long)round_i64(mx * 1.0e6),
           (long long)round_i64(gn_rms * 1.0e6),
           (long long)round_i64(film_l2 * 1.0e6),
           (long long)round_i64(skip_l2 * 1.0e6));
    printf("result out_fnv64=%016llx hidden_fnv64=%016llx temb_fnv64=%016llx\n",
           (unsigned long long)h_out,
           (unsigned long long)h_hid,
           (unsigned long long)h_temb);

    free(weights);
    free(buf_x);
    free(buf_a);
    free(buf_b);
    free(t_hid);
    free(t_emb);
    free(t_proj);
    return 0;
}
