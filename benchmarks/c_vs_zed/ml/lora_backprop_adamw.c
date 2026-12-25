/* LoRA Low-Rank Adapter Fine-Tuning (Forward + Backward + AdamW) on a 2-Layer MLP.
 * Reference C99 implementation using pure IEEE-754 f64 arithmetic and hardware sqrtsd
 * (via <math.h> sqrt) for bit-exact parity with Pure-Zed (`lora_backprop_adamw.zed`).
 *
 * Workload:
 *   Architecture : 128 -> 192 (LeakyReLU 0.0625) -> 32 (Linear), frozen base weights
 *   LoRA Adapters: Rank 16 on Layer 1 (A1: 16x128, B1: 192x16) and Layer 2 (A2: 16x192, B2: 32x16)
 *   Trainable    : 8,704 f64 parameters (scale = alpha / r = 2.0)
 *   Loss         : Smooth Huber loss (delta = 1.0) against deterministic regression targets
 *   Optimizer    : Decoupled AdamW (lr=0.005, beta1=0.9, beta2=0.999, eps=1e-8, wd=0.01)
 *   Schedule     : 128 deterministic mini-batch steps (batch=32 over 128 samples)
 *
 * Compile:
 *   gcc -O3 -Wall -Wextra -Werror benchmarks/c_vs_zed/ml/lora_backprop_adamw.c \
 *       -o /tmp/lora_backprop_adamw_c -lm
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define D_IN 128
#define D_HID 192
#define D_OUT 32
#define LORA_R 16
#define BATCH 32
#define N_SAMPLES 128
#define N_BATCHES 4
#define N_STEPS 128

#define OFF_A1 0
#define OFF_B1 2048
#define OFF_A2 5120
#define OFF_B2 8192
#define N_LORA 8704

#define LORA_SCALE 2.0
#define LEAKY_ALPHA 0.0625
#define LR 0.005
#define WD 0.01
#define ADAM_B1 0.9
#define ADAM_1M_B1 0.1
#define ADAM_B2 0.999
#define ADAM_1M_B2 0.001
#define ADAM_EPS 1.0e-8

static int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) % 2147483647LL;
}

static int64_t r9(double x) {
    double s = x * 1.0e9;
    double adj = (s >= 0.0) ? (s + 0.5) : (s - 0.5);
    return (int64_t)adj;
}

typedef struct {
    uint32_t hi;
    uint32_t lo;
} U64;

static U64 fnv64_init(void) {
    U64 h;
    h.hi = 0xcbf29ce4u;
    h.lo = 0x84222325u;
    return h;
}

static U64 fnv64_byte(U64 h, uint32_t b) {
    uint64_t lo = (uint64_t)(h.lo ^ (b & 0xffu));
    uint64_t hi = (uint64_t)h.hi;
    uint64_t lo_prod = lo * 435ULL;
    uint64_t carry = lo_prod >> 32;
    uint64_t hi_prod = hi * 435ULL + lo * 256ULL + carry;
    U64 out;
    out.hi = (uint32_t)(hi_prod & 0xffffffffULL);
    out.lo = (uint32_t)(lo_prod & 0xffffffffULL);
    return out;
}

static U64 fnv64_u32(U64 h, uint32_t v) {
    h = fnv64_byte(h, v & 0xffu);
    h = fnv64_byte(h, (v >> 8) & 0xffu);
    h = fnv64_byte(h, (v >> 16) & 0xffu);
    h = fnv64_byte(h, (v >> 24) & 0xffu);
    return h;
}

static U64 f64_ieee_words(double x) {
    U64 out;
    if (x == 0.0) {
        out.hi = 0u;
        out.lo = 0u;
        return out;
    }
    uint32_t sign = (x < 0.0) ? 1u : 0u;
    double ax = (x < 0.0) ? (0.0 - x) : x;
    double m = ax;
    int e = 1023;
    while (m >= 2.0 && e < 2046) {
        m = m * 0.5;
        e = e + 1;
    }
    while (m < 1.0 && e > 0) {
        m = m * 2.0;
        e = e - 1;
    }
    double frac = (e > 0) ? (m - 1.0) : (m * 0.5);
    double t = frac * 1048576.0;
    uint32_t m_hi = (uint32_t)(int64_t)t;
    uint32_t m_lo = (uint32_t)(int64_t)((t - (double)m_hi) * 4294967296.0);
    out.hi = (sign << 31) + ((uint32_t)e << 20) + m_hi;
    out.lo = m_lo;
    return out;
}

static U64 fnv64_f64(U64 h, double x) {
    U64 w = f64_ieee_words(x);
    h = fnv64_u32(h, w.lo);
    return fnv64_u32(h, w.hi);
}

static U64 fnv64_arr(U64 h, const double *a, int len) {
    for (int i = 0; i < len; ++i) {
        h = fnv64_f64(h, a[i]);
    }
    return h;
}

static void fnv64_hex(U64 h, char out[17]) {
    static const char HEX[] = "0123456789abcdef";
    for (int i = 0; i < 16; ++i) {
        uint32_t w = (i < 8) ? h.hi : h.lo;
        int sh = (7 - (i % 8)) * 4;
        out[i] = HEX[(w >> sh) & 15u];
    }
    out[16] = '\0';
}

static int64_t fill_lcg_scaled(double *dst, int len, int64_t seed, double scale) {
    for (int i = 0; i < len; ++i) {
        seed = lcg_next(seed);
        dst[i] = (double)((seed % 2001LL) - 1000LL) * scale;
    }
    return seed;
}

static void init_dataset(double *xs, double *ys) {
    int64_t seed = 135792468LL;
    for (int s = 0; s < N_SAMPLES; ++s) {
        int cls = s % D_OUT;
        double sign = ((s / D_OUT) % 2 == 0) ? 1.0 : -1.0;
        for (int i = 0; i < D_IN; ++i) {
            seed = lcg_next(seed);
            double noise = (double)((seed % 1001LL) - 500LL) * 0.0012;
            int grp = i / 4;
            int lane = i % 4;
            double sig = 0.0;
            if (grp == cls) {
                sig = sign * (0.90 - 0.12 * (double)lane);
            } else if (grp == ((cls + 5) % D_OUT)) {
                sig = ((lane % 2 == 0) ? 0.45 : -0.45) * sign;
            }
            xs[s * D_IN + i] = sig + noise;
        }
        for (int o = 0; o < D_OUT; ++o) {
            double tgt = (o == cls) ? (0.85 * sign) : ((o == ((cls + 1) % D_OUT)) ? -0.35 : 0.0);
            ys[s * D_OUT + o] = tgt;
        }
    }
}

static void init_lora(double *lora) {
    int64_t seed = 246813579LL;
    for (int i = 0; i < N_LORA; ++i) {
        lora[i] = 0.0;
    }
    seed = fill_lcg_scaled(lora + OFF_A1, LORA_R * D_IN, seed, 0.00020);
    (void)fill_lcg_scaled(lora + OFF_A2, LORA_R * D_HID, seed, 0.00018);
}

static void lora_layer_fwd(
    const double *x,
    const double *w,
    const double *b,
    const double *a_mat,
    const double *b_mat,
    double *u_buf,
    double *z_buf,
    double *h_buf,
    int in_d,
    int out_d,
    int apply_lrelu
) {
    for (int n = 0; n < BATCH; ++n) {
        int xr = n * in_d;
        int ur = n * LORA_R;
        for (int r = 0; r < LORA_R; ++r) {
            int ar = r * in_d;
            double acc = 0.0;
            for (int i = 0; i < in_d; i += 4) {
                acc = acc + x[xr + i] * a_mat[ar + i];
                acc = acc + x[xr + i + 1] * a_mat[ar + i + 1];
                acc = acc + x[xr + i + 2] * a_mat[ar + i + 2];
                acc = acc + x[xr + i + 3] * a_mat[ar + i + 3];
            }
            u_buf[ur + r] = acc;
        }
        int zr = n * out_d;
        for (int o = 0; o < out_d; ++o) {
            int wr = o * in_d;
            double base_acc = b[o];
            for (int i = 0; i < in_d; i += 4) {
                base_acc = base_acc + x[xr + i] * w[wr + i];
                base_acc = base_acc + x[xr + i + 1] * w[wr + i + 1];
                base_acc = base_acc + x[xr + i + 2] * w[wr + i + 2];
                base_acc = base_acc + x[xr + i + 3] * w[wr + i + 3];
            }
            int br = o * LORA_R;
            double lora_acc = 0.0;
            for (int r = 0; r < LORA_R; r += 4) {
                lora_acc = lora_acc + u_buf[ur + r] * b_mat[br + r];
                lora_acc = lora_acc + u_buf[ur + r + 1] * b_mat[br + r + 1];
                lora_acc = lora_acc + u_buf[ur + r + 2] * b_mat[br + r + 2];
                lora_acc = lora_acc + u_buf[ur + r + 3] * b_mat[br + r + 3];
            }
            double zv = base_acc + LORA_SCALE * lora_acc;
            z_buf[zr + o] = zv;
            if (apply_lrelu) {
                h_buf[zr + o] = (zv > 0.0) ? zv : (zv * LEAKY_ALPHA);
            }
        }
    }
}

static double huber_loss_grad(const double *pred, const double *tgt, double *dz) {
    int total = BATCH * D_OUT;
    double inv = 1.0 / (double)total;
    double lsum = 0.0;
    for (int i = 0; i < total; ++i) {
        double r = pred[i] - tgt[i];
        double ar = (r < 0.0) ? (0.0 - r) : r;
        if (ar <= 1.0) {
            lsum = lsum + 0.5 * r * r;
            dz[i] = r * inv;
        } else {
            lsum = lsum + (ar - 0.5);
            dz[i] = (r > 0.0) ? inv : (0.0 - inv);
        }
    }
    return lsum * inv;
}

static void lora_layer_bwd_params(
    const double *dz,
    const double *u_buf,
    const double *x_in,
    const double *b_mat,
    double *du_buf,
    double *da_out,
    double *db_out,
    int in_d,
    int out_d
) {
    for (int o = 0; o < out_d; ++o) {
        int br = o * LORA_R;
        for (int r = 0; r < LORA_R; ++r) {
            double acc = 0.0;
            for (int n = 0; n < BATCH; ++n) {
                acc = acc + dz[n * out_d + o] * u_buf[n * LORA_R + r];
            }
            db_out[br + r] = LORA_SCALE * acc;
        }
    }
    for (int n = 0; n < BATCH; ++n) {
        int zr = n * out_d;
        int ur = n * LORA_R;
        for (int r = 0; r < LORA_R; ++r) {
            double acc = 0.0;
            for (int o = 0; o < out_d; o += 4) {
                acc = acc + dz[zr + o] * b_mat[o * LORA_R + r];
                acc = acc + dz[zr + o + 1] * b_mat[(o + 1) * LORA_R + r];
                acc = acc + dz[zr + o + 2] * b_mat[(o + 2) * LORA_R + r];
                acc = acc + dz[zr + o + 3] * b_mat[(o + 3) * LORA_R + r];
            }
            du_buf[ur + r] = LORA_SCALE * acc;
        }
    }
    for (int r = 0; r < LORA_R; ++r) {
        int ar = r * in_d;
        for (int i = 0; i < in_d; ++i) {
            double acc = 0.0;
            for (int n = 0; n < BATCH; ++n) {
                acc = acc + du_buf[n * LORA_R + r] * x_in[n * in_d + i];
            }
            da_out[ar + i] = acc;
        }
    }
}

static void bwd_hidden_lrelu(
    const double *dz2,
    const double *w2,
    const double *du2,
    const double *a2,
    const double *z1,
    double *dz1
) {
    for (int n = 0; n < BATCH; ++n) {
        int zr2 = n * D_OUT;
        int ur2 = n * LORA_R;
        int hr1 = n * D_HID;
        for (int h = 0; h < D_HID; ++h) {
            double acc = 0.0;
            for (int o = 0; o < D_OUT; o += 4) {
                acc = acc + dz2[zr2 + o] * w2[o * D_HID + h];
                acc = acc + dz2[zr2 + o + 1] * w2[(o + 1) * D_HID + h];
                acc = acc + dz2[zr2 + o + 2] * w2[(o + 2) * D_HID + h];
                acc = acc + dz2[zr2 + o + 3] * w2[(o + 3) * D_HID + h];
            }
            for (int r = 0; r < LORA_R; r += 4) {
                acc = acc + du2[ur2 + r] * a2[r * D_HID + h];
                acc = acc + du2[ur2 + r + 1] * a2[(r + 1) * D_HID + h];
                acc = acc + du2[ur2 + r + 2] * a2[(r + 2) * D_HID + h];
                acc = acc + du2[ur2 + r + 3] * a2[(r + 3) * D_HID + h];
            }
            double zv = z1[hr1 + h];
            dz1[hr1 + h] = (zv > 0.0) ? acc : (acc * LEAKY_ALPHA);
        }
    }
}

static void adamw_step(
    double *lora,
    const double *grad,
    double *m,
    double *v,
    double inv_bc1,
    double inv_bc2
) {
    double wd_keep = 1.0 - LR * WD;
    for (int i = 0; i < N_LORA; ++i) {
        double gv = grad[i];
        double mi = ADAM_B1 * m[i] + ADAM_1M_B1 * gv;
        double vi = ADAM_B2 * v[i] + ADAM_1M_B2 * (gv * gv);
        double step_v = LR * ((mi * inv_bc1) / (sqrt(vi * inv_bc2) + ADAM_EPS));
        m[i] = mi;
        v[i] = vi;
        lora[i] = lora[i] * wd_keep - step_v;
    }
}

int main(void) {
    double *xs = (double *)calloc((size_t)(N_SAMPLES * D_IN), sizeof(double));
    double *ys = (double *)calloc((size_t)(N_SAMPLES * D_OUT), sizeof(double));
    double *w1 = (double *)calloc((size_t)(D_HID * D_IN), sizeof(double));
    double *b1 = (double *)calloc((size_t)D_HID, sizeof(double));
    double *w2 = (double *)calloc((size_t)(D_OUT * D_HID), sizeof(double));
    double *b2 = (double *)calloc((size_t)D_OUT, sizeof(double));
    double *lora = (double *)calloc((size_t)N_LORA, sizeof(double));
    double *grad = (double *)calloc((size_t)N_LORA, sizeof(double));
    double *m = (double *)calloc((size_t)N_LORA, sizeof(double));
    double *v = (double *)calloc((size_t)N_LORA, sizeof(double));
    double *u1 = (double *)calloc((size_t)(BATCH * LORA_R), sizeof(double));
    double *z1 = (double *)calloc((size_t)(BATCH * D_HID), sizeof(double));
    double *h1 = (double *)calloc((size_t)(BATCH * D_HID), sizeof(double));
    double *u2 = (double *)calloc((size_t)(BATCH * LORA_R), sizeof(double));
    double *z2 = (double *)calloc((size_t)(BATCH * D_OUT), sizeof(double));
    double *dz2 = (double *)calloc((size_t)(BATCH * D_OUT), sizeof(double));
    double *du2 = (double *)calloc((size_t)(BATCH * LORA_R), sizeof(double));
    double *dz1 = (double *)calloc((size_t)(BATCH * D_HID), sizeof(double));
    double *du1 = (double *)calloc((size_t)(BATCH * LORA_R), sizeof(double));

    init_dataset(xs, ys);
    int64_t bseed = 987654321LL;
    bseed = fill_lcg_scaled(w1, D_HID * D_IN, bseed, 0.00012);
    bseed = fill_lcg_scaled(b1, D_HID, bseed, 0.00005);
    bseed = fill_lcg_scaled(w2, D_OUT * D_HID, bseed, 0.00010);
    (void)fill_lcg_scaled(b2, D_OUT, bseed, 0.00005);
    init_lora(lora);

    double b1p = 1.0;
    double b2p = 1.0;
    double init_loss = 0.0;
    double final_loss = 0.0;

    for (int step = 0; step < N_STEPS; ++step) {
        int bi = step % N_BATCHES;
        const double *xb = xs + bi * BATCH * D_IN;
        const double *yb = ys + bi * BATCH * D_OUT;

        lora_layer_fwd(
            xb, w1, b1, lora + OFF_A1, lora + OFF_B1, u1, z1, h1, D_IN, D_HID, 1
        );
        lora_layer_fwd(
            h1, w2, b2, lora + OFF_A2, lora + OFF_B2, u2, z2, z2, D_HID, D_OUT, 0
        );
        double loss = huber_loss_grad(z2, yb, dz2);
        if (step == 0) {
            init_loss = loss;
        }
        final_loss = loss;

        lora_layer_bwd_params(
            dz2, u2, h1, lora + OFF_B2, du2, grad + OFF_A2, grad + OFF_B2, D_HID, D_OUT
        );
        bwd_hidden_lrelu(dz2, w2, du2, lora + OFF_A2, z1, dz1);
        lora_layer_bwd_params(
            dz1, u1, xb, lora + OFF_B1, du1, grad + OFF_A1, grad + OFF_B1, D_IN, D_HID
        );

        b1p = b1p * ADAM_B1;
        b2p = b2p * ADAM_B2;
        adamw_step(lora, grad, m, v, 1.0 / (1.0 - b1p), 1.0 / (1.0 - b2p));
    }

    double l2sq = 0.0;
    for (int i = 0; i < N_LORA; ++i) {
        l2sq = l2sq + lora[i] * lora[i];
    }
    double lora_l2 = sqrt(l2sq);

    U64 hp = fnv64_arr(fnv64_init(), lora, N_LORA);
    U64 hm = fnv64_arr(fnv64_init(), m, N_LORA);
    U64 hv = fnv64_arr(fnv64_init(), v, N_LORA);
    U64 ha = fnv64_u32(fnv64_u32(fnv64_init(), hp.lo), hp.hi);
    ha = fnv64_u32(fnv64_u32(ha, hm.lo), hm.hi);
    ha = fnv64_u32(fnv64_u32(ha, hv.lo), hv.hi);
    ha = fnv64_f64(fnv64_f64(fnv64_f64(ha, init_loss), final_loss), lora_l2);

    char hp_hex[17];
    char ha_hex[17];
    fnv64_hex(hp, hp_hex);
    fnv64_hex(ha, ha_hex);

    printf(
        "lora_backprop_adamw steps=%d arch=%d-%d-%d rank=%d lora_params=%d "
        "init_loss_e9=%lld final_loss_e9=%lld lora_l2_e9=%lld "
        "param_fnv64=%s all_fnv64=%s\n",
        N_STEPS,
        D_IN,
        D_HID,
        D_OUT,
        LORA_R,
        N_LORA,
        (long long)r9(init_loss),
        (long long)r9(final_loss),
        (long long)r9(lora_l2),
        hp_hex,
        ha_hex
    );

    free(xs);
    free(ys);
    free(w1);
    free(b1);
    free(w2);
    free(b2);
    free(lora);
    free(grad);
    free(m);
    free(v);
    free(u1);
    free(z1);
    free(h1);
    free(u2);
    free(z2);
    free(dz2);
    free(du2);
    free(dz1);
    free(du1);
    return 0;
}
