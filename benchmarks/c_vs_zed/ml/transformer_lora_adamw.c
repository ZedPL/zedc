/* Multi-Head Self-Attention + LoRA Forward/Backward Pass & AdamW Optimizer Benchmark.
 * Reference C99 implementation using pure IEEE-754 f64 arithmetic, deterministic polynomial
 * exp/log, and hardware sqrtsd (via <math.h> sqrt) for 0-ULP bit-exact parity with Pure-Zed
 * (`transformer_lora_adamw.zed`).
 *
 * Architecture (Pre-LN Decoder-Only Transformer Block + Rank-8 LoRA on Q/K/V/O):
 *   SEQ=16, D_MODEL=64, N_HEAD=4 (D_HEAD=16), LORA_R=8 (alpha=16, scale=2.0),
 *   FFN_DIM=128 (SwiGLU), VOCAB=32, N_SEQS=8, trainable LoRA params=4,096.
 *   CLI scaling: argv[1] = scale (default 1 = 1x -> 8 steps; 8 = 8x -> 64 steps).
 *
 * Compile:
 *   gcc -O3 -ffp-contract=off -Wall -Wextra -Werror \
 *       benchmarks/c_vs_zed/ml/transformer_lora_adamw.c -o /tmp/transformer_lora_adamw_c -lm
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define SEQ 16
#define D_MODEL 64
#define N_HEAD 4
#define D_HEAD 16
#define LORA_R 8
#define FFN_DIM 128
#define VOCAB 32
#define N_SEQS 8
#define SEQ_STRIDE 17
#define BASE_STEPS 8

#define LORA_SCALE 2.0
#define INV_SQRT_HD 0.25
#define INV_D 0.015625
#define INV_SEQ 0.0625
#define LN_EPS 1.0e-5

#define LR 0.01
#define BETA1 0.9
#define BETA2 0.999
#define ADAM_EPS 1.0e-8
#define WD 0.01

/* Frozen base parameter offsets */
#define B_TOK_EMB 0
#define B_POS_EMB 2048
#define B_LN1_G 3072
#define B_LN1_B 3136
#define B_WQ 3200
#define B_WK 7296
#define B_WV 11392
#define B_WO 15488
#define B_LN2_G 19584
#define B_LN2_B 19648
#define B_WGATE 19712
#define B_WUP 27904
#define B_WDOWN 36096
#define B_LNF_G 44288
#define B_LNF_B 44352
#define B_WLM 44416
#define N_BASE 46464

/* Trainable LoRA parameter offsets (A: LORA_R x D_MODEL, B: D_MODEL x LORA_R) */
#define L_AQ 0
#define L_BQ 512
#define L_AK 1024
#define L_BK 1536
#define L_AV 2048
#define L_BV 2560
#define L_AO 3072
#define L_BO 3584
#define N_LORA 4096

/* Forward activation buffer offsets */
#define A_X 0
#define A_LN1 1024
#define A_HQ 2048
#define A_HK 2176
#define A_HV 2304
#define A_Q 2432
#define A_K 3456
#define A_V 4480
#define A_P 5504
#define A_CTX 6528
#define A_HO 7552
#define A_RES1 7680
#define A_XHAT2 8704
#define A_RSTD2 9728
#define A_LN2 9744
#define A_GATE 10768
#define A_UP 12816
#define A_SIG 14864
#define A_SWIGLU 16912
#define A_RES2 18960
#define A_XHATF 19984
#define A_RSTDF 21008
#define A_LNF 21024
#define A_LOGITS 22048
#define A_PROBS 22560
#define A_SCR 23072
#define N_ACT 23104

/* Backward gradient scratch buffer offsets */
#define G_DLOGITS 0
#define G_DLNF 512
#define G_DRES2 1536
#define G_DSWIGLU 2560
#define G_DGATE 4608
#define G_DUP 6656
#define G_DLN2 8704
#define G_DRES1 9728
#define G_DCTX 10752
#define G_DQ 11776
#define G_DK 12800
#define G_DV 13824
#define G_DH 14848
#define G_DP 14976
#define N_DA 14992

typedef struct {
    uint32_t hi;
    uint32_t lo;
} H64;

static int64_t round_i64(double x) {
    return (int64_t)((x >= 0.0) ? (x + 0.5) : (x - 0.5));
}

static uint32_t lcg_next(uint32_t s) {
    return ((uint32_t)(((uint64_t)(s & 0x7fffffffu) * 1103515245ull + 12345ull) & 0x7fffffffu));
}

static double exp_approx(double x) {
    if (x < -300.0) {
        return 0.0;
    }
    if (x > 300.0) {
        return 1.0e130;
    }
    int64_t k = round_i64(x * 1.4426950408889634);
    double r = x - (double)k * (2977044471.0 / 4294967296.0) - (double)k * 1.9082149292705877e-10;
    double r2 = r * r;
    double ev = 1.0 + r2 * (1.0 / 9.0 + r2 * (1.0 / 1008.0));
    double od = r * (0.5 + r2 * (1.0 / 72.0 + r2 * (1.0 / 30240.0)));
    int64_t e = (k >= 0) ? k : (0 - k);
    double b = (k >= 0) ? 2.0 : 0.5;
    double sc = 1.0;
    while (e > 0) {
        if ((e & 1) != 0) {
            sc = sc * b;
        }
        e >>= 1;
        b = b * b;
    }
    return (ev + od) / (ev - od) * sc;
}

static double log_approx(double x) {
    if (x <= 0.0) {
        return -1.0e30;
    }
    double m = x;
    int64_t e = 0;
    while (m >= 1.4142135623730951 || m < 0.7071067811865476) {
        if (m >= 1.4142135623730951) {
            m = m * 0.5;
            e = e + 1;
        } else {
            m = m * 2.0;
            e = e - 1;
        }
    }
    double u = (m - 1.0) / (m + 1.0);
    double u2 = u * u;
    double p1 = 1.0 / 11.0 + u2 * (1.0 / 13.0 + u2 * (1.0 / 15.0 + u2 * (1.0 / 17.0)));
    double p = 1.0 / 3.0 + u2 * (1.0 / 5.0 + u2 * (1.0 / 7.0 + u2 * (1.0 / 9.0 + u2 * p1)));
    return 2.0 * u * (1.0 + u2 * p) + (double)e * (2977044471.0 / 4294967296.0)
        + (double)e * 1.9082149292705877e-10;
}

static H64 fnv_init(void) {
    H64 h = { 0xcbf29ce4u, 0x84222325u };
    return h;
}

static H64 fnv_u32(H64 h, uint32_t v) {
    for (int k = 0; k < 4; ++k) {
        uint64_t xlo = (uint64_t)(h.lo ^ ((v >> (k * 8)) & 255u));
        uint64_t plo = xlo * 435ull;
        uint64_t nhi = ((uint64_t)h.hi * 435ull + (xlo & 16777215ull) * 256ull + (plo >> 32))
            & 4294967295ull;
        h.hi = (uint32_t)nhi;
        h.lo = (uint32_t)(plo & 4294967295ull);
    }
    return h;
}

static H64 fnv_f64(H64 h, double x) {
    uint32_t whi = 0u;
    uint32_t wlo = 0u;
    if (x != 0.0) {
        double m = (x < 0.0) ? (0.0 - x) : x;
        int e = 1023;
        while ((m >= 2.0 && e < 2046) || (m > 0.0 && m < 1.0 && e > 0)) {
            if (m >= 2.0) {
                m = m * 0.5;
                e = e + 1;
            } else {
                m = m * 2.0;
                e = e - 1;
            }
        }
        double t = ((e > 0) ? (m - 1.0) : (m * 0.5)) * 1048576.0;
        uint32_t mhi = ((uint32_t)(int64_t)t) & 1048575u;
        uint32_t sb = (x < 0.0) ? 2147483648u : 0u;
        whi = sb + (uint32_t)e * 1048576u + mhi;
        wlo = ((uint32_t)(int64_t)((t - (double)mhi) * 4294967296.0)) & 4294967295u;
    }
    return fnv_u32(fnv_u32(h, wlo), whi);
}

static void init_base(double *base) {
    uint32_t s = 135792468u;
    for (int i = 0; i < N_BASE; ++i) {
        s = lcg_next(s);
        double u = (double)(s & 65535u) / 32768.0 - 1.0;
        if ((i >= B_LN1_G && i < B_LN1_B) || (i >= B_LN2_G && i < B_LN2_B)
            || (i >= B_LNF_G && i < B_LNF_B)) {
            base[i] = 1.0 + u * 0.05;
        } else if ((i >= B_LN1_B && i < B_WQ) || (i >= B_LN2_B && i < B_WGATE)
            || (i >= B_LNF_B && i < B_WLM)) {
            base[i] = u * 0.02;
        } else {
            base[i] = u * 0.125;
        }
    }
}

static void init_lora(double *lora) {
    uint32_t s = 987654321u;
    for (int i = 0; i < N_LORA; ++i) {
        s = lcg_next(s);
        int block_pos = i & 1023;
        if (block_pos < 512) {
            double u = (double)(s & 65535u) / 32768.0 - 1.0;
            lora[i] = u * 0.12;
        } else {
            lora[i] = 0.0;
        }
    }
}

static void init_dataset(int *seqs) {
    uint32_t s = 4242421u;
    for (int b = 0; b < N_SEQS; ++b) {
        for (int t = 0; t < SEQ_STRIDE; ++t) {
            s = lcg_next(s);
            int pat = (b * 5 + t * 3 + (int)((s >> 16) & 3u)) & (VOCAB - 1);
            seqs[b * SEQ_STRIDE + t] = pat;
        }
    }
}

static void layernorm_fwd(
    double *act, const double *base, int x_off, int g_off, int b_off,
    int out_off, int xhat_off, int rstd_off, int save_cache
) {
    for (int t = 0; t < SEQ; ++t) {
        int ro = t * D_MODEL;
        double sum = 0.0;
        for (int d = 0; d < D_MODEL; ++d) {
            sum = sum + act[x_off + ro + d];
        }
        double mean = sum * INV_D;
        double vs = 0.0;
        for (int d = 0; d < D_MODEL; ++d) {
            double diff = act[x_off + ro + d] - mean;
            vs = vs + diff * diff;
        }
        double rstd = 1.0 / sqrt(vs * INV_D + LN_EPS);
        if (save_cache) {
            act[rstd_off + t] = rstd;
        }
        for (int d = 0; d < D_MODEL; ++d) {
            double xh = (act[x_off + ro + d] - mean) * rstd;
            if (save_cache) {
                act[xhat_off + ro + d] = xh;
            }
            act[out_off + ro + d] = xh * base[g_off + d] + base[b_off + d];
        }
    }
}

static void layernorm_bwd(
    double *da, const double *act, const double *base, int dy_off,
    int xhat_off, int rstd_off, int g_off, int dx_off, int accum
) {
    for (int t = 0; t < SEQ; ++t) {
        int ro = t * D_MODEL;
        double rstd = act[rstd_off + t];
        double s1 = 0.0;
        double s2 = 0.0;
        for (int d = 0; d < D_MODEL; ++d) {
            double dyg = da[dy_off + ro + d] * base[g_off + d];
            s1 = s1 + dyg;
            s2 = s2 + dyg * act[xhat_off + ro + d];
        }
        for (int d = 0; d < D_MODEL; ++d) {
            double dyg = da[dy_off + ro + d] * base[g_off + d];
            double xh = act[xhat_off + ro + d];
            double dx = rstd * (dyg - (s1 + xh * s2) * INV_D);
            da[dx_off + ro + d] = accum ? (da[dx_off + ro + d] + dx) : dx;
        }
    }
}

static void lora_proj_fwd(
    double *act, const double *base, const double *lora,
    int x_off, int w_off, int a_off, int b_off, int h_off, int out_off
) {
    for (int t = 0; t < SEQ; ++t) {
        int xr = x_off + t * D_MODEL;
        int hr = h_off + t * LORA_R;
        for (int r = 0; r < LORA_R; ++r) {
            int ar = a_off + r * D_MODEL;
            double acc = 0.0;
            for (int d = 0; d < D_MODEL; ++d) {
                acc = acc + act[xr + d] * lora[ar + d];
            }
            act[hr + r] = acc;
        }
        int orow = out_off + t * D_MODEL;
        for (int o = 0; o < D_MODEL; ++o) {
            int wr = w_off + o * D_MODEL;
            double base_v = 0.0;
            for (int d = 0; d < D_MODEL; ++d) {
                base_v = base_v + act[xr + d] * base[wr + d];
            }
            int br = b_off + o * LORA_R;
            double lora_v = 0.0;
            for (int r = 0; r < LORA_R; ++r) {
                lora_v = lora_v + act[hr + r] * lora[br + r];
            }
            act[orow + o] = base_v + LORA_SCALE * lora_v;
        }
    }
}

static void lora_proj_bwd(
    double *da, double *grad, const double *act, const double *base, const double *lora,
    int dy_off, int x_off, int h_off, int w_off, int a_off, int b_off,
    int dx_off, int need_dx
) {
    for (int o = 0; o < D_MODEL; ++o) {
        int br = b_off + o * LORA_R;
        for (int r = 0; r < LORA_R; ++r) {
            double acc = 0.0;
            for (int t = 0; t < SEQ; ++t) {
                acc = acc + da[dy_off + t * D_MODEL + o] * act[h_off + t * LORA_R + r];
            }
            grad[br + r] = LORA_SCALE * acc;
        }
    }
    for (int t = 0; t < SEQ; ++t) {
        int dyr = dy_off + t * D_MODEL;
        int dhr = G_DH + t * LORA_R;
        for (int r = 0; r < LORA_R; ++r) {
            double acc = 0.0;
            for (int o = 0; o < D_MODEL; ++o) {
                acc = acc + da[dyr + o] * lora[b_off + o * LORA_R + r];
            }
            da[dhr + r] = LORA_SCALE * acc;
        }
    }
    for (int r = 0; r < LORA_R; ++r) {
        int ar = a_off + r * D_MODEL;
        for (int d = 0; d < D_MODEL; ++d) {
            double acc = 0.0;
            for (int t = 0; t < SEQ; ++t) {
                acc = acc + da[G_DH + t * LORA_R + r] * act[x_off + t * D_MODEL + d];
            }
            grad[ar + d] = acc;
        }
    }
    if (need_dx) {
        for (int t = 0; t < SEQ; ++t) {
            int dyr = dy_off + t * D_MODEL;
            int dhr = G_DH + t * LORA_R;
            int dxr = dx_off + t * D_MODEL;
            for (int d = 0; d < D_MODEL; ++d) {
                double acc = 0.0;
                for (int o = 0; o < D_MODEL; ++o) {
                    acc = acc + da[dyr + o] * base[w_off + o * D_MODEL + d];
                }
                for (int r = 0; r < LORA_R; ++r) {
                    acc = acc + da[dhr + r] * lora[a_off + r * D_MODEL + d];
                }
                da[dxr + d] = acc;
            }
        }
    }
}

static void causal_mha_fwd(double *act) {
    for (int h = 0; h < N_HEAD; ++h) {
        int hb = h * D_HEAD;
        for (int t = 0; t < SEQ; ++t) {
            int qo = A_Q + t * D_MODEL + hb;
            double mx = -1.0e30;
            for (int s = 0; s <= t; ++s) {
                int ko = A_K + s * D_MODEL + hb;
                double dot = 0.0;
                for (int j = 0; j < D_HEAD; ++j) {
                    dot = dot + act[qo + j] * act[ko + j];
                }
                double sc = dot * INV_SQRT_HD;
                act[A_SCR + s] = sc;
                if (sc > mx) {
                    mx = sc;
                }
            }
            double esum = 0.0;
            int poff = A_P + (h * SEQ + t) * SEQ;
            for (int s = 0; s <= t; ++s) {
                double ev = exp_approx(act[A_SCR + s] - mx);
                act[poff + s] = ev;
                esum = esum + ev;
            }
            double inv_e = 1.0 / esum;
            for (int s = 0; s <= t; ++s) {
                act[poff + s] = act[poff + s] * inv_e;
            }
            int co = A_CTX + t * D_MODEL + hb;
            for (int j = 0; j < D_HEAD; ++j) {
                double acc = 0.0;
                for (int s = 0; s <= t; ++s) {
                    acc = acc + act[poff + s] * act[A_V + s * D_MODEL + hb + j];
                }
                act[co + j] = acc;
            }
        }
    }
}

static void causal_mha_bwd(double *da, const double *act) {
    for (int i = 0; i < SEQ * D_MODEL; ++i) {
        da[G_DQ + i] = 0.0;
        da[G_DK + i] = 0.0;
        da[G_DV + i] = 0.0;
    }
    for (int h = 0; h < N_HEAD; ++h) {
        int hb = h * D_HEAD;
        for (int t = 0; t < SEQ; ++t) {
            int poff = A_P + (h * SEQ + t) * SEQ;
            int dco = G_DCTX + t * D_MODEL + hb;
            double dot_p_dp = 0.0;
            for (int s = 0; s <= t; ++s) {
                int vo = A_V + s * D_MODEL + hb;
                int dvo = G_DV + s * D_MODEL + hb;
                double p = act[poff + s];
                double dp = 0.0;
                for (int j = 0; j < D_HEAD; ++j) {
                    double dcv = da[dco + j];
                    dp = dp + dcv * act[vo + j];
                    da[dvo + j] = da[dvo + j] + p * dcv;
                }
                da[G_DP + s] = dp;
                dot_p_dp = dot_p_dp + p * dp;
            }
            int qo = A_Q + t * D_MODEL + hb;
            int dqo = G_DQ + t * D_MODEL + hb;
            for (int s = 0; s <= t; ++s) {
                double ds = act[poff + s] * (da[G_DP + s] - dot_p_dp) * INV_SQRT_HD;
                int ko = A_K + s * D_MODEL + hb;
                int dko = G_DK + s * D_MODEL + hb;
                for (int j = 0; j < D_HEAD; ++j) {
                    da[dqo + j] = da[dqo + j] + ds * act[ko + j];
                    da[dko + j] = da[dko + j] + ds * act[qo + j];
                }
            }
        }
    }
}

static void ffn_swiglu_fwd(double *act, const double *base) {
    for (int t = 0; t < SEQ; ++t) {
        int xr = A_LN2 + t * D_MODEL;
        int fr = t * FFN_DIM;
        for (int f = 0; f < FFN_DIM; ++f) {
            int wr = f * D_MODEL;
            double g = 0.0;
            double u = 0.0;
            for (int d = 0; d < D_MODEL; ++d) {
                double xv = act[xr + d];
                g = g + xv * base[B_WGATE + wr + d];
                u = u + xv * base[B_WUP + wr + d];
            }
            double sig = 1.0 / (1.0 + exp_approx(0.0 - g));
            act[A_GATE + fr + f] = g;
            act[A_UP + fr + f] = u;
            act[A_SIG + fr + f] = sig;
            act[A_SWIGLU + fr + f] = (g * sig) * u;
        }
        int r1 = A_RES1 + t * D_MODEL;
        int r2 = A_RES2 + t * D_MODEL;
        for (int d = 0; d < D_MODEL; ++d) {
            int dr = B_WDOWN + d * FFN_DIM;
            double acc = 0.0;
            for (int f = 0; f < FFN_DIM; ++f) {
                acc = acc + act[A_SWIGLU + fr + f] * base[dr + f];
            }
            act[r2 + d] = act[r1 + d] + acc;
        }
    }
}

static void ffn_swiglu_bwd(double *da, const double *act, const double *base) {
    for (int t = 0; t < SEQ; ++t) {
        int dyo = G_DRES2 + t * D_MODEL;
        int fr = t * FFN_DIM;
        for (int f = 0; f < FFN_DIM; ++f) {
            double dsw = 0.0;
            for (int d = 0; d < D_MODEL; ++d) {
                dsw = dsw + da[dyo + d] * base[B_WDOWN + d * FFN_DIM + f];
            }
            double g = act[A_GATE + fr + f];
            double u = act[A_UP + fr + f];
            double sig = act[A_SIG + fr + f];
            double dsilu = sig * (1.0 + g * (1.0 - sig));
            da[G_DSWIGLU + fr + f] = dsw;
            da[G_DGATE + fr + f] = dsw * u * dsilu;
            da[G_DUP + fr + f] = dsw * (g * sig);
        }
        int dln = G_DLN2 + t * D_MODEL;
        for (int d = 0; d < D_MODEL; ++d) {
            double acc = 0.0;
            for (int f = 0; f < FFN_DIM; ++f) {
                int wr = f * D_MODEL + d;
                acc = acc + da[G_DGATE + fr + f] * base[B_WGATE + wr]
                    + da[G_DUP + fr + f] * base[B_WUP + wr];
            }
            da[dln + d] = acc;
        }
    }
}

static double forward_and_loss(
    double *act, double *da, const double *base, const double *lora,
    const int *seqs, int seq_off
) {
    for (int t = 0; t < SEQ; ++t) {
        int tok = seqs[seq_off + t];
        for (int d = 0; d < D_MODEL; ++d) {
            act[A_X + t * D_MODEL + d] = base[B_TOK_EMB + tok * D_MODEL + d]
                + base[B_POS_EMB + t * D_MODEL + d];
        }
    }
    layernorm_fwd(act, base, A_X, B_LN1_G, B_LN1_B, A_LN1, 0, 0, 0);
    lora_proj_fwd(act, base, lora, A_LN1, B_WQ, L_AQ, L_BQ, A_HQ, A_Q);
    lora_proj_fwd(act, base, lora, A_LN1, B_WK, L_AK, L_BK, A_HK, A_K);
    lora_proj_fwd(act, base, lora, A_LN1, B_WV, L_AV, L_BV, A_HV, A_V);
    causal_mha_fwd(act);
    lora_proj_fwd(act, base, lora, A_CTX, B_WO, L_AO, L_BO, A_HO, A_RES1);
    for (int i = 0; i < SEQ * D_MODEL; ++i) {
        act[A_RES1 + i] = act[A_X + i] + act[A_RES1 + i];
    }
    layernorm_fwd(act, base, A_RES1, B_LN2_G, B_LN2_B, A_LN2, A_XHAT2, A_RSTD2, 1);
    ffn_swiglu_fwd(act, base);
    layernorm_fwd(act, base, A_RES2, B_LNF_G, B_LNF_B, A_LNF, A_XHATF, A_RSTDF, 1);

    double loss_sum = 0.0;
    for (int t = 0; t < SEQ; ++t) {
        int xr = A_LNF + t * D_MODEL;
        int lr = A_LOGITS + t * VOCAB;
        int pr = A_PROBS + t * VOCAB;
        double mx = -1.0e30;
        for (int v = 0; v < VOCAB; ++v) {
            int wr = B_WLM + v * D_MODEL;
            double acc = 0.0;
            for (int d = 0; d < D_MODEL; ++d) {
                acc = acc + act[xr + d] * base[wr + d];
            }
            act[lr + v] = acc;
            if (acc > mx) {
                mx = acc;
            }
        }
        double esum = 0.0;
        for (int v = 0; v < VOCAB; ++v) {
            double ev = exp_approx(act[lr + v] - mx);
            act[pr + v] = ev;
            esum = esum + ev;
        }
        double inv_e = 1.0 / esum;
        int tgt = seqs[seq_off + t + 1];
        loss_sum = loss_sum + (mx + log_approx(esum) - act[lr + tgt]);
        for (int v = 0; v < VOCAB; ++v) {
            double pv = act[pr + v] * inv_e;
            act[pr + v] = pv;
            da[G_DLOGITS + t * VOCAB + v] = (pv - ((v == tgt) ? 1.0 : 0.0)) * INV_SEQ;
        }
    }
    return loss_sum * INV_SEQ;
}

static void backward_pass(
    double *da, double *grad, const double *act, const double *base, const double *lora
) {
    for (int t = 0; t < SEQ; ++t) {
        int dlr = G_DLOGITS + t * VOCAB;
        int dxf = G_DLNF + t * D_MODEL;
        for (int d = 0; d < D_MODEL; ++d) {
            double acc = 0.0;
            for (int v = 0; v < VOCAB; ++v) {
                acc = acc + da[dlr + v] * base[B_WLM + v * D_MODEL + d];
            }
            da[dxf + d] = acc;
        }
    }
    layernorm_bwd(da, act, base, G_DLNF, A_XHATF, A_RSTDF, B_LNF_G, G_DRES2, 0);
    for (int i = 0; i < SEQ * D_MODEL; ++i) {
        da[G_DRES1 + i] = da[G_DRES2 + i];
    }
    ffn_swiglu_bwd(da, act, base);
    layernorm_bwd(da, act, base, G_DLN2, A_XHAT2, A_RSTD2, B_LN2_G, G_DRES1, 1);
    lora_proj_bwd(da, grad, act, base, lora, G_DRES1, A_CTX, A_HO, B_WO, L_AO, L_BO, G_DCTX, 1);
    causal_mha_bwd(da, act);
    lora_proj_bwd(da, grad, act, base, lora, G_DQ, A_LN1, A_HQ, B_WQ, L_AQ, L_BQ, 0, 0);
    lora_proj_bwd(da, grad, act, base, lora, G_DK, A_LN1, A_HK, B_WK, L_AK, L_BK, 0, 0);
    lora_proj_bwd(da, grad, act, base, lora, G_DV, A_LN1, A_HV, B_WV, L_AV, L_BV, 0, 0);
}

static void adamw_step(
    double *lora, double *m, double *v, const double *grad, double inv_bc1, double inv_bc2
) {
    double decay = 1.0 - LR * WD;
    for (int i = 0; i < N_LORA; ++i) {
        double g = grad[i];
        double mi = BETA1 * m[i] + (1.0 - BETA1) * g;
        double vi = BETA2 * v[i] + (1.0 - BETA2) * g * g;
        m[i] = mi;
        v[i] = vi;
        double mhat = mi * inv_bc1;
        double vhat = vi * inv_bc2;
        lora[i] = lora[i] * decay - LR * mhat / (sqrt(vhat) + ADAM_EPS);
    }
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || s[0] == '\0') {
        return def_val;
    }
    int acc = 0;
    for (int i = 0; s[i] != '\0'; ++i) {
        unsigned char c = (unsigned char)s[i];
        if (c < '0' || c > '9' || acc > 1000000) {
            return def_val;
        }
        acc = acc * 10 + (int)(c - '0');
    }
    return (acc > 0 && acc <= 1000000) ? acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int steps = scale * BASE_STEPS;

    double *base = (double *)calloc((size_t)N_BASE, sizeof(double));
    double *lora = (double *)calloc((size_t)N_LORA, sizeof(double));
    double *grad = (double *)calloc((size_t)N_LORA, sizeof(double));
    double *m = (double *)calloc((size_t)N_LORA, sizeof(double));
    double *v = (double *)calloc((size_t)N_LORA, sizeof(double));
    double *act = (double *)calloc((size_t)N_ACT, sizeof(double));
    double *da = (double *)calloc((size_t)N_DA, sizeof(double));
    int *seqs = (int *)calloc((size_t)(N_SEQS * SEQ_STRIDE), sizeof(int));

    init_base(base);
    init_lora(lora);
    init_dataset(seqs);

    double b1_pow = 1.0;
    double b2_pow = 1.0;
    double init_loss = 0.0;
    double final_loss = 0.0;

    for (int step = 0; step < steps; ++step) {
        int seq_off = (step % N_SEQS) * SEQ_STRIDE;
        double loss = forward_and_loss(act, da, base, lora, seqs, seq_off);
        if (step == 0) {
            init_loss = loss;
        }
        final_loss = loss;
        backward_pass(da, grad, act, base, lora);
        b1_pow = b1_pow * BETA1;
        b2_pow = b2_pow * BETA2;
        adamw_step(lora, m, v, grad, 1.0 / (1.0 - b1_pow), 1.0 / (1.0 - b2_pow));
    }

    double lora_l2s = 0.0;
    double grad_l2s = 0.0;
    H64 hl = fnv_init();
    H64 hg = fnv_init();
    H64 hm = fnv_init();
    H64 hv = fnv_init();
    for (int i = 0; i < N_LORA; ++i) {
        lora_l2s = lora_l2s + lora[i] * lora[i];
        grad_l2s = grad_l2s + grad[i] * grad[i];
        hl = fnv_f64(hl, lora[i]);
        hg = fnv_f64(hg, grad[i]);
        hm = fnv_f64(hm, m[i]);
        hv = fnv_f64(hv, v[i]);
    }
    double lora_l2 = sqrt(lora_l2s);
    double grad_l2 = sqrt(grad_l2s);

    H64 hall = fnv_init();
    hall = fnv_u32(fnv_u32(hall, hl.lo), hl.hi);
    hall = fnv_u32(fnv_u32(hall, hg.lo), hg.hi);
    hall = fnv_u32(fnv_u32(hall, hm.lo), hm.hi);
    hall = fnv_u32(fnv_u32(hall, hv.lo), hv.hi);
    hall = fnv_f64(hall, init_loss);
    hall = fnv_f64(hall, final_loss);
    hall = fnv_f64(hall, lora_l2);
    hall = fnv_f64(hall, grad_l2);

    printf(
        "bench=transformer_lora_adamw scale=%d steps=%d seq=%d d_model=%d heads=%d "
        "lora_r=%d ffn=%d vocab=%d lora_params=%d\n",
        scale, steps, SEQ, D_MODEL, N_HEAD, LORA_R, FFN_DIM, VOCAB, N_LORA
    );
    printf(
        "metrics init_loss_e6=%lld final_loss_e6=%lld lora_l2_e6=%lld grad_l2_e6=%lld\n",
        (long long)round_i64(init_loss * 1.0e6),
        (long long)round_i64(final_loss * 1.0e6),
        (long long)round_i64(lora_l2 * 1.0e6),
        (long long)round_i64(grad_l2 * 1.0e6)
    );
    printf(
        "digest lora_fnv64=%08x%08x grad_fnv64=%08x%08x m_fnv64=%08x%08x "
        "v_fnv64=%08x%08x all_fnv64=%08x%08x\n",
        hl.hi, hl.lo, hg.hi, hg.lo, hm.hi, hm.lo, hv.hi, hv.lo, hall.hi, hall.lo
    );

    free(base);
    free(lora);
    free(grad);
    free(m);
    free(v);
    free(act);
    free(da);
    free(seqs);
    return 0;
}
