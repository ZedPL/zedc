/* FlashAttention-2 Tiled Online-Softmax Exact f64 Attention Benchmark (C99 Reference).
 *
 * Workload: Multi-head causal self-attention using FlashAttention-2 (Dao 2023):
 *           outer-Q / inner-KV 64x32 block tiling (BR=64, BC=32), upper-triangle causal tile
 *           skipping, exact online max/sum softmax rescaling with deferred output normalization
 *           (O_tile *= exp(m_old - m_new)), exact LogSumExp (L_i = m_i + ln(l_i)) epilogue,
 *           multi-layer residual feedback, and exact unfused reference probe verification across
 *           N_HEADS=6, SEQ_LEN=256, HEAD_DIM=64, N_LAYERS=2.
 * Parity:   Strict IEEE-754 bit-exact f64 parity with Pure-Zed (-ffp-contract=off, pure-f64 exp/ln).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    N_HEADS = 6,
    SEQ_LEN = 256,
    HEAD_DIM = 64,
    BR = 64,
    BC = 32,
    N_Q_TILES = SEQ_LEN / BR,
    N_KV_TILES = SEQ_LEN / BC,
    HEAD_ELEMS = SEQ_LEN * HEAD_DIM,
    TENSOR_ELEMS = N_HEADS * HEAD_ELEMS,
    LSE_ELEMS = N_HEADS * SEQ_LEN,
    N_LAYERS = 2,

    WS_S = 0,
    WS_O = BR * BC,
    WS_M = WS_O + BR * HEAD_DIM,
    WS_L = WS_M + BR,
    WS_LEN = WS_L + BR
};

static const double INV_SQRT_D = 0.125; /* 1.0 / sqrt(64.0), exact IEEE-754 */
static const double INV_LCG_MOD = 4.656612873077392578125e-10; /* 2^-31, exact IEEE-754 */
static const double NEG_INF = -1.0e30;
static const double EXP_CLAMP_LO = -700.0;
static const double EXP_CLAMP_HI = 700.0;
static const double INV_LN2 = 1.44269504088896340736;
static const double LN2_HI = 0.69314718036912381649;
static const double LN2_LO = 1.90821492927058770002e-10;
static const double LN2_VAL = 0.69314718055994530942;
static const double SQRT2_VAL = 1.41421356237309504880;
static const double SQRT_HALF_VAL = 0.70710678118654752440;
static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

typedef struct {
    int64_t tiles_computed;
    int64_t tiles_skipped;
    double sum_o_sq;
    double sum_lse;
    double max_o_err;
    double max_lse_err;
    uint64_t fnv64;
} Stats;

typedef struct {
    double o_err;
    double lse_err;
} ProbeErr;

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static int64_t round_i64(double x) {
    return (int64_t)((x >= 0.0) ? (x + 0.5) : (x - 0.5));
}

static double fabs_exact(double x) {
    return (x < 0.0) ? -x : x;
}

static double scale_pow2(double v, int64_t k) {
    double acc = v;
    if (k > 0) {
        int64_t rem = k;
        double base = 2.0;
        while (rem > 0) {
            if ((rem & 1LL) != 0) {
                acc = acc * base;
            }
            base = base * base;
            rem = rem >> 1;
        }
    } else if (k < 0) {
        int64_t rem = -k;
        double base = 0.5;
        while (rem > 0) {
            if ((rem & 1LL) != 0) {
                acc = acc * base;
            }
            base = base * base;
            rem = rem >> 1;
        }
    }
    return acc;
}

static double exp_exact(double x) {
    if (x < EXP_CLAMP_LO) {
        return 0.0;
    }
    double xc = (x > EXP_CLAMP_HI) ? EXP_CLAMP_HI : x;
    int64_t k = round_i64(xc * INV_LN2);
    double kf = (double)k;
    double r = (xc - kf * LN2_HI) - kf * LN2_LO;
    double p = 1.0 / 39916800.0;
    p = p * r + 1.0 / 3628800.0;
    p = p * r + 1.0 / 362880.0;
    p = p * r + 1.0 / 40320.0;
    p = p * r + 1.0 / 5040.0;
    p = p * r + 1.0 / 720.0;
    p = p * r + 1.0 / 120.0;
    p = p * r + 1.0 / 24.0;
    p = p * r + 1.0 / 6.0;
    p = p * r + 0.5;
    p = p * r + 1.0;
    p = p * r + 1.0;
    return scale_pow2(p, k);
}

static double ln_exact(double x) {
    double m = x;
    int64_t e = 0;
    while (m >= SQRT2_VAL) {
        m = m * 0.5;
        e = e + 1;
    }
    while (m < SQRT_HALF_VAL) {
        m = m * 2.0;
        e = e - 1;
    }
    double u = (m - 1.0) / (m + 1.0);
    double u2 = u * u;
    double p = 1.0 / 15.0;
    p = p * u2 + 1.0 / 13.0;
    p = p * u2 + 1.0 / 11.0;
    p = p * u2 + 1.0 / 9.0;
    p = p * u2 + 1.0 / 7.0;
    p = p * u2 + 1.0 / 5.0;
    p = p * u2 + 1.0 / 3.0;
    p = p * u2 + 1.0;
    return (double)e * LN2_VAL + 2.0 * u * p;
}

static uint64_t fnv64_i64(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int b = 0; b < 8; ++b) {
        h ^= (u >> (b * 8)) & 255ULL;
        h *= FNV64_PRIME;
    }
    return h;
}

static uint64_t fnv64_range(uint64_t h, const double *arr, int len) {
    for (int i = 0; i < len; ++i) {
        h = fnv64_i64(h, round_i64(arr[i] * 1.0e9));
    }
    return h;
}

static void init_tensor(double *dst, int64_t seed) {
    int64_t s = seed;
    for (int i = 0; i < TENSOR_ELEMS; ++i) {
        s = lcg_next(s);
        dst[i] = (double)s * INV_LCG_MOD - 0.5;
    }
}

static void flash_attn2_q_tile(
    const double *q,
    const double *k,
    const double *v,
    double *out,
    double *lse,
    double *ws,
    int head,
    int tr,
    int64_t *tiles_computed,
    int64_t *tiles_skipped
) {
    int h_off = head * HEAD_ELEMS;
    int q_start = tr * BR;
    int q_end = q_start + BR - 1;

    for (int i = 0; i < BR * HEAD_DIM; ++i) {
        ws[WS_O + i] = 0.0;
    }
    for (int i = 0; i < BR; ++i) {
        ws[WS_M + i] = NEG_INF;
        ws[WS_L + i] = 0.0;
    }

    for (int tc = 0; tc < N_KV_TILES; ++tc) {
        int k_start = tc * BC;
        if (k_start > q_end) {
            *tiles_skipped += 1;
            continue;
        }
        *tiles_computed += 1;

        for (int i = 0; i < BR; ++i) {
            int q_row = q_start + i;
            int q_base = h_off + q_row * HEAD_DIM;
            int s_base = WS_S + i * BC;
            double m_blk = NEG_INF;
            for (int j = 0; j < BC; ++j) {
                int k_col = k_start + j;
                double s_val = NEG_INF;
                if (k_col <= q_row) {
                    int k_base = h_off + k_col * HEAD_DIM;
                    double dot = 0.0;
                    for (int d = 0; d < HEAD_DIM; ++d) {
                        dot = dot + q[q_base + d] * k[k_base + d];
                    }
                    s_val = dot * INV_SQRT_D;
                }
                ws[s_base + j] = s_val;
                if (s_val > m_blk) {
                    m_blk = s_val;
                }
            }

            double m_old = ws[WS_M + i];
            double m_new = (m_blk > m_old) ? m_blk : m_old;
            double alpha = (m_old > NEG_INF) ? exp_exact(m_old - m_new) : 0.0;
            double l_acc = alpha * ws[WS_L + i];
            for (int j = 0; j < BC; ++j) {
                int k_col = k_start + j;
                double p_val = (k_col <= q_row) ? exp_exact(ws[s_base + j] - m_new) : 0.0;
                ws[s_base + j] = p_val;
                l_acc = l_acc + p_val;
            }
            int o_base = WS_O + i * HEAD_DIM;
            for (int d = 0; d < HEAD_DIM; ++d) {
                ws[o_base + d] = ws[o_base + d] * alpha;
            }
            ws[WS_M + i] = m_new;
            ws[WS_L + i] = l_acc;
        }

        for (int i = 0; i < BR; ++i) {
            int s_base = WS_S + i * BC;
            int o_base = WS_O + i * HEAD_DIM;
            for (int j = 0; j < BC; ++j) {
                double p_ij = ws[s_base + j];
                if (p_ij != 0.0) {
                    int v_base = h_off + (k_start + j) * HEAD_DIM;
                    for (int d = 0; d < HEAD_DIM; ++d) {
                        ws[o_base + d] = ws[o_base + d] + p_ij * v[v_base + d];
                    }
                }
            }
        }
    }

    int lse_h_off = head * SEQ_LEN;
    for (int i = 0; i < BR; ++i) {
        int q_row = q_start + i;
        double inv_l = 1.0 / ws[WS_L + i];
        int o_src = WS_O + i * HEAD_DIM;
        int o_dst = h_off + q_row * HEAD_DIM;
        for (int d = 0; d < HEAD_DIM; ++d) {
            out[o_dst + d] = ws[o_src + d] * inv_l;
        }
        lse[lse_h_off + q_row] = ws[WS_M + i] + ln_exact(ws[WS_L + i]);
    }
}

static ProbeErr verify_probe_row(
    const double *q,
    const double *k,
    const double *v,
    const double *out,
    const double *lse,
    int head,
    int row
) {
    int h_off = head * HEAD_ELEMS;
    int q_base = h_off + row * HEAD_DIM;
    double scores[SEQ_LEN];
    double m_max = NEG_INF;

    for (int j = 0; j <= row; ++j) {
        int k_base = h_off + j * HEAD_DIM;
        double dot = 0.0;
        for (int d = 0; d < HEAD_DIM; ++d) {
            dot = dot + q[q_base + d] * k[k_base + d];
        }
        double sv = dot * INV_SQRT_D;
        scores[j] = sv;
        if (sv > m_max) {
            m_max = sv;
        }
    }

    double l_sum = 0.0;
    for (int j = 0; j <= row; ++j) {
        double pv = exp_exact(scores[j] - m_max);
        scores[j] = pv;
        l_sum = l_sum + pv;
    }

    double inv_l = 1.0 / l_sum;
    double max_o_err = 0.0;
    for (int d = 0; d < HEAD_DIM; ++d) {
        double acc = 0.0;
        for (int j = 0; j <= row; ++j) {
            acc = acc + scores[j] * v[h_off + j * HEAD_DIM + d];
        }
        double ref_val = acc * inv_l;
        double err = fabs_exact(out[q_base + d] - ref_val);
        if (err > max_o_err) {
            max_o_err = err;
        }
    }

    double ref_lse = m_max + ln_exact(l_sum);
    double lse_err = fabs_exact(lse[head * SEQ_LEN + row] - ref_lse);
    ProbeErr pe;
    pe.o_err = max_o_err;
    pe.lse_err = lse_err;
    return pe;
}

static void residual_mix(double *q, double *k, double *v, const double *out) {
    for (int i = 0; i < TENSOR_ELEMS; ++i) {
        double o = out[i];
        q[i] = 0.75 * q[i] + 0.25 * o;
        k[i] = 0.75 * k[i] - 0.25 * o;
        v[i] = 0.875 * v[i] + 0.125 * o;
    }
}

int main(void) {
    double *q = (double *)malloc((size_t)TENSOR_ELEMS * sizeof(double));
    double *k = (double *)malloc((size_t)TENSOR_ELEMS * sizeof(double));
    double *v = (double *)malloc((size_t)TENSOR_ELEMS * sizeof(double));
    double *out = (double *)calloc((size_t)TENSOR_ELEMS, sizeof(double));
    double *lse = (double *)calloc((size_t)LSE_ELEMS, sizeof(double));
    double *ws = (double *)calloc((size_t)WS_LEN, sizeof(double));
    if (!q || !k || !v || !out || !lse || !ws) {
        free(q);
        free(k);
        free(v);
        free(out);
        free(lse);
        free(ws);
        return 1;
    }

    init_tensor(q, 1357911LL);
    init_tensor(k, 2468023LL);
    init_tensor(v, 3691215LL);

    Stats st;
    st.tiles_computed = 0;
    st.tiles_skipped = 0;
    st.sum_o_sq = 0.0;
    st.sum_lse = 0.0;
    st.max_o_err = 0.0;
    st.max_lse_err = 0.0;
    st.fnv64 = FNV64_OFFSET;

    for (int layer = 0; layer < N_LAYERS; ++layer) {
        for (int h = 0; h < N_HEADS; ++h) {
            for (int tr = 0; tr < N_Q_TILES; ++tr) {
                flash_attn2_q_tile(
                    q, k, v, out, lse, ws, h, tr, &st.tiles_computed, &st.tiles_skipped
                );
            }
            int probe_pos = (layer * 41 + h * 37 + 23) % SEQ_LEN;
            ProbeErr pe = verify_probe_row(q, k, v, out, lse, h, probe_pos);
            if (pe.o_err > st.max_o_err) {
                st.max_o_err = pe.o_err;
            }
            if (pe.lse_err > st.max_lse_err) {
                st.max_lse_err = pe.lse_err;
            }
        }
        double o_sq = 0.0;
        for (int i = 0; i < TENSOR_ELEMS; ++i) {
            o_sq = o_sq + out[i] * out[i];
        }
        double lse_sum = 0.0;
        for (int i = 0; i < LSE_ELEMS; ++i) {
            lse_sum = lse_sum + lse[i];
        }
        st.sum_o_sq = st.sum_o_sq + o_sq;
        st.sum_lse = st.sum_lse + lse_sum;
        st.fnv64 = fnv64_range(st.fnv64, out, TENSOR_ELEMS);
        st.fnv64 = fnv64_range(st.fnv64, lse, LSE_ELEMS);
        if (layer + 1 < N_LAYERS) {
            residual_mix(q, k, v, out);
        }
    }

    printf(
        "ml_flash_attn2_tiled layers=%d heads=%d seq=%d d=%d br=%d bc=%d tiles=%lld skipped=%lld\n",
        N_LAYERS,
        N_HEADS,
        SEQ_LEN,
        HEAD_DIM,
        BR,
        BC,
        (long long)st.tiles_computed,
        (long long)st.tiles_skipped
    );
    printf(
        "stats o_sq_e6=%lld lse_sum_e6=%lld probe_o_err_e15=%lld probe_lse_err_e15=%lld fnv64=%016llx\n",
        (long long)round_i64(st.sum_o_sq * 1.0e6),
        (long long)round_i64(st.sum_lse * 1.0e6),
        (long long)round_i64(st.max_o_err * 1.0e15),
        (long long)round_i64(st.max_lse_err * 1.0e15),
        (unsigned long long)st.fnv64
    );

    free(q);
    free(k);
    free(v);
    free(out);
    free(lse);
    free(ws);
    return 0;
}
