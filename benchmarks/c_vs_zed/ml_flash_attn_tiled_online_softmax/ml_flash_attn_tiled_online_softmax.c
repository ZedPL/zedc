/*
 * FlashAttention-2 Tiled GQA with Sliding-Window + Causal Masking, ALiBi Slopes,
 * and Numerically-Stable Online Softmax Rescaling (C99 Reference).
 *
 * Implements outer-Q / inner-KV block tiling (BR=24, BC=32) with two-sided block
 * skipping (upper-triangle causal skip + lower-triangle sliding-window skip),
 * Grouped-Query Attention (8 Q heads sharing 2 KV heads), per-head ALiBi slopes,
 * online safe softmax rescaling (O_tile *= exp(m_old - m_new)), deferred output
 * normalization + exact LogSumExp (L_i = m_i + ln(l_i)) epilogue, multi-layer
 * residual feedback, and exact unfused reference probe verification.
 *
 * Pure deterministic IEEE-754 arithmetic (bit-exact with Pure-Zed counterpart).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    N_Q_HEADS = 8,
    N_KV_HEADS = 2,
    GQA_GROUP = 4,
    SEQ_LEN = 384,
    HEAD_DIM = 64,
    BR = 24,
    BC = 32,
    N_Q_TILES = 16,
    N_KV_TILES = 12,
    WINDOW_SIZE = 192,
    Q_HEAD_ELEMS = SEQ_LEN * HEAD_DIM,
    Q_TENSOR_ELEMS = N_Q_HEADS * Q_HEAD_ELEMS,
    KV_TENSOR_ELEMS = N_KV_HEADS * Q_HEAD_ELEMS,
    LSE_ELEMS = N_Q_HEADS * SEQ_LEN,
    LAYERS_PER_SCALE = 4,
    WS_S = 0,
    WS_O = BR * BC,
    WS_M = WS_O + BR * HEAD_DIM,
    WS_L = WS_M + BR,
    WS_ALPHA = WS_L + BR,
    WS_LEN = WS_ALPHA + BR
};

static const double INV_SQRT_D = 0.125;
static const double NEG_INF = -1.0e30;
static const double NEG_INF_GUARD = -1.0e29;
static const double LN2_VAL = 0.69314718055994530942;
static const double SQRT2_VAL = 1.41421356237309504880;
static const double SQRT_HALF_VAL = 0.70710678118654752440;

static const double ALIBI_SLOPES[N_Q_HEADS] = {
    0.5,
    0.25,
    0.125,
    0.0625,
    0.03125,
    0.015625,
    0.0078125,
    0.00390625
};

typedef struct {
    int64_t tiles_computed;
    int64_t tiles_skipped_causal;
    int64_t tiles_skipped_window;
    double sum_o_sq;
    double sum_lse;
    double max_probe_err;
    double max_lse_err;
    uint32_t hh;
    uint32_t hl;
} Stats;

static int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? (x + 0.5) : (x - 0.5));
}

static double fabs_d(double x) {
    return x < 0.0 ? (0.0 - x) : x;
}

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static double fast_exp(double x) {
    if (x < -300.0) {
        return 0.0;
    }
    if (x > 300.0) {
        return 1.0e130;
    }
    int64_t k = round_i64(x * 1.4426950408889634);
    double r = x - (double)k * (2977044471.0 / 4294967296.0)
               - (double)k * 1.9082149292705877e-10;
    double p1 = 1.0 / 362880.0
                + r * (1.0 / 3628800.0
                       + r * (1.0 / 39916800.0 + r * (1.0 / 479001600.0)));
    double p2 = 1.0 / 120.0
                + r * (1.0 / 720.0
                       + r * (1.0 / 5040.0 + r * (1.0 / 40320.0 + r * p1)));
    double p = 1.0
               + r * (1.0
                      + r * (0.5
                             + r * (1.0 / 6.0 + r * (1.0 / 24.0 + r * p2))));
    int64_t e = k >= 0 ? k : -k;
    double base = k >= 0 ? 2.0 : 0.5;
    double sc = 1.0;
    while (e > 0) {
        if ((e & 1LL) != 0) {
            sc = sc * base;
        }
        int64_t ne = e >> 1;
        e = ne;
        if (ne > 0) {
            base = base * base;
        }
    }
    return p * sc;
}

static double fast_ln(double x) {
    if (x <= 0.0) {
        return NEG_INF;
    }
    double m = x;
    int64_t k = 0;
    while (m >= SQRT2_VAL) {
        m = m * 0.5;
        k += 1;
    }
    while (m < SQRT_HALF_VAL) {
        m = m * 2.0;
        k -= 1;
    }
    double u = (m - 1.0) / (m + 1.0);
    double u2 = u * u;
    double tail = 1.0 / 13.0 + u2 * (1.0 / 15.0 + u2 * (1.0 / 17.0));
    double t1 = 1.0 / 7.0 + u2 * (1.0 / 9.0 + u2 * (1.0 / 11.0 + u2 * tail));
    double poly = 1.0 + u2 * (1.0 / 3.0 + u2 * (1.0 / 5.0 + u2 * t1));
    return 2.0 * u * poly + (double)k * LN2_VAL;
}

static void fnv64_mix(uint32_t *hi, uint32_t *lo, uint32_t whi, uint32_t wlo) {
    uint64_t xlo = (uint64_t)(*lo ^ wlo);
    uint64_t plo = xlo * 435ULL;
    uint64_t nhi = ((uint64_t)(*hi ^ whi) * 435ULL
                    + (xlo & 16777215ULL) * 256ULL
                    + (plo >> 32)) & 4294967295ULL;
    *hi = (uint32_t)nhi;
    *lo = (uint32_t)(plo & 4294967295ULL);
}

static void fnv64_range(uint32_t *hi, uint32_t *lo, const double *a, int len) {
    for (int i = 0; i < len; i++) {
        double x = a[i];
        double ax = fabs_d(x);
        int small = (ax < 0.0009765625 && ax > 0.0);
        double m = small ? (ax * 1024.0) : ax;
        int64_t e = small ? 1013 : 1023;
        while (m >= 2.0 && e < 2046) {
            m = m * 0.5;
            e += 1;
        }
        while (m > 0.0 && m < 1.0 && e > 0) {
            m = m * 2.0;
            e -= 1;
        }
        double t = (e > 0 ? (m - 1.0) : (m * 0.5)) * 1048576.0;
        uint32_t mhi = (uint32_t)((int64_t)t & 1048575LL);
        uint32_t whi = 0;
        uint32_t wlo = 0;
        if (x != 0.0) {
            whi = (x < 0.0 ? 2147483648U : 0U)
                  + (uint32_t)(e * 1048576LL) + mhi;
            wlo = (uint32_t)((int64_t)((t - (double)mhi) * 4294967296.0)
                             & 4294967295LL);
        }
        fnv64_mix(hi, lo, whi, wlo);
    }
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (s == NULL || s[0] == '\0') {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        char c = s[i];
        if (c < '0' || c > '9' || acc > 100000) {
            return def_val;
        }
        acc = acc * 10 + (int64_t)(c - '0');
    }
    return (acc > 0 && acc <= 1000000) ? acc : def_val;
}

static void init_qkv(double *q, double *k, double *v) {
    int64_t s = 27182819LL;
    for (int h = 0; h < N_Q_HEADS; h++) {
        double h_bias = 0.015 * (double)(h - 3);
        int h_off = h * Q_HEAD_ELEMS;
        for (int t = 0; t < SEQ_LEN; t++) {
            double pos_mod = 0.00125 * (double)((t & 15) - 7);
            int row_off = h_off + t * HEAD_DIM;
            for (int d = 0; d < HEAD_DIM; d++) {
                s = lcg_next(s);
                double u = (double)((s >> 10) & 2047LL) * (1.0 / 1024.0) - 1.0;
                q[row_off + d] = u * 0.45 + h_bias + pos_mod;
            }
        }
    }
    for (int hk = 0; hk < N_KV_HEADS; hk++) {
        double hk_bias = 0.02 * (double)(hk * 2 - 1);
        int hk_off = hk * Q_HEAD_ELEMS;
        for (int t = 0; t < SEQ_LEN; t++) {
            double pos_mod = 0.001 * (double)((t & 31) - 15);
            int row_off = hk_off + t * HEAD_DIM;
            for (int d = 0; d < HEAD_DIM; d++) {
                s = lcg_next(s);
                double uk = (double)((s >> 10) & 2047LL) * (1.0 / 1024.0) - 1.0;
                s = lcg_next(s);
                double uv = (double)((s >> 10) & 2047LL) * (1.0 / 1024.0) - 1.0;
                k[row_off + d] = uk * 0.45 - hk_bias + pos_mod;
                v[row_off + d] = uv * 0.50 + 0.004 * (double)(d - 31);
            }
        }
    }
}

static void process_q_tile(
    const double *q,
    const double *k,
    const double *v,
    double *out,
    double *lse,
    double *ws,
    int hq,
    int tr,
    int64_t *tiles_comp,
    int64_t *tiles_skip_causal,
    int64_t *tiles_skip_win
) {
    int hkv = hq / GQA_GROUP;
    int q_head_off = hq * Q_HEAD_ELEMS;
    int kv_head_off = hkv * Q_HEAD_ELEMS;
    int q_start = tr * BR;
    int q_end = q_start + BR - 1;
    double slope = ALIBI_SLOPES[hq];

    for (int i = 0; i < BR * HEAD_DIM; i++) {
        ws[WS_O + i] = 0.0;
    }
    for (int r = 0; r < BR; r++) {
        ws[WS_M + r] = NEG_INF;
        ws[WS_L + r] = 0.0;
        ws[WS_ALPHA + r] = 0.0;
    }

    for (int tc = 0; tc < N_KV_TILES; tc++) {
        int kv_start = tc * BC;
        int kv_end = kv_start + BC - 1;
        if (kv_start > q_end) {
            *tiles_skip_causal += 1;
            continue;
        }
        if (q_start - kv_end >= WINDOW_SIZE) {
            *tiles_skip_win += 1;
            continue;
        }
        *tiles_comp += 1;

        for (int r = 0; r < BR; r++) {
            int q_pos = q_start + r;
            int q_row = q_head_off + q_pos * HEAD_DIM;
            int s_row = WS_S + r * BC;
            double row_max = NEG_INF;

            for (int c = 0; c < BC; c++) {
                int k_pos = kv_start + c;
                double s_val = NEG_INF;
                if (k_pos <= q_pos && (q_pos - k_pos) < WINDOW_SIZE) {
                    int k_row = kv_head_off + k_pos * HEAD_DIM;
                    double dot = 0.0;
                    for (int d = 0; d < HEAD_DIM; d++) {
                        dot = dot + q[q_row + d] * k[k_row + d];
                    }
                    s_val = dot * INV_SQRT_D - slope * (double)(q_pos - k_pos);
                }
                ws[s_row + c] = s_val;
                if (s_val > row_max) {
                    row_max = s_val;
                }
            }

            if (row_max > NEG_INF_GUARD) {
                double m_old = ws[WS_M + r];
                double m_new = row_max > m_old ? row_max : m_old;
                double alpha = (m_old > NEG_INF_GUARD) ? fast_exp(m_old - m_new) : 0.0;
                double l_tile = 0.0;
                for (int c = 0; c < BC; c++) {
                    double s_val = ws[s_row + c];
                    double p_val = (s_val > NEG_INF_GUARD) ? fast_exp(s_val - m_new) : 0.0;
                    ws[s_row + c] = p_val;
                    l_tile = l_tile + p_val;
                }
                ws[WS_M + r] = m_new;
                ws[WS_L + r] = ws[WS_L + r] * alpha + l_tile;
                ws[WS_ALPHA + r] = alpha;
            } else {
                for (int c = 0; c < BC; c++) {
                    ws[s_row + c] = 0.0;
                }
                ws[WS_ALPHA + r] = 1.0;
            }
        }

        for (int r = 0; r < BR; r++) {
            double alpha = ws[WS_ALPHA + r];
            int o_row = WS_O + r * HEAD_DIM;
            int s_row = WS_S + r * BC;
            for (int d = 0; d < HEAD_DIM; d++) {
                double acc = ws[o_row + d] * alpha;
                for (int c = 0; c < BC; c++) {
                    double p_val = ws[s_row + c];
                    int v_idx = kv_head_off + (kv_start + c) * HEAD_DIM + d;
                    acc = acc + p_val * v[v_idx];
                }
                ws[o_row + d] = acc;
            }
        }
    }

    for (int r = 0; r < BR; r++) {
        int q_pos = q_start + r;
        double l_val = ws[WS_L + r];
        double inv_l = 1.0 / l_val;
        lse[hq * SEQ_LEN + q_pos] = ws[WS_M + r] + fast_ln(l_val);
        int out_row = q_head_off + q_pos * HEAD_DIM;
        int o_row = WS_O + r * HEAD_DIM;
        for (int d = 0; d < HEAD_DIM; d++) {
            out[out_row + d] = ws[o_row + d] * inv_l;
        }
    }
}

static void verify_probe_row(
    const double *q,
    const double *k,
    const double *v,
    const double *out,
    const double *lse,
    int hq,
    int q_pos,
    double *out_err,
    double *lse_err
) {
    int hkv = hq / GQA_GROUP;
    int q_row = hq * Q_HEAD_ELEMS + q_pos * HEAD_DIM;
    int kv_head_off = hkv * Q_HEAD_ELEMS;
    double slope = ALIBI_SLOPES[hq];
    int k_lo = (q_pos - WINDOW_SIZE + 1 > 0) ? (q_pos - WINDOW_SIZE + 1) : 0;

    double scores[SEQ_LEN];
    double m_ref = NEG_INF;
    for (int j = k_lo; j <= q_pos; j++) {
        int k_row = kv_head_off + j * HEAD_DIM;
        double dot = 0.0;
        for (int d = 0; d < HEAD_DIM; d++) {
            dot = dot + q[q_row + d] * k[k_row + d];
        }
        double s_val = dot * INV_SQRT_D - slope * (double)(q_pos - j);
        scores[j] = s_val;
        if (s_val > m_ref) {
            m_ref = s_val;
        }
    }

    double weights[SEQ_LEN];
    double l_ref = 0.0;
    for (int j = k_lo; j <= q_pos; j++) {
        double p_val = fast_exp(scores[j] - m_ref);
        weights[j] = p_val;
        l_ref = l_ref + p_val;
    }

    double inv_l = 1.0 / l_ref;
    double ref_lse = m_ref + fast_ln(l_ref);
    double le = fabs_d(lse[hq * SEQ_LEN + q_pos] - ref_lse);
    if (le > *lse_err) {
        *lse_err = le;
    }

    double max_e = *out_err;
    for (int d = 0; d < HEAD_DIM; d++) {
        double acc = 0.0;
        for (int j = k_lo; j <= q_pos; j++) {
            acc = acc + weights[j] * v[kv_head_off + j * HEAD_DIM + d];
        }
        double e = fabs_d(out[q_row + d] - acc * inv_l);
        if (e > max_e) {
            max_e = e;
        }
    }
    *out_err = max_e;
}

static void residual_mix(double *q, double *k, double *v, const double *out) {
    for (int i = 0; i < Q_TENSOR_ELEMS; i++) {
        q[i] = 0.875 * q[i] + 0.125 * out[i];
    }
    for (int hk = 0; hk < N_KV_HEADS; hk++) {
        int hk_off = hk * Q_HEAD_ELEMS;
        int h0_off = (hk * GQA_GROUP) * Q_HEAD_ELEMS;
        int h1_off = (hk * GQA_GROUP + 1) * Q_HEAD_ELEMS;
        int h2_off = (hk * GQA_GROUP + 2) * Q_HEAD_ELEMS;
        int h3_off = (hk * GQA_GROUP + 3) * Q_HEAD_ELEMS;
        for (int i = 0; i < Q_HEAD_ELEMS; i++) {
            double o_avg = 0.25 * (out[h0_off + i] + out[h1_off + i]
                                   + out[h2_off + i] + out[h3_off + i]);
            k[hk_off + i] = 0.9375 * k[hk_off + i] + 0.0625 * o_avg;
            v[hk_off + i] = 0.90625 * v[hk_off + i] - 0.09375 * o_avg;
        }
    }
}

int main(int argc, char **argv) {
    int64_t scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int64_t n_layers = LAYERS_PER_SCALE * scale;

    double *q = (double *)calloc((size_t)Q_TENSOR_ELEMS, sizeof(double));
    double *k = (double *)calloc((size_t)KV_TENSOR_ELEMS, sizeof(double));
    double *v = (double *)calloc((size_t)KV_TENSOR_ELEMS, sizeof(double));
    double *out = (double *)calloc((size_t)Q_TENSOR_ELEMS, sizeof(double));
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

    init_qkv(q, k, v);

    Stats st;
    st.tiles_computed = 0;
    st.tiles_skipped_causal = 0;
    st.tiles_skipped_window = 0;
    st.sum_o_sq = 0.0;
    st.sum_lse = 0.0;
    st.max_probe_err = 0.0;
    st.max_lse_err = 0.0;
    st.hh = 3421674724U;
    st.hl = 2216829733U;

    for (int64_t layer = 0; layer < n_layers; layer++) {
        for (int hq = 0; hq < N_Q_HEADS; hq++) {
            for (int tr = 0; tr < N_Q_TILES; tr++) {
                process_q_tile(
                    q, k, v, out, lse, ws, hq, tr,
                    &st.tiles_computed,
                    &st.tiles_skipped_causal,
                    &st.tiles_skipped_window
                );
            }
            int probe_q = (int)((layer * 47 + (int64_t)hq * 41 + 19) % SEQ_LEN);
            verify_probe_row(
                q, k, v, out, lse, hq, probe_q,
                &st.max_probe_err, &st.max_lse_err
            );
        }

        double o_sq = 0.0;
        for (int i = 0; i < Q_TENSOR_ELEMS; i++) {
            double oi = out[i];
            o_sq = o_sq + oi * oi;
        }
        double lse_sum = 0.0;
        for (int i = 0; i < LSE_ELEMS; i++) {
            lse_sum = lse_sum + lse[i];
        }
        fnv64_range(&st.hh, &st.hl, out, Q_TENSOR_ELEMS);
        fnv64_range(&st.hh, &st.hl, lse, LSE_ELEMS);
        st.sum_o_sq = st.sum_o_sq + o_sq;
        st.sum_lse = st.sum_lse + lse_sum;

        if (layer + 1 < n_layers) {
            residual_mix(q, k, v, out);
        }
    }

    printf(
        "ml_flash_attn_tiled_online_softmax scale=%lld layers=%lld q_heads=%d"
        " kv_heads=%d seq=%d d=%d br=%d bc=%d win=%d tiles=%lld"
        " skip_causal=%lld skip_win=%lld\n"
        "stats o_sq_e6=%lld lse_sum_e6=%lld probe_err_e15=%lld"
        " lse_err_e15=%lld fnv64=%08x%08x\n",
        (long long)scale,
        (long long)n_layers,
        N_Q_HEADS,
        N_KV_HEADS,
        SEQ_LEN,
        HEAD_DIM,
        BR,
        BC,
        WINDOW_SIZE,
        (long long)st.tiles_computed,
        (long long)st.tiles_skipped_causal,
        (long long)st.tiles_skipped_window,
        (long long)round_i64(st.sum_o_sq * 1.0e6),
        (long long)round_i64(st.sum_lse * 1.0e6),
        (long long)round_i64(st.max_probe_err * 1.0e15),
        (long long)round_i64(st.max_lse_err * 1.0e15),
        st.hh,
        st.hl
    );

    free(q);
    free(k);
    free(v);
    free(out);
    free(lse);
    free(ws);
    return 0;
}
