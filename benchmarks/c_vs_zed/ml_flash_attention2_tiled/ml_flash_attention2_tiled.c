/* FlashAttention-2 Tiled Multi-Head Causal Self-Attention Benchmark (C99 Reference).
 *
 * Workload: Multi-head causal self-attention using the FlashAttention-2 algorithm (Dao 2023):
 *           outer-Q / inner-KV block tiling (BR=32, BC=32), causal upper-triangle tile skipping,
 *           online safe softmax with deferred output normalization (O_tile *= exp(m_old - m_new)),
 *           exact LogSumExp (L_i = m_i + ln(l_i)) epilogue, multi-layer residual feedback, and
 *           exact unfused reference probe verification across N_HEADS=8, SEQ_LEN=256, HEAD_DIM=64.
 * Parity:   Strict IEEE-754 bit-exact f64 parity with Pure-Zed (FP_CONTRACT OFF, pure-f64 exp/ln).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    N_HEADS = 8,
    SEQ_LEN = 256,
    HEAD_DIM = 64,
    BR = 32,
    BC = 32,
    N_Q_TILES = SEQ_LEN / BR,
    N_KV_TILES = SEQ_LEN / BC,
    HEAD_ELEMS = SEQ_LEN * HEAD_DIM,
    TENSOR_ELEMS = N_HEADS * HEAD_ELEMS,
    LSE_ELEMS = N_HEADS * SEQ_LEN,
    LAYERS_PER_SCALE = 4,

    /* Per-tile SRAM workspace offsets (WS_LEN = 3136) */
    WS_SP = 0,
    WS_O = BR * BC,
    WS_M = WS_O + BR * HEAD_DIM,
    WS_L = WS_M + BR,
    WS_LEN = WS_L + BR
};

static const double INV_SQRT_D = 0.125; /* 1.0 / sqrt(64.0), exact IEEE-754 */
static const double NEG_INF = -1.0e30;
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
    double max_probe_err;
    uint64_t fnv64;
} Stats;

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static int64_t round_i64(double x) {
    return (int64_t)((x >= 0.0) ? (x + 0.5) : (x - 0.5));
}

static double fabs_d(double x) {
    return (x < 0.0) ? (0.0 - x) : x;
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
        if ((e & 1) != 0) {
            sc = sc * base;
        }
        e = e >> 1;
        if (e > 0) {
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

static uint64_t fnv64_mix_f64(uint64_t h, double x) {
    uint64_t bits = 0;
    if (x != 0.0) {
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
        double t = ((e > 0) ? (m - 1.0) : (m * 0.5)) * 1048576.0;
        uint64_t mhi = ((uint64_t)(int64_t)t) & 1048575ULL;
        uint64_t whi = ((x < 0.0) ? 2147483648ULL : 0ULL) + (uint64_t)e * 1048576ULL + mhi;
        uint64_t wlo = ((uint64_t)(int64_t)((t - (double)mhi) * 4294967296.0)) & 4294967295ULL;
        bits = (whi << 32) | wlo;
    }
    return (h ^ bits) * FNV64_PRIME;
}

static uint64_t fnv64_range(uint64_t h, const double *a, int len) {
    for (int i = 0; i < len; ++i) {
        h = fnv64_mix_f64(h, a[i]);
    }
    return h;
}

static void init_qkv(double *q, double *k, double *v) {
    int64_t s = 13370001LL;
    for (int h = 0; h < N_HEADS; ++h) {
        double h_bias = 0.02 * (double)(h - 3);
        int h_off = h * HEAD_ELEMS;
        for (int t = 0; t < SEQ_LEN; ++t) {
            double pos_mod = 0.001 * (double)((t & 15) - 7);
            int row_off = h_off + t * HEAD_DIM;
            for (int d = 0; d < HEAD_DIM; ++d) {
                s = lcg_next(s);
                double qv = (double)((s % 2001) - 1000) * 0.0005 + h_bias + pos_mod;
                s = lcg_next(s);
                double kv = (double)((s % 2001) - 1000) * 0.0005 - h_bias + pos_mod;
                s = lcg_next(s);
                double vv = (double)((s % 2001) - 1000) * 0.0005;
                q[row_off + d] = qv;
                k[row_off + d] = kv;
                v[row_off + d] = vv;
            }
        }
    }
}

static void flash_attn2_q_tile(
    const double *q,
    const double *k,
    const double *v,
    double *out,
    double *lse,
    double *ws,
    int h,
    int tr,
    int64_t *tiles_comp,
    int64_t *tiles_skip
) {
    int h_off = h * HEAD_ELEMS;
    int q_start = tr * BR;
    int q_end = q_start + BR;

    /* Initialize per-tile SRAM accumulators: O_tile=0, m_tile=-inf, l_tile=0 */
    for (int i = 0; i < BR * HEAD_DIM; ++i) {
        ws[WS_O + i] = 0.0;
    }
    for (int qi = 0; qi < BR; ++qi) {
        ws[WS_M + qi] = NEG_INF;
        ws[WS_L + qi] = 0.0;
    }

    for (int tc = 0; tc < N_KV_TILES; ++tc) {
        int k_start = tc * BC;
        /* Causal upper-triangle block skip */
        if (k_start >= q_end) {
            *tiles_skip += 1;
            continue;
        }
        *tiles_comp += 1;

        /* Stage A: Tiled S_tile = (Q_tile @ K_tile^T) * inv_sqrt_d with causal bound */
        for (int qi = 0; qi < BR; ++qi) {
            int q_pos = q_start + qi;
            int max_kj = q_pos - k_start + 1;
            if (max_kj > BC) {
                max_kj = BC;
            }
            if (max_kj <= 0) {
                continue;
            }
            int q_row = h_off + q_pos * HEAD_DIM;
            int sp_row = WS_SP + qi * BC;
            for (int kj = 0; kj < max_kj; ++kj) {
                int k_row = h_off + (k_start + kj) * HEAD_DIM;
                double dot = 0.0;
                for (int d = 0; d < HEAD_DIM; ++d) {
                    dot = dot + q[q_row + d] * k[k_row + d];
                }
                ws[sp_row + kj] = dot * INV_SQRT_D;
            }
        }

        /* Stage B: Online safe softmax update + deferred O_tile rescaling */
        for (int qi = 0; qi < BR; ++qi) {
            int q_pos = q_start + qi;
            int max_kj = q_pos - k_start + 1;
            if (max_kj > BC) {
                max_kj = BC;
            }
            if (max_kj <= 0) {
                continue;
            }
            int sp_row = WS_SP + qi * BC;
            double m_blk = NEG_INF;
            for (int kj = 0; kj < max_kj; ++kj) {
                double s_val = ws[sp_row + kj];
                if (s_val > m_blk) {
                    m_blk = s_val;
                }
            }
            double m_prev = ws[WS_M + qi];
            double m_new = (m_prev > m_blk) ? m_prev : m_blk;
            double alpha = fast_exp(m_prev - m_new);
            double l_blk = 0.0;
            for (int kj = 0; kj < max_kj; ++kj) {
                double p_val = fast_exp(ws[sp_row + kj] - m_new);
                ws[sp_row + kj] = p_val;
                l_blk = l_blk + p_val;
            }
            ws[WS_M + qi] = m_new;
            ws[WS_L + qi] = ws[WS_L + qi] * alpha + l_blk;
            int o_row = WS_O + qi * HEAD_DIM;
            for (int d = 0; d < HEAD_DIM; ++d) {
                ws[o_row + d] = ws[o_row + d] * alpha;
            }
        }

        /* Stage C: Tiled O_tile += P_tile @ V_tile */
        for (int qi = 0; qi < BR; ++qi) {
            int q_pos = q_start + qi;
            int max_kj = q_pos - k_start + 1;
            if (max_kj > BC) {
                max_kj = BC;
            }
            if (max_kj <= 0) {
                continue;
            }
            int sp_row = WS_SP + qi * BC;
            int o_row = WS_O + qi * HEAD_DIM;
            for (int kj = 0; kj < max_kj; ++kj) {
                double p_val = ws[sp_row + kj];
                int v_row = h_off + (k_start + kj) * HEAD_DIM;
                for (int d = 0; d < HEAD_DIM; ++d) {
                    ws[o_row + d] = ws[o_row + d] + p_val * v[v_row + d];
                }
            }
        }
    }

    /* Stage D: FlashAttention-2 Epilogue — final 1/l_i normalization & LogSumExp L_i */
    for (int qi = 0; qi < BR; ++qi) {
        int q_pos = q_start + qi;
        double l_val = ws[WS_L + qi];
        double inv_l = 1.0 / l_val;
        int o_src = WS_O + qi * HEAD_DIM;
        int o_dst = h_off + q_pos * HEAD_DIM;
        for (int d = 0; d < HEAD_DIM; ++d) {
            out[o_dst + d] = ws[o_src + d] * inv_l;
        }
        lse[h * SEQ_LEN + q_pos] = ws[WS_M + qi] + fast_ln(l_val);
    }
}

static double verify_probe_row(
    const double *q,
    const double *k,
    const double *v,
    const double *out,
    const double *lse,
    int h,
    int q_pos
) {
    double scores[SEQ_LEN];
    int h_off = h * HEAD_ELEMS;
    int q_row = h_off + q_pos * HEAD_DIM;
    double m_ref = NEG_INF;
    for (int j = 0; j <= q_pos; ++j) {
        int k_row = h_off + j * HEAD_DIM;
        double dot = 0.0;
        for (int d = 0; d < HEAD_DIM; ++d) {
            dot = dot + q[q_row + d] * k[k_row + d];
        }
        double sc = dot * INV_SQRT_D;
        scores[j] = sc;
        if (sc > m_ref) {
            m_ref = sc;
        }
    }
    double l_ref = 0.0;
    for (int j = 0; j <= q_pos; ++j) {
        double e = fast_exp(scores[j] - m_ref);
        scores[j] = e;
        l_ref = l_ref + e;
    }
    double inv_l = 1.0 / l_ref;
    double max_err = fabs_d(lse[h * SEQ_LEN + q_pos] - (m_ref + fast_ln(l_ref)));
    int o_row = h_off + q_pos * HEAD_DIM;
    for (int d = 0; d < HEAD_DIM; ++d) {
        double acc = 0.0;
        for (int j = 0; j <= q_pos; ++j) {
            acc = acc + scores[j] * v[h_off + j * HEAD_DIM + d];
        }
        double err = fabs_d(out[o_row + d] - acc * inv_l);
        if (err > max_err) {
            max_err = err;
        }
    }
    return max_err;
}

static void residual_mix(double *q, double *k, double *v, const double *out) {
    for (int i = 0; i < TENSOR_ELEMS; ++i) {
        double oi = out[i];
        q[i] = 0.75 * q[i] + 0.25 * oi;
        k[i] = 0.875 * k[i] + 0.125 * oi;
        v[i] = 0.875 * v[i] - 0.125 * oi;
    }
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) {
        return def_val;
    }
    int64_t acc = 0;
    for (const char *p = s; *p; ++p) {
        if (*p < '0' || *p > '9' || acc > 100000) {
            return def_val;
        }
        acc = acc * 10 + (*p - '0');
    }
    return (acc > 0 && acc <= 1000000) ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int n_layers = LAYERS_PER_SCALE * scale;

    double *q = (double *)calloc((size_t)TENSOR_ELEMS, sizeof(double));
    double *k = (double *)calloc((size_t)TENSOR_ELEMS, sizeof(double));
    double *v = (double *)calloc((size_t)TENSOR_ELEMS, sizeof(double));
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

    init_qkv(q, k, v);
    Stats st;
    st.tiles_computed = 0;
    st.tiles_skipped = 0;
    st.sum_o_sq = 0.0;
    st.sum_lse = 0.0;
    st.max_probe_err = 0.0;
    st.fnv64 = FNV64_OFFSET;

    for (int layer = 0; layer < n_layers; ++layer) {
        for (int h = 0; h < N_HEADS; ++h) {
            for (int tr = 0; tr < N_Q_TILES; ++tr) {
                flash_attn2_q_tile(
                    q, k, v, out, lse, ws, h, tr, &st.tiles_computed, &st.tiles_skipped
                );
            }
            int probe_pos = (layer * 37 + h * 29 + 19) % SEQ_LEN;
            double perr = verify_probe_row(q, k, v, out, lse, h, probe_pos);
            if (perr > st.max_probe_err) {
                st.max_probe_err = perr;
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
        if (layer + 1 < n_layers) {
            residual_mix(q, k, v, out);
        }
    }

    printf(
        "ml_flash_attention2_tiled scale=%d layers=%d heads=%d seq=%d d=%d br=%d bc=%d"
        " tiles=%lld skipped=%lld\n",
        scale,
        n_layers,
        N_HEADS,
        SEQ_LEN,
        HEAD_DIM,
        BR,
        BC,
        (long long)st.tiles_computed,
        (long long)st.tiles_skipped
    );
    printf(
        "stats o_sq_e6=%lld lse_sum_e6=%lld probe_err_e15=%lld fnv64=%016llx\n",
        (long long)round_i64(st.sum_o_sq * 1.0e6),
        (long long)round_i64(st.sum_lse * 1.0e6),
        (long long)round_i64(st.max_probe_err * 1.0e15),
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
