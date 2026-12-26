/* FlashAttention-2 Tiled Multi-Head Causal Backward Pass Benchmark (C99 Reference).
 *
 * Complexity: O(n^2) in sequence length per head/layer (tiled with O(N) HBM memory, no N x N materialization).
 * Workload:   Multi-head causal FlashAttention-2 forward + backward pass (Dao 2023 Algorithms 1 & 2):
 *             - Forward: outer-Q / inner-KV tiling (BR=16, BC=16), causal upper-triangle tile skipping,
 *               online safe softmax with deferred output rescaling, exact LogSumExp L_i = m_i + ln(l_i).
 *             - Backward: D_i = rowsum(dO_i * O_i) precomputation, outer-KV / inner-Q tiling, causal
 *               lower-triangle tile skipping, on-the-fly P_ij = exp(S_ij - L_i) recomputation from L_i,
 *               exact dQ, dK, dV gradient accumulation, and unfused O(n^2) reference verification.
 * Parity:     Strict IEEE-754 bit-exact f64 parity with Pure-Zed (pure-f64 exp/ln, identical eval order).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    N_HEADS = 4,
    SEQ_LEN = 128,
    HEAD_DIM = 64,
    BR = 16,
    BC = 16,
    N_Q_TILES = SEQ_LEN / BR,
    N_KV_TILES = SEQ_LEN / BC,
    HEAD_ELEMS = SEQ_LEN * HEAD_DIM,
    TENSOR_ELEMS = N_HEADS * HEAD_ELEMS,
    LSE_ELEMS = N_HEADS * SEQ_LEN,
    LAYERS_PER_SCALE = 2,
    TILE_SP_LEN = BR * BC,
    TILE_Q_LEN = BR * HEAD_DIM,
    TILE_KV_LEN = BC * HEAD_DIM
};

static const double INV_SQRT_D = 0.125; /* 1.0 / sqrt(64.0), exact IEEE-754 */
static const double GRAD_LR = 0.015625; /* 1.0 / 64.0, exact IEEE-754 */
static const double NEG_INF = -1.0e30;
static const double LN2_VAL = 0.69314718055994530942;
static const double SQRT2_VAL = 1.41421356237309504880;
static const double SQRT_HALF_VAL = 0.70710678118654752440;
static const double ERR_TOL = 1.0e-11;
static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

typedef struct {
    int64_t fwd_tiles;
    int64_t bwd_tiles;
    int64_t skipped_tiles;
    double sum_dq_sq;
    double sum_dk_sq;
    double sum_dv_sq;
    double sum_lse;
    double max_dq_err;
    double max_dk_err;
    double max_dv_err;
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

static double dot_row(const double *a, int a_off, const double *b, int b_off) {
    double s = 0.0;
    for (int d = 0; d < HEAD_DIM; ++d) {
        s = s + a[a_off + d] * b[b_off + d];
    }
    return s;
}

static void init_tensors(double *q, double *k, double *v, double *do_buf) {
    int64_t s = 13370042LL;
    for (int h = 0; h < N_HEADS; ++h) {
        double h_bias = 0.02 * (double)(h - 1);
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
                s = lcg_next(s);
                double dov = (double)((s % 2001) - 1000) * 0.0005 + 0.5 * pos_mod;
                q[row_off + d] = qv;
                k[row_off + d] = kv;
                v[row_off + d] = vv;
                do_buf[row_off + d] = dov;
            }
        }
    }
}

static void flash_attn2_fwd_q_tile(
    const double *q,
    const double *k,
    const double *v,
    double *out,
    double *lse,
    double *s_tile,
    double *o_tile,
    double *m_tile,
    double *l_tile,
    int h,
    int tr,
    int64_t *fwd_tiles,
    int64_t *skipped_tiles
) {
    int h_off = h * HEAD_ELEMS;
    int q_start = tr * BR;
    int q_end = q_start + BR;

    for (int i = 0; i < TILE_Q_LEN; ++i) {
        o_tile[i] = 0.0;
    }
    for (int qi = 0; qi < BR; ++qi) {
        m_tile[qi] = NEG_INF;
        l_tile[qi] = 0.0;
    }

    for (int tc = 0; tc < N_KV_TILES; ++tc) {
        int k_start = tc * BC;
        if (k_start >= q_end) {
            *skipped_tiles += 1;
            continue;
        }
        *fwd_tiles += 1;

        for (int qi = 0; qi < BR; ++qi) {
            int q_pos = q_start + qi;
            int q_row = h_off + q_pos * HEAD_DIM;
            double row_max = NEG_INF;
            for (int kj = 0; kj < BC; ++kj) {
                int k_pos = k_start + kj;
                double sc = NEG_INF;
                if (k_pos <= q_pos) {
                    sc = dot_row(q, q_row, k, h_off + k_pos * HEAD_DIM) * INV_SQRT_D;
                }
                s_tile[qi * BC + kj] = sc;
                if (sc > row_max) {
                    row_max = sc;
                }
            }

            double m_old = m_tile[qi];
            double m_new = (row_max > m_old) ? row_max : m_old;
            double alpha = (m_old > -1.0e20) ? fast_exp(m_old - m_new) : 0.0;

            double row_sum = 0.0;
            for (int kj = 0; kj < BC; ++kj) {
                int k_pos = k_start + kj;
                double p = 0.0;
                if (k_pos <= q_pos) {
                    p = fast_exp(s_tile[qi * BC + kj] - m_new);
                }
                s_tile[qi * BC + kj] = p;
                row_sum = row_sum + p;
            }

            m_tile[qi] = m_new;
            l_tile[qi] = l_tile[qi] * alpha + row_sum;

            int o_row = qi * HEAD_DIM;
            for (int d = 0; d < HEAD_DIM; ++d) {
                o_tile[o_row + d] = o_tile[o_row + d] * alpha;
            }
            for (int kj = 0; kj < BC; ++kj) {
                int k_pos = k_start + kj;
                if (k_pos <= q_pos) {
                    double p = s_tile[qi * BC + kj];
                    int v_row = h_off + k_pos * HEAD_DIM;
                    for (int d = 0; d < HEAD_DIM; ++d) {
                        o_tile[o_row + d] = o_tile[o_row + d] + p * v[v_row + d];
                    }
                }
            }
        }
    }

    int lse_off = h * SEQ_LEN;
    for (int qi = 0; qi < BR; ++qi) {
        int q_pos = q_start + qi;
        double inv_l = 1.0 / l_tile[qi];
        int o_row = qi * HEAD_DIM;
        int out_row = h_off + q_pos * HEAD_DIM;
        for (int d = 0; d < HEAD_DIM; ++d) {
            out[out_row + d] = o_tile[o_row + d] * inv_l;
        }
        lse[lse_off + q_pos] = m_tile[qi] + fast_ln(l_tile[qi]);
    }
}

static void compute_delta_head(const double *do_buf, const double *out, double *delta, int h) {
    int h_off = h * HEAD_ELEMS;
    int d_off = h * SEQ_LEN;
    for (int t = 0; t < SEQ_LEN; ++t) {
        int row = h_off + t * HEAD_DIM;
        delta[d_off + t] = dot_row(do_buf, row, out, row);
    }
}

static void flash_attn2_bwd_kv_tile(
    const double *q,
    const double *k,
    const double *v,
    const double *do_buf,
    const double *lse,
    const double *delta,
    double *dq,
    double *dk,
    double *dv,
    double *p_tile,
    double *ds_tile,
    double *dk_tile,
    double *dv_tile,
    int h,
    int tc,
    int64_t *bwd_tiles,
    int64_t *skipped_tiles
) {
    int h_off = h * HEAD_ELEMS;
    int lse_off = h * SEQ_LEN;
    int k_start = tc * BC;

    for (int i = 0; i < TILE_KV_LEN; ++i) {
        dk_tile[i] = 0.0;
        dv_tile[i] = 0.0;
    }

    for (int tr = 0; tr < N_Q_TILES; ++tr) {
        int q_start = tr * BR;
        int q_end = q_start + BR;
        if (q_end <= k_start) {
            *skipped_tiles += 1;
            continue;
        }
        *bwd_tiles += 1;

        /* Recompute P_ij = exp(S_ij - L_i) and dS_ij = P_ij * (dP_ij - D_i) */
        for (int qi = 0; qi < BR; ++qi) {
            int q_pos = q_start + qi;
            int q_row = h_off + q_pos * HEAD_DIM;
            double l_i = lse[lse_off + q_pos];
            double d_i = delta[lse_off + q_pos];
            for (int kj = 0; kj < BC; ++kj) {
                int k_pos = k_start + kj;
                int tidx = qi * BC + kj;
                if (k_pos <= q_pos) {
                    int k_row = h_off + k_pos * HEAD_DIM;
                    double s_val = dot_row(q, q_row, k, k_row) * INV_SQRT_D;
                    double p_val = fast_exp(s_val - l_i);
                    double dp_val = dot_row(do_buf, q_row, v, k_row);
                    p_tile[tidx] = p_val;
                    ds_tile[tidx] = p_val * (dp_val - d_i);
                } else {
                    p_tile[tidx] = 0.0;
                    ds_tile[tidx] = 0.0;
                }
            }
        }

        /* Accumulate dV_j += P_ij^T * dO_i */
        for (int kj = 0; kj < BC; ++kj) {
            int k_pos = k_start + kj;
            int dv_row = kj * HEAD_DIM;
            for (int qi = 0; qi < BR; ++qi) {
                int q_pos = q_start + qi;
                if (k_pos <= q_pos) {
                    double p_val = p_tile[qi * BC + kj];
                    int do_row = h_off + q_pos * HEAD_DIM;
                    for (int d = 0; d < HEAD_DIM; ++d) {
                        dv_tile[dv_row + d] = dv_tile[dv_row + d] + p_val * do_buf[do_row + d];
                    }
                }
            }
        }

        /* Accumulate dQ_i += (1/sqrt(d)) * dS_ij * K_j */
        for (int qi = 0; qi < BR; ++qi) {
            int q_pos = q_start + qi;
            int dq_row = h_off + q_pos * HEAD_DIM;
            for (int kj = 0; kj < BC; ++kj) {
                int k_pos = k_start + kj;
                if (k_pos <= q_pos) {
                    double ds_s = ds_tile[qi * BC + kj] * INV_SQRT_D;
                    int k_row = h_off + k_pos * HEAD_DIM;
                    for (int d = 0; d < HEAD_DIM; ++d) {
                        dq[dq_row + d] = dq[dq_row + d] + ds_s * k[k_row + d];
                    }
                }
            }
        }

        /* Accumulate dK_j += (1/sqrt(d)) * dS_ij^T * Q_i */
        for (int kj = 0; kj < BC; ++kj) {
            int k_pos = k_start + kj;
            int dk_row = kj * HEAD_DIM;
            for (int qi = 0; qi < BR; ++qi) {
                int q_pos = q_start + qi;
                if (k_pos <= q_pos) {
                    double ds_s = ds_tile[qi * BC + kj] * INV_SQRT_D;
                    int q_row = h_off + q_pos * HEAD_DIM;
                    for (int d = 0; d < HEAD_DIM; ++d) {
                        dk_tile[dk_row + d] = dk_tile[dk_row + d] + ds_s * q[q_row + d];
                    }
                }
            }
        }
    }

    int kv_out = h_off + k_start * HEAD_DIM;
    for (int i = 0; i < TILE_KV_LEN; ++i) {
        dk[kv_out + i] = dk_tile[i];
        dv[kv_out + i] = dv_tile[i];
    }
}

static void verify_unfused_head(
    const double *q,
    const double *k,
    const double *v,
    const double *do_buf,
    const double *dq,
    const double *dk,
    const double *dv,
    int h,
    double *p_ref,
    double *ds_ref,
    double *dq_ref,
    double *dk_ref,
    double *dv_ref,
    double *max_dq_err,
    double *max_dk_err,
    double *max_dv_err
) {
    int h_off = h * HEAD_ELEMS;

    for (int i = 0; i < HEAD_ELEMS; ++i) {
        dq_ref[i] = 0.0;
        dk_ref[i] = 0.0;
        dv_ref[i] = 0.0;
    }

    /* Full O(N^2) unfused forward softmax + D_i + dS_ref */
    for (int i = 0; i < SEQ_LEN; ++i) {
        int q_row = h_off + i * HEAD_DIM;
        double m = NEG_INF;
        for (int j = 0; j <= i; ++j) {
            double sc = dot_row(q, q_row, k, h_off + j * HEAD_DIM) * INV_SQRT_D;
            p_ref[i * SEQ_LEN + j] = sc;
            if (sc > m) {
                m = sc;
            }
        }
        double sum_e = 0.0;
        for (int j = 0; j <= i; ++j) {
            double e = fast_exp(p_ref[i * SEQ_LEN + j] - m);
            p_ref[i * SEQ_LEN + j] = e;
            sum_e = sum_e + e;
        }
        double inv_s = 1.0 / sum_e;
        for (int j = 0; j <= i; ++j) {
            p_ref[i * SEQ_LEN + j] = p_ref[i * SEQ_LEN + j] * inv_s;
        }
        for (int j = i + 1; j < SEQ_LEN; ++j) {
            p_ref[i * SEQ_LEN + j] = 0.0;
        }

        double d_i = 0.0;
        for (int d = 0; d < HEAD_DIM; ++d) {
            double o_id = 0.0;
            for (int j = 0; j <= i; ++j) {
                o_id = o_id + p_ref[i * SEQ_LEN + j] * v[h_off + j * HEAD_DIM + d];
            }
            d_i = d_i + do_buf[q_row + d] * o_id;
        }

        for (int j = 0; j <= i; ++j) {
            double dp = dot_row(do_buf, q_row, v, h_off + j * HEAD_DIM);
            ds_ref[i * SEQ_LEN + j] = p_ref[i * SEQ_LEN + j] * (dp - d_i);
        }
        for (int j = i + 1; j < SEQ_LEN; ++j) {
            ds_ref[i * SEQ_LEN + j] = 0.0;
        }
    }

    /* Reference dQ, dK, dV */
    for (int i = 0; i < SEQ_LEN; ++i) {
        for (int j = 0; j <= i; ++j) {
            double p_ij = p_ref[i * SEQ_LEN + j];
            double ds_s = ds_ref[i * SEQ_LEN + j] * INV_SQRT_D;
            int q_row = h_off + i * HEAD_DIM;
            int k_row = h_off + j * HEAD_DIM;
            for (int d = 0; d < HEAD_DIM; ++d) {
                dv_ref[j * HEAD_DIM + d] = dv_ref[j * HEAD_DIM + d] + p_ij * do_buf[q_row + d];
                dq_ref[i * HEAD_DIM + d] = dq_ref[i * HEAD_DIM + d] + ds_s * k[k_row + d];
                dk_ref[j * HEAD_DIM + d] = dk_ref[j * HEAD_DIM + d] + ds_s * q[q_row + d];
            }
        }
    }

    for (int i = 0; i < HEAD_ELEMS; ++i) {
        double eq = fabs_d(dq[h_off + i] - dq_ref[i]);
        double ek = fabs_d(dk[h_off + i] - dk_ref[i]);
        double ev = fabs_d(dv[h_off + i] - dv_ref[i]);
        if (eq > *max_dq_err) *max_dq_err = eq;
        if (ek > *max_dk_err) *max_dk_err = ek;
        if (ev > *max_dv_err) *max_dv_err = ev;
    }
}

static void step_update(
    double *q,
    double *k,
    double *v,
    double *do_buf,
    const double *out,
    const double *dq,
    const double *dk,
    const double *dv
) {
    for (int i = 0; i < TENSOR_ELEMS; ++i) {
        q[i] = q[i] - GRAD_LR * dq[i];
        k[i] = k[i] - GRAD_LR * dk[i];
        v[i] = v[i] - GRAD_LR * dv[i];
        do_buf[i] = 0.875 * do_buf[i] + 0.125 * out[i];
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

static int parse_scale_args(int argc, char **argv) {
    for (int i = 1; i + 1 < argc; ++i) {
        if (strcmp(argv[i], "--scale") == 0) {
            return parse_pos_int(argv[i + 1], 1);
        }
    }
    if (argc > 1) {
        return parse_pos_int(argv[1], 1);
    }
    return 1;
}

int main(int argc, char **argv) {
    int scale = parse_scale_args(argc, argv);
    int n_layers = LAYERS_PER_SCALE * scale;

    double *q = (double *)calloc((size_t)TENSOR_ELEMS, sizeof(double));
    double *k = (double *)calloc((size_t)TENSOR_ELEMS, sizeof(double));
    double *v = (double *)calloc((size_t)TENSOR_ELEMS, sizeof(double));
    double *do_buf = (double *)calloc((size_t)TENSOR_ELEMS, sizeof(double));
    double *out = (double *)calloc((size_t)TENSOR_ELEMS, sizeof(double));
    double *dq = (double *)calloc((size_t)TENSOR_ELEMS, sizeof(double));
    double *dk = (double *)calloc((size_t)TENSOR_ELEMS, sizeof(double));
    double *dv = (double *)calloc((size_t)TENSOR_ELEMS, sizeof(double));
    double *lse = (double *)calloc((size_t)LSE_ELEMS, sizeof(double));
    double *delta = (double *)calloc((size_t)LSE_ELEMS, sizeof(double));
    double *s_tile = (double *)calloc((size_t)TILE_SP_LEN, sizeof(double));
    double *ds_tile = (double *)calloc((size_t)TILE_SP_LEN, sizeof(double));
    double *o_tile = (double *)calloc((size_t)TILE_Q_LEN, sizeof(double));
    double *dk_tile = (double *)calloc((size_t)TILE_KV_LEN, sizeof(double));
    double *dv_tile = (double *)calloc((size_t)TILE_KV_LEN, sizeof(double));
    double *m_tile = (double *)calloc((size_t)BR, sizeof(double));
    double *l_tile = (double *)calloc((size_t)BR, sizeof(double));
    double *p_ref = (double *)calloc((size_t)(SEQ_LEN * SEQ_LEN), sizeof(double));
    double *ds_ref = (double *)calloc((size_t)(SEQ_LEN * SEQ_LEN), sizeof(double));
    double *dq_ref = (double *)calloc((size_t)HEAD_ELEMS, sizeof(double));
    double *dk_ref = (double *)calloc((size_t)HEAD_ELEMS, sizeof(double));
    double *dv_ref = (double *)calloc((size_t)HEAD_ELEMS, sizeof(double));

    if (!q || !k || !v || !do_buf || !out || !dq || !dk || !dv || !lse || !delta || !s_tile || !ds_tile ||
        !o_tile || !dk_tile || !dv_tile || !m_tile || !l_tile || !p_ref || !ds_ref || !dq_ref || !dk_ref ||
        !dv_ref) {
        return 1;
    }

    init_tensors(q, k, v, do_buf);

    Stats st;
    st.fwd_tiles = 0;
    st.bwd_tiles = 0;
    st.skipped_tiles = 0;
    st.sum_dq_sq = 0.0;
    st.sum_dk_sq = 0.0;
    st.sum_dv_sq = 0.0;
    st.sum_lse = 0.0;
    st.max_dq_err = 0.0;
    st.max_dk_err = 0.0;
    st.max_dv_err = 0.0;
    st.fnv64 = FNV64_OFFSET;

    for (int layer = 0; layer < n_layers; ++layer) {
        for (int i = 0; i < TENSOR_ELEMS; ++i) {
            dq[i] = 0.0;
            dk[i] = 0.0;
            dv[i] = 0.0;
        }
        for (int h = 0; h < N_HEADS; ++h) {
            for (int tr = 0; tr < N_Q_TILES; ++tr) {
                flash_attn2_fwd_q_tile(
                    q, k, v, out, lse, s_tile, o_tile, m_tile, l_tile, h, tr, &st.fwd_tiles,
                    &st.skipped_tiles
                );
            }
            compute_delta_head(do_buf, out, delta, h);
            for (int tc = 0; tc < N_KV_TILES; ++tc) {
                flash_attn2_bwd_kv_tile(
                    q, k, v, do_buf, lse, delta, dq, dk, dv, s_tile, ds_tile, dk_tile, dv_tile, h, tc,
                    &st.bwd_tiles, &st.skipped_tiles
                );
            }
        }

        int probe_h = layer % N_HEADS;
        verify_unfused_head(
            q, k, v, do_buf, dq, dk, dv, probe_h, p_ref, ds_ref, dq_ref, dk_ref, dv_ref, &st.max_dq_err,
            &st.max_dk_err, &st.max_dv_err
        );

        double dq_sq = 0.0;
        double dk_sq = 0.0;
        double dv_sq = 0.0;
        for (int i = 0; i < TENSOR_ELEMS; ++i) {
            dq_sq = dq_sq + dq[i] * dq[i];
            dk_sq = dk_sq + dk[i] * dk[i];
            dv_sq = dv_sq + dv[i] * dv[i];
        }
        double lse_s = 0.0;
        for (int i = 0; i < LSE_ELEMS; ++i) {
            lse_s = lse_s + lse[i];
        }
        st.sum_dq_sq = st.sum_dq_sq + dq_sq;
        st.sum_dk_sq = st.sum_dk_sq + dk_sq;
        st.sum_dv_sq = st.sum_dv_sq + dv_sq;
        st.sum_lse = st.sum_lse + lse_s;
        st.fnv64 = fnv64_range(st.fnv64, dq, TENSOR_ELEMS);
        st.fnv64 = fnv64_range(st.fnv64, dk, TENSOR_ELEMS);
        st.fnv64 = fnv64_range(st.fnv64, dv, TENSOR_ELEMS);
        st.fnv64 = fnv64_range(st.fnv64, lse, LSE_ELEMS);

        if (layer + 1 < n_layers) {
            step_update(q, k, v, do_buf, out, dq, dk, dv);
        }
    }

    int ok = (st.max_dq_err < ERR_TOL && st.max_dk_err < ERR_TOL && st.max_dv_err < ERR_TOL) ? 1 : 0;

    printf(
        "ml_flash_attn_bwd_tiled scale=%d complexity=O(n^2) layers=%d heads=%d seq=%d d=%d br=%d bc=%d"
        " fwd_tiles=%lld bwd_tiles=%lld skipped=%lld\n",
        scale,
        n_layers,
        N_HEADS,
        SEQ_LEN,
        HEAD_DIM,
        BR,
        BC,
        (long long)st.fwd_tiles,
        (long long)st.bwd_tiles,
        (long long)st.skipped_tiles
    );
    printf(
        "stats dq_sq_e6=%lld dk_sq_e6=%lld dv_sq_e6=%lld lse_e6=%lld"
        " err_dq_e15=%lld err_dk_e15=%lld err_dv_e15=%lld ok=%d fnv64=%016llx\n",
        (long long)round_i64(st.sum_dq_sq * 1.0e6),
        (long long)round_i64(st.sum_dk_sq * 1.0e6),
        (long long)round_i64(st.sum_dv_sq * 1.0e6),
        (long long)round_i64(st.sum_lse * 1.0e6),
        (long long)round_i64(st.max_dq_err * 1.0e15),
        (long long)round_i64(st.max_dk_err * 1.0e15),
        (long long)round_i64(st.max_dv_err * 1.0e15),
        ok,
        (unsigned long long)st.fnv64
    );

    free(q);
    free(k);
    free(v);
    free(do_buf);
    free(out);
    free(dq);
    free(dk);
    free(dv);
    free(lse);
    free(delta);
    free(s_tile);
    free(ds_tile);
    free(o_tile);
    free(dk_tile);
    free(dv_tile);
    free(m_tile);
    free(l_tile);
    free(p_ref);
    free(ds_ref);
    free(dq_ref);
    free(dk_ref);
    free(dv_ref);
    return ok ? 0 : 1;
}
