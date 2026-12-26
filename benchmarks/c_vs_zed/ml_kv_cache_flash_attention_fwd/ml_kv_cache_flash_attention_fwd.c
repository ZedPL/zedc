/*
 * Tiled Online-Softmax FlashAttention Causal Forward Pass with RoPE & KV Cache (C99 Reference).
 *
 * Self-contained deterministic multi-head self-attention forward benchmark:
 *   - Sequence length seq=256, heads=4, head_dim=32 (d_model=128), tile block=32 (8x8 tiles)
 *   - Precomputed RoPE rotary positional embeddings (base=10000) applied to Q and K_cache
 *   - Pre-attention RMSNorm + Q/K/V linear projections into head-major KV cache [H, S, D]
 *   - FlashAttention-style tiled online-softmax causal forward pass with causal tile skipping
 *   - Output projection + scaled residual update across layers (8 layers per scale)
 *   - Exact online-softmax vs untiled causal attention spot-check + RoPE norm-preservation check
 *   - Bit-exact IEEE-754 f64 FNV-1a checksum matching ml_kv_cache_flash_attention_fwd.zed.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    SEQ_LEN = 256,
    N_HEADS = 4,
    HEAD_DIM = 32,
    HALF_DIM = 16,
    D_MODEL = 128,
    BLOCK_SIZE = 32,
    N_BLOCKS = 8,
    LAYERS_PER_SCALE = 8,
    TENSOR_LEN = 32768, /* SEQ_LEN * D_MODEL = N_HEADS * SEQ_LEN * HEAD_DIM */
    PROJ_LEN = 16384,   /* D_MODEL * D_MODEL */
    ROPE_LEN = 4096,    /* SEQ_LEN * HALF_DIM */
    LSE_LEN = 1024,     /* N_HEADS * SEQ_LEN */
    TILE_O_LEN = 1024,  /* BLOCK_SIZE * HEAD_DIM */
    LCG_MASK = 2147483647
};

static const double RMS_EPS = 1.0e-5;
static const double ROPE_BASE = 10000.0;
static const double NEG_INF = -1.0e30;
static const double RESID_SCALE = 0.25;
static const double PI_VAL = 3.141592653589793;
static const double TWO_PI = 6.283185307179586;
static const double HALF_PI = 1.5707963267948966;
static const double INV_TWO_PI = 0.15915494309189535;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

static int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? (x + 0.5) : (x - 0.5));
}

static double fabs_d(double x) {
    return x < 0.0 ? (0.0 - x) : x;
}

static int64_t lcg_next(int64_t s) {
    return ((s & (int64_t)LCG_MASK) * 1103515245LL + 12345LL) & (int64_t)LCG_MASK;
}

static double lcg_uniform(int64_t s, double amp) {
    return ((double)(s & (int64_t)LCG_MASK) / 2147483648.0 * 2.0 - 1.0) * amp;
}

static double fast_exp(double x) {
    if (x < -300.0) {
        return 0.0;
    }
    if (x > 300.0) {
        return 1.0e130;
    }
    int64_t k = round_i64(x * 1.4426950408889634);
    double r = x - (double)k * (2977044471.0 / 4294967296.0) - (double)k * 1.9082149292705877e-10;
    double p1 =
        1.0 / 362880.0 + r * (1.0 / 3628800.0 + r * (1.0 / 39916800.0 + r * (1.0 / 479001600.0)));
    double p2 = 1.0 / 120.0 + r * (1.0 / 720.0 + r * (1.0 / 5040.0 + r * (1.0 / 40320.0 + r * p1)));
    double p = 1.0 + r * (1.0 + r * (0.5 + r * (1.0 / 6.0 + r * (1.0 / 24.0 + r * p2))));
    int64_t e = k >= 0 ? k : -k;
    double base = k >= 0 ? 2.0 : 0.5;
    double acc = 1.0;
    while (e > 0) {
        if ((e & 1LL) != 0) {
            acc *= base;
        }
        e >>= 1;
        if (e > 0) {
            base *= base;
        }
    }
    return p * acc;
}

static double fast_log(double x) {
    if (x <= 1.0e-300) {
        return -690.7755278982137;
    }
    double m = x;
    int64_t e = 0;
    while (m >= 2.0) {
        m *= 0.5;
        e++;
    }
    while (m < 1.0) {
        m *= 2.0;
        e--;
    }
    double t = (m - 1.0) / (m + 1.0);
    double t2 = t * t;
    double p1 = 1.0 / 9.0 + t2 * (1.0 / 11.0 + t2 / 13.0);
    double poly = 1.0 + t2 * (1.0 / 3.0 + t2 * (1.0 / 5.0 + t2 * (1.0 / 7.0 + t2 * p1)));
    return 2.0 * t * poly + (double)e * 0.6931471805599453;
}

static double fast_sin(double angle) {
    int64_t k = round_i64(angle * INV_TWO_PI);
    double r = angle - (double)k * TWO_PI;
    double x = r;
    if (r > HALF_PI) {
        x = PI_VAL - r;
    } else if (r < -HALF_PI) {
        x = -PI_VAL - r;
    }
    double x2 = x * x;
    double p0 = -1.0 / 1307674368000.0 + x2 / 355687428096000.0;
    double p1 = 1.0 / 362880.0 + x2 * (-1.0 / 39916800.0 + x2 * (1.0 / 6227020800.0 + x2 * p0));
    double p = 1.0 + x2 * (-1.0 / 6.0 + x2 * (1.0 / 120.0 + x2 * (-1.0 / 5040.0 + x2 * p1)));
    return x * p;
}

static double fast_cos(double angle) {
    int64_t k = round_i64(angle * INV_TWO_PI);
    double r = angle - (double)k * TWO_PI;
    double x = r;
    double sign = 1.0;
    if (r > HALF_PI) {
        x = PI_VAL - r;
        sign = -1.0;
    } else if (r < -HALF_PI) {
        x = -PI_VAL - r;
        sign = -1.0;
    }
    double x2 = x * x;
    double p0 = -1.0 / 87178291200.0 + x2 / 20922789888000.0;
    double p1 = 1.0 / 40320.0 + x2 * (-1.0 / 3628800.0 + x2 * (1.0 / 479001600.0 + x2 * p0));
    double p = 1.0 + x2 * (-0.5 + x2 * (1.0 / 24.0 + x2 * (-1.0 / 720.0 + x2 * p1)));
    return sign * p;
}

static Hash64 fnv64_mix(Hash64 h, uint32_t whi, uint32_t wlo) {
    uint64_t xlo = (uint64_t)(h.lo ^ wlo);
    uint64_t xhi = (uint64_t)(h.hi ^ whi);
    uint64_t plo = xlo * 435ULL;
    uint64_t nhi = (xhi * 435ULL + (xlo & 0xFFFFFFULL) * 256ULL + (plo >> 32)) & 0xFFFFFFFFULL;
    Hash64 out = {(uint32_t)nhi, (uint32_t)(plo & 0xFFFFFFFFULL)};
    return out;
}

static Hash64 fnv64_f64_bits(Hash64 h, double x) {
    double ax = fabs_d(x);
    int small = (ax < 0.0009765625 && ax > 0.0);
    double m = small ? (ax * 1024.0) : ax;
    int64_t e = small ? 1013 : 1023;
    while (m >= 2.0 && e < 2046) {
        m *= 0.5;
        e++;
    }
    while (m > 0.0 && m < 1.0 && e > 0) {
        m *= 2.0;
        e--;
    }
    double t = (e > 0 ? (m - 1.0) : (m * 0.5)) * 1048576.0;
    uint32_t mhi = (uint32_t)((int64_t)t & 1048575LL);
    uint32_t whi = 0U;
    uint32_t wlo = 0U;
    if (x != 0.0) {
        whi = (x < 0.0 ? 2147483648U : 0U) + (uint32_t)e * 1048576U + mhi;
        wlo = (uint32_t)((int64_t)((t - (double)mhi) * 4294967296.0) & 0xFFFFFFFFLL);
    }
    return fnv64_mix(h, whi, wlo);
}

static Hash64 fnv64_i64(Hash64 h, int64_t v) {
    uint64_t u = (uint64_t)v;
    return fnv64_mix(h, (uint32_t)((u >> 32) & 0xFFFFFFFFULL), (uint32_t)(u & 0xFFFFFFFFULL));
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !*s) {
        return def_val;
    }
    int64_t acc = 0;
    for (const char *p = s; *p; p++) {
        if (*p < '0' || *p > '9') {
            return def_val;
        }
        acc = acc * 10 + (int64_t)(*p - '0');
        if (acc > 1000000) {
            return def_val;
        }
    }
    return acc >= 1 ? (int)acc : def_val;
}

static int parse_cli_scale(int argc, char **argv) {
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            return parse_pos_int(argv[i + 1], 1);
        }
        if (argv[i][0] != '-') {
            return parse_pos_int(argv[i], 1);
        }
    }
    return 1;
}

static void init_rope_tables(double *rope_cos, double *rope_sin) {
    double log_base = fast_log(ROPE_BASE);
    double inv_freq[HALF_DIM];
    for (int p = 0; p < HALF_DIM; p++) {
        inv_freq[p] = fast_exp(-log_base * (double)(2 * p) / (double)HEAD_DIM);
    }
    for (int pos = 0; pos < SEQ_LEN; pos++) {
        int base = pos * HALF_DIM;
        for (int p = 0; p < HALF_DIM; p++) {
            double angle = (double)pos * inv_freq[p];
            rope_cos[base + p] = fast_cos(angle);
            rope_sin[base + p] = fast_sin(angle);
        }
    }
}

static void init_matrix(double *w, int len, int64_t seed, double amp) {
    int64_t s = seed;
    for (int i = 0; i < len; i++) {
        s = lcg_next(s);
        w[i] = lcg_uniform(s, amp);
    }
}

static void init_rms_gain(double *g, int len, int64_t seed) {
    int64_t s = seed;
    for (int i = 0; i < len; i++) {
        s = lcg_next(s);
        g[i] = 1.0 + lcg_uniform(s, 0.05);
    }
}

static void rms_norm(const double *x, const double *g, double *xn) {
    double inv_d = 1.0 / (double)D_MODEL;
    for (int t = 0; t < SEQ_LEN; t++) {
        int row = t * D_MODEL;
        double sum_sq = 0.0;
        for (int d = 0; d < D_MODEL; d++) {
            double v = x[row + d];
            sum_sq += v * v;
        }
        double inv_rms = 1.0 / sqrt(sum_sq * inv_d + RMS_EPS);
        for (int d = 0; d < D_MODEL; d++) {
            xn[row + d] = x[row + d] * inv_rms * g[d];
        }
    }
}

static void project_qkv_head_major(
    const double *xn,
    const double *wq,
    const double *wk,
    const double *wv,
    double *q,
    double *k_cache,
    double *v_cache
) {
    for (int t = 0; t < SEQ_LEN; t++) {
        int x_row = t * D_MODEL;
        for (int h = 0; h < N_HEADS; h++) {
            int out_base = (h * SEQ_LEN + t) * HEAD_DIM;
            int col_base = h * HEAD_DIM;
            for (int d = 0; d < HEAD_DIM; d++) {
                int w_row = (col_base + d) * D_MODEL;
                double sq = 0.0;
                double sk = 0.0;
                double sv = 0.0;
                for (int c = 0; c < D_MODEL; c++) {
                    double xv = xn[x_row + c];
                    sq += xv * wq[w_row + c];
                    sk += xv * wk[w_row + c];
                    sv += xv * wv[w_row + c];
                }
                q[out_base + d] = sq;
                k_cache[out_base + d] = sk;
                v_cache[out_base + d] = sv;
            }
        }
    }
}

static double apply_rope_inplace(
    double *q,
    double *k_cache,
    const double *rope_cos,
    const double *rope_sin
) {
    double max_drift = 0.0;
    for (int h = 0; h < N_HEADS; h++) {
        for (int pos = 0; pos < SEQ_LEN; pos++) {
            int vec_base = (h * SEQ_LEN + pos) * HEAD_DIM;
            int r_base = pos * HALF_DIM;
            double n_before = 0.0;
            double n_after = 0.0;
            for (int p = 0; p < HALF_DIM; p++) {
                double c = rope_cos[r_base + p];
                double s = rope_sin[r_base + p];
                int i0 = vec_base + 2 * p;
                int i1 = i0 + 1;

                double q0 = q[i0];
                double q1 = q[i1];
                n_before += q0 * q0 + q1 * q1;
                double nq0 = q0 * c - q1 * s;
                double nq1 = q0 * s + q1 * c;
                n_after += nq0 * nq0 + nq1 * nq1;
                q[i0] = nq0;
                q[i1] = nq1;

                double k0 = k_cache[i0];
                double k1 = k_cache[i1];
                k_cache[i0] = k0 * c - k1 * s;
                k_cache[i1] = k0 * s + k1 * c;
            }
            double drift = fabs_d(n_after - n_before);
            if (drift > max_drift) {
                max_drift = drift;
            }
        }
    }
    return max_drift;
}

static void flash_attention_causal_fwd(
    const double *q,
    const double *k_cache,
    const double *v_cache,
    double *attn_out,
    double *lse,
    double *m_tile,
    double *l_tile,
    double *o_tile,
    double *scores
) {
    double inv_sqrt_d = 1.0 / sqrt((double)HEAD_DIM);
    for (int h = 0; h < N_HEADS; h++) {
        int h_off = h * SEQ_LEN * HEAD_DIM;
        int lse_h = h * SEQ_LEN;
        for (int bq = 0; bq < N_BLOCKS; bq++) {
            int q_start = bq * BLOCK_SIZE;
            for (int qi = 0; qi < BLOCK_SIZE; qi++) {
                m_tile[qi] = NEG_INF;
                l_tile[qi] = 0.0;
            }
            for (int idx = 0; idx < TILE_O_LEN; idx++) {
                o_tile[idx] = 0.0;
            }

            /* Causal tile loop: skip bk > bq completely */
            for (int bk = 0; bk <= bq; bk++) {
                int k_start = bk * BLOCK_SIZE;
                for (int qi = 0; qi < BLOCK_SIZE; qi++) {
                    int q_pos = q_start + qi;
                    int q_off = h_off + q_pos * HEAD_DIM;
                    int k_lim = (bk < bq) ? BLOCK_SIZE : (qi + 1);

                    double m_ij = NEG_INF;
                    for (int kj = 0; kj < k_lim; kj++) {
                        int k_off = h_off + (k_start + kj) * HEAD_DIM;
                        double dot = 0.0;
                        for (int d = 0; d < HEAD_DIM; d++) {
                            dot += q[q_off + d] * k_cache[k_off + d];
                        }
                        double sc = dot * inv_sqrt_d;
                        scores[kj] = sc;
                        if (sc > m_ij) {
                            m_ij = sc;
                        }
                    }

                    double m_prev = m_tile[qi];
                    double m_new = m_ij > m_prev ? m_ij : m_prev;
                    double alpha = (m_prev <= NEG_INF * 0.5) ? 0.0 : fast_exp(m_prev - m_new);
                    int o_row = qi * HEAD_DIM;
                    for (int d = 0; d < HEAD_DIM; d++) {
                        o_tile[o_row + d] *= alpha;
                    }

                    double l_ij = 0.0;
                    for (int kj = 0; kj < k_lim; kj++) {
                        double p_ij = fast_exp(scores[kj] - m_new);
                        l_ij += p_ij;
                        int v_off = h_off + (k_start + kj) * HEAD_DIM;
                        for (int d = 0; d < HEAD_DIM; d++) {
                            o_tile[o_row + d] += p_ij * v_cache[v_off + d];
                        }
                    }

                    m_tile[qi] = m_new;
                    l_tile[qi] = l_tile[qi] * alpha + l_ij;
                }
            }

            for (int qi = 0; qi < BLOCK_SIZE; qi++) {
                int q_pos = q_start + qi;
                int out_off = h_off + q_pos * HEAD_DIM;
                int o_row = qi * HEAD_DIM;
                double inv_l = 1.0 / l_tile[qi];
                for (int d = 0; d < HEAD_DIM; d++) {
                    attn_out[out_off + d] = o_tile[o_row + d] * inv_l;
                }
                lse[lse_h + q_pos] = m_tile[qi] + fast_log(l_tile[qi]);
            }
        }
    }
}

static void output_proj_residual(const double *attn_out, const double *wo, double *x) {
    for (int t = 0; t < SEQ_LEN; t++) {
        int x_row = t * D_MODEL;
        for (int out_d = 0; out_d < D_MODEL; out_d++) {
            int w_row = out_d * D_MODEL;
            double acc = 0.0;
            for (int h = 0; h < N_HEADS; h++) {
                int a_off = (h * SEQ_LEN + t) * HEAD_DIM;
                int col_off = h * HEAD_DIM;
                for (int d = 0; d < HEAD_DIM; d++) {
                    acc += attn_out[a_off + d] * wo[w_row + col_off + d];
                }
            }
            x[x_row + out_d] += acc * RESID_SCALE;
        }
    }
}

static double verify_tiled_vs_untiled(
    const double *q,
    const double *k_cache,
    const double *v_cache,
    const double *attn_out
) {
    static const int CHECK_ROWS[8] = {0, 31, 32, 63, 127, 128, 191, 255};
    double inv_sqrt_d = 1.0 / sqrt((double)HEAD_DIM);
    double row_scores[SEQ_LEN];
    double max_err = 0.0;

    for (int ci = 0; ci < 8; ci++) {
        int h = ci % N_HEADS;
        int q_pos = CHECK_ROWS[ci];
        int h_off = h * SEQ_LEN * HEAD_DIM;
        int q_off = h_off + q_pos * HEAD_DIM;

        double rmax = NEG_INF;
        for (int kp = 0; kp <= q_pos; kp++) {
            int k_off = h_off + kp * HEAD_DIM;
            double dot = 0.0;
            for (int d = 0; d < HEAD_DIM; d++) {
                dot += q[q_off + d] * k_cache[k_off + d];
            }
            double sc = dot * inv_sqrt_d;
            row_scores[kp] = sc;
            if (sc > rmax) {
                rmax = sc;
            }
        }

        double denom = 0.0;
        for (int kp = 0; kp <= q_pos; kp++) {
            double e = fast_exp(row_scores[kp] - rmax);
            row_scores[kp] = e;
            denom += e;
        }
        double inv_denom = 1.0 / denom;

        for (int d = 0; d < HEAD_DIM; d++) {
            double ref_v = 0.0;
            for (int kp = 0; kp <= q_pos; kp++) {
                ref_v += row_scores[kp] * v_cache[h_off + kp * HEAD_DIM + d];
            }
            double err = fabs_d(ref_v * inv_denom - attn_out[q_off + d]);
            if (err > max_err) {
                max_err = err;
            }
        }
    }
    return max_err;
}

int main(int argc, char **argv) {
    int scale = parse_cli_scale(argc, argv);
    int total_layers = scale * LAYERS_PER_SCALE;

    double *rope_cos = (double *)calloc((size_t)ROPE_LEN, sizeof(double));
    double *rope_sin = (double *)calloc((size_t)ROPE_LEN, sizeof(double));
    double *x = (double *)calloc((size_t)TENSOR_LEN, sizeof(double));
    double *xn = (double *)calloc((size_t)TENSOR_LEN, sizeof(double));
    double *rms_g = (double *)calloc((size_t)D_MODEL, sizeof(double));
    double *wq = (double *)calloc((size_t)PROJ_LEN, sizeof(double));
    double *wk = (double *)calloc((size_t)PROJ_LEN, sizeof(double));
    double *wv = (double *)calloc((size_t)PROJ_LEN, sizeof(double));
    double *wo = (double *)calloc((size_t)PROJ_LEN, sizeof(double));
    double *q = (double *)calloc((size_t)TENSOR_LEN, sizeof(double));
    double *k_cache = (double *)calloc((size_t)TENSOR_LEN, sizeof(double));
    double *v_cache = (double *)calloc((size_t)TENSOR_LEN, sizeof(double));
    double *attn_out = (double *)calloc((size_t)TENSOR_LEN, sizeof(double));
    double *lse = (double *)calloc((size_t)LSE_LEN, sizeof(double));
    double *m_tile = (double *)calloc((size_t)BLOCK_SIZE, sizeof(double));
    double *l_tile = (double *)calloc((size_t)BLOCK_SIZE, sizeof(double));
    double *o_tile = (double *)calloc((size_t)TILE_O_LEN, sizeof(double));
    double *scores = (double *)calloc((size_t)BLOCK_SIZE, sizeof(double));

    if (!rope_cos || !rope_sin || !x || !xn || !rms_g || !wq || !wk || !wv || !wo || !q || !k_cache
        || !v_cache || !attn_out || !lse || !m_tile || !l_tile || !o_tile || !scores) {
        return 2;
    }

    init_rope_tables(rope_cos, rope_sin);
    double proj_amp = 1.0 / sqrt((double)D_MODEL);
    init_matrix(x, TENSOR_LEN, 135792468LL, 0.5);
    init_rms_gain(rms_g, D_MODEL, 246813579LL);
    init_matrix(wq, PROJ_LEN, 357913579LL, proj_amp);
    init_matrix(wk, PROJ_LEN, 468024680LL, proj_amp);
    init_matrix(wv, PROJ_LEN, 579135791LL, proj_amp);
    init_matrix(wo, PROJ_LEN, 680246802LL, proj_amp);

    double last_rope_drift = 0.0;
    for (int layer = 0; layer < total_layers; layer++) {
        rms_norm(x, rms_g, xn);
        project_qkv_head_major(xn, wq, wk, wv, q, k_cache, v_cache);
        last_rope_drift = apply_rope_inplace(q, k_cache, rope_cos, rope_sin);
        flash_attention_causal_fwd(
            q, k_cache, v_cache, attn_out, lse, m_tile, l_tile, o_tile, scores
        );
        output_proj_residual(attn_out, wo, x);
    }

    double max_tile_err = verify_tiled_vs_untiled(q, k_cache, v_cache, attn_out);

    double lse_sum = 0.0;
    for (int i = 0; i < LSE_LEN; i++) {
        lse_sum += lse[i];
    }
    double lse_mean = lse_sum / (double)LSE_LEN;

    double energy_sum = 0.0;
    for (int i = 0; i < TENSOR_LEN; i++) {
        energy_sum += x[i] * x[i];
    }
    double energy = energy_sum / (double)TENSOR_LEN;

    Hash64 h = {3421674724U, 2216829733U};
    for (int i = 0; i < TENSOR_LEN; i++) {
        h = fnv64_f64_bits(h, x[i]);
    }
    for (int i = 0; i < TENSOR_LEN; i++) {
        h = fnv64_f64_bits(h, k_cache[i]);
    }
    for (int i = 0; i < TENSOR_LEN; i++) {
        h = fnv64_f64_bits(h, v_cache[i]);
    }
    for (int i = 0; i < LSE_LEN; i++) {
        h = fnv64_f64_bits(h, lse[i]);
    }
    h = fnv64_f64_bits(h, lse_mean);
    h = fnv64_f64_bits(h, energy);
    h = fnv64_f64_bits(h, max_tile_err);
    h = fnv64_f64_bits(h, last_rope_drift);
    h = fnv64_i64(h, (int64_t)total_layers);

    int64_t lse_mean_e6 = round_i64(lse_mean * 1.0e6);
    int64_t energy_e6 = round_i64(energy * 1.0e6);
    int64_t tile_err_e12 = round_i64(max_tile_err * 1.0e12);
    int ok = (max_tile_err < 1.0e-11 && last_rope_drift < 1.0e-11 && energy > 0.0) ? 1 : 0;

    printf(
        "ml_kv_cache_flash_attention_fwd scale=%d layers=%d seq=%d heads=%d head_dim=%d block=%d"
        " lse_mean_e6=%lld energy_e6=%lld tile_err_e12=%lld ok=%d checksum=%08x%08x\n",
        scale,
        total_layers,
        SEQ_LEN,
        N_HEADS,
        HEAD_DIM,
        BLOCK_SIZE,
        (long long)lse_mean_e6,
        (long long)energy_e6,
        (long long)tile_err_e12,
        ok,
        h.hi,
        h.lo
    );

    free(rope_cos);
    free(rope_sin);
    free(x);
    free(xn);
    free(rms_g);
    free(wq);
    free(wk);
    free(wv);
    free(wo);
    free(q);
    free(k_cache);
    free(v_cache);
    free(attn_out);
    free(lse);
    free(m_tile);
    free(l_tile);
    free(o_tile);
    free(scores);
    return ok ? 0 : 1;
}
