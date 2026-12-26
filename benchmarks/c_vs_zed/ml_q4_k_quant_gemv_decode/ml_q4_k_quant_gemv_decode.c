/*
 * 4-Bit K-Quant Group-Scaled Matrix-Vector Decode Kernel + RMSNorm + SwiGLU FFN Benchmark (C99).
 *
 * Authentic GGUF Q4_K-style 256-weight super-blocks (8 sub-blocks of 32 weights, 6-bit per-group
 * scales/mins, 4-bit packed nibbles), quantization RMSE verification, fused dequant-GEMV with
 * precomputed group input sums, RMSNorm, SwiGLU FFN, and LM-head greedy decode with bit-exact
 * 64-bit FNV-1a checksums matching the Pure Zed implementation.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    QK_K = 256,
    N_GROUPS = 8,
    GROUP_SZ = 32,
    NIB_WORDS = 32,
    SCM_WORDS = 4,
    N_LAYERS = 4,
    D_MODEL = 256,
    D_FF = 768,
    VOCAB = 256,
    STEPS_PER_SCALE = 24,
    GATE_BLKS = 768,
    UP_BLKS = 768,
    DOWN_BLKS = 768,
    LAYER_BLKS = 2304,
    HEAD_BLKS = 256,
    TOTAL_BLKS = 9472
};

static const double RMS_EPS = 1.0e-5;
static const uint64_t FNV_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV_PRIME = 1099511628211ULL;
static const int64_t INIT_SEED = 1357924681LL;

typedef struct {
    int64_t *q_nib;
    int64_t *q_scm;
    double *q_ddm;
    double *rms_g;
    double *emb;
    double rmse;
} Model;

static inline int64_t lcg_next(int64_t s) {
    return (s * 1664525LL + 1013904223LL) & 4294967295LL;
}

static inline double lcg_unit(int64_t s) {
    return ((double)(s >> 8) / 8388608.0) - 1.0;
}

static inline int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? (x + 0.5) : (x - 0.5));
}

static inline int64_t clamp_i64(int64_t v, int64_t lo, int64_t hi) {
    if (v < lo) return lo;
    if (v > hi) return hi;
    return v;
}

static inline uint64_t fnv64_step(uint64_t h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h ^= (uv >> (k * 8)) & 255ULL;
        h *= FNV_PRIME;
    }
    return h;
}

static inline double pow2_scale(double p, int64_t k) {
    int64_t ak = k >= 0 ? k : -k;
    double s = 1.0;
    if (k >= 0) {
        if ((ak & 1) != 0) s *= 2.0;
        if ((ak & 2) != 0) s *= 4.0;
        if ((ak & 4) != 0) s *= 16.0;
        if ((ak & 8) != 0) s *= 256.0;
        if ((ak & 16) != 0) s *= 65536.0;
    } else {
        if ((ak & 1) != 0) s *= 0.5;
        if ((ak & 2) != 0) s *= 0.25;
        if ((ak & 4) != 0) s *= 0.0625;
        if ((ak & 8) != 0) s *= 0.00390625;
        if ((ak & 16) != 0) s *= 0.0000152587890625;
    }
    return p * s;
}

static inline double fast_exp(double x) {
    double xc = x < -20.0 ? -20.0 : (x > 20.0 ? 20.0 : x);
    int64_t k = round_i64(xc * 1.4426950408889634);
    double r = xc - (double)k * 0.6931471805599453;
    double p = 0.001388888888888889;
    p = 0.008333333333333333 + r * p;
    p = 0.041666666666666664 + r * p;
    p = 0.16666666666666666 + r * p;
    p = 0.5 + r * p;
    p = 1.0 + r * p;
    p = 1.0 + r * p;
    return pow2_scale(p, k);
}

static inline double silu(double x) {
    return x / (1.0 + fast_exp(-x));
}

static void quantize_superblock(
    Model *m,
    int blk,
    double w_scale,
    int64_t *seed_io,
    double *err_sq_io
) {
    double w[QK_K];
    double gs[N_GROUPS];
    double gm[N_GROUPS];
    int64_t s = *seed_io;
    for (int i = 0; i < QK_K; i++) {
        s = lcg_next(s);
        w[i] = lcg_unit(s) * w_scale;
    }
    *seed_io = s;

    double max_s = 0.0;
    double max_m = 0.0;
    for (int g = 0; g < N_GROUPS; g++) {
        int base = g * GROUP_SZ;
        double gmin = w[base];
        double gmax = w[base];
        for (int j = 1; j < GROUP_SZ; j++) {
            double v = w[base + j];
            if (v < gmin) gmin = v;
            if (v > gmax) gmax = v;
        }
        double neg_m = gmin < 0.0 ? -gmin : 0.0;
        double span = gmax + neg_m;
        double sc = span / 15.0;
        gs[g] = sc;
        gm[g] = neg_m;
        if (sc > max_s) max_s = sc;
        if (neg_m > max_m) max_m = neg_m;
    }

    double d = max_s / 63.0;
    double dmin = max_m / 63.0;
    m->q_ddm[blk * 2] = d;
    m->q_ddm[blk * 2 + 1] = dmin;

    double err_sq = *err_sq_io;
    for (int gp = 0; gp < SCM_WORDS; gp++) {
        int64_t packed_scm = 0;
        for (int sub = 0; sub < 2; sub++) {
            int g = gp * 2 + sub;
            int64_t sc = d > 0.0 ? clamp_i64(round_i64(gs[g] / d), 0, 63) : 0;
            int64_t mn = dmin > 0.0 ? clamp_i64(round_i64(gm[g] / dmin), 0, 63) : 0;
            int64_t pair12 = sc | (mn << 6);
            packed_scm |= (sub == 0 ? pair12 : (pair12 << 12));

            double eff_s = d * (double)sc;
            double eff_m = dmin * (double)mn;
            double inv_s = eff_s > 0.0 ? (1.0 / eff_s) : 0.0;
            int wbase = g * GROUP_SZ;
            int nbase = blk * NIB_WORDS + g * 4;
            for (int kw = 0; kw < 4; kw++) {
                int64_t word = 0;
                for (int j = 0; j < 8; j++) {
                    double orig = w[wbase + kw * 8 + j];
                    int64_t q = eff_s > 0.0
                        ? clamp_i64(round_i64((orig + eff_m) * inv_s), 0, 15)
                        : 0;
                    word |= (q << (j * 4));
                    double diff = orig - (eff_s * (double)q - eff_m);
                    err_sq += diff * diff;
                }
                m->q_nib[nbase + kw] = word;
            }
        }
        m->q_scm[blk * SCM_WORDS + gp] = packed_scm;
    }
    *err_sq_io = err_sq;
}

static void init_model(Model *m) {
    m->q_nib = (int64_t *)calloc((size_t)TOTAL_BLKS * NIB_WORDS, sizeof(int64_t));
    m->q_scm = (int64_t *)calloc((size_t)TOTAL_BLKS * SCM_WORDS, sizeof(int64_t));
    m->q_ddm = (double *)calloc((size_t)TOTAL_BLKS * 2, sizeof(double));
    m->rms_g = (double *)calloc((size_t)(N_LAYERS + 1) * D_MODEL, sizeof(double));
    m->emb = (double *)calloc((size_t)VOCAB * D_MODEL, sizeof(double));

    int64_t seed = INIT_SEED;
    double err_sq = 0.0;
    double scale_in = 0.0625;
    double scale_down = 0.036;

    for (int l = 0; l < N_LAYERS; l++) {
        int lbase = l * LAYER_BLKS;
        for (int b = 0; b < GATE_BLKS; b++) {
            quantize_superblock(m, lbase + b, scale_in, &seed, &err_sq);
        }
        for (int b = 0; b < UP_BLKS; b++) {
            quantize_superblock(m, lbase + GATE_BLKS + b, scale_in, &seed, &err_sq);
        }
        for (int b = 0; b < DOWN_BLKS; b++) {
            quantize_superblock(m, lbase + GATE_BLKS + UP_BLKS + b, scale_down, &seed, &err_sq);
        }
    }
    int hbase = N_LAYERS * LAYER_BLKS;
    for (int b = 0; b < HEAD_BLKS; b++) {
        quantize_superblock(m, hbase + b, scale_in, &seed, &err_sq);
    }
    for (int i = 0; i < (N_LAYERS + 1) * D_MODEL; i++) {
        seed = lcg_next(seed);
        m->rms_g[i] = 1.0 + lcg_unit(seed) * 0.15;
    }
    for (int i = 0; i < VOCAB * D_MODEL; i++) {
        seed = lcg_next(seed);
        m->emb[i] = lcg_unit(seed) * 0.5;
    }
    m->rmse = sqrt(err_sq / (double)(TOTAL_BLKS * QK_K));
}

static void rms_norm(const double *x, const double *gamma, int g_off, double *out) {
    double ss = 0.0;
    for (int i = 0; i < D_MODEL; i++) {
        double v = x[i];
        ss += v * v;
    }
    double inv = 1.0 / sqrt(ss / (double)D_MODEL + RMS_EPS);
    for (int i = 0; i < D_MODEL; i++) {
        out[i] = x[i] * inv * gamma[g_off + i];
    }
}

static void compute_group_sums(const double *x, int n_blks_row, double *xsum) {
    int total_g = n_blks_row * N_GROUPS;
    for (int g = 0; g < total_g; g++) {
        int base = g * GROUP_SZ;
        double acc = 0.0;
        for (int j = 0; j < GROUP_SZ; j++) {
            acc += x[base + j];
        }
        xsum[g] = acc;
    }
}

static double q4k_group_dot(const int64_t *q_nib, int nbase, const double *x, int xbase) {
    double qdot = 0.0;
    for (int kw = 0; kw < 4; kw++) {
        int64_t w = q_nib[nbase + kw];
        int xb = xbase + kw * 8;
        qdot += (double)(w & 15) * x[xb];
        qdot += (double)((w >> 4) & 15) * x[xb + 1];
        qdot += (double)((w >> 8) & 15) * x[xb + 2];
        qdot += (double)((w >> 12) & 15) * x[xb + 3];
        qdot += (double)((w >> 16) & 15) * x[xb + 4];
        qdot += (double)((w >> 20) & 15) * x[xb + 5];
        qdot += (double)((w >> 24) & 15) * x[xb + 6];
        qdot += (double)((w >> 28) & 15) * x[xb + 7];
    }
    return qdot;
}

static void q4k_gemv(
    const Model *m,
    int blk_base,
    int n_rows,
    int n_blks_row,
    const double *x,
    const double *xsum,
    double *out
) {
    for (int row = 0; row < n_rows; row++) {
        double acc = 0.0;
        int rblk = blk_base + row * n_blks_row;
        for (int rb = 0; rb < n_blks_row; rb++) {
            int b = rblk + rb;
            double d = m->q_ddm[b * 2];
            double dmin = m->q_ddm[b * 2 + 1];
            int sbase = b * SCM_WORDS;
            int nblk = b * NIB_WORDS;
            for (int gp = 0; gp < SCM_WORDS; gp++) {
                int64_t packed = m->q_scm[sbase + gp];
                int g0 = gp * 2;
                int64_t sc0 = packed & 63;
                int64_t mn0 = (packed >> 6) & 63;
                double qd0 = q4k_group_dot(m->q_nib, nblk + g0 * 4, x, rb * QK_K + g0 * GROUP_SZ);
                acc += (d * (double)sc0) * qd0 - (dmin * (double)mn0) * xsum[rb * N_GROUPS + g0];

                int g1 = g0 + 1;
                int64_t sc1 = (packed >> 12) & 63;
                int64_t mn1 = (packed >> 18) & 63;
                double qd1 = q4k_group_dot(m->q_nib, nblk + g1 * 4, x, rb * QK_K + g1 * GROUP_SZ);
                acc += (d * (double)sc1) * qd1 - (dmin * (double)mn1) * xsum[rb * N_GROUPS + g1];
            }
        }
        out[row] = acc;
    }
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        long v = strtol(argv[1], NULL, 10);
        if (v > 0 && v <= 1000000) scale = (int)v;
    }
    int n_steps = STEPS_PER_SCALE * scale;

    Model m;
    init_model(&m);

    double x[D_MODEL];
    double xn[D_MODEL];
    double xsum_d[N_GROUPS];
    double xsum_ff[3 * N_GROUPS];
    double gate[D_FF];
    double up[D_FF];
    double hid[D_FF];
    double down[D_MODEL];
    double logits[VOCAB];

    int cur_tok = 7;
    for (int i = 0; i < D_MODEL; i++) {
        x[i] = m.emb[cur_tok * D_MODEL + i];
    }

    uint64_t fnv = FNV_OFFSET;
    int64_t tok_sum = 0;
    double top_logit_sum = 0.0;
    double x_norm_sum = 0.0;

    for (int step = 0; step < n_steps; step++) {
        for (int l = 0; l < N_LAYERS; l++) {
            int lbase = l * LAYER_BLKS;
            rms_norm(x, m.rms_g, l * D_MODEL, xn);
            compute_group_sums(xn, 1, xsum_d);
            q4k_gemv(&m, lbase, D_FF, 1, xn, xsum_d, gate);
            q4k_gemv(&m, lbase + GATE_BLKS, D_FF, 1, xn, xsum_d, up);
            for (int i = 0; i < D_FF; i++) {
                hid[i] = silu(gate[i]) * up[i];
            }
            compute_group_sums(hid, 3, xsum_ff);
            q4k_gemv(&m, lbase + GATE_BLKS + UP_BLKS, D_MODEL, 3, hid, xsum_ff, down);
            for (int i = 0; i < D_MODEL; i++) {
                x[i] = x[i] + down[i];
            }
        }
        rms_norm(x, m.rms_g, N_LAYERS * D_MODEL, xn);
        compute_group_sums(xn, 1, xsum_d);
        q4k_gemv(&m, N_LAYERS * LAYER_BLKS, VOCAB, 1, xn, xsum_d, logits);

        int best_tok = 0;
        double best_val = logits[0];
        for (int i = 1; i < VOCAB; i++) {
            if (logits[i] > best_val) {
                best_val = logits[i];
                best_tok = i;
            }
        }
        tok_sum += (int64_t)best_tok;
        top_logit_sum += best_val;
        double norm_sq = 0.0;
        for (int i = 0; i < D_MODEL; i++) {
            norm_sq += x[i] * x[i];
        }
        x_norm_sum += sqrt(norm_sq);

        fnv = fnv64_step(fnv, (int64_t)best_tok);
        fnv = fnv64_step(fnv, round_i64(best_val * 1.0e6));
        for (int i = 0; i < 16; i++) {
            fnv = fnv64_step(fnv, round_i64(logits[i * 16] * 1.0e6));
        }
        cur_tok = best_tok;
        for (int i = 0; i < D_MODEL; i++) {
            x[i] = 0.5 * x[i] + 0.5 * m.emb[cur_tok * D_MODEL + i];
        }
    }

    printf("ml_q4_k_quant_gemv_decode scale=%d steps=%d layers=%d d=%d ff=%d vocab=%d blks=%d\n",
           scale, n_steps, N_LAYERS, D_MODEL, D_FF, VOCAB, TOTAL_BLKS);
    printf("result tok_sum=%lld rmse_e6=%lld top_logit_e6=%lld x_norm_e6=%lld fnv64=%016llx\n",
           (long long)tok_sum,
           (long long)round_i64(m.rmse * 1.0e6),
           (long long)round_i64(top_logit_sum * 1.0e6),
           (long long)round_i64(x_norm_sum * 1.0e6),
           (unsigned long long)fnv);

    free(m.q_nib);
    free(m.q_scm);
    free(m.q_ddm);
    free(m.rms_g);
    free(m.emb);
    return 0;
}
