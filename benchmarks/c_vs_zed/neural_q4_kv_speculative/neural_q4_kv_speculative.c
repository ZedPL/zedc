/*
 * Quantized Q4_0 GEMV + GQA KV-Cache Speculative Decode Verification Benchmark (C99).
 *
 * Implements a 2-layer Q4_0 Target Transformer + 1-layer Q4_0 distilled Draft Transformer
 * with Grouped-Query Attention (8 Q heads, 2 KV heads, head_dim=16), RoPE, RMSNorm,
 * SwiGLU FFN, and Leviathan et al. speculative decoding (K=4 draft lookahead, target
 * verification, residual resampling, bonus token generation, and KV-cache rollback).
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    D_MODEL = 128,
    N_Q_HEADS = 8,
    N_KV_HEADS = 2,
    HEAD_DIM = 16,
    HALF_HD = 8,
    GQA_GROUP = 4,
    KV_DIM = 32,
    D_FF = 256,
    VOCAB = 128,
    N_TGT_LAYERS = 2,
    N_ALL_LAYERS = 3,
    LAYER_BLKS = 4352,
    TGT_LM_BLK = 13056,
    DFT_LM_BLK = 13568,
    TOTAL_BLOCKS = 14080,
    K_DRAFT = 4,
    N_STEPS = 8,
    MAX_SEQ = 48
};

typedef struct {
    double *emb;
    double *rms;
    double *rcos;
    double *rsin;
    double *qs;
    uint32_t *qw;
} Model;

typedef struct {
    double *x;
    double *xb;
    double *tmp;
    double *tmp2;
    double *kc;
    double *vc;
    double *q_probs;
    double *p_probs;
    int64_t *draft_toks;
} InferState;

static int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? (x + 0.5) : (x - 0.5));
}

static int64_t clamp_i(int64_t v, int64_t lo, int64_t hi) {
    return v < lo ? lo : (v > hi ? hi : v);
}

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static double fast_exp(double x) {
    if (x < -300.0) return 0.0;
    if (x > 300.0) return 1.0e130;
    int64_t k = round_i64(x * 1.4426950408889634);
    double r = x - (double)k * (2977044471.0 / 4294967296.0) - (double)k * 1.9082149292705877e-10;
    double p1 = 1.0 / 362880.0
        + r * (1.0 / 3628800.0 + r * (1.0 / 39916800.0 + r * (1.0 / 479001600.0)));
    double p2 = 1.0 / 120.0 + r * (1.0 / 720.0 + r * (1.0 / 5040.0 + r * (1.0 / 40320.0 + r * p1)));
    double p = 1.0 + r * (1.0 + r * (0.5 + r * (1.0 / 6.0 + r * (1.0 / 24.0 + r * p2))));
    int64_t e = k >= 0 ? k : -k;
    double base = k >= 0 ? 2.0 : 0.5;
    double acc = 1.0;
    while (e > 0) {
        if ((e & 1LL) != 0) acc *= base;
        e >>= 1;
        if (e > 0) base *= base;
    }
    return p * acc;
}

static void fast_sincos(double x, double *out_s, double *out_c) {
    int64_t q = round_i64(x * 0.6366197723675814);
    double r = x - (double)q * (3373259426.0 / 2147483648.0) - (double)q * 6.07710050650619225e-11;
    double m = -(r * r);
    double s1 = 1.0 / 362880.0
        + m * (1.0 / 39916800.0 + m * (1.0 / 6227020800.0 + m * (1.0 / 1307674368000.0)));
    double sr = r * (1.0 + m * (1.0 / 6.0 + m * (1.0 / 120.0 + m * (1.0 / 5040.0 + m * s1))));
    double c1 = 1.0 / 3628800.0
        + m * (1.0 / 479001600.0 + m * (1.0 / 87178291200.0 + m * (1.0 / 20922789888000.0)));
    double cr = 1.0 + m * (0.5 + m * (1.0 / 24.0 + m * (1.0 / 720.0 + m * (1.0 / 40320.0 + m * c1))));
    int64_t quad = q & 3LL;
    if (quad == 0) {
        *out_s = sr;
        *out_c = cr;
    } else if (quad == 1) {
        *out_s = cr;
        *out_c = -sr;
    } else if (quad == 2) {
        *out_s = -sr;
        *out_c = -cr;
    } else {
        *out_s = -cr;
        *out_c = sr;
    }
}

static void fnv64_f64_range(uint32_t *hi, uint32_t *lo, const double *a, int off, int len) {
    uint64_t h = ((uint64_t)(*hi) << 32) | (uint64_t)(*lo);
    for (int i = 0; i < len; ++i) {
        double x = a[off + i];
        uint64_t bits = 0;
        if (x != 0.0) {
            memcpy(&bits, &x, sizeof(bits));
        }
        uint64_t xlo = (h & 0xffffffffULL) ^ (bits & 0xffffffffULL);
        uint64_t plo = xlo * 435ULL;
        uint64_t whi = bits >> 32;
        uint64_t nhi = ((((h >> 32) ^ whi) * 435ULL) + ((xlo & 0xffffffULL) << 8) + (plo >> 32))
            & 0xffffffffULL;
        h = (nhi << 32) | (plo & 0xffffffffULL);
    }
    *hi = (uint32_t)(h >> 32);
    *lo = (uint32_t)(h & 0xffffffffULL);
}

static void fnv64_u32_range(uint32_t *hi, uint32_t *lo, const uint32_t *a, int off, int len) {
    uint64_t h = ((uint64_t)(*hi) << 32) | (uint64_t)(*lo);
    for (int i = 0; i < len; ++i) {
        uint64_t xlo = (h & 0xffffffffULL) ^ (uint64_t)a[off + i];
        uint64_t plo = xlo * 435ULL;
        uint64_t nhi = (((h >> 32) * 435ULL) + ((xlo & 0xffffffULL) << 8) + (plo >> 32))
            & 0xffffffffULL;
        h = (nhi << 32) | (plo & 0xffffffffULL);
    }
    *hi = (uint32_t)(h >> 32);
    *lo = (uint32_t)(h & 0xffffffffULL);
}

static void u32_hex(uint32_t v, char out[9]) {
    static const char HEX[] = "0123456789abcdef";
    for (int k = 0; k < 8; ++k) {
        out[k] = HEX[(v >> ((7 - k) * 4)) & 15u];
    }
    out[8] = '\0';
}

static void pack_q4_block(const double buf[32], double am, double *qs, uint32_t *qw, int b) {
    double sc = am / 7.0;
    double inv = sc > 0.0 ? (1.0 / sc) : 0.0;
    qs[b] = sc;
    for (int k = 0; k < 4; ++k) {
        uint32_t w = 0;
        for (int lane = 0; lane < 8; ++lane) {
            int64_t q = clamp_i(round_i64(buf[k * 8 + lane] * inv) + 8, 0, 15);
            w |= ((uint32_t)q << (lane * 4));
        }
        qw[b * 4 + k] = w;
    }
}

static void init_model(Model *m) {
    m->emb = (double *)malloc((size_t)(VOCAB * D_MODEL) * sizeof(double));
    m->rms = (double *)malloc((size_t)((N_ALL_LAYERS * 2 + 2) * D_MODEL) * sizeof(double));
    m->rcos = (double *)malloc((size_t)(MAX_SEQ * HALF_HD) * sizeof(double));
    m->rsin = (double *)malloc((size_t)(MAX_SEQ * HALF_HD) * sizeof(double));
    m->qs = (double *)malloc((size_t)TOTAL_BLOCKS * sizeof(double));
    m->qw = (uint32_t *)malloc((size_t)(TOTAL_BLOCKS * 4) * sizeof(uint32_t));

    int64_t s = 104729;
    for (int i = 0; i < VOCAB * D_MODEL; ++i) {
        s = lcg_next(s);
        m->emb[i] = (double)((s % 2001) - 1000) * 0.0005;
    }
    for (int i = 0; i < (N_ALL_LAYERS * 2 + 2) * D_MODEL; ++i) {
        s = lcg_next(s);
        m->rms[i] = 0.9 + (double)(s % 201) * 0.001;
    }
    for (int idx = 0; idx < MAX_SEQ * HALF_HD; ++idx) {
        double ang = (double)(idx / HALF_HD)
            * fast_exp((-9.210340371976184) * (double)(2 * (idx % HALF_HD)) / (double)HEAD_DIM);
        fast_sincos(ang, &m->rsin[idx], &m->rcos[idx]);
    }
    double buf[32];
    for (int b = 0; b < TOTAL_BLOCKS; ++b) {
        double am = 0.0;
        int is_draft_l = (b >= 2 * LAYER_BLKS && b < 3 * LAYER_BLKS);
        int is_draft_lm = (b >= DFT_LM_BLK);
        int src_b = is_draft_l ? (b - 2 * LAYER_BLKS) : (is_draft_lm ? (b - 512) : -1);
        for (int j = 0; j < 32; ++j) {
            s = lcg_next(s);
            double w;
            if (src_b >= 0) {
                uint32_t sw = m->qw[src_b * 4 + (j >> 3)];
                int64_t qv = (int64_t)((sw >> ((j & 7) * 4)) & 15u) - 8;
                double base_w = m->qs[src_b] * (double)qv;
                w = base_w + (double)((s % 201) - 100) * 0.00025;
            } else {
                w = (double)((s % 2001) - 1000) * 0.00025;
            }
            buf[j] = w;
            double aw = w < 0.0 ? -w : w;
            if (aw > am) am = aw;
        }
        pack_q4_block(buf, am, m->qs, m->qw, b);
    }
}

static void rmsnorm(double *out, const double *x, const double *w, int w_off, int n) {
    double ss = 0.0;
    for (int i = 0; i < n; ++i) {
        ss += x[i] * x[i];
    }
    double inv = 1.0 / sqrt(ss / (double)n + 1.0e-5);
    for (int i = 0; i < n; ++i) {
        out[i] = x[i] * inv * w[w_off + i];
    }
}

static double dot8(uint32_t word, const double *x, int xb) {
    return (double)((int64_t)(word & 15u) - 8) * x[xb]
        + (double)((int64_t)((word >> 4) & 15u) - 8) * x[xb + 1]
        + (double)((int64_t)((word >> 8) & 15u) - 8) * x[xb + 2]
        + (double)((int64_t)((word >> 12) & 15u) - 8) * x[xb + 3]
        + (double)((int64_t)((word >> 16) & 15u) - 8) * x[xb + 4]
        + (double)((int64_t)((word >> 20) & 15u) - 8) * x[xb + 5]
        + (double)((int64_t)((word >> 24) & 15u) - 8) * x[xb + 6]
        + (double)((int64_t)((word >> 28) & 15u) - 8) * x[xb + 7];
}

static void q4_gemv(double *out, int out_off, const double *x, const Model *m, int blk_base, int rows,
                    int cols) {
    int n_blks = cols / 32;
    for (int r = 0; r < rows; ++r) {
        int row_blk = blk_base + r * n_blks;
        double sum = 0.0;
        for (int b = 0; b < n_blks; ++b) {
            int blk = row_blk + b;
            double d = m->qs[blk];
            int wbase = blk * 4;
            int xbase = b * 32;
            double bdot = 0.0;
            for (int k = 0; k < 4; ++k) {
                bdot += dot8(m->qw[wbase + k], x, xbase + k * 8);
            }
            sum += d * bdot;
        }
        out[out_off + r] = sum;
    }
}

static void apply_rope(double *vec, int off, const double *rcos, const double *rsin, int pos,
                       int n_heads) {
    int rbase = pos * HALF_HD;
    for (int h = 0; h < n_heads; ++h) {
        int hbase = off + h * HEAD_DIM;
        for (int k = 0; k < HALF_HD; ++k) {
            double c = rcos[rbase + k];
            double s = rsin[rbase + k];
            int i0 = hbase + k * 2;
            double v0 = vec[i0];
            double v1 = vec[i0 + 1];
            vec[i0] = v0 * c - v1 * s;
            vec[i0 + 1] = v0 * s + v1 * c;
        }
    }
}

static void gqa_attn(double *xb, double *att, const double *q, const double *kc, const double *vc,
                     int layer, int pos) {
    double inv_sqrt_dh = 1.0 / sqrt((double)HEAD_DIM);
    int lbase = layer * MAX_SEQ * KV_DIM;
    for (int h = 0; h < N_Q_HEADS; ++h) {
        int qoff = h * HEAD_DIM;
        int kv_hoff = (h / GQA_GROUP) * HEAD_DIM;
        double mx = -1.0e30;
        for (int t = 0; t <= pos; ++t) {
            int koff = lbase + t * KV_DIM + kv_hoff;
            double dot = 0.0;
            for (int d = 0; d < HEAD_DIM; ++d) {
                dot += q[qoff + d] * kc[koff + d];
            }
            double val = dot * inv_sqrt_dh;
            att[t] = val;
            if (val > mx) mx = val;
        }
        double se = 0.0;
        for (int t = 0; t <= pos; ++t) {
            double e = fast_exp(att[t] - mx);
            att[t] = e;
            se += e;
        }
        double inv_sum = 1.0 / se;
        for (int t = 0; t <= pos; ++t) {
            att[t] *= inv_sum;
        }
        for (int d = 0; d < HEAD_DIM; ++d) {
            double acc = 0.0;
            for (int t = 0; t <= pos; ++t) {
                acc += att[t] * vc[lbase + t * KV_DIM + kv_hoff + d];
            }
            xb[qoff + d] = acc;
        }
    }
}

static void forward_layer(InferState *st, const Model *m, int layer, int pos) {
    int lb = layer * LAYER_BLKS;
    int kv_off = (layer * MAX_SEQ + pos) * KV_DIM;
    rmsnorm(st->xb, st->x, m->rms, layer * 2 * D_MODEL, D_MODEL);
    q4_gemv(st->tmp, 0, st->xb, m, lb, D_MODEL, D_MODEL);
    apply_rope(st->tmp, 0, m->rcos, m->rsin, pos, N_Q_HEADS);
    q4_gemv(st->kc, kv_off, st->xb, m, lb + 512, KV_DIM, D_MODEL);
    apply_rope(st->kc, kv_off, m->rcos, m->rsin, pos, N_KV_HEADS);
    q4_gemv(st->vc, kv_off, st->xb, m, lb + 640, KV_DIM, D_MODEL);
    gqa_attn(st->xb, st->tmp2, st->tmp, st->kc, st->vc, layer, pos);
    q4_gemv(st->tmp, 0, st->xb, m, lb + 768, D_MODEL, D_MODEL);
    for (int i = 0; i < D_MODEL; ++i) st->x[i] += st->tmp[i];
    rmsnorm(st->xb, st->x, m->rms, (layer * 2 + 1) * D_MODEL, D_MODEL);
    q4_gemv(st->tmp, 0, st->xb, m, lb + 1280, D_FF, D_MODEL);
    q4_gemv(st->tmp2, 0, st->xb, m, lb + 2304, D_FF, D_MODEL);
    for (int i = 0; i < D_FF; ++i) {
        double g = st->tmp[i];
        st->tmp[i] = g / (1.0 + fast_exp(-g)) * st->tmp2[i];
    }
    q4_gemv(st->xb, 0, st->tmp, m, lb + 3328, D_MODEL, D_FF);
    for (int i = 0; i < D_MODEL; ++i) st->x[i] += st->xb[i];
}

static void forward_model(InferState *st, const Model *m, int tok, int pos, int is_draft) {
    int eoff = tok * D_MODEL;
    for (int i = 0; i < D_MODEL; ++i) st->x[i] = m->emb[eoff + i];
    if (is_draft) {
        forward_layer(st, m, 2, pos);
        rmsnorm(st->xb, st->x, m->rms, 7 * D_MODEL, D_MODEL);
        q4_gemv(st->tmp, 0, st->xb, m, DFT_LM_BLK, VOCAB, D_MODEL);
    } else {
        forward_layer(st, m, 0, pos);
        forward_layer(st, m, 1, pos);
        rmsnorm(st->xb, st->x, m->rms, 6 * D_MODEL, D_MODEL);
        q4_gemv(st->tmp, 0, st->xb, m, TGT_LM_BLK, VOCAB, D_MODEL);
    }
}

static void softmax_to(double *dst, int dst_off, const double *logits, int n, double inv_temp) {
    double mx = logits[0];
    for (int i = 1; i < n; ++i) {
        if (logits[i] > mx) mx = logits[i];
    }
    double se = 0.0;
    for (int i = 0; i < n; ++i) {
        double e = fast_exp((logits[i] - mx) * inv_temp);
        dst[dst_off + i] = e;
        se += e;
    }
    double inv_sum = 1.0 / se;
    for (int i = 0; i < n; ++i) {
        dst[dst_off + i] *= inv_sum;
    }
}

static int64_t sample_dist(const double *probs, int off, int n, double u) {
    double cdf = 0.0;
    for (int v = 0; v < n; ++v) {
        cdf += probs[off + v];
        if (cdf >= u) return (int64_t)v;
    }
    return (int64_t)(n - 1);
}

static int64_t sample_residual(const double *p_probs, const double *q_probs, int off, int n,
                               double u) {
    double rsum = 0.0;
    int best = 0;
    double best_p = p_probs[off];
    for (int v = 0; v < n; ++v) {
        double pv = p_probs[off + v];
        if (v > 0 && pv > best_p) {
            best = v;
            best_p = pv;
        }
        double diff = pv - q_probs[off + v];
        if (diff > 0.0) rsum += diff;
    }
    if (rsum <= 0.0) return (int64_t)best;
    double target = u * rsum;
    double cdf = 0.0;
    for (int v = 0; v < n; ++v) {
        double diff = p_probs[off + v] - q_probs[off + v];
        if (diff > 0.0) {
            cdf += diff;
            if (cdf >= target) return (int64_t)v;
        }
    }
    return (int64_t)best;
}

static void rollback_kv(InferState *st, int from_pos, int to_pos) {
    for (int l = 0; l < N_ALL_LAYERS; ++l) {
        for (int p = from_pos; p <= to_pos; ++p) {
            int base = (l * MAX_SEQ + p) * KV_DIM;
            for (int d = 0; d < KV_DIM; ++d) {
                st->kc[base + d] = 0.0;
                st->vc[base + d] = 0.0;
            }
        }
    }
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) return def_val;
    int acc = 0;
    for (int i = 0; s[i]; ++i) {
        if (s[i] < '0' || s[i] > '9' || acc > 100000) return def_val;
        acc = acc * 10 + (s[i] - '0');
    }
    return (acc > 0 && acc <= 1000000) ? acc : def_val;
}

int main(int argc, char **argv) {
    int scale = argc > 1 ? parse_pos_int(argv[1], 1) : 1;
    Model model;
    init_model(&model);

    uint32_t qh = 3421674724u;
    uint32_t ql = 2216829733u;
    fnv64_f64_range(&qh, &ql, model.qs, 0, TOTAL_BLOCKS);
    fnv64_u32_range(&qh, &ql, model.qw, 0, TOTAL_BLOCKS * 4);

    InferState st;
    st.x = (double *)calloc(D_MODEL, sizeof(double));
    st.xb = (double *)calloc(D_MODEL, sizeof(double));
    st.tmp = (double *)calloc(D_FF, sizeof(double));
    st.tmp2 = (double *)calloc(D_FF, sizeof(double));
    st.kc = (double *)calloc((size_t)(N_ALL_LAYERS * MAX_SEQ * KV_DIM), sizeof(double));
    st.vc = (double *)calloc((size_t)(N_ALL_LAYERS * MAX_SEQ * KV_DIM), sizeof(double));
    st.q_probs = (double *)calloc((size_t)(K_DRAFT * VOCAB), sizeof(double));
    st.p_probs = (double *)calloc((size_t)((K_DRAFT + 1) * VOCAB), sizeof(double));
    st.draft_toks = (int64_t *)calloc(K_DRAFT, sizeof(int64_t));

    uint32_t lh = 3421674724u;
    uint32_t ll = 2216829733u;
    int64_t proposed = 0, accepted = 0, bonus = 0, rollbacks = 0, emitted = 0;
    int64_t tok_sum = 0, last_tok = 0;

    for (int r = 0; r < scale; ++r) {
        memset(st.kc, 0, (size_t)(N_ALL_LAYERS * MAX_SEQ * KV_DIM) * sizeof(double));
        memset(st.vc, 0, (size_t)(N_ALL_LAYERS * MAX_SEQ * KV_DIM) * sizeof(double));
        int cur_pos = 0;
        int64_t cur_tok = (int64_t)((r * 17 + 3) % VOCAB);
        int64_t rng = 987654321LL + (int64_t)r * 7919LL;

        for (int step = 0; step < N_STEPS; ++step) {
            int64_t d_in = cur_tok;
            for (int k = 0; k < K_DRAFT; ++k) {
                forward_model(&st, &model, (int)d_in, cur_pos + k, 1);
                softmax_to(st.q_probs, k * VOCAB, st.tmp, VOCAB, 0.2);
                rng = lcg_next(rng);
                double u = (double)rng / 2147483648.0;
                int64_t dt = sample_dist(st.q_probs, k * VOCAB, VOCAB, u);
                st.draft_toks[k] = dt;
                d_in = dt;
            }
            for (int k = 0; k <= K_DRAFT; ++k) {
                int64_t t_in = k == 0 ? cur_tok : st.draft_toks[k - 1];
                forward_model(&st, &model, (int)t_in, cur_pos + k, 0);
                fnv64_f64_range(&lh, &ll, st.tmp, 0, VOCAB);
                softmax_to(st.p_probs, k * VOCAB, st.tmp, VOCAB, 0.2);
            }
            proposed += K_DRAFT;
            int rej_k = -1;
            for (int k = 0; k < K_DRAFT; ++k) {
                int64_t dt = st.draft_toks[k];
                double pv = st.p_probs[k * VOCAB + dt];
                double qv = st.q_probs[k * VOCAB + dt];
                rng = lcg_next(rng);
                double u = (double)rng / 2147483648.0;
                if (qv <= 0.0 || u * qv <= pv) {
                    accepted += 1;
                    emitted += 1;
                    tok_sum += dt;
                    last_tok = dt;
                } else {
                    rej_k = k;
                    break;
                }
            }
            if (rej_k >= 0) {
                rollbacks += 1;
                rng = lcg_next(rng);
                double u2 = (double)rng / 2147483648.0;
                int64_t next_tok = sample_residual(st.p_probs, st.q_probs, rej_k * VOCAB, VOCAB, u2);
                emitted += 1;
                tok_sum += next_tok;
                last_tok = next_tok;
                int new_pos = cur_pos + rej_k + 1;
                rollback_kv(&st, new_pos, cur_pos + K_DRAFT);
                cur_pos = new_pos;
                cur_tok = next_tok;
            } else {
                bonus += 1;
                rng = lcg_next(rng);
                double ub = (double)rng / 2147483648.0;
                int64_t btok = sample_dist(st.p_probs, K_DRAFT * VOCAB, VOCAB, ub);
                emitted += 1;
                tok_sum += btok;
                last_tok = btok;
                forward_model(&st, &model, (int)st.draft_toks[K_DRAFT - 1], cur_pos + K_DRAFT, 1);
                cur_pos = cur_pos + K_DRAFT + 1;
                cur_tok = btok;
            }
        }
    }

    double ss = 0.0;
    for (int v = 0; v < VOCAB; ++v) {
        ss += st.tmp[v] * st.tmp[v];
    }
    double last_norm = sqrt(ss);

    char qh_s[9], ql_s[9], lh_s[9], ll_s[9];
    u32_hex(qh, qh_s);
    u32_hex(ql, ql_s);
    u32_hex(lh, lh_s);
    u32_hex(ll, ll_s);

    printf("neural_q4_kv_speculative scale=%d rounds=%d steps=%d layers=%d D=%d Hq=%d Hkv=%d"
           " D_ff=%d vocab=%d k_draft=%d q4_blocks=%d\n",
           scale, scale, scale * N_STEPS, N_TGT_LAYERS, D_MODEL, N_Q_HEADS, N_KV_HEADS, D_FF,
           VOCAB, K_DRAFT, TOTAL_BLOCKS);
    printf("spec proposed=%lld accepted=%lld bonus=%lld rollbacks=%lld emitted=%lld tok_sum=%lld"
           " last_tok=%lld last_norm_e6=%lld\n",
           (long long)proposed, (long long)accepted, (long long)bonus, (long long)rollbacks,
           (long long)emitted, (long long)tok_sum, (long long)last_tok,
           (long long)round_i64(last_norm * 1.0e6));
    printf("checksums q4_fnv64=%s%s logits_fnv64=%s%s\n", qh_s, ql_s, lh_s, ll_s);

    free(st.draft_toks);
    free(st.p_probs);
    free(st.q_probs);
    free(st.vc);
    free(st.kc);
    free(st.tmp2);
    free(st.tmp);
    free(st.xb);
    free(st.x);
    free(model.qw);
    free(model.qs);
    free(model.rsin);
    free(model.rcos);
    free(model.rms);
    free(model.emb);
    return 0;
}
