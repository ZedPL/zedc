/*
 * Llama-style Autoregressive Decode Benchmark:
 * RoPE Positional Encoding + Grouped-Query Attention (8 Q-heads / 2 KV-heads)
 * + Incremental KV-Cache Append + Causal Softmax (256 context) + SwiGLU FFN
 *
 * Strict C99 reference compiled with:
 *   gcc -std=c99 -O3 -ffp-contract=off -Wall -Wextra -Werror ml_rope_gqa_kvcache.c -o c_bench -lm
 *
 * Bit-exact deterministic output parity with ml_rope_gqa_kvcache.zed.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    N_LAYERS = 2,
    N_Q_HEADS = 8,
    N_KV_HEADS = 2,
    GQA_GROUP = 4,
    HEAD_DIM = 32,
    HALF_HD = 16,
    D_MODEL = 256,
    KV_DIM = 64,
    FFN_DIM = 512,
    CTX_LEN = 256,
    VOCAB_SIZE = 128,
    ROPE_TBL_LEN = CTX_LEN * HALF_HD,
    LAYER_KV_LEN = CTX_LEN * KV_DIM,
    TOTAL_KV_LEN = N_LAYERS * LAYER_KV_LEN,
    INIT_SEED = 135792468,
    INIT_TOK = 11
};

static const double RMS_EPS = 1.0e-6;
static const double INV_D_MODEL = 1.0 / 256.0;
static const double ROPE_LN_BASE = 9.21034037197618273607; /* ln(10000.0) */
static const double PIO2_HI = 1.57079632673412561417;
static const double PIO2_LO = 6.07710050650619224932e-11;
static const double INV_PIO2 = 0.63661977236758134308;

static const uint32_t FNV_INIT_HI = 3421674724u;
static const uint32_t FNV_INIT_LO = 2216829733u;
static const int64_t LCG_MASK = 2147483647LL;
static const int64_t LCG_MUL = 1103515245LL;
static const int64_t LCG_INC = 12345LL;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

typedef struct {
    double *rms_attn;
    double *rms_ffn;
    double *wq;
    double *wk;
    double *wv;
    double *wo;
    double *w_gate;
    double *w_up;
    double *w_down;
} LayerWeights;

typedef struct {
    LayerWeights layers[N_LAYERS];
    double *rms_final;
    double *emb;
    double *lm_head;
    double *rope_cos;
    double *rope_sin;
} Model;

static int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? (x + 0.5) : (x - 0.5));
}

static double fabs_d(double x) {
    return x < 0.0 ? (0.0 - x) : x;
}

static int64_t lcg_next(int64_t s) {
    return ((s & LCG_MASK) * LCG_MUL + LCG_INC) & LCG_MASK;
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
    double p1 = 1.0 / 362880.0 + r * (1.0 / 3628800.0 + r * (1.0 / 39916800.0 + r * (1.0 / 479001600.0)));
    double p2 = 1.0 / 120.0 + r * (1.0 / 720.0 + r * (1.0 / 5040.0 + r * (1.0 / 40320.0 + r * p1)));
    double p = 1.0 + r * (1.0 + r * (0.5 + r * (1.0 / 6.0 + r * (1.0 / 24.0 + r * p2))));
    int64_t e = k >= 0 ? k : (0 - k);
    double base = k >= 0 ? 2.0 : 0.5;
    double acc = 1.0;
    while (e > 0) {
        if ((e & 1) != 0) {
            acc = acc * base;
        }
        int64_t ne = e >> 1;
        e = ne;
        if (ne > 0) {
            base = base * base;
        }
    }
    return p * acc;
}

static void fast_sincos(double theta, double *out_c, double *out_s) {
    int64_t k = round_i64(theta * INV_PIO2);
    double r = theta - (double)k * PIO2_HI - (double)k * PIO2_LO;
    double r2 = r * r;
    double sr_hi = 1.0 / 362880.0 + r2 * (-1.0 / 39916800.0 + r2 * (1.0 / 6227020800.0));
    double sr = r * (1.0 + r2 * (-1.0 / 6.0 + r2 * (1.0 / 120.0 + r2 * (-1.0 / 5040.0 + r2 * sr_hi))));
    double cr_hi = 1.0 / 40320.0 + r2 * (-1.0 / 3628800.0 + r2 * (1.0 / 479001600.0));
    double cr = 1.0 + r2 * (-0.5 + r2 * (1.0 / 24.0 + r2 * (-1.0 / 720.0 + r2 * cr_hi)));
    int64_t q = k & 3;
    if (q == 0) {
        *out_c = cr;
        *out_s = sr;
    } else if (q == 1) {
        *out_c = 0.0 - sr;
        *out_s = cr;
    } else if (q == 2) {
        *out_c = 0.0 - cr;
        *out_s = 0.0 - sr;
    } else {
        *out_c = sr;
        *out_s = 0.0 - cr;
    }
}

static void f64_bits_hl(double x, uint32_t *out_hi, uint32_t *out_lo) {
    if (x == 0.0) {
        *out_hi = 0u;
        *out_lo = 0u;
        return;
    }
    double ax = fabs_d(x);
    int small = (ax < 0.0009765625 && ax > 0.0);
    double m = small ? (ax * 1024.0) : ax;
    int64_t e = small ? 1013 : 1023;
    while (m >= 2.0 && e < 2046) {
        m = m * 0.5;
        e = e + 1;
    }
    while (m > 0.0 && m < 1.0 && e > 0) {
        m = m * 2.0;
        e = e - 1;
    }
    double t = (e > 0 ? (m - 1.0) : (m * 0.5)) * 1048576.0;
    uint32_t mhi = (uint32_t)((int64_t)t & 1048575LL);
    uint32_t whi = (x < 0.0 ? 2147483648u : 0u) + (uint32_t)(e * 1048576LL) + mhi;
    uint32_t wlo = (uint32_t)((int64_t)((t - (double)mhi) * 4294967296.0) & 4294967295LL);
    *out_hi = whi;
    *out_lo = wlo;
}

static Hash64 fnv64_mix(Hash64 h, uint32_t whi, uint32_t wlo) {
    uint64_t xlo = (uint64_t)(h.lo ^ wlo);
    uint64_t plo = xlo * 435ULL;
    uint64_t xhi = (uint64_t)(h.hi ^ whi);
    uint64_t nhi = (xhi * 435ULL + (xlo & 16777215ULL) * 256ULL + (plo >> 32)) & 4294967295ULL;
    Hash64 out;
    out.hi = (uint32_t)nhi;
    out.lo = (uint32_t)(plo & 4294967295ULL);
    return out;
}

static Hash64 fnv64_f64(Hash64 h, double x) {
    uint32_t whi = 0u;
    uint32_t wlo = 0u;
    f64_bits_hl(x, &whi, &wlo);
    return fnv64_mix(h, whi, wlo);
}

static Hash64 fnv64_slice(Hash64 h, const double *a, int n) {
    for (int i = 0; i < n; i++) {
        h = fnv64_f64(h, a[i]);
    }
    return h;
}

static double *alloc_f64(int n) {
    double *p = (double *)calloc((size_t)n, sizeof(double));
    if (!p) {
        fprintf(stderr, "OOM\n");
        exit(1);
    }
    return p;
}

static double *fill_rms(int n, int64_t *seed) {
    double *a = alloc_f64(n);
    int64_t s = *seed;
    for (int i = 0; i < n; i++) {
        s = lcg_next(s);
        double u = (double)(s & 4095LL) * (1.0 / 4096.0);
        a[i] = 0.85 + u * 0.30;
    }
    *seed = s;
    return a;
}

static double *fill_weights(int n, int64_t *seed, double scale) {
    double *a = alloc_f64(n);
    int64_t s = *seed;
    for (int i = 0; i < n; i++) {
        s = lcg_next(s);
        double u = (double)(s & 65535LL) * (1.0 / 32768.0) - 1.0;
        a[i] = u * scale;
    }
    *seed = s;
    return a;
}

static void init_model(Model *m) {
    int64_t s = INIT_SEED;
    for (int l = 0; l < N_LAYERS; l++) {
        m->layers[l].rms_attn = fill_rms(D_MODEL, &s);
        m->layers[l].rms_ffn = fill_rms(D_MODEL, &s);
        m->layers[l].wq = fill_weights(D_MODEL * D_MODEL, &s, 0.03125);
        m->layers[l].wk = fill_weights(KV_DIM * D_MODEL, &s, 0.03125);
        m->layers[l].wv = fill_weights(KV_DIM * D_MODEL, &s, 0.03125);
        m->layers[l].wo = fill_weights(D_MODEL * D_MODEL, &s, 0.03125);
        m->layers[l].w_gate = fill_weights(FFN_DIM * D_MODEL, &s, 0.03125);
        m->layers[l].w_up = fill_weights(FFN_DIM * D_MODEL, &s, 0.03125);
        m->layers[l].w_down = fill_weights(D_MODEL * FFN_DIM, &s, 0.03125);
    }
    m->rms_final = fill_rms(D_MODEL, &s);
    m->emb = fill_weights(VOCAB_SIZE * D_MODEL, &s, 0.125);
    m->lm_head = fill_weights(VOCAB_SIZE * D_MODEL, &s, 0.0625);

    double inv_freq[HALF_HD];
    for (int j = 0; j < HALF_HD; j++) {
        double ex = 0.0 - ROPE_LN_BASE * (double)(2 * j) / (double)HEAD_DIM;
        inv_freq[j] = fast_exp(ex);
    }

    m->rope_cos = alloc_f64(ROPE_TBL_LEN);
    m->rope_sin = alloc_f64(ROPE_TBL_LEN);
    for (int pos = 0; pos < CTX_LEN; pos++) {
        for (int j = 0; j < HALF_HD; j++) {
            double cv = 0.0;
            double sv = 0.0;
            fast_sincos((double)pos * inv_freq[j], &cv, &sv);
            int idx = pos * HALF_HD + j;
            m->rope_cos[idx] = cv;
            m->rope_sin[idx] = sv;
        }
    }
}

static void free_model(Model *m) {
    for (int l = 0; l < N_LAYERS; l++) {
        free(m->layers[l].rms_attn);
        free(m->layers[l].rms_ffn);
        free(m->layers[l].wq);
        free(m->layers[l].wk);
        free(m->layers[l].wv);
        free(m->layers[l].wo);
        free(m->layers[l].w_gate);
        free(m->layers[l].w_up);
        free(m->layers[l].w_down);
    }
    free(m->rms_final);
    free(m->emb);
    free(m->lm_head);
    free(m->rope_cos);
    free(m->rope_sin);
}

static void rmsnorm(const double *x, const double *w, double *out, int n) {
    double ss = 0.0;
    for (int i = 0; i < n; i++) {
        double xi = x[i];
        ss = ss + xi * xi;
    }
    double inv_rms = 1.0 / sqrt(ss * INV_D_MODEL + RMS_EPS);
    for (int i = 0; i < n; i++) {
        out[i] = x[i] * inv_rms * w[i];
    }
}

static void matvec(const double *w, const double *x, double *y, int rows, int cols) {
    for (int r = 0; r < rows; r++) {
        int base = r * cols;
        double sum = 0.0;
        for (int c = 0; c < cols; c++) {
            sum = sum + w[base + c] * x[c];
        }
        y[r] = sum;
    }
}

static void apply_rope(double *vec, const double *rc, const double *rs, int n_heads, int pos) {
    int toff = pos * HALF_HD;
    for (int h = 0; h < n_heads; h++) {
        int base = h * HEAD_DIM;
        for (int j = 0; j < HALF_HD; j++) {
            double c = rc[toff + j];
            double s = rs[toff + j];
            int i0 = base + 2 * j;
            int i1 = i0 + 1;
            double a = vec[i0];
            double b = vec[i1];
            vec[i0] = a * c - b * s;
            vec[i1] = a * s + b * c;
        }
    }
}

static void gqa_attention_step(
    const double *q,
    const double *k_cache,
    const double *v_cache,
    double *attn_out,
    double *scores,
    double *probs,
    int layer_base,
    int pos,
    double inv_sqrt_hd
) {
    int seq_len = pos + 1;
    for (int qh = 0; qh < N_Q_HEADS; qh++) {
        int kvh = qh / GQA_GROUP;
        int q_base = qh * HEAD_DIM;
        int kv_head_off = kvh * HEAD_DIM;

        double ms = -1.0e30;
        for (int t = 0; t < seq_len; t++) {
            int k_base = layer_base + t * KV_DIM + kv_head_off;
            double dot = 0.0;
            for (int d = 0; d < HEAD_DIM; d++) {
                dot = dot + q[q_base + d] * k_cache[k_base + d];
            }
            double val = dot * inv_sqrt_hd;
            scores[t] = val;
            if (val > ms) {
                ms = val;
            }
        }

        double sp = 0.0;
        for (int t = 0; t < seq_len; t++) {
            double p = fast_exp(scores[t] - ms);
            probs[t] = p;
            sp = sp + p;
        }

        double inv_p = 1.0 / sp;
        for (int d = 0; d < HEAD_DIM; d++) {
            double sum = 0.0;
            for (int t = 0; t < seq_len; t++) {
                double w = probs[t] * inv_p;
                sum = sum + w * v_cache[layer_base + t * KV_DIM + kv_head_off + d];
            }
            attn_out[q_base + d] = sum;
        }
    }
}

int main(void) {
    Model model;
    init_model(&model);

    double *k_cache = alloc_f64(TOTAL_KV_LEN);
    double *v_cache = alloc_f64(TOTAL_KV_LEN);
    double *x = alloc_f64(D_MODEL);
    double *xn = alloc_f64(D_MODEL);
    double *q = alloc_f64(D_MODEL);
    double *k = alloc_f64(KV_DIM);
    double *v = alloc_f64(KV_DIM);
    double *attn_out = alloc_f64(D_MODEL);
    double *proj_o = alloc_f64(D_MODEL);
    double *ffn_gate = alloc_f64(FFN_DIM);
    double *ffn_up = alloc_f64(FFN_DIM);
    double *ffn_act = alloc_f64(FFN_DIM);
    double *ffn_out = alloc_f64(D_MODEL);
    double *logits = alloc_f64(VOCAB_SIZE);
    double *scores = alloc_f64(CTX_LEN);
    double *probs = alloc_f64(CTX_LEN);

    const double inv_sqrt_hd = 1.0 / sqrt((double)HEAD_DIM);

    int cur_tok = INIT_TOK;
    int64_t tok_sum = 0;
    double top_logit_sum = 0.0;
    Hash64 hh = { FNV_INIT_HI, FNV_INIT_LO };

    for (int pos = 0; pos < CTX_LEN; pos++) {
        int ebase = cur_tok * D_MODEL;
        for (int i = 0; i < D_MODEL; i++) {
            double ev = model.emb[ebase + i];
            x[i] = (pos == 0) ? ev : (0.5 * x[i] + 0.5 * ev);
        }

        for (int l = 0; l < N_LAYERS; l++) {
            const LayerWeights *lw = &model.layers[l];
            rmsnorm(x, lw->rms_attn, xn, D_MODEL);

            matvec(lw->wq, xn, q, D_MODEL, D_MODEL);
            apply_rope(q, model.rope_cos, model.rope_sin, N_Q_HEADS, pos);

            matvec(lw->wk, xn, k, KV_DIM, D_MODEL);
            apply_rope(k, model.rope_cos, model.rope_sin, N_KV_HEADS, pos);

            matvec(lw->wv, xn, v, KV_DIM, D_MODEL);

            int layer_base = l * LAYER_KV_LEN;
            int kv_off = layer_base + pos * KV_DIM;
            for (int i = 0; i < KV_DIM; i++) {
                k_cache[kv_off + i] = k[i];
                v_cache[kv_off + i] = v[i];
            }

            gqa_attention_step(q, k_cache, v_cache, attn_out, scores, probs, layer_base, pos, inv_sqrt_hd);
            matvec(lw->wo, attn_out, proj_o, D_MODEL, D_MODEL);
            for (int i = 0; i < D_MODEL; i++) {
                x[i] = x[i] + proj_o[i];
            }

            rmsnorm(x, lw->rms_ffn, xn, D_MODEL);
            matvec(lw->w_gate, xn, ffn_gate, FFN_DIM, D_MODEL);
            matvec(lw->w_up, xn, ffn_up, FFN_DIM, D_MODEL);
            for (int i = 0; i < FFN_DIM; i++) {
                double g = ffn_gate[i];
                double silu = g / (1.0 + fast_exp(0.0 - g));
                ffn_act[i] = silu * ffn_up[i];
            }
            matvec(lw->w_down, ffn_act, ffn_out, D_MODEL, FFN_DIM);
            for (int i = 0; i < D_MODEL; i++) {
                x[i] = x[i] + ffn_out[i];
            }
        }

        rmsnorm(x, model.rms_final, xn, D_MODEL);
        matvec(model.lm_head, xn, logits, VOCAB_SIZE, D_MODEL);

        int best_tok = 0;
        double best_val = logits[0];
        for (int t = 1; t < VOCAB_SIZE; t++) {
            double lv = logits[t];
            if (lv > best_val) {
                best_tok = t;
                best_val = lv;
            }
        }

        hh = fnv64_mix(hh, 0u, (uint32_t)best_tok);
        hh = fnv64_f64(hh, best_val);
        cur_tok = best_tok;
        tok_sum += best_tok;
        top_logit_sum = top_logit_sum + best_val;
    }

    hh = fnv64_slice(hh, x, D_MODEL);
    hh = fnv64_slice(hh, k_cache, TOTAL_KV_LEN);
    hh = fnv64_slice(hh, v_cache, TOTAL_KV_LEN);

    uint32_t lb_hi = 0u;
    uint32_t lb_lo = 0u;
    f64_bits_hl(top_logit_sum, &lb_hi, &lb_lo);

    printf(
        "ml_rope_gqa_kvcache layers=%d qh=%d kvh=%d hd=%d d=%d ffn=%d ctx=%d vocab=%d "
        "tok_sum=%lld last_tok=%d top_logit_bits=%08x%08x checksum=%08x%08x\n",
        N_LAYERS, N_Q_HEADS, N_KV_HEADS, HEAD_DIM, D_MODEL, FFN_DIM, CTX_LEN, VOCAB_SIZE,
        (long long)tok_sum, cur_tok, lb_hi, lb_lo, hh.hi, hh.lo
    );

    free(k_cache);
    free(v_cache);
    free(x);
    free(xn);
    free(q);
    free(k);
    free(v);
    free(attn_out);
    free(proj_o);
    free(ffn_gate);
    free(ffn_up);
    free(ffn_act);
    free(ffn_out);
    free(logits);
    free(scores);
    free(probs);
    free_model(&model);
    return 0;
}
