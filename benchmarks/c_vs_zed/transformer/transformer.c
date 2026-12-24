/* Autoregressive Llama/GPT-style Transformer Inference (RoPE + RMSNorm + SwiGLU + KV-Cache).
 * Config: D=96, H=6, Dh=16, FF=256, V=128, L=4, T=32.
 * Compile: gcc -std=c99 -O3 -march=native -ffp-contract=off -Wall -Wextra -Werror transformer.c -lm
 */
#define _POSIX_C_SOURCE 200809L

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

#define D_MODEL 96
#define N_HEADS 6
#define D_HEAD 16
#define HALF_HEAD 8
#define D_FF 256
#define VOCAB_SIZE 128
#define N_LAYERS 4
#define SEQ_LEN 32
#define ROPE_BASE 10000.0
#define RMS_EPS 1.0e-6
#define BOS_TOKEN 1
#define DEFAULT_BATCHES 1

static int64_t clock_now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (int64_t)ts.tv_sec * 1000000000LL + (int64_t)ts.tv_nsec;
}

static long long r9(double x) {
    return (long long)floor(x * 1.0e9 + (x >= 0.0 ? 0.5 : -0.5));
}

static uint32_t fnv_step(uint32_t h, int64_t v) {
    return (uint32_t)(((uint64_t)(h ^ (uint32_t)((uint64_t)v & 0xFFFFFFFFULL)) * 16777619ULL) &
                      0xFFFFFFFFULL);
}

static void init_vec(double *v, int n, int64_t seed0, double scale) {
    int64_t seed = seed0;
    for (int i = 0; i < n; ++i) {
        seed = (seed * 1103515245LL + 12345LL) % 2147483647LL;
        v[i] = (double)((seed % 2001LL) - 1000LL) * scale;
    }
}

static void init_norm(double *v, int n, int64_t seed0) {
    int64_t seed = seed0;
    for (int i = 0; i < n; ++i) {
        seed = (seed * 1103515245LL + 12345LL) % 2147483647LL;
        v[i] = 1.0 + (double)((seed % 2001LL) - 1000LL) * 0.0001;
    }
}

static double vec_checksum(const double *v, int n) {
    double acc = 0.0;
    for (int i = 0; i < n; ++i) {
        double w = (double)((i % 17) - 8) * 0.125 + 1.0;
        acc += v[i] * w;
    }
    return acc;
}

static void matvec_off(
    const double *w, int w_off, const double *x, double *y, int out_dim, int in_dim
) {
    for (int i = 0; i < out_dim; ++i) {
        double acc = 0.0;
        int row = w_off + i * in_dim;
        for (int j = 0; j < in_dim; ++j) {
            acc += w[row + j] * x[j];
        }
        y[i] = acc;
    }
}

static void rms_norm_off(const double *x, const double *g, int g_off, double *out, int d) {
    double ss = 0.0;
    for (int i = 0; i < d; ++i) {
        ss += x[i] * x[i];
    }
    double inv_rms = 1.0 / sqrt(ss / (double)d + RMS_EPS);
    for (int i = 0; i < d; ++i) {
        out[i] = x[i] * inv_rms * g[g_off + i];
    }
}

static void apply_rope(const double *v, const double *inv_freq, int pos, double *out) {
    for (int h = 0; h < N_HEADS; ++h) {
        int hoff = h * D_HEAD;
        for (int j = 0; j < HALF_HEAD; ++j) {
            double angle = (double)pos * inv_freq[j];
            double c = cos(angle);
            double s = sin(angle);
            double v0 = v[hoff + 2 * j];
            double v1 = v[hoff + 2 * j + 1];
            out[hoff + 2 * j] = v0 * c - v1 * s;
            out[hoff + 2 * j + 1] = v0 * s + v1 * c;
        }
    }
}

typedef struct {
    double *w_emb;
    double *rms_att;
    double *wq;
    double *wk;
    double *wv;
    double *wo;
    double *rms_ffn;
    double *w_gate;
    double *w_up;
    double *w_down;
    double *rms_final;
    double *w_lm;
    double inv_freq[HALF_HEAD];
} Model;

static void init_model(Model *m) {
    int dd = D_MODEL * D_MODEL;
    int df = D_FF * D_MODEL;
    m->w_emb = (double *)malloc((size_t)(VOCAB_SIZE * D_MODEL) * sizeof(double));
    m->rms_att = (double *)malloc((size_t)(N_LAYERS * D_MODEL) * sizeof(double));
    m->wq = (double *)malloc((size_t)(N_LAYERS * dd) * sizeof(double));
    m->wk = (double *)malloc((size_t)(N_LAYERS * dd) * sizeof(double));
    m->wv = (double *)malloc((size_t)(N_LAYERS * dd) * sizeof(double));
    m->wo = (double *)malloc((size_t)(N_LAYERS * dd) * sizeof(double));
    m->rms_ffn = (double *)malloc((size_t)(N_LAYERS * D_MODEL) * sizeof(double));
    m->w_gate = (double *)malloc((size_t)(N_LAYERS * df) * sizeof(double));
    m->w_up = (double *)malloc((size_t)(N_LAYERS * df) * sizeof(double));
    m->w_down = (double *)malloc((size_t)(N_LAYERS * df) * sizeof(double));
    m->rms_final = (double *)malloc((size_t)D_MODEL * sizeof(double));
    m->w_lm = (double *)malloc((size_t)(VOCAB_SIZE * D_MODEL) * sizeof(double));

    init_vec(m->w_emb, VOCAB_SIZE * D_MODEL, 1010101LL, 0.0005);
    init_norm(m->rms_att, N_LAYERS * D_MODEL, 1111111LL);
    init_vec(m->wq, N_LAYERS * dd, 2020203LL, 0.0003);
    init_vec(m->wk, N_LAYERS * dd, 3030307LL, 0.0003);
    init_vec(m->wv, N_LAYERS * dd, 4040411LL, 0.0003);
    init_vec(m->wo, N_LAYERS * dd, 5050517LL, 0.0003);
    init_norm(m->rms_ffn, N_LAYERS * D_MODEL, 5555551LL);
    init_vec(m->w_gate, N_LAYERS * df, 6060623LL, 0.00025);
    init_vec(m->w_up, N_LAYERS * df, 7070729LL, 0.00025);
    init_vec(m->w_down, N_LAYERS * df, 8080831LL, 0.00025);
    init_norm(m->rms_final, D_MODEL, 8888887LL);
    init_vec(m->w_lm, VOCAB_SIZE * D_MODEL, 9090937LL, 0.00035);

    for (int j = 0; j < HALF_HEAD; ++j) {
        m->inv_freq[j] = exp(-log(ROPE_BASE) * (double)(2 * j) / (double)D_HEAD);
    }
}

static void free_model(Model *m) {
    free(m->w_emb);
    free(m->rms_att);
    free(m->wq);
    free(m->wk);
    free(m->wv);
    free(m->wo);
    free(m->rms_ffn);
    free(m->w_gate);
    free(m->w_up);
    free(m->w_down);
    free(m->rms_final);
    free(m->w_lm);
}

static void layer_forward(
    const Model *m,
    int layer,
    int pos,
    const double *x_in,
    double *k_cache,
    double *v_cache,
    double *x_out
) {
    int dd = D_MODEL * D_MODEL;
    int df = D_FF * D_MODEL;
    int layer_cache = layer * SEQ_LEN * D_MODEL;
    double xn[D_MODEL], q[D_MODEL], k[D_MODEL], v[D_MODEL];
    double qr[D_MODEL], kr[D_MODEL], ctx[D_MODEL], attn_out[D_MODEL];
    double h1[D_MODEL], h1n[D_MODEL];
    double gate[D_FF], up[D_FF], act[D_FF], ffn_out[D_MODEL];

    rms_norm_off(x_in, m->rms_att, layer * D_MODEL, xn, D_MODEL);
    matvec_off(m->wq, layer * dd, xn, q, D_MODEL, D_MODEL);
    matvec_off(m->wk, layer * dd, xn, k, D_MODEL, D_MODEL);
    matvec_off(m->wv, layer * dd, xn, v, D_MODEL, D_MODEL);

    apply_rope(q, m->inv_freq, pos, qr);
    apply_rope(k, m->inv_freq, pos, kr);

    int pos_off = layer_cache + pos * D_MODEL;
    for (int d = 0; d < D_MODEL; ++d) {
        k_cache[pos_off + d] = kr[d];
        v_cache[pos_off + d] = v[d];
    }

    double inv_sqrt_dh = 1.0 / sqrt((double)D_HEAD);
    for (int h = 0; h < N_HEADS; ++h) {
        int hoff = h * D_HEAD;
        double scores[SEQ_LEN];
        double exps[SEQ_LEN];
        double max_s = -1.0e30;
        for (int t = 0; t <= pos; ++t) {
            int koff = layer_cache + t * D_MODEL + hoff;
            double dot = 0.0;
            for (int d = 0; d < D_HEAD; ++d) {
                dot += qr[hoff + d] * k_cache[koff + d];
            }
            double sc = dot * inv_sqrt_dh;
            scores[t] = sc;
            if (t == 0 || sc > max_s) max_s = sc;
        }
        double sum_e = 0.0;
        for (int t = 0; t <= pos; ++t) {
            double ev = exp(scores[t] - max_s);
            exps[t] = ev;
            sum_e += ev;
        }
        for (int d = 0; d < D_HEAD; ++d) {
            double acc = 0.0;
            for (int t = 0; t <= pos; ++t) {
                int voff = layer_cache + t * D_MODEL + hoff + d;
                acc += (exps[t] / sum_e) * v_cache[voff];
            }
            ctx[hoff + d] = acc;
        }
    }

    matvec_off(m->wo, layer * dd, ctx, attn_out, D_MODEL, D_MODEL);
    for (int i = 0; i < D_MODEL; ++i) {
        h1[i] = x_in[i] + attn_out[i];
    }

    rms_norm_off(h1, m->rms_ffn, layer * D_MODEL, h1n, D_MODEL);
    matvec_off(m->w_gate, layer * df, h1n, gate, D_FF, D_MODEL);
    matvec_off(m->w_up, layer * df, h1n, up, D_FF, D_MODEL);
    for (int i = 0; i < D_FF; ++i) {
        double silu = gate[i] / (1.0 + exp(-gate[i]));
        act[i] = silu * up[i];
    }
    matvec_off(m->w_down, layer * df, act, ffn_out, D_MODEL, D_FF);
    for (int i = 0; i < D_MODEL; ++i) {
        x_out[i] = h1[i] + ffn_out[i];
    }
}

static int argmax_vec(const double *v, int n) {
    int best_i = 0;
    double best_v = v[0];
    for (int i = 1; i < n; ++i) {
        if (v[i] > best_v) {
            best_v = v[i];
            best_i = i;
        }
    }
    return best_i;
}

int main(int argc, char **argv) {
    int batches = DEFAULT_BATCHES;
    if (argc > 1) {
        int v = atoi(argv[1]);
        if (v > 0) batches = v;
    }

    Model m;
    init_model(&m);

    int kv_len = N_LAYERS * SEQ_LEN * D_MODEL;
    double *k_cache = (double *)malloc((size_t)kv_len * sizeof(double));
    double *v_cache = (double *)malloc((size_t)kv_len * sizeof(double));
    double x[D_MODEL], x_next[D_MODEL], x_final[D_MODEL], logits[VOCAB_SIZE];

    uint32_t tok_fnv = 2166136261u;
    uint32_t chk_fnv = 2166136261u;
    double logits_chk = 0.0;
    double hidden_chk = 0.0;
    double kv_chk = 0.0;
    int last_tok = 0;

    int64_t t0 = clock_now_ns();
    for (int b = 0; b < batches; ++b) {
        for (int i = 0; i < kv_len; ++i) {
            k_cache[i] = 0.0;
            v_cache[i] = 0.0;
        }
        int tok = (BOS_TOKEN + b * 7) % VOCAB_SIZE;
        for (int pos = 0; pos < SEQ_LEN; ++pos) {
            int eoff = tok * D_MODEL;
            for (int d = 0; d < D_MODEL; ++d) {
                x[d] = m.w_emb[eoff + d];
            }
            for (int l = 0; l < N_LAYERS; ++l) {
                layer_forward(&m, l, pos, x, k_cache, v_cache, x_next);
                for (int d = 0; d < D_MODEL; ++d) x[d] = x_next[d];
            }
            rms_norm_off(x, m.rms_final, 0, x_final, D_MODEL);
            matvec_off(m.w_lm, 0, x_final, logits, VOCAB_SIZE, D_MODEL);
            tok = argmax_vec(logits, VOCAB_SIZE);
            tok_fnv = fnv_step(tok_fnv, (int64_t)tok);
            chk_fnv = fnv_step(chk_fnv, (int64_t)r9(logits[tok]));
        }
        last_tok = tok;
        logits_chk += vec_checksum(logits, VOCAB_SIZE);
        hidden_chk += vec_checksum(x_final, D_MODEL);
        kv_chk += vec_checksum(k_cache, kv_len) + vec_checksum(v_cache, kv_len);
    }
    int64_t t1 = clock_now_ns();
    double ms = (double)(t1 - t0) * 1e-6;

    printf(
        "TRANSFORMER D=%d H=%d FF=%d V=%d L=%d T=%d batches=%d last_tok=%d "
        "tok_fnv=%u chk_fnv=%u logits_e9=%lld hidden_e9=%lld kv_e9=%lld\n",
        D_MODEL, N_HEADS, D_FF, VOCAB_SIZE, N_LAYERS, SEQ_LEN, batches, last_tok,
        tok_fnv, chk_fnv, r9(logits_chk), r9(hidden_chk), r9(kv_chk)
    );
    fprintf(stderr, "TRANSFORMER time_ms=%.4f\n", ms);

    free(k_cache);
    free(v_cache);
    free_model(&m);
    return 0;
}
