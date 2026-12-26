/*
 * Speculative Decoding Draft Tree Verifier with Rejection Sampling & KV-Prefix Rewind (C99).
 *
 * Implements Medusa/Eagle-style multi-branch draft tree verification:
 *   - 16-node speculative draft tree (depth <= 4, branching 2-3) with ancestor attention mask
 *   - Target transformer layer (RMSNorm, Q/K/V/O, tree-masked multi-head attention over committed
 *     KV prefix + tree ancestors, SwiGLU FFN, LM head softmax) in non-contracting IEEE-754 f64
 *   - Leviathan/SpecInfer tree rejection sampling with residual distribution recovery & bonus token
 *   - KV-cache prefix gather-compact & rejected-branch slot rewind
 *   - Deterministic 31-bit LCG PRNG, bit-exact custom exp(), and 64-bit FNV-1a checksums
 *
 * Build: gcc -O3 -ffp-contract=off -Wall -Wextra ml_speculative_tree_verify.c -o c.bin -lm
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define D_MODEL 32
#define N_HEADS 4
#define HEAD_DIM 8
#define FFN_DIM 48
#define VOCAB_SIZE 64
#define TREE_NODES 16
#define MAX_SEQ 192
#define INIT_PREFIX 24
#define STEPS_PER_SCALE 40
#define U32_MASK 4294967295ULL

typedef struct {
    uint64_t hi;
    uint64_t lo;
} Hash64;

typedef struct {
    int64_t steps;
    int64_t draft_nodes;
    int64_t accepted_tokens;
    int64_t rejected_branches;
    int64_t bonus_tokens;
    int64_t kv_rewound_slots;
    int64_t prefix_resets;
    int64_t max_accept_depth;
    double kv_energy;
    Hash64 h_tok;
    Hash64 h_kv;
} Stats;

typedef struct {
    /* Static model weights */
    double emb[VOCAB_SIZE * D_MODEL];
    double wq[D_MODEL * D_MODEL];
    double wk[D_MODEL * D_MODEL];
    double wv[D_MODEL * D_MODEL];
    double wo[D_MODEL * D_MODEL];
    double wg[D_MODEL * FFN_DIM];
    double wu[D_MODEL * FFN_DIM];
    double wd[FFN_DIM * D_MODEL];
    double lm_head[D_MODEL * VOCAB_SIZE];
    double draft_head[D_MODEL * VOCAB_SIZE];

    /* Fixed 16-node speculative tree topology */
    int64_t parent[TREE_NODES];
    int64_t depth[TREE_NODES];
    int64_t anc_mask[TREE_NODES * TREE_NODES];

    /* Committed KV cache + scratch tail */
    double kv_k[MAX_SEQ * D_MODEL];
    double kv_v[MAX_SEQ * D_MODEL];

    /* Per-step draft & verification buffers */
    int64_t draft_tok[TREE_NODES];
    double draft_prob[TREE_NODES];
    double draft_dist[TREE_NODES * VOCAB_SIZE];
    double x_in[TREE_NODES * D_MODEL];
    double x_norm[TREE_NODES * D_MODEL];
    double q_mat[TREE_NODES * D_MODEL];
    double k_tree[TREE_NODES * D_MODEL];
    double v_tree[TREE_NODES * D_MODEL];
    double attn_out[TREE_NODES * D_MODEL];
    double h_mid[TREE_NODES * D_MODEL];
    double h_ffn[TREE_NODES * D_MODEL];
    double p_target[TREE_NODES * VOCAB_SIZE];
    double scores[MAX_SEQ];
    double tmp_probs[VOCAB_SIZE];
    double res_probs[VOCAB_SIZE];
    int64_t accept_nodes[TREE_NODES];
    int64_t accept_toks[TREE_NODES];

    int64_t prefix_len;
    int64_t last_tok;
    int64_t rng;
} VerifierState;

static int64_t lcg_next(int64_t s) {
    return (((s & 2147483647LL) * 1103515245LL) + 12345LL) & 2147483647LL;
}

static double lcg_u01(int64_t s) {
    return (double)(s & 2147483647LL) / 2147483648.0;
}

static double lcg_signed(int64_t s, double scale) {
    return (lcg_u01(s) * 2.0 - 1.0) * scale;
}

static int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? (x + 0.5) : (x - 0.5));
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
    double p1 = 1.0 / 362880.0
                + r * (1.0 / 3628800.0 + r * (1.0 / 39916800.0 + r * (1.0 / 479001600.0)));
    double p2 = 1.0 / 120.0 + r * (1.0 / 720.0 + r * (1.0 / 5040.0 + r * (1.0 / 40320.0 + r * p1)));
    double p = 1.0 + r * (1.0 + r * (0.5 + r * (1.0 / 6.0 + r * (1.0 / 24.0 + r * p2))));
    int64_t e = k >= 0 ? k : -k;
    double base = k >= 0 ? 2.0 : 0.5;
    double sc = 1.0;
    while (e > 0) {
        if ((e & 1LL) != 0) {
            sc = sc * base;
        }
        e = e >> 1;
        if (e > 0) {
            base = base * base;
        }
    }
    return p * sc;
}

static double fast_silu(double x) {
    return x / (1.0 + fast_exp(0.0 - x));
}

static Hash64 fnv64_step(Hash64 h, int64_t v) {
    uint64_t hi = h.hi;
    uint64_t lo = h.lo;
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        uint64_t b = (uv >> (k * 8)) & 255ULL;
        uint64_t x = lo ^ b;
        uint64_t p = x * 435ULL;
        uint64_t nhi = (hi * 435ULL + (x & 16777215ULL) * 256ULL + (p >> 32)) & U32_MASK;
        hi = nhi;
        lo = p & U32_MASK;
    }
    Hash64 out;
    out.hi = hi;
    out.lo = lo;
    return out;
}

static int64_t init_weights_arr(double *arr, int n, int64_t rng, double scale) {
    int64_t s = rng;
    for (int i = 0; i < n; i++) {
        s = lcg_next(s);
        arr[i] = lcg_signed(s, scale);
    }
    return s;
}

static void init_tree_topology(VerifierState *st) {
    const int64_t parents[TREE_NODES] = {-1, 0, 0, 0, 1, 1, 2, 2, 3, 4, 4, 5, 6, 7, 9, 11};
    const int64_t depths[TREE_NODES] = {0, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4};
    for (int u = 0; u < TREE_NODES; u++) {
        st->parent[u] = parents[u];
        st->depth[u] = depths[u];
    }
    for (int i = 0; i < TREE_NODES * TREE_NODES; i++) {
        st->anc_mask[i] = 0;
    }
    for (int u = 0; u < TREE_NODES; u++) {
        int64_t cur = u;
        while (cur >= 0) {
            st->anc_mask[u * TREE_NODES + cur] = 1;
            cur = st->parent[cur];
        }
    }
}

static void init_prefix_kv(VerifierState *st, int64_t seed_offset) {
    int64_t s = lcg_next(st->rng ^ ((seed_offset * 2654435761LL) & 2147483647LL));
    for (int i = 0; i < MAX_SEQ * D_MODEL; i++) {
        st->kv_k[i] = 0.0;
        st->kv_v[i] = 0.0;
    }
    for (int t = 0; t < INIT_PREFIX; t++) {
        for (int d = 0; d < D_MODEL; d++) {
            s = lcg_next(s);
            st->kv_k[t * D_MODEL + d] = lcg_signed(s, 0.35);
            s = lcg_next(s);
            st->kv_v[t * D_MODEL + d] = lcg_signed(s, 0.35);
        }
    }
    s = lcg_next(s);
    st->last_tok = s % VOCAB_SIZE;
    st->prefix_len = INIT_PREFIX;
    st->rng = s;
}

static void init_state(VerifierState *st) {
    int64_t s = 135792468LL;
    s = init_weights_arr(st->emb, VOCAB_SIZE * D_MODEL, s, 0.45);
    s = init_weights_arr(st->wq, D_MODEL * D_MODEL, s, 0.22);
    s = init_weights_arr(st->wk, D_MODEL * D_MODEL, s, 0.22);
    s = init_weights_arr(st->wv, D_MODEL * D_MODEL, s, 0.22);
    s = init_weights_arr(st->wo, D_MODEL * D_MODEL, s, 0.22);
    s = init_weights_arr(st->wg, D_MODEL * FFN_DIM, s, 0.20);
    s = init_weights_arr(st->wu, D_MODEL * FFN_DIM, s, 0.20);
    s = init_weights_arr(st->wd, FFN_DIM * D_MODEL, s, 0.20);
    s = init_weights_arr(st->lm_head, D_MODEL * VOCAB_SIZE, s, 0.28);
    for (int i = 0; i < D_MODEL * VOCAB_SIZE; i++) {
        s = lcg_next(s);
        st->draft_head[i] = st->lm_head[i] * 0.85 + lcg_signed(s, 0.14);
    }
    st->rng = s;
    init_tree_topology(st);
    init_prefix_kv(st, 0);
}

static void rmsnorm_row(const double *src, int src_off, double *dst, int dst_off) {
    double sq = 0.0;
    for (int d = 0; d < D_MODEL; d++) {
        double v = src[src_off + d];
        sq = sq + v * v;
    }
    double inv = 1.0 / sqrt(sq / (double)D_MODEL + 1.0e-6);
    for (int d = 0; d < D_MODEL; d++) {
        dst[dst_off + d] = src[src_off + d] * inv;
    }
}

static void softmax_vocab(const double *logits, double *probs) {
    double mx = logits[0];
    for (int v = 1; v < VOCAB_SIZE; v++) {
        if (logits[v] > mx) {
            mx = logits[v];
        }
    }
    double sum = 0.0;
    for (int v = 0; v < VOCAB_SIZE; v++) {
        double e = fast_exp(logits[v] - mx);
        probs[v] = e;
        sum = sum + e;
    }
    double inv = 1.0 / sum;
    for (int v = 0; v < VOCAB_SIZE; v++) {
        probs[v] = probs[v] * inv;
    }
}

static void build_draft_tree(VerifierState *st) {
    st->draft_tok[0] = st->last_tok;
    st->draft_prob[0] = 1.0;

    int64_t child_rank[TREE_NODES];
    for (int u = 0; u < TREE_NODES; u++) {
        child_rank[u] = 0;
    }

    for (int u = 0; u < TREE_NODES; u++) {
        if (u > 0) {
            int64_t p = st->parent[u];
            int64_t rk = child_rank[p];
            child_rank[p] = rk + 1;
            int64_t best_tok = 0;
            for (int v = 0; v < VOCAB_SIZE; v++) {
                st->tmp_probs[v] = st->draft_dist[p * VOCAB_SIZE + v];
            }
            for (int r = 0; r <= rk; r++) {
                int64_t argmax = 0;
                double best_p = -1.0;
                for (int v = 0; v < VOCAB_SIZE; v++) {
                    if (st->tmp_probs[v] > best_p) {
                        best_p = st->tmp_probs[v];
                        argmax = v;
                    }
                }
                best_tok = argmax;
                if (r < rk) {
                    st->tmp_probs[argmax] = -2.0;
                }
            }
            st->draft_tok[u] = best_tok;
            st->draft_prob[u] = st->draft_dist[p * VOCAB_SIZE + best_tok];
        }

        int64_t tok = st->draft_tok[u];
        int64_t pos = st->prefix_len + st->depth[u];
        for (int v = 0; v < VOCAB_SIZE; v++) {
            double acc = 0.0;
            for (int d = 0; d < D_MODEL; d++) {
                double pe = ((double)(((pos + d) % 13) - 6)) * 0.03;
                double x = st->emb[tok * D_MODEL + d] + pe;
                acc = acc + x * st->draft_head[d * VOCAB_SIZE + v];
            }
            st->tmp_probs[v] = acc * 2.2;
        }
        softmax_vocab(st->tmp_probs, &st->draft_dist[u * VOCAB_SIZE]);
    }
}

static void target_tree_forward(VerifierState *st) {
    for (int u = 0; u < TREE_NODES; u++) {
        int64_t tok = st->draft_tok[u];
        int64_t pos = st->prefix_len + st->depth[u];
        for (int d = 0; d < D_MODEL; d++) {
            double pe = ((double)(((pos + d) % 13) - 6)) * 0.03;
            st->x_in[u * D_MODEL + d] = st->emb[tok * D_MODEL + d] + pe;
        }
        rmsnorm_row(st->x_in, u * D_MODEL, st->x_norm, u * D_MODEL);
    }

    for (int u = 0; u < TREE_NODES; u++) {
        int uoff = u * D_MODEL;
        for (int c = 0; c < D_MODEL; c++) {
            double sq = 0.0;
            double sk = 0.0;
            double sv = 0.0;
            for (int d = 0; d < D_MODEL; d++) {
                double x = st->x_norm[uoff + d];
                int widx = d * D_MODEL + c;
                sq = sq + x * st->wq[widx];
                sk = sk + x * st->wk[widx];
                sv = sv + x * st->wv[widx];
            }
            st->q_mat[uoff + c] = sq;
            st->k_tree[uoff + c] = sk;
            st->v_tree[uoff + c] = sv;
            int koff = (int)(st->prefix_len + u) * D_MODEL + c;
            st->kv_k[koff] = sk;
            st->kv_v[koff] = sv;
        }
    }

    double inv_hd = 1.0 / sqrt((double)HEAD_DIM);
    int64_t plen = st->prefix_len;
    for (int u = 0; u < TREE_NODES; u++) {
        for (int h = 0; h < N_HEADS; h++) {
            int hoff = h * HEAD_DIM;
            int qbase = u * D_MODEL + hoff;
            double mx = -1.0e30;

            for (int t = 0; t < plen; t++) {
                int kbase = t * D_MODEL + hoff;
                double dot = 0.0;
                for (int i = 0; i < HEAD_DIM; i++) {
                    dot = dot + st->q_mat[qbase + i] * st->kv_k[kbase + i];
                }
                double sc = dot * inv_hd;
                st->scores[t] = sc;
                if (sc > mx) {
                    mx = sc;
                }
            }
            for (int v = 0; v < TREE_NODES; v++) {
                if (st->anc_mask[u * TREE_NODES + v] != 0) {
                    int kbase = (int)(plen + v) * D_MODEL + hoff;
                    double dot = 0.0;
                    for (int i = 0; i < HEAD_DIM; i++) {
                        dot = dot + st->q_mat[qbase + i] * st->kv_k[kbase + i];
                    }
                    double sc = dot * inv_hd;
                    st->scores[plen + v] = sc;
                    if (sc > mx) {
                        mx = sc;
                    }
                } else {
                    st->scores[plen + v] = -1.0e30;
                }
            }

            double sum = 0.0;
            for (int t = 0; t < plen; t++) {
                double e = fast_exp(st->scores[t] - mx);
                st->scores[t] = e;
                sum = sum + e;
            }
            for (int v = 0; v < TREE_NODES; v++) {
                if (st->anc_mask[u * TREE_NODES + v] != 0) {
                    double e = fast_exp(st->scores[plen + v] - mx);
                    st->scores[plen + v] = e;
                    sum = sum + e;
                } else {
                    st->scores[plen + v] = 0.0;
                }
            }
            double inv_sum = 1.0 / sum;

            for (int i = 0; i < HEAD_DIM; i++) {
                double acc = 0.0;
                for (int t = 0; t < plen; t++) {
                    acc = acc + (st->scores[t] * inv_sum) * st->kv_v[t * D_MODEL + hoff + i];
                }
                for (int v = 0; v < TREE_NODES; v++) {
                    if (st->anc_mask[u * TREE_NODES + v] != 0) {
                        acc = acc + (st->scores[plen + v] * inv_sum)
                                        * st->kv_v[(plen + v) * D_MODEL + hoff + i];
                    }
                }
                st->attn_out[qbase + i] = acc;
            }
        }
    }

    for (int u = 0; u < TREE_NODES; u++) {
        int uoff = u * D_MODEL;
        for (int c = 0; c < D_MODEL; c++) {
            double acc = 0.0;
            for (int d = 0; d < D_MODEL; d++) {
                acc = acc + st->attn_out[uoff + d] * st->wo[d * D_MODEL + c];
            }
            st->h_mid[uoff + c] = st->x_in[uoff + c] + acc;
        }
        rmsnorm_row(st->h_mid, uoff, st->x_norm, uoff);

        double ffn_hid[FFN_DIM];
        for (int j = 0; j < FFN_DIM; j++) {
            double sg = 0.0;
            double su = 0.0;
            for (int d = 0; d < D_MODEL; d++) {
                double x = st->x_norm[uoff + d];
                sg = sg + x * st->wg[d * FFN_DIM + j];
                su = su + x * st->wu[d * FFN_DIM + j];
            }
            ffn_hid[j] = fast_silu(sg) * su;
        }
        for (int c = 0; c < D_MODEL; c++) {
            double acc = 0.0;
            for (int j = 0; j < FFN_DIM; j++) {
                acc = acc + ffn_hid[j] * st->wd[j * D_MODEL + c];
            }
            st->h_ffn[uoff + c] = st->h_mid[uoff + c] + acc;
        }
        rmsnorm_row(st->h_ffn, uoff, st->x_norm, uoff);

        for (int v = 0; v < VOCAB_SIZE; v++) {
            double acc = 0.0;
            for (int d = 0; d < D_MODEL; d++) {
                acc = acc + st->x_norm[uoff + d] * st->lm_head[d * VOCAB_SIZE + v];
            }
            st->tmp_probs[v] = acc * 2.2;
        }
        softmax_vocab(st->tmp_probs, &st->p_target[u * VOCAB_SIZE]);
    }
}

static int64_t sample_cdf(const double *probs, double u) {
    double cdf = 0.0;
    for (int v = 0; v < VOCAB_SIZE; v++) {
        cdf = cdf + probs[v];
        if (u < cdf) {
            return v;
        }
    }
    return VOCAB_SIZE - 1;
}

static void verify_and_rewind(VerifierState *st, Stats *stats) {
    int64_t cur = 0;
    int64_t n_acc = 1;
    st->accept_nodes[0] = 0;
    st->accept_toks[0] = st->draft_tok[0];
    int64_t accepted_depth = 0;

    while (1) {
        int64_t matched_child = -1;
        int64_t had_child = 0;
        for (int c = 1; c < TREE_NODES; c++) {
            if (st->parent[c] == cur) {
                had_child = 1;
                int64_t tok = st->draft_tok[c];
                double p = st->p_target[cur * VOCAB_SIZE + tok];
                double q = st->draft_prob[c];
                double denom = q > 1.0e-12 ? q : 1.0e-12;
                double ratio = p / denom;
                double alpha = ratio < 1.0 ? ratio : 1.0;

                st->rng = lcg_next(st->rng);
                double u = lcg_u01(st->rng);
                if (u < alpha) {
                    matched_child = c;
                    break;
                } else {
                    stats->rejected_branches = stats->rejected_branches + 1;
                }
            }
        }
        if (matched_child >= 0) {
            st->accept_nodes[n_acc] = matched_child;
            st->accept_toks[n_acc] = st->draft_tok[matched_child];
            n_acc = n_acc + 1;
            accepted_depth = accepted_depth + 1;
            cur = matched_child;
        } else {
            double sum = 0.0;
            for (int v = 0; v < VOCAB_SIZE; v++) {
                double pv = st->p_target[cur * VOCAB_SIZE + v];
                double qv = had_child != 0 ? st->draft_dist[cur * VOCAB_SIZE + v] : 0.0;
                double diff = pv - qv;
                double rv = diff > 0.0 ? diff : 0.0;
                st->res_probs[v] = rv;
                sum = sum + rv;
            }
            if (sum > 1.0e-12) {
                double inv = 1.0 / sum;
                for (int v = 0; v < VOCAB_SIZE; v++) {
                    st->res_probs[v] = st->res_probs[v] * inv;
                }
            } else {
                for (int v = 0; v < VOCAB_SIZE; v++) {
                    st->res_probs[v] = st->p_target[cur * VOCAB_SIZE + v];
                }
            }
            st->rng = lcg_next(st->rng);
            int64_t bonus_tok = sample_cdf(st->res_probs, lcg_u01(st->rng));
            st->last_tok = bonus_tok;
            stats->bonus_tokens = stats->bonus_tokens + 1;
            stats->h_tok = fnv64_step(stats->h_tok, bonus_tok);
            break;
        }
    }

    if (accepted_depth > stats->max_accept_depth) {
        stats->max_accept_depth = accepted_depth;
    }

    int64_t plen = st->prefix_len;
    for (int j = 0; j < n_acc; j++) {
        int64_t src_node = st->accept_nodes[j];
        int dst_off = (int)(plen + j) * D_MODEL;
        int src_off = (int)src_node * D_MODEL;
        for (int d = 0; d < D_MODEL; d++) {
            double kv = st->k_tree[src_off + d];
            double vv = st->v_tree[src_off + d];
            st->kv_k[dst_off + d] = kv;
            st->kv_v[dst_off + d] = vv;
            stats->kv_energy = stats->kv_energy + kv * kv + vv * vv;
        }
        stats->h_tok = fnv64_step(stats->h_tok, st->accept_toks[j]);
    }
    for (int j = (int)n_acc; j < TREE_NODES; j++) {
        int off = (int)(plen + j) * D_MODEL;
        for (int d = 0; d < D_MODEL; d++) {
            st->kv_k[off + d] = 0.0;
            st->kv_v[off + d] = 0.0;
        }
    }

    int64_t rewound = TREE_NODES - n_acc;
    st->prefix_len = plen + n_acc;
    stats->steps = stats->steps + 1;
    stats->draft_nodes = stats->draft_nodes + TREE_NODES;
    stats->accepted_tokens = stats->accepted_tokens + n_acc;
    stats->kv_rewound_slots = stats->kv_rewound_slots + rewound;

    int last_slot = (int)(st->prefix_len - 1) * D_MODEL;
    for (int d = 0; d < D_MODEL; d++) {
        stats->h_kv = fnv64_step(stats->h_kv, round_i64(st->kv_k[last_slot + d] * 1.0e6));
        stats->h_kv = fnv64_step(stats->h_kv, round_i64(st->kv_v[last_slot + d] * 1.0e6));
    }

    if (st->prefix_len + TREE_NODES + 2 >= MAX_SEQ) {
        stats->prefix_resets = stats->prefix_resets + 1;
        init_prefix_kv(st, stats->steps);
    }
}

static int64_t parse_scale(int argc, char **argv) {
    if (argc <= 1) {
        return 1;
    }
    const char *s = argv[1];
    int64_t a = 0;
    int ok = s[0] != '\0';
    for (int i = 0; s[i] != '\0' && ok; i++) {
        int d = (int)(unsigned char)s[i] - 48;
        if (d >= 0 && d <= 9 && a <= 1000000) {
            a = a * 10 + d;
        } else {
            ok = 0;
        }
    }
    return (ok && a > 0 && a <= 1000000) ? a : 1;
}

int main(int argc, char **argv) {
    int64_t scale = parse_scale(argc, argv);
    int64_t total_steps = scale * STEPS_PER_SCALE;

    VerifierState *st = (VerifierState *)calloc(1, sizeof(VerifierState));
    if (!st) {
        return 1;
    }
    init_state(st);

    Stats stats;
    stats.steps = 0;
    stats.draft_nodes = 0;
    stats.accepted_tokens = 0;
    stats.rejected_branches = 0;
    stats.bonus_tokens = 0;
    stats.kv_rewound_slots = 0;
    stats.prefix_resets = 0;
    stats.max_accept_depth = 0;
    stats.kv_energy = 0.0;
    stats.h_tok.hi = 3421674724ULL;
    stats.h_tok.lo = 2216829733ULL;
    stats.h_kv.hi = 3421674724ULL;
    stats.h_kv.lo = 2216829733ULL;

    for (int64_t step = 0; step < total_steps; step++) {
        build_draft_tree(st);
        target_tree_forward(st);
        verify_and_rewind(st, &stats);
    }

    int64_t mean_acc_e4 = round_i64(((double)stats.accepted_tokens * 10000.0) / (double)stats.steps);
    int64_t kv_en_e4 = round_i64(stats.kv_energy * 10000.0);

    printf("ml_speculative_tree_verify scale=%lld steps=%lld tree_nodes=%d d_model=%d heads=%d"
           " vocab=%d max_seq=%d\n",
           (long long)scale, (long long)stats.steps, TREE_NODES, D_MODEL, N_HEADS, VOCAB_SIZE,
           MAX_SEQ);
    printf("stats draft_nodes=%lld accepted=%lld rejected_branches=%lld bonus=%lld"
           " kv_rewound=%lld prefix_resets=%lld max_depth=%lld\n",
           (long long)stats.draft_nodes, (long long)stats.accepted_tokens,
           (long long)stats.rejected_branches, (long long)stats.bonus_tokens,
           (long long)stats.kv_rewound_slots, (long long)stats.prefix_resets,
           (long long)stats.max_accept_depth);
    printf("result mean_accept_e4=%lld kv_energy_e4=%lld tok_fnv64=%08llx%08llx"
           " kv_fnv64=%08llx%08llx\n",
           (long long)mean_acc_e4, (long long)kv_en_e4, (unsigned long long)stats.h_tok.hi,
           (unsigned long long)stats.h_tok.lo, (unsigned long long)stats.h_kv.hi,
           (unsigned long long)stats.h_kv.lo);

    free(st);
    return 0;
}
