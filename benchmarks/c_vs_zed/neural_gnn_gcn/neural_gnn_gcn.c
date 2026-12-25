/*
 * Deterministic 2-Layer Graph Convolutional Network (GCN) Benchmark (C99 Reference).
 *
 * Workload:
 *   1. Deterministic Barabasi-Albert preferential-attachment scale-free undirected graph
 *      (N = 512 * scale nodes, m = 3 edges/node + self-loops) in symmetric normalized
 *      CSR format: A_hat = D_tilde^(-1/2) * (A + I) * D_tilde^(-1/2).
 *   2. Homophilous 4-class node labels and noisy 16-dim node features X.
 *   3. 20 epochs of full-graph 2-layer GCN training:
 *      - Layer 1: S1 = A_hat * X (CSR SpMM), Z1 = S1 * W1 + b1, H1 = ReLU(Z1)
 *      - Layer 2: S2 = A_hat * H1 (CSR SpMM), Z2 = S2 * W2 + b2
 *      - Loss:    Softmax Cross-Entropy (deterministic polynomial exp/log)
 *      - Backward: dZ2, dW2, db2, dS2, dH1 = A_hat^T * dS2 (CSR SpMM), dZ1 (ReLU), dW1, db1
 *      - Optimizer: Adam (lr=0.05, beta1=0.9, beta2=0.999, eps=1e-8)
 *   4. Prints deterministic summary metrics and IEEE-754 FNV-1a 64-bit hex checksums.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BASE_NODES = 512,
    M_ATTACH = 3,
    F_IN = 16,
    F_HID = 16,
    F_OUT = 4,
    EPOCHS = 20,
    OFF_W1 = 0,
    OFF_B1 = F_IN * F_HID,
    OFF_W2 = OFF_B1 + F_HID,
    OFF_B2 = OFF_W2 + F_HID * F_OUT,
    N_PARAMS = OFF_B2 + F_OUT
};

static const double LN2_C = 0.693147180559945309417232121458176568;
static const double INV_LN2_C = 1.442695040888963407359924681001892137;
static const double SQRT2_C = 1.414213562373095145474621858738828450;

typedef struct {
    int n_nodes;
    int n_undir;
    int nnz;
    int max_deg;
    int *row_ptr;
    int *col_idx;
    double *vals;
    int *labels;
    double *x;
} CsrGraph;

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static int64_t quant_round(double x, double sc) {
    double v = x * sc;
    return (int64_t)(v >= 0.0 ? v + 0.5 : v - 0.5);
}

static uint64_t fnv_init(void) {
    return UINT64_C(0xcbf29ce484222325);
}

static uint64_t fnv_u32(uint64_t h, uint32_t v) {
    for (int k = 0; k < 4; k++) {
        h ^= (uint64_t)((v >> (k * 8)) & 0xffu);
        h *= UINT64_C(0x100000001b3);
    }
    return h;
}

static uint64_t fnv_f64(uint64_t h, double x) {
    uint64_t bits = 0;
    if (x != 0.0) {
        memcpy(&bits, &x, sizeof(bits));
    }
    h = fnv_u32(h, (uint32_t)(bits & 0xffffffffu));
    return fnv_u32(h, (uint32_t)(bits >> 32));
}

static uint64_t fnv_arr(const double *a, int len) {
    uint64_t h = fnv_init();
    for (int i = 0; i < len; i++) {
        h = fnv_f64(h, a[i]);
    }
    return h;
}

static double poly_exp(double x) {
    if (x < -40.0) {
        return 0.0;
    }
    double sc = x * INV_LN2_C;
    int k = (int)(sc >= 0.0 ? sc + 0.5 : sc - 0.5);
    double r = x - (double)k * LN2_C;
    double p3 = 1.0 + r * (1.0 / 6.0) * (1.0 + r * (1.0 / 7.0) * (1.0 + r * (1.0 / 8.0) * (1.0 + r * (1.0 / 9.0))));
    double p6 = 1.0 + r * (1.0 / 3.0) * (1.0 + r * (1.0 / 4.0) * (1.0 + r * (1.0 / 5.0) * p3));
    double p8 = 1.0 + r * (1.0 + r * 0.5 * p6);
    int n = k < 0 ? -k : k;
    double f = k < 0 ? 0.5 : 2.0;
    double res = p8;
    for (int i = 0; i < n; i++) {
        res *= f;
    }
    return res;
}

static double poly_log(double x) {
    double m = x;
    int e = 0;
    while (m >= SQRT2_C) {
        m *= 0.5;
        e += 1;
    }
    double u = (m - 1.0) / (m + 1.0);
    double u2 = u * u;
    double p = 1.0 + u2 * (1.0 / 3.0 + u2 * (1.0 / 5.0 + u2 * (1.0 / 7.0
        + u2 * (1.0 / 9.0 + u2 * (1.0 / 11.0 + u2 * (1.0 / 13.0))))));
    return (double)e * LN2_C + 2.0 * u * p;
}

static void build_graph(int n, CsrGraph *g) {
    int n_undir = 6 + (n - 4) * M_ATTACH;
    int nnz = 2 * n_undir + n;
    int *eu = (int *)malloc((size_t)n_undir * sizeof(int));
    int *ev = (int *)malloc((size_t)n_undir * sizeof(int));
    int *stubs = (int *)malloc((size_t)(2 * n_undir) * sizeof(int));
    int *deg = (int *)malloc((size_t)n * sizeof(int));
    int *labels = (int *)malloc((size_t)n * sizeof(int));
    double *inv_sd = (double *)malloc((size_t)n * sizeof(double));
    int *row_ptr = (int *)malloc((size_t)(n + 1) * sizeof(int));
    int *cursor = (int *)malloc((size_t)n * sizeof(int));
    int *col_idx = (int *)malloc((size_t)nnz * sizeof(int));
    double *vals = (double *)malloc((size_t)nnz * sizeof(double));
    double *x = (double *)malloc((size_t)(n * F_IN) * sizeof(double));

    for (int u = 0; u < n; u++) {
        deg[u] = 1;
    }
    int ec = 0;
    int sc = 0;
    for (int a = 0; a < 4; a++) {
        labels[a] = a;
        for (int b = a + 1; b < 4; b++) {
            eu[ec] = a;
            ev[ec] = b;
            ec++;
            stubs[sc++] = a;
            stubs[sc++] = b;
            deg[a]++;
            deg[b]++;
        }
    }
    int64_t rng = 1337421LL + (int64_t)n * 31LL;
    for (int u = 4; u < n; u++) {
        int t0 = -1;
        int t1 = -1;
        for (int m = 0; m < M_ATTACH; m++) {
            rng = lcg_next(rng);
            int cand = stubs[(int)(rng % (int64_t)sc)];
            while (cand == u || cand == t0 || cand == t1) {
                cand = (cand + 1) % u;
            }
            if (m == 0) {
                t0 = cand;
            } else if (m == 1) {
                t1 = cand;
            }
            eu[ec] = u;
            ev[ec] = cand;
            ec++;
            stubs[sc++] = u;
            stubs[sc++] = cand;
            deg[u]++;
            deg[cand]++;
        }
        rng = lcg_next(rng);
        if ((rng % 4) != 0) {
            labels[u] = labels[t0];
        } else {
            labels[u] = (int)((u + rng) % F_OUT);
        }
    }

    int max_deg = 0;
    int acc = 0;
    for (int u = 0; u < n; u++) {
        if (deg[u] > max_deg) {
            max_deg = deg[u];
        }
        inv_sd[u] = 1.0 / sqrt((double)deg[u]);
        row_ptr[u] = acc;
        cursor[u] = acc;
        acc += deg[u];
    }
    row_ptr[n] = acc;

    for (int u = 0; u < n; u++) {
        int pos = cursor[u];
        col_idx[pos] = u;
        vals[pos] = inv_sd[u] * inv_sd[u];
        cursor[u] = pos + 1;
    }
    for (int e = 0; e < n_undir; e++) {
        int u = eu[e];
        int v = ev[e];
        double w = inv_sd[u] * inv_sd[v];
        int pu = cursor[u];
        col_idx[pu] = v;
        vals[pu] = w;
        cursor[u] = pu + 1;
        int pv = cursor[v];
        col_idx[pv] = u;
        vals[pv] = w;
        cursor[v] = pv + 1;
    }

    int64_t frng = 918273645LL + (int64_t)n * 17LL;
    for (int u = 0; u < n; u++) {
        int c = labels[u];
        for (int f = 0; f < F_IN; f++) {
            frng = lcg_next(frng);
            double noise = ((double)(frng % 2001) - 1000.0) * 0.00055;
            double sig = (f / 4 == c) ? 0.45 : -0.15;
            double deg_term = (f % 4 == 0) ? (inv_sd[u] * 0.25) : 0.0;
            x[u * F_IN + f] = sig + noise + deg_term;
        }
    }

    free(eu);
    free(ev);
    free(stubs);
    free(deg);
    free(inv_sd);
    free(cursor);

    g->n_nodes = n;
    g->n_undir = n_undir;
    g->nnz = nnz;
    g->max_deg = max_deg;
    g->row_ptr = row_ptr;
    g->col_idx = col_idx;
    g->vals = vals;
    g->labels = labels;
    g->x = x;
}

static void init_params(double *p) {
    int64_t rng = 42424242LL;
    for (int i = 0; i < N_PARAMS; i++) {
        if ((i >= OFF_B1 && i < OFF_W2) || i >= OFF_B2) {
            p[i] = 0.0;
        } else {
            rng = lcg_next(rng);
            p[i] = ((double)(rng % 2001) - 1000.0) * 0.00025;
        }
    }
}

static void spmm_csr(const CsrGraph *g, const double *in_mat, double *out_mat, int width) {
    int n = g->n_nodes;
    for (int u = 0; u < n; u++) {
        int s = g->row_ptr[u];
        int e = g->row_ptr[u + 1];
        for (int f = 0; f < width; f++) {
            double acc = 0.0;
            for (int k = s; k < e; k++) {
                acc += g->vals[k] * in_mat[g->col_idx[k] * width + f];
            }
            out_mat[u * width + f] = acc;
        }
    }
}

static void layer1_dense_relu(
    int n,
    const double *s1,
    const double *p,
    double *z1,
    double *h1
) {
    for (int u = 0; u < n; u++) {
        for (int h = 0; h < F_HID; h++) {
            double acc = p[OFF_B1 + h];
            for (int f = 0; f < F_IN; f++) {
                acc += s1[u * F_IN + f] * p[OFF_W1 + f * F_HID + h];
            }
            z1[u * F_HID + h] = acc;
            h1[u * F_HID + h] = acc > 0.0 ? acc : 0.0;
        }
    }
}

static void layer2_loss_and_dz2(
    const CsrGraph *g,
    const double *s2,
    const double *p,
    double *dz2,
    double *out_loss,
    int *out_correct
) {
    int n = g->n_nodes;
    double inv_n = 1.0 / (double)n;
    double loss_sum = 0.0;
    int correct = 0;
    for (int u = 0; u < n; u++) {
        double z[F_OUT];
        int pred = 0;
        double max_z = -1.0e30;
        for (int c = 0; c < F_OUT; c++) {
            double acc = p[OFF_B2 + c];
            for (int h = 0; h < F_HID; h++) {
                acc += s2[u * F_HID + h] * p[OFF_W2 + h * F_OUT + c];
            }
            z[c] = acc;
            if (c == 0 || acc > max_z) {
                max_z = acc;
                pred = c;
            }
        }
        int y = g->labels[u];
        if (pred == y) {
            correct++;
        }
        double e0 = poly_exp(z[0] - max_z);
        double e1 = poly_exp(z[1] - max_z);
        double e2 = poly_exp(z[2] - max_z);
        double e3 = poly_exp(z[3] - max_z);
        double se = e0 + e1 + e2 + e3;
        loss_sum += poly_log(se) - (z[y] - max_z);
        double inv_se = 1.0 / se;
        dz2[u * F_OUT + 0] = (e0 * inv_se - (y == 0 ? 1.0 : 0.0)) * inv_n;
        dz2[u * F_OUT + 1] = (e1 * inv_se - (y == 1 ? 1.0 : 0.0)) * inv_n;
        dz2[u * F_OUT + 2] = (e2 * inv_se - (y == 2 ? 1.0 : 0.0)) * inv_n;
        dz2[u * F_OUT + 3] = (e3 * inv_se - (y == 3 ? 1.0 : 0.0)) * inv_n;
    }
    *out_loss = loss_sum * inv_n;
    *out_correct = correct;
}

static void layer2_backward(
    int n,
    const double *s2,
    const double *dz2,
    const double *p,
    double *grads,
    double *ds2
) {
    for (int h = 0; h < F_HID; h++) {
        for (int c = 0; c < F_OUT; c++) {
            double acc = 0.0;
            for (int u = 0; u < n; u++) {
                acc += s2[u * F_HID + h] * dz2[u * F_OUT + c];
            }
            grads[OFF_W2 + h * F_OUT + c] = acc;
        }
    }
    for (int c = 0; c < F_OUT; c++) {
        double acc = 0.0;
        for (int u = 0; u < n; u++) {
            acc += dz2[u * F_OUT + c];
        }
        grads[OFF_B2 + c] = acc;
    }
    for (int u = 0; u < n; u++) {
        for (int h = 0; h < F_HID; h++) {
            double acc = 0.0;
            for (int c = 0; c < F_OUT; c++) {
                acc += dz2[u * F_OUT + c] * p[OFF_W2 + h * F_OUT + c];
            }
            ds2[u * F_HID + h] = acc;
        }
    }
}

static void layer1_backward(
    int n,
    const double *s1,
    const double *z1,
    const double *dh1,
    double *grads
) {
    for (int f = 0; f < F_IN; f++) {
        for (int h = 0; h < F_HID; h++) {
            double acc = 0.0;
            for (int u = 0; u < n; u++) {
                double dz = z1[u * F_HID + h] > 0.0 ? dh1[u * F_HID + h] : 0.0;
                acc += s1[u * F_IN + f] * dz;
            }
            grads[OFF_W1 + f * F_HID + h] = acc;
        }
    }
    for (int h = 0; h < F_HID; h++) {
        double acc = 0.0;
        for (int u = 0; u < n; u++) {
            acc += z1[u * F_HID + h] > 0.0 ? dh1[u * F_HID + h] : 0.0;
        }
        grads[OFF_B1 + h] = acc;
    }
}

static double adam_step(
    double *p,
    double *m,
    double *v,
    const double *grads,
    double inv_bc1,
    double inv_bc2
) {
    double gsq = 0.0;
    for (int i = 0; i < N_PARAMS; i++) {
        double gi = grads[i];
        gsq += gi * gi;
        double mi = 0.9 * m[i] + 0.1 * gi;
        double vi = 0.999 * v[i] + 0.001 * gi * gi;
        m[i] = mi;
        v[i] = vi;
        double mhat = mi * inv_bc1;
        double vhat = vi * inv_bc2;
        p[i] = p[i] - 0.05 * mhat / (sqrt(vhat) + 1.0e-8);
    }
    return sqrt(gsq);
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) {
        return def_val;
    }
    int64_t acc = 0;
    for (const char *p = s; *p; p++) {
        if (*p < '0' || *p > '9' || acc > 1000000) {
            return def_val;
        }
        acc = acc * 10 + (*p - '0');
    }
    return (acc > 0 && acc <= 1000000) ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = argc > 1 ? parse_pos_int(argv[1], 1) : 1;
    int n = BASE_NODES * scale;
    CsrGraph g;
    build_graph(n, &g);

    double p[N_PARAMS];
    double m[N_PARAMS];
    double v[N_PARAMS];
    double grads[N_PARAMS];
    init_params(p);
    for (int i = 0; i < N_PARAMS; i++) {
        m[i] = 0.0;
        v[i] = 0.0;
        grads[i] = 0.0;
    }

    double *s1 = (double *)calloc((size_t)(n * F_IN), sizeof(double));
    double *z1 = (double *)calloc((size_t)(n * F_HID), sizeof(double));
    double *h1 = (double *)calloc((size_t)(n * F_HID), sizeof(double));
    double *s2 = (double *)calloc((size_t)(n * F_HID), sizeof(double));
    double *dz2 = (double *)calloc((size_t)(n * F_OUT), sizeof(double));
    double *ds2 = (double *)calloc((size_t)(n * F_HID), sizeof(double));
    double *dh1 = (double *)calloc((size_t)(n * F_HID), sizeof(double));

    double b1p = 1.0;
    double b2p = 1.0;
    double init_loss = 0.0;
    double mid_loss = 0.0;
    double final_loss = 0.0;
    int init_corr = 0;
    int final_corr = 0;
    double final_gnorm = 0.0;
    uint64_t lhash = fnv_init();
    lhash = fnv_u32(lhash, (uint32_t)g.n_nodes);
    lhash = fnv_u32(lhash, (uint32_t)g.n_undir);
    lhash = fnv_u32(lhash, (uint32_t)g.nnz);
    lhash = fnv_u32(lhash, (uint32_t)g.max_deg);

    for (int ep = 0; ep < EPOCHS; ep++) {
        spmm_csr(&g, g.x, s1, F_IN);
        layer1_dense_relu(n, s1, p, z1, h1);
        spmm_csr(&g, h1, s2, F_HID);
        double loss = 0.0;
        int corr = 0;
        layer2_loss_and_dz2(&g, s2, p, dz2, &loss, &corr);
        layer2_backward(n, s2, dz2, p, grads, ds2);
        spmm_csr(&g, ds2, dh1, F_HID);
        layer1_backward(n, s1, z1, dh1, grads);
        b1p *= 0.9;
        b2p *= 0.999;
        final_gnorm = adam_step(p, m, v, grads, 1.0 / (1.0 - b1p), 1.0 / (1.0 - b2p));
        if (ep == 0) {
            init_loss = loss;
            init_corr = corr;
        }
        if (ep == EPOCHS / 2) {
            mid_loss = loss;
        }
        final_loss = loss;
        final_corr = corr;
        lhash = fnv_u32(fnv_f64(lhash, loss), (uint32_t)corr);
    }

    uint64_t wh = fnv_f64(fnv_arr(p, N_PARAMS), final_gnorm);
    uint64_t gh = fnv_arr(grads, N_PARAMS);
    int64_t init_acc_bps = ((int64_t)init_corr * 10000LL) / (int64_t)n;
    int64_t final_acc_bps = ((int64_t)final_corr * 10000LL) / (int64_t)n;

    printf(
        "neural_gnn_gcn scale=%d nodes=%d edges=%d nnz=%d max_deg=%d epochs=%d params=%d\n",
        scale,
        g.n_nodes,
        g.n_undir,
        g.nnz,
        g.max_deg,
        EPOCHS,
        N_PARAMS
    );
    printf(
        "metrics init_loss_e6=%lld mid_loss_e6=%lld final_loss_e6=%lld"
        " init_acc_bps=%lld final_acc_bps=%lld gnorm_e6=%lld\n",
        (long long)quant_round(init_loss, 1.0e6),
        (long long)quant_round(mid_loss, 1.0e6),
        (long long)quant_round(final_loss, 1.0e6),
        (long long)init_acc_bps,
        (long long)final_acc_bps,
        (long long)quant_round(final_gnorm, 1.0e6)
    );
    printf(
        "checksum loss_fnv64=%016llx w_fnv64=%016llx g_fnv64=%016llx\n",
        (unsigned long long)lhash,
        (unsigned long long)wh,
        (unsigned long long)gh
    );

    free(s1);
    free(z1);
    free(h1);
    free(s2);
    free(dz2);
    free(ds2);
    free(dh1);
    free(g.row_ptr);
    free(g.col_idx);
    free(g.vals);
    free(g.labels);
    free(g.x);
    return 0;
}
