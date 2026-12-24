/*
 * Sparse CSR PageRank + BiCGSTAB Iterative Linear Solver Benchmark (C99 Reference).
 *
 * Builds a deterministic scale-free directed graph in CSR layout (preferential
 * attachment with 5% dangling nodes), runs power-iteration damped PageRank
 * (d = 0.85, dangling mass redistribution, L1 residual stopping), then assembles
 * a non-symmetric strictly diagonally-dominant CSR linear system from the graph
 * with a PageRank-coupled right-hand side and solves A x = b via BiCGSTAB.
 * Reports exact converged scores, residuals, and a split-32-compatible FNV-1a
 * 64-bit checksum for byte-for-byte parity with Pure-Zed.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static const int BASE_NODES = 2048;
static const double PR_DAMPING = 0.85;
static const int MAX_PR_ITERS = 120;
static const double PR_TOL = 1.0e-11;
static const int MAX_BICG_ITERS = 120;
static const double BICG_REL_TOL2 = 1.0e-22;
static const double BREAKDOWN_EPS = 1.0e-30;

static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

static inline uint64_t fnv64_step(uint64_t h, int64_t v) {
    return (h ^ (uint64_t)v) * FNV64_PRIME;
}

static inline int64_t round_i64(double x) {
    double adj = (x >= 0.0) ? (x + 0.5) : (x - 0.5);
    return (int64_t)adj;
}

static inline double abs_f64(double x) {
    return (x >= 0.0) ? x : (0.0 - x);
}

static inline int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        char c = s[i];
        if (c < '0' || c > '9') {
            return def_val;
        }
        acc = acc * 10 + (int64_t)(c - '0');
        if (acc > 1000000) {
            return def_val;
        }
    }
    return acc > 0 ? (int)acc : def_val;
}

typedef struct {
    int n_nodes;
    int n_edges;
    int n_dangling;
    int *row_ptr;
    int *col_idx;
} CsrGraph;

typedef struct {
    int n;
    int nnz;
    int *row_ptr;
    int *col_idx;
    double *vals;
} CsrMatrix;

typedef struct {
    double *pr;
    int iters;
    double l1_res;
    double pr_sum;
    int top_node;
    double top_score;
} PageRankResult;

typedef struct {
    double *x;
    int iters;
    double res_l2;
    double x_sum;
} BiCGResult;

static int col_exists(const int *col_idx, int start, int end, int target) {
    for (int k = start; k < end; k++) {
        if (col_idx[k] == target) {
            return 1;
        }
    }
    return 0;
}

static CsrGraph build_scale_free_csr(int n_nodes) {
    int max_edges = n_nodes * 12;
    int *row_ptr = (int *)malloc((size_t)(n_nodes + 1) * sizeof(int));
    int *col_idx = (int *)malloc((size_t)max_edges * sizeof(int));

    int64_t rng = 1337421LL + (int64_t)n_nodes * 17LL;
    int pos = 0;
    int n_dangling = 0;

    for (int u = 0; u < n_nodes; u++) {
        row_ptr[u] = pos;
        if (u % 20 == 19) {
            n_dangling++;
            continue;
        }
        rng = lcg_next(rng);
        int deg = 4 + (int)(rng % 9);
        int row_start = pos;
        for (int j = 0; j < deg; j++) {
            rng = lcg_next(rng);
            int mode = (int)(rng & 3);
            rng = lcg_next(rng);
            int v;
            if (pos > 0 && mode != 0) {
                v = col_idx[(int)(rng % pos)];
            } else {
                v = (int)(rng % n_nodes);
            }
            if (v == u) {
                v = (v + 1) % n_nodes;
            }
            while (v == u || col_exists(col_idx, row_start, pos, v)) {
                v = (v + 1) % n_nodes;
            }
            col_idx[pos] = v;
            pos++;
        }
    }
    row_ptr[n_nodes] = pos;

    CsrGraph g;
    g.n_nodes = n_nodes;
    g.n_edges = pos;
    g.n_dangling = n_dangling;
    g.row_ptr = row_ptr;
    g.col_idx = col_idx;
    return g;
}

static CsrMatrix build_linear_system(const CsrGraph *g) {
    int n = g->n_nodes;
    int max_nnz = g->n_edges + n;
    int *row_ptr = (int *)malloc((size_t)(n + 1) * sizeof(int));
    int *col_idx = (int *)malloc((size_t)max_nnz * sizeof(int));
    double *vals = (double *)malloc((size_t)max_nnz * sizeof(double));

    int pos = 0;
    for (int u = 0; u < n; u++) {
        row_ptr[u] = pos;
        int start = g->row_ptr[u];
        int end = g->row_ptr[u + 1];
        int deg = end - start;
        double diag = 1.0 + 0.15 * (double)(u % 7) / 6.0;
        col_idx[pos] = u;
        vals[pos] = diag;
        pos++;
        if (deg > 0) {
            double scale_w = 0.72 / (double)deg;
            for (int k = start; k < end; k++) {
                int v = g->col_idx[k];
                double mod_w = 0.75 + 0.25 * (double)((u + v) % 5) / 4.0;
                col_idx[pos] = v;
                vals[pos] = 0.0 - scale_w * mod_w;
                pos++;
            }
        }
    }
    row_ptr[n] = pos;

    CsrMatrix m;
    m.n = n;
    m.nnz = pos;
    m.row_ptr = row_ptr;
    m.col_idx = col_idx;
    m.vals = vals;
    return m;
}

static PageRankResult run_pagerank(const CsrGraph *g) {
    int n = g->n_nodes;
    double inv_n = 1.0 / (double)n;
    double *pr = (double *)malloc((size_t)n * sizeof(double));
    double *nxt = (double *)malloc((size_t)n * sizeof(double));
    for (int i = 0; i < n; i++) {
        pr[i] = inv_n;
        nxt[i] = 0.0;
    }

    int it = 0;
    double l1_res = 1.0;
    while (it < MAX_PR_ITERS && l1_res > PR_TOL) {
        for (int i = 0; i < n; i++) {
            nxt[i] = 0.0;
        }
        double dangling_sum = 0.0;
        for (int u = 0; u < n; u++) {
            int start = g->row_ptr[u];
            int end = g->row_ptr[u + 1];
            int deg = end - start;
            if (deg == 0) {
                dangling_sum = dangling_sum + pr[u];
            } else {
                double contrib = PR_DAMPING * pr[u] / (double)deg;
                for (int k = start; k < end; k++) {
                    int v = g->col_idx[k];
                    nxt[v] = nxt[v] + contrib;
                }
            }
        }
        double base = (1.0 - PR_DAMPING + PR_DAMPING * dangling_sum) * inv_n;
        double diff_sum = 0.0;
        for (int i = 0; i < n; i++) {
            double val = nxt[i] + base;
            nxt[i] = val;
            diff_sum = diff_sum + abs_f64(val - pr[i]);
        }
        double *tmp = pr;
        pr = nxt;
        nxt = tmp;
        l1_res = diff_sum;
        it++;
    }

    double pr_sum = 0.0;
    int top_node = 0;
    double top_score = -1.0;
    for (int i = 0; i < n; i++) {
        pr_sum = pr_sum + pr[i];
        if (pr[i] > top_score) {
            top_score = pr[i];
            top_node = i;
        }
    }

    free(nxt);
    PageRankResult res;
    res.pr = pr;
    res.iters = it;
    res.l1_res = l1_res;
    res.pr_sum = pr_sum;
    res.top_node = top_node;
    res.top_score = top_score;
    return res;
}

static void csr_spmv(const CsrMatrix *m, const double *x, double *out) {
    int n = m->n;
    for (int r = 0; r < n; r++) {
        int start = m->row_ptr[r];
        int end = m->row_ptr[r + 1];
        double sum = 0.0;
        for (int k = start; k < end; k++) {
            sum = sum + m->vals[k] * x[m->col_idx[k]];
        }
        out[r] = sum;
    }
}

static double vec_dot(const double *a, const double *b, int n) {
    double sum = 0.0;
    for (int i = 0; i < n; i++) {
        sum = sum + a[i] * b[i];
    }
    return sum;
}

static BiCGResult run_bicgstab(const CsrMatrix *m, const double *pr) {
    int n = m->n;
    double fn = (double)n;
    double *b = (double *)malloc((size_t)n * sizeof(double));
    double *x = (double *)malloc((size_t)n * sizeof(double));
    double *r = (double *)malloc((size_t)n * sizeof(double));
    double *r_hat = (double *)malloc((size_t)n * sizeof(double));
    double *p = (double *)malloc((size_t)n * sizeof(double));
    double *v = (double *)malloc((size_t)n * sizeof(double));
    double *s = (double *)malloc((size_t)n * sizeof(double));
    double *t = (double *)malloc((size_t)n * sizeof(double));

    for (int i = 0; i < n; i++) {
        double bi = pr[i] * fn + 0.25 * (double)((i * 7 + 3) % 11) / 10.0;
        b[i] = bi;
        x[i] = 0.0;
        r[i] = bi;
        r_hat[i] = bi;
        p[i] = 0.0;
        v[i] = 0.0;
        s[i] = 0.0;
        t[i] = 0.0;
    }

    double b_norm2 = vec_dot(b, b, n);
    double tol2 = BICG_REL_TOL2 * b_norm2;
    double rho = 1.0;
    double alpha = 1.0;
    double omega = 1.0;
    int it = 0;
    int done = 0;

    while (it < MAX_BICG_ITERS && !done) {
        double rr = vec_dot(r, r, n);
        if (rr <= tol2) {
            done = 1;
            continue;
        }
        double rho_new = vec_dot(r_hat, r, n);
        if (abs_f64(rho_new) < BREAKDOWN_EPS) {
            done = 1;
            continue;
        }
        double beta = (rho_new / rho) * (alpha / omega);
        for (int i = 0; i < n; i++) {
            p[i] = r[i] + beta * (p[i] - omega * v[i]);
        }
        csr_spmv(m, p, v);
        double rhat_v = vec_dot(r_hat, v, n);
        if (abs_f64(rhat_v) < BREAKDOWN_EPS) {
            done = 1;
            continue;
        }
        double alpha_new = rho_new / rhat_v;
        for (int i = 0; i < n; i++) {
            s[i] = r[i] - alpha_new * v[i];
        }
        double ss = vec_dot(s, s, n);
        if (ss <= tol2) {
            for (int i = 0; i < n; i++) {
                x[i] = x[i] + alpha_new * p[i];
            }
            it++;
            done = 1;
            continue;
        }
        csr_spmv(m, s, t);
        double tt = vec_dot(t, t, n);
        if (tt < BREAKDOWN_EPS) {
            done = 1;
            continue;
        }
        double omega_new = vec_dot(t, s, n) / tt;
        for (int i = 0; i < n; i++) {
            x[i] = (x[i] + alpha_new * p[i]) + omega_new * s[i];
            r[i] = s[i] - omega_new * t[i];
        }
        rho = rho_new;
        alpha = alpha_new;
        omega = omega_new;
        it++;
        if (abs_f64(omega_new) < BREAKDOWN_EPS) {
            done = 1;
        }
    }

    csr_spmv(m, x, v);
    double true_rr = 0.0;
    double x_sum = 0.0;
    for (int i = 0; i < n; i++) {
        double diff = b[i] - v[i];
        true_rr = true_rr + diff * diff;
        x_sum = x_sum + x[i];
    }
    double res_l2 = sqrt(true_rr);

    free(b);
    free(r);
    free(r_hat);
    free(p);
    free(v);
    free(s);
    free(t);

    BiCGResult res;
    res.x = x;
    res.iters = it;
    res.res_l2 = res_l2;
    res.x_sum = x_sum;
    return res;
}

static uint64_t compute_checksum(const CsrGraph *g,
                                 const CsrMatrix *m,
                                 const PageRankResult *pr,
                                 const BiCGResult *bi) {
    uint64_t h = FNV64_OFFSET;
    h = fnv64_step(h, (int64_t)g->n_nodes);
    h = fnv64_step(h, (int64_t)g->n_edges);
    h = fnv64_step(h, (int64_t)g->n_dangling);
    h = fnv64_step(h, (int64_t)m->nnz);
    h = fnv64_step(h, (int64_t)pr->iters);
    h = fnv64_step(h, (int64_t)pr->top_node);
    h = fnv64_step(h, round_i64(pr->l1_res * 1.0e12));
    h = fnv64_step(h, round_i64(pr->top_score * 1.0e9));
    for (int i = 0; i < g->n_nodes; i++) {
        h = fnv64_step(h, round_i64(pr->pr[i] * 1.0e12));
    }
    h = fnv64_step(h, (int64_t)bi->iters);
    h = fnv64_step(h, round_i64(bi->res_l2 * 1.0e12));
    for (int i = 0; i < m->n; i++) {
        h = fnv64_step(h, round_i64(bi->x[i] * 1.0e8));
    }
    return h;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int n_nodes = BASE_NODES * scale;
    CsrGraph g = build_scale_free_csr(n_nodes);
    CsrMatrix m = build_linear_system(&g);
    PageRankResult pr = run_pagerank(&g);
    BiCGResult bi = run_bicgstab(&m, pr.pr);
    uint64_t h = compute_checksum(&g, &m, &pr, &bi);

    printf("pagerank_csr scale=%d nodes=%d edges=%d dangling=%d nnz=%d\n",
           scale, g.n_nodes, g.n_edges, g.n_dangling, m.nnz);
    printf("result pr_iters=%d pr_l1_e12=%lld pr_sum_e9=%lld pr_top_node=%d "
           "pr_top_e9=%lld bicg_iters=%d bicg_res_e12=%lld bicg_xsum_e6=%lld "
           "fnv64=%016llx\n",
           pr.iters,
           (long long)round_i64(pr.l1_res * 1.0e12),
           (long long)round_i64(pr.pr_sum * 1.0e9),
           pr.top_node,
           (long long)round_i64(pr.top_score * 1.0e9),
           bi.iters,
           (long long)round_i64(bi.res_l2 * 1.0e12),
           (long long)round_i64(bi.x_sum * 1.0e6),
           (unsigned long long)h);

    free(pr.pr);
    free(bi.x);
    free(m.row_ptr);
    free(m.col_idx);
    free(m.vals);
    free(g.row_ptr);
    free(g.col_idx);
    return 0;
}
