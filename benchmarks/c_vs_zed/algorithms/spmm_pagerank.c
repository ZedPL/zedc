/* Deterministic RMAT/Watts-Strogatz CSR SpMM (K=8) & 20-step Damped PageRank.
 *
 * Workload:
 *   1. Deterministic hybrid Watts-Strogatz ring lattice + RMAT power-law rewiring
 *      directed graph (N = 2048 * scale nodes, variable out-degree 4..12, avg 8),
 *      transposed into CSR (A^T) via O(N + E) counting sort with weights 1/out_deg(u).
 *   2. 20-step damped PageRank SpMV (d = 0.85) over CSR A^T.
 *   3. CSR x dense-block (K = 8) SpMM (Y = A^T * X) with 8-way column blocking.
 *   4. Bit-exact IEEE-754 64-bit FNV-1a checksums of final ranks and SpMM output.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BASE_NODES = 2048,
    PR_STEPS = 20,
    SPMM_K = 8
};

static const double DAMP = 0.85;
static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

typedef struct {
    int n;
    int nnz;
    int *row_ptr;
    int *col_idx;
    double *val;
} CsrMat;

static inline uint32_t rng_next(uint32_t s) {
    return (uint32_t)(s * 1664525u + 1013904223u);
}

static inline uint64_t fnv64_step(uint64_t h, uint64_t v) {
    return (h ^ v) * FNV64_PRIME;
}

static uint64_t vec_bits_fnv64(const double *a, int len) {
    uint64_t h = FNV64_OFFSET;
    for (int i = 0; i < len; i++) {
        double x = a[i];
        uint64_t bits = 0;
        if (x != 0.0) {
            memcpy(&bits, &x, sizeof(bits));
        }
        h = fnv64_step(h, bits);
    }
    return h;
}

static int floor_log2(int n) {
    int b = 0;
    int v = n;
    while (v > 1) {
        v >>= 1;
        b++;
    }
    return b;
}

static int64_t round_i64(double x) {
    double adj = (x >= 0.0) ? (x + 0.5) : (x - 0.5);
    return (int64_t)adj;
}

static int rmat_sample(uint32_t *rng_io, int bits, int u, int n) {
    uint32_t rng = *rng_io;
    int acc = 0;
    for (int b = 0; b < bits; b++) {
        rng = rng_next(rng);
        int bit = ((rng & 3u) == 0u) ? 1 : 0;
        acc = (acc << 1) | bit;
    }
    *rng_io = rng;
    int v = acc % n;
    return (v == u) ? ((u + 1) % n) : v;
}

static CsrMat build_rmat_ws_csr(int n) {
    int bits = floor_log2(n);
    int total_edges = 0;
    for (int u = 0; u < n; u++) total_edges += 4 + (u % 9);

    int *edge_src = (int *)malloc((size_t)total_edges * sizeof(int));
    int *edge_dst = (int *)malloc((size_t)total_edges * sizeof(int));
    int *in_deg = (int *)calloc((size_t)n, sizeof(int));
    int *row_ptr = (int *)malloc((size_t)(n + 1) * sizeof(int));
    int *cursor = (int *)malloc((size_t)n * sizeof(int));
    int *col_idx = (int *)malloc((size_t)total_edges * sizeof(int));
    double *val = (double *)malloc((size_t)total_edges * sizeof(double));
    if (!edge_src || !edge_dst || !in_deg || !row_ptr || !cursor || !col_idx || !val) {
        fprintf(stderr, "oom\n");
        exit(1);
    }

    uint32_t rng = 2463534242u;
    int e_idx = 0;
    for (int u = 0; u < n; u++) {
        int deg = 4 + (u % 9);
        int half = deg / 2;
        for (int d = 0; d < deg; d++) {
            int delta = (d < half) ? (d + 1) : (n - (d - half + 1));
            int v = (u + delta) % n;
            rng = rng_next(rng);
            if ((rng & 3u) == 0u) v = rmat_sample(&rng, bits, u, n);
            edge_src[e_idx] = u;
            edge_dst[e_idx] = v;
            in_deg[v]++;
            e_idx++;
        }
    }

    int off = 0;
    for (int i = 0; i < n; i++) {
        row_ptr[i] = off;
        cursor[i] = off;
        off += in_deg[i];
    }
    row_ptr[n] = off;

    for (int e = 0; e < total_edges; e++) {
        int u = edge_src[e];
        int v = edge_dst[e];
        int pos = cursor[v];
        col_idx[pos] = u;
        val[pos] = 1.0 / (double)(4 + (u % 9));
        cursor[v] = pos + 1;
    }

    free(edge_src);
    free(edge_dst);
    free(in_deg);
    free(cursor);

    CsrMat mat = {n, total_edges, row_ptr, col_idx, val};
    return mat;
}

static void run_pagerank(const CsrMat *a, double *rank, double *tmp) {
    int n = a->n;
    double inv_n = 1.0 / (double)n;
    double base = (1.0 - DAMP) * inv_n;
    for (int i = 0; i < n; i++) {
        rank[i] = inv_n;
    }

    for (int step = 0; step < PR_STEPS; step++) {
        for (int r = 0; r < n; r++) {
            int s = a->row_ptr[r];
            int e = a->row_ptr[r + 1];
            double acc = 0.0;
            for (int k = s; k < e; k++) {
                acc = acc + a->val[k] * rank[a->col_idx[k]];
            }
            tmp[r] = base + DAMP * acc;
        }
        for (int i = 0; i < n; i++) {
            rank[i] = tmp[i];
        }
    }
}

static void build_dense_x(const double *rank, int n, double *x) {
    for (int i = 0; i < n; i++) {
        double ri = rank[i];
        int base_idx = i * SPMM_K;
        for (int c = 0; c < SPMM_K; c++) {
            int m = ((i * 7 + c * 13) % 17) - 8;
            x[base_idx + c] = ri * (double)(c + 1) + (double)m * 0.0625;
        }
    }
}

static void run_csr_spmm_k8(const CsrMat *a, const double *x, double *y) {
    int n = a->n;
    for (int r = 0; r < n; r++) {
        int s = a->row_ptr[r];
        int e = a->row_ptr[r + 1];
        double a0 = 0.0, a1 = 0.0, a2 = 0.0, a3 = 0.0;
        double a4 = 0.0, a5 = 0.0, a6 = 0.0, a7 = 0.0;
        for (int k = s; k < e; k++) {
            double w = a->val[k];
            int xb = a->col_idx[k] * SPMM_K;
            a0 = a0 + w * x[xb + 0];
            a1 = a1 + w * x[xb + 1];
            a2 = a2 + w * x[xb + 2];
            a3 = a3 + w * x[xb + 3];
            a4 = a4 + w * x[xb + 4];
            a5 = a5 + w * x[xb + 5];
            a6 = a6 + w * x[xb + 6];
            a7 = a7 + w * x[xb + 7];
        }
        int yb = r * SPMM_K;
        y[yb + 0] = a0;
        y[yb + 1] = a1;
        y[yb + 2] = a2;
        y[yb + 3] = a3;
        y[yb + 4] = a4;
        y[yb + 5] = a5;
        y[yb + 6] = a6;
        y[yb + 7] = a7;
    }
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        int v = atoi(argv[1]);
        if (v > 0) scale = v;
    }

    int n = BASE_NODES * scale;
    CsrMat mat = build_rmat_ws_csr(n);

    double *rank = (double *)malloc((size_t)n * sizeof(double));
    double *tmp = (double *)malloc((size_t)n * sizeof(double));
    double *x = (double *)malloc((size_t)(n * SPMM_K) * sizeof(double));
    double *y = (double *)malloc((size_t)(n * SPMM_K) * sizeof(double));
    if (!rank || !tmp || !x || !y) {
        fprintf(stderr, "oom\n");
        return 1;
    }

    run_pagerank(&mat, rank, tmp);
    build_dense_x(rank, n, x);
    run_csr_spmm_k8(&mat, x, y);

    double rank_sum = 0.0;
    for (int i = 0; i < n; i++) {
        rank_sum = rank_sum + rank[i];
    }
    uint64_t rank_fnv = vec_bits_fnv64(rank, n);
    uint64_t spmm_fnv = vec_bits_fnv64(y, n * SPMM_K);
    int64_t rank_sum_e6 = round_i64(rank_sum * 1.0e6);

    printf("bench=spmm_pagerank scale=%d nodes=%d edges=%d pr_steps=%d spmm_k=%d\n",
           scale, n, mat.nnz, PR_STEPS, SPMM_K);
    printf("result rank_fnv64=%016llx spmm_fnv64=%016llx rank_sum_e6=%lld\n",
           (unsigned long long)rank_fnv, (unsigned long long)spmm_fnv,
           (long long)rank_sum_e6);

    free(rank);
    free(tmp);
    free(x);
    free(y);
    free(mat.row_ptr);
    free(mat.col_idx);
    free(mat.val);
    return 0;
}
