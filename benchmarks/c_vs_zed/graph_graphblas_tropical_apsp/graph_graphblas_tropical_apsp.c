/*
 * Algebraic Tropical (min, +) Semiring CSR Sparse-Matrix SpGEMM Multi-Source
 * Shortest-Path & Bellman-Ford Fixed-Point Relaxation Benchmark (C99).
 *
 * Builds deterministic weighted directed graphs (~8k nodes, ~80k edges) in CSR
 * format with ring spines, 64-node community clusters, and variable-degree
 * long-range arcs. Solves 32-source shortest paths via GraphBLAS-style tropical
 * (min, +) CSR SpGEMM (Gustavson row-by-row SPA with stamped O(1) reset and
 * sparse frontier masking), cross-verifies 8 strided sources against full-sweep
 * Bellman-Ford fixed-point relaxation, validates global Bellman optimality over
 * all 32 sources and all edges, and emits a deterministic 64-bit FNV-1a digest.
 *
 * Bit-exact parity with Pure Zed (`graph_graphblas_tropical_apsp.zed`).
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define TROPICAL_INF 1000000000000LL
#define N_NODES 8192
#define N_SOURCES 32
#define BF_STRIDE 4
#define CLUSTER_SIZE 64
#define MAX_SPGEMM_ITERS 64
#define MAX_BF_SWEEPS 64

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

typedef struct {
    int64_t n;
    int64_t m;
    int64_t *row_ptr;
    int64_t *col_idx;
    int64_t *weight;
} CsrGraph;

typedef struct {
    int64_t *dist;
    int64_t iters;
    int64_t nnz_pushed;
    int64_t relax_ops;
} SpgemmRes;

typedef struct {
    int64_t sweeps;
    int64_t relax_ops;
    int64_t mismatch;
} BfRes;

typedef struct {
    int64_t reachable;
    int64_t dist_sum;
    int64_t max_dist;
    int64_t ok;
} VerifyRes;

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static Hash64 fnv_init(void) {
    Hash64 h;
    h.hi = 3421674724U;
    h.lo = 2216829733U;
    return h;
}

static Hash64 fnv_step(Hash64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    uint64_t xlo = (uint64_t)(h.lo ^ (uint32_t)(uv & 0xFFFFFFFFULL));
    uint64_t xhi = (uint64_t)(h.hi ^ (uint32_t)((uv >> 32) & 0xFFFFFFFFULL));
    uint64_t plo = xlo * 435ULL;
    Hash64 out;
    out.hi = (uint32_t)((xhi * 435ULL + xlo * 256ULL + (plo >> 32)) & 0xFFFFFFFFULL);
    out.lo = (uint32_t)(plo & 0xFFFFFFFFULL);
    return out;
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || s[0] == '\0') {
        return def_val;
    }
    int64_t acc = 0;
    for (size_t i = 0; s[i] != '\0'; ++i) {
        unsigned char c = (unsigned char)s[i];
        if (c < '0' || c > '9') {
            return def_val;
        }
        int64_t next = acc * 10 + (int64_t)(c - '0');
        if (next > 1000000) {
            return def_val;
        }
        acc = next;
    }
    return acc > 0 ? acc : def_val;
}

static int64_t parse_cli_scale(int argc, char **argv) {
    int64_t scale = 1;
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            scale = parse_pos_int(argv[i + 1], 1);
            break;
        }
        if (argv[i][0] != '-') {
            scale = parse_pos_int(argv[i], 1);
            break;
        }
    }
    if (scale < 1) {
        scale = 1;
    }
    return scale;
}

static CsrGraph build_weighted_digraph_csr(int64_t n, int64_t seed0) {
    int64_t max_edges = n * 14;
    int64_t *row_ptr = (int64_t *)malloc((size_t)(n + 1) * sizeof(int64_t));
    int64_t *col_idx = (int64_t *)malloc((size_t)max_edges * sizeof(int64_t));
    int64_t *weight = (int64_t *)malloc((size_t)max_edges * sizeof(int64_t));
    if (!row_ptr || !col_idx || !weight) {
        fprintf(stderr, "allocation failed\n");
        exit(1);
    }

    int64_t m = 0;
    int64_t rng = seed0;
    for (int64_t u = 0; u < n; ++u) {
        row_ptr[u] = m;

        rng = lcg_next(rng);
        col_idx[m] = (u + 1) % n;
        weight[m] = 1 + (rng % 17);
        m += 1;

        rng = lcg_next(rng);
        col_idx[m] = (u + 3) % n;
        weight[m] = 2 + (rng % 23);
        m += 1;

        rng = lcg_next(rng);
        col_idx[m] = (u + n - 1) % n;
        weight[m] = 3 + (rng % 29);
        m += 1;

        int64_t cbase = (u / CLUSTER_SIZE) * CLUSTER_SIZE;
        int64_t coff = u % CLUSTER_SIZE;

        rng = lcg_next(rng);
        int64_t d1 = 1 + (rng % (CLUSTER_SIZE - 1));
        rng = lcg_next(rng);
        col_idx[m] = cbase + ((coff + d1) % CLUSTER_SIZE);
        weight[m] = 4 + (rng % 47);
        m += 1;

        rng = lcg_next(rng);
        int64_t d2 = 1 + (rng % (CLUSTER_SIZE - 1));
        rng = lcg_next(rng);
        col_idx[m] = cbase + ((coff + d2) % CLUSTER_SIZE);
        weight[m] = 5 + (rng % 53);
        m += 1;

        rng = lcg_next(rng);
        int64_t k_long = 2 + (rng % 7);
        for (int64_t j = 0; j < k_long; ++j) {
            rng = lcg_next(rng);
            int64_t raw_v = rng % n;
            int64_t v = (raw_v == u) ? ((u + 17) % n) : raw_v;
            rng = lcg_next(rng);
            col_idx[m] = v;
            weight[m] = 12 + (rng % 189);
            m += 1;
        }
    }
    row_ptr[n] = m;

    CsrGraph g;
    g.n = n;
    g.m = m;
    g.row_ptr = row_ptr;
    g.col_idx = col_idx;
    g.weight = weight;
    return g;
}

static void free_csr_graph(CsrGraph *g) {
    free(g->row_ptr);
    free(g->col_idx);
    free(g->weight);
}

static int64_t *build_sources(int64_t n, int64_t k, int64_t seed0) {
    int64_t *sources = (int64_t *)malloc((size_t)k * sizeof(int64_t));
    if (!sources) {
        fprintf(stderr, "allocation failed\n");
        exit(1);
    }
    int64_t stride = n / k;
    int64_t rng = seed0;
    for (int64_t s = 0; s < k; ++s) {
        rng = lcg_next(rng);
        sources[s] = (s * stride + (rng % stride)) % n;
    }
    return sources;
}

static SpgemmRes run_tropical_spgemm(const CsrGraph *g, const int64_t *sources, int64_t k) {
    int64_t n = g->n;
    int64_t kn = k * n;
    int64_t *dist = (int64_t *)malloc((size_t)kn * sizeof(int64_t));
    int64_t *f_row_ptr = (int64_t *)malloc((size_t)(k + 1) * sizeof(int64_t));
    int64_t *nf_row_ptr = (int64_t *)malloc((size_t)(k + 1) * sizeof(int64_t));
    int64_t *f_col = (int64_t *)malloc((size_t)kn * sizeof(int64_t));
    int64_t *f_val = (int64_t *)malloc((size_t)kn * sizeof(int64_t));
    int64_t *nf_col = (int64_t *)malloc((size_t)kn * sizeof(int64_t));
    int64_t *nf_val = (int64_t *)malloc((size_t)kn * sizeof(int64_t));
    int64_t *spa_val = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *spa_stamp = (int64_t *)calloc((size_t)n, sizeof(int64_t));
    int64_t *touched = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    if (!dist || !f_row_ptr || !nf_row_ptr || !f_col || !f_val || !nf_col || !nf_val || !spa_val
        || !spa_stamp || !touched) {
        fprintf(stderr, "allocation failed\n");
        exit(1);
    }

    for (int64_t i = 0; i < kn; ++i) {
        dist[i] = TROPICAL_INF;
    }
    for (int64_t i = 0; i < n; ++i) {
        spa_val[i] = TROPICAL_INF;
    }
    for (int64_t s = 0; s < k; ++s) {
        int64_t src = sources[s];
        dist[s * n + src] = 0;
        f_row_ptr[s] = s;
        f_col[s] = src;
        f_val[s] = 0;
    }
    f_row_ptr[k] = k;

    int64_t f_nnz = k;
    int64_t iters = 0;
    int64_t nnz_pushed = 0;
    int64_t relax_ops = 0;
    int64_t stamp = 0;

    while (f_nnz > 0 && iters < MAX_SPGEMM_ITERS) {
        int64_t nf_nnz = 0;
        nf_row_ptr[0] = 0;
        for (int64_t s = 0; s < k; ++s) {
            int64_t f_start = f_row_ptr[s];
            int64_t f_end = f_row_ptr[s + 1];
            if (f_start < f_end) {
                stamp += 1;
                int64_t t_len = 0;
                for (int64_t fi = f_start; fi < f_end; ++fi) {
                    int64_t u = f_col[fi];
                    int64_t du = f_val[fi];
                    int64_t e_start = g->row_ptr[u];
                    int64_t e_end = g->row_ptr[u + 1];
                    for (int64_t e = e_start; e < e_end; ++e) {
                        int64_t v = g->col_idx[e];
                        int64_t cand = du + g->weight[e];
                        relax_ops += 1;
                        if (spa_stamp[v] != stamp) {
                            spa_stamp[v] = stamp;
                            spa_val[v] = cand;
                            touched[t_len] = v;
                            t_len += 1;
                        } else if (cand < spa_val[v]) {
                            spa_val[v] = cand;
                        }
                    }
                }
                int64_t row_off = s * n;
                for (int64_t ti = 0; ti < t_len; ++ti) {
                    int64_t v = touched[ti];
                    int64_t pv = spa_val[v];
                    int64_t d_idx = row_off + v;
                    if (pv < dist[d_idx]) {
                        dist[d_idx] = pv;
                        nf_col[nf_nnz] = v;
                        nf_val[nf_nnz] = pv;
                        nf_nnz += 1;
                    }
                }
            }
            nf_row_ptr[s + 1] = nf_nnz;
        }
        nnz_pushed += nf_nnz;
        iters += 1;
        f_nnz = nf_nnz;

        int64_t *tmp = f_row_ptr;
        f_row_ptr = nf_row_ptr;
        nf_row_ptr = tmp;

        tmp = f_col;
        f_col = nf_col;
        nf_col = tmp;

        tmp = f_val;
        f_val = nf_val;
        nf_val = tmp;
    }

    free(f_row_ptr);
    free(nf_row_ptr);
    free(f_col);
    free(f_val);
    free(nf_col);
    free(nf_val);
    free(spa_val);
    free(spa_stamp);
    free(touched);

    SpgemmRes res;
    res.dist = dist;
    res.iters = iters;
    res.nnz_pushed = nnz_pushed;
    res.relax_ops = relax_ops;
    return res;
}

static BfRes run_bellman_ford_verify(
    const CsrGraph *g,
    const int64_t *sources,
    int64_t k,
    const int64_t *spgemm_dist
) {
    int64_t n = g->n;
    int64_t *d = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    if (!d) {
        fprintf(stderr, "allocation failed\n");
        exit(1);
    }

    int64_t tot_sweeps = 0;
    int64_t tot_relax = 0;
    int64_t mismatch = 0;

    for (int64_t s = 0; s < k; s += BF_STRIDE) {
        for (int64_t i = 0; i < n; ++i) {
            d[i] = TROPICAL_INF;
        }
        d[sources[s]] = 0;
        int64_t sweep = 0;
        int changed = 1;
        while (changed && sweep < MAX_BF_SWEEPS) {
            changed = 0;
            for (int64_t u = 0; u < n; ++u) {
                int64_t du = d[u];
                if (du < TROPICAL_INF) {
                    int64_t e_start = g->row_ptr[u];
                    int64_t e_end = g->row_ptr[u + 1];
                    for (int64_t e = e_start; e < e_end; ++e) {
                        int64_t v = g->col_idx[e];
                        int64_t cand = du + g->weight[e];
                        tot_relax += 1;
                        if (cand < d[v]) {
                            d[v] = cand;
                            changed = 1;
                        }
                    }
                }
            }
            sweep += 1;
        }
        tot_sweeps += sweep;

        int64_t row_off = s * n;
        for (int64_t i = 0; i < n; ++i) {
            if (d[i] != spgemm_dist[row_off + i]) {
                mismatch += 1;
            }
        }
    }

    free(d);
    BfRes res;
    res.sweeps = tot_sweeps;
    res.relax_ops = tot_relax;
    res.mismatch = mismatch;
    return res;
}

static VerifyRes verify_tropical_apsp(
    const CsrGraph *g,
    const int64_t *sources,
    int64_t k,
    const int64_t *dist,
    int64_t bf_mismatch
) {
    int64_t n = g->n;
    int64_t reachable = 0;
    int64_t dist_sum = 0;
    int64_t max_dist = 0;
    int64_t src_err = 0;
    int64_t opt_err = 0;

    for (int64_t s = 0; s < k; ++s) {
        int64_t row_off = s * n;
        if (dist[row_off + sources[s]] != 0) {
            src_err += 1;
        }
        for (int64_t u = 0; u < n; ++u) {
            int64_t du = dist[row_off + u];
            if (du < TROPICAL_INF) {
                reachable += 1;
                dist_sum += du;
                if (du > max_dist) {
                    max_dist = du;
                }
                int64_t e_start = g->row_ptr[u];
                int64_t e_end = g->row_ptr[u + 1];
                for (int64_t e = e_start; e < e_end; ++e) {
                    int64_t v = g->col_idx[e];
                    if (du + g->weight[e] < dist[row_off + v]) {
                        opt_err += 1;
                    }
                }
            }
        }
    }

    VerifyRes res;
    res.reachable = reachable;
    res.dist_sum = dist_sum;
    res.max_dist = max_dist;
    res.ok = (bf_mismatch == 0 && src_err == 0 && opt_err == 0) ? 1 : 0;
    return res;
}

static Hash64 hash_instance(
    Hash64 h,
    int64_t kn,
    const int64_t *dist,
    SpgemmRes sr,
    BfRes br,
    VerifyRes vr
) {
    h = fnv_step(h, sr.iters);
    h = fnv_step(h, sr.nnz_pushed);
    h = fnv_step(h, sr.relax_ops);
    h = fnv_step(h, br.sweeps);
    h = fnv_step(h, br.relax_ops);
    h = fnv_step(h, vr.reachable);
    h = fnv_step(h, vr.dist_sum);
    h = fnv_step(h, vr.max_dist);
    h = fnv_step(h, vr.ok);
    for (int64_t i = 0; i < kn; ++i) {
        h = fnv_step(h, dist[i]);
    }
    return h;
}

int main(int argc, char **argv) {
    int64_t scale = parse_cli_scale(argc, argv);
    int64_t n_inst = scale;
    int64_t tot_nodes = 0;
    int64_t tot_edges = 0;
    int64_t tot_sources = 0;
    int64_t tot_spgemm_iters = 0;
    int64_t tot_spgemm_nnz = 0;
    int64_t tot_spgemm_relax = 0;
    int64_t tot_bf_sweeps = 0;
    int64_t tot_bf_relax = 0;
    int64_t tot_reachable = 0;
    int64_t tot_dist_sum = 0;
    int64_t max_dist_all = 0;
    int64_t tot_ok = 0;
    Hash64 h = fnv_init();

    for (int64_t idx = 0; idx < n_inst; ++idx) {
        int64_t seed_g = (174928361LL + idx * 2654435761LL) & 2147483647LL;
        int64_t seed_s = (918273645LL + idx * 1013904223LL) & 2147483647LL;
        CsrGraph g = build_weighted_digraph_csr(N_NODES, seed_g);
        int64_t *sources = build_sources(N_NODES, N_SOURCES, seed_s);
        SpgemmRes sr = run_tropical_spgemm(&g, sources, N_SOURCES);
        BfRes br = run_bellman_ford_verify(&g, sources, N_SOURCES, sr.dist);
        VerifyRes vr = verify_tropical_apsp(&g, sources, N_SOURCES, sr.dist, br.mismatch);

        tot_nodes += g.n;
        tot_edges += g.m;
        tot_sources += N_SOURCES;
        tot_spgemm_iters += sr.iters;
        tot_spgemm_nnz += sr.nnz_pushed;
        tot_spgemm_relax += sr.relax_ops;
        tot_bf_sweeps += br.sweeps;
        tot_bf_relax += br.relax_ops;
        tot_reachable += vr.reachable;
        tot_dist_sum += vr.dist_sum;
        if (vr.max_dist > max_dist_all) {
            max_dist_all = vr.max_dist;
        }
        tot_ok += vr.ok;
        h = hash_instance(h, g.n * N_SOURCES, sr.dist, sr, br, vr);

        free(sr.dist);
        free(sources);
        free_csr_graph(&g);
    }

    printf(
        "graph_graphblas_tropical_apsp scale=%" PRId64 " instances=%" PRId64 " nodes=%" PRId64
        " edges=%" PRId64 " sources=%" PRId64 " spgemm_iters=%" PRId64 " spgemm_nnz=%" PRId64
        " spgemm_relax=%" PRId64 " bf_sweeps=%" PRId64 " bf_relax=%" PRId64
        " reachable=%" PRId64 " dist_sum=%" PRId64 " max_dist=%" PRId64
        " verify_ok=%" PRId64 "/%" PRId64 " fnv64=%08" PRIx32 "%08" PRIx32 "\n",
        scale,
        n_inst,
        tot_nodes,
        tot_edges,
        tot_sources,
        tot_spgemm_iters,
        tot_spgemm_nnz,
        tot_spgemm_relax,
        tot_bf_sweeps,
        tot_bf_relax,
        tot_reachable,
        tot_dist_sum,
        max_dist_all,
        tot_ok,
        n_inst,
        h.hi,
        h.lo
    );
    return tot_ok == n_inst ? 0 : 1;
}
