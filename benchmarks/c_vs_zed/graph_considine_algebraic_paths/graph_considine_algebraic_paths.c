/*
 * Considine / GraphBLAS Algebraic Graph Semiring Engine Benchmark (C99).
 *
 * Builds deterministic 4096-node weighted directed graphs in CSR format with
 * ring spines, 64-node community clusters, and variable-degree long-range
 * arcs. Executes sparse CSR matrix-vector (SpMV) powers and Gustavson
 * stamped-SPA sparse matrix-matrix (SpGEMM) powers across three algebraic
 * semirings:
 *   1. Min-Plus shortest paths:        (min, +)
 *   2. Max-Min widest bottleneck:      (max, min)
 *   3. Viterbi max-product & Log-Sum-Exp in Q16 log-probability space
 *
 * Verifies algebraic invariants (identity preservation and global
 * Log-Sum-Exp >= Viterbi dominance) and emits a deterministic 64-bit FNV-1a
 * checksum. Bit-exact parity with Pure Zed
 * (`graph_considine_algebraic_paths.zed`).
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define N_NODES 4096
#define N_SOURCES 16
#define CLUSTER_SIZE 64
#define SPMV_ITERS 12
#define SPGEMM_MAX_ITERS 8
#define SPGEMM_LSE_ITERS 5

#define INF_DIST 1000000000000LL
#define CAP_INF 1000000000LL
#define NEG_INF (-1000000000000LL)
#define NEG_INF_GUARD (-500000000000LL)
#define Q16_STEP 16384LL
#define LSE_CUTOFF 786432LL

static const int64_t LSE_LUT[49] = {
    45426, 37745, 31069, 25354, 20530, 16510, 13200, 10500, 8318, 6567,
    5170,  4061,  3184,  2493,  1950,  1523,  1189,  928,   724,  565,
    440,   343,   267,   208,   162,   126,   98,    77,    60,   47,
    36,    28,    22,    17,    13,    10,    8,     6,     5,    4,
    3,     2,     2,     1,     1,     1,     1,     1,     0
};

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

typedef struct {
    int64_t n;
    int64_t m;
    int64_t *row_ptr;
    int64_t *col_idx;
    int64_t *w_dist;
    int64_t *w_cap;
    int64_t *w_lprob;
} CsrGraph;

typedef struct {
    int64_t *mp;
    int64_t *mm;
    int64_t *vit;
    int64_t *lse;
    int64_t ops;
    int64_t ok;
} SpmvRes;

typedef struct {
    int64_t *dist;
    int64_t ops;
    int64_t ok;
} SpgemmOneRes;

typedef struct {
    int64_t *vit;
    int64_t *lse;
    int64_t ops;
    int64_t ok;
} SpgemmProbRes;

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

static int64_t log1p_exp_q16(int64_t d) {
    if (d <= -LSE_CUTOFF) {
        return 0;
    }
    int64_t x = -d;
    int64_t idx = x / Q16_STEP;
    int64_t rem = x % Q16_STEP;
    int64_t y0 = LSE_LUT[idx];
    int64_t y1 = LSE_LUT[idx + 1];
    return y0 - ((y0 - y1) * rem) / Q16_STEP;
}

static int64_t lse_add(int64_t a, int64_t b) {
    if (a <= NEG_INF_GUARD) {
        return b;
    }
    if (b <= NEG_INF_GUARD) {
        return a;
    }
    if (a >= b) {
        return a + log1p_exp_q16(b - a);
    }
    return b + log1p_exp_q16(a - b);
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
    return scale < 1 ? 1 : scale;
}

static void *xmalloc(size_t nbytes) {
    void *p = malloc(nbytes);
    if (!p) {
        fprintf(stderr, "allocation failed\n");
        exit(1);
    }
    return p;
}

static CsrGraph build_csr_graph(int64_t n, int64_t seed0) {
    int64_t max_e = n * 12;
    int64_t *row_ptr = (int64_t *)xmalloc((size_t)(n + 1) * sizeof(int64_t));
    int64_t *col_idx = (int64_t *)xmalloc((size_t)max_e * sizeof(int64_t));
    int64_t *w_dist = (int64_t *)xmalloc((size_t)max_e * sizeof(int64_t));
    int64_t *w_cap = (int64_t *)xmalloc((size_t)max_e * sizeof(int64_t));
    int64_t *w_lprob = (int64_t *)xmalloc((size_t)max_e * sizeof(int64_t));

    int64_t m = 0;
    int64_t rng = seed0;
    for (int64_t u = 0; u < n; ++u) {
        row_ptr[u] = m;

        int64_t spine_targets[3];
        spine_targets[0] = (u + 1) % n;
        spine_targets[1] = (u + 3) % n;
        spine_targets[2] = (u + n - 1) % n;
        for (int64_t s = 0; s < 3; ++s) {
            rng = lcg_next(rng);
            int64_t wd = 1 + s + (rng % (17 + s * 6));
            rng = lcg_next(rng);
            int64_t wc = 500 + (rng % 9501);
            rng = lcg_next(rng);
            int64_t wl = -4096 - (rng % 196609);
            col_idx[m] = spine_targets[s];
            w_dist[m] = wd;
            w_cap[m] = wc;
            w_lprob[m] = wl;
            m += 1;
        }

        int64_t cbase = (u / CLUSTER_SIZE) * CLUSTER_SIZE;
        int64_t coff = u % CLUSTER_SIZE;
        for (int64_t c = 0; c < 2; ++c) {
            rng = lcg_next(rng);
            int64_t d = 1 + (rng % (CLUSTER_SIZE - 1));
            rng = lcg_next(rng);
            int64_t wd = 4 + c + (rng % (47 + c * 6));
            rng = lcg_next(rng);
            int64_t wc = 200 + (rng % 8801);
            rng = lcg_next(rng);
            int64_t wl = -8192 - (rng % 229377);
            col_idx[m] = cbase + ((coff + d) % CLUSTER_SIZE);
            w_dist[m] = wd;
            w_cap[m] = wc;
            w_lprob[m] = wl;
            m += 1;
        }

        rng = lcg_next(rng);
        int64_t k_long = 2 + (rng % 5);
        for (int64_t j = 0; j < k_long; ++j) {
            rng = lcg_next(rng);
            int64_t raw_v = rng % n;
            int64_t v = (raw_v == u) ? ((u + 17) % n) : raw_v;
            rng = lcg_next(rng);
            int64_t wd = 12 + (rng % 189);
            rng = lcg_next(rng);
            int64_t wc = 100 + (rng % 7901);
            rng = lcg_next(rng);
            int64_t wl = -16384 - (rng % 245761);
            col_idx[m] = v;
            w_dist[m] = wd;
            w_cap[m] = wc;
            w_lprob[m] = wl;
            m += 1;
        }
    }
    row_ptr[n] = m;

    CsrGraph g;
    g.n = n;
    g.m = m;
    g.row_ptr = row_ptr;
    g.col_idx = col_idx;
    g.w_dist = w_dist;
    g.w_cap = w_cap;
    g.w_lprob = w_lprob;
    return g;
}

static void free_csr_graph(CsrGraph *g) {
    free(g->row_ptr);
    free(g->col_idx);
    free(g->w_dist);
    free(g->w_cap);
    free(g->w_lprob);
}

static int64_t *build_sources(int64_t n, int64_t k, int64_t seed0) {
    int64_t *sources = (int64_t *)xmalloc((size_t)k * sizeof(int64_t));
    int64_t stride = n / k;
    int64_t rng = seed0;
    for (int64_t s = 0; s < k; ++s) {
        rng = lcg_next(rng);
        sources[s] = (s * stride + (rng % stride)) % n;
    }
    return sources;
}

static SpmvRes run_spmv_three_semirings(const CsrGraph *g, const int64_t *sources) {
    int64_t n = g->n;
    int64_t *mp = (int64_t *)xmalloc((size_t)n * sizeof(int64_t));
    int64_t *mm = (int64_t *)xmalloc((size_t)n * sizeof(int64_t));
    int64_t *vit = (int64_t *)xmalloc((size_t)n * sizeof(int64_t));
    int64_t *lse = (int64_t *)xmalloc((size_t)n * sizeof(int64_t));
    int64_t *next_mp = (int64_t *)xmalloc((size_t)n * sizeof(int64_t));
    int64_t *next_mm = (int64_t *)xmalloc((size_t)n * sizeof(int64_t));
    int64_t *next_vit = (int64_t *)xmalloc((size_t)n * sizeof(int64_t));
    int64_t *next_lse = (int64_t *)xmalloc((size_t)n * sizeof(int64_t));

    for (int64_t i = 0; i < n; ++i) {
        mp[i] = INF_DIST;
        mm[i] = 0;
        vit[i] = NEG_INF;
        lse[i] = NEG_INF;
    }
    for (int64_t s = 0; s < 4; ++s) {
        int64_t src = sources[s];
        mp[src] = 0;
        mm[src] = CAP_INF;
        vit[src] = 0;
        lse[src] = 0;
    }

    int64_t ops = 0;
    for (int64_t it = 0; it < SPMV_ITERS; ++it) {
        memcpy(next_mp, mp, (size_t)n * sizeof(int64_t));
        memcpy(next_mm, mm, (size_t)n * sizeof(int64_t));
        memcpy(next_vit, vit, (size_t)n * sizeof(int64_t));
        memcpy(next_lse, lse, (size_t)n * sizeof(int64_t));

        for (int64_t u = 0; u < n; ++u) {
            int64_t e0 = g->row_ptr[u];
            int64_t e1 = g->row_ptr[u + 1];
            int64_t du = mp[u];
            int64_t bu = mm[u];
            int64_t vu = vit[u];
            int64_t lu = lse[u];

            if (du < INF_DIST) {
                for (int64_t e = e0; e < e1; ++e) {
                    int64_t v = g->col_idx[e];
                    int64_t cand = du + g->w_dist[e];
                    if (cand < next_mp[v]) {
                        next_mp[v] = cand;
                    }
                    ops += 1;
                }
            }
            if (bu > 0) {
                for (int64_t e = e0; e < e1; ++e) {
                    int64_t v = g->col_idx[e];
                    int64_t cap = g->w_cap[e];
                    int64_t cand = bu < cap ? bu : cap;
                    if (cand > next_mm[v]) {
                        next_mm[v] = cand;
                    }
                    ops += 1;
                }
            }
            if (vu > NEG_INF_GUARD) {
                for (int64_t e = e0; e < e1; ++e) {
                    int64_t v = g->col_idx[e];
                    int64_t cand = vu + g->w_lprob[e];
                    if (cand > next_vit[v]) {
                        next_vit[v] = cand;
                    }
                    ops += 1;
                }
            }
            if (lu > NEG_INF_GUARD) {
                for (int64_t e = e0; e < e1; ++e) {
                    int64_t v = g->col_idx[e];
                    int64_t cand = lu + g->w_lprob[e];
                    next_lse[v] = lse_add(next_lse[v], cand);
                    ops += 1;
                }
            }
        }

        int64_t *tmp = mp;
        mp = next_mp;
        next_mp = tmp;
        tmp = mm;
        mm = next_mm;
        next_mm = tmp;
        tmp = vit;
        vit = next_vit;
        next_vit = tmp;
        tmp = lse;
        lse = next_lse;
        next_lse = tmp;
    }

    free(next_mp);
    free(next_mm);
    free(next_vit);
    free(next_lse);

    int64_t ok = (mp[sources[0]] == 0 && mm[sources[0]] == CAP_INF) ? 1 : 0;
    for (int64_t i = 0; i < n; ++i) {
        if (lse[i] < vit[i]) {
            ok = 0;
        }
    }

    SpmvRes res;
    res.mp = mp;
    res.mm = mm;
    res.vit = vit;
    res.lse = lse;
    res.ops = ops;
    res.ok = ok;
    return res;
}

static SpgemmOneRes run_spgemm_minplus(const CsrGraph *g, const int64_t *sources, int64_t k) {
    int64_t n = g->n;
    int64_t kn = k * n;
    int64_t *dist = (int64_t *)xmalloc((size_t)kn * sizeof(int64_t));
    int64_t *f_rp = (int64_t *)xmalloc((size_t)(k + 1) * sizeof(int64_t));
    int64_t *nf_rp = (int64_t *)xmalloc((size_t)(k + 1) * sizeof(int64_t));
    int64_t *f_col = (int64_t *)xmalloc((size_t)kn * sizeof(int64_t));
    int64_t *f_val = (int64_t *)xmalloc((size_t)kn * sizeof(int64_t));
    int64_t *nf_col = (int64_t *)xmalloc((size_t)kn * sizeof(int64_t));
    int64_t *nf_val = (int64_t *)xmalloc((size_t)kn * sizeof(int64_t));
    int64_t *spa_val = (int64_t *)xmalloc((size_t)n * sizeof(int64_t));
    int64_t *spa_stamp = (int64_t *)calloc((size_t)n, sizeof(int64_t));
    int64_t *touched = (int64_t *)xmalloc((size_t)n * sizeof(int64_t));

    for (int64_t i = 0; i < kn; ++i) {
        dist[i] = INF_DIST;
    }
    for (int64_t i = 0; i < n; ++i) {
        spa_val[i] = INF_DIST;
    }
    for (int64_t s = 0; s < k; ++s) {
        int64_t src = sources[s];
        dist[s * n + src] = 0;
        f_rp[s] = s;
        f_col[s] = src;
        f_val[s] = 0;
    }
    f_rp[k] = k;

    int64_t f_nnz = k;
    int64_t ops = 0;
    int64_t stamp = 0;
    for (int64_t it = 0; it < SPGEMM_MAX_ITERS && f_nnz > 0; ++it) {
        int64_t nf_nnz = 0;
        for (int64_t s = 0; s < k; ++s) {
            nf_rp[s] = nf_nnz;
            int64_t f0 = f_rp[s];
            int64_t f1 = f_rp[s + 1];
            if (f0 == f1) {
                continue;
            }
            stamp += 1;
            int64_t t_len = 0;
            for (int64_t fi = f0; fi < f1; ++fi) {
                int64_t u = f_col[fi];
                int64_t du = f_val[fi];
                int64_t e0 = g->row_ptr[u];
                int64_t e1 = g->row_ptr[u + 1];
                for (int64_t e = e0; e < e1; ++e) {
                    int64_t v = g->col_idx[e];
                    int64_t cand = du + g->w_dist[e];
                    if (spa_stamp[v] != stamp) {
                        spa_stamp[v] = stamp;
                        spa_val[v] = cand;
                        touched[t_len++] = v;
                    } else if (cand < spa_val[v]) {
                        spa_val[v] = cand;
                    }
                    ops += 1;
                }
            }
            int64_t row_off = s * n;
            for (int64_t t = 0; t < t_len; ++t) {
                int64_t v = touched[t];
                int64_t nv = spa_val[v];
                if (nv < dist[row_off + v]) {
                    dist[row_off + v] = nv;
                    nf_col[nf_nnz] = v;
                    nf_val[nf_nnz] = nv;
                    nf_nnz += 1;
                }
            }
        }
        nf_rp[k] = nf_nnz;
        f_nnz = nf_nnz;
        int64_t *tmp = f_rp;
        f_rp = nf_rp;
        nf_rp = tmp;
        tmp = f_col;
        f_col = nf_col;
        nf_col = tmp;
        tmp = f_val;
        f_val = nf_val;
        nf_val = tmp;
    }

    free(f_rp);
    free(nf_rp);
    free(f_col);
    free(f_val);
    free(nf_col);
    free(nf_val);
    free(spa_val);
    free(spa_stamp);
    free(touched);

    int64_t ok = 1;
    for (int64_t s = 0; s < k; ++s) {
        if (dist[s * n + sources[s]] != 0) {
            ok = 0;
        }
    }
    SpgemmOneRes res;
    res.dist = dist;
    res.ops = ops;
    res.ok = ok;
    return res;
}

static SpgemmOneRes run_spgemm_maxmin(const CsrGraph *g, const int64_t *sources, int64_t k) {
    int64_t n = g->n;
    int64_t kn = k * n;
    int64_t *wide = (int64_t *)calloc((size_t)kn, sizeof(int64_t));
    int64_t *f_rp = (int64_t *)xmalloc((size_t)(k + 1) * sizeof(int64_t));
    int64_t *nf_rp = (int64_t *)xmalloc((size_t)(k + 1) * sizeof(int64_t));
    int64_t *f_col = (int64_t *)xmalloc((size_t)kn * sizeof(int64_t));
    int64_t *f_val = (int64_t *)xmalloc((size_t)kn * sizeof(int64_t));
    int64_t *nf_col = (int64_t *)xmalloc((size_t)kn * sizeof(int64_t));
    int64_t *nf_val = (int64_t *)xmalloc((size_t)kn * sizeof(int64_t));
    int64_t *spa_val = (int64_t *)calloc((size_t)n, sizeof(int64_t));
    int64_t *spa_stamp = (int64_t *)calloc((size_t)n, sizeof(int64_t));
    int64_t *touched = (int64_t *)xmalloc((size_t)n * sizeof(int64_t));

    for (int64_t s = 0; s < k; ++s) {
        int64_t src = sources[s];
        wide[s * n + src] = CAP_INF;
        f_rp[s] = s;
        f_col[s] = src;
        f_val[s] = CAP_INF;
    }
    f_rp[k] = k;

    int64_t f_nnz = k;
    int64_t ops = 0;
    int64_t stamp = 0;
    for (int64_t it = 0; it < SPGEMM_MAX_ITERS && f_nnz > 0; ++it) {
        int64_t nf_nnz = 0;
        for (int64_t s = 0; s < k; ++s) {
            nf_rp[s] = nf_nnz;
            int64_t f0 = f_rp[s];
            int64_t f1 = f_rp[s + 1];
            if (f0 == f1) {
                continue;
            }
            stamp += 1;
            int64_t t_len = 0;
            for (int64_t fi = f0; fi < f1; ++fi) {
                int64_t u = f_col[fi];
                int64_t bu = f_val[fi];
                int64_t e0 = g->row_ptr[u];
                int64_t e1 = g->row_ptr[u + 1];
                for (int64_t e = e0; e < e1; ++e) {
                    int64_t v = g->col_idx[e];
                    int64_t cap = g->w_cap[e];
                    int64_t cand = bu < cap ? bu : cap;
                    if (spa_stamp[v] != stamp) {
                        spa_stamp[v] = stamp;
                        spa_val[v] = cand;
                        touched[t_len++] = v;
                    } else if (cand > spa_val[v]) {
                        spa_val[v] = cand;
                    }
                    ops += 1;
                }
            }
            int64_t row_off = s * n;
            for (int64_t t = 0; t < t_len; ++t) {
                int64_t v = touched[t];
                int64_t nv = spa_val[v];
                if (nv > wide[row_off + v]) {
                    wide[row_off + v] = nv;
                    nf_col[nf_nnz] = v;
                    nf_val[nf_nnz] = nv;
                    nf_nnz += 1;
                }
            }
        }
        nf_rp[k] = nf_nnz;
        f_nnz = nf_nnz;
        int64_t *tmp = f_rp;
        f_rp = nf_rp;
        nf_rp = tmp;
        tmp = f_col;
        f_col = nf_col;
        nf_col = tmp;
        tmp = f_val;
        f_val = nf_val;
        nf_val = tmp;
    }

    free(f_rp);
    free(nf_rp);
    free(f_col);
    free(f_val);
    free(nf_col);
    free(nf_val);
    free(spa_val);
    free(spa_stamp);
    free(touched);

    int64_t ok = 1;
    for (int64_t s = 0; s < k; ++s) {
        if (wide[s * n + sources[s]] != CAP_INF) {
            ok = 0;
        }
    }
    SpgemmOneRes res;
    res.dist = wide;
    res.ops = ops;
    res.ok = ok;
    return res;
}

static SpgemmProbRes run_spgemm_viterbi_lse(const CsrGraph *g, const int64_t *sources, int64_t k) {
    int64_t n = g->n;
    int64_t kn = k * n;
    int64_t *tot_vit = (int64_t *)xmalloc((size_t)kn * sizeof(int64_t));
    int64_t *tot_lse = (int64_t *)xmalloc((size_t)kn * sizeof(int64_t));
    int64_t *f_rp = (int64_t *)xmalloc((size_t)(k + 1) * sizeof(int64_t));
    int64_t *nf_rp = (int64_t *)xmalloc((size_t)(k + 1) * sizeof(int64_t));
    int64_t *f_col = (int64_t *)xmalloc((size_t)kn * sizeof(int64_t));
    int64_t *f_vit = (int64_t *)xmalloc((size_t)kn * sizeof(int64_t));
    int64_t *f_lse = (int64_t *)xmalloc((size_t)kn * sizeof(int64_t));
    int64_t *nf_col = (int64_t *)xmalloc((size_t)kn * sizeof(int64_t));
    int64_t *nf_vit = (int64_t *)xmalloc((size_t)kn * sizeof(int64_t));
    int64_t *nf_lse = (int64_t *)xmalloc((size_t)kn * sizeof(int64_t));
    int64_t *spa_vit = (int64_t *)xmalloc((size_t)n * sizeof(int64_t));
    int64_t *spa_lse = (int64_t *)xmalloc((size_t)n * sizeof(int64_t));
    int64_t *spa_stamp = (int64_t *)calloc((size_t)n, sizeof(int64_t));
    int64_t *touched = (int64_t *)xmalloc((size_t)n * sizeof(int64_t));

    for (int64_t i = 0; i < kn; ++i) {
        tot_vit[i] = NEG_INF;
        tot_lse[i] = NEG_INF;
    }
    for (int64_t i = 0; i < n; ++i) {
        spa_vit[i] = NEG_INF;
        spa_lse[i] = NEG_INF;
    }
    for (int64_t s = 0; s < k; ++s) {
        int64_t src = sources[s];
        tot_vit[s * n + src] = 0;
        tot_lse[s * n + src] = 0;
        f_rp[s] = s;
        f_col[s] = src;
        f_vit[s] = 0;
        f_lse[s] = 0;
    }
    f_rp[k] = k;

    int64_t f_nnz = k;
    int64_t ops = 0;
    int64_t stamp = 0;
    for (int64_t it = 0; it < SPGEMM_LSE_ITERS && f_nnz > 0; ++it) {
        int64_t nf_nnz = 0;
        for (int64_t s = 0; s < k; ++s) {
            nf_rp[s] = nf_nnz;
            int64_t f0 = f_rp[s];
            int64_t f1 = f_rp[s + 1];
            if (f0 == f1) {
                continue;
            }
            stamp += 1;
            int64_t t_len = 0;
            for (int64_t fi = f0; fi < f1; ++fi) {
                int64_t u = f_col[fi];
                int64_t vu = f_vit[fi];
                int64_t lu = f_lse[fi];
                int64_t e0 = g->row_ptr[u];
                int64_t e1 = g->row_ptr[u + 1];
                for (int64_t e = e0; e < e1; ++e) {
                    int64_t v = g->col_idx[e];
                    int64_t wl = g->w_lprob[e];
                    int64_t cv = vu + wl;
                    int64_t cl = lu + wl;
                    if (spa_stamp[v] != stamp) {
                        spa_stamp[v] = stamp;
                        spa_vit[v] = cv;
                        spa_lse[v] = cl;
                        touched[t_len++] = v;
                    } else {
                        if (cv > spa_vit[v]) {
                            spa_vit[v] = cv;
                        }
                        spa_lse[v] = lse_add(spa_lse[v], cl);
                    }
                    ops += 1;
                }
            }
            int64_t row_off = s * n;
            for (int64_t t = 0; t < t_len; ++t) {
                int64_t v = touched[t];
                int64_t nv = spa_vit[v];
                int64_t nl = spa_lse[v];
                if (nv > tot_vit[row_off + v]) {
                    tot_vit[row_off + v] = nv;
                }
                tot_lse[row_off + v] = lse_add(tot_lse[row_off + v], nl);
                nf_col[nf_nnz] = v;
                nf_vit[nf_nnz] = nv;
                nf_lse[nf_nnz] = nl;
                nf_nnz += 1;
            }
        }
        nf_rp[k] = nf_nnz;
        f_nnz = nf_nnz;
        int64_t *tmp = f_rp;
        f_rp = nf_rp;
        nf_rp = tmp;
        tmp = f_col;
        f_col = nf_col;
        nf_col = tmp;
        tmp = f_vit;
        f_vit = nf_vit;
        nf_vit = tmp;
        tmp = f_lse;
        f_lse = nf_lse;
        nf_lse = tmp;
    }

    free(f_rp);
    free(nf_rp);
    free(f_col);
    free(f_vit);
    free(f_lse);
    free(nf_col);
    free(nf_vit);
    free(nf_lse);
    free(spa_vit);
    free(spa_lse);
    free(spa_stamp);
    free(touched);

    int64_t ok = 1;
    for (int64_t i = 0; i < kn; ++i) {
        if (tot_lse[i] < tot_vit[i]) {
            ok = 0;
        }
    }
    SpgemmProbRes res;
    res.vit = tot_vit;
    res.lse = tot_lse;
    res.ops = ops;
    res.ok = ok;
    return res;
}

static Hash64 fold_arr(Hash64 h, const int64_t *a, int64_t len) {
    for (int64_t i = 0; i < len; ++i) {
        h = fnv_step(h, a[i]);
    }
    return h;
}

static int64_t sum_finite_pos(const int64_t *a, int64_t len, int64_t limit) {
    int64_t s = 0;
    for (int64_t i = 0; i < len; ++i) {
        if (a[i] < limit) {
            s += a[i];
        }
    }
    return s;
}

static int64_t sum_gt_guard(const int64_t *a, int64_t len, int64_t guard) {
    int64_t s = 0;
    for (int64_t i = 0; i < len; ++i) {
        if (a[i] > guard) {
            s += a[i];
        }
    }
    return s;
}

int main(int argc, char **argv) {
    int64_t scale = parse_cli_scale(argc, argv);
    int64_t tot_nodes = 0;
    int64_t tot_edges = 0;
    int64_t tot_spmv_ops = 0;
    int64_t tot_spgemm_ops = 0;
    int64_t tot_mp_sum = 0;
    int64_t tot_mm_sum = 0;
    int64_t tot_vit_sum = 0;
    int64_t tot_lse_sum = 0;
    int64_t tot_ok = 0;
    Hash64 h = fnv_init();

    for (int64_t idx = 0; idx < scale; ++idx) {
        int64_t seed_g = (174928361LL + idx * 2654435761LL) & 2147483647LL;
        int64_t seed_s = (918273645LL + idx * 1013904223LL) & 2147483647LL;
        CsrGraph g = build_csr_graph(N_NODES, seed_g);
        int64_t *sources = build_sources(N_NODES, N_SOURCES, seed_s);

        SpmvRes sv = run_spmv_three_semirings(&g, sources);
        SpgemmOneRes r_mp = run_spgemm_minplus(&g, sources, N_SOURCES);
        SpgemmOneRes r_mm = run_spgemm_maxmin(&g, sources, N_SOURCES);
        SpgemmProbRes r_pr = run_spgemm_viterbi_lse(&g, sources, N_SOURCES);

        int64_t kn = N_SOURCES * N_NODES;
        int64_t ok = (sv.ok == 1 && r_mp.ok == 1 && r_mm.ok == 1 && r_pr.ok == 1) ? 1 : 0;

        tot_nodes += g.n;
        tot_edges += g.m;
        tot_spmv_ops += sv.ops;
        tot_spgemm_ops += r_mp.ops + r_mm.ops + r_pr.ops;
        tot_mp_sum += sum_finite_pos(r_mp.dist, kn, INF_DIST);
        tot_mm_sum += sum_gt_guard(r_mm.dist, kn, 0);
        tot_vit_sum += sum_gt_guard(r_pr.vit, kn, NEG_INF_GUARD);
        tot_lse_sum += sum_gt_guard(r_pr.lse, kn, NEG_INF_GUARD);
        tot_ok += ok;

        h = fnv_step(h, sv.ops);
        h = fnv_step(h, r_mp.ops);
        h = fnv_step(h, r_mm.ops);
        h = fnv_step(h, r_pr.ops);
        h = fnv_step(h, ok);
        h = fold_arr(h, sv.mp, N_NODES);
        h = fold_arr(h, sv.mm, N_NODES);
        h = fold_arr(h, sv.vit, N_NODES);
        h = fold_arr(h, sv.lse, N_NODES);
        h = fold_arr(h, r_mp.dist, kn);
        h = fold_arr(h, r_mm.dist, kn);
        h = fold_arr(h, r_pr.vit, kn);
        h = fold_arr(h, r_pr.lse, kn);

        free(sv.mp);
        free(sv.mm);
        free(sv.vit);
        free(sv.lse);
        free(r_mp.dist);
        free(r_mm.dist);
        free(r_pr.vit);
        free(r_pr.lse);
        free(sources);
        free_csr_graph(&g);
    }

    printf(
        "graph_considine_algebraic_paths scale=%" PRId64 " nodes=%" PRId64 " edges=%" PRId64
        " spmv_ops=%" PRId64 " spgemm_ops=%" PRId64 " mp_sum=%" PRId64 " mm_sum=%" PRId64
        " vit_sum=%" PRId64 " lse_sum=%" PRId64 " verify_ok=%" PRId64 "/%" PRId64
        " checksum=%08x%08x\n",
        scale, tot_nodes, tot_edges, tot_spmv_ops, tot_spgemm_ops, tot_mp_sum, tot_mm_sum,
        tot_vit_sum, tot_lse_sum, tot_ok, scale, h.hi, h.lo);
    return tot_ok == scale ? 0 : 1;
}
