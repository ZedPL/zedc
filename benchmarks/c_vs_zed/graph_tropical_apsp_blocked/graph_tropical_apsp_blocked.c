/*
 * Cache-Blocked Tropical Semiring (min, +) All-Pairs Shortest Paths (APSP) Benchmark (C99 Reference).
 *
 * Implements the 3-phase cache-blocked Floyd-Warshall / blocked Kleene-closure algorithm
 * over deterministic 192x192 dense strongly connected directed graphs using 32x32 L1 tiles
 * (6x6 tile grid, 8 KB per tile):
 *   Phase 1: Diagonal pivot tile Kleene self-closure D[bk, bk] = D[bk, bk]*
 *   Phase 2: Pivot row panels D[bk, bj] = D[bk, bk]* (+) D[bk, bj] and
 *            pivot column panels D[bi, bk] = D[bi, bk] (+) D[bk, bk]*
 *   Phase 3: Trailing off-diagonal tiles via min-plus GEMM
 *            D[bi, bj] = min(D[bi, bj], D[bi, bk] (+) D[bk, bj])
 *
 * Verifies diagonal zeros, finite reachability, edge dominance (D[i,j] <= W[i,j]),
 * and multi-pivot triangle inequality, then folds all 192*192 shortest-path entries
 * into a split-32 64-bit FNV-1a checksum.
 *
 * Bit-exact parity with Pure Zed (`graph_tropical_apsp_blocked.zed`).
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    N_NODES = 192,
    BLOCK_SIZE = 32,
    N_BLOCKS = N_NODES / BLOCK_SIZE,
    CLUSTER_SIZE = 16,
    VERIFY_PIVOTS = 8
};

static const int64_t TROP_INF = 1000000000000LL;
static const int64_t LCG_MASK = 2147483647LL;
static const int64_t LCG_MUL = 1103515245LL;
static const int64_t LCG_ADD = 12345LL;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

typedef struct {
    int64_t *adj;
    int64_t edges;
} GraphData;

typedef struct {
    int64_t *dist;
    int64_t ops;
    int64_t updates;
} BlockedApspRes;

typedef struct {
    int64_t dist_sum;
    int64_t diam;
    int64_t ok;
} VerifyRes;

static int64_t lcg_next(int64_t s) {
    return ((s & LCG_MASK) * LCG_MUL + LCG_ADD) & LCG_MASK;
}

static Hash64 fnv_init(void) {
    Hash64 h;
    h.hi = 3421674724U;
    h.lo = 2216829733U;
    return h;
}

static Hash64 fnv_step(Hash64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    uint64_t xlo = (uint64_t)h.lo ^ (uv & 0xFFFFFFFFULL);
    uint64_t xhi = (uint64_t)h.hi ^ ((uv >> 32) & 0xFFFFFFFFULL);
    uint64_t plo = xlo * 435ULL;
    Hash64 out;
    out.hi = (uint32_t)((xhi * 435ULL + xlo * 256ULL + (plo >> 32)) & 0xFFFFFFFFULL);
    out.lo = (uint32_t)(plo & 0xFFFFFFFFULL);
    return out;
}

static Hash64 fold_arr(Hash64 h, const int64_t *a, int64_t n) {
    for (int64_t i = 0; i < n; i++) {
        h = fnv_step(h, a[i]);
    }
    return h;
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (s == NULL || s[0] == '\0') {
        return def_val;
    }
    int64_t acc = 0;
    for (size_t i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9') {
            return def_val;
        }
        acc = acc * 10 + (int64_t)(s[i] - '0');
        if (acc > 1000000) {
            return def_val;
        }
    }
    return acc >= 1 ? acc : def_val;
}

static int64_t parse_cli_scale(int argc, char **argv) {
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            return parse_pos_int(argv[i + 1], 1);
        }
        if (argv[i][0] != '-') {
            return parse_pos_int(argv[i], 1);
        }
    }
    return 1;
}

static void add_edge(int64_t *adj, int64_t n, int64_t u, int64_t v, int64_t w) {
    if (u == v) {
        return;
    }
    int64_t idx = u * n + v;
    if (w < adj[idx]) {
        adj[idx] = w;
    }
}

static GraphData build_graph(int64_t n, int64_t seed0) {
    int64_t nn = n * n;
    int64_t *adj = (int64_t *)malloc((size_t)nn * sizeof(int64_t));
    if (adj == NULL) {
        fprintf(stderr, "oom\n");
        exit(1);
    }
    for (int64_t i = 0; i < nn; i++) {
        adj[i] = TROP_INF;
    }
    for (int64_t i = 0; i < n; i++) {
        adj[i * n + i] = 0;
    }

    int64_t s = seed0;

    /* Directed ring spine + reverse 3-hop chords for guaranteed strong connectivity. */
    for (int64_t u = 0; u < n; u++) {
        s = lcg_next(s);
        int64_t w_fwd = 1 + (s % 9);
        add_edge(adj, n, u, (u + 1) % n, w_fwd);

        s = lcg_next(s);
        int64_t w_rev = 3 + (s % 13);
        add_edge(adj, n, u, (u + n - 3) % n, w_rev);
    }

    /* Dense intra-cluster local connections (12 clusters of 16 nodes). */
    int64_t n_clusters = n / CLUSTER_SIZE;
    for (int64_t c = 0; c < n_clusters; c++) {
        int64_t base = c * CLUSTER_SIZE;
        for (int64_t a = 0; a < CLUSTER_SIZE; a++) {
            for (int64_t step = 1; step <= 4; step++) {
                int64_t b = (a + step) % CLUSTER_SIZE;
                s = lcg_next(s);
                int64_t w = 2 + (s % 23);
                add_edge(adj, n, base + a, base + b, w);
            }
        }
    }

    /* Deterministic long-range cross-cluster bridges (12 * N directed edges). */
    int64_t n_bridges = n * 12;
    for (int64_t e = 0; e < n_bridges; e++) {
        s = lcg_next(s);
        int64_t u = s % n;
        s = lcg_next(s);
        int64_t v = s % n;
        s = lcg_next(s);
        int64_t w = 5 + (s % 97);
        if (u != v) {
            add_edge(adj, n, u, v, w);
        }
    }

    int64_t edges = 0;
    for (int64_t i = 0; i < n; i++) {
        int64_t row = i * n;
        for (int64_t j = 0; j < n; j++) {
            if (i != j && adj[row + j] < TROP_INF) {
                edges++;
            }
        }
    }

    GraphData g;
    g.adj = adj;
    g.edges = edges;
    return g;
}

static int64_t relax_tile_kij(
    int64_t *d,
    int64_t n,
    int64_t i0,
    int64_t j0,
    int64_t k0,
    int64_t b
) {
    int64_t updates = 0;
    for (int64_t kk = 0; kk < b; kk++) {
        int64_t k = k0 + kk;
        int64_t k_row = k * n;
        for (int64_t ii = 0; ii < b; ii++) {
            int64_t i = i0 + ii;
            int64_t i_row = i * n;
            int64_t dik = d[i_row + k];
            for (int64_t jj = 0; jj < b; jj++) {
                int64_t j = j0 + jj;
                int64_t cand = dik + d[k_row + j];
                if (cand < d[i_row + j]) {
                    d[i_row + j] = cand;
                    updates++;
                }
            }
        }
    }
    return updates;
}

static int64_t relax_tile_ikj(
    int64_t *d,
    int64_t n,
    int64_t i0,
    int64_t j0,
    int64_t k0,
    int64_t b
) {
    int64_t updates = 0;
    for (int64_t ii = 0; ii < b; ii++) {
        int64_t i = i0 + ii;
        int64_t i_row = i * n;
        for (int64_t kk = 0; kk < b; kk++) {
            int64_t k = k0 + kk;
            int64_t k_row = k * n;
            int64_t dik = d[i_row + k];
            for (int64_t jj = 0; jj < b; jj++) {
                int64_t j = j0 + jj;
                int64_t cand = dik + d[k_row + j];
                if (cand < d[i_row + j]) {
                    d[i_row + j] = cand;
                    updates++;
                }
            }
        }
    }
    return updates;
}

static BlockedApspRes blocked_tropical_apsp(const int64_t *adj, int64_t n, int64_t b) {
    int64_t nn = n * n;
    int64_t *d = (int64_t *)malloc((size_t)nn * sizeof(int64_t));
    if (d == NULL) {
        fprintf(stderr, "oom\n");
        exit(1);
    }
    memcpy(d, adj, (size_t)nn * sizeof(int64_t));

    int64_t nb = n / b;
    int64_t tile_ops = b * b * b;
    int64_t ops = 0;
    int64_t updates = 0;

    for (int64_t bk = 0; bk < nb; bk++) {
        int64_t k0 = bk * b;

        /* Phase 1: Diagonal pivot tile (bk, bk) self-closure. */
        updates += relax_tile_kij(d, n, k0, k0, k0, b);
        ops += tile_ops;

        /* Phase 2a: Pivot row panels (bk, bj) for bj != bk. */
        for (int64_t bj = 0; bj < nb; bj++) {
            if (bj != bk) {
                updates += relax_tile_kij(d, n, k0, bj * b, k0, b);
                ops += tile_ops;
            }
        }

        /* Phase 2b: Pivot column panels (bi, bk) for bi != bk. */
        for (int64_t bi = 0; bi < nb; bi++) {
            if (bi != bk) {
                updates += relax_tile_kij(d, n, bi * b, k0, k0, b);
                ops += tile_ops;
            }
        }

        /* Phase 3: Independent trailing tiles (bi, bj) via min-plus GEMM (i-k-j). */
        for (int64_t bi = 0; bi < nb; bi++) {
            if (bi != bk) {
                int64_t i0 = bi * b;
                for (int64_t bj = 0; bj < nb; bj++) {
                    if (bj != bk) {
                        updates += relax_tile_ikj(d, n, i0, bj * b, k0, b);
                        ops += tile_ops;
                    }
                }
            }
        }
    }

    BlockedApspRes res;
    res.dist = d;
    res.ops = ops;
    res.updates = updates;
    return res;
}

static VerifyRes verify_closure(
    const int64_t *adj,
    const int64_t *dist,
    int64_t n,
    int64_t iter
) {
    int64_t dist_sum = 0;
    int64_t diam = 0;
    int64_t ok = 1;

    for (int64_t i = 0; i < n; i++) {
        int64_t row = i * n;
        if (dist[row + i] != 0) {
            ok = 0;
        }
        for (int64_t j = 0; j < n; j++) {
            int64_t dij = dist[row + j];
            if (dij < 0 || dij >= TROP_INF || dij > adj[row + j]) {
                ok = 0;
            }
            dist_sum += dij;
            if (dij > diam) {
                diam = dij;
            }
        }
    }

    /* Multi-pivot triangle inequality check: D[i, j] <= D[i, p] + D[p, j]. */
    for (int64_t pv = 0; pv < VERIFY_PIVOTS; pv++) {
        int64_t p = (iter * 17 + pv * 23) % n;
        int64_t p_row = p * n;
        for (int64_t i = 0; i < n; i++) {
            int64_t i_row = i * n;
            int64_t dip = dist[i_row + p];
            for (int64_t j = 0; j < n; j++) {
                if (dist[i_row + j] > dip + dist[p_row + j]) {
                    ok = 0;
                }
            }
        }
    }

    VerifyRes vr;
    vr.dist_sum = dist_sum;
    vr.diam = diam;
    vr.ok = ok;
    return vr;
}

int main(int argc, char **argv) {
    int64_t scale = parse_cli_scale(argc, argv);
    int64_t nn = (int64_t)N_NODES * (int64_t)N_NODES;

    int64_t tot_edges = 0;
    int64_t tot_ops = 0;
    int64_t tot_updates = 0;
    int64_t tot_dist_sum = 0;
    int64_t max_diam = 0;
    int64_t all_ok = 1;
    Hash64 h = fnv_init();

    for (int64_t iter = 0; iter < scale; iter++) {
        int64_t seed = 1337 + iter * 7919;
        GraphData g = build_graph(N_NODES, seed);
        BlockedApspRes apsp = blocked_tropical_apsp(g.adj, N_NODES, BLOCK_SIZE);
        VerifyRes vr = verify_closure(g.adj, apsp.dist, N_NODES, iter);

        tot_edges += g.edges;
        tot_ops += apsp.ops;
        tot_updates += apsp.updates;
        tot_dist_sum += vr.dist_sum;
        if (vr.diam > max_diam) {
            max_diam = vr.diam;
        }
        if (vr.ok == 0) {
            all_ok = 0;
        }

        h = fnv_step(h, g.edges);
        h = fnv_step(h, apsp.ops);
        h = fnv_step(h, apsp.updates);
        h = fnv_step(h, vr.dist_sum);
        h = fnv_step(h, vr.diam);
        h = fnv_step(h, vr.ok);
        h = fold_arr(h, apsp.dist, nn);

        free(apsp.dist);
        free(g.adj);
    }

    printf(
        "graph_tropical_apsp_blocked scale=%" PRId64 " n=%d block=%d graphs=%" PRId64
        " edges=%" PRId64 " ops=%" PRId64 " updates=%" PRId64 " dist_sum=%" PRId64
        " diam=%" PRId64 " ok=%" PRId64 " checksum=%08x%08x\n",
        scale, N_NODES, BLOCK_SIZE, scale, tot_edges, tot_ops, tot_updates,
        tot_dist_sum, max_diam, all_ok, h.hi, h.lo);
    return all_ok == 1 ? 0 : 1;
}
