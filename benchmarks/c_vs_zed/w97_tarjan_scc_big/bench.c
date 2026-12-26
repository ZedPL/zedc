/*
 * Iterative Tarjan Strongly Connected Components Benchmark (C99 Reference).
 *
 * Builds a deterministic 32,768-vertex, 131,072-edge CSR directed graph
 * organized into 64 macro-tiers of 512 vertices (16 micro-clusters of 32),
 * runs non-recursive iterative Tarjan SCC across 64 verified passes, and
 * prints exact SCC count, max SCC size, singleton count, and 64-bit FNV-1a
 * size checksum.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    N_VERTICES = 32768,
    OUT_DEG = 4,
    N_EDGES = 131072,
    N_TIERS = 64,
    TIER_SIZE = 512,
    TIER_MASK = 511,
    CLUSTERS_PER_TIER = 16,
    CLUSTER_SIZE = 32,
    CLUSTER_MASK = 31,
    N_PASSES = 64
};

static const int64_t M31 = 2147483647LL;
static const int64_t LCG_MUL = 1103515245LL;
static const int64_t LCG_INC = 12345LL;
static const int64_t SEED_GRAPH = 987654321LL;
static const uint64_t FNV_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV_PRIME = 1099511628211ULL;

static int64_t lcg_next(int64_t s) {
    return ((s & M31) * LCG_MUL + LCG_INC) & M31;
}

static uint64_t fnv_i64(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; ++k) {
        h ^= (u >> (k * 8)) & 255ULL;
        h *= FNV_PRIME;
    }
    return h;
}

static void build_graph(int64_t *row_ptr, int64_t *col_idx) {
    for (int64_t u = 0; u <= N_VERTICES; ++u) {
        row_ptr[u] = u * OUT_DEG;
    }
    int64_t rng = SEED_GRAPH;
    for (int64_t u = 0; u < N_VERTICES; ++u) {
        int64_t tier = u >> 9;
        int64_t local_id = u & TIER_MASK;
        int64_t cluster = local_id >> 5;
        int64_t pos = local_id & CLUSTER_MASK;
        int64_t tier_base = tier * TIER_SIZE;
        int64_t cluster_base = tier_base + cluster * CLUSTER_SIZE;
        int64_t base_e = u * OUT_DEG;

        /* Edge 0: local cycle step in 3/4 of micro-clusters, else forward */
        rng = lcg_next(rng);
        int64_t r0 = rng >> 7;
        int64_t v0 = 0;
        if ((cluster & 3) != 3 && (r0 & 7) != 0) {
            v0 = cluster_base + ((pos + 1) & CLUSTER_MASK);
        } else if (pos + 1 < CLUSTER_SIZE) {
            v0 = cluster_base + pos + 1;
        } else {
            int64_t nc = (cluster + 1 < CLUSTERS_PER_TIER) ? (cluster + 1) : cluster;
            v0 = tier_base + nc * CLUSTER_SIZE + (r0 & CLUSTER_MASK);
        }
        col_idx[base_e] = v0;

        /* Edge 1: intra-cluster chord or forward cluster edge */
        rng = lcg_next(rng);
        int64_t r1 = rng >> 7;
        int64_t v1 = 0;
        if ((cluster & 3) != 3 && ((r1 >> 5) & 1) == 0) {
            v1 = cluster_base + (r1 & CLUSTER_MASK);
        } else if (cluster + 1 < CLUSTERS_PER_TIER) {
            int64_t span = CLUSTERS_PER_TIER - cluster - 1;
            int64_t dc = 1 + ((r1 >> 7) % span);
            v1 = tier_base + (cluster + dc) * CLUSTER_SIZE + (r1 & CLUSTER_MASK);
        } else {
            v1 = cluster_base + ((pos + 1 + (r1 & 7)) & CLUSTER_MASK);
        }
        col_idx[base_e + 1] = v1;

        /* Edge 2: intra-tier forward edge with rare 1-cluster back-edge */
        rng = lcg_next(rng);
        int64_t r2 = rng >> 7;
        int64_t v2 = 0;
        if (((r2 >> 9) & 63) == 0 && cluster > 0) {
            v2 = tier_base + (cluster - 1) * CLUSTER_SIZE + (r2 & CLUSTER_MASK);
        } else if (cluster + 1 < CLUSTERS_PER_TIER) {
            int64_t span = CLUSTERS_PER_TIER - cluster - 1;
            int64_t dc = 1 + ((r2 >> 5) % span);
            v2 = tier_base + (cluster + dc) * CLUSTER_SIZE + (r2 & CLUSTER_MASK);
        } else {
            v2 = tier_base + cluster * CLUSTER_SIZE + (r2 & CLUSTER_MASK);
        }
        col_idx[base_e + 2] = v2;

        /* Edge 3: strictly forward inter-tier DAG edge (rare 1-tier back on tier%4==3) */
        rng = lcg_next(rng);
        int64_t r3 = rng >> 7;
        int64_t v3 = 0;
        if ((tier & 3) == 3 && ((r3 >> 11) & 127) == 0) {
            v3 = (tier - 1) * TIER_SIZE + (r3 & TIER_MASK);
        } else if (tier + 1 < N_TIERS) {
            int64_t step = 1 + ((r3 >> 9) & 3);
            int64_t dt = tier + step;
            if (dt >= N_TIERS) {
                dt = N_TIERS - 1;
            }
            v3 = dt * TIER_SIZE + (r3 & TIER_MASK);
        } else {
            v3 = tier_base + (r3 & TIER_MASK);
        }
        col_idx[base_e + 3] = v3;
    }
}

typedef struct {
    int64_t scc_count;
    int64_t max_scc;
    int64_t singletons;
    int64_t total_verts;
    uint64_t size_hash;
} TarjanResult;

static TarjanResult run_tarjan(
    const int64_t *row_ptr,
    const int64_t *col_idx,
    int64_t *disc,
    int64_t *low,
    int64_t *on_stk,
    int64_t *tarjan_stk,
    int64_t *dfs_u,
    int64_t *dfs_e
) {
    for (int64_t i = 0; i < N_VERTICES; ++i) {
        disc[i] = -1;
        low[i] = 0;
        on_stk[i] = 0;
    }

    int64_t timer = 0;
    int64_t t_top = 0;
    int64_t scc_count = 0;
    int64_t max_scc = 0;
    int64_t singletons = 0;
    int64_t total_verts = 0;
    uint64_t size_hash = FNV_OFFSET;

    for (int64_t root = 0; root < N_VERTICES; ++root) {
        if (disc[root] != -1) {
            continue;
        }
        disc[root] = timer;
        low[root] = timer;
        timer++;
        tarjan_stk[t_top++] = root;
        on_stk[root] = 1;
        dfs_u[0] = root;
        dfs_e[0] = row_ptr[root];
        int64_t d_top = 1;

        while (d_top > 0) {
            int64_t top = d_top - 1;
            int64_t u = dfs_u[top];
            int64_t e = dfs_e[top];
            int64_t end = row_ptr[u + 1];
            if (e < end) {
                dfs_e[top] = e + 1;
                int64_t v = col_idx[e];
                if (disc[v] == -1) {
                    disc[v] = timer;
                    low[v] = timer;
                    timer++;
                    tarjan_stk[t_top++] = v;
                    on_stk[v] = 1;
                    dfs_u[d_top] = v;
                    dfs_e[d_top] = row_ptr[v];
                    d_top++;
                } else if (on_stk[v] != 0) {
                    if (disc[v] < low[u]) {
                        low[u] = disc[v];
                    }
                }
            } else {
                if (low[u] == disc[u]) {
                    int64_t sz = 0;
                    for (;;) {
                        t_top--;
                        int64_t w = tarjan_stk[t_top];
                        on_stk[w] = 0;
                        sz++;
                        if (w == u) {
                            break;
                        }
                    }
                    scc_count++;
                    total_verts += sz;
                    if (sz > max_scc) {
                        max_scc = sz;
                    }
                    if (sz == 1) {
                        singletons++;
                    }
                    size_hash = fnv_i64(size_hash, sz);
                }
                d_top--;
                if (d_top > 0) {
                    int64_t p = dfs_u[d_top - 1];
                    if (low[u] < low[p]) {
                        low[p] = low[u];
                    }
                }
            }
        }
    }

    TarjanResult res;
    res.scc_count = scc_count;
    res.max_scc = max_scc;
    res.singletons = singletons;
    res.total_verts = total_verts;
    res.size_hash = size_hash;
    return res;
}

int main(void) {
    int64_t *row_ptr = (int64_t *)malloc((size_t)(N_VERTICES + 1) * sizeof(int64_t));
    int64_t *col_idx = (int64_t *)malloc((size_t)N_EDGES * sizeof(int64_t));
    int64_t *disc = (int64_t *)malloc((size_t)N_VERTICES * sizeof(int64_t));
    int64_t *low = (int64_t *)malloc((size_t)N_VERTICES * sizeof(int64_t));
    int64_t *on_stk = (int64_t *)malloc((size_t)N_VERTICES * sizeof(int64_t));
    int64_t *tarjan_stk = (int64_t *)malloc((size_t)N_VERTICES * sizeof(int64_t));
    int64_t *dfs_u = (int64_t *)malloc((size_t)N_VERTICES * sizeof(int64_t));
    int64_t *dfs_e = (int64_t *)malloc((size_t)N_VERTICES * sizeof(int64_t));
    if (!row_ptr || !col_idx || !disc || !low || !on_stk || !tarjan_stk || !dfs_u || !dfs_e) {
        free(row_ptr);
        free(col_idx);
        free(disc);
        free(low);
        free(on_stk);
        free(tarjan_stk);
        free(dfs_u);
        free(dfs_e);
        return 1;
    }

    build_graph(row_ptr, col_idx);

    TarjanResult first = run_tarjan(row_ptr, col_idx, disc, low, on_stk, tarjan_stk, dfs_u, dfs_e);
    int64_t ok_passes = (first.total_verts == N_VERTICES) ? 1 : 0;
    for (int64_t pass = 1; pass < N_PASSES; ++pass) {
        TarjanResult cur = run_tarjan(row_ptr, col_idx, disc, low, on_stk, tarjan_stk, dfs_u, dfs_e);
        if (cur.scc_count == first.scc_count &&
            cur.max_scc == first.max_scc &&
            cur.singletons == first.singletons &&
            cur.total_verts == N_VERTICES &&
            cur.size_hash == first.size_hash) {
            ok_passes++;
        }
    }

    printf(
        "w97_tarjan_scc_big vertices=%d edges=%d passes=%d scc_count=%lld max_scc=%lld singletons=%lld size_hash=%016llx ok=%lld\n",
        N_VERTICES,
        N_EDGES,
        N_PASSES,
        (long long)first.scc_count,
        (long long)first.max_scc,
        (long long)first.singletons,
        (unsigned long long)first.size_hash,
        (long long)ok_passes
    );

    free(row_ptr);
    free(col_idx);
    free(disc);
    free(low);
    free(on_stk);
    free(tarjan_stk);
    free(dfs_u);
    free(dfs_e);
    return (ok_passes == N_PASSES) ? 0 : 1;
}
