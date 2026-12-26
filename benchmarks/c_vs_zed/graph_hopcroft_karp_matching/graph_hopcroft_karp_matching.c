/*
 * Hopcroft-Karp O(E * sqrt(V)) Maximum Bipartite Matching Benchmark (Strict C99).
 *
 * Deterministic workload (fixed LCG seed, zero external inputs):
 *   - N_LEFT = 4000, N_RIGHT = 4000, M_EDGES = 24000 per round, N_ROUNDS = 64
 *   - Structured CSR bipartite graph with local bands, medium clusters, and sparse bridges
 *   - Multi-source BFS level graph + iterative current-arc DFS blocking-flow augmentation
 *   - Exact Konig minimum vertex cover certificate and matching validity check per round
 *   - Exact 64-bit FNV-1a checksum over all round metrics and matchings
 *
 * Bit-exact parity with Pure Zed (`graph_hopcroft_karp_matching.zed`).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    N_LEFT = 4000,
    N_RIGHT = 4000,
    M_EDGES = 24000,
    N_ROUNDS = 64,
    INF_DIST = 1000000000
};

static const int64_t SEED_BASE = 135792468LL;
static const int64_t SEED_STRIDE = 19283747LL;
static const uint64_t FNV64_OFFSET = 0xcbf29ce484222325ULL;
static const uint64_t FNV64_PRIME = 0x00000100000001b3ULL;

typedef struct {
    int *row_ptr;
    int *col_idx;
} BipartiteGraph;

typedef struct {
    int *pair_u;
    int *pair_v;
    int *dist;
    int *queue;
    int *cur_iter;
    int *stk_u;
    int *stk_v;
    int *right_reach;
} HkBuffers;

typedef struct {
    int64_t matched;
    int64_t phases;
    int64_t cover;
    int64_t verify_err;
    uint64_t hash;
} BenchSummary;

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static uint64_t fnv64_byte(uint64_t h, uint8_t b) {
    return (h ^ (uint64_t)b) * FNV64_PRIME;
}

static uint64_t fnv64_i64(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h = fnv64_byte(h, (uint8_t)((u >> (k * 8)) & 255ULL));
    }
    return h;
}

static int deg_for_u(int u) {
    int r = u & 3;
    if (r == 0) {
        return 8;
    }
    if (r == 3) {
        return 4;
    }
    return 6;
}

static int contains_range(const int *col_idx, int start, int stop, int v) {
    for (int i = start; i < stop; i++) {
        if (col_idx[i] == v) {
            return 1;
        }
    }
    return 0;
}

static void build_graph(int round_idx, BipartiteGraph *g) {
    int64_t seed = (SEED_BASE + (int64_t)round_idx * SEED_STRIDE) & 2147483647LL;
    int pos = 0;
    g->row_ptr[0] = 0;
    for (int u = 0; u < N_LEFT; u++) {
        int start = pos;
        int deg = deg_for_u(u);
        int band_base = ((u & 7) == 7 ? ((u / 16) * 16 + round_idx * 19) : (u * 3 + 11 + round_idx * 19)) % N_RIGHT;
        int mid_base = (u * 7 + 23 + round_idx * 37) % N_RIGHT;
        for (int k = 0; k < deg; k++) {
            seed = lcg_next(seed);
            int raw;
            if (k < 2) {
                raw = (band_base + (int)(seed % ((u & 7) == 7 ? 6LL : 16LL))) % N_RIGHT;
            } else if (k < 4) {
                raw = ((u & 7) == 7 ? (band_base + (int)(seed % 6LL)) : (mid_base + (int)(seed % 128LL))) % N_RIGHT;
            } else {
                raw = (int)(seed % (int64_t)N_RIGHT);
            }
            int cand = raw;
            while (contains_range(g->col_idx, start, pos, cand)) {
                cand = (cand + 1) % N_RIGHT;
            }
            g->col_idx[pos] = cand;
            pos++;
        }
        g->row_ptr[u + 1] = pos;
    }
}

static int hk_bfs(const BipartiteGraph *g, HkBuffers *b) {
    int head = 0;
    int tail = 0;
    int dist_nil = INF_DIST;

    for (int u = 0; u < N_LEFT; u++) {
        if (b->pair_u[u] == -1) {
            b->dist[u] = 0;
            b->queue[tail] = u;
            tail++;
        } else {
            b->dist[u] = INF_DIST;
        }
    }

    while (head < tail) {
        int u = b->queue[head];
        head++;
        int du = b->dist[u];
        if (du < dist_nil) {
            int e_start = g->row_ptr[u];
            int e_end = g->row_ptr[u + 1];
            for (int e = e_start; e < e_end; e++) {
                int v = g->col_idx[e];
                int pu = b->pair_v[v];
                if (pu == -1) {
                    if (dist_nil == INF_DIST) {
                        dist_nil = du + 1;
                    }
                } else if (b->dist[pu] == INF_DIST) {
                    b->dist[pu] = du + 1;
                    b->queue[tail] = pu;
                    tail++;
                }
            }
        }
    }
    return dist_nil;
}

static int hk_dfs_phase(int dist_nil, const BipartiteGraph *g, HkBuffers *b) {
    for (int u = 0; u < N_LEFT; u++) {
        b->cur_iter[u] = g->row_ptr[u];
    }

    int aug = 0;
    for (int start_u = 0; start_u < N_LEFT; start_u++) {
        if (b->pair_u[start_u] != -1) {
            continue;
        }
        int sp = 1;
        b->stk_u[0] = start_u;
        while (sp > 0) {
            int u = b->stk_u[sp - 1];
            int e = b->cur_iter[u];
            int e_end = g->row_ptr[u + 1];
            if (e >= e_end) {
                b->dist[u] = INF_DIST;
                sp--;
                continue;
            }
            b->cur_iter[u] = e + 1;
            int v = g->col_idx[e];
            int pu = b->pair_v[v];
            if (pu == -1) {
                if (b->dist[u] + 1 == dist_nil) {
                    b->stk_v[sp - 1] = v;
                    for (int k = 0; k < sp; k++) {
                        int su = b->stk_u[k];
                        int sv = b->stk_v[k];
                        b->pair_u[su] = sv;
                        b->pair_v[sv] = su;
                    }
                    aug++;
                    sp = 0;
                }
            } else if (b->dist[pu] == b->dist[u] + 1) {
                b->stk_v[sp - 1] = v;
                b->stk_u[sp] = pu;
                sp++;
            }
        }
    }
    return aug;
}

static void verify_and_hash(
    int round_idx,
    int matched,
    int phases,
    const BipartiteGraph *g,
    HkBuffers *b,
    int *out_cover,
    int *out_err,
    uint64_t *io_hash
) {
    int err = 0;
    int m_count = 0;

    for (int v = 0; v < N_RIGHT; v++) {
        b->right_reach[v] = 0;
    }

    for (int u = 0; u < N_LEFT; u++) {
        int v = b->pair_u[u];
        if (v != -1) {
            m_count++;
            if (v < 0 || v >= N_RIGHT || b->pair_v[v] != u) {
                err++;
            } else if (!contains_range(g->col_idx, g->row_ptr[u], g->row_ptr[u + 1], v)) {
                err++;
            }
        }
    }
    if (m_count != matched) {
        err++;
    }

    int left_unreach = 0;
    for (int u = 0; u < N_LEFT; u++) {
        if (b->dist[u] < INF_DIST) {
            int e_start = g->row_ptr[u];
            int e_end = g->row_ptr[u + 1];
            for (int e = e_start; e < e_end; e++) {
                b->right_reach[g->col_idx[e]] = 1;
            }
        } else {
            left_unreach++;
        }
    }

    int right_in_cover = 0;
    for (int v = 0; v < N_RIGHT; v++) {
        if (b->right_reach[v] != 0) {
            right_in_cover++;
        }
    }

    int cover = left_unreach + right_in_cover;
    if (cover != matched) {
        err++;
    }

    for (int u = 0; u < N_LEFT; u++) {
        if (b->dist[u] < INF_DIST) {
            int e_start = g->row_ptr[u];
            int e_end = g->row_ptr[u + 1];
            for (int e = e_start; e < e_end; e++) {
                if (b->right_reach[g->col_idx[e]] == 0) {
                    err++;
                }
            }
        }
    }

    uint64_t h = *io_hash;
    h = fnv64_i64(h, (int64_t)round_idx);
    h = fnv64_i64(h, (int64_t)matched);
    h = fnv64_i64(h, (int64_t)phases);
    h = fnv64_i64(h, (int64_t)cover);
    for (int u = 0; u < N_LEFT; u++) {
        h = fnv64_i64(h, (int64_t)b->pair_u[u]);
    }
    for (int v = 0; v < N_RIGHT; v++) {
        h = fnv64_i64(h, (int64_t)b->pair_v[v]);
    }

    *out_cover = cover;
    *out_err = err;
    *io_hash = h;
}

int main(void) {
    BipartiteGraph g;
    g.row_ptr = (int *)calloc((size_t)(N_LEFT + 1), sizeof(int));
    g.col_idx = (int *)calloc((size_t)M_EDGES, sizeof(int));

    HkBuffers b;
    b.pair_u = (int *)calloc((size_t)N_LEFT, sizeof(int));
    b.pair_v = (int *)calloc((size_t)N_RIGHT, sizeof(int));
    b.dist = (int *)calloc((size_t)N_LEFT, sizeof(int));
    b.queue = (int *)calloc((size_t)N_LEFT, sizeof(int));
    b.cur_iter = (int *)calloc((size_t)N_LEFT, sizeof(int));
    b.stk_u = (int *)calloc((size_t)N_LEFT, sizeof(int));
    b.stk_v = (int *)calloc((size_t)N_LEFT, sizeof(int));
    b.right_reach = (int *)calloc((size_t)N_RIGHT, sizeof(int));

    if (!g.row_ptr || !g.col_idx || !b.pair_u || !b.pair_v || !b.dist
        || !b.queue || !b.cur_iter || !b.stk_u || !b.stk_v || !b.right_reach) {
        return 1;
    }

    BenchSummary sum;
    sum.matched = 0;
    sum.phases = 0;
    sum.cover = 0;
    sum.verify_err = 0;
    sum.hash = FNV64_OFFSET;

    for (int r = 0; r < N_ROUNDS; r++) {
        build_graph(r, &g);
        for (int u = 0; u < N_LEFT; u++) {
            b.pair_u[u] = -1;
        }
        for (int v = 0; v < N_RIGHT; v++) {
            b.pair_v[v] = -1;
        }

        int matched = 0;
        int phases = 0;
        for (;;) {
            int dist_nil = hk_bfs(&g, &b);
            if (dist_nil == INF_DIST) {
                break;
            }
            int aug = hk_dfs_phase(dist_nil, &g, &b);
            matched += aug;
            phases++;
            if (aug == 0) {
                break;
            }
        }

        int cover = 0;
        int err = 0;
        verify_and_hash(r, matched, phases, &g, &b, &cover, &err, &sum.hash);
        sum.matched += (int64_t)matched;
        sum.phases += (int64_t)phases;
        sum.cover += (int64_t)cover;
        sum.verify_err += (int64_t)err;
    }

    int ok = (sum.verify_err == 0 && sum.matched > 0 && sum.phases > 0
              && sum.cover == sum.matched)
                 ? 1
                 : 0;
    printf("graph_hopcroft_karp_matching rounds=%d left=%d right=%d edges=%d "
           "matching=%lld phases=%lld cover=%lld ok=%d checksum=%016llx\n",
           N_ROUNDS, N_LEFT, N_RIGHT, M_EDGES,
           (long long)sum.matched,
           (long long)sum.phases,
           (long long)sum.cover,
           ok,
           (unsigned long long)sum.hash);

    free(g.row_ptr);
    free(g.col_idx);
    free(b.pair_u);
    free(b.pair_v);
    free(b.dist);
    free(b.queue);
    free(b.cur_iter);
    free(b.stk_u);
    free(b.stk_v);
    free(b.right_reach);
    return ok ? 0 : 1;
}
