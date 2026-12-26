/* Johnson's Reweighted All-Pairs Shortest Paths on Sparse Weighted Digraphs (C99).
 *
 * Deterministic 320-node sparse directed weighted graph benchmark (7 out-edges/node,
 * 2,240 edges/instance) with negative-weight edges (potential-shifted to guarantee no
 * negative cycles on normal instances) plus periodic negative-cycle detection instances.
 * Runs Bellman-Ford node potentials, Johnson edge reweighting, binary-heap Dijkstra from
 * every source, full triangle-inequality optimality verification, and 64-bit FNV-1a
 * checksums across N_INSTANCES instances.
 *
 * Bit-exact parity with pure Zed (`graph_johnson_apsp_sparse.zed`).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    N_NODES = 320,
    DEG = 7,
    M_EDGES = N_NODES * DEG,
    NODE_BITS = 9,
    NODE_MASK = 511,
    HEAP_CAP = 4096,
    N_INSTANCES = 8
};

static const int64_t INF_DIST = 1000000000000LL;
static const uint64_t FNV_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV_PRIME = 1099511628211ULL;

static inline int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static inline uint64_t fnv_i64(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h ^= (u >> (k * 8)) & 255ULL;
        h *= FNV_PRIME;
    }
    return h;
}

static inline void heap_push(int64_t *heap, int hlen, int64_t key) {
    int i = hlen;
    while (i > 0) {
        int p = (i - 1) >> 1;
        int64_t pk = heap[p];
        if (pk <= key) {
            break;
        }
        heap[i] = pk;
        i = p;
    }
    heap[i] = key;
}

static inline void heap_pop(int64_t *heap, int nlen) {
    int64_t last = heap[nlen];
    int i = 0;
    for (;;) {
        int l = i * 2 + 1;
        if (l >= nlen) {
            break;
        }
        int best = (l + 1 < nlen && heap[l + 1] < heap[l]) ? (l + 1) : l;
        int64_t bk = heap[best];
        if (last <= bk) {
            break;
        }
        heap[i] = bk;
        i = best;
    }
    heap[i] = last;
}

typedef struct {
    int64_t *to;
    int64_t *wt;
    int64_t *rewt;
    int64_t *phi;
    int64_t *pot;
    int64_t *dist;
    int64_t *heap;
} Workspace;

static int64_t build_graph(Workspace *ws, int inst) {
    int64_t s = (75193LL + (int64_t)inst * 104729LL) & 2147483647LL;
    for (int v = 0; v < N_NODES; v++) {
        s = lcg_next(s);
        ws->phi[v] = ((s >> 10) % 401) - 200;
    }

    int64_t neg_edges = 0;
    int inject_neg_cycle = (inst == 3 || inst == 7) ? 1 : 0;

    for (int u = 0; u < N_NODES; u++) {
        int base = u * DEG;

        s = lcg_next(s);
        int v0 = (u + 1) % N_NODES;
        int64_t w0 = 1 + ((s >> 12) % 160) + ws->phi[u] - ws->phi[v0];
        if (inject_neg_cycle && u == 13) {
            w0 = -50000;
        }
        ws->to[base + 0] = v0;
        ws->wt[base + 0] = w0;
        if (w0 < 0) {
            neg_edges++;
        }

        s = lcg_next(s);
        int v1 = (u + 17) % N_NODES;
        int64_t w1 = 1 + ((s >> 12) % 160) + ws->phi[u] - ws->phi[v1];
        ws->to[base + 1] = v1;
        ws->wt[base + 1] = w1;
        if (w1 < 0) {
            neg_edges++;
        }

        for (int k = 2; k < DEG; k++) {
            s = lcg_next(s);
            int vk = (int)((s >> 11) % N_NODES);
            if (vk == u) {
                vk = (u + 3 + k) % N_NODES;
            }
            s = lcg_next(s);
            int64_t wk = 1 + ((s >> 12) % 160) + ws->phi[u] - ws->phi[vk];
            ws->to[base + k] = vk;
            ws->wt[base + k] = wk;
            if (wk < 0) {
                neg_edges++;
            }
        }
    }

    return neg_edges;
}

static int bellman_ford_potentials(Workspace *ws) {
    for (int v = 0; v < N_NODES; v++) {
        ws->pot[v] = 0;
    }
    int neg_cycle = 0;
    for (int pass = 0; pass < N_NODES; pass++) {
        int changed = 0;
        for (int u = 0; u < N_NODES; u++) {
            int64_t hu = ws->pot[u];
            int base = u * DEG;
            for (int k = 0; k < DEG; k++) {
                int v = (int)ws->to[base + k];
                int64_t cand = hu + ws->wt[base + k];
                if (cand < ws->pot[v]) {
                    ws->pot[v] = cand;
                    changed = 1;
                }
            }
        }
        if (!changed) {
            break;
        }
        if (pass == N_NODES - 1) {
            neg_cycle = 1;
        }
    }
    return neg_cycle;
}

static int reweight_edges(Workspace *ws) {
    int ok = 1;
    for (int u = 0; u < N_NODES; u++) {
        int64_t hu = ws->pot[u];
        int base = u * DEG;
        for (int k = 0; k < DEG; k++) {
            int v = (int)ws->to[base + k];
            int64_t rw = ws->wt[base + k] + hu - ws->pot[v];
            ws->rewt[base + k] = rw;
            if (rw < 0) {
                ok = 0;
            }
        }
    }
    return ok;
}

static void dijkstra_source(Workspace *ws, int src) {
    for (int v = 0; v < N_NODES; v++) {
        ws->dist[v] = INF_DIST;
    }
    ws->dist[src] = 0;
    ws->heap[0] = (int64_t)src;
    int hlen = 1;

    while (hlen > 0) {
        int64_t top = ws->heap[0];
        hlen--;
        if (hlen > 0) {
            heap_pop(ws->heap, hlen);
        }
        int64_t d = top >> NODE_BITS;
        int u = (int)(top & NODE_MASK);
        if (d > ws->dist[u]) {
            continue;
        }
        int base = u * DEG;
        for (int k = 0; k < DEG; k++) {
            int v = (int)ws->to[base + k];
            int64_t nd = d + ws->rewt[base + k];
            if (nd < ws->dist[v]) {
                ws->dist[v] = nd;
                if (hlen < HEAP_CAP) {
                    heap_push(ws->heap, hlen, (nd << NODE_BITS) | (int64_t)v);
                    hlen++;
                }
            }
        }
    }
}

int main(void) {
    Workspace ws;
    ws.to = (int64_t *)malloc((size_t)M_EDGES * sizeof(int64_t));
    ws.wt = (int64_t *)malloc((size_t)M_EDGES * sizeof(int64_t));
    ws.rewt = (int64_t *)malloc((size_t)M_EDGES * sizeof(int64_t));
    ws.phi = (int64_t *)malloc((size_t)N_NODES * sizeof(int64_t));
    ws.pot = (int64_t *)malloc((size_t)N_NODES * sizeof(int64_t));
    ws.dist = (int64_t *)malloc((size_t)N_NODES * sizeof(int64_t));
    ws.heap = (int64_t *)malloc((size_t)HEAP_CAP * sizeof(int64_t));
    if (!ws.to || !ws.wt || !ws.rewt || !ws.phi || !ws.pot || !ws.dist || !ws.heap) {
        fprintf(stderr, "allocation failed\n");
        return 1;
    }

    int64_t total_neg_edges = 0;
    int64_t neg_cycles = 0;
    int64_t reachable_pairs = 0;
    int64_t dist_sum = 0;
    int64_t max_dist = -INF_DIST;
    int all_ok = 1;
    uint64_t checksum = FNV_OFFSET;

    for (int inst = 0; inst < N_INSTANCES; inst++) {
        int64_t neg_edges = build_graph(&ws, inst);
        total_neg_edges += neg_edges;

        int has_neg_cycle = bellman_ford_potentials(&ws);
        if (has_neg_cycle) {
            neg_cycles++;
            checksum = fnv_i64(checksum, -1000LL - (int64_t)inst);
            continue;
        }

        if (!reweight_edges(&ws)) {
            all_ok = 0;
        }
        for (int v = 0; v < N_NODES; v++) {
            checksum = fnv_i64(checksum, ws.pot[v]);
        }

        for (int s = 0; s < N_NODES; s++) {
            dijkstra_source(&ws, s);
            int64_t hs = ws.pot[s];

            for (int v = 0; v < N_NODES; v++) {
                int64_t dv = ws.dist[v];
                if (dv < INF_DIST) {
                    int64_t orig_d = dv - hs + ws.pot[v];
                    reachable_pairs++;
                    dist_sum += orig_d;
                    if (orig_d > max_dist) {
                        max_dist = orig_d;
                    }
                    checksum = fnv_i64(checksum, orig_d);
                } else {
                    checksum = fnv_i64(checksum, INF_DIST);
                }
            }

            for (int u = 0; u < N_NODES; u++) {
                int64_t du = ws.dist[u];
                if (du >= INF_DIST) {
                    continue;
                }
                int64_t orig_u = du - hs + ws.pot[u];
                int base = u * DEG;
                for (int k = 0; k < DEG; k++) {
                    int v = (int)ws.to[base + k];
                    int64_t dv = ws.dist[v];
                    if (dv >= INF_DIST) {
                        all_ok = 0;
                    } else {
                        int64_t orig_v = dv - hs + ws.pot[v];
                        if (orig_u + ws.wt[base + k] < orig_v) {
                            all_ok = 0;
                        }
                    }
                }
            }
        }
    }

    printf("graph_johnson_apsp_sparse nodes=%d edges=%d instances=%d neg_edges=%lld "
           "neg_cycles=%lld reachable=%lld dist_sum=%lld max_dist=%lld ok=%d checksum=%016llx\n",
           N_NODES,
           M_EDGES,
           N_INSTANCES,
           (long long)total_neg_edges,
           (long long)neg_cycles,
           (long long)reachable_pairs,
           (long long)dist_sum,
           (long long)max_dist,
           all_ok,
           (unsigned long long)checksum);

    free(ws.to);
    free(ws.wt);
    free(ws.rewt);
    free(ws.phi);
    free(ws.pot);
    free(ws.dist);
    free(ws.heap);
    return all_ok ? 0 : 1;
}
