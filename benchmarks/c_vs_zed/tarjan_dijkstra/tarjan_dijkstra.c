/*
 * C99 Sparse CSR Graph Benchmark: Iterative Tarjan SCC + Multi-Source
 * Binary-Heap Dijkstra + 10-Iteration Deterministic PageRank.
 *
 * 1x: 2,048 nodes, 16,384 edges, 16 Dijkstra sources.
 * 8x: 16,384 nodes, 131,072 edges, 16 Dijkstra sources.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static const int64_t BASE_NODES = 2048;
static const int64_t EDGES_PER_NODE = 8;
static const int64_t DIJKSTRA_SOURCES = 16;
static const int64_t PAGERANK_ITERS = 10;
static const double PAGERANK_DAMP = 0.85;
static const double PR_SCALE_E6 = 1000000.0;
static const double PR_SCALE_E9 = 1000000000.0;

static const int64_t COMM_SIZE = 64;
static const int64_t SUPERBLOCK_COMMS = 4;
static const int64_t HUB_STRIDE = 16;
static const int64_t HUB_DEG = 23;
static const int64_t REG_DEG = 7;
static const int64_t MAX_WEIGHT = 1000;
static const int64_t INF_DIST = 1000000000000LL;

static const int64_t LCG_MUL = 1103515245LL;
static const int64_t LCG_INC = 12345LL;
static const int64_t LCG_MOD = 2147483647LL;
static const int64_t SEED_BASE = 1337LL;
static const int64_t SEED_MUL = 7919LL;

static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;
static const uint32_t U32_UNREACH = 0xFFFFFFFFu;

typedef struct {
    int64_t n;
    int64_t m;
    int64_t *row_ptr;
    int64_t *col_idx;
    int64_t *weights;
} CsrGraph;

typedef struct {
    int64_t scc_count;
    int64_t max_scc;
    int64_t *scc_id;
} TarjanResult;

static inline int64_t lcg_next(int64_t s) {
    return (s * LCG_MUL + LCG_INC) % LCG_MOD;
}

static inline uint64_t fnv64_u32(uint64_t h, uint32_t v) {
    return (h ^ (uint64_t)v) * FNV64_PRIME;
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
    }
    return acc > 0 ? acc : def_val;
}

static int64_t pick_target(
    int64_t u,
    int64_t e,
    int64_t n_comm,
    int64_t r1,
    int64_t r2
) {
    int64_t comm = u / COMM_SIZE;
    int64_t base = comm * COMM_SIZE;
    int64_t uloc = u % COMM_SIZE;
    if (e == 0) {
        if (uloc == COMM_SIZE - 1 && (comm % SUPERBLOCK_COMMS) == (SUPERBLOCK_COMMS - 1)) {
            if (comm + 1 < n_comm) {
                return (comm + 1) * COMM_SIZE;
            }
            return base;
        }
        return base + ((uloc + 1) % COMM_SIZE);
    }
    if (e == 1) {
        return base + ((uloc + 3 + (r1 % 7)) % COMM_SIZE);
    }
    int64_t kind = r1 % 20;
    if (kind < 13) {
        if ((r2 % 4) == 0) {
            return base + (((r2 / 4) % 4) * HUB_STRIDE);
        }
        return base + (r2 % COMM_SIZE);
    }
    if (kind < 18) {
        int64_t c2 = comm + 1 + (r2 % 4);
        if (c2 < n_comm) {
            return c2 * COMM_SIZE + (((r2 / 4) % 4) * HUB_STRIDE);
        }
        return base + (r2 % COMM_SIZE);
    }
    if ((comm % SUPERBLOCK_COMMS) != 0) {
        return (comm - 1) * COMM_SIZE + (r2 % COMM_SIZE);
    }
    return base + (((r2 / 4) % 4) * HUB_STRIDE);
}

static CsrGraph build_graph(int64_t scale) {
    int64_t n = BASE_NODES * scale;
    int64_t m = BASE_NODES * EDGES_PER_NODE * scale;
    int64_t n_comm = n / COMM_SIZE;

    int64_t *row_ptr = (int64_t *)malloc((size_t)(n + 1) * sizeof(int64_t));
    int64_t *col_idx = (int64_t *)malloc((size_t)m * sizeof(int64_t));
    int64_t *weights = (int64_t *)malloc((size_t)m * sizeof(int64_t));
    if (row_ptr == NULL || col_idx == NULL || weights == NULL) {
        fprintf(stderr, "allocation failed\n");
        exit(1);
    }

    row_ptr[0] = 0;
    for (int64_t u = 0; u < n; u++) {
        int64_t deg = (u % HUB_STRIDE == 0) ? HUB_DEG : REG_DEG;
        row_ptr[u + 1] = row_ptr[u] + deg;
    }

    int64_t rng = SEED_BASE + scale * SEED_MUL;
    int64_t pos = 0;
    for (int64_t u = 0; u < n; u++) {
        int64_t deg = row_ptr[u + 1] - row_ptr[u];
        for (int64_t e = 0; e < deg; e++) {
            int64_t r1 = lcg_next(rng);
            int64_t r2 = lcg_next(r1);
            rng = r2;
            col_idx[pos] = pick_target(u, e, n_comm, r1, r2);
            weights[pos] = 1 + (r2 % MAX_WEIGHT);
            pos++;
        }
    }

    CsrGraph g = {n, m, row_ptr, col_idx, weights};
    return g;
}

static TarjanResult run_tarjan(const CsrGraph *g) {
    int64_t n = g->n;
    int64_t *disc = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *low = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *on_stk = (int64_t *)calloc((size_t)n, sizeof(int64_t));
    int64_t *scc_id = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *tstk = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *call_u = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *call_e = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    if (!disc || !low || !on_stk || !scc_id || !tstk || !call_u || !call_e) {
        fprintf(stderr, "allocation failed\n");
        exit(1);
    }

    for (int64_t i = 0; i < n; i++) {
        disc[i] = -1;
        low[i] = 0;
        scc_id[i] = -1;
    }

    int64_t timer = 0;
    int64_t tlen = 0;
    int64_t scc_count = 0;
    int64_t max_scc = 0;

    for (int64_t root = 0; root < n; root++) {
        if (disc[root] != -1) {
            continue;
        }
        disc[root] = timer;
        low[root] = timer;
        timer++;
        tstk[tlen++] = root;
        on_stk[root] = 1;
        call_u[0] = root;
        call_e[0] = g->row_ptr[root];
        int64_t ctop = 1;

        while (ctop > 0) {
            int64_t u = call_u[ctop - 1];
            int64_t e = call_e[ctop - 1];
            int64_t e_end = g->row_ptr[u + 1];
            if (e < e_end) {
                call_e[ctop - 1] = e + 1;
                int64_t v = g->col_idx[e];
                if (disc[v] == -1) {
                    disc[v] = timer;
                    low[v] = timer;
                    timer++;
                    tstk[tlen++] = v;
                    on_stk[v] = 1;
                    call_u[ctop] = v;
                    call_e[ctop] = g->row_ptr[v];
                    ctop++;
                } else if (on_stk[v] == 1) {
                    if (disc[v] < low[u]) {
                        low[u] = disc[v];
                    }
                }
            } else {
                ctop--;
                if (low[u] == disc[u]) {
                    int64_t sz = 0;
                    for (;;) {
                        int64_t w = tstk[--tlen];
                        on_stk[w] = 0;
                        scc_id[w] = scc_count;
                        sz++;
                        if (w == u) {
                            break;
                        }
                    }
                    scc_count++;
                    if (sz > max_scc) {
                        max_scc = sz;
                    }
                }
                if (ctop > 0) {
                    int64_t p = call_u[ctop - 1];
                    if (low[u] < low[p]) {
                        low[p] = low[u];
                    }
                }
            }
        }
    }

    free(disc);
    free(low);
    free(on_stk);
    free(tstk);
    free(call_u);
    free(call_e);

    TarjanResult res = {scc_count, max_scc, scc_id};
    return res;
}

static void heap_push(int64_t *hd, int64_t *hu, int64_t *hlen, int64_t d, int64_t u) {
    int64_t i = (*hlen)++;
    while (i > 0) {
        int64_t p = (i - 1) / 2;
        if (hd[p] <= d) {
            break;
        }
        hd[i] = hd[p];
        hu[i] = hu[p];
        i = p;
    }
    hd[i] = d;
    hu[i] = u;
}

static void heap_pop(int64_t *hd, int64_t *hu, int64_t *hlen, int64_t *out_d, int64_t *out_u) {
    *out_d = hd[0];
    *out_u = hu[0];
    int64_t nlen = --(*hlen);
    if (nlen == 0) {
        return;
    }
    int64_t ld = hd[nlen];
    int64_t lu = hu[nlen];
    int64_t i = 0;
    for (;;) {
        int64_t l = 2 * i + 1;
        if (l >= nlen) {
            break;
        }
        int64_t r = l + 1;
        int64_t c = (r < nlen && hd[r] < hd[l]) ? r : l;
        if (hd[c] >= ld) {
            break;
        }
        hd[i] = hd[c];
        hu[i] = hu[c];
        i = c;
    }
    hd[i] = ld;
    hu[i] = lu;
}

static int64_t run_dijkstra_multi(const CsrGraph *g, uint64_t *chk) {
    int64_t n = g->n;
    int64_t cap = g->m + n + 1;
    int64_t *dist = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *hd = (int64_t *)malloc((size_t)cap * sizeof(int64_t));
    int64_t *hu = (int64_t *)malloc((size_t)cap * sizeof(int64_t));
    if (!dist || !hd || !hu) {
        fprintf(stderr, "allocation failed\n");
        exit(1);
    }

    int64_t stride = n / DIJKSTRA_SOURCES;
    int64_t total_dist = 0;
    uint64_t h = *chk;

    for (int64_t k = 0; k < DIJKSTRA_SOURCES; k++) {
        int64_t src = k * stride;
        for (int64_t i = 0; i < n; i++) {
            dist[i] = INF_DIST;
        }
        dist[src] = 0;
        int64_t hlen = 0;
        heap_push(hd, hu, &hlen, 0, src);

        while (hlen > 0) {
            int64_t d = 0;
            int64_t u = 0;
            heap_pop(hd, hu, &hlen, &d, &u);
            if (d > dist[u]) {
                continue;
            }
            int64_t s = g->row_ptr[u];
            int64_t e = g->row_ptr[u + 1];
            for (int64_t ei = s; ei < e; ei++) {
                int64_t v = g->col_idx[ei];
                int64_t nd = d + g->weights[ei];
                if (nd < dist[v]) {
                    dist[v] = nd;
                    heap_push(hd, hu, &hlen, nd, v);
                }
            }
        }

        for (int64_t i = 0; i < n; i++) {
            if (dist[i] < INF_DIST) {
                total_dist += dist[i];
                h = fnv64_u32(h, (uint32_t)(dist[i] & 0xFFFFFFFFLL));
            } else {
                h = fnv64_u32(h, U32_UNREACH);
            }
        }
    }

    free(dist);
    free(hd);
    free(hu);
    *chk = h;
    return total_dist;
}

static int64_t run_pagerank(const CsrGraph *g, uint64_t *chk) {
    int64_t n = g->n;
    double inv_n = 1.0 / (double)n;
    double *pr = (double *)malloc((size_t)n * sizeof(double));
    double *nxt = (double *)malloc((size_t)n * sizeof(double));
    if (!pr || !nxt) {
        fprintf(stderr, "allocation failed\n");
        exit(1);
    }

    for (int64_t i = 0; i < n; i++) {
        pr[i] = inv_n;
    }

    for (int64_t it = 0; it < PAGERANK_ITERS; it++) {
        double dangling = 0.0;
        for (int64_t u = 0; u < n; u++) {
            if (g->row_ptr[u + 1] == g->row_ptr[u]) {
                dangling += pr[u];
            }
        }
        double base = (1.0 - PAGERANK_DAMP) * inv_n + PAGERANK_DAMP * dangling * inv_n;
        for (int64_t i = 0; i < n; i++) {
            nxt[i] = base;
        }
        for (int64_t u = 0; u < n; u++) {
            int64_t s = g->row_ptr[u];
            int64_t e = g->row_ptr[u + 1];
            int64_t deg = e - s;
            if (deg > 0) {
                double contrib = PAGERANK_DAMP * pr[u] / (double)deg;
                for (int64_t ei = s; ei < e; ei++) {
                    nxt[g->col_idx[ei]] += contrib;
                }
            }
        }
        double *tmp = pr;
        pr = nxt;
        nxt = tmp;
    }

    double max_pr = 0.0;
    uint64_t h = *chk;
    for (int64_t i = 0; i < n; i++) {
        if (pr[i] > max_pr) {
            max_pr = pr[i];
        }
        int64_t q = (int64_t)floor(pr[i] * PR_SCALE_E9 + 0.5);
        h = fnv64_u32(h, (uint32_t)(q & 0xFFFFFFFFLL));
    }

    int64_t pr_top_e6 = (int64_t)floor(max_pr * PR_SCALE_E6 + 0.5);
    free(pr);
    free(nxt);
    *chk = h;
    return pr_top_e6;
}

int main(int argc, char **argv) {
    int64_t scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    CsrGraph g = build_graph(scale);
    TarjanResult tr = run_tarjan(&g);

    uint64_t chk = FNV64_OFFSET;
    for (int64_t i = 0; i < g.n; i++) {
        chk = fnv64_u32(chk, (uint32_t)(tr.scc_id[i] & 0xFFFFFFFFLL));
    }

    int64_t dist_sum = run_dijkstra_multi(&g, &chk);
    int64_t pr_top_e6 = run_pagerank(&g, &chk);

    printf("tarjan_dijkstra scale=%lld nodes=%lld edges=%lld sources=%lld\n",
           (long long)scale,
           (long long)g.n,
           (long long)g.m,
           (long long)DIJKSTRA_SOURCES);
    printf("scc_count=%lld max_scc=%lld dist_sum=%lld pr_top_e6=%lld fnv64=%016llx\n",
           (long long)tr.scc_count,
           (long long)tr.max_scc,
           (long long)dist_sum,
           (long long)pr_top_e6,
           (unsigned long long)chk);

    free(tr.scc_id);
    free(g.row_ptr);
    free(g.col_idx);
    free(g.weights);
    return 0;
}
