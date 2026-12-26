/* Contraction Hierarchies (CH) Bidirectional Dijkstra Road-Network Shortest-Path Benchmark (C99).
 *
 * 40x40 hierarchical directed road network (local streets, arterials, highways, ramps, bypasses),
 * lazy-update binary min-heap node contraction with bounded witness Dijkstra, upward CSR graphs,
 * stall-on-demand bidirectional CH queries, iterative shortcut path unpacking, and plain-Dijkstra
 * ground-truth verification with bit-exact 64-bit FNV-1a checksums.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    GRID_W = 40,
    GRID_H = 40,
    N_NODES = 1600,
    MAX_DYN_EDGES = 16384,
    WITNESS_LIMIT = 32,
    WITNESS_HOP_MAX = 5,
    BASE_QUERIES = 2048,
    UNPACK_STRIDE = 4,
    VERIFY_COUNT = 16,
    INF_DIST = 1000000000
};

static const uint32_t LCG_SEED0 = 2463534242u;
static const uint32_t LCG_A = 1664525u;
static const uint32_t LCG_C = 1013904223u;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

static inline uint32_t lcg_next(uint32_t *s) {
    *s = (*s) * LCG_A + LCG_C;
    return *s;
}

static inline Hash64 fnv64_init(void) {
    Hash64 h = { 3421674724u, 2216829733u };
    return h;
}

static inline Hash64 fnv64_step(Hash64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        uint64_t x = (uint64_t)(h.lo ^ (uint32_t)((uv >> (k * 8)) & 255u));
        uint64_t p = x * 435u;
        uint32_t nhi = (uint32_t)((uint64_t)h.hi * 435u + (x & 16777215u) * 256u + (p >> 32));
        h.hi = nhi;
        h.lo = (uint32_t)(p & 0xffffffffu);
    }
    return h;
}

static void fnv_hex(Hash64 h, char out[17]) {
    static const char hex[] = "0123456789abcdef";
    for (int i = 0; i < 16; i++) {
        uint32_t word = (i < 8) ? h.hi : h.lo;
        uint32_t d = (word >> ((7 - (i & 7)) * 4)) & 15u;
        out[i] = hex[d];
    }
    out[16] = '\0';
}

typedef struct {
    int *k;
    int *v;
    int len;
} MinHeap;

static inline void heap_push(MinHeap *h, int key, int val) {
    int i = h->len++;
    h->k[i] = key;
    h->v[i] = val;
    while (i > 0) {
        int p = (i - 1) >> 1;
        if (h->k[p] < h->k[i] || (h->k[p] == h->k[i] && h->v[p] <= h->v[i])) {
            break;
        }
        int tk = h->k[p];
        int tv = h->v[p];
        h->k[p] = h->k[i];
        h->v[p] = h->v[i];
        h->k[i] = tk;
        h->v[i] = tv;
        i = p;
    }
}

static inline void heap_pop(MinHeap *h, int *out_k, int *out_v) {
    *out_k = h->k[0];
    *out_v = h->v[0];
    h->len--;
    if (h->len > 0) {
        h->k[0] = h->k[h->len];
        h->v[0] = h->v[h->len];
        int i = 0;
        for (;;) {
            int l = (i << 1) + 1;
            if (l >= h->len) break;
            int r = l + 1;
            int sm = l;
            if (r < h->len &&
                (h->k[r] < h->k[l] || (h->k[r] == h->k[l] && h->v[r] < h->v[l]))) {
                sm = r;
            }
            if (h->k[i] < h->k[sm] || (h->k[i] == h->k[sm] && h->v[i] <= h->v[sm])) {
                break;
            }
            int tk = h->k[i];
            int tv = h->v[i];
            h->k[i] = h->k[sm];
            h->v[i] = h->v[sm];
            h->k[sm] = tk;
            h->v[sm] = tv;
            i = sm;
        }
    }
}

typedef struct {
    int f_head[N_NODES];
    int b_head[N_NODES];
    int f_to[MAX_DYN_EDGES];
    int f_w[MAX_DYN_EDGES];
    int f_mid[MAX_DYN_EDGES];
    int f_next[MAX_DYN_EDGES];
    int b_to[MAX_DYN_EDGES];
    int b_w[MAX_DYN_EDGES];
    int b_mid[MAX_DYN_EDGES];
    int b_next[MAX_DYN_EDGES];
    int f_cnt;
    int b_cnt;
} DynGraph;

static void dyn_init(DynGraph *g) {
    for (int i = 0; i < N_NODES; i++) {
        g->f_head[i] = -1;
        g->b_head[i] = -1;
    }
    g->f_cnt = 0;
    g->b_cnt = 0;
}

static int dyn_add_or_update(DynGraph *g, int u, int v, int w, int mid) {
    if (u == v) return 0;
    for (int e = g->f_head[u]; e != -1; e = g->f_next[e]) {
        if (g->f_to[e] == v) {
            if (w < g->f_w[e]) {
                g->f_w[e] = w;
                g->f_mid[e] = mid;
                for (int be = g->b_head[v]; be != -1; be = g->b_next[be]) {
                    if (g->b_to[be] == u) {
                        g->b_w[be] = w;
                        g->b_mid[be] = mid;
                        break;
                    }
                }
                return 1;
            }
            return 0;
        }
    }
    if (g->f_cnt >= MAX_DYN_EDGES || g->b_cnt >= MAX_DYN_EDGES) return 0;
    int fe = g->f_cnt++;
    g->f_to[fe] = v;
    g->f_w[fe] = w;
    g->f_mid[fe] = mid;
    g->f_next[fe] = g->f_head[u];
    g->f_head[u] = fe;

    int be = g->b_cnt++;
    g->b_to[be] = u;
    g->b_w[be] = w;
    g->b_mid[be] = mid;
    g->b_next[be] = g->b_head[v];
    g->b_head[v] = be;
    return 1;
}

static void build_road_network(DynGraph *g, uint32_t *rng) {
    for (int r = 0; r < GRID_H; r++) {
        for (int c = 0; c < GRID_W; c++) {
            int u = r * GRID_W + c;
            if (c + 1 < GRID_W) {
                int v = r * GRID_W + (c + 1);
                int base;
                if (r % 8 == 0) {
                    base = 12 + (int)(lcg_next(rng) % 10u);
                } else if (r % 4 == 0) {
                    base = 35 + (int)(lcg_next(rng) % 20u);
                } else {
                    base = 90 + (int)(lcg_next(rng) % 50u);
                }
                int w1 = base + (int)(lcg_next(rng) % 7u);
                int w2 = base + (int)(lcg_next(rng) % 7u);
                dyn_add_or_update(g, u, v, w1, -1);
                dyn_add_or_update(g, v, u, w2, -1);
            }
            if (r + 1 < GRID_H) {
                int v = (r + 1) * GRID_W + c;
                int base;
                if (c % 8 == 0) {
                    base = 12 + (int)(lcg_next(rng) % 10u);
                } else if (c % 4 == 0) {
                    base = 35 + (int)(lcg_next(rng) % 20u);
                } else {
                    base = 90 + (int)(lcg_next(rng) % 50u);
                }
                int w1 = base + (int)(lcg_next(rng) % 7u);
                int w2 = base + (int)(lcg_next(rng) % 7u);
                dyn_add_or_update(g, u, v, w1, -1);
                dyn_add_or_update(g, v, u, w2, -1);
            }
            if (r % 4 == 0 && c % 4 == 0) {
                if (r + 1 < GRID_H && c + 1 < GRID_W) {
                    int v = (r + 1) * GRID_W + (c + 1);
                    int base = 50 + (int)(lcg_next(rng) % 25u);
                    int w1 = base + (int)(lcg_next(rng) % 7u);
                    int w2 = base + (int)(lcg_next(rng) % 7u);
                    dyn_add_or_update(g, u, v, w1, -1);
                    dyn_add_or_update(g, v, u, w2, -1);
                }
                if (r + 1 < GRID_H && c > 0) {
                    int v = (r + 1) * GRID_W + (c - 1);
                    int base = 50 + (int)(lcg_next(rng) % 25u);
                    int w1 = base + (int)(lcg_next(rng) % 7u);
                    int w2 = base + (int)(lcg_next(rng) % 7u);
                    dyn_add_or_update(g, u, v, w1, -1);
                    dyn_add_or_update(g, v, u, w2, -1);
                }
            }
            if (r % 8 == 0 && c % 8 == 0) {
                if (c + 8 < GRID_W) {
                    int v = r * GRID_W + (c + 8);
                    int base = 70 + (int)(lcg_next(rng) % 25u);
                    int w1 = base + (int)(lcg_next(rng) % 7u);
                    int w2 = base + (int)(lcg_next(rng) % 7u);
                    dyn_add_or_update(g, u, v, w1, -1);
                    dyn_add_or_update(g, v, u, w2, -1);
                }
                if (r + 8 < GRID_H) {
                    int v = (r + 8) * GRID_W + c;
                    int base = 70 + (int)(lcg_next(rng) % 25u);
                    int w1 = base + (int)(lcg_next(rng) % 7u);
                    int w2 = base + (int)(lcg_next(rng) % 7u);
                    dyn_add_or_update(g, u, v, w1, -1);
                    dyn_add_or_update(g, v, u, w2, -1);
                }
            }
        }
    }
}

typedef struct {
    int off[N_NODES + 1];
    int *to;
    int *w;
    int *mid;
    int n_edges;
} CsrGraph;

static void build_orig_csr(const DynGraph *g, CsrGraph *csr) {
    int deg[N_NODES];
    memset(deg, 0, sizeof(deg));
    int total = 0;
    for (int u = 0; u < N_NODES; u++) {
        for (int e = g->f_head[u]; e != -1; e = g->f_next[e]) {
            deg[u]++;
            total++;
        }
    }
    csr->off[0] = 0;
    for (int u = 0; u < N_NODES; u++) {
        csr->off[u + 1] = csr->off[u] + deg[u];
    }
    csr->to = (int *)malloc((size_t)(total > 0 ? total : 1) * sizeof(int));
    csr->w = (int *)malloc((size_t)(total > 0 ? total : 1) * sizeof(int));
    csr->mid = (int *)malloc((size_t)(total > 0 ? total : 1) * sizeof(int));
    csr->n_edges = total;
    for (int u = 0; u < N_NODES; u++) {
        int pos = csr->off[u];
        for (int e = g->f_head[u]; e != -1; e = g->f_next[e]) {
            csr->to[pos] = g->f_to[e];
            csr->w[pos] = g->f_w[e];
            csr->mid[pos] = g->f_mid[e];
            pos++;
        }
    }
}

static void build_upward_csr(const DynGraph *g, const int *rank, int is_bwd, CsrGraph *csr) {
    int deg[N_NODES];
    memset(deg, 0, sizeof(deg));
    int total = 0;
    for (int u = 0; u < N_NODES; u++) {
        int head = is_bwd ? g->b_head[u] : g->f_head[u];
        for (int e = head; e != -1; e = is_bwd ? g->b_next[e] : g->f_next[e]) {
            int v = is_bwd ? g->b_to[e] : g->f_to[e];
            if (rank[v] > rank[u]) {
                deg[u]++;
                total++;
            }
        }
    }
    csr->off[0] = 0;
    for (int u = 0; u < N_NODES; u++) {
        csr->off[u + 1] = csr->off[u] + deg[u];
    }
    csr->to = (int *)malloc((size_t)(total > 0 ? total : 1) * sizeof(int));
    csr->w = (int *)malloc((size_t)(total > 0 ? total : 1) * sizeof(int));
    csr->mid = (int *)malloc((size_t)(total > 0 ? total : 1) * sizeof(int));
    csr->n_edges = total;
    for (int u = 0; u < N_NODES; u++) {
        int pos = csr->off[u];
        int head = is_bwd ? g->b_head[u] : g->f_head[u];
        for (int e = head; e != -1; e = is_bwd ? g->b_next[e] : g->f_next[e]) {
            int v = is_bwd ? g->b_to[e] : g->f_to[e];
            if (rank[v] > rank[u]) {
                csr->to[pos] = v;
                csr->w[pos] = is_bwd ? g->b_w[e] : g->f_w[e];
                csr->mid[pos] = is_bwd ? g->b_mid[e] : g->f_mid[e];
                pos++;
            }
        }
    }
}

typedef struct {
    int w_dist[N_NODES];
    int w_hops[N_NODES];
    int w_stamp[N_NODES];
    int stamp;
    int hk[N_NODES * 4];
    int hv[N_NODES * 4];
    int in_n[64];
    int in_w[64];
    int out_n[64];
    int out_w[64];
} WitnessWS;

static void witness_search(const DynGraph *g, const int *contracted, WitnessWS *ws,
                           int src, int avoid, int max_dist) {
    ws->stamp++;
    int st = ws->stamp;
    MinHeap h = { ws->hk, ws->hv, 0 };
    ws->w_stamp[src] = st;
    ws->w_dist[src] = 0;
    ws->w_hops[src] = 0;
    heap_push(&h, 0, src);

    int settled = 0;
    while (h.len > 0 && settled < WITNESS_LIMIT) {
        int d, u;
        heap_pop(&h, &d, &u);
        if (d > max_dist) break;
        if (d > ws->w_dist[u]) continue;
        settled++;
        int hu = ws->w_hops[u];
        if (hu >= WITNESS_HOP_MAX) continue;
        for (int e = g->f_head[u]; e != -1; e = g->f_next[e]) {
            int nxt = g->f_to[e];
            if (nxt == avoid || contracted[nxt]) continue;
            int nd = d + g->f_w[e];
            if (nd > max_dist) continue;
            if (ws->w_stamp[nxt] != st || nd < ws->w_dist[nxt]) {
                ws->w_stamp[nxt] = st;
                ws->w_dist[nxt] = nd;
                ws->w_hops[nxt] = hu + 1;
                heap_push(&h, nd, nxt);
            }
        }
    }
}

static int eval_or_contract(DynGraph *g, const int *contracted, int *contracted_nbrs, int *level,
                            WitnessWS *ws, int v, int dry_run, int *out_added) {
    int nin = 0;
    for (int e = g->b_head[v]; e != -1; e = g->b_next[e]) {
        int u = g->b_to[e];
        if (!contracted[u] && nin < 64) {
            ws->in_n[nin] = u;
            ws->in_w[nin] = g->b_w[e];
            nin++;
        }
    }
    int nout = 0;
    int max_out_w = 0;
    for (int e = g->f_head[v]; e != -1; e = g->f_next[e]) {
        int t = g->f_to[e];
        if (!contracted[t] && nout < 64) {
            ws->out_n[nout] = t;
            ws->out_w[nout] = g->f_w[e];
            if (g->f_w[e] > max_out_w) max_out_w = g->f_w[e];
            nout++;
        }
    }

    int needed = 0;
    int added = 0;
    if (nin > 0 && nout > 0) {
        for (int i = 0; i < nin; i++) {
            int u = ws->in_n[i];
            int w_uv = ws->in_w[i];
            int max_d = w_uv + max_out_w;
            witness_search(g, contracted, ws, u, v, max_d);
            int st = ws->stamp;
            for (int j = 0; j < nout; j++) {
                int t = ws->out_n[j];
                if (t == u) continue;
                int sc_w = w_uv + ws->out_w[j];
                int has_w = (ws->w_stamp[t] == st) && (ws->w_dist[t] <= sc_w);
                if (!has_w) {
                    needed++;
                    if (!dry_run) {
                        if (dyn_add_or_update(g, u, t, sc_w, v)) {
                            added++;
                        }
                    }
                }
            }
        }
    }

    if (!dry_run) {
        int nv_lvl = level[v] + 1;
        for (int i = 0; i < nin; i++) {
            int u = ws->in_n[i];
            contracted_nbrs[u]++;
            if (nv_lvl > level[u]) level[u] = nv_lvl;
        }
        for (int j = 0; j < nout; j++) {
            int t = ws->out_n[j];
            contracted_nbrs[t]++;
            if (nv_lvl > level[t]) level[t] = nv_lvl;
        }
        *out_added = added;
    }

    int edge_diff = needed - (nin + nout);
    return edge_diff * 4 + contracted_nbrs[v] * 2 + level[v];
}

typedef struct {
    int df[N_NODES];
    int db[N_NODES];
    int sf[N_NODES];
    int sb[N_NODES];
    int pf[N_NODES];
    int pb[N_NODES];
    int mf[N_NODES];
    int mb[N_NODES];
    int stamp;
    int fhk[N_NODES * 4];
    int fhv[N_NODES * 4];
    int bhk[N_NODES * 4];
    int bhv[N_NODES * 4];
    int st_u[256];
    int st_v[256];
    int st_m[256];
} QueryWS;

static int is_stalled(const CsrGraph *opp_csr, const int *dist, const int *st_arr,
                      int stamp, int u, int du) {
    int s = opp_csr->off[u];
    int e = opp_csr->off[u + 1];
    for (int i = s; i < e; i++) {
        int w = opp_csr->to[i];
        if (st_arr[w] == stamp && dist[w] + opp_csr->w[i] < du) {
            return 1;
        }
    }
    return 0;
}

typedef struct {
    int dist;
    int meet;
    int settled_f;
    int settled_b;
    int stalled;
} ChRes;

static ChRes query_ch(const CsrGraph *uf, const CsrGraph *ub, QueryWS *qws, int src, int dst) {
    ChRes res = { INF_DIST, -1, 0, 0, 0 };
    if (src == dst) {
        res.dist = 0;
        res.meet = src;
        return res;
    }
    qws->stamp++;
    int st = qws->stamp;
    MinHeap fh = { qws->fhk, qws->fhv, 0 };
    MinHeap bh = { qws->bhk, qws->bhv, 0 };

    qws->sf[src] = st;
    qws->df[src] = 0;
    qws->pf[src] = -1;
    qws->mf[src] = -1;
    heap_push(&fh, 0, src);

    qws->sb[dst] = st;
    qws->db[dst] = 0;
    qws->pb[dst] = -1;
    qws->mb[dst] = -1;
    heap_push(&bh, 0, dst);

    int mu = INF_DIST;
    int meet = -1;
    int set_f = 0;
    int set_b = 0;
    int stalled = 0;

    while (fh.len > 0 || bh.len > 0) {
        int use_f;
        if (fh.len > 0 && bh.len > 0) {
            use_f = (fh.k[0] <= bh.k[0]);
        } else {
            use_f = (fh.len > 0);
        }

        if (use_f) {
            int d, u;
            heap_pop(&fh, &d, &u);
            if (d > qws->df[u]) continue;
            if (d >= mu) {
                fh.len = 0;
                continue;
            }
            set_f++;
            if (is_stalled(ub, qws->df, qws->sf, st, u, d)) {
                stalled++;
                continue;
            }
            int s = uf->off[u];
            int e = uf->off[u + 1];
            for (int i = s; i < e; i++) {
                int v = uf->to[i];
                int nd = d + uf->w[i];
                if (qws->sf[v] != st || nd < qws->df[v]) {
                    qws->sf[v] = st;
                    qws->df[v] = nd;
                    qws->pf[v] = u;
                    qws->mf[v] = uf->mid[i];
                    heap_push(&fh, nd, v);
                    if (qws->sb[v] == st) {
                        int cand = nd + qws->db[v];
                        if (cand < mu) {
                            mu = cand;
                            meet = v;
                        }
                    }
                }
            }
        } else {
            int d, u;
            heap_pop(&bh, &d, &u);
            if (d > qws->db[u]) continue;
            if (d >= mu) {
                bh.len = 0;
                continue;
            }
            set_b++;
            if (is_stalled(uf, qws->db, qws->sb, st, u, d)) {
                stalled++;
                continue;
            }
            int s = ub->off[u];
            int e = ub->off[u + 1];
            for (int i = s; i < e; i++) {
                int v = ub->to[i];
                int nd = d + ub->w[i];
                if (qws->sb[v] != st || nd < qws->db[v]) {
                    qws->sb[v] = st;
                    qws->db[v] = nd;
                    qws->pb[v] = u;
                    qws->mb[v] = ub->mid[i];
                    heap_push(&bh, nd, v);
                    if (qws->sf[v] == st) {
                        int cand = nd + qws->df[v];
                        if (cand < mu) {
                            mu = cand;
                            meet = v;
                        }
                    }
                }
            }
        }
    }

    res.dist = mu;
    res.meet = meet;
    res.settled_f = set_f;
    res.settled_b = set_b;
    res.stalled = stalled;
    return res;
}

static void find_edge(const DynGraph *g, int u, int v, int *out_w, int *out_mid) {
    for (int e = g->f_head[u]; e != -1; e = g->f_next[e]) {
        if (g->f_to[e] == v) {
            *out_w = g->f_w[e];
            *out_mid = g->f_mid[e];
            return;
        }
    }
    *out_w = 0;
    *out_mid = -1;
}

static int unpack_path(const DynGraph *g, QueryWS *qws, int src, int dst, int meet,
                       int *out_w) {
    int sp = 0;
    int cur = meet;
    while (cur != src && cur != -1 && sp < 250) {
        int p = qws->pf[cur];
        int m = qws->mf[cur];
        qws->st_u[sp] = p;
        qws->st_v[sp] = cur;
        qws->st_m[sp] = m;
        sp++;
        cur = p;
    }
    cur = meet;
    while (cur != dst && cur != -1 && sp < 250) {
        int p = qws->pb[cur];
        int m = qws->mb[cur];
        qws->st_u[sp] = cur;
        qws->st_v[sp] = p;
        qws->st_m[sp] = m;
        sp++;
        cur = p;
    }

    int hops = 0;
    int total_w = 0;
    while (sp > 0) {
        sp--;
        int u = qws->st_u[sp];
        int v = qws->st_v[sp];
        int m = qws->st_m[sp];
        if (m == -1) {
            int ew = 0;
            int em = -1;
            find_edge(g, u, v, &ew, &em);
            hops++;
            total_w += ew;
        } else {
            int w1 = 0, m1 = -1;
            int w2 = 0, m2 = -1;
            find_edge(g, u, m, &w1, &m1);
            find_edge(g, m, v, &w2, &m2);
            if (sp + 2 <= 256) {
                qws->st_u[sp] = m;
                qws->st_v[sp] = v;
                qws->st_m[sp] = m2;
                sp++;
                qws->st_u[sp] = u;
                qws->st_v[sp] = m;
                qws->st_m[sp] = m1;
                sp++;
            }
        }
    }
    *out_w = total_w;
    return hops;
}

static int plain_dijkstra(const CsrGraph *orig, QueryWS *qws, int src, int dst) {
    if (src == dst) return 0;
    qws->stamp++;
    int st = qws->stamp;
    MinHeap h = { qws->fhk, qws->fhv, 0 };
    qws->sf[src] = st;
    qws->df[src] = 0;
    heap_push(&h, 0, src);

    while (h.len > 0) {
        int d, u;
        heap_pop(&h, &d, &u);
        if (u == dst) return d;
        if (d > qws->df[u]) continue;
        int s = orig->off[u];
        int e = orig->off[u + 1];
        for (int i = s; i < e; i++) {
            int v = orig->to[i];
            int nd = d + orig->w[i];
            if (qws->sf[v] != st || nd < qws->df[v]) {
                qws->sf[v] = st;
                qws->df[v] = nd;
                heap_push(&h, nd, v);
            }
        }
    }
    return INF_DIST;
}

static int parse_scale(int argc, char **argv) {
    if (argc <= 1 || argv[1] == NULL || argv[1][0] == '\0') return 1;
    const char *s = argv[1];
    int a = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        int d = (int)(unsigned char)s[i] - 48;
        if (d < 0 || d > 9 || a > 1000000) return 1;
        a = a * 10 + d;
    }
    return (a > 0 && a <= 1000000) ? a : 1;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    int n_queries = BASE_QUERIES * scale;

    DynGraph *g = (DynGraph *)calloc(1, sizeof(DynGraph));
    WitnessWS *wws = (WitnessWS *)calloc(1, sizeof(WitnessWS));
    QueryWS *qws = (QueryWS *)calloc(1, sizeof(QueryWS));
    if (!g || !wws || !qws) return 1;

    dyn_init(g);
    uint32_t rng = LCG_SEED0;
    build_road_network(g, &rng);
    int orig_edges = g->f_cnt;

    CsrGraph orig_csr;
    build_orig_csr(g, &orig_csr);

    int contracted[N_NODES];
    int contracted_nbrs[N_NODES];
    int level[N_NODES];
    int rank[N_NODES];
    memset(contracted, 0, sizeof(contracted));
    memset(contracted_nbrs, 0, sizeof(contracted_nbrs));
    memset(level, 0, sizeof(level));
    memset(rank, 0, sizeof(rank));

    int pq_k[N_NODES * 8];
    int pq_v[N_NODES * 8];
    MinHeap pq = { pq_k, pq_v, 0 };

    for (int v = 0; v < N_NODES; v++) {
        int dummy = 0;
        int prio = eval_or_contract(g, contracted, contracted_nbrs, level, wws, v, 1, &dummy);
        heap_push(&pq, prio, v);
    }

    int order = 0;
    int total_shortcuts = 0;
    while (order < N_NODES && pq.len > 0) {
        int old_p, v;
        heap_pop(&pq, &old_p, &v);
        if (contracted[v]) continue;
        int dummy = 0;
        int cur_p = eval_or_contract(g, contracted, contracted_nbrs, level, wws, v, 1, &dummy);
        if (pq.len > 0 && cur_p > pq.k[0]) {
            heap_push(&pq, cur_p, v);
            continue;
        }
        int added = 0;
        (void)eval_or_contract(g, contracted, contracted_nbrs, level, wws, v, 0, &added);
        contracted[v] = 1;
        rank[v] = order++;
        total_shortcuts += added;
    }

    CsrGraph uf_csr, ub_csr;
    build_upward_csr(g, rank, 0, &uf_csr);
    build_upward_csr(g, rank, 1, &ub_csr);

    int64_t total_dist = 0;
    int64_t total_settled_f = 0;
    int64_t total_settled_b = 0;
    int64_t total_stalled = 0;
    int64_t total_unpacked_hops = 0;
    int unpacked_ok = 0;
    int unpacked_total = 0;
    int verify_ok = 0;
    Hash64 h = fnv64_init();

    for (int q = 0; q < n_queries; q++) {
        int src = (int)(lcg_next(&rng) % (uint32_t)N_NODES);
        int dst = (int)(lcg_next(&rng) % (uint32_t)N_NODES);
        ChRes r = query_ch(&uf_csr, &ub_csr, qws, src, dst);
        total_dist += r.dist;
        total_settled_f += r.settled_f;
        total_settled_b += r.settled_b;
        total_stalled += r.stalled;

        int hops = 0;
        if (q % UNPACK_STRIDE == 0) {
            unpacked_total++;
            int uw = 0;
            hops = unpack_path(g, qws, src, dst, r.meet, &uw);
            total_unpacked_hops += hops;
            if (uw == r.dist) unpacked_ok++;
        }

        if (q < VERIFY_COUNT) {
            int pd = plain_dijkstra(&orig_csr, qws, src, dst);
            if (pd == r.dist) verify_ok++;
        }

        h = fnv64_step(h, src);
        h = fnv64_step(h, dst);
        h = fnv64_step(h, r.dist);
        h = fnv64_step(h, r.meet);
        h = fnv64_step(h, r.settled_f);
        h = fnv64_step(h, r.settled_b);
        h = fnv64_step(h, hops);
    }

    char hex[17];
    fnv_hex(h, hex);
    printf("graph_contraction_hier_sp scale=%d nodes=%d orig_edges=%d shortcuts=%d up_fwd=%d up_bwd=%d queries=%d\n",
           scale, N_NODES, orig_edges, total_shortcuts, uf_csr.n_edges, ub_csr.n_edges, n_queries);
    printf("stats settled_f=%lld settled_b=%lld stalled=%lld unpacked_hops=%lld unpacked_ok=%d/%d verify_ok=%d/%d\n",
           (long long)total_settled_f, (long long)total_settled_b, (long long)total_stalled,
           (long long)total_unpacked_hops, unpacked_ok, unpacked_total, verify_ok, VERIFY_COUNT);
    printf("result total_dist=%lld fnv64=%s\n", (long long)total_dist, hex);

    free(orig_csr.to);
    free(orig_csr.w);
    free(orig_csr.mid);
    free(uf_csr.to);
    free(uf_csr.w);
    free(uf_csr.mid);
    free(ub_csr.to);
    free(ub_csr.w);
    free(ub_csr.mid);
    free(g);
    free(wws);
    free(qws);
    return 0;
}
