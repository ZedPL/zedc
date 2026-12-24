#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    DIM = 16,
    M_MAX = 8,
    M_MAX0 = 16,
    MAX_LVL = 4,
    NUM_LVLS = 5,
    STRIDE = 16,
    EF_C = 32,
    EF_S = 32,
    TOP_K = 8,
    NUM_CLUSTERS = 8,
    CAND_CAP = 512
};

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Fnv64;

typedef struct {
    int id;
    double dist;
} Pair;

typedef struct {
    int n_nodes;
    int entry;
    int max_lvl;
    int stamp;
    int64_t visited_total;
    double *vecs;
    int *adj;
    int *deg;
    int *node_lvl;
    int *vis;
} Hnsw;

static uint32_t xorshift32(uint32_t s) {
    s ^= s << 13;
    s ^= s >> 17;
    s ^= s << 5;
    return s;
}

static Fnv64 fnv_init(void) {
    Fnv64 h = {3421674724u, 2216829733u};
    return h;
}

static Fnv64 fnv_u32(Fnv64 h, uint32_t v) {
    for (int k = 0; k < 4; k++) {
        uint64_t xlo = (uint64_t)(h.lo ^ ((v >> (k * 8)) & 255u));
        uint64_t plo = xlo * 435u;
        uint64_t nhi = (uint64_t)h.hi * 435u + (xlo & 16777215u) * 256u + (plo >> 32);
        h.hi = (uint32_t)(nhi & 4294967295u);
        h.lo = (uint32_t)(plo & 4294967295u);
    }
    return h;
}

static Fnv64 fnv_i64(Fnv64 h, int64_t v) {
    uint64_t u = (uint64_t)v;
    h = fnv_u32(h, (uint32_t)(u & 4294967295u));
    return fnv_u32(h, (uint32_t)(u >> 32));
}

static Fnv64 fnv_f64(Fnv64 h, double x) {
    uint32_t whi = 0u;
    uint32_t wlo = 0u;
    if (x != 0.0) {
        double m = x < 0.0 ? 0.0 - x : x;
        int e = 1023;
        while ((m >= 2.0 && e < 2046) || (m > 0.0 && m < 1.0 && e > 0)) {
            if (m >= 2.0) {
                m = m * 0.5;
                e = e + 1;
            } else {
                m = m * 2.0;
                e = e - 1;
            }
        }
        double t = (e > 0 ? (m - 1.0) : (m * 0.5)) * 1048576.0;
        uint32_t mhi = ((uint32_t)(int64_t)t) & 1048575u;
        uint32_t sb = x < 0.0 ? 2147483648u : 0u;
        whi = sb + (uint32_t)e * 1048576u + mhi;
        wlo = (uint32_t)((int64_t)((t - (double)mhi) * 4294967296.0) & 4294967295u);
    }
    return fnv_u32(fnv_u32(h, wlo), whi);
}

static int pair_better(double d1, int id1, double d2, int id2) {
    return d1 < d2 || (d1 == d2 && id1 < id2);
}

static double dist2_vecs(const double *a, int off_a, const double *b, int off_b) {
    double s = 0.0;
    for (int d = 0; d < DIM; d++) {
        double diff = a[off_a + d] - b[off_b + d];
        s = s + diff * diff;
    }
    return s;
}

static uint32_t gen_unit_vec(double *dst, int off, const double *center, double noise, uint32_t rng) {
    double norm2 = 0.0;
    for (int d = 0; d < DIM; d++) {
        rng = xorshift32(rng);
        double u = (double)(rng & 65535u) * (1.0 / 32768.0) - 1.0;
        double v = center ? (center[d] + noise * u) : u;
        dst[off + d] = v;
        norm2 = norm2 + v * v;
    }
    double inv = 1.0 / sqrt(norm2 + 1.0e-12);
    for (int d = 0; d < DIM; d++) {
        dst[off + d] = dst[off + d] * inv;
    }
    return rng;
}

static uint32_t gen_dataset(double *vecs, int n_nodes, double *qvecs, int n_queries) {
    double centers[NUM_CLUSTERS * DIM];
    uint32_t rng = 2463534242u;
    for (int c = 0; c < NUM_CLUSTERS; c++) {
        rng = gen_unit_vec(centers, c * DIM, NULL, 1.0, rng);
    }
    for (int i = 0; i < n_nodes; i++) {
        int c = i % NUM_CLUSTERS;
        rng = gen_unit_vec(vecs, i * DIM, centers + c * DIM, 0.35, rng);
    }
    for (int q = 0; q < n_queries; q++) {
        int c = q % NUM_CLUSTERS;
        rng = gen_unit_vec(qvecs, q * DIM, centers + c * DIM, 0.40, rng);
    }
    return rng;
}

static int greedy_descend(Hnsw *g, const double *qvecs, int q_off, int cur, int top_lvl, int stop_lvl) {
    double cur_d = dist2_vecs(qvecs, q_off, g->vecs, cur * DIM);
    g->visited_total += 1;
    for (int lvl = top_lvl; lvl > stop_lvl; lvl--) {
        int improved = 1;
        while (improved) {
            improved = 0;
            int slot = cur * NUM_LVLS + lvl;
            int deg = g->deg[slot];
            int base = slot * STRIDE;
            for (int i = 0; i < deg; i++) {
                int nb = g->adj[base + i];
                double nd = dist2_vecs(qvecs, q_off, g->vecs, nb * DIM);
                g->visited_total += 1;
                if (pair_better(nd, nb, cur_d, cur)) {
                    cur = nb;
                    cur_d = nd;
                    improved = 1;
                }
            }
        }
    }
    return cur;
}

static void heap_push(int *ids, double *ds, int *len, int id, double d) {
    int i = *len;
    if (i >= CAND_CAP) {
        return;
    }
    *len = i + 1;
    while (i > 0) {
        int p = (i - 1) >> 1;
        if (pair_better(d, id, ds[p], ids[p])) {
            ids[i] = ids[p];
            ds[i] = ds[p];
            i = p;
        } else {
            break;
        }
    }
    ids[i] = id;
    ds[i] = d;
}

static Pair heap_pop(int *ids, double *ds, int *len) {
    Pair top = {ids[0], ds[0]};
    int n = *len - 1;
    *len = n;
    if (n > 0) {
        int lid = ids[n];
        double ld = ds[n];
        int i = 0;
        for (;;) {
            int l = (i << 1) + 1;
            if (l >= n) {
                break;
            }
            int r = l + 1;
            int best = (r < n && pair_better(ds[r], ids[r], ds[l], ids[l])) ? r : l;
            if (pair_better(ds[best], ids[best], ld, lid)) {
                ids[i] = ids[best];
                ds[i] = ds[best];
                i = best;
            } else {
                break;
            }
        }
        ids[i] = lid;
        ds[i] = ld;
    }
    return top;
}

static int sorted_insert(int *ids, double *ds, int len, int cap, int id, double d) {
    int pos = len;
    while (pos > 0 && pair_better(d, id, ds[pos - 1], ids[pos - 1])) {
        if (pos < cap) {
            ids[pos] = ids[pos - 1];
            ds[pos] = ds[pos - 1];
        }
        pos--;
    }
    if (pos < cap) {
        ids[pos] = id;
        ds[pos] = d;
        if (len < cap) {
            len++;
        }
    }
    return len;
}

static int search_layer(
    Hnsw *g,
    const double *qvecs,
    int q_off,
    int entry,
    int ef,
    int lvl,
    int *w_ids,
    double *w_ds
) {
    int c_ids[CAND_CAP];
    double c_ds[CAND_CAP];
    int c_len = 0;
    int w_len = 0;

    g->stamp += 1;
    int st = g->stamp;
    g->vis[entry] = st;
    double d0 = dist2_vecs(qvecs, q_off, g->vecs, entry * DIM);
    g->visited_total += 1;
    heap_push(c_ids, c_ds, &c_len, entry, d0);
    w_len = sorted_insert(w_ids, w_ds, w_len, ef, entry, d0);

    while (c_len > 0) {
        Pair cur = heap_pop(c_ids, c_ds, &c_len);
        if (w_len >= ef && pair_better(w_ds[w_len - 1], w_ids[w_len - 1], cur.dist, cur.id)) {
            break;
        }
        int slot = cur.id * NUM_LVLS + lvl;
        int deg = g->deg[slot];
        int base = slot * STRIDE;
        for (int i = 0; i < deg; i++) {
            int nb = g->adj[base + i];
            if (g->vis[nb] == st) {
                continue;
            }
            g->vis[nb] = st;
            double nd = dist2_vecs(qvecs, q_off, g->vecs, nb * DIM);
            g->visited_total += 1;
            if (w_len < ef || pair_better(nd, nb, w_ds[w_len - 1], w_ids[w_len - 1])) {
                heap_push(c_ids, c_ds, &c_len, nb, nd);
                w_len = sorted_insert(w_ids, w_ds, w_len, ef, nb, nd);
            }
        }
    }
    return w_len;
}

static int select_neighbors(
    const double *vecs,
    const int *cand_ids,
    const double *cand_ds,
    int cand_len,
    int m_cap,
    int *out_ids
) {
    int disc_ids[EF_C + 2];
    int sel_len = 0;
    int disc_len = 0;
    for (int i = 0; i < cand_len && sel_len < m_cap; i++) {
        int cid = cand_ids[i];
        double cd = cand_ds[i];
        int good = 1;
        for (int j = 0; j < sel_len; j++) {
            double d_cr = dist2_vecs(vecs, cid * DIM, vecs, out_ids[j] * DIM);
            if (d_cr < cd) {
                good = 0;
                break;
            }
        }
        if (good) {
            out_ids[sel_len++] = cid;
        } else if (disc_len < EF_C + 2) {
            disc_ids[disc_len++] = cid;
        }
    }
    for (int i = 0; i < disc_len && sel_len < m_cap; i++) {
        out_ids[sel_len++] = disc_ids[i];
    }
    return sel_len;
}

static void insert_node(Hnsw *g, int u, int lvl) {
    g->node_lvl[u] = lvl;
    if (u == 0) {
        g->entry = 0;
        g->max_lvl = lvl;
        return;
    }
    int cur = g->entry;
    if (g->max_lvl > lvl) {
        cur = greedy_descend(g, g->vecs, u * DIM, cur, g->max_lvl, lvl);
    }
    int top = lvl < g->max_lvl ? lvl : g->max_lvl;
    int w_ids[EF_C];
    double w_ds[EF_C];
    int sel[M_MAX0];
    int tmp_ids[M_MAX0 + 1];
    double tmp_ds[M_MAX0 + 1];
    int pruned[M_MAX0];

    for (int l = top; l >= 0; l--) {
        int m_cap = (l == 0) ? M_MAX0 : M_MAX;
        int w_len = search_layer(g, g->vecs, u * DIM, cur, EF_C, l, w_ids, w_ds);
        int sel_len = select_neighbors(g->vecs, w_ids, w_ds, w_len, m_cap, sel);
        int u_slot = u * NUM_LVLS + l;
        int u_base = u_slot * STRIDE;
        g->deg[u_slot] = sel_len;
        for (int i = 0; i < sel_len; i++) {
            g->adj[u_base + i] = sel[i];
        }
        for (int i = 0; i < sel_len; i++) {
            int v = sel[i];
            int v_slot = v * NUM_LVLS + l;
            int v_base = v_slot * STRIDE;
            int vd = g->deg[v_slot];
            if (vd < m_cap) {
                g->adj[v_base + vd] = u;
                g->deg[v_slot] = vd + 1;
            } else {
                int t_len = 0;
                for (int j = 0; j < vd; j++) {
                    int nb = g->adj[v_base + j];
                    double nd = dist2_vecs(g->vecs, v * DIM, g->vecs, nb * DIM);
                    t_len = sorted_insert(tmp_ids, tmp_ds, t_len, m_cap + 1, nb, nd);
                }
                double ud = dist2_vecs(g->vecs, v * DIM, g->vecs, u * DIM);
                t_len = sorted_insert(tmp_ids, tmp_ds, t_len, m_cap + 1, u, ud);
                int p_len = select_neighbors(g->vecs, tmp_ids, tmp_ds, t_len, m_cap, pruned);
                g->deg[v_slot] = p_len;
                for (int j = 0; j < p_len; j++) {
                    g->adj[v_base + j] = pruned[j];
                }
            }
        }
        if (w_len > 0) {
            cur = w_ids[0];
        }
    }
    if (lvl > g->max_lvl) {
        g->entry = u;
        g->max_lvl = lvl;
    }
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i]; i++) {
        if (s[i] < '0' || s[i] > '9') {
            return def_val;
        }
        acc = acc * 10 + (s[i] - '0');
        if (acc > 1000000) {
            return def_val;
        }
    }
    return acc > 0 ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int n_nodes = 128 * scale;
    int n_queries = 32 * scale;

    Hnsw g;
    memset(&g, 0, sizeof(g));
    g.n_nodes = n_nodes;
    g.vecs = (double *)calloc((size_t)(n_nodes * DIM), sizeof(double));
    double *qvecs = (double *)calloc((size_t)(n_queries * DIM), sizeof(double));
    g.adj = (int *)calloc((size_t)(n_nodes * NUM_LVLS * STRIDE), sizeof(int));
    g.deg = (int *)calloc((size_t)(n_nodes * NUM_LVLS), sizeof(int));
    g.node_lvl = (int *)calloc((size_t)n_nodes, sizeof(int));
    g.vis = (int *)calloc((size_t)n_nodes, sizeof(int));

    uint32_t rng = gen_dataset(g.vecs, n_nodes, qvecs, n_queries);

    for (int u = 0; u < n_nodes; u++) {
        int lvl = 0;
        while (lvl < MAX_LVL) {
            rng = xorshift32(rng);
            if ((rng & 3u) == 0u) {
                lvl++;
            } else {
                break;
            }
        }
        insert_node(&g, u, lvl);
    }

    int64_t build_visited = g.visited_total;
    int64_t total_edges = 0;
    for (int i = 0; i < n_nodes * NUM_LVLS; i++) {
        total_edges += g.deg[i];
    }

    g.visited_total = 0;
    int64_t recall_hits = 0;
    Fnv64 r_chk = fnv_i64(fnv_i64(fnv_init(), total_edges), build_visited);
    Fnv64 d_chk = fnv_init();

    int w_ids[EF_S];
    double w_ds[EF_S];
    int gt_ids[TOP_K];
    double gt_ds[TOP_K];

    for (int q = 0; q < n_queries; q++) {
        int q_off = q * DIM;
        int ep = g.entry;
        if (g.max_lvl > 0) {
            ep = greedy_descend(&g, qvecs, q_off, ep, g.max_lvl, 0);
        }
        int w_len = search_layer(&g, qvecs, q_off, ep, EF_S, 0, w_ids, w_ds);
        int k_got = w_len < TOP_K ? w_len : TOP_K;

        int gt_len = 0;
        for (int i = 0; i < n_nodes; i++) {
            double d = dist2_vecs(qvecs, q_off, g.vecs, i * DIM);
            gt_len = sorted_insert(gt_ids, gt_ds, gt_len, TOP_K, i, d);
        }

        int q_hits = 0;
        for (int i = 0; i < k_got; i++) {
            int id = w_ids[i];
            r_chk = fnv_u32(r_chk, (uint32_t)id);
            for (int j = 0; j < gt_len; j++) {
                if (gt_ids[j] == id) {
                    q_hits++;
                    break;
                }
            }
        }
        recall_hits += q_hits;
        r_chk = fnv_u32(r_chk, (uint32_t)q_hits);
        if (k_got > 0) {
            d_chk = fnv_f64(d_chk, w_ds[0]);
        }
    }

    int64_t query_visited = g.visited_total;
    int64_t recall_total = (int64_t)n_queries * TOP_K;
    int64_t recall_ppm = (recall_hits * 1000000) / recall_total;
    r_chk = fnv_i64(fnv_i64(r_chk, query_visited), recall_hits);

    printf(
        "bench=hnsw_vec_search scale=%d nodes=%d queries=%d dim=%d m=%d m0=%d efc=%d efs=%d k=%d\n",
        scale, n_nodes, n_queries, DIM, M_MAX, M_MAX0, EF_C, EF_S, TOP_K
    );
    printf(
        "graph max_level=%d total_edges=%lld build_visited=%lld\n",
        g.max_lvl, (long long)total_edges, (long long)build_visited
    );
    printf(
        "query visited=%lld recall_hits=%lld recall_total=%lld recall_ppm=%lld\n",
        (long long)query_visited, (long long)recall_hits, (long long)recall_total, (long long)recall_ppm
    );
    printf(
        "checksum recall_fnv64=%08x%08x dist_fnv64=%08x%08x\n",
        r_chk.hi, r_chk.lo, d_chk.hi, d_chk.lo
    );

    free(g.vecs);
    free(qvecs);
    free(g.adj);
    free(g.deg);
    free(g.node_lvl);
    free(g.vis);
    return 0;
}
