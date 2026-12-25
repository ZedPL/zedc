/*
 * ML HNSW Approximate Nearest Neighbor Search Benchmark (C99 Reference).
 *
 * Hierarchical Navigable Small World (HNSW) multi-layer proximity graph
 * construction (greedy upper-layer descent, efConstruction beam search,
 * RNG heuristic neighbor pruning with pruned-connection backfill) +
 * efSearch top-k ANN queries over 64-D L2-normalized clustered embeddings.
 *
 * Deterministic xorshift64 PRNG and bit-exact IEEE-754 FNV-1a checksums.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    DIM = 64,
    N_CLUSTERS = 16,
    N_NODES = 384,
    N_QUERIES = 96,
    RECALL_Q = 24,
    M_MAX = 12,
    M0_MAX = 24,
    NUM_LVLS = 4,
    HI_LVLS = 3,
    EF_C = 36,
    EF_S = 48,
    TOP_K = 10,
    CAND_CAP = 512,
    MAX_SHRINK = 25
};

static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

typedef struct {
    int ids[CAND_CAP];
    double ds[CAND_CAP];
    int len;
} MinHeap;

typedef struct {
    int ids[EF_S];
    double ds[EF_S];
    int len;
} TopBuf;

typedef struct {
    int entry;
    int max_lvl;
    int stamp;
    int64_t build_evals;
    int64_t query_evals;
    double vecs[N_NODES * DIM];
    double qvecs[N_QUERIES * DIM];
    double centers[N_CLUSTERS * DIM];
    int adj0[N_NODES * M0_MAX];
    int deg0[N_NODES];
    int adj_hi[N_NODES * HI_LVLS * M_MAX];
    int deg_hi[N_NODES * HI_LVLS];
    int node_lvl[N_NODES];
    int vis[N_NODES];
} Hnsw;

typedef struct {
    int64_t total_edges;
    int64_t build_evals;
    int64_t query_evals;
    int64_t recall_hits;
    int64_t recall_total;
    double sum_top1_dist;
    uint64_t id_fnv;
    uint64_t dist_fnv;
} Stats;

static uint64_t xorshift64(uint64_t s) {
    s ^= s << 13;
    s ^= s >> 7;
    s ^= s << 17;
    return s;
}

static uint64_t seed_shard(int sh) {
    uint32_t hi = (uint32_t)(2654435769ULL + (uint64_t)sh * 2654435761ULL);
    uint32_t lo = (uint32_t)(2135587861ULL + (uint64_t)sh * 2246822519ULL);
    uint64_t s = ((uint64_t)hi << 32) | (uint64_t)lo;
    for (int i = 0; i < 4; i++) {
        s = xorshift64(s);
    }
    return s;
}

static double rng_sym(uint64_t *rng) {
    *rng = xorshift64(*rng);
    uint32_t hi = (uint32_t)(*rng >> 32);
    return (double)hi * (1.0 / 2147483648.0) - 1.0;
}

static uint64_t fnv_u32(uint64_t h, uint32_t v) {
    for (int k = 0; k < 4; k++) {
        uint64_t b = (uint64_t)((v >> (k * 8)) & 255U);
        h = (h ^ b) * FNV64_PRIME;
    }
    return h;
}

static uint64_t fnv_i64(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    h = fnv_u32(h, (uint32_t)(u & 0xFFFFFFFFULL));
    h = fnv_u32(h, (uint32_t)(u >> 32));
    return h;
}

static int64_t round_i64(double x) {
    if (x >= 0.0) {
        return (int64_t)(x + 0.5);
    }
    return (int64_t)(x - 0.5);
}

static int is_better(double d1, int id1, double d2, int id2) {
    return (d1 < d2) || (d1 == d2 && id1 < id2);
}

static double sq_l2_ptr(const double *a, const double *b) {
    double acc = 0.0;
    for (int d = 0; d < DIM; d++) {
        double diff = a[d] - b[d];
        acc += diff * diff;
    }
    return acc;
}

static void gen_vectors(double *dst, int count, int use_centers,
                        const double *centers, double spread, uint64_t *rng) {
    for (int i = 0; i < count; i++) {
        int cid = 0;
        if (use_centers) {
            *rng = xorshift64(*rng);
            cid = (int)((*rng >> 32) % (uint64_t)N_CLUSTERS);
        }
        double norm2 = 0.0;
        double *row = dst + i * DIM;
        for (int d = 0; d < DIM; d++) {
            double g = 0.5 * (rng_sym(rng) + rng_sym(rng) + rng_sym(rng));
            double v = use_centers ? (centers[cid * DIM + d] + spread * g) : g;
            row[d] = v;
            norm2 += v * v;
        }
        double norm = sqrt(norm2);
        if (norm > 1.0e-12) {
            for (int d = 0; d < DIM; d++) {
                row[d] = row[d] / norm;
            }
        }
    }
}

static void heap_push(MinHeap *h, int id, double d) {
    if (h->len >= CAND_CAP) {
        return;
    }
    int i = h->len++;
    h->ids[i] = id;
    h->ds[i] = d;
    while (i > 0) {
        int p = (i - 1) / 2;
        if (!is_better(h->ds[i], h->ids[i], h->ds[p], h->ids[p])) {
            break;
        }
        int ti = h->ids[p];
        double td = h->ds[p];
        h->ids[p] = h->ids[i];
        h->ds[p] = h->ds[i];
        h->ids[i] = ti;
        h->ds[i] = td;
        i = p;
    }
}

static void heap_pop(MinHeap *h, int *out_id, double *out_d) {
    *out_id = h->ids[0];
    *out_d = h->ds[0];
    int n = --h->len;
    if (n <= 0) {
        return;
    }
    h->ids[0] = h->ids[n];
    h->ds[0] = h->ds[n];
    int i = 0;
    for (;;) {
        int l = 2 * i + 1;
        int r = l + 1;
        int best = i;
        if (l < n && is_better(h->ds[l], h->ids[l], h->ds[best], h->ids[best])) {
            best = l;
        }
        if (r < n && is_better(h->ds[r], h->ids[r], h->ds[best], h->ids[best])) {
            best = r;
        }
        if (best == i) {
            break;
        }
        int ti = h->ids[i];
        double td = h->ds[i];
        h->ids[i] = h->ids[best];
        h->ds[i] = h->ds[best];
        h->ids[best] = ti;
        h->ds[best] = td;
        i = best;
    }
}

static void top_insert(TopBuf *t, int id, double d, int cap) {
    int pos = t->len;
    while (pos > 0 && is_better(d, id, t->ds[pos - 1], t->ids[pos - 1])) {
        if (pos < cap) {
            t->ids[pos] = t->ids[pos - 1];
            t->ds[pos] = t->ds[pos - 1];
        }
        pos--;
    }
    if (pos < cap) {
        t->ids[pos] = id;
        t->ds[pos] = d;
        if (t->len < cap) {
            t->len++;
        }
    }
}

static int get_deg(const Hnsw *g, int u, int lvl) {
    if (lvl == 0) {
        return g->deg0[u];
    }
    return g->deg_hi[u * HI_LVLS + (lvl - 1)];
}

static int get_nb(const Hnsw *g, int u, int lvl, int j) {
    if (lvl == 0) {
        return g->adj0[u * M0_MAX + j];
    }
    return g->adj_hi[(u * HI_LVLS + (lvl - 1)) * M_MAX + j];
}

static void set_neighbors(Hnsw *g, int u, int lvl, const int *nbs, int n) {
    if (lvl == 0) {
        g->deg0[u] = n;
        for (int j = 0; j < n; j++) {
            g->adj0[u * M0_MAX + j] = nbs[j];
        }
    } else {
        int base = (u * HI_LVLS + (lvl - 1)) * M_MAX;
        g->deg_hi[u * HI_LVLS + (lvl - 1)] = n;
        for (int j = 0; j < n; j++) {
            g->adj_hi[base + j] = nbs[j];
        }
    }
}

static void greedy_descent(Hnsw *g, const double *q, int target_lvl,
                           int *cur_io, double *cur_d_io, int is_query) {
    int cur = *cur_io;
    double cur_d = *cur_d_io;
    for (int lvl = g->max_lvl; lvl > target_lvl; lvl--) {
        int improved = 1;
        while (improved) {
            improved = 0;
            int dg = get_deg(g, cur, lvl);
            int best_nb = cur;
            double best_d = cur_d;
            for (int j = 0; j < dg; j++) {
                int nb = get_nb(g, cur, lvl, j);
                double nd = sq_l2_ptr(q, g->vecs + nb * DIM);
                if (is_query) {
                    g->query_evals++;
                } else {
                    g->build_evals++;
                }
                if (is_better(nd, nb, best_d, best_nb)) {
                    best_d = nd;
                    best_nb = nb;
                    improved = 1;
                }
            }
            cur = best_nb;
            cur_d = best_d;
        }
    }
    *cur_io = cur;
    *cur_d_io = cur_d;
}

static void search_layer(Hnsw *g, const double *q, int ep, double ep_d,
                         int lvl, int ef, int is_query, TopBuf *out_res) {
    g->stamp++;
    int st = g->stamp;
    g->vis[ep] = st;

    MinHeap cand;
    cand.len = 0;
    heap_push(&cand, ep, ep_d);

    out_res->len = 0;
    top_insert(out_res, ep, ep_d, ef);

    while (cand.len > 0) {
        int c_id = 0;
        double c_d = 0.0;
        heap_pop(&cand, &c_id, &c_d);
        if (out_res->len >= ef &&
            !is_better(c_d, c_id, out_res->ds[out_res->len - 1],
                       out_res->ids[out_res->len - 1])) {
            break;
        }
        int dg = get_deg(g, c_id, lvl);
        for (int j = 0; j < dg; j++) {
            int nb = get_nb(g, c_id, lvl, j);
            if (g->vis[nb] == st) {
                continue;
            }
            g->vis[nb] = st;
            double nd = sq_l2_ptr(q, g->vecs + nb * DIM);
            if (is_query) {
                g->query_evals++;
            } else {
                g->build_evals++;
            }
            if (out_res->len < ef ||
                is_better(nd, nb, out_res->ds[out_res->len - 1],
                          out_res->ids[out_res->len - 1])) {
                heap_push(&cand, nb, nd);
                top_insert(out_res, nb, nd, ef);
            }
        }
    }
}

static int select_neighbors_heuristic(Hnsw *g, const int *c_ids, const double *c_ds,
                                      int c_len, int m_lim, int *sel_out) {
    int sel_n = 0;
    int disc[EF_S];
    int disc_n = 0;
    for (int i = 0; i < c_len && sel_n < m_lim; i++) {
        int e = c_ids[i];
        double ed = c_ds[i];
        int good = 1;
        for (int j = 0; j < sel_n; j++) {
            double d_er = sq_l2_ptr(g->vecs + e * DIM, g->vecs + sel_out[j] * DIM);
            g->build_evals++;
            if (d_er < ed) {
                good = 0;
                break;
            }
        }
        if (good) {
            sel_out[sel_n++] = e;
        } else if (disc_n < EF_S) {
            disc[disc_n++] = e;
        }
    }
    for (int i = 0; i < disc_n && sel_n < m_lim; i++) {
        sel_out[sel_n++] = disc[i];
    }
    return sel_n;
}

static void link_and_prune(Hnsw *g, int nb, int u, int lvl, int m_lim) {
    int dg = get_deg(g, nb, lvl);
    if (dg < m_lim) {
        if (lvl == 0) {
            g->adj0[nb * M0_MAX + dg] = u;
            g->deg0[nb] = dg + 1;
        } else {
            g->adj_hi[(nb * HI_LVLS + (lvl - 1)) * M_MAX + dg] = u;
            g->deg_hi[nb * HI_LVLS + (lvl - 1)] = dg + 1;
        }
        return;
    }
    int c_ids[MAX_SHRINK];
    double c_ds[MAX_SHRINK];
    int c_len = 0;
    const double *nb_vec = g->vecs + nb * DIM;
    for (int j = 0; j < dg; j++) {
        int w = get_nb(g, nb, lvl, j);
        double wd = sq_l2_ptr(nb_vec, g->vecs + w * DIM);
        g->build_evals++;
        int pos = c_len++;
        while (pos > 0 && is_better(wd, w, c_ds[pos - 1], c_ids[pos - 1])) {
            c_ids[pos] = c_ids[pos - 1];
            c_ds[pos] = c_ds[pos - 1];
            pos--;
        }
        c_ids[pos] = w;
        c_ds[pos] = wd;
    }
    {
        double ud = sq_l2_ptr(nb_vec, g->vecs + u * DIM);
        g->build_evals++;
        int pos = c_len++;
        while (pos > 0 && is_better(ud, u, c_ds[pos - 1], c_ids[pos - 1])) {
            c_ids[pos] = c_ids[pos - 1];
            c_ds[pos] = c_ds[pos - 1];
            pos--;
        }
        c_ids[pos] = u;
        c_ds[pos] = ud;
    }
    int sel[M0_MAX];
    int sel_n = select_neighbors_heuristic(g, c_ids, c_ds, c_len, m_lim, sel);
    set_neighbors(g, nb, lvl, sel, sel_n);
}

static void insert_node(Hnsw *g, int u, int lvl) {
    g->node_lvl[u] = lvl;
    if (u == 0) {
        g->entry = 0;
        g->max_lvl = lvl;
        return;
    }
    const double *q = g->vecs + u * DIM;
    int cur = g->entry;
    double cur_d = sq_l2_ptr(q, g->vecs + cur * DIM);
    g->build_evals++;

    if (g->max_lvl > lvl) {
        greedy_descent(g, q, lvl, &cur, &cur_d, 0);
    }

    int top_l = (lvl < g->max_lvl) ? lvl : g->max_lvl;
    TopBuf res;
    int sel[M0_MAX];
    for (int l = top_l; l >= 0; l--) {
        search_layer(g, q, cur, cur_d, l, EF_C, 0, &res);
        int m_lim = (l == 0) ? M0_MAX : M_MAX;
        int sel_n = select_neighbors_heuristic(g, res.ids, res.ds, res.len, m_lim, sel);
        set_neighbors(g, u, l, sel, sel_n);
        for (int j = 0; j < sel_n; j++) {
            link_and_prune(g, sel[j], u, l, m_lim);
        }
        cur = res.ids[0];
        cur_d = res.ds[0];
    }

    if (lvl > g->max_lvl) {
        g->entry = u;
        g->max_lvl = lvl;
    }
}

static int exact_recall_hits(const Hnsw *g, const double *q, const TopBuf *approx) {
    TopBuf gt;
    gt.len = 0;
    for (int u = 0; u < N_NODES; u++) {
        double d = sq_l2_ptr(q, g->vecs + u * DIM);
        if (gt.len < TOP_K ||
            is_better(d, u, gt.ds[gt.len - 1], gt.ids[gt.len - 1])) {
            top_insert(&gt, u, d, TOP_K);
        }
    }
    int hits = 0;
    int k_lim = (approx->len < TOP_K) ? approx->len : TOP_K;
    for (int i = 0; i < k_lim; i++) {
        int aid = approx->ids[i];
        for (int j = 0; j < gt.len; j++) {
            if (gt.ids[j] == aid) {
                hits++;
                break;
            }
        }
    }
    return hits;
}

static void run_shard(Hnsw *g, int sh, Stats *st) {
    memset(g, 0, sizeof(*g));
    uint64_t rng = seed_shard(sh);
    gen_vectors(g->centers, N_CLUSTERS, 0, NULL, 1.0, &rng);
    gen_vectors(g->vecs, N_NODES, 1, g->centers, 0.35, &rng);
    gen_vectors(g->qvecs, N_QUERIES, 1, g->centers, 0.40, &rng);

    for (int u = 0; u < N_NODES; u++) {
        int lv = 0;
        while (lv < NUM_LVLS - 1) {
            rng = xorshift64(rng);
            if (((rng >> 32) & 3ULL) == 0ULL) {
                lv++;
            } else {
                break;
            }
        }
        insert_node(g, u, lv);
    }

    int64_t shard_edges = 0;
    for (int u = 0; u < N_NODES; u++) {
        shard_edges += g->deg0[u];
    }
    for (int i = 0; i < N_NODES * HI_LVLS; i++) {
        shard_edges += g->deg_hi[i];
    }
    st->total_edges += shard_edges;
    st->build_evals += g->build_evals;
    st->id_fnv = fnv_i64(st->id_fnv, shard_edges);
    st->id_fnv = fnv_i64(st->id_fnv, g->build_evals);

    TopBuf res;
    for (int qi = 0; qi < N_QUERIES; qi++) {
        const double *q = g->qvecs + qi * DIM;
        int cur = g->entry;
        double cur_d = sq_l2_ptr(q, g->vecs + cur * DIM);
        g->query_evals++;
        if (g->max_lvl > 0) {
            greedy_descent(g, q, 0, &cur, &cur_d, 1);
        }
        search_layer(g, q, cur, cur_d, 0, EF_S, 1, &res);

        st->sum_top1_dist += res.ds[0];
        int k_lim = (res.len < TOP_K) ? res.len : TOP_K;
        for (int k = 0; k < k_lim; k++) {
            st->id_fnv = fnv_i64(st->id_fnv, (int64_t)res.ids[k]);
            st->dist_fnv = fnv_i64(st->dist_fnv, round_i64(res.ds[k] * 1.0e6));
        }
        if (qi < RECALL_Q) {
            st->recall_hits += exact_recall_hits(g, q, &res);
            st->recall_total += TOP_K;
        }
    }
    st->query_evals += g->query_evals;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) {
        return def_val;
    }
    int acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9' || acc > 100000) {
            return def_val;
        }
        acc = acc * 10 + (s[i] - '0');
    }
    return (acc > 0 && acc <= 1000000) ? acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    Hnsw *g = (Hnsw *)malloc(sizeof(Hnsw));
    if (!g) {
        return 1;
    }
    Stats st;
    memset(&st, 0, sizeof(st));
    st.id_fnv = FNV64_OFFSET;
    st.dist_fnv = FNV64_OFFSET;

    for (int sh = 0; sh < scale; sh++) {
        run_shard(g, sh, &st);
    }

    int64_t recall_ppm = (st.recall_hits * 1000000LL) / st.recall_total;
    printf("ml_hnsw_ann_search scale=%d shards=%d nodes=%d queries=%d dim=%d m=%d m0=%d efc=%d efs=%d k=%d\n",
           scale, scale, N_NODES * scale, N_QUERIES * scale, DIM, M_MAX, M0_MAX, EF_C, EF_S, TOP_K);
    printf("graph edges=%lld build_evals=%lld query_evals=%lld\n",
           (long long)st.total_edges, (long long)st.build_evals, (long long)st.query_evals);
    printf("metrics recall_hits=%lld recall_total=%lld recall_ppm=%lld top1_dist_e6=%lld\n",
           (long long)st.recall_hits, (long long)st.recall_total, (long long)recall_ppm,
           (long long)round_i64(st.sum_top1_dist * 1.0e6));
    printf("checksum id_fnv64=%016llx dist_fnv64=%016llx\n",
           (unsigned long long)st.id_fnv, (unsigned long long)st.dist_fnv);

    free(g);
    return 0;
}
