/* High-Dimensional k-means++ Clustering + HNSW ANN Graph Construction & Recall Query (C99).
 *
 * Workload: Deterministic 64-D clustered Gaussian-mixture corpus (N=1024, Q=128):
 *           (1) k-means++ D^2-weighted seeding (K=32) + 16-iteration Lloyd refinement with
 *               empty-cluster deterministic reseeding and inertia/change tracking;
 *           (2) Hierarchical Navigable Small World (HNSW, Malkov & Yashunin 2018) graph
 *               construction (4 layers, M=10, M0=20, efConstruction=28) with geometric
 *               level assignment, greedy upper-layer descent, beam search, Algorithm-4
 *               diversity-heuristic neighbor selection (keepPrunedConnections), and
 *               bidirectional reverse-edge pruning over flat arenas;
 *           (3) HNSW top-10 ANN query (efSearch=28) verified against exact brute-force
 *               top-10 ground truth for Recall@1, Recall@10, and FNV-1a 64-bit checksums.
 * Parity:   Strict IEEE-754 bit-exact f64 parity with Pure-Zed.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    DIM = 64,
    N_PTS = 1024,
    N_QUERIES = 128,
    K_TRUE = 16,
    K_CLUST = 32,
    KMEANS_ITERS = 16,
    MAX_LAYERS = 4,
    M_MAX = 10,
    M_MAX0 = 20,
    EF_CONSTRUCT = 28,
    EF_SEARCH = 28,
    EF_CAP = 64,
    TOP_K = 10,
    LCG_MASK = 2147483647,
    LVL_THRESH = 536870912 /* 2^29 = 0.25 * 2^31 -> P(level >= l) = (1/4)^l */
};

static const double INV_2P31 = 1.0 / 2147483648.0; /* exact 2^-31 */
static const double HUGE_D2 = 1.0e30;

typedef struct {
    int64_t seed;
    int64_t *assign;
    int64_t *counts;
    double *cents;
    double *sums;
    double *min_d2;
    double inertia;
    int64_t total_changes;
    int64_t empty_reseeds;
} KMeansState;

typedef struct {
    int64_t *node_lvl;
    int64_t *deg0;
    int64_t *adj0;
    int64_t *deg_hi;
    int64_t *adj_hi;
    int64_t *visited;
    int64_t *res_id;
    double *res_d;
    int64_t *res_exp;
    int64_t *sel_id;
    int64_t *disc_id;
    int64_t *tmp_id;
    double *tmp_d;
    int64_t stamp;
    int64_t ep;
    int64_t max_lvl;
    int64_t build_dists;
    int64_t query_dists;
    int64_t total_edges;
} HnswGraph;

static int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) & (int64_t)LCG_MASK;
}

static double lcg_u01(int64_t s) {
    return (double)s * INV_2P31;
}

static int64_t round_i64(double x) {
    return x >= 0.0 ? (int64_t)(x + 0.5) : (int64_t)(x - 0.5);
}

static uint64_t fnv64_i64(uint64_t h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h ^= (uv >> (k * 8)) & 0xffULL;
        h *= 1099511628211ULL;
    }
    return h;
}

static int is_better(double da, int64_t ia, double db, int64_t ib) {
    return (da < db) || (da == db && ia < ib);
}

static double dist2_vecs(const double *a, int64_t a_off, const double *b, int64_t b_off) {
    double acc = 0.0;
    for (int64_t d = 0; d < DIM; d++) {
        double diff = a[a_off + d] - b[b_off + d];
        acc = acc + diff * diff;
    }
    return acc;
}

static int64_t gen_corpus(double *pts, double *queries, int64_t seed) {
    double true_c[K_TRUE * DIM];
    int64_t s = seed;
    for (int64_t k = 0; k < K_TRUE * DIM; k++) {
        s = lcg_next(s);
        true_c[k] = (lcg_u01(s) - 0.5) * 4.0;
    }
    for (int64_t i = 0; i < N_PTS; i++) {
        int64_t c = i % K_TRUE;
        int64_t p_off = i * DIM;
        int64_t c_off = c * DIM;
        for (int64_t d = 0; d < DIM; d++) {
            double noise = 0.0;
            for (int64_t r = 0; r < 4; r++) {
                s = lcg_next(s);
                noise = noise + lcg_u01(s);
            }
            pts[p_off + d] = true_c[c_off + d] + (noise - 2.0) * 0.85;
        }
    }
    for (int64_t q = 0; q < N_QUERIES; q++) {
        s = lcg_next(s);
        int64_t c = s % K_TRUE;
        int64_t q_off = q * DIM;
        int64_t c_off = c * DIM;
        for (int64_t d = 0; d < DIM; d++) {
            double noise = 0.0;
            for (int64_t r = 0; r < 4; r++) {
                s = lcg_next(s);
                noise = noise + lcg_u01(s);
            }
            queries[q_off + d] = true_c[c_off + d] + (noise - 2.0) * 1.05;
        }
    }
    return s;
}

static void kmeans_pp_seed(const double *pts, KMeansState *km) {
    int64_t s = lcg_next(km->seed);
    int64_t first = s % N_PTS;
    for (int64_t d = 0; d < DIM; d++) {
        km->cents[d] = pts[first * DIM + d];
    }
    for (int64_t i = 0; i < N_PTS; i++) {
        km->min_d2[i] = HUGE_D2;
    }
    for (int64_t c = 1; c < K_CLUST; c++) {
        int64_t prev_off = (c - 1) * DIM;
        double total_d2 = 0.0;
        for (int64_t i = 0; i < N_PTS; i++) {
            double d2 = dist2_vecs(pts, i * DIM, km->cents, prev_off);
            if (d2 < km->min_d2[i]) {
                km->min_d2[i] = d2;
            }
            total_d2 = total_d2 + km->min_d2[i];
        }
        s = lcg_next(s);
        double target = lcg_u01(s) * total_d2;
        double acc = 0.0;
        int64_t chosen = N_PTS - 1;
        for (int64_t i = 0; i < N_PTS; i++) {
            acc = acc + km->min_d2[i];
            if (acc >= target) {
                chosen = i;
                break;
            }
        }
        for (int64_t d = 0; d < DIM; d++) {
            km->cents[c * DIM + d] = pts[chosen * DIM + d];
        }
    }
    km->seed = s;
}

static void kmeans_lloyd(const double *pts, KMeansState *km) {
    for (int64_t i = 0; i < N_PTS; i++) {
        km->assign[i] = -1;
    }
    km->total_changes = 0;
    km->empty_reseeds = 0;
    km->inertia = 0.0;

    for (int64_t it = 0; it < KMEANS_ITERS; it++) {
        for (int64_t c = 0; c < K_CLUST; c++) {
            km->counts[c] = 0;
        }
        for (int64_t k = 0; k < K_CLUST * DIM; k++) {
            km->sums[k] = 0.0;
        }
        double inertia = 0.0;
        int64_t changes = 0;
        int64_t farthest_idx = 0;
        double farthest_d2 = -1.0;

        for (int64_t i = 0; i < N_PTS; i++) {
            int64_t p_off = i * DIM;
            int64_t best_c = 0;
            double best_d = dist2_vecs(pts, p_off, km->cents, 0);
            for (int64_t c = 1; c < K_CLUST; c++) {
                double d2 = dist2_vecs(pts, p_off, km->cents, c * DIM);
                if (d2 < best_d) {
                    best_d = d2;
                    best_c = c;
                }
            }
            if (km->assign[i] != best_c) {
                changes++;
                km->assign[i] = best_c;
            }
            inertia = inertia + best_d;
            if (best_d > farthest_d2) {
                farthest_d2 = best_d;
                farthest_idx = i;
            }
            km->counts[best_c]++;
            int64_t s_off = best_c * DIM;
            for (int64_t d = 0; d < DIM; d++) {
                km->sums[s_off + d] = km->sums[s_off + d] + pts[p_off + d];
            }
        }
        km->total_changes += changes;
        km->inertia = inertia;

        for (int64_t c = 0; c < K_CLUST; c++) {
            int64_t cnt = km->counts[c];
            int64_t c_off = c * DIM;
            if (cnt > 0) {
                double inv = 1.0 / (double)cnt;
                for (int64_t d = 0; d < DIM; d++) {
                    km->cents[c_off + d] = km->sums[c_off + d] * inv;
                }
            } else {
                km->empty_reseeds++;
                int64_t f_off = farthest_idx * DIM;
                for (int64_t d = 0; d < DIM; d++) {
                    km->cents[c_off + d] = pts[f_off + d];
                }
            }
        }
    }
}

static int64_t hnsw_deg(const HnswGraph *g, int64_t u, int64_t layer) {
    if (layer == 0) {
        return g->deg0[u];
    }
    return g->deg_hi[u * (MAX_LAYERS - 1) + (layer - 1)];
}

static int64_t hnsw_nb(const HnswGraph *g, int64_t u, int64_t layer, int64_t idx) {
    if (layer == 0) {
        return g->adj0[u * M_MAX0 + idx];
    }
    int64_t slot = (u * (MAX_LAYERS - 1) + (layer - 1)) * M_MAX + idx;
    return g->adj_hi[slot];
}

static void hnsw_set_deg(HnswGraph *g, int64_t u, int64_t layer, int64_t deg) {
    if (layer == 0) {
        g->deg0[u] = deg;
    } else {
        g->deg_hi[u * (MAX_LAYERS - 1) + (layer - 1)] = deg;
    }
}

static void hnsw_set_nb(HnswGraph *g, int64_t u, int64_t layer, int64_t idx, int64_t nb) {
    if (layer == 0) {
        g->adj0[u * M_MAX0 + idx] = nb;
    } else {
        int64_t slot = (u * (MAX_LAYERS - 1) + (layer - 1)) * M_MAX + idx;
        g->adj_hi[slot] = nb;
    }
}

static int64_t hnsw_greedy_layer(
    const double *pts,
    const double *qvec,
    int64_t q_off,
    HnswGraph *g,
    int64_t ep,
    int64_t layer,
    int is_query
) {
    int64_t cur = ep;
    double cur_d = dist2_vecs(qvec, q_off, pts, cur * DIM);
    if (is_query) {
        g->query_dists++;
    } else {
        g->build_dists++;
    }
    for (;;) {
        int64_t deg = hnsw_deg(g, cur, layer);
        int64_t best = cur;
        double best_d = cur_d;
        for (int64_t j = 0; j < deg; j++) {
            int64_t nb = hnsw_nb(g, cur, layer, j);
            double d = dist2_vecs(qvec, q_off, pts, nb * DIM);
            if (is_query) {
                g->query_dists++;
            } else {
                g->build_dists++;
            }
            if (is_better(d, nb, best_d, best)) {
                best_d = d;
                best = nb;
            }
        }
        if (best == cur) {
            return cur;
        }
        cur = best;
        cur_d = best_d;
    }
}

static int64_t hnsw_insert_sorted(
    int64_t *ids,
    double *ds,
    int64_t *exps,
    int64_t len,
    int64_t cap,
    int64_t id,
    double d
) {
    if (len == cap && !is_better(d, id, ds[len - 1], ids[len - 1])) {
        return len;
    }
    int64_t pos = len;
    while (pos > 0 && is_better(d, id, ds[pos - 1], ids[pos - 1])) {
        pos--;
    }
    int64_t nlen = len < cap ? len + 1 : cap;
    for (int64_t k = nlen - 1; k > pos; k--) {
        ids[k] = ids[k - 1];
        ds[k] = ds[k - 1];
        if (exps != NULL) {
            exps[k] = exps[k - 1];
        }
    }
    ids[pos] = id;
    ds[pos] = d;
    if (exps != NULL) {
        exps[pos] = 0;
    }
    return nlen;
}

static int64_t hnsw_search_layer(
    const double *pts,
    const double *qvec,
    int64_t q_off,
    HnswGraph *g,
    int64_t ep,
    int64_t ef,
    int64_t layer,
    int is_query
) {
    g->stamp++;
    int64_t st = g->stamp;
    g->visited[ep] = st;
    double ep_d = dist2_vecs(qvec, q_off, pts, ep * DIM);
    if (is_query) {
        g->query_dists++;
    } else {
        g->build_dists++;
    }
    g->res_id[0] = ep;
    g->res_d[0] = ep_d;
    g->res_exp[0] = 0;
    int64_t res_len = 1;

    for (;;) {
        int64_t best_idx = -1;
        for (int64_t k = 0; k < res_len; k++) {
            if (g->res_exp[k] == 0) {
                best_idx = k;
                break;
            }
        }
        if (best_idx < 0) {
            return res_len;
        }
        g->res_exp[best_idx] = 1;
        int64_t cur = g->res_id[best_idx];
        int64_t deg = hnsw_deg(g, cur, layer);
        for (int64_t j = 0; j < deg; j++) {
            int64_t nb = hnsw_nb(g, cur, layer, j);
            if (g->visited[nb] == st) {
                continue;
            }
            g->visited[nb] = st;
            double d = dist2_vecs(qvec, q_off, pts, nb * DIM);
            if (is_query) {
                g->query_dists++;
            } else {
                g->build_dists++;
            }
            res_len = hnsw_insert_sorted(g->res_id, g->res_d, g->res_exp, res_len, ef, nb, d);
        }
    }
}

static int64_t hnsw_select_heuristic(
    const double *pts,
    HnswGraph *g,
    const int64_t *cand_id,
    const double *cand_d,
    int64_t cand_len,
    int64_t m_lim
) {
    int64_t sel_len = 0;
    int64_t disc_len = 0;
    for (int64_t i = 0; i < cand_len; i++) {
        if (sel_len >= m_lim) {
            break;
        }
        int64_t cid = cand_id[i];
        double cd = cand_d[i];
        int good = 1;
        for (int64_t j = 0; j < sel_len; j++) {
            double d_nb = dist2_vecs(pts, cid * DIM, pts, g->sel_id[j] * DIM);
            g->build_dists++;
            if (d_nb < cd) {
                good = 0;
                break;
            }
        }
        if (good) {
            g->sel_id[sel_len++] = cid;
        } else {
            g->disc_id[disc_len++] = cid;
        }
    }
    for (int64_t i = 0; i < disc_len && sel_len < m_lim; i++) {
        g->sel_id[sel_len++] = g->disc_id[i];
    }
    return sel_len;
}

static void hnsw_link_reverse(
    const double *pts,
    HnswGraph *g,
    int64_t u,
    int64_t nb,
    int64_t layer,
    int64_t m_lim
) {
    int64_t deg = hnsw_deg(g, nb, layer);
    for (int64_t j = 0; j < deg; j++) {
        if (hnsw_nb(g, nb, layer, j) == u) {
            return;
        }
    }
    if (deg < m_lim) {
        hnsw_set_nb(g, nb, layer, deg, u);
        hnsw_set_deg(g, nb, layer, deg + 1);
        g->total_edges++;
        return;
    }
    int64_t tlen = 0;
    for (int64_t j = 0; j < deg; j++) {
        int64_t w = hnsw_nb(g, nb, layer, j);
        double dw = dist2_vecs(pts, nb * DIM, pts, w * DIM);
        g->build_dists++;
        tlen = hnsw_insert_sorted(g->tmp_id, g->tmp_d, NULL, tlen, m_lim + 1, w, dw);
    }
    double du = dist2_vecs(pts, nb * DIM, pts, u * DIM);
    g->build_dists++;
    tlen = hnsw_insert_sorted(g->tmp_id, g->tmp_d, NULL, tlen, m_lim + 1, u, du);
    int64_t nsel = hnsw_select_heuristic(pts, g, g->tmp_id, g->tmp_d, tlen, m_lim);
    for (int64_t j = 0; j < nsel; j++) {
        hnsw_set_nb(g, nb, layer, j, g->sel_id[j]);
    }
    hnsw_set_deg(g, nb, layer, nsel);
    g->total_edges += (nsel - deg);
}

static int64_t hnsw_build(const double *pts, HnswGraph *g, int64_t seed) {
    int64_t s = seed;
    g->stamp = 0;
    g->ep = 0;
    g->max_lvl = 0;
    g->build_dists = 0;
    g->query_dists = 0;
    g->total_edges = 0;
    for (int64_t i = 0; i < N_PTS; i++) {
        g->deg0[i] = 0;
        g->visited[i] = 0;
        for (int64_t l = 0; l < MAX_LAYERS - 1; l++) {
            g->deg_hi[i * (MAX_LAYERS - 1) + l] = 0;
        }
    }

    for (int64_t u = 0; u < N_PTS; u++) {
        int64_t lvl = 0;
        while (lvl + 1 < MAX_LAYERS) {
            s = lcg_next(s);
            if (s < LVL_THRESH) {
                lvl++;
            } else {
                break;
            }
        }
        g->node_lvl[u] = lvl;
        if (u == 0) {
            g->ep = 0;
            g->max_lvl = lvl;
            continue;
        }
        int64_t cur_ep = g->ep;
        int64_t l = g->max_lvl;
        while (l > lvl) {
            cur_ep = hnsw_greedy_layer(pts, pts, u * DIM, g, cur_ep, l, 0);
            l--;
        }
        int64_t top_l = lvl < g->max_lvl ? lvl : g->max_lvl;
        for (int64_t cl = top_l; cl >= 0; cl--) {
            int64_t m_lim = cl == 0 ? M_MAX0 : M_MAX;
            int64_t rlen = hnsw_search_layer(pts, pts, u * DIM, g, cur_ep, EF_CONSTRUCT, cl, 0);
            int64_t nsel = hnsw_select_heuristic(pts, g, g->res_id, g->res_d, rlen, m_lim);
            int64_t chosen[M_MAX0];
            for (int64_t j = 0; j < nsel; j++) {
                chosen[j] = g->sel_id[j];
                hnsw_set_nb(g, u, cl, j, chosen[j]);
            }
            hnsw_set_deg(g, u, cl, nsel);
            g->total_edges += nsel;
            for (int64_t j = 0; j < nsel; j++) {
                hnsw_link_reverse(pts, g, u, chosen[j], cl, m_lim);
            }
            cur_ep = g->res_id[0];
        }
        if (lvl > g->max_lvl) {
            g->max_lvl = lvl;
            g->ep = u;
        }
    }
    return s;
}

static int64_t parse_pos_int(const char *s, int64_t defv) {
    if (s == NULL || s[0] == '\0') {
        return defv;
    }
    int64_t v = 0;
    for (int64_t i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9') {
            return defv;
        }
        v = v * 10 + (s[i] - '0');
    }
    return v > 0 ? v : defv;
}

int main(int argc, char **argv) {
    int64_t scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;

    double *pts = (double *)malloc((size_t)(N_PTS * DIM) * sizeof(double));
    double *queries = (double *)malloc((size_t)(N_QUERIES * DIM) * sizeof(double));
    KMeansState km;
    km.assign = (int64_t *)malloc((size_t)N_PTS * sizeof(int64_t));
    km.counts = (int64_t *)malloc((size_t)K_CLUST * sizeof(int64_t));
    km.cents = (double *)malloc((size_t)(K_CLUST * DIM) * sizeof(double));
    km.sums = (double *)malloc((size_t)(K_CLUST * DIM) * sizeof(double));
    km.min_d2 = (double *)malloc((size_t)N_PTS * sizeof(double));

    HnswGraph g;
    g.node_lvl = (int64_t *)malloc((size_t)N_PTS * sizeof(int64_t));
    g.deg0 = (int64_t *)malloc((size_t)N_PTS * sizeof(int64_t));
    g.adj0 = (int64_t *)malloc((size_t)(N_PTS * M_MAX0) * sizeof(int64_t));
    g.deg_hi = (int64_t *)malloc((size_t)(N_PTS * (MAX_LAYERS - 1)) * sizeof(int64_t));
    g.adj_hi = (int64_t *)malloc((size_t)(N_PTS * (MAX_LAYERS - 1) * M_MAX) * sizeof(int64_t));
    g.visited = (int64_t *)malloc((size_t)N_PTS * sizeof(int64_t));
    g.res_id = (int64_t *)malloc((size_t)EF_CAP * sizeof(int64_t));
    g.res_d = (double *)malloc((size_t)EF_CAP * sizeof(double));
    g.res_exp = (int64_t *)malloc((size_t)EF_CAP * sizeof(int64_t));
    g.sel_id = (int64_t *)malloc((size_t)M_MAX0 * sizeof(int64_t));
    g.disc_id = (int64_t *)malloc((size_t)EF_CAP * sizeof(int64_t));
    g.tmp_id = (int64_t *)malloc((size_t)EF_CAP * sizeof(int64_t));
    g.tmp_d = (double *)malloc((size_t)EF_CAP * sizeof(double));

    uint64_t fnv = 14695981039346656037ULL;
    int64_t tot_changes = 0;
    int64_t tot_reseeds = 0;
    int64_t tot_build_dists = 0;
    int64_t tot_query_dists = 0;
    int64_t tot_edges = 0;
    int64_t tot_r1 = 0;
    int64_t tot_r10 = 0;
    double tot_inertia = 0.0;
    double tot_ann_d2 = 0.0;

    for (int64_t r = 0; r < scale; r++) {
        int64_t seed = 13374209LL + r * 99991LL;
        seed = gen_corpus(pts, queries, seed);
        km.seed = seed;
        kmeans_pp_seed(pts, &km);
        kmeans_lloyd(pts, &km);

        tot_changes += km.total_changes;
        tot_reseeds += km.empty_reseeds;
        tot_inertia = tot_inertia + km.inertia;
        for (int64_t c = 0; c < K_CLUST; c++) {
            fnv = fnv64_i64(fnv, km.counts[c]);
        }
        for (int64_t i = 0; i < N_PTS; i += 8) {
            fnv = fnv64_i64(fnv, km.assign[i]);
        }

        seed = hnsw_build(pts, &g, km.seed);
        tot_build_dists += g.build_dists;
        tot_edges += g.total_edges;
        for (int64_t i = 0; i < N_PTS; i += 16) {
            fnv = fnv64_i64(fnv, g.node_lvl[i] * 100 + g.deg0[i]);
        }

        int64_t exact_id[TOP_K];
        double exact_d[TOP_K];
        for (int64_t q = 0; q < N_QUERIES; q++) {
            int64_t q_off = q * DIM;
            int64_t cur_ep = g.ep;
            for (int64_t l = g.max_lvl; l >= 1; l--) {
                cur_ep = hnsw_greedy_layer(pts, queries, q_off, &g, cur_ep, l, 1);
            }
            int64_t rlen = hnsw_search_layer(pts, queries, q_off, &g, cur_ep, EF_SEARCH, 0, 1);
            int64_t k_ann = rlen < TOP_K ? rlen : TOP_K;

            int64_t elen = 0;
            for (int64_t i = 0; i < N_PTS; i++) {
                double d = dist2_vecs(queries, q_off, pts, i * DIM);
                elen = hnsw_insert_sorted(exact_id, exact_d, NULL, elen, TOP_K, i, d);
            }
            if (k_ann > 0 && g.res_id[0] == exact_id[0]) {
                tot_r1++;
            }
            for (int64_t a = 0; a < k_ann; a++) {
                int64_t aid = g.res_id[a];
                tot_ann_d2 = tot_ann_d2 + g.res_d[a];
                fnv = fnv64_i64(fnv, aid);
                for (int64_t e = 0; e < elen; e++) {
                    if (aid == exact_id[e]) {
                        tot_r10++;
                        break;
                    }
                }
            }
        }
        tot_query_dists += g.query_dists;
    }

    printf(
        "ml_kmeans_pp_hnsw_ann scale=%lld n=%d q=%d d=%d k=%d layers=%d m=%d m0=%d ef=%d\n",
        (long long)scale,
        N_PTS,
        N_QUERIES,
        DIM,
        K_CLUST,
        MAX_LAYERS,
        M_MAX,
        M_MAX0,
        EF_SEARCH
    );
    printf(
        "kmeans changes=%lld reseeds=%lld inertia_e4=%lld\n",
        (long long)tot_changes,
        (long long)tot_reseeds,
        (long long)round_i64(tot_inertia * 1.0e4)
    );
    printf(
        "hnsw edges=%lld build_dists=%lld query_dists=%lld recall1=%lld/%lld recall10=%lld/%lld"
        " ann_d2_e4=%lld fnv64=%016llx\n",
        (long long)tot_edges,
        (long long)tot_build_dists,
        (long long)tot_query_dists,
        (long long)tot_r1,
        (long long)(scale * N_QUERIES),
        (long long)tot_r10,
        (long long)(scale * N_QUERIES * TOP_K),
        (long long)round_i64(tot_ann_d2 * 1.0e4),
        (unsigned long long)fnv
    );

    free(pts);
    free(queries);
    free(km.assign);
    free(km.counts);
    free(km.cents);
    free(km.sums);
    free(km.min_d2);
    free(g.node_lvl);
    free(g.deg0);
    free(g.adj0);
    free(g.deg_hi);
    free(g.adj_hi);
    free(g.visited);
    free(g.res_id);
    free(g.res_d);
    free(g.res_exp);
    free(g.sel_id);
    free(g.disc_id);
    free(g.tmp_id);
    free(g.tmp_d);
    return 0;
}
