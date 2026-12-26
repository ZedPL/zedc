#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define DIM 16
#define N_CLUSTERS 16
#define N_NODES 1280
#define N_QUERIES 320
#define RECALL_Q 64
#define M_MAX 8
#define M0_MAX 16
#define NUM_LVLS 4
#define HI_LVLS 3
#define EF_C 40
#define EF_S 64
#define TOP_K 10
#define CAND_CAP 512
#define BEAM_CAP 64

static inline uint32_t xorshift32(uint32_t s) {
    s ^= s << 13;
    s ^= s >> 17;
    s ^= s << 5;
    return s;
}

static inline uint64_t fnv_u32(uint64_t h, uint32_t v) {
    for (int k = 0; k < 4; k++) {
        h ^= (uint64_t)((v >> (k * 8)) & 0xFFu);
        h *= 1099511628211ULL;
    }
    return h;
}

static inline uint64_t fnv_i64(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    h = fnv_u32(h, (uint32_t)(u & 0xFFFFFFFFu));
    return fnv_u32(h, (uint32_t)(u >> 32));
}

static inline uint64_t fnv_f64(uint64_t h, double x) {
    uint64_t bits = 0;
    if (x != 0.0) {
        memcpy(&bits, &x, sizeof(bits));
    }
    h = fnv_u32(h, (uint32_t)(bits & 0xFFFFFFFFu));
    return fnv_u32(h, (uint32_t)(bits >> 32));
}

static inline int pair_better(double d1, int id1, double d2, int id2) {
    return d1 < d2 || (d1 == d2 && id1 < id2);
}

static inline double dist2_16(const double *a, int oa, const double *b, int ob) {
    double d0 = a[oa + 0] - b[ob + 0];
    double d1 = a[oa + 1] - b[ob + 1];
    double d2 = a[oa + 2] - b[ob + 2];
    double d3 = a[oa + 3] - b[ob + 3];
    double d4 = a[oa + 4] - b[ob + 4];
    double d5 = a[oa + 5] - b[ob + 5];
    double d6 = a[oa + 6] - b[ob + 6];
    double d7 = a[oa + 7] - b[ob + 7];
    double d8 = a[oa + 8] - b[ob + 8];
    double d9 = a[oa + 9] - b[ob + 9];
    double d10 = a[oa + 10] - b[ob + 10];
    double d11 = a[oa + 11] - b[ob + 11];
    double d12 = a[oa + 12] - b[ob + 12];
    double d13 = a[oa + 13] - b[ob + 13];
    double d14 = a[oa + 14] - b[ob + 14];
    double d15 = a[oa + 15] - b[ob + 15];
    double s = d0 * d0;
    s = s + d1 * d1;
    s = s + d2 * d2;
    s = s + d3 * d3;
    s = s + d4 * d4;
    s = s + d5 * d5;
    s = s + d6 * d6;
    s = s + d7 * d7;
    s = s + d8 * d8;
    s = s + d9 * d9;
    s = s + d10 * d10;
    s = s + d11 * d11;
    s = s + d12 * d12;
    s = s + d13 * d13;
    s = s + d14 * d14;
    s = s + d15 * d15;
    return s;
}

typedef struct {
    double vecs[N_NODES * DIM];
    int adj0[N_NODES * M0_MAX];
    int deg0[N_NODES];
    int adj_hi[N_NODES * HI_LVLS * M_MAX];
    int deg_hi[N_NODES * HI_LVLS];
    int node_lvl[N_NODES];
    int vis[N_NODES];
    int entry;
    int max_lvl;
    int stamp;
    int64_t dist_evals;
} Hnsw;

typedef struct {
    int c_ids[CAND_CAP];
    double c_ds[CAND_CAP];
    int b_ids[BEAM_CAP];
    double b_ds[BEAM_CAP];
    int sel_ids[M0_MAX];
    int pr_ids[BEAM_CAP];
    int tmp_ids[M0_MAX + 1];
    double tmp_ds[M0_MAX + 1];
    int gt_ids[TOP_K];
    double gt_ds[TOP_K];
} Work;

typedef struct {
    int64_t max_lvl_sum;
    int64_t edges0;
    int64_t edges_hi;
    int64_t build_evals;
    int64_t query_evals;
    int64_t recall_hits;
    int64_t recall_total;
    double sum_top1_dist;
    uint64_t id_fnv;
    uint64_t dist_fnv;
} Stats;

static uint32_t gen_vectors(double *dst, int count, int has_centers,
                            const double *centers, int stride_mul, int stride_add,
                            double noise, uint32_t rng) {
    for (int i = 0; i < count; i++) {
        int off = i * DIM;
        int coff = ((i * stride_mul + stride_add) % N_CLUSTERS) * DIM;
        double n2 = 0.0;
        for (int d = 0; d < DIM; d++) {
            rng = xorshift32(rng);
            double u = (double)(rng & 65535u) * (1.0 / 32768.0) - 1.0;
            double v = has_centers ? (centers[coff + d] + noise * u) : u;
            dst[off + d] = v;
            n2 = n2 + v * v;
        }
        double inv = 1.0 / sqrt(n2 + 1.0e-12);
        for (int d = 0; d < DIM; d++) {
            dst[off + d] = dst[off + d] * inv;
        }
    }
    return rng;
}

static void heap_push(Work *w, int *c_len, int id, double d) {
    int n = *c_len;
    if (n >= CAND_CAP) {
        return;
    }
    int i = n;
    while (i > 0) {
        int p = (i - 1) >> 1;
        if (pair_better(d, id, w->c_ds[p], w->c_ids[p])) {
            w->c_ids[i] = w->c_ids[p];
            w->c_ds[i] = w->c_ds[p];
            i = p;
        } else {
            break;
        }
    }
    w->c_ids[i] = id;
    w->c_ds[i] = d;
    *c_len = n + 1;
}

static void heap_pop(Work *w, int *c_len, int *out_id, double *out_d) {
    int n = *c_len - 1;
    *out_id = w->c_ids[0];
    *out_d = w->c_ds[0];
    *c_len = n;
    if (n <= 0) {
        return;
    }
    int lid = w->c_ids[n];
    double ld = w->c_ds[n];
    int i = 0;
    while (1) {
        int l = (i << 1) + 1;
        if (l >= n) {
            break;
        }
        int r = l + 1;
        int best = l;
        if (r < n && pair_better(w->c_ds[r], w->c_ids[r], w->c_ds[l], w->c_ids[l])) {
            best = r;
        }
        if (pair_better(w->c_ds[best], w->c_ids[best], ld, lid)) {
            w->c_ids[i] = w->c_ids[best];
            w->c_ds[i] = w->c_ds[best];
            i = best;
        } else {
            break;
        }
    }
    w->c_ids[i] = lid;
    w->c_ds[i] = ld;
}

static void beam_insert(Work *w, int *b_len, int ef, int id, double d) {
    int n = *b_len;
    int pos = n;
    if (n < ef) {
        *b_len = n + 1;
    } else {
        if (!pair_better(d, id, w->b_ds[ef - 1], w->b_ids[ef - 1])) {
            return;
        }
        pos = ef - 1;
    }
    while (pos > 0 && pair_better(d, id, w->b_ds[pos - 1], w->b_ids[pos - 1])) {
        w->b_ids[pos] = w->b_ids[pos - 1];
        w->b_ds[pos] = w->b_ds[pos - 1];
        pos--;
    }
    w->b_ids[pos] = id;
    w->b_ds[pos] = d;
}

static void greedy_layer(Hnsw *g, const double *qvecs, int qoff,
                         int *ep, double *ep_d, int lvl) {
    int cur = *ep;
    double cur_d = *ep_d;
    int hi = lvl - 1;
    for (;;) {
        int improved = 0;
        int deg = g->deg_hi[cur * HI_LVLS + hi];
        int base = (cur * HI_LVLS + hi) * M_MAX;
        for (int i = 0; i < deg; i++) {
            int nb = g->adj_hi[base + i];
            double d = dist2_16(qvecs, qoff, g->vecs, nb * DIM);
            g->dist_evals++;
            if (pair_better(d, nb, cur_d, cur)) {
                cur = nb;
                cur_d = d;
                improved = 1;
            }
        }
        if (!improved) {
            break;
        }
    }
    *ep = cur;
    *ep_d = cur_d;
}

static int search_layer(Hnsw *g, Work *w, const double *qvecs, int qoff,
                        int ep, double ep_d, int lvl, int ef) {
    int stamp = g->stamp + 1;
    g->stamp = stamp;
    g->vis[ep] = stamp;

    int c_len = 0;
    int b_len = 0;
    heap_push(w, &c_len, ep, ep_d);
    beam_insert(w, &b_len, ef, ep, ep_d);

    while (c_len > 0) {
        int cid = 0;
        double cd = 0.0;
        heap_pop(w, &c_len, &cid, &cd);
        if (b_len == ef && !pair_better(cd, cid, w->b_ds[ef - 1], w->b_ids[ef - 1])) {
            break;
        }
        if (lvl == 0) {
            int deg = g->deg0[cid];
            int base = cid * M0_MAX;
            for (int i = 0; i < deg; i++) {
                int nb = g->adj0[base + i];
                if (g->vis[nb] == stamp) {
                    continue;
                }
                g->vis[nb] = stamp;
                double d = dist2_16(qvecs, qoff, g->vecs, nb * DIM);
                g->dist_evals++;
                if (b_len < ef || pair_better(d, nb, w->b_ds[b_len - 1], w->b_ids[b_len - 1])) {
                    heap_push(w, &c_len, nb, d);
                    beam_insert(w, &b_len, ef, nb, d);
                }
            }
        } else {
            int hi = lvl - 1;
            int deg = g->deg_hi[cid * HI_LVLS + hi];
            int base = (cid * HI_LVLS + hi) * M_MAX;
            for (int i = 0; i < deg; i++) {
                int nb = g->adj_hi[base + i];
                if (g->vis[nb] == stamp) {
                    continue;
                }
                g->vis[nb] = stamp;
                double d = dist2_16(qvecs, qoff, g->vecs, nb * DIM);
                g->dist_evals++;
                if (b_len < ef || pair_better(d, nb, w->b_ds[b_len - 1], w->b_ids[b_len - 1])) {
                    heap_push(w, &c_len, nb, d);
                    beam_insert(w, &b_len, ef, nb, d);
                }
            }
        }
    }
    return b_len;
}

static int select_neighbors_heuristic(const Hnsw *g, Work *w, int b_len, int m_lim) {
    int sel_n = 0;
    int pr_n = 0;
    for (int i = 0; i < b_len && sel_n < m_lim; i++) {
        int cand = w->b_ids[i];
        double cd = w->b_ds[i];
        int good = 1;
        for (int j = 0; j < sel_n; j++) {
            double dr = dist2_16(g->vecs, cand * DIM, g->vecs, w->sel_ids[j] * DIM);
            if (dr < cd) {
                good = 0;
                break;
            }
        }
        if (good) {
            w->sel_ids[sel_n++] = cand;
        } else {
            w->pr_ids[pr_n++] = cand;
        }
    }
    for (int i = 0; i < pr_n && sel_n < m_lim; i++) {
        w->sel_ids[sel_n++] = w->pr_ids[i];
    }
    return sel_n;
}

static void add_edge_and_prune(Hnsw *g, Work *w, int nb, int u, int lvl, int m_lim) {
    if (lvl == 0) {
        int deg = g->deg0[nb];
        int base = nb * M0_MAX;
        if (deg < m_lim) {
            g->adj0[base + deg] = u;
            g->deg0[nb] = deg + 1;
            return;
        }
        for (int i = 0; i < deg; i++) {
            int v = g->adj0[base + i];
            w->tmp_ids[i] = v;
            w->tmp_ds[i] = dist2_16(g->vecs, nb * DIM, g->vecs, v * DIM);
        }
        w->tmp_ids[deg] = u;
        w->tmp_ds[deg] = dist2_16(g->vecs, nb * DIM, g->vecs, u * DIM);
        int tot = deg + 1;
        for (int i = 1; i < tot; i++) {
            int kid = w->tmp_ids[i];
            double kd = w->tmp_ds[i];
            int j = i - 1;
            while (j >= 0 && pair_better(kd, kid, w->tmp_ds[j], w->tmp_ids[j])) {
                w->tmp_ids[j + 1] = w->tmp_ids[j];
                w->tmp_ds[j + 1] = w->tmp_ds[j];
                j--;
            }
            w->tmp_ids[j + 1] = kid;
            w->tmp_ds[j + 1] = kd;
        }
        for (int i = 0; i < m_lim; i++) {
            g->adj0[base + i] = w->tmp_ids[i];
        }
        g->deg0[nb] = m_lim;
    } else {
        int hi = lvl - 1;
        int d_idx = nb * HI_LVLS + hi;
        int deg = g->deg_hi[d_idx];
        int base = d_idx * M_MAX;
        if (deg < m_lim) {
            g->adj_hi[base + deg] = u;
            g->deg_hi[d_idx] = deg + 1;
            return;
        }
        for (int i = 0; i < deg; i++) {
            int v = g->adj_hi[base + i];
            w->tmp_ids[i] = v;
            w->tmp_ds[i] = dist2_16(g->vecs, nb * DIM, g->vecs, v * DIM);
        }
        w->tmp_ids[deg] = u;
        w->tmp_ds[deg] = dist2_16(g->vecs, nb * DIM, g->vecs, u * DIM);
        int tot = deg + 1;
        for (int i = 1; i < tot; i++) {
            int kid = w->tmp_ids[i];
            double kd = w->tmp_ds[i];
            int j = i - 1;
            while (j >= 0 && pair_better(kd, kid, w->tmp_ds[j], w->tmp_ids[j])) {
                w->tmp_ids[j + 1] = w->tmp_ids[j];
                w->tmp_ds[j + 1] = w->tmp_ds[j];
                j--;
            }
            w->tmp_ids[j + 1] = kid;
            w->tmp_ds[j + 1] = kd;
        }
        for (int i = 0; i < m_lim; i++) {
            g->adj_hi[base + i] = w->tmp_ids[i];
        }
        g->deg_hi[d_idx] = m_lim;
    }
}

static void insert_node(Hnsw *g, Work *w, int u, int lvl) {
    g->node_lvl[u] = lvl;
    if (u == 0) {
        g->entry = 0;
        g->max_lvl = lvl;
        return;
    }
    int ep = g->entry;
    double ep_d = dist2_16(g->vecs, u * DIM, g->vecs, ep * DIM);
    g->dist_evals++;

    for (int lc = g->max_lvl; lc > lvl; lc--) {
        greedy_layer(g, g->vecs, u * DIM, &ep, &ep_d, lc);
    }

    int top = lvl < g->max_lvl ? lvl : g->max_lvl;
    for (int lc = top; lc >= 0; lc--) {
        int b_len = search_layer(g, w, g->vecs, u * DIM, ep, ep_d, lc, EF_C);
        int m_lim = (lc == 0) ? M0_MAX : M_MAX;
        int sel_n = select_neighbors_heuristic(g, w, b_len, m_lim);
        if (lc == 0) {
            int base = u * M0_MAX;
            for (int i = 0; i < sel_n; i++) {
                g->adj0[base + i] = w->sel_ids[i];
            }
            g->deg0[u] = sel_n;
        } else {
            int d_idx = u * HI_LVLS + (lc - 1);
            int base = d_idx * M_MAX;
            for (int i = 0; i < sel_n; i++) {
                g->adj_hi[base + i] = w->sel_ids[i];
            }
            g->deg_hi[d_idx] = sel_n;
        }
        for (int i = 0; i < sel_n; i++) {
            add_edge_and_prune(g, w, w->sel_ids[i], u, lc, m_lim);
        }
        ep = w->b_ids[0];
        ep_d = w->b_ds[0];
    }
    if (lvl > g->max_lvl) {
        g->entry = u;
        g->max_lvl = lvl;
    }
}

static int exact_recall_hits(const Hnsw *g, Work *w, const double *qvecs, int qoff, int b_len) {
    int gn = 0;
    for (int i = 0; i < N_NODES; i++) {
        double d = dist2_16(qvecs, qoff, g->vecs, i * DIM);
        int pos = gn;
        if (gn < TOP_K) {
            gn++;
        } else {
            if (!pair_better(d, i, w->gt_ds[TOP_K - 1], w->gt_ids[TOP_K - 1])) {
                continue;
            }
            pos = TOP_K - 1;
        }
        while (pos > 0 && pair_better(d, i, w->gt_ds[pos - 1], w->gt_ids[pos - 1])) {
            w->gt_ids[pos] = w->gt_ids[pos - 1];
            w->gt_ds[pos] = w->gt_ds[pos - 1];
            pos--;
        }
        w->gt_ids[pos] = i;
        w->gt_ds[pos] = d;
    }
    int k_lim = b_len < TOP_K ? b_len : TOP_K;
    int hits = 0;
    for (int i = 0; i < k_lim; i++) {
        int id = w->b_ids[i];
        for (int j = 0; j < gn; j++) {
            if (w->gt_ids[j] == id) {
                hits++;
                break;
            }
        }
    }
    return hits;
}

static void run_shard(int shard, Hnsw *g, Work *w, double *centers, double *qvecs, Stats *st) {
    memset(g->deg0, 0, sizeof(g->deg0));
    memset(g->deg_hi, 0, sizeof(g->deg_hi));
    memset(g->node_lvl, 0, sizeof(g->node_lvl));
    memset(g->vis, 0, sizeof(g->vis));
    g->entry = 0;
    g->max_lvl = 0;
    g->stamp = 0;
    g->dist_evals = 0;

    uint32_t seed = (uint32_t)(1592596177u + (uint32_t)shard * 2654435761u);
    if (seed == 0) {
        seed = 1592596177u;
    }
    uint32_t rng = gen_vectors(centers, N_CLUSTERS, 0, NULL, 1, 0, 0.0, seed);
    rng = gen_vectors(g->vecs, N_NODES, 1, centers, 1, 0, 0.35, rng);
    rng = gen_vectors(qvecs, N_QUERIES, 1, centers, 7, 3, 0.30, rng);

    for (int u = 0; u < N_NODES; u++) {
        int lvl = 0;
        while (lvl < NUM_LVLS - 1) {
            rng = xorshift32(rng);
            if ((rng & 3u) == 0u) {
                lvl++;
            } else {
                break;
            }
        }
        insert_node(g, w, u, lvl);
    }

    int64_t e0 = 0;
    for (int i = 0; i < N_NODES; i++) {
        e0 += g->deg0[i];
    }
    int64_t ehi = 0;
    for (int i = 0; i < N_NODES * HI_LVLS; i++) {
        ehi += g->deg_hi[i];
    }
    int64_t build_evals = g->dist_evals;
    g->dist_evals = 0;

    st->max_lvl_sum += g->max_lvl;
    st->edges0 += e0;
    st->edges_hi += ehi;
    st->build_evals += build_evals;
    st->id_fnv = fnv_i64(fnv_i64(fnv_i64(st->id_fnv, e0), ehi), build_evals);

    for (int q = 0; q < N_QUERIES; q++) {
        int qoff = q * DIM;
        int ep = g->entry;
        double ep_d = dist2_16(qvecs, qoff, g->vecs, ep * DIM);
        g->dist_evals++;
        for (int lc = g->max_lvl; lc >= 1; lc--) {
            greedy_layer(g, qvecs, qoff, &ep, &ep_d, lc);
        }
        int b_len = search_layer(g, w, qvecs, qoff, ep, ep_d, 0, EF_S);
        int k_lim = b_len < TOP_K ? b_len : TOP_K;
        st->sum_top1_dist = st->sum_top1_dist + w->b_ds[0];
        for (int i = 0; i < k_lim; i++) {
            st->id_fnv = fnv_i64(st->id_fnv, w->b_ids[i]);
            st->dist_fnv = fnv_f64(st->dist_fnv, w->b_ds[i]);
        }
        if (q < RECALL_Q) {
            st->recall_hits += exact_recall_hits(g, w, qvecs, qoff, b_len);
            st->recall_total += TOP_K;
        }
    }
    st->query_evals += g->dist_evals;
    st->id_fnv = fnv_i64(fnv_i64(st->id_fnv, g->dist_evals), st->recall_hits);
}

static int parse_scale(int argc, char **argv) {
    if (argc <= 1) {
        return 1;
    }
    const char *s = argv[1];
    if (s[0] == '\0') {
        return 1;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9' || acc > 100000) {
            return 1;
        }
        acc = acc * 10 + (s[i] - '0');
    }
    return (acc > 0 && acc <= 1000000) ? (int)acc : 1;
}

static int64_t round_i64(double x) {
    return (x >= 0.0) ? (int64_t)(x + 0.5) : (int64_t)(x - 0.5);
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    Hnsw *g = (Hnsw *)calloc(1, sizeof(Hnsw));
    Work *w = (Work *)calloc(1, sizeof(Work));
    double *centers = (double *)calloc(N_CLUSTERS * DIM, sizeof(double));
    double *qvecs = (double *)calloc(N_QUERIES * DIM, sizeof(double));
    if (!g || !w || !centers || !qvecs) {
        free(g);
        free(w);
        free(centers);
        free(qvecs);
        return 1;
    }

    Stats st;
    memset(&st, 0, sizeof(st));
    st.id_fnv = 14695981039346656037ULL;
    st.dist_fnv = 14695981039346656037ULL;

    for (int sh = 0; sh < scale; sh++) {
        run_shard(sh, g, w, centers, qvecs, &st);
    }

    int64_t recall_ppm = (st.recall_total > 0) ? (st.recall_hits * 1000000 / st.recall_total) : 0;
    int64_t top1_e6 = round_i64(st.sum_top1_dist * 1.0e6);

    printf("search_hnsw_ann scale=%d shards=%d nodes=%d queries=%d dim=%d m=%d m0=%d lvls=%d efc=%d efs=%d k=%d\n",
           scale, scale, N_NODES * scale, N_QUERIES * scale, DIM, M_MAX, M0_MAX, NUM_LVLS, EF_C, EF_S, TOP_K);
    printf("graph max_level_sum=%lld edges0=%lld edges_hi=%lld build_evals=%lld query_evals=%lld\n",
           (long long)st.max_lvl_sum, (long long)st.edges0, (long long)st.edges_hi,
           (long long)st.build_evals, (long long)st.query_evals);
    printf("recall hits=%lld total=%lld recall_ppm=%lld top1_dist_e6=%lld\n",
           (long long)st.recall_hits, (long long)st.recall_total,
           (long long)recall_ppm, (long long)top1_e6);
    printf("checksum id_fnv64=%016llx dist_fnv64=%016llx\n",
           (unsigned long long)st.id_fnv, (unsigned long long)st.dist_fnv);

    free(g);
    free(w);
    free(centers);
    free(qvecs);
    return 0;
}
