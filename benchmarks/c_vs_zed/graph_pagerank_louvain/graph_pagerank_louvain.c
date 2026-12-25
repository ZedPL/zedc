/* Weighted CSR Louvain Hierarchical Community Detection + Personalized PageRank (C99). */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define BASE_NODES 4096
#define BLOCK_SIZE 64
#define MAX_LEVELS 6
#define MAX_PASSES 12
#define MAX_PPR_ITERS 80
#define PPR_ALPHA 0.85
#define PPR_TOL 1.0e-11
#define GAIN_EPS 1.0e-12

typedef struct {
    int n;
    int m;
    int *rp;
    int *ci;
    double *w;
} WGraph;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

static int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5);
}

static double abs_f64(double x) {
    return x >= 0.0 ? x : -x;
}

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static Hash64 fnv_step(Hash64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    uint64_t xlo = (uint64_t)h.lo ^ (uv & 4294967295ULL);
    uint64_t xhi = (uint64_t)h.hi ^ ((uv >> 32) & 4294967295ULL);
    uint64_t plo = xlo * 435ULL;
    Hash64 out;
    out.hi = (uint32_t)((xhi * 435ULL + xlo * 256ULL + (plo >> 32)) & 4294967295ULL);
    out.lo = (uint32_t)(plo & 4294967295ULL);
    return out;
}

static void free_graph(WGraph *g) {
    free(g->rp);
    free(g->ci);
    free(g->w);
}

static WGraph build_modular_graph(int n_nodes) {
    int n_blocks = n_nodes / BLOCK_SIZE;
    int max_undir = n_nodes * 6;
    int *eu = (int *)malloc((size_t)max_undir * sizeof(int));
    int *ev = (int *)malloc((size_t)max_undir * sizeof(int));
    double *ew = (double *)malloc((size_t)max_undir * sizeof(double));
    int *deg = (int *)calloc((size_t)n_nodes, sizeof(int));
    int ne = 0;
    int64_t rng = 918273645LL + (int64_t)n_nodes * 31LL;

    for (int u = 0; u < n_nodes; u++) {
        int b = u / BLOCK_SIZE;
        int off = u % BLOCK_SIZE;
        int base = b * BLOCK_SIZE;
        int v1 = base + (off + 1) % BLOCK_SIZE;
        int v2 = base + (off + 3) % BLOCK_SIZE;
        eu[ne] = u; ev[ne] = v1; ew[ne] = 3.0; ne++;
        deg[u]++; deg[v1]++;
        eu[ne] = u; ev[ne] = v2; ew[ne] = 2.0; ne++;
        deg[u]++; deg[v2]++;

        for (int j = 0; j < 2; j++) {
            rng = lcg_next(rng);
            int p = (int)(rng % BLOCK_SIZE);
            if (p == off) p = (p + 1) % BLOCK_SIZE;
            int v = base + p;
            rng = lcg_next(rng);
            double w = 1.5 + 0.5 * (double)(rng % 4);
            eu[ne] = u; ev[ne] = v; ew[ne] = w; ne++;
            deg[u]++; deg[v]++;
        }

        rng = lcg_next(rng);
        int b2 = (b + 1 + (int)(rng % 3)) % n_blocks;
        if (b2 == b) b2 = (b + 1) % n_blocks;
        rng = lcg_next(rng);
        int vb = b2 * BLOCK_SIZE + (int)(rng % BLOCK_SIZE);
        eu[ne] = u; ev[ne] = vb; ew[ne] = 0.5; ne++;
        deg[u]++; deg[vb]++;

        if (u % 4 == 0) {
            rng = lcg_next(rng);
            int b3 = (b + 5 + (int)(rng % n_blocks)) % n_blocks;
            if (b3 == b) b3 = (b + 1) % n_blocks;
            rng = lcg_next(rng);
            int vr = b3 * BLOCK_SIZE + (int)(rng % BLOCK_SIZE);
            eu[ne] = u; ev[ne] = vr; ew[ne] = 0.25; ne++;
            deg[u]++; deg[vr]++;
        }
    }

    int *rp = (int *)malloc((size_t)(n_nodes + 1) * sizeof(int));
    int *cur = (int *)malloc((size_t)n_nodes * sizeof(int));
    rp[0] = 0;
    for (int i = 0; i < n_nodes; i++) {
        cur[i] = rp[i];
        rp[i + 1] = rp[i] + deg[i];
    }
    int m = rp[n_nodes];
    int *ci = (int *)malloc((size_t)m * sizeof(int));
    double *w = (double *)malloc((size_t)m * sizeof(double));
    for (int e = 0; e < ne; e++) {
        int u = eu[e];
        int v = ev[e];
        double wt = ew[e];
        int pu = cur[u]++;
        ci[pu] = v; w[pu] = wt;
        int pv = cur[v]++;
        ci[pv] = u; w[pv] = wt;
    }

    free(eu); free(ev); free(ew); free(deg); free(cur);
    WGraph g = { n_nodes, m, rp, ci, w };
    return g;
}

static double compute_degrees(const WGraph *g, double *deg_w) {
    double m2 = 0.0;
    for (int u = 0; u < g->n; u++) {
        double s = 0.0;
        for (int k = g->rp[u]; k < g->rp[u + 1]; k++) {
            s += g->w[k];
        }
        deg_w[u] = s;
        m2 += s;
    }
    return m2;
}

static int louvain_phase1(
    const WGraph *g,
    const double *deg_w,
    double inv_m2,
    int *comm,
    double *tot_w
) {
    int n = g->n;
    int *stamp = (int *)calloc((size_t)n, sizeof(int));
    double *acc_w = (double *)calloc((size_t)n, sizeof(double));
    int *touched = (int *)malloc((size_t)n * sizeof(int));
    int total_moves = 0;
    int tick = 0;

    for (int pass = 0; pass < MAX_PASSES; pass++) {
        int moves = 0;
        for (int u = 0; u < n; u++) {
            tick++;
            int c_old = comm[u];
            double ku = deg_w[u];
            int n_touched = 0;
            for (int k = g->rp[u]; k < g->rp[u + 1]; k++) {
                int v = g->ci[k];
                if (v != u) {
                    int cv = comm[v];
                    if (stamp[cv] != tick) {
                        stamp[cv] = tick;
                        acc_w[cv] = g->w[k];
                        touched[n_touched++] = cv;
                    } else {
                        acc_w[cv] += g->w[k];
                    }
                }
            }
            double k_old = (stamp[c_old] == tick) ? acc_w[c_old] : 0.0;
            double tot_old = tot_w[c_old] - ku;
            int best_c = c_old;
            double best_gain = 0.0;
            for (int t = 0; t < n_touched; t++) {
                int cand = touched[t];
                if (cand != c_old) {
                    double kc = acc_w[cand];
                    double tot_c = tot_w[cand];
                    double gain = (kc - k_old) - ku * (tot_c - tot_old) * inv_m2;
                    if (gain > best_gain + GAIN_EPS) {
                        best_gain = gain;
                        best_c = cand;
                    }
                }
            }
            if (best_c != c_old) {
                tot_w[c_old] = tot_old;
                tot_w[best_c] += ku;
                comm[u] = best_c;
                moves++;
            }
        }
        total_moves += moves;
        if (moves == 0) break;
    }

    free(stamp); free(acc_w); free(touched);
    return total_moves;
}

static double compute_modularity(const WGraph *g, const int *comm, const double *tot_w, double inv_m2) {
    double sum_in = 0.0;
    for (int u = 0; u < g->n; u++) {
        int cu = comm[u];
        for (int k = g->rp[u]; k < g->rp[u + 1]; k++) {
            if (comm[g->ci[k]] == cu) {
                sum_in += g->w[k];
            }
        }
    }
    double sum_tot_sq = 0.0;
    for (int c = 0; c < g->n; c++) {
        sum_tot_sq += tot_w[c] * tot_w[c];
    }
    return (sum_in - sum_tot_sq * inv_m2) * inv_m2;
}

static WGraph coarsen_graph(const WGraph *g, const int *comm, int n_comm) {
    int n = g->n;
    int *c_cnt = (int *)calloc((size_t)n_comm, sizeof(int));
    for (int u = 0; u < n; u++) c_cnt[comm[u]]++;

    int *c_ptr = (int *)malloc((size_t)(n_comm + 1) * sizeof(int));
    int *c_cur = (int *)malloc((size_t)n_comm * sizeof(int));
    c_ptr[0] = 0;
    for (int c = 0; c < n_comm; c++) {
        c_cur[c] = c_ptr[c];
        c_ptr[c + 1] = c_ptr[c] + c_cnt[c];
    }
    int *c_nodes = (int *)malloc((size_t)n * sizeof(int));
    for (int u = 0; u < n; u++) {
        int c = comm[u];
        c_nodes[c_cur[c]++] = u;
    }

    int *stamp = (int *)malloc((size_t)n_comm * sizeof(int));
    double *acc_w = (double *)calloc((size_t)n_comm, sizeof(double));
    int *touched = (int *)malloc((size_t)n_comm * sizeof(int));
    for (int c = 0; c < n_comm; c++) stamp[c] = -1;

    int *new_rp = (int *)malloc((size_t)(n_comm + 1) * sizeof(int));
    int cap = g->m > 0 ? g->m : 1;
    int *new_ci = (int *)malloc((size_t)cap * sizeof(int));
    double *new_w = (double *)malloc((size_t)cap * sizeof(double));
    int pos = 0;
    new_rp[0] = 0;

    for (int c = 0; c < n_comm; c++) {
        int n_touched = 0;
        for (int idx = c_ptr[c]; idx < c_ptr[c + 1]; idx++) {
            int u = c_nodes[idx];
            for (int k = g->rp[u]; k < g->rp[u + 1]; k++) {
                int dst = comm[g->ci[k]];
                if (stamp[dst] != c) {
                    stamp[dst] = c;
                    acc_w[dst] = g->w[k];
                    touched[n_touched++] = dst;
                } else {
                    acc_w[dst] += g->w[k];
                }
            }
        }
        for (int t = 0; t < n_touched; t++) {
            int dst = touched[t];
            new_ci[pos] = dst;
            new_w[pos] = acc_w[dst];
            pos++;
        }
        new_rp[c + 1] = pos;
    }

    free(c_cnt); free(c_ptr); free(c_cur); free(c_nodes);
    free(stamp); free(acc_w); free(touched);
    WGraph ng = { n_comm, pos, new_rp, new_ci, new_w };
    return ng;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) return def_val;
    int acc = 0;
    for (int i = 0; s[i]; i++) {
        int d = (int)(unsigned char)s[i] - 48;
        if (d < 0 || d > 9 || acc * 10 + d > 1000000) return def_val;
        acc = acc * 10 + d;
    }
    return acc > 0 ? acc : def_val;
}

int main(int argc, char **argv) {
    int scale = argc > 1 ? parse_pos_int(argv[1], 1) : 1;
    int n_nodes = BASE_NODES * scale;
    int n_blocks = n_nodes / BLOCK_SIZE;
    WGraph orig = build_modular_graph(n_nodes);

    double *orig_deg = (double *)malloc((size_t)n_nodes * sizeof(double));
    double orig_m2 = compute_degrees(&orig, orig_deg);

    int *orig_comm = (int *)malloc((size_t)n_nodes * sizeof(int));
    for (int i = 0; i < n_nodes; i++) orig_comm[i] = i;

    WGraph cur = orig;
    int owns_cur = 0;
    int levels = 0;
    int total_moves = 0;
    int final_comms = n_nodes;
    double final_q = 0.0;
    Hash64 h = { 3421674724u, 2216829733u };
    h = fnv_step(h, orig.n);
    h = fnv_step(h, orig.m);

    for (int lvl = 0; lvl < MAX_LEVELS; lvl++) {
        int cn = cur.n;
        double *deg_w = (double *)malloc((size_t)cn * sizeof(double));
        double m2 = compute_degrees(&cur, deg_w);
        double inv_m2 = 1.0 / m2;
        int *comm = (int *)malloc((size_t)cn * sizeof(int));
        double *tot_w = (double *)malloc((size_t)cn * sizeof(double));
        for (int i = 0; i < cn; i++) {
            comm[i] = i;
            tot_w[i] = deg_w[i];
        }
        int moves = louvain_phase1(&cur, deg_w, inv_m2, comm, tot_w);
        double q = compute_modularity(&cur, comm, tot_w, inv_m2);

        int *remap = (int *)malloc((size_t)cn * sizeof(int));
        for (int i = 0; i < cn; i++) remap[i] = -1;
        int n_comm = 0;
        for (int i = 0; i < cn; i++) {
            int c = comm[i];
            if (remap[c] < 0) remap[c] = n_comm++;
            comm[i] = remap[c];
        }

        levels++;
        total_moves += moves;
        final_comms = n_comm;
        final_q = q;
        h = fnv_step(h, n_comm);
        h = fnv_step(h, round_i64(q * 1.0e9));

        for (int i = 0; i < n_nodes; i++) {
            orig_comm[i] = comm[orig_comm[i]];
        }

        int stop = (moves == 0 || n_comm == cn || n_comm <= 1 || lvl + 1 == MAX_LEVELS);
        if (!stop) {
            WGraph next_g = coarsen_graph(&cur, comm, n_comm);
            if (owns_cur) free_graph(&cur);
            cur = next_g;
            owns_cur = 1;
        }
        free(deg_w); free(comm); free(tot_w); free(remap);
        if (stop) break;
    }
    if (owns_cur) free_graph(&cur);

    double *comm_deg = (double *)calloc((size_t)final_comms, sizeof(double));
    for (int i = 0; i < n_nodes; i++) comm_deg[orig_comm[i]] += orig_deg[i];
    int seed_comm = 0;
    for (int c = 1; c < final_comms; c++) {
        if (comm_deg[c] > comm_deg[seed_comm]) seed_comm = c;
    }
    double seed_w = comm_deg[seed_comm];
    double *pers = (double *)malloc((size_t)n_nodes * sizeof(double));
    double *pr = (double *)malloc((size_t)n_nodes * sizeof(double));
    double *nxt = (double *)malloc((size_t)n_nodes * sizeof(double));
    for (int i = 0; i < n_nodes; i++) {
        pers[i] = (orig_comm[i] == seed_comm) ? (orig_deg[i] / seed_w) : 0.0;
        pr[i] = pers[i];
        nxt[i] = 0.0;
    }

    int ppr_iters = 0;
    double ppr_l1 = 1.0;
    while (ppr_iters < MAX_PPR_ITERS && ppr_l1 > PPR_TOL) {
        for (int i = 0; i < n_nodes; i++) nxt[i] = 0.0;
        double dangling = 0.0;
        for (int u = 0; u < n_nodes; u++) {
            if (orig_deg[u] <= 0.0) {
                dangling += pr[u];
            } else {
                double sc = PPR_ALPHA * pr[u] / orig_deg[u];
                for (int k = orig.rp[u]; k < orig.rp[u + 1]; k++) {
                    nxt[orig.ci[k]] += sc * orig.w[k];
                }
            }
        }
        double tele = (1.0 - PPR_ALPHA) + PPR_ALPHA * dangling;
        double diff = 0.0;
        for (int i = 0; i < n_nodes; i++) {
            double val = nxt[i] + tele * pers[i];
            diff += abs_f64(val - pr[i]);
            nxt[i] = val;
        }
        double *tmp = pr; pr = nxt; nxt = tmp;
        ppr_l1 = diff;
        ppr_iters++;
    }

    int top_node = 0;
    double seed_mass = 0.0;
    for (int i = 0; i < n_nodes; i++) {
        if (pr[i] > pr[top_node]) top_node = i;
        if (orig_comm[i] == seed_comm) seed_mass += pr[i];
        h = fnv_step(h, orig_comm[i]);
        h = fnv_step(h, round_i64(pr[i] * 1.0e9));
    }
    (void)orig_m2;

    printf("graph_pagerank_louvain scale=%d nodes=%d edges=%d planted=%d levels=%d\n",
           scale, orig.n, orig.m, n_blocks, levels);
    printf("result comms=%d q_e9=%lld moves=%d seed_comm=%d ppr_iters=%d ppr_l1_e12=%lld "
           "ppr_seed_e6=%lld ppr_top_node=%d ppr_top_e9=%lld fnv64=%08x%08x\n",
           final_comms, (long long)round_i64(final_q * 1.0e9), total_moves, seed_comm,
           ppr_iters, (long long)round_i64(ppr_l1 * 1.0e12),
           (long long)round_i64(seed_mass * 1.0e6), top_node,
           (long long)round_i64(pr[top_node] * 1.0e9), h.hi, h.lo);

    free(orig_deg); free(orig_comm); free(comm_deg);
    free(pers); free(pr); free(nxt);
    free_graph(&orig);
    return 0;
}
