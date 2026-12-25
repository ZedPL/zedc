/*
 * Exact Traveling Salesman Problem Solver Benchmark (C99 Reference).
 *
 * Combines exact Held-Karp bitmask DP on spatial sub-clusters (with optimal
 * bridge stitching + 2-opt primal upper bound) and exact Branch-and-Bound
 * using max(row/column matrix reduction, 1-tree MST) lower bounds on
 * deterministic 2D Euclidean metric graphs. Cross-checks exact optimality
 * against full Held-Karp DP on verification instances and computes a
 * deterministic FNV-1a 64-bit checksum.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAX_N 16
#define MAIN_N 14
#define CHECK_N 11
#define INST_PER_SCALE 6
#define INF_COST 1000000000LL
#define MAX_STACK 4096

typedef struct {
    int64_t opt_len;
    int64_t hk_sub_sum;
    int64_t ub_init;
    int64_t root_lb;
    int64_t nodes;
    int64_t pruned_rc;
    int64_t pruned_1t;
    int64_t tour[MAX_N];
} TspResult;

static int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) & 2147483647LL;
}

static uint64_t fnv_u32(uint64_t h, int64_t v) {
    uint32_t u = (uint32_t)(v & 0xffffffffLL);
    for (int k = 0; k < 4; k++) {
        h ^= (uint64_t)((u >> (k * 8)) & 0xffU);
        h *= 1099511628211ULL;
    }
    return h;
}

static uint64_t fnv_i64(uint64_t h, int64_t v) {
    h = fnv_u32(h, v & 0xffffffffLL);
    h = fnv_u32(h, (v >> 32) & 0xffffffffLL);
    return h;
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (size_t i = 0; s[i]; i++) {
        unsigned char c = (unsigned char)s[i];
        if (c < '0' || c > '9' || acc > 1000000LL) return def_val;
        acc = acc * 10 + (int64_t)(c - '0');
    }
    return (acc > 0 && acc <= 1000000LL) ? acc : def_val;
}

static int64_t isqrt_ceil(int64_t n) {
    if (n <= 0) return 0;
    int64_t lo = 1;
    int64_t hi = n;
    if (hi > 4096) hi = 4096;
    while (lo < hi) {
        int64_t mid = lo + ((hi - lo) >> 1);
        if (mid * mid < n) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    return lo;
}

static void gen_metric_graph(int n, int64_t seed0, int64_t *xs, int64_t *ys, int64_t *dist) {
    int64_t s = seed0;
    int half = n / 2;
    for (int i = 0; i < n; i++) {
        s = lcg_next(s);
        int64_t rx = (s >> 4) % 360;
        s = lcg_next(s);
        int64_t ry = (s >> 4) % 360;
        int64_t cx = (i < half) ? 120 : 520;
        int64_t cy = ((i % 3) == 0) ? 140 : (((i % 3) == 1) ? 460 : 290);
        xs[i] = cx + rx;
        ys[i] = cy + ry;
    }
    for (int i = 0; i < n; i++) {
        for (int j = 0; j < n; j++) {
            if (i == j) {
                dist[i * n + j] = 0;
            } else {
                int64_t dx = xs[i] - xs[j];
                int64_t dy = ys[i] - ys[j];
                int64_t d = isqrt_ceil(dx * dx + dy * dy);
                dist[i * n + j] = (d > 0) ? d : 1;
            }
        }
    }
}

static int64_t tour_length(const int64_t *dist, int n, const int64_t *tour) {
    int64_t total = 0;
    for (int i = 0; i < n; i++) {
        int64_t u = tour[i];
        int64_t v = tour[(i + 1) % n];
        total += dist[u * n + v];
    }
    return total;
}

/* Exact Held-Karp bitmask DP on an arbitrary subset nodes[0..k-1] of size k (2 <= k <= 12). */
static int64_t held_karp_sub(const int64_t *dist, int n, const int64_t *nodes, int k,
                             int64_t *out_tour) {
    int m_cnt = 1 << (k - 1);
    int64_t dp_size = (int64_t)m_cnt * (int64_t)k;
    int64_t *dp = (int64_t *)malloc((size_t)dp_size * sizeof(int64_t));
    int64_t *par = (int64_t *)malloc((size_t)dp_size * sizeof(int64_t));
    for (int64_t i = 0; i < dp_size; i++) {
        dp[i] = INF_COST;
        par[i] = -1;
    }
    for (int j = 1; j < k; j++) {
        int mask = 1 << (j - 1);
        dp[mask * k + j] = dist[nodes[0] * n + nodes[j]];
        par[mask * k + j] = 0;
    }
    for (int mask = 1; mask < m_cnt; mask++) {
        for (int last = 1; last < k; last++) {
            int bit_l = 1 << (last - 1);
            if ((mask & bit_l) == 0) continue;
            int64_t cur = dp[mask * k + last];
            if (cur >= INF_COST) continue;
            int64_t u_node = nodes[last];
            for (int nxt = 1; nxt < k; nxt++) {
                int bit_n = 1 << (nxt - 1);
                if ((mask & bit_n) != 0) continue;
                int nmask = mask | bit_n;
                int64_t cand = cur + dist[u_node * n + nodes[nxt]];
                int64_t idx = nmask * k + nxt;
                if (cand < dp[idx]) {
                    dp[idx] = cand;
                    par[idx] = last;
                }
            }
        }
    }
    int full = m_cnt - 1;
    int64_t best = INF_COST;
    int best_last = 1;
    for (int last = 1; last < k; last++) {
        int64_t cand = dp[full * k + last] + dist[nodes[last] * n + nodes[0]];
        if (cand < best) {
            best = cand;
            best_last = last;
        }
    }
    int64_t rev[MAX_N];
    int cur_m = full;
    int cur_l = best_last;
    for (int pos = k - 1; pos >= 1; pos--) {
        rev[pos] = nodes[cur_l];
        int p = (int)par[cur_m * k + cur_l];
        cur_m ^= (1 << (cur_l - 1));
        cur_l = p;
    }
    rev[0] = nodes[0];
    for (int i = 0; i < k; i++) {
        out_tour[i] = rev[i];
    }
    free(dp);
    free(par);
    return best;
}

static int64_t stitch_and_2opt(const int64_t *dist, int n, const int64_t *ta, int ka,
                               const int64_t *tb, int kb, int64_t *best_tour) {
    int64_t best_cost = INF_COST;
    int64_t cand[MAX_N];
    for (int ia = 0; ia < ka; ia++) {
        for (int ib = 0; ib < kb; ib++) {
            for (int dir = 0; dir < 2; dir++) {
                int p = 0;
                for (int t = 0; t < ka; t++) {
                    cand[p++] = ta[(ia + t) % ka];
                }
                for (int t = 0; t < kb; t++) {
                    int idx = (dir == 0) ? ((ib + t) % kb) : ((ib + kb - t) % kb);
                    cand[p++] = tb[idx];
                }
                int64_t cost = tour_length(dist, n, cand);
                if (cost < best_cost) {
                    best_cost = cost;
                    for (int i = 0; i < n; i++) best_tour[i] = cand[i];
                }
            }
        }
    }
    /* Deterministic 2-opt polish. */
    int improved = 1;
    while (improved) {
        improved = 0;
        for (int i = 0; i < n - 1 && !improved; i++) {
            for (int j = i + 2; j < n && !improved; j++) {
                if (i == 0 && j == n - 1) continue;
                int64_t a = best_tour[i];
                int64_t b = best_tour[i + 1];
                int64_t c = best_tour[j];
                int64_t d = best_tour[(j + 1) % n];
                int64_t old_e = dist[a * n + b] + dist[c * n + d];
                int64_t new_e = dist[a * n + c] + dist[b * n + d];
                if (new_e < old_e) {
                    int l = i + 1;
                    int r = j;
                    while (l < r) {
                        int64_t tmp = best_tour[l];
                        best_tour[l] = best_tour[r];
                        best_tour[r] = tmp;
                        l++;
                        r--;
                    }
                    best_cost = best_cost - old_e + new_e;
                    improved = 1;
                }
            }
        }
    }
    /* Normalize so tour[0] == 0. */
    int zpos = 0;
    for (int i = 0; i < n; i++) {
        if (best_tour[i] == 0) {
            zpos = i;
            break;
        }
    }
    for (int i = 0; i < n; i++) {
        cand[i] = best_tour[(zpos + i) % n];
    }
    for (int i = 0; i < n; i++) {
        best_tour[i] = cand[i];
    }
    return best_cost;
}

/* Row + Column matrix reduction lower bound for remaining tour from cur through unvisited to 0. */
static int64_t lb_row_col_reduce(const int64_t *dist, int n, int cur, int vis) {
    if (vis == (1 << n) - 1) return dist[cur * n + 0];
    int64_t rmin[MAX_N];
    for (int i = 0; i < n; i++) rmin[i] = 0;
    int64_t red = 0;
    /* Row cur: can go to any unvisited v. */
    int64_t mn_cur = INF_COST;
    for (int v = 1; v < n; v++) {
        if ((vis & (1 << v)) == 0) {
            int64_t d = dist[cur * n + v];
            if (d < mn_cur) mn_cur = d;
        }
    }
    rmin[cur] = mn_cur;
    red += mn_cur;
    /* Each unvisited row u: can go to any other unvisited v or back to 0. */
    for (int u = 1; u < n; u++) {
        if ((vis & (1 << u)) != 0) continue;
        int64_t mn = dist[u * n + 0];
        for (int v = 1; v < n; v++) {
            if (v != u && (vis & (1 << v)) == 0) {
                int64_t d = dist[u * n + v];
                if (d < mn) mn = d;
            }
        }
        rmin[u] = mn;
        red += mn;
    }
    /* Column 0: incoming from any unvisited u. */
    int64_t cm0 = INF_COST;
    for (int u = 1; u < n; u++) {
        if ((vis & (1 << u)) == 0) {
            int64_t d = dist[u * n + 0] - rmin[u];
            if (d < cm0) cm0 = d;
        }
    }
    red += cm0;
    /* Each unvisited column v: incoming from cur or any other unvisited u. */
    for (int v = 1; v < n; v++) {
        if ((vis & (1 << v)) != 0) continue;
        int64_t cm = dist[cur * n + v] - rmin[cur];
        for (int u = 1; u < n; u++) {
            if (u != v && (vis & (1 << u)) == 0) {
                int64_t d = dist[u * n + v] - rmin[u];
                if (d < cm) cm = d;
            }
        }
        red += cm;
    }
    return red;
}

/* 1-Tree / Prim MST lower bound for remaining tour from cur through unvisited to 0. */
static int64_t lb_one_tree(const int64_t *dist, int n, int cur, int vis) {
    int rem[MAX_N];
    int m = 0;
    for (int v = 1; v < n; v++) {
        if ((vis & (1 << v)) == 0) rem[m++] = v;
    }
    if (m == 0) return dist[cur * n + 0];
    if (m == 1) return dist[cur * n + rem[0]] + dist[rem[0] * n + 0];

    /* Prim's MST on rem[0..m-1]. */
    int64_t key[MAX_N];
    int in_mst[MAX_N];
    for (int i = 0; i < m; i++) {
        key[i] = INF_COST;
        in_mst[i] = 0;
    }
    key[0] = 0;
    int64_t mst_cost = 0;
    for (int step = 0; step < m; step++) {
        int best_i = -1;
        int64_t best_k = INF_COST;
        for (int i = 0; i < m; i++) {
            if (!in_mst[i] && key[i] < best_k) {
                best_k = key[i];
                best_i = i;
            }
        }
        in_mst[best_i] = 1;
        mst_cost += best_k;
        int u = rem[best_i];
        for (int j = 0; j < m; j++) {
            if (!in_mst[j]) {
                int64_t d = dist[u * n + rem[j]];
                if (d < key[j]) key[j] = d;
            }
        }
    }

    if (cur == 0) {
        /* Root 1-tree: two shortest distinct edges incident to vertex 0. */
        int64_t e1 = INF_COST;
        int64_t e2 = INF_COST;
        for (int i = 0; i < m; i++) {
            int64_t d = dist[0 * n + rem[i]];
            if (d < e1) {
                e2 = e1;
                e1 = d;
            } else if (d < e2) {
                e2 = d;
            }
        }
        return mst_cost + e1 + e2;
    }
    int64_t min_out = INF_COST;
    int64_t min_ret = INF_COST;
    for (int i = 0; i < m; i++) {
        int64_t d_out = dist[cur * n + rem[i]];
        int64_t d_ret = dist[rem[i] * n + 0];
        if (d_out < min_out) min_out = d_out;
        if (d_ret < min_ret) min_ret = d_ret;
    }
    return mst_cost + min_out + min_ret;
}

static TspResult solve_instance(int n, int64_t seed0) {
    int64_t xs[MAX_N];
    int64_t ys[MAX_N];
    int64_t dist[MAX_N * MAX_N];
    gen_metric_graph(n, seed0, xs, ys, dist);

    /* Partition cities by x-coordinate into two spatial sub-clusters. */
    int64_t order[MAX_N];
    for (int i = 0; i < n; i++) order[i] = i;
    for (int i = 1; i < n; i++) {
        int64_t key = order[i];
        int j = i - 1;
        while (j >= 0 && (xs[order[j]] > xs[key] || (xs[order[j]] == xs[key] && order[j] > key))) {
            order[j + 1] = order[j];
            j--;
        }
        order[j + 1] = key;
    }
    int ka = n / 2;
    int kb = n - ka;
    int64_t ca[MAX_N], cb[MAX_N], ta[MAX_N], tb[MAX_N];
    for (int i = 0; i < ka; i++) ca[i] = order[i];
    for (int i = 0; i < kb; i++) cb[i] = order[ka + i];

    int64_t hk_a = held_karp_sub(dist, n, ca, ka, ta);
    int64_t hk_b = held_karp_sub(dist, n, cb, kb, tb);

    TspResult res;
    memset(&res, 0, sizeof(res));
    res.hk_sub_sum = hk_a + hk_b;
    res.ub_init = stitch_and_2opt(dist, n, ta, ka, tb, kb, res.tour);
    res.opt_len = res.ub_init;

    int64_t r_rc = lb_row_col_reduce(dist, n, 0, 1);
    int64_t r_1t = lb_one_tree(dist, n, 0, 1);
    res.root_lb = (r_rc > r_1t) ? r_rc : r_1t;

    if (res.root_lb >= res.opt_len) {
        return res;
    }

    /* Iterative DFS Branch-and-Bound with explicit frame stack. */
    int64_t st_cur[MAX_STACK];
    int64_t st_vis[MAX_STACK];
    int64_t st_depth[MAX_STACK];
    int64_t st_cost[MAX_STACK];
    int64_t st_lb[MAX_STACK];
    int64_t path[MAX_N];
    int top = 0;

    st_cur[top] = 0;
    st_vis[top] = 1;
    st_depth[top] = 0;
    st_cost[top] = 0;
    st_lb[top] = res.root_lb;
    top++;

    while (top > 0) {
        top--;
        int cur = (int)st_cur[top];
        int vis = (int)st_vis[top];
        int depth = (int)st_depth[top];
        int64_t cost = st_cost[top];
        int64_t node_lb = st_lb[top];

        if (node_lb >= res.opt_len) continue;
        path[depth] = cur;
        res.nodes++;

        if (depth == n - 2) {
            for (int v = 1; v < n; v++) {
                if ((vis & (1 << v)) != 0) continue;
                if (path[1] > v) continue;
                int64_t total = cost + dist[cur * n + v] + dist[v * n + 0];
                if (total < res.opt_len) {
                    res.opt_len = total;
                    for (int i = 0; i <= depth; i++) res.tour[i] = path[i];
                    res.tour[n - 1] = v;
                }
            }
            continue;
        }

        /* Evaluate all unvisited children with max(row-col, 1-tree) LB. */
        int64_t ch_v[MAX_N];
        int64_t ch_cost[MAX_N];
        int64_t ch_lb[MAX_N];
        int n_ch = 0;
        for (int v = 1; v < n; v++) {
            if ((vis & (1 << v)) != 0) continue;
            int nvis = vis | (1 << v);
            int64_t ncost = cost + dist[cur * n + v];
            if (ncost >= res.opt_len) {
                res.pruned_rc++;
                continue;
            }
            int64_t lb1 = ncost + lb_row_col_reduce(dist, n, v, nvis);
            if (lb1 >= res.opt_len) {
                res.pruned_rc++;
                continue;
            }
            int64_t lb2 = ncost + lb_one_tree(dist, n, v, nvis);
            if (lb2 >= res.opt_len) {
                res.pruned_1t++;
                continue;
            }
            int64_t lb = (lb1 > lb2) ? lb1 : lb2;
            ch_v[n_ch] = v;
            ch_cost[n_ch] = ncost;
            ch_lb[n_ch] = lb;
            n_ch++;
        }

        /* Insertion sort children by descending LB so lowest LB is popped first. */
        for (int i = 1; i < n_ch; i++) {
            int64_t kv = ch_v[i], kc = ch_cost[i], kl = ch_lb[i];
            int j = i - 1;
            while (j >= 0 && (ch_lb[j] < kl || (ch_lb[j] == kl && ch_v[j] < kv))) {
                ch_v[j + 1] = ch_v[j];
                ch_cost[j + 1] = ch_cost[j];
                ch_lb[j + 1] = ch_lb[j];
                j--;
            }
            ch_v[j + 1] = kv;
            ch_cost[j + 1] = kc;
            ch_lb[j + 1] = kl;
        }

        for (int i = 0; i < n_ch; i++) {
            st_cur[top] = ch_v[i];
            st_vis[top] = vis | (1 << (int)ch_v[i]);
            st_depth[top] = depth + 1;
            st_cost[top] = ch_cost[i];
            st_lb[top] = ch_lb[i];
            top++;
        }
    }
    return res;
}

static int verify_tour(int n, int64_t seed0, const int64_t *tour, int64_t expected_len) {
    int64_t xs[MAX_N], ys[MAX_N], dist[MAX_N * MAX_N];
    gen_metric_graph(n, seed0, xs, ys, dist);
    if (tour[0] != 0) return 0;
    int mask = 0;
    for (int i = 0; i < n; i++) {
        if (tour[i] < 0 || tour[i] >= n) return 0;
        mask |= (1 << (int)tour[i]);
    }
    if (mask != (1 << n) - 1) return 0;
    return tour_length(dist, n, tour) == expected_len;
}

int main(int argc, char **argv) {
    int64_t scale = ((argc > 1) ? parse_pos_int(argv[1], 1) : 1) & 1048575;
    int64_t total_inst = scale * INST_PER_SCALE;

    int64_t sum_opt = 0;
    int64_t sum_hk_sub = 0;
    int64_t sum_ub = 0;
    int64_t sum_root_lb = 0;
    int64_t sum_nodes = 0;
    int64_t sum_pruned_rc = 0;
    int64_t sum_pruned_1t = 0;
    int64_t exact_ok = 0;
    int64_t tour_ok = 0;
    uint64_t h = 0xcbf29ce484222325ULL;

    for (int64_t r = 0; r < total_inst; r++) {
        int64_t seed0 = (135792468LL + r * 2654435761LL) & 2147483647LL;
        TspResult res = solve_instance(MAIN_N, seed0);
        sum_opt += res.opt_len;
        sum_hk_sub += res.hk_sub_sum;
        sum_ub += res.ub_init;
        sum_root_lb += res.root_lb;
        sum_nodes += res.nodes;
        sum_pruned_rc += res.pruned_rc;
        sum_pruned_1t += res.pruned_1t;
        if (verify_tour(MAIN_N, seed0, res.tour, res.opt_len)) tour_ok++;

        h = fnv_i64(h, res.opt_len);
        h = fnv_i64(h, res.hk_sub_sum);
        h = fnv_i64(h, res.ub_init);
        h = fnv_i64(h, res.root_lb);
        h = fnv_i64(h, res.nodes);
        for (int i = 0; i < MAIN_N; i++) h = fnv_i64(h, res.tour[i]);

        /* Exact optimality cross-check: Held-Karp vs Branch-and-Bound on CHECK_N graph. */
        int64_t chk_seed = (seed0 + 987654321LL) & 2147483647LL;
        TspResult chk_bb = solve_instance(CHECK_N, chk_seed);
        int64_t cxs[MAX_N], cys[MAX_N], cdist[MAX_N * MAX_N], cnodes[MAX_N], ctour[MAX_N];
        gen_metric_graph(CHECK_N, chk_seed, cxs, cys, cdist);
        for (int i = 0; i < CHECK_N; i++) cnodes[i] = i;
        int64_t chk_hk = held_karp_sub(cdist, CHECK_N, cnodes, CHECK_N, ctour);
        if (chk_bb.opt_len == chk_hk) exact_ok++;
        h = fnv_i64(h, chk_hk);
    }

    printf("opt_branch_bound_tsp scale=%" PRId64 " instances=%" PRId64
           " n=%d check_n=%d\n",
           scale, total_inst, MAIN_N, CHECK_N);
    printf("tours opt_sum=%" PRId64 " hk_sub_sum=%" PRId64 " ub_init_sum=%" PRId64
           " root_lb_sum=%" PRId64 "\n",
           sum_opt, sum_hk_sub, sum_ub, sum_root_lb);
    printf("search nodes=%" PRId64 " pruned_rc=%" PRId64 " pruned_1t=%" PRId64 "\n",
           sum_nodes, sum_pruned_rc, sum_pruned_1t);
    printf("verify tour_ok=%" PRId64 "/%" PRId64 " hk_exact_ok=%" PRId64 "/%" PRId64
           " fnv64=%016" PRIx64 "\n",
           tour_ok, total_inst, exact_ok, total_inst, h);
    return 0;
}
