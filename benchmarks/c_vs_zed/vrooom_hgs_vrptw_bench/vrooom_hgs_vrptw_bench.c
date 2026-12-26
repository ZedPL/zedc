/* VROOOM Hybrid Genetic Search (HGS) + Prins Linear Split DP + 2-opt* / Or-opt / CROSS-exchange
 * VRPTW Route Optimizer Benchmark (C99 Reference).
 * Pure deterministic integer computation, bit-exact 64-bit FNV-1a parity with Pure-Zed counterpart.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define N_CUST 36
#define N_NODES 37
#define CAP 120
#define HORIZON 24000
#define VEH_FIXED 1500
#define MAX_ROUTES 24
#define ROUTE_STRIDE 36
#define POP_SIZE 12
#define MAX_VND_PASSES 8
#define INF_COST 1000000000000LL

typedef struct {
    int64_t x[N_NODES];
    int64_t y[N_NODES];
    int64_t dem[N_NODES];
    int64_t ready[N_NODES];
    int64_t due[N_NODES];
    int64_t svc[N_NODES];
    int64_t dist[N_NODES * N_NODES];
} Inst;

typedef struct {
    int64_t cost;
    int64_t dist;
    int64_t cap_v;
    int64_t tw_v;
} RouteEval;

typedef struct {
    int64_t rt[MAX_ROUTES * ROUTE_STRIDE];
    int64_t rlen[MAX_ROUTES];
    int64_t rcost[MAX_ROUTES];
    int64_t rdist[MAX_ROUTES];
    int64_t rfeas[MAX_ROUTES];
    int64_t nr;
    int64_t total_cost;
    int64_t total_dist;
    int64_t feas;
} Sol;

typedef struct {
    int64_t tours[POP_SIZE * N_CUST];
    int64_t cost[POP_SIZE];
    int64_t dist[POP_SIZE];
    int64_t feas[POP_SIZE];
    int64_t nroutes[POP_SIZE];
    int64_t best_tour[N_CUST];
    int64_t best_cost;
    int64_t best_dist;
    int64_t best_routes;
    int64_t pen_cap;
    int64_t pen_tw;
    int64_t rng;
    int64_t st_splits;
    int64_t st_or_opt;
    int64_t st_two_opt_star;
    int64_t st_cross;
    int64_t st_feas_ch;
    uint64_t h;
} HgsState;

static int64_t lcg_next(int64_t s) {
    return (s * 1664525LL + 1013904223LL) & 2147483647LL;
}

static int64_t lcg_range(int64_t s, int64_t n) {
    int64_t v = (s >> 16) & 32767LL;
    return v - (v / n) * n;
}

static int64_t isqrt_i64(int64_t n) {
    if (n <= 0) return 0;
    int64_t x = 16384;
    for (int i = 0; i < 20; i++) {
        int64_t nx = (x + n / x) / 2;
        if (nx < x) x = nx;
    }
    return x;
}

static int64_t iabs_i64(int64_t v) {
    return v < 0 ? -v : v;
}

static int64_t iclamp(int64_t v, int64_t lo, int64_t hi) {
    if (v < lo) return lo;
    if (v > hi) return hi;
    return v;
}

static uint64_t fnv64_step(uint64_t h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h ^= (uv >> (k * 8)) & 255ULL;
        h *= 1099511628211ULL;
    }
    return h;
}

static int64_t pseudo_angle(int64_t dx, int64_t dy) {
    int64_t ax = iabs_i64(dx);
    int64_t ay = iabs_i64(dy);
    int64_t denom = ax + ay;
    if (denom == 0) return 0;
    if (dx >= 0 && dy >= 0) return (ay * 10000LL) / denom;
    if (dx < 0 && dy >= 0) return 10000LL + (ax * 10000LL) / denom;
    if (dx < 0 && dy < 0) return 20000LL + (ay * 10000LL) / denom;
    return 30000LL + (ax * 10000LL) / denom;
}

static void build_instance(Inst *inst) {
    int64_t cx[6] = {2000, 8000, 2200, 7800, 5000, 5000};
    int64_t cy[6] = {2200, 2400, 7800, 7600, 1600, 8400};
    inst->x[0] = 5000;
    inst->y[0] = 5000;
    inst->dem[0] = 0;
    inst->ready[0] = 0;
    inst->due[0] = HORIZON;
    inst->svc[0] = 0;

    int64_t rng = 123456789LL;
    for (int i = 1; i <= N_CUST; i++) {
        rng = lcg_next(rng);
        int64_t r1 = lcg_range(rng, 2401) - 1200;
        rng = lcg_next(rng);
        int64_t r2 = lcg_range(rng, 2401) - 1200;
        if (i <= 24) {
            int c = (i - 1) % 6;
            inst->x[i] = iclamp(cx[c] + r1, 200, 9800);
            inst->y[i] = iclamp(cy[c] + r2, 200, 9800);
        } else {
            rng = lcg_next(rng);
            inst->x[i] = 200 + lcg_range(rng, 9601);
            rng = lcg_next(rng);
            inst->y[i] = 200 + lcg_range(rng, 9601);
        }
        rng = lcg_next(rng);
        inst->dem[i] = 8 + lcg_range(rng, 21);
        rng = lcg_next(rng);
        inst->svc[i] = 200 + lcg_range(rng, 401);
    }

    for (int i = 0; i < N_NODES; i++) {
        for (int j = 0; j < N_NODES; j++) {
            int64_t dx = inst->x[i] - inst->x[j];
            int64_t dy = inst->y[i] - inst->y[j];
            inst->dist[i * N_NODES + j] = isqrt_i64(dx * dx + dy * dy);
        }
    }

    for (int i = 1; i <= N_CUST; i++) {
        int64_t d0 = inst->dist[i];
        int64_t max_r = HORIZON - d0 - inst->svc[i] - 3600;
        int64_t span = max_r - d0;
        if (span < 100) span = 100;
        rng = lcg_next(rng);
        int64_t rdy = d0 + lcg_range(rng, span);
        rng = lcg_next(rng);
        int64_t wid = 2400 + lcg_range(rng, 3201);
        int64_t du = rdy + wid;
        int64_t max_d = HORIZON - d0 - inst->svc[i];
        if (du > max_d) du = max_d;
        inst->ready[i] = rdy;
        inst->due[i] = du;
    }
}

static RouteEval eval_seq(
    const Inst *inst,
    const int64_t *seq,
    int64_t off,
    int64_t len,
    int64_t pen_cap,
    int64_t pen_tw
) {
    RouteEval ev = {0, 0, 0, 0};
    if (len <= 0) return ev;
    int64_t prev = 0;
    int64_t t = 0;
    int64_t load = 0;
    int64_t dist = 0;
    int64_t tw_v = 0;
    for (int64_t k = 0; k < len; k++) {
        int64_t v = seq[off + k];
        int64_t d = inst->dist[prev * N_NODES + v];
        dist += d;
        int64_t arr = t + d;
        if (arr > inst->due[v]) {
            tw_v += arr - inst->due[v];
        }
        int64_t start = arr < inst->ready[v] ? inst->ready[v] : arr;
        t = start + inst->svc[v];
        load += inst->dem[v];
        prev = v;
    }
    int64_t dret = inst->dist[prev * N_NODES];
    dist += dret;
    int64_t tret = t + dret;
    if (tret > inst->due[0]) {
        tw_v += tret - inst->due[0];
    }
    int64_t cap_v = load > CAP ? (load - CAP) : 0;
    ev.dist = dist;
    ev.cap_v = cap_v;
    ev.tw_v = tw_v;
    ev.cost = dist + VEH_FIXED + cap_v * pen_cap + tw_v * pen_tw;
    return ev;
}

static void recompute_sol_totals(Sol *sol) {
    int64_t tc = 0;
    int64_t td = 0;
    int64_t fe = 1;
    for (int64_t r = 0; r < sol->nr; r++) {
        tc += sol->rcost[r];
        td += sol->rdist[r];
        if (sol->rfeas[r] == 0) fe = 0;
    }
    sol->total_cost = tc;
    sol->total_dist = td;
    sol->feas = fe;
}

static void prins_split(
    const Inst *inst,
    const int64_t *tour,
    int64_t pen_cap,
    int64_t pen_tw,
    Sol *sol
) {
    int64_t dp[N_CUST + 1];
    int64_t pred[N_CUST + 1];
    for (int i = 0; i <= N_CUST; i++) {
        dp[i] = INF_COST;
        pred[i] = 0;
    }
    dp[0] = 0;

    for (int i = 0; i < N_CUST; i++) {
        int64_t base = dp[i];
        if (base >= INF_COST) continue;
        int64_t prev = 0;
        int64_t t = 0;
        int64_t load = 0;
        int64_t dist = 0;
        int64_t tw_v = 0;
        int64_t lim = i + 16;
        if (lim > N_CUST) lim = N_CUST;
        for (int j = i; j < lim; j++) {
            int64_t v = tour[j];
            int64_t d = inst->dist[prev * N_NODES + v];
            dist += d;
            int64_t arr = t + d;
            if (arr > inst->due[v]) {
                tw_v += arr - inst->due[v];
            }
            int64_t start = arr < inst->ready[v] ? inst->ready[v] : arr;
            t = start + inst->svc[v];
            load += inst->dem[v];
            prev = v;

            int64_t dret = inst->dist[v * N_NODES];
            int64_t tret = t + dret;
            int64_t ret_tw = tret > inst->due[0] ? (tret - inst->due[0]) : 0;
            int64_t cap_v = load > CAP ? (load - CAP) : 0;
            int64_t c = dist + dret + VEH_FIXED + cap_v * pen_cap + (tw_v + ret_tw) * pen_tw;
            if (base + c < dp[j + 1]) {
                dp[j + 1] = base + c;
                pred[j + 1] = i;
            }
            if (load > CAP + 48 || tw_v + ret_tw > 6000) {
                break;
            }
        }
    }

    int64_t ends[MAX_ROUTES];
    int64_t starts[MAX_ROUTES];
    int64_t cnt = 0;
    int64_t cur = N_CUST;
    while (cur > 0 && cnt < MAX_ROUTES) {
        int64_t p = pred[cur];
        starts[cnt] = p;
        ends[cnt] = cur;
        cnt++;
        cur = p;
    }

    sol->nr = cnt;
    for (int64_t r = 0; r < cnt; r++) {
        int64_t idx = cnt - 1 - r;
        int64_t s = starts[idx];
        int64_t e = ends[idx];
        int64_t len = e - s;
        sol->rlen[r] = len;
        for (int64_t k = 0; k < len; k++) {
            sol->rt[r * ROUTE_STRIDE + k] = tour[s + k];
        }
        RouteEval ev = eval_seq(inst, sol->rt, r * ROUTE_STRIDE, len, pen_cap, pen_tw);
        sol->rcost[r] = ev.cost;
        sol->rdist[r] = ev.dist;
        sol->rfeas[r] = (ev.cap_v == 0 && ev.tw_v == 0) ? 1 : 0;
    }
    recompute_sol_totals(sol);
}

static int64_t ls_or_opt(const Inst *inst, Sol *sol, int64_t pen_cap, int64_t pen_tw) {
    int64_t moved = 0;
    int64_t tmp[ROUTE_STRIDE];
    for (int64_t r = 0; r < sol->nr; r++) {
        int64_t len = sol->rlen[r];
        if (len < 2) continue;
        int64_t base = r * ROUTE_STRIDE;
        int64_t best_c = sol->rcost[r];
        int64_t best_k = 0;
        int64_t best_i = -1;
        int64_t best_p = -1;
        int64_t best_d = sol->rdist[r];
        int64_t best_f = sol->rfeas[r];

        for (int64_t k = 1; k <= 3; k++) {
            if (k >= len) break;
            for (int64_t i = 0; i <= len - k; i++) {
                int64_t rem = len - k;
                for (int64_t pos = 0; pos <= rem; pos++) {
                    if (pos == i) continue;
                    int64_t w = 0;
                    for (int64_t u = 0; u < len; u++) {
                        if (u >= i && u < i + k) continue;
                        if (w == pos) {
                            for (int64_t c = 0; c < k; c++) {
                                tmp[w++] = sol->rt[base + i + c];
                            }
                        }
                        tmp[w++] = sol->rt[base + u];
                    }
                    if (w == pos) {
                        for (int64_t c = 0; c < k; c++) {
                            tmp[w++] = sol->rt[base + i + c];
                        }
                    }
                    RouteEval ev = eval_seq(inst, tmp, 0, len, pen_cap, pen_tw);
                    if (ev.cost < best_c) {
                        best_c = ev.cost;
                        best_d = ev.dist;
                        best_f = (ev.cap_v == 0 && ev.tw_v == 0) ? 1 : 0;
                        best_k = k;
                        best_i = i;
                        best_p = pos;
                    }
                }
            }
        }

        if (best_i >= 0) {
            int64_t w = 0;
            for (int64_t u = 0; u < len; u++) {
                if (u >= best_i && u < best_i + best_k) continue;
                if (w == best_p) {
                    for (int64_t c = 0; c < best_k; c++) {
                        tmp[w++] = sol->rt[base + best_i + c];
                    }
                }
                tmp[w++] = sol->rt[base + u];
            }
            if (w == best_p) {
                for (int64_t c = 0; c < best_k; c++) {
                    tmp[w++] = sol->rt[base + best_i + c];
                }
            }
            for (int64_t u = 0; u < len; u++) {
                sol->rt[base + u] = tmp[u];
            }
            sol->rcost[r] = best_c;
            sol->rdist[r] = best_d;
            sol->rfeas[r] = best_f;
            moved++;
        }
    }
    if (moved > 0) recompute_sol_totals(sol);
    return moved;
}

static int64_t ls_two_opt_star(const Inst *inst, Sol *sol, int64_t pen_cap, int64_t pen_tw) {
    int64_t tmp1[ROUTE_STRIDE];
    int64_t tmp2[ROUTE_STRIDE];
    int64_t best_gain = 0;
    int64_t br1 = -1, br2 = -1, bi = -1, bj = -1;
    RouteEval bev1 = {0, 0, 0, 0}, bev2 = {0, 0, 0, 0};

    for (int64_t r1 = 0; r1 < sol->nr; r1++) {
        int64_t l1 = sol->rlen[r1];
        if (l1 == 0) continue;
        for (int64_t r2 = r1 + 1; r2 < sol->nr; r2++) {
            int64_t l2 = sol->rlen[r2];
            if (l2 == 0) continue;
            int64_t old_sum = sol->rcost[r1] + sol->rcost[r2];
            for (int64_t i = 0; i <= l1; i++) {
                for (int64_t j = 0; j <= l2; j++) {
                    if (i == 0 && j == 0) continue;
                    if (i == l1 && j == l2) continue;
                    int64_t nl1 = i + (l2 - j);
                    int64_t nl2 = j + (l1 - i);
                    if (nl1 > ROUTE_STRIDE || nl2 > ROUTE_STRIDE) continue;
                    for (int64_t k = 0; k < i; k++) tmp1[k] = sol->rt[r1 * ROUTE_STRIDE + k];
                    for (int64_t k = j; k < l2; k++) tmp1[i + (k - j)] = sol->rt[r2 * ROUTE_STRIDE + k];
                    for (int64_t k = 0; k < j; k++) tmp2[k] = sol->rt[r2 * ROUTE_STRIDE + k];
                    for (int64_t k = i; k < l1; k++) tmp2[j + (k - i)] = sol->rt[r1 * ROUTE_STRIDE + k];
                    RouteEval e1 = eval_seq(inst, tmp1, 0, nl1, pen_cap, pen_tw);
                    RouteEval e2 = eval_seq(inst, tmp2, 0, nl2, pen_cap, pen_tw);
                    int64_t gain = old_sum - (e1.cost + e2.cost);
                    if (gain > best_gain) {
                        best_gain = gain;
                        br1 = r1;
                        br2 = r2;
                        bi = i;
                        bj = j;
                        bev1 = e1;
                        bev2 = e2;
                    }
                }
            }
        }
    }

    if (br1 < 0) return 0;
    int64_t l1 = sol->rlen[br1];
    int64_t l2 = sol->rlen[br2];
    int64_t nl1 = bi + (l2 - bj);
    int64_t nl2 = bj + (l1 - bi);
    for (int64_t k = 0; k < bi; k++) tmp1[k] = sol->rt[br1 * ROUTE_STRIDE + k];
    for (int64_t k = bj; k < l2; k++) tmp1[bi + (k - bj)] = sol->rt[br2 * ROUTE_STRIDE + k];
    for (int64_t k = 0; k < bj; k++) tmp2[k] = sol->rt[br2 * ROUTE_STRIDE + k];
    for (int64_t k = bi; k < l1; k++) tmp2[bj + (k - bi)] = sol->rt[br1 * ROUTE_STRIDE + k];
    for (int64_t k = 0; k < nl1; k++) sol->rt[br1 * ROUTE_STRIDE + k] = tmp1[k];
    for (int64_t k = 0; k < nl2; k++) sol->rt[br2 * ROUTE_STRIDE + k] = tmp2[k];
    sol->rlen[br1] = nl1;
    sol->rlen[br2] = nl2;
    sol->rcost[br1] = bev1.cost;
    sol->rdist[br1] = bev1.dist;
    sol->rfeas[br1] = (bev1.cap_v == 0 && bev1.tw_v == 0) ? 1 : 0;
    sol->rcost[br2] = bev2.cost;
    sol->rdist[br2] = bev2.dist;
    sol->rfeas[br2] = (bev2.cap_v == 0 && bev2.tw_v == 0) ? 1 : 0;
    recompute_sol_totals(sol);
    return 1;
}

static int64_t ls_cross_exchange(const Inst *inst, Sol *sol, int64_t pen_cap, int64_t pen_tw) {
    int64_t tmp1[ROUTE_STRIDE];
    int64_t tmp2[ROUTE_STRIDE];
    int64_t best_gain = 0;
    int64_t br1 = -1, br2 = -1, bi = -1, bj = -1, bk1 = 0, bk2 = 0;
    RouteEval bev1 = {0, 0, 0, 0}, bev2 = {0, 0, 0, 0};

    for (int64_t r1 = 0; r1 < sol->nr; r1++) {
        int64_t l1 = sol->rlen[r1];
        if (l1 == 0) continue;
        for (int64_t r2 = 0; r2 < sol->nr; r2++) {
            if (r1 == r2) continue;
            int64_t l2 = sol->rlen[r2];
            if (l2 == 0) continue;
            int64_t old_sum = sol->rcost[r1] + sol->rcost[r2];
            for (int64_t k1 = 1; k1 <= 2; k1++) {
                if (k1 > l1) break;
                for (int64_t k2 = 0; k2 <= 2; k2++) {
                    if (k2 > l2) break;
                    if (k1 == k2 && r1 > r2) continue;
                    int64_t nl1 = l1 - k1 + k2;
                    int64_t nl2 = l2 - k2 + k1;
                    if (nl1 > ROUTE_STRIDE || nl2 > ROUTE_STRIDE) continue;
                    for (int64_t i = 0; i <= l1 - k1; i++) {
                        for (int64_t j = 0; j <= l2 - k2; j++) {
                            int64_t w1 = 0;
                            for (int64_t u = 0; u < i; u++) tmp1[w1++] = sol->rt[r1 * ROUTE_STRIDE + u];
                            for (int64_t u = 0; u < k2; u++) tmp1[w1++] = sol->rt[r2 * ROUTE_STRIDE + j + u];
                            for (int64_t u = i + k1; u < l1; u++) tmp1[w1++] = sol->rt[r1 * ROUTE_STRIDE + u];

                            int64_t w2 = 0;
                            for (int64_t u = 0; u < j; u++) tmp2[w2++] = sol->rt[r2 * ROUTE_STRIDE + u];
                            for (int64_t u = 0; u < k1; u++) tmp2[w2++] = sol->rt[r1 * ROUTE_STRIDE + i + u];
                            for (int64_t u = j + k2; u < l2; u++) tmp2[w2++] = sol->rt[r2 * ROUTE_STRIDE + u];

                            RouteEval e1 = eval_seq(inst, tmp1, 0, nl1, pen_cap, pen_tw);
                            RouteEval e2 = eval_seq(inst, tmp2, 0, nl2, pen_cap, pen_tw);
                            int64_t gain = old_sum - (e1.cost + e2.cost);
                            if (gain > best_gain) {
                                best_gain = gain;
                                br1 = r1;
                                br2 = r2;
                                bi = i;
                                bj = j;
                                bk1 = k1;
                                bk2 = k2;
                                bev1 = e1;
                                bev2 = e2;
                            }
                        }
                    }
                }
            }
        }
    }

    if (br1 < 0) return 0;
    int64_t l1 = sol->rlen[br1];
    int64_t l2 = sol->rlen[br2];
    int64_t nl1 = l1 - bk1 + bk2;
    int64_t nl2 = l2 - bk2 + bk1;
    int64_t w1 = 0;
    for (int64_t u = 0; u < bi; u++) tmp1[w1++] = sol->rt[br1 * ROUTE_STRIDE + u];
    for (int64_t u = 0; u < bk2; u++) tmp1[w1++] = sol->rt[br2 * ROUTE_STRIDE + bj + u];
    for (int64_t u = bi + bk1; u < l1; u++) tmp1[w1++] = sol->rt[br1 * ROUTE_STRIDE + u];

    int64_t w2 = 0;
    for (int64_t u = 0; u < bj; u++) tmp2[w2++] = sol->rt[br2 * ROUTE_STRIDE + u];
    for (int64_t u = 0; u < bk1; u++) tmp2[w2++] = sol->rt[br1 * ROUTE_STRIDE + bi + u];
    for (int64_t u = bj + bk2; u < l2; u++) tmp2[w2++] = sol->rt[br2 * ROUTE_STRIDE + u];

    for (int64_t k = 0; k < nl1; k++) sol->rt[br1 * ROUTE_STRIDE + k] = tmp1[k];
    for (int64_t k = 0; k < nl2; k++) sol->rt[br2 * ROUTE_STRIDE + k] = tmp2[k];
    sol->rlen[br1] = nl1;
    sol->rlen[br2] = nl2;
    sol->rcost[br1] = bev1.cost;
    sol->rdist[br1] = bev1.dist;
    sol->rfeas[br1] = (bev1.cap_v == 0 && bev1.tw_v == 0) ? 1 : 0;
    sol->rcost[br2] = bev2.cost;
    sol->rdist[br2] = bev2.dist;
    sol->rfeas[br2] = (bev2.cap_v == 0 && bev2.tw_v == 0) ? 1 : 0;
    recompute_sol_totals(sol);
    return 1;
}

static void compact_and_flatten(Sol *sol, int64_t *tour) {
    int64_t pos = 0;
    int64_t nr_active = 0;
    for (int64_t r = 0; r < sol->nr; r++) {
        int64_t len = sol->rlen[r];
        if (len > 0) {
            nr_active++;
            for (int64_t k = 0; k < len; k++) {
                tour[pos++] = sol->rt[r * ROUTE_STRIDE + k];
            }
        }
    }
    sol->nr = nr_active;
}

static void educate_tour(const Inst *inst, HgsState *st, int64_t *tour, Sol *sol) {
    prins_split(inst, tour, st->pen_cap, st->pen_tw, sol);
    st->st_splits++;
    for (int64_t pass = 0; pass < MAX_VND_PASSES; pass++) {
        int64_t m1 = ls_or_opt(inst, sol, st->pen_cap, st->pen_tw);
        st->st_or_opt += m1;
        int64_t m2 = ls_two_opt_star(inst, sol, st->pen_cap, st->pen_tw);
        st->st_two_opt_star += m2;
        int64_t m3 = ls_cross_exchange(inst, sol, st->pen_cap, st->pen_tw);
        st->st_cross += m3;
        if (m1 + m2 + m3 == 0) break;
    }
    compact_and_flatten(sol, tour);
}

static int64_t broken_pairs_dist(const int64_t *a, const int64_t *b) {
    int64_t nxt[N_NODES];
    for (int i = 0; i < N_NODES; i++) nxt[i] = -1;
    for (int i = 0; i < N_CUST - 1; i++) {
        nxt[b[i]] = b[i + 1];
    }
    int64_t broken = 0;
    for (int i = 0; i < N_CUST - 1; i++) {
        if (nxt[a[i]] != a[i + 1]) broken++;
    }
    return broken;
}

static void order_crossover(
    const int64_t *p1,
    const int64_t *p2,
    int64_t c1,
    int64_t c2,
    int64_t *child
) {
    int64_t used[N_NODES];
    for (int i = 0; i < N_NODES; i++) used[i] = 0;
    for (int64_t i = c1; i <= c2; i++) {
        int64_t v = p1[i];
        child[i] = v;
        used[v] = 1;
    }
    int64_t pos = (c2 + 1) % N_CUST;
    for (int64_t step = 0; step < N_CUST; step++) {
        int64_t idx = (c2 + 1 + step) % N_CUST;
        int64_t v = p2[idx];
        if (used[v] == 0) {
            child[pos] = v;
            pos = (pos + 1) % N_CUST;
        }
    }
}

static void sort_tour_by_key(int64_t *tour, const int64_t *key) {
    for (int i = 0; i < N_CUST; i++) tour[i] = i + 1;
    for (int i = 1; i < N_CUST; i++) {
        int64_t v = tour[i];
        int64_t kv = key[v];
        int j = i - 1;
        while (j >= 0 && key[tour[j]] > kv) {
            tour[j + 1] = tour[j];
            j--;
        }
        tour[j + 1] = v;
    }
}

static int64_t compute_biased_rank(const HgsState *st, int64_t idx) {
    int64_t cost_rank = 0;
    int64_t c_i = st->cost[idx];
    for (int64_t j = 0; j < POP_SIZE; j++) {
        if (st->cost[j] < c_i || (st->cost[j] == c_i && j < idx)) {
            cost_rank++;
        }
    }
    int64_t d1 = N_CUST, d2 = N_CUST;
    for (int64_t j = 0; j < POP_SIZE; j++) {
        if (j == idx) continue;
        int64_t d = broken_pairs_dist(&st->tours[idx * N_CUST], &st->tours[j * N_CUST]);
        if (d < d1) {
            d2 = d1;
            d1 = d;
        } else if (d < d2) {
            d2 = d;
        }
    }
    int64_t div_bonus = (d1 + d2) * 3;
    return cost_rank * 100 - div_bonus;
}

int main(int argc, char **argv) {
    int64_t scale = 1;
    if (argc > 1) {
        long v = strtol(argv[1], NULL, 10);
        if (v > 0 && v <= 1000000) scale = (int64_t)v;
    }
    int64_t gens = 14 * scale;

    Inst inst;
    build_instance(&inst);

    HgsState st;
    st.best_cost = INF_COST;
    st.best_dist = INF_COST;
    st.best_routes = 0;
    st.pen_cap = 300;
    st.pen_tw = 150;
    st.rng = 987654321LL;
    st.st_splits = 0;
    st.st_or_opt = 0;
    st.st_two_opt_star = 0;
    st.st_cross = 0;
    st.st_feas_ch = 0;
    st.h = 14695981039346656037ULL;

    Sol sol;
    int64_t ang_key[N_NODES];
    ang_key[0] = 0;
    for (int i = 1; i <= N_CUST; i++) {
        ang_key[i] = pseudo_angle(inst.x[i] - inst.x[0], inst.y[i] - inst.y[0]);
    }

    for (int64_t p = 0; p < POP_SIZE; p++) {
        int64_t *t = &st.tours[p * N_CUST];
        if (p == 0) {
            sort_tour_by_key(t, inst.ready);
        } else if (p == 1) {
            sort_tour_by_key(t, ang_key);
        } else {
            for (int i = 0; i < N_CUST; i++) t[i] = i + 1;
            for (int i = N_CUST - 1; i > 0; i--) {
                st.rng = lcg_next(st.rng);
                int64_t j = lcg_range(st.rng, i + 1);
                int64_t tmp = t[i];
                t[i] = t[j];
                t[j] = tmp;
            }
        }
        educate_tour(&inst, &st, t, &sol);
        st.cost[p] = sol.total_cost;
        st.dist[p] = sol.total_dist;
        st.feas[p] = sol.feas;
        st.nroutes[p] = sol.nr;
        if (sol.feas && sol.total_cost < st.best_cost) {
            st.best_cost = sol.total_cost;
            st.best_dist = sol.total_dist;
            st.best_routes = sol.nr;
            for (int i = 0; i < N_CUST; i++) st.best_tour[i] = t[i];
        }
        st.h = fnv64_step(st.h, sol.total_cost);
    }

    int64_t recent_feas = 0;
    int64_t child[N_CUST];
    for (int64_t g = 0; g < gens; g++) {
        st.rng = lcg_next(st.rng);
        int64_t a1 = lcg_range(st.rng, POP_SIZE);
        st.rng = lcg_next(st.rng);
        int64_t a2 = lcg_range(st.rng, POP_SIZE);
        int64_t p1 = compute_biased_rank(&st, a1) <= compute_biased_rank(&st, a2) ? a1 : a2;

        st.rng = lcg_next(st.rng);
        int64_t b1 = lcg_range(st.rng, POP_SIZE);
        st.rng = lcg_next(st.rng);
        int64_t b2 = lcg_range(st.rng, POP_SIZE);
        int64_t p2 = compute_biased_rank(&st, b1) <= compute_biased_rank(&st, b2) ? b1 : b2;

        st.rng = lcg_next(st.rng);
        int64_t c1 = lcg_range(st.rng, N_CUST);
        st.rng = lcg_next(st.rng);
        int64_t c2 = lcg_range(st.rng, N_CUST);
        if (c1 > c2) {
            int64_t tmp = c1;
            c1 = c2;
            c2 = tmp;
        }
        order_crossover(&st.tours[p1 * N_CUST], &st.tours[p2 * N_CUST], c1, c2, child);

        st.rng = lcg_next(st.rng);
        if (lcg_range(st.rng, 4) == 0) {
            st.rng = lcg_next(st.rng);
            int64_t m1 = lcg_range(st.rng, N_CUST);
            st.rng = lcg_next(st.rng);
            int64_t m2 = lcg_range(st.rng, N_CUST);
            int64_t tmp = child[m1];
            child[m1] = child[m2];
            child[m2] = tmp;
        }

        educate_tour(&inst, &st, child, &sol);
        if (sol.feas) {
            st.st_feas_ch++;
            recent_feas++;
            if (sol.total_cost < st.best_cost) {
                st.best_cost = sol.total_cost;
                st.best_dist = sol.total_dist;
                st.best_routes = sol.nr;
                for (int i = 0; i < N_CUST; i++) st.best_tour[i] = child[i];
            }
        }

        int64_t worst_idx = 0;
        int64_t worst_score = -1000000000LL;
        int64_t dup = 0;
        for (int64_t p = 0; p < POP_SIZE; p++) {
            int64_t bp = broken_pairs_dist(child, &st.tours[p * N_CUST]);
            if (bp == 0 && st.cost[p] == sol.total_cost) dup = 1;
            int64_t sc = compute_biased_rank(&st, p);
            if (sc > worst_score) {
                worst_score = sc;
                worst_idx = p;
            }
        }
        if (dup == 0) {
            for (int i = 0; i < N_CUST; i++) st.tours[worst_idx * N_CUST + i] = child[i];
            st.cost[worst_idx] = sol.total_cost;
            st.dist[worst_idx] = sol.total_dist;
            st.feas[worst_idx] = sol.feas;
            st.nroutes[worst_idx] = sol.nr;
        }

        if ((g + 1) % 5 == 0) {
            if (recent_feas < 2) {
                st.pen_cap = iclamp((st.pen_cap * 12) / 10, 50, 2000);
                st.pen_tw = iclamp((st.pen_tw * 12) / 10, 50, 2000);
            } else if (recent_feas >= 4) {
                st.pen_cap = iclamp((st.pen_cap * 9) / 10, 50, 2000);
                st.pen_tw = iclamp((st.pen_tw * 9) / 10, 50, 2000);
            }
            recent_feas = 0;
        }

        st.h = fnv64_step(st.h, sol.total_cost);
        st.h = fnv64_step(st.h, st.best_cost);
    }

    for (int i = 0; i < N_CUST; i++) {
        st.h = fnv64_step(st.h, st.best_tour[i]);
    }

    printf("vrooom_hgs_vrptw_bench scale=%lld customers=%d cap=%d pop=%d gens=%lld\n",
           (long long)scale, N_CUST, CAP, POP_SIZE, (long long)gens);
    printf("stats splits=%lld or_opt=%lld two_opt_star=%lld cross_exch=%lld feas_children=%lld\n",
           (long long)st.st_splits, (long long)st.st_or_opt, (long long)st.st_two_opt_star,
           (long long)st.st_cross, (long long)st.st_feas_ch);
    printf("result best_dist=%lld best_cost=%lld best_routes=%lld final_pen_tw=%lld fnv64=%016llx\n",
           (long long)st.best_dist, (long long)st.best_cost, (long long)st.best_routes,
           (long long)st.pen_tw, (unsigned long long)st.h);
    return 0;
}
