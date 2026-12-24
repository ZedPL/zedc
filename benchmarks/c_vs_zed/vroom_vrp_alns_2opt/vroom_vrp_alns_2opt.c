/* Deterministic VRPTW Solver: Clarke-Wright Savings + 2-opt/Relocate/Or-opt + ALNS. */
#include <inttypes.h>
#include <math.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

enum {
    N_CUST = 64,
    N_NODES = 65,
    MAX_R = 64,
    MAX_L = 32,
    CAP = 120,
    VEH_PEN = 250,
    HORIZON = 3600,
    ALNS_ITERS = 64,
    INF_COST = 1000000000
};

typedef struct {
    int dist[N_NODES * N_NODES];
    int dem[N_NODES];
    int tw_e[N_NODES];
    int tw_l[N_NODES];
    int srv[N_NODES];
} Inst;

typedef struct {
    int rt[MAX_R * MAX_L];
    int rlen[MAX_R];
    int rload[MAX_R];
    int rcost[MAX_R];
    int64_t st[4]; /* [moves_2opt, moves_reloc, moves_oropt, cw_merges] */
} Sol;

static uint32_t xs32(uint32_t s) {
    s ^= s << 13;
    s ^= s >> 17;
    s ^= s << 5;
    return s;
}

static int isqrt_i(int x) {
    if (x <= 0) return 0;
    int lo = 0, hi = 2048;
    while (lo < hi) {
        int mid = (lo + hi + 1) >> 1;
        if (mid * mid <= x) lo = mid;
        else hi = mid - 1;
    }
    return lo;
}

static int iabs(int x) { return x < 0 ? -x : x; }

static void fnv_u32(uint32_t *hi, uint32_t *lo, uint32_t v) {
    uint64_t h = ((uint64_t)(*hi) << 32) | (uint64_t)(*lo);
    for (int k = 0; k < 4; ++k) {
        h ^= (v >> (k * 8)) & 0xffu;
        h *= 1099511628211ULL;
    }
    *hi = (uint32_t)(h >> 32);
    *lo = (uint32_t)(h & 0xffffffffu);
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !*s) return def_val;
    int acc = 0;
    for (int i = 0; s[i]; ++i) {
        if (s[i] < '0' || s[i] > '9' || acc > 100000) return def_val;
        acc = acc * 10 + (s[i] - '0');
    }
    return (acc > 0 && acc <= 1000000) ? acc : def_val;
}

static void build_instance(Inst *inst, int round) {
    int x[N_NODES], y[N_NODES];
    x[0] = 500;
    y[0] = 500;
    inst->dem[0] = 0;
    inst->tw_e[0] = 0;
    inst->tw_l[0] = HORIZON;
    inst->srv[0] = 0;

    uint32_t s = xs32((uint32_t)(2463534242u + (uint32_t)round * 1664525u));
    if (s == 0u) s = 1u;

    for (int i = 1; i <= N_CUST; ++i) {
        uint32_t s1 = xs32(s);
        uint32_t s2 = xs32(s1);
        uint32_t s3 = xs32(s2);
        uint32_t s4 = xs32(s3);
        s = s4;
        if (i <= 32) {
            int cl = (i - 1) & 3;
            int cx = (cl == 0 || cl == 2) ? 250 : 750;
            int cy = (cl < 2) ? 250 : 750;
            x[i] = cx + (int)(s1 % 241u) - 120;
            y[i] = cy + (int)(s2 % 241u) - 120;
        } else {
            x[i] = 40 + (int)(s1 % 921u);
            y[i] = 40 + (int)(s2 % 921u);
        }
        inst->dem[i] = 6 + (int)(s3 % 25u);
        inst->srv[i] = 15 + (int)((s3 >> 8) % 26u);
        int dx = x[i] - 500;
        int dy = y[i] - 500;
        int d0 = isqrt_i(dx * dx + dy * dy);
        inst->tw_e[i] = d0 + (int)(s4 % 1500u);
        int width = 260 + (int)((s4 >> 12) % 340u);
        inst->tw_l[i] = inst->tw_e[i] + width;
    }

    for (int u = 0; u < N_NODES; ++u) {
        for (int v = 0; v < N_NODES; ++v) {
            int dx = x[u] - x[v];
            int dy = y[u] - y[v];
            inst->dist[u * N_NODES + v] = isqrt_i(dx * dx + dy * dy);
        }
    }
}

static int eval_merge(const Inst *inst, const int *rt, int b1, int l1, int b2, int l2) {
    int tot = l1 + l2;
    if (tot > MAX_L) return -1;
    int prev = 0, t = 0, dist_sum = 0, load = 0;
    for (int k = 0; k < tot; ++k) {
        int u = (k < l1) ? rt[b1 + k] : rt[b2 + k - l1];
        load += inst->dem[u];
        if (load > CAP) return -1;
        int d = inst->dist[prev * N_NODES + u];
        int arr = t + d;
        int start = arr > inst->tw_e[u] ? arr : inst->tw_e[u];
        if (start > inst->tw_l[u]) return -1;
        t = start + inst->srv[u];
        dist_sum += d;
        prev = u;
    }
    int d0 = inst->dist[prev * N_NODES];
    if (t + d0 > HORIZON) return -1;
    return dist_sum + d0;
}

static int eval_insert(const Inst *inst, const int *rt, int base, int len, int pos, int ins_u) {
    if (len + 1 > MAX_L) return -1;
    int prev = 0, t = 0, dist_sum = 0, load = 0;
    for (int k = 0; k <= len; ++k) {
        int u = (k < pos) ? rt[base + k] : (k == pos ? ins_u : rt[base + k - 1]);
        load += inst->dem[u];
        if (load > CAP) return -1;
        int d = inst->dist[prev * N_NODES + u];
        int arr = t + d;
        int start = arr > inst->tw_e[u] ? arr : inst->tw_e[u];
        if (start > inst->tw_l[u]) return -1;
        t = start + inst->srv[u];
        dist_sum += d;
        prev = u;
    }
    int d0 = inst->dist[prev * N_NODES];
    if (t + d0 > HORIZON) return -1;
    return dist_sum + d0;
}

static int eval_remove(const Inst *inst, const int *rt, int base, int len, int pos) {
    if (len <= 1) return 0;
    int prev = 0, t = 0, dist_sum = 0, load = 0;
    for (int k = 0; k < len - 1; ++k) {
        int u = (k < pos) ? rt[base + k] : rt[base + k + 1];
        load += inst->dem[u];
        if (load > CAP) return -1;
        int d = inst->dist[prev * N_NODES + u];
        int arr = t + d;
        int start = arr > inst->tw_e[u] ? arr : inst->tw_e[u];
        if (start > inst->tw_l[u]) return -1;
        t = start + inst->srv[u];
        dist_sum += d;
        prev = u;
    }
    int d0 = inst->dist[prev * N_NODES];
    if (t + d0 > HORIZON) return -1;
    return dist_sum + d0;
}

static int eval_2opt(const Inst *inst, const int *rt, int base, int len, int i, int j) {
    int prev = 0, t = 0, dist_sum = 0, load = 0;
    for (int k = 0; k < len; ++k) {
        int idx = (k >= i && k <= j) ? (i + j - k) : k;
        int u = rt[base + idx];
        load += inst->dem[u];
        if (load > CAP) return -1;
        int d = inst->dist[prev * N_NODES + u];
        int arr = t + d;
        int start = arr > inst->tw_e[u] ? arr : inst->tw_e[u];
        if (start > inst->tw_l[u]) return -1;
        t = start + inst->srv[u];
        dist_sum += d;
        prev = u;
    }
    int d0 = inst->dist[prev * N_NODES];
    if (t + d0 > HORIZON) return -1;
    return dist_sum + d0;
}

static int eval_oropt(const Inst *inst, const int *rt, int base, int len, int p1, int slen, int p2) {
    int prev = 0, t = 0, dist_sum = 0, load = 0;
    for (int k = 0; k < len; ++k) {
        int idx;
        if (p2 < p1) {
            if (k < p2) idx = k;
            else if (k < p2 + slen) idx = p1 + (k - p2);
            else if (k < p1 + slen) idx = k - slen;
            else idx = k;
        } else {
            if (k < p1) idx = k;
            else if (k < p2) idx = k + slen;
            else if (k < p2 + slen) idx = p1 + (k - p2);
            else idx = k;
        }
        int u = rt[base + idx];
        load += inst->dem[u];
        if (load > CAP) return -1;
        int d = inst->dist[prev * N_NODES + u];
        int arr = t + d;
        int start = arr > inst->tw_e[u] ? arr : inst->tw_e[u];
        if (start > inst->tw_l[u]) return -1;
        t = start + inst->srv[u];
        dist_sum += d;
        prev = u;
    }
    int d0 = inst->dist[prev * N_NODES];
    if (t + d0 > HORIZON) return -1;
    return dist_sum + d0;
}

static void sol_metrics(const Sol *sol, int *active, int *travel, int *obj) {
    int a = 0, tr = 0;
    for (int r = 0; r < MAX_R; ++r) {
        if (sol->rlen[r] > 0) {
            a += 1;
            tr += sol->rcost[r];
        }
    }
    *active = a;
    *travel = tr;
    *obj = a * VEH_PEN + tr;
}

static void route_insert_at(Sol *sol, int r, int pos, int u, int dem_u, int new_cost) {
    int base = r * MAX_L;
    int len = sol->rlen[r];
    for (int k = len; k > pos; --k) sol->rt[base + k] = sol->rt[base + k - 1];
    sol->rt[base + pos] = u;
    sol->rlen[r] = len + 1;
    sol->rload[r] += dem_u;
    sol->rcost[r] = new_cost;
}

static void route_remove_at(Sol *sol, int r, int pos, int dem_u, int new_cost) {
    int base = r * MAX_L;
    int len = sol->rlen[r];
    for (int k = pos; k < len - 1; ++k) sol->rt[base + k] = sol->rt[base + k + 1];
    sol->rlen[r] = len - 1;
    sol->rload[r] -= dem_u;
    sol->rcost[r] = new_cost;
}

static void clarke_wright(const Inst *inst, Sol *sol) {
    memset(sol, 0, sizeof(*sol));
    for (int i = 1; i <= N_CUST; ++i) {
        int r = i - 1;
        sol->rt[r * MAX_L] = i;
        sol->rlen[r] = 1;
        sol->rload[r] = inst->dem[i];
        sol->rcost[r] = inst->dist[i] + inst->dist[i * N_NODES];
    }

    for (;;) {
        int best_sav = -INF_COST;
        int best_a = -1, best_b = -1, best_mc = 0;
        for (int a = 0; a < MAX_R; ++a) {
            int la = sol->rlen[a];
            if (la == 0) continue;
            int tail_a = sol->rt[a * MAX_L + la - 1];
            int load_a = sol->rload[a];
            for (int b = 0; b < MAX_R; ++b) {
                if (a == b) continue;
                int lb = sol->rlen[b];
                if (lb == 0 || load_a + sol->rload[b] > CAP || la + lb > MAX_L) continue;
                int head_b = sol->rt[b * MAX_L];
                int sav = VEH_PEN + inst->dist[tail_a * N_NODES] + inst->dist[head_b]
                    - inst->dist[tail_a * N_NODES + head_b];
                if (sav <= best_sav) continue;
                int mc = eval_merge(inst, sol->rt, a * MAX_L, la, b * MAX_L, lb);
                if (mc >= 0) {
                    best_sav = sav;
                    best_a = a;
                    best_b = b;
                    best_mc = mc;
                }
            }
        }
        if (best_a < 0 || best_sav <= 0) break;
        int la = sol->rlen[best_a];
        int lb = sol->rlen[best_b];
        for (int k = 0; k < lb; ++k) {
            sol->rt[best_a * MAX_L + la + k] = sol->rt[best_b * MAX_L + k];
        }
        sol->rlen[best_a] = la + lb;
        sol->rload[best_a] += sol->rload[best_b];
        sol->rcost[best_a] = best_mc;
        sol->rlen[best_b] = 0;
        sol->rload[best_b] = 0;
        sol->rcost[best_b] = 0;
        sol->st[3] += 1;
    }
}

static bool ls_2opt(const Inst *inst, Sol *sol) {
    bool imp = false;
    for (int r = 0; r < MAX_R; ++r) {
        int len = sol->rlen[r];
        if (len < 3) continue;
        int base = r * MAX_L;
        for (int i = 0; i < len - 1; ++i) {
            for (int j = i + 1; j < len; ++j) {
                int nc = eval_2opt(inst, sol->rt, base, len, i, j);
                if (nc >= 0 && nc < sol->rcost[r]) {
                    int lo = i, hi = j;
                    while (lo < hi) {
                        int tmp = sol->rt[base + lo];
                        sol->rt[base + lo] = sol->rt[base + hi];
                        sol->rt[base + hi] = tmp;
                        lo += 1;
                        hi -= 1;
                    }
                    sol->rcost[r] = nc;
                    sol->st[0] += 1;
                    imp = true;
                }
            }
        }
    }
    return imp;
}

static bool ls_relocate(const Inst *inst, Sol *sol) {
    bool imp = false;
    for (int r1 = 0; r1 < MAX_R; ++r1) {
        int p1 = 0;
        while (p1 < sol->rlen[r1]) {
            int l1 = sol->rlen[r1];
            int u = sol->rt[r1 * MAX_L + p1];
            int du = inst->dem[u];
            int c1_new = eval_remove(inst, sol->rt, r1 * MAX_L, l1, p1);
            if (c1_new < 0) {
                p1 += 1;
                continue;
            }
            int save1 = (sol->rcost[r1] - c1_new) + (l1 == 1 ? VEH_PEN : 0);
            int best_gain = 0, best_r2 = -1, best_p2 = -1, best_c2 = 0;
            for (int r2 = 0; r2 < MAX_R; ++r2) {
                int l2 = sol->rlen[r2];
                if (r2 == r1 || l2 == 0 || l2 >= MAX_L || sol->rload[r2] + du > CAP) continue;
                for (int p2 = 0; p2 <= l2; ++p2) {
                    int c2_new = eval_insert(inst, sol->rt, r2 * MAX_L, l2, p2, u);
                    if (c2_new >= 0) {
                        int gain = save1 - (c2_new - sol->rcost[r2]);
                        if (gain > best_gain) {
                            best_gain = gain;
                            best_r2 = r2;
                            best_p2 = p2;
                            best_c2 = c2_new;
                        }
                    }
                }
            }
            if (best_r2 >= 0) {
                route_remove_at(sol, r1, p1, du, c1_new);
                route_insert_at(sol, best_r2, best_p2, u, du, best_c2);
                sol->st[1] += 1;
                imp = true;
            } else {
                p1 += 1;
            }
        }
    }
    return imp;
}

static bool ls_or_opt(const Inst *inst, Sol *sol) {
    bool imp = false;
    for (int slen = 2; slen <= 3; ++slen) {
        for (int r = 0; r < MAX_R; ++r) {
            int len = sol->rlen[r];
            if (len < slen + 1) continue;
            int base = r * MAX_L;
            for (int p1 = 0; p1 <= len - slen; ++p1) {
                int best_c = sol->rcost[r];
                int best_p2 = -1;
                for (int p2 = 0; p2 <= len - slen; ++p2) {
                    if (p2 == p1) continue;
                    int nc = eval_oropt(inst, sol->rt, base, len, p1, slen, p2);
                    if (nc >= 0 && nc < best_c) {
                        best_c = nc;
                        best_p2 = p2;
                    }
                }
                if (best_p2 >= 0) {
                    int t0 = sol->rt[base + p1];
                    int t1 = sol->rt[base + p1 + 1];
                    int t2 = (slen == 3) ? sol->rt[base + p1 + 2] : 0;
                    if (best_p2 < p1) {
                        for (int k = p1 - 1; k >= best_p2; --k) {
                            sol->rt[base + k + slen] = sol->rt[base + k];
                        }
                    } else {
                        for (int k = p1; k < best_p2; ++k) {
                            sol->rt[base + k] = sol->rt[base + k + slen];
                        }
                    }
                    sol->rt[base + best_p2] = t0;
                    sol->rt[base + best_p2 + 1] = t1;
                    if (slen == 3) sol->rt[base + best_p2 + 2] = t2;
                    sol->rcost[r] = best_c;
                    sol->st[2] += 1;
                    imp = true;
                }
            }
        }
    }
    return imp;
}

static void local_search(const Inst *inst, Sol *sol) {
    for (int pass = 0; pass < 6; ++pass) {
        bool a = ls_2opt(inst, sol);
        bool b = ls_relocate(inst, sol);
        bool c = ls_or_opt(inst, sol);
        if (!a && !b && !c) break;
    }
}

static void alns_destroy(const Inst *inst, Sol *sol, int op, int q, uint32_t *rng, int *rem) {
    uint32_t s = *rng;
    int seed_u = 1;
    if (op == 2) {
        s = xs32(s);
        seed_u = 1 + (int)(s % (uint32_t)N_CUST);
    }
    for (int step = 0; step < q; ++step) {
        int pick_r = -1, pick_p = -1;
        if (op == 0) {
            s = xs32(s);
            int target = (int)(s % (uint32_t)(N_CUST - step));
            int acc = 0;
            for (int r = 0; r < MAX_R && pick_r < 0; ++r) {
                int len = sol->rlen[r];
                if (target < acc + len) {
                    pick_r = r;
                    pick_p = target - acc;
                } else {
                    acc += len;
                }
            }
        } else if (op == 1) {
            int best_det = -INF_COST;
            for (int r = 0; r < MAX_R; ++r) {
                int len = sol->rlen[r];
                int base = r * MAX_L;
                for (int p = 0; p < len; ++p) {
                    int u = sol->rt[base + p];
                    int prev = (p == 0) ? 0 : sol->rt[base + p - 1];
                    int next = (p == len - 1) ? 0 : sol->rt[base + p + 1];
                    int det = inst->dist[prev * N_NODES + u] + inst->dist[u * N_NODES + next]
                        - inst->dist[prev * N_NODES + next];
                    if (det > best_det) {
                        best_det = det;
                        pick_r = r;
                        pick_p = p;
                    }
                }
            }
        } else {
            int best_rel = INF_COST;
            for (int r = 0; r < MAX_R; ++r) {
                int len = sol->rlen[r];
                int base = r * MAX_L;
                for (int p = 0; p < len; ++p) {
                    int u = sol->rt[base + p];
                    int rel = inst->dist[seed_u * N_NODES + u]
                        + iabs(inst->tw_e[seed_u] - inst->tw_e[u]) / 4;
                    if (rel < best_rel) {
                        best_rel = rel;
                        pick_r = r;
                        pick_p = p;
                    }
                }
            }
        }
        int u = sol->rt[pick_r * MAX_L + pick_p];
        int nc = eval_remove(inst, sol->rt, pick_r * MAX_L, sol->rlen[pick_r], pick_p);
        route_remove_at(sol, pick_r, pick_p, inst->dem[u], nc >= 0 ? nc : 0);
        rem[step] = u;
    }
    *rng = s;
}

static void alns_repair(const Inst *inst, Sol *sol, const int *rem, int q, int op) {
    int used[16];
    memset(used, 0, sizeof(used));
    for (int step = 0; step < q; ++step) {
        int empty_r = -1;
        for (int r = 0; r < MAX_R; ++r) {
            if (sol->rlen[r] == 0) {
                empty_r = r;
                break;
            }
        }
        int pick_k = -1, pick_r = -1, pick_p = 0, pick_c = 0;
        int best_key = (op == 0) ? INF_COST : -INF_COST;
        int best_tie = INF_COST;

        for (int k = 0; k < q; ++k) {
            if (used[k]) continue;
            int u = rem[k];
            int du = inst->dem[u];
            int new_rc = inst->dist[u] + inst->dist[u * N_NODES];
            int new_delta = VEH_PEN + new_rc;
            int b1_d = new_delta, b1_r = empty_r, b1_p = 0, b1_c = new_rc;
            int b2_d = new_delta;

            for (int r = 0; r < MAX_R; ++r) {
                int len = sol->rlen[r];
                if (len == 0 || len >= MAX_L || sol->rload[r] + du > CAP) continue;
                int rb_d = INF_COST, rb_p = 0, rb_c = 0;
                for (int p = 0; p <= len; ++p) {
                    int nc = eval_insert(inst, sol->rt, r * MAX_L, len, p, u);
                    if (nc >= 0) {
                        int dl = nc - sol->rcost[r];
                        if (dl < rb_d) {
                            rb_d = dl;
                            rb_p = p;
                            rb_c = nc;
                        }
                    }
                }
                if (rb_d < b1_d) {
                    b2_d = b1_d;
                    b1_d = rb_d;
                    b1_r = r;
                    b1_p = rb_p;
                    b1_c = rb_c;
                } else if (rb_d < b2_d) {
                    b2_d = rb_d;
                }
            }
            if (op == 0) {
                if (b1_d < best_key) {
                    best_key = b1_d;
                    pick_k = k;
                    pick_r = b1_r;
                    pick_p = b1_p;
                    pick_c = b1_c;
                }
            } else {
                int reg = b2_d - b1_d;
                if (reg > best_key || (reg == best_key && b1_d < best_tie)) {
                    best_key = reg;
                    best_tie = b1_d;
                    pick_k = k;
                    pick_r = b1_r;
                    pick_p = b1_p;
                    pick_c = b1_c;
                }
            }
        }
        int u = rem[pick_k];
        route_insert_at(sol, pick_r, pick_p, u, inst->dem[u], pick_c);
        used[pick_k] = 1;
    }
}

static int pick_weighted(const int *w, int n, uint32_t *rng) {
    int sum = 0;
    for (int i = 0; i < n; ++i) sum += w[i];
    *rng = xs32(*rng);
    int t = (int)(*rng % (uint32_t)sum);
    int acc = 0;
    for (int i = 0; i < n; ++i) {
        acc += w[i];
        if (t < acc) return i;
    }
    return n - 1;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int64_t tot_init_obj = 0, tot_best_obj = 0, tot_routes = 0, tot_travel = 0;
    int64_t tot_2opt = 0, tot_reloc = 0, tot_oropt = 0, tot_cw = 0;
    int64_t tot_acc = 0, tot_bests = 0;
    uint32_t fhi = 3421674724u, flo = 2216829733u;

    Inst inst;
    Sol cur, best, cand;
    for (int rnd = 0; rnd < scale; ++rnd) {
        build_instance(&inst, rnd);
        clarke_wright(&inst, &cur);
        int init_a, init_tr, init_obj;
        sol_metrics(&cur, &init_a, &init_tr, &init_obj);
        tot_init_obj += init_obj;

        local_search(&inst, &cur);
        int cur_a, cur_tr, cur_obj;
        sol_metrics(&cur, &cur_a, &cur_tr, &cur_obj);
        best = cur;
        int best_obj = cur_obj;

        int wd[3] = {20, 20, 20};
        int wr[2] = {20, 20};
        uint32_t rng = xs32((uint32_t)(135792468u + (uint32_t)rnd * 2654435761u));
        if (rng == 0u) rng = 1u;

        for (int it = 0; it < ALNS_ITERS; ++it) {
            cand = cur;
            int dop = pick_weighted(wd, 3, &rng);
            int rop = pick_weighted(wr, 2, &rng);
            rng = xs32(rng);
            int q = 6 + (int)(rng % 7u);
            int rem[16];
            alns_destroy(&inst, &cand, dop, q, &rng, rem);
            alns_repair(&inst, &cand, rem, q, rop);
            local_search(&inst, &cand);

            int ca, ctr, cobj;
            sol_metrics(&cand, &ca, &ctr, &cobj);
            int temp = (ALNS_ITERS - it) * 3;
            if (cobj < best_obj) {
                best = cand;
                best_obj = cobj;
                cur = cand;
                cur_obj = cobj;
                wd[dop] += 12;
                wr[rop] += 12;
                tot_acc += 1;
                tot_bests += 1;
            } else if (cobj < cur_obj) {
                cur = cand;
                cur_obj = cobj;
                wd[dop] += 6;
                wr[rop] += 6;
                tot_acc += 1;
            } else if (cobj <= cur_obj + temp) {
                cur = cand;
                cur_obj = cobj;
                wd[dop] += 2;
                wr[rop] += 2;
                tot_acc += 1;
            } else {
                cur.st[0] = cand.st[0];
                cur.st[1] = cand.st[1];
                cur.st[2] = cand.st[2];
                cur.st[3] = cand.st[3];
            }
            if ((it & 7) == 7) {
                for (int k = 0; k < 3; ++k) wd[k] = (wd[k] * 3) / 4 < 10 ? 10 : (wd[k] * 3) / 4;
                for (int k = 0; k < 2; ++k) wr[k] = (wr[k] * 3) / 4 < 10 ? 10 : (wr[k] * 3) / 4;
            }
        }

        int ba, btr, bobj;
        sol_metrics(&best, &ba, &btr, &bobj);
        tot_best_obj += bobj;
        tot_routes += ba;
        tot_travel += btr;
        tot_2opt += cur.st[0];
        tot_reloc += cur.st[1];
        tot_oropt += cur.st[2];
        tot_cw += cur.st[3];

        fnv_u32(&fhi, &flo, (uint32_t)rnd);
        fnv_u32(&fhi, &flo, (uint32_t)bobj);
        fnv_u32(&fhi, &flo, (uint32_t)ba);
        fnv_u32(&fhi, &flo, (uint32_t)btr);
        for (int r = 0; r < MAX_R; ++r) {
            int len = best.rlen[r];
            if (len == 0) continue;
            fnv_u32(&fhi, &flo, (uint32_t)(r * 64 + len));
            for (int k = 0; k < len; ++k) {
                fnv_u32(&fhi, &flo, (uint32_t)best.rt[r * MAX_L + k]);
            }
        }
    }

    printf("vroom_vrp_alns_2opt scale=%d customers=%d alns_iters=%d\n",
           scale, N_CUST, scale * ALNS_ITERS);
    printf("routes=%" PRId64 " travel=%" PRId64 " init_obj=%" PRId64 " best_obj=%" PRId64 "\n",
           tot_routes, tot_travel, tot_init_obj, tot_best_obj);
    printf("moves cw=%" PRId64 " two_opt=%" PRId64 " reloc=%" PRId64 " or_opt=%" PRId64
           " accept=%" PRId64 " best_imp=%" PRId64 " fnv64=%08x%08x\n",
           tot_cw, tot_2opt, tot_reloc, tot_oropt, tot_acc, tot_bests, fhi, flo);
    return 0;
}
