#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    N_CUST = 64,
    N_NODES = 65,
    CAP = 120,
    STRIDE = 64,
    N_PAIRS = (N_CUST * (N_CUST - 1)) / 2,
    MAX_PASSES = 32
};

typedef struct {
    int64_t dist[N_NODES * N_NODES];
    int64_t dem[N_NODES];
} Inst;

typedef struct {
    int64_t rt[N_CUST * STRIDE];
    int64_t rlen[N_CUST];
    int64_t rload[N_CUST];
    int64_t rcost[N_CUST];
    int64_t n_routes;
    int64_t m_2opt;
    int64_t m_oropt;
    int64_t m_reloc;
} Sol;

static int64_t lcg_next(int64_t s) {
    return (((s & 2147483647LL) * 1103515245LL) + 12345LL) & 2147483647LL;
}

static int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? (x + 0.5) : (x - 0.5));
}

static double sqrt_f64(double x) {
    if (x <= 0.0) return 0.0;
    double g = (x >= 1.0) ? (x * 0.5) : 1.0;
    for (int k = 0; k < 24; k++) {
        g = 0.5 * (g + x / g);
    }
    return g;
}

static uint64_t fnv64_i32(uint64_t h, int64_t v) {
    uint64_t w = (uint64_t)(v & 0xffffffffLL);
    return (h ^ w) * 1099511628211ULL;
}

static int64_t dist_at(const Inst *inst, int64_t a, int64_t b) {
    return inst->dist[a * N_NODES + b];
}

static int64_t gen_inst(Inst *inst, int64_t seed0) {
    double xs[N_NODES];
    double ys[N_NODES];
    int64_t cx[4];
    int64_t cy[4];
    int64_t s = seed0;

    xs[0] = 500.0;
    ys[0] = 500.0;
    inst->dem[0] = 0;

    for (int c = 0; c < 4; c++) {
        s = lcg_next(s);
        cx[c] = 150 + ((s >> 10) % 701);
        s = lcg_next(s);
        cy[c] = 150 + ((s >> 10) % 701);
    }

    for (int i = 1; i <= N_CUST; i++) {
        int64_t px = 0;
        int64_t py = 0;
        if (i <= 48) {
            int c = (i - 1) & 3;
            s = lcg_next(s);
            int64_t ox = ((s >> 10) % 281) - 140;
            s = lcg_next(s);
            int64_t oy = ((s >> 10) % 281) - 140;
            px = cx[c] + ox;
            py = cy[c] + oy;
            if (px < 0) px = 0;
            if (px > 1000) px = 1000;
            if (py < 0) py = 0;
            if (py > 1000) py = 1000;
        } else {
            s = lcg_next(s);
            px = (s >> 10) % 1001;
            s = lcg_next(s);
            py = (s >> 10) % 1001;
        }
        s = lcg_next(s);
        inst->dem[i] = 8 + ((s >> 12) % 21);
        xs[i] = (double)px;
        ys[i] = (double)py;
    }

    for (int i = 0; i < N_NODES; i++) {
        for (int j = 0; j < N_NODES; j++) {
            if (i == j) {
                inst->dist[i * N_NODES + j] = 0;
            } else {
                double dx = xs[i] - xs[j];
                double dy = ys[i] - ys[j];
                inst->dist[i * N_NODES + j] = round_i64(sqrt_f64(dx * dx + dy * dy) * 100.0);
            }
        }
    }
    return s;
}

static void shell_sort_desc(int64_t *a, int64_t n) {
    static const int64_t gaps[8] = {701, 301, 132, 57, 23, 10, 4, 1};
    for (int g = 0; g < 8; g++) {
        int64_t gap = gaps[g];
        for (int64_t i = gap; i < n; i++) {
            int64_t v = a[i];
            int64_t j = i;
            while (j >= gap && a[j - gap] < v) {
                a[j] = a[j - gap];
                j -= gap;
            }
            a[j] = v;
        }
    }
}

static void rev_slice(int64_t *rt, int64_t base, int64_t lo, int64_t hi) {
    while (lo < hi) {
        int64_t tmp = rt[base + lo];
        rt[base + lo] = rt[base + hi];
        rt[base + hi] = tmp;
        lo++;
        hi--;
    }
}

static void clarke_wright(const Inst *inst, Sol *sol) {
    int64_t cust_rt[N_NODES];
    int64_t pairs[N_PAIRS];
    cust_rt[0] = -1;
    for (int i = 0; i < N_CUST * STRIDE; i++) sol->rt[i] = 0;
    for (int r = 0; r < N_CUST; r++) {
        int64_t c = r + 1;
        sol->rt[r * STRIDE] = c;
        sol->rlen[r] = 1;
        sol->rload[r] = inst->dem[c];
        sol->rcost[r] = 2 * dist_at(inst, 0, c);
        cust_rt[c] = r;
    }
    sol->n_routes = N_CUST;
    sol->m_2opt = 0;
    sol->m_oropt = 0;
    sol->m_reloc = 0;

    int64_t pc = 0;
    for (int64_t i = 1; i <= N_CUST; i++) {
        for (int64_t j = i + 1; j <= N_CUST; j++) {
            int64_t sav = dist_at(inst, 0, i) + dist_at(inst, 0, j) - dist_at(inst, i, j);
            int64_t su = sav > 0 ? sav : 0;
            pairs[pc++] = (su << 14) | ((N_CUST - i) << 7) | (N_CUST - j);
        }
    }
    shell_sort_desc(pairs, pc);

    for (int64_t p = 0; p < pc; p++) {
        int64_t pk = pairs[p];
        int64_t sav = pk >> 14;
        if (sav <= 0) break;
        int64_t ci = N_CUST - ((pk >> 7) & 127);
        int64_t cj = N_CUST - (pk & 127);
        int64_t ri = cust_rt[ci];
        int64_t rj = cust_rt[cj];
        if (ri == rj) continue;
        if (sol->rload[ri] + sol->rload[rj] > CAP) continue;
        int64_t li = sol->rlen[ri];
        int64_t lj = sol->rlen[rj];
        int64_t bi = ri * STRIDE;
        int64_t bj = rj * STRIDE;
        int i_start = (sol->rt[bi] == ci);
        int i_end = (sol->rt[bi + li - 1] == ci);
        int j_start = (sol->rt[bj] == cj);
        int j_end = (sol->rt[bj + lj - 1] == cj);
        if ((!i_start && !i_end) || (!j_start && !j_end)) continue;

        if (!i_end) rev_slice(sol->rt, bi, 0, li - 1);
        if (!j_start) rev_slice(sol->rt, bj, 0, lj - 1);

        for (int64_t k = 0; k < lj; k++) {
            int64_t node = sol->rt[bj + k];
            sol->rt[bi + li + k] = node;
            cust_rt[node] = ri;
        }
        sol->rlen[ri] = li + lj;
        sol->rload[ri] = sol->rload[ri] + sol->rload[rj];
        sol->rcost[ri] = sol->rcost[ri] + sol->rcost[rj] - sav;
        sol->rlen[rj] = 0;
        sol->rload[rj] = 0;
        sol->rcost[rj] = 0;
    }

    int64_t wr = 0;
    for (int64_t r = 0; r < N_CUST; r++) {
        int64_t len = sol->rlen[r];
        if (len > 0) {
            if (wr != r) {
                for (int64_t k = 0; k < len; k++) {
                    sol->rt[wr * STRIDE + k] = sol->rt[r * STRIDE + k];
                }
                sol->rlen[wr] = len;
                sol->rload[wr] = sol->rload[r];
                sol->rcost[wr] = sol->rcost[r];
            }
            wr++;
        }
    }
    sol->n_routes = wr;
}

static int ls_two_opt(const Inst *inst, Sol *sol) {
    int any = 0;
    for (int64_t r = 0; r < sol->n_routes; r++) {
        int64_t len = sol->rlen[r];
        if (len < 2) continue;
        int64_t base = r * STRIDE;
        for (;;) {
            int64_t best_d = 0;
            int64_t best_i = -1;
            int64_t best_j = -1;
            for (int64_t i = 0; i < len - 1; i++) {
                int64_t pi = (i == 0) ? 0 : sol->rt[base + i - 1];
                int64_t ui = sol->rt[base + i];
                for (int64_t j = i + 1; j < len; j++) {
                    int64_t uj = sol->rt[base + j];
                    int64_t nj = (j + 1 == len) ? 0 : sol->rt[base + j + 1];
                    int64_t d = dist_at(inst, pi, uj) + dist_at(inst, ui, nj)
                              - dist_at(inst, pi, ui) - dist_at(inst, uj, nj);
                    if (d < best_d) {
                        best_d = d;
                        best_i = i;
                        best_j = j;
                    }
                }
            }
            if (best_d < 0) {
                rev_slice(sol->rt, base, best_i, best_j);
                sol->rcost[r] += best_d;
                sol->m_2opt++;
                any = 1;
            } else {
                break;
            }
        }
    }
    return any;
}

static int64_t red_node(const int64_t *rt, int64_t base, int64_t len, int64_t i, int64_t k, int64_t idx) {
    if (idx < 0 || idx >= len - k) return 0;
    return (idx < i) ? rt[base + idx] : rt[base + idx + k];
}

static int ls_or_opt(const Inst *inst, Sol *sol) {
    int any = 0;
    int64_t tmp[STRIDE];
    for (int64_t r = 0; r < sol->n_routes; r++) {
        int64_t len = sol->rlen[r];
        if (len < 2) continue;
        int64_t base = r * STRIDE;
        for (;;) {
            int64_t best_d = 0;
            int64_t best_k = 0;
            int64_t best_i = -1;
            int64_t best_pos = -1;
            for (int64_t k = 1; k <= 3; k++) {
                if (len <= k) break;
                int64_t red_len = len - k;
                for (int64_t i = 0; i <= red_len; i++) {
                    int64_t first = sol->rt[base + i];
                    int64_t last = sol->rt[base + i + k - 1];
                    int64_t a = (i == 0) ? 0 : sol->rt[base + i - 1];
                    int64_t b = (i + k == len) ? 0 : sol->rt[base + i + k];
                    int64_t rm_d = dist_at(inst, a, b) - dist_at(inst, a, first) - dist_at(inst, last, b);
                    for (int64_t pos = 0; pos <= red_len; pos++) {
                        if (pos == i) continue;
                        int64_t p = red_node(sol->rt, base, len, i, k, pos - 1);
                        int64_t q = red_node(sol->rt, base, len, i, k, pos);
                        int64_t d = rm_d + dist_at(inst, p, first) + dist_at(inst, last, q) - dist_at(inst, p, q);
                        if (d < best_d) {
                            best_d = d;
                            best_k = k;
                            best_i = i;
                            best_pos = pos;
                        }
                    }
                }
            }
            if (best_d < 0) {
                int64_t red_len = len - best_k;
                int64_t w = 0;
                for (int64_t idx = 0; idx < best_pos; idx++) {
                    tmp[w++] = red_node(sol->rt, base, len, best_i, best_k, idx);
                }
                for (int64_t t = 0; t < best_k; t++) {
                    tmp[w++] = sol->rt[base + best_i + t];
                }
                for (int64_t idx = best_pos; idx < red_len; idx++) {
                    tmp[w++] = red_node(sol->rt, base, len, best_i, best_k, idx);
                }
                for (int64_t t = 0; t < len; t++) {
                    sol->rt[base + t] = tmp[t];
                }
                sol->rcost[r] += best_d;
                sol->m_oropt++;
                any = 1;
            } else {
                break;
            }
        }
    }
    return any;
}

static int ls_relocate(const Inst *inst, Sol *sol) {
    int any = 0;
    for (;;) {
        int64_t best_d = 0;
        int64_t best_rm = 0;
        int64_t best_ins = 0;
        int64_t b_r1 = -1, b_i = -1, b_r2 = -1, b_j = -1;
        for (int64_t r1 = 0; r1 < sol->n_routes; r1++) {
            int64_t l1 = sol->rlen[r1];
            int64_t b1 = r1 * STRIDE;
            for (int64_t i = 0; i < l1; i++) {
                int64_t u = sol->rt[b1 + i];
                int64_t du = inst->dem[u];
                int64_t p1 = (i == 0) ? 0 : sol->rt[b1 + i - 1];
                int64_t n1 = (i + 1 == l1) ? 0 : sol->rt[b1 + i + 1];
                int64_t rm_d = dist_at(inst, p1, n1) - dist_at(inst, p1, u) - dist_at(inst, u, n1);
                for (int64_t r2 = 0; r2 < sol->n_routes; r2++) {
                    if (r2 == r1) continue;
                    if (sol->rload[r2] + du > CAP) continue;
                    int64_t l2 = sol->rlen[r2];
                    int64_t b2 = r2 * STRIDE;
                    for (int64_t j = 0; j <= l2; j++) {
                        int64_t p2 = (j == 0) ? 0 : sol->rt[b2 + j - 1];
                        int64_t n2 = (j == l2) ? 0 : sol->rt[b2 + j];
                        int64_t ins_d = dist_at(inst, p2, u) + dist_at(inst, u, n2) - dist_at(inst, p2, n2);
                        int64_t d = rm_d + ins_d;
                        if (d < best_d) {
                            best_d = d;
                            best_rm = rm_d;
                            best_ins = ins_d;
                            b_r1 = r1;
                            b_i = i;
                            b_r2 = r2;
                            b_j = j;
                        }
                    }
                }
            }
        }
        if (best_d < 0) {
            int64_t b1 = b_r1 * STRIDE;
            int64_t l1 = sol->rlen[b_r1];
            int64_t u = sol->rt[b1 + b_i];
            int64_t du = inst->dem[u];
            for (int64_t t = b_i; t < l1 - 1; t++) {
                sol->rt[b1 + t] = sol->rt[b1 + t + 1];
            }
            sol->rlen[b_r1] = l1 - 1;
            sol->rload[b_r1] -= du;
            sol->rcost[b_r1] += best_rm;

            int64_t b2 = b_r2 * STRIDE;
            int64_t l2 = sol->rlen[b_r2];
            for (int64_t t = l2; t > b_j; t--) {
                sol->rt[b2 + t] = sol->rt[b2 + t - 1];
            }
            sol->rt[b2 + b_j] = u;
            sol->rlen[b_r2] = l2 + 1;
            sol->rload[b_r2] += du;
            sol->rcost[b_r2] += best_ins;

            if (sol->rlen[b_r1] == 0) {
                for (int64_t r = b_r1; r < sol->n_routes - 1; r++) {
                    int64_t nl = sol->rlen[r + 1];
                    for (int64_t t = 0; t < nl; t++) {
                        sol->rt[r * STRIDE + t] = sol->rt[(r + 1) * STRIDE + t];
                    }
                    sol->rlen[r] = nl;
                    sol->rload[r] = sol->rload[r + 1];
                    sol->rcost[r] = sol->rcost[r + 1];
                }
                sol->n_routes--;
            }
            sol->m_reloc++;
            any = 1;
        } else {
            break;
        }
    }
    return any;
}

static int64_t total_sol_cost(const Sol *sol) {
    int64_t sum = 0;
    for (int64_t r = 0; r < sol->n_routes; r++) sum += sol->rcost[r];
    return sum;
}

static int verify_sol(const Inst *inst, const Sol *sol) {
    int seen[N_NODES];
    for (int i = 0; i < N_NODES; i++) seen[i] = 0;
    for (int64_t r = 0; r < sol->n_routes; r++) {
        int64_t len = sol->rlen[r];
        if (len <= 0) return 0;
        int64_t prev = 0;
        int64_t cost = 0;
        int64_t load = 0;
        for (int64_t k = 0; k < len; k++) {
            int64_t c = sol->rt[r * STRIDE + k];
            if (c < 1 || c > N_CUST || seen[c]) return 0;
            seen[c] = 1;
            cost += dist_at(inst, prev, c);
            load += inst->dem[c];
            prev = c;
        }
        cost += dist_at(inst, prev, 0);
        if (load != sol->rload[r] || load > CAP || cost != sol->rcost[r]) return 0;
    }
    for (int i = 1; i <= N_CUST; i++) {
        if (!seen[i]) return 0;
    }
    return 1;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !*s) return def_val;
    int64_t acc = 0;
    for (int i = 0; s[i]; i++) {
        if (s[i] < '0' || s[i] > '9' || acc > 100000) return def_val;
        acc = acc * 10 + (s[i] - '0');
    }
    return (acc > 0 && acc <= 1000000) ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int n_inst = 16 * scale;

    Inst inst;
    Sol sol;
    int64_t seed = 104729;
    int64_t tot_routes = 0;
    int64_t tot_init = 0;
    int64_t tot_final = 0;
    int64_t tot_2opt = 0;
    int64_t tot_oropt = 0;
    int64_t tot_reloc = 0;
    int64_t valid_cnt = 0;
    uint64_t h = 14695981039346656037ULL;

    for (int it = 0; it < n_inst; it++) {
        seed = gen_inst(&inst, seed + 7919);
        clarke_wright(&inst, &sol);
        tot_init += total_sol_cost(&sol);

        for (int pass = 0; pass < MAX_PASSES; pass++) {
            int a = ls_two_opt(&inst, &sol);
            int b = ls_or_opt(&inst, &sol);
            int c = ls_relocate(&inst, &sol);
            if (!a && !b && !c) break;
        }

        int ok = verify_sol(&inst, &sol);
        valid_cnt += ok;
        tot_routes += sol.n_routes;
        tot_final += total_sol_cost(&sol);
        tot_2opt += sol.m_2opt;
        tot_oropt += sol.m_oropt;
        tot_reloc += sol.m_reloc;

        h = fnv64_i32(h, sol.n_routes);
        for (int64_t r = 0; r < sol.n_routes; r++) {
            h = fnv64_i32(h, sol.rlen[r]);
            h = fnv64_i32(h, sol.rload[r]);
            h = fnv64_i32(h, sol.rcost[r]);
            for (int64_t k = 0; k < sol.rlen[r]; k++) {
                h = fnv64_i32(h, sol.rt[r * STRIDE + k]);
            }
        }
    }

    int64_t avg_cost = tot_final / n_inst;
    printf("vrp_vroom_local_search scale=%d instances=%d customers=%d cap=%d\n",
           scale, n_inst, N_CUST, CAP);
    printf("ls_stats routes=%lld init_cost=%lld final_cost=%lld two_opt=%lld or_opt=%lld relocate=%lld\n",
           (long long)tot_routes, (long long)tot_init, (long long)tot_final,
           (long long)tot_2opt, (long long)tot_oropt, (long long)tot_reloc);
    printf("metrics avg_cost_e2=%lld valid=%lld/%d fnv64=%016llx\n",
           (long long)avg_cost, (long long)valid_cnt, n_inst, (unsigned long long)h);
    return 0;
}
