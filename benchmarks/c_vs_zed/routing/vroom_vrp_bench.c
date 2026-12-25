/*
 * VROOOM Capacitated VRP Local Search Benchmark (C99 Reference).
 *
 * Deterministic N=128 customer CVRP solver:
 * - Clustered + scattered Euclidean instance generator (exact rounded centi-units)
 * - Clarke-Wright parallel savings initialization (Ciura Shellsort)
 * - Iterative Variable Neighborhood Descent:
 *   1. Intra-route 2-opt
 *   2. Intra-route Or-opt (chains of length 1..3)
 *   3. Inter-route Relocate
 *   4. Inter-route Cross-Exchange (segments of length 1..2)
 * - Exact feasibility verification & 64-bit FNV-1a tour hash
 *
 * Bit-exact parity with `vroom_vrp_bench.zed`.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define N_CUST 128
#define N_NODES 129
#define CAP 200
#define MAX_ROUTES 128
#define ROUTE_STRIDE 128
#define N_PAIRS 8128
#define BASE_INSTANCES 32
#define MAX_VND_ITERS 200
#define LCG_MASK 2147483647LL
#define LCG_MUL 1103515245LL
#define LCG_INC 12345LL
#define FNV_HI_INIT 3421674724ULL
#define FNV_LO_INIT 2216829733ULL
#define FNV_PRIME_LO 435ULL

static const int64_t SHELL_GAPS[9] = {1750, 701, 301, 132, 57, 23, 10, 4, 1};

typedef struct {
    uint64_t hi;
    uint64_t lo;
} Fnv64;

typedef struct {
    int64_t dist[N_NODES * N_NODES];
    int64_t dem[N_NODES];
} Instance;

typedef struct {
    int64_t rt[MAX_ROUTES * ROUTE_STRIDE];
    int64_t rlen[MAX_ROUTES];
    int64_t rload[MAX_ROUTES];
    int64_t rcost[MAX_ROUTES];
    int64_t tmp[ROUTE_STRIDE];
    int64_t nr;
    int64_t m2;
    int64_t mo;
    int64_t mr;
    int64_t mx;
} Sol;

static int64_t lcg_next(int64_t s) {
    return ((s & LCG_MASK) * LCG_MUL + LCG_INC) & LCG_MASK;
}

static int64_t clamp_coord(int64_t v) {
    if (v < 0) return 0;
    if (v > 1000) return 1000;
    return v;
}

static int64_t isqrt64(int64_t n) {
    if (n <= 0) return 0;
    int64_t lo = 0;
    int64_t hi = 283000;
    while (lo < hi) {
        int64_t mid = (lo + hi + 1) / 2;
        if (mid * mid <= n) {
            lo = mid;
        } else {
            hi = mid - 1;
        }
    }
    return lo;
}

static inline int64_t dat(const Instance *ins, int64_t a, int64_t b) {
    return ins->dist[a * N_NODES + b];
}

static Fnv64 fnv_u32(Fnv64 h, int64_t v) {
    uint64_t hi = h.hi;
    uint64_t lo = h.lo;
    uint64_t uv = (uint64_t)v & 0xffffffffULL;
    for (int k = 0; k < 4; k++) {
        uint64_t b = (uv >> (k * 8)) & 0xffULL;
        uint64_t x = lo ^ b;
        uint64_t p = x * FNV_PRIME_LO;
        hi = (hi * FNV_PRIME_LO + (p >> 32) + ((x & 0xffffffULL) << 8)) & 0xffffffffULL;
        lo = p & 0xffffffffULL;
    }
    Fnv64 out = {hi, lo};
    return out;
}

static Fnv64 fnv_i64(Fnv64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    h = fnv_u32(h, (int64_t)(uv & 0xffffffffULL));
    return fnv_u32(h, (int64_t)((uv >> 32) & 0xffffffffULL));
}

static void gen_instance(Instance *ins, int64_t inst_idx) {
    int64_t xs[N_NODES];
    int64_t ys[N_NODES];
    int64_t cx[4];
    int64_t cy[4];
    int64_t s = lcg_next((inst_idx * 48271LL + 1234567LL) & LCG_MASK);
    xs[0] = 500;
    ys[0] = 500;
    ins->dem[0] = 0;
    for (int c = 0; c < 4; c++) {
        s = lcg_next(s);
        cx[c] = 180 + (s % 641);
        s = lcg_next(s);
        cy[c] = 180 + (s % 641);
    }
    for (int i = 1; i <= N_CUST; i++) {
        s = lcg_next(s);
        int64_t r1 = s;
        s = lcg_next(s);
        int64_t r2 = s;
        s = lcg_next(s);
        int64_t r3 = s;
        if (i <= 96) {
            int c = (i - 1) & 3;
            xs[i] = clamp_coord(cx[c] + (r1 % 241) - 120);
            ys[i] = clamp_coord(cy[c] + (r2 % 241) - 120);
        } else {
            xs[i] = r1 % 1001;
            ys[i] = r2 % 1001;
        }
        ins->dem[i] = 5 + (r3 % 31);
    }
    for (int a = 0; a < N_NODES; a++) {
        ins->dist[a * N_NODES + a] = 0;
        for (int b = a + 1; b < N_NODES; b++) {
            int64_t dx = xs[a] - xs[b];
            int64_t dy = ys[a] - ys[b];
            int64_t d2 = dx * dx + dy * dy;
            int64_t d = (isqrt64(4 * d2 * 10000LL) + 1) / 2;
            ins->dist[a * N_NODES + b] = d;
            ins->dist[b * N_NODES + a] = d;
        }
    }
}

static int64_t route_cost(const Instance *ins, const int64_t *rt, int64_t base, int64_t len) {
    if (len <= 0) return 0;
    int64_t cost = dat(ins, 0, rt[base]);
    for (int64_t k = 0; k + 1 < len; k++) {
        cost += dat(ins, rt[base + k], rt[base + k + 1]);
    }
    cost += dat(ins, rt[base + len - 1], 0);
    return cost;
}

static void rev_seg(int64_t *rt, int64_t base, int64_t i, int64_t j) {
    while (i < j) {
        int64_t t = rt[base + i];
        rt[base + i] = rt[base + j];
        rt[base + j] = t;
        i++;
        j--;
    }
}

static void clarke_wright_init(const Instance *ins, Sol *sol, int64_t *skeys) {
    int64_t idx = 0;
    for (int64_t i = 1; i <= N_CUST; i++) {
        int64_t d0i = dat(ins, 0, i);
        for (int64_t j = i + 1; j <= N_CUST; j++) {
            int64_t sav = d0i + dat(ins, 0, j) - dat(ins, i, j);
            skeys[idx++] = (sav + 1000LL) * 16384LL + (N_CUST - i) * 128LL + (N_CUST - j);
        }
    }
    for (int g = 0; g < 9; g++) {
        int64_t gap = SHELL_GAPS[g];
        for (int64_t i = gap; i < N_PAIRS; i++) {
            int64_t key = skeys[i];
            int64_t j = i;
            while (j >= gap && skeys[j - gap] < key) {
                skeys[j] = skeys[j - gap];
                j -= gap;
            }
            skeys[j] = key;
        }
    }
    int64_t route_of[N_NODES];
    route_of[0] = -1;
    for (int64_t r = 0; r < N_CUST; r++) {
        int64_t c = r + 1;
        sol->rt[r * ROUTE_STRIDE] = c;
        sol->rlen[r] = 1;
        sol->rload[r] = ins->dem[c];
        sol->rcost[r] = 0;
        route_of[c] = r;
    }
    for (int64_t p = 0; p < N_PAIRS; p++) {
        int64_t rem = skeys[p] & 16383LL;
        int64_t ci = N_CUST - (rem >> 7);
        int64_t cj = N_CUST - (rem & 127LL);
        int64_t r1 = route_of[ci];
        int64_t r2 = route_of[cj];
        if (r1 == r2) continue;
        if (sol->rload[r1] + sol->rload[r2] > CAP) continue;
        int64_t l1 = sol->rlen[r1];
        int64_t l2 = sol->rlen[r2];
        int64_t b1 = r1 * ROUTE_STRIDE;
        int64_t b2 = r2 * ROUTE_STRIDE;
        int i_first = (sol->rt[b1] == ci);
        int i_last = (sol->rt[b1 + l1 - 1] == ci);
        int j_first = (sol->rt[b2] == cj);
        int j_last = (sol->rt[b2 + l2 - 1] == cj);
        if ((!i_first && !i_last) || (!j_first && !j_last)) continue;
        if (!i_last) rev_seg(sol->rt, b1, 0, l1 - 1);
        if (!j_first) rev_seg(sol->rt, b2, 0, l2 - 1);
        for (int64_t k = 0; k < l2; k++) {
            int64_t c = sol->rt[b2 + k];
            sol->rt[b1 + l1 + k] = c;
            route_of[c] = r1;
        }
        sol->rlen[r1] = l1 + l2;
        sol->rload[r1] += sol->rload[r2];
        sol->rlen[r2] = 0;
        sol->rload[r2] = 0;
    }
    int64_t nr = 0;
    for (int64_t r = 0; r < N_CUST; r++) {
        int64_t len = sol->rlen[r];
        if (len > 0) {
            if (nr != r) {
                for (int64_t k = 0; k < len; k++) {
                    sol->rt[nr * ROUTE_STRIDE + k] = sol->rt[r * ROUTE_STRIDE + k];
                }
                sol->rlen[nr] = len;
                sol->rload[nr] = sol->rload[r];
            }
            sol->rcost[nr] = route_cost(ins, sol->rt, nr * ROUTE_STRIDE, len);
            nr++;
        }
    }
    sol->nr = nr;
    sol->m2 = 0;
    sol->mo = 0;
    sol->mr = 0;
    sol->mx = 0;
}

static int try_2opt(const Instance *ins, Sol *sol) {
    int any = 0;
    for (int64_t r = 0; r < sol->nr; r++) {
        int64_t len = sol->rlen[r];
        if (len < 2) continue;
        int64_t base = r * ROUTE_STRIDE;
        int64_t best_d = 0;
        int64_t best_i = -1;
        int64_t best_j = -1;
        for (int64_t i = 0; i + 1 < len; i++) {
            int64_t a = (i == 0) ? 0 : sol->rt[base + i - 1];
            int64_t b = sol->rt[base + i];
            int64_t dab = dat(ins, a, b);
            for (int64_t j = i + 1; j < len; j++) {
                int64_t c = sol->rt[base + j];
                int64_t d = (j + 1 == len) ? 0 : sol->rt[base + j + 1];
                int64_t delta = (dat(ins, a, c) + dat(ins, b, d)) - (dab + dat(ins, c, d));
                if (delta < best_d) {
                    best_d = delta;
                    best_i = i;
                    best_j = j;
                }
            }
        }
        if (best_d < 0) {
            rev_seg(sol->rt, base, best_i, best_j);
            sol->rcost[r] += best_d;
            sol->m2++;
            any = 1;
        }
    }
    return any;
}

static int try_oropt(const Instance *ins, Sol *sol) {
    int any = 0;
    for (int64_t r = 0; r < sol->nr; r++) {
        int64_t len = sol->rlen[r];
        if (len < 2) continue;
        int64_t base = r * ROUTE_STRIDE;
        int64_t best_d = 0;
        int64_t best_k = 0;
        int64_t best_i = -1;
        int64_t best_p = -1;
        for (int64_t k = 1; k <= 3 && k < len; k++) {
            for (int64_t i = 0; i + k <= len; i++) {
                int64_t u = sol->rt[base + i];
                int64_t v = sol->rt[base + i + k - 1];
                int64_t pi = (i == 0) ? 0 : sol->rt[base + i - 1];
                int64_t ni = (i + k == len) ? 0 : sol->rt[base + i + k];
                int64_t rm_d = dat(ins, pi, ni) - dat(ins, pi, u) - dat(ins, v, ni);
                for (int64_t pos = 0; pos <= len; pos++) {
                    if (pos >= i && pos <= i + k) continue;
                    int64_t pp = (pos == 0) ? 0 : sol->rt[base + pos - 1];
                    int64_t pn = (pos == len) ? 0 : sol->rt[base + pos];
                    int64_t delta = rm_d + dat(ins, pp, u) + dat(ins, v, pn) - dat(ins, pp, pn);
                    if (delta < best_d) {
                        best_d = delta;
                        best_k = k;
                        best_i = i;
                        best_p = pos;
                    }
                }
            }
        }
        if (best_d < 0) {
            int64_t out = 0;
            for (int64_t idx = 0; idx <= len; idx++) {
                if (idx == best_p) {
                    for (int64_t t = 0; t < best_k; t++) {
                        sol->tmp[out++] = sol->rt[base + best_i + t];
                    }
                }
                if (idx < len && (idx < best_i || idx >= best_i + best_k)) {
                    sol->tmp[out++] = sol->rt[base + idx];
                }
            }
            for (int64_t idx = 0; idx < len; idx++) {
                sol->rt[base + idx] = sol->tmp[idx];
            }
            sol->rcost[r] += best_d;
            sol->mo++;
            any = 1;
        }
    }
    return any;
}

static int try_relocate(const Instance *ins, Sol *sol) {
    int64_t best_d = 0;
    int64_t best_rm = 0;
    int64_t best_ins = 0;
    int64_t br1 = -1, bi = -1, br2 = -1, bj = -1;
    for (int64_t r1 = 0; r1 < sol->nr; r1++) {
        int64_t l1 = sol->rlen[r1];
        int64_t b1 = r1 * ROUTE_STRIDE;
        for (int64_t i = 0; i < l1; i++) {
            int64_t u = sol->rt[b1 + i];
            int64_t du = ins->dem[u];
            int64_t a = (i == 0) ? 0 : sol->rt[b1 + i - 1];
            int64_t b = (i + 1 == l1) ? 0 : sol->rt[b1 + i + 1];
            int64_t rm_d = dat(ins, a, b) - dat(ins, a, u) - dat(ins, u, b);
            for (int64_t r2 = 0; r2 < sol->nr; r2++) {
                if (r2 == r1) continue;
                if (sol->rload[r2] + du > CAP) continue;
                int64_t l2 = sol->rlen[r2];
                int64_t b2 = r2 * ROUTE_STRIDE;
                for (int64_t j = 0; j <= l2; j++) {
                    int64_t p = (j == 0) ? 0 : sol->rt[b2 + j - 1];
                    int64_t q = (j == l2) ? 0 : sol->rt[b2 + j];
                    int64_t ins_d = dat(ins, p, u) + dat(ins, u, q) - dat(ins, p, q);
                    int64_t delta = rm_d + ins_d;
                    if (delta < best_d) {
                        best_d = delta;
                        best_rm = rm_d;
                        best_ins = ins_d;
                        br1 = r1;
                        bi = i;
                        br2 = r2;
                        bj = j;
                    }
                }
            }
        }
    }
    if (best_d >= 0) return 0;
    int64_t b1 = br1 * ROUTE_STRIDE;
    int64_t l1 = sol->rlen[br1];
    int64_t u = sol->rt[b1 + bi];
    int64_t du = ins->dem[u];
    for (int64_t k = bi; k + 1 < l1; k++) {
        sol->rt[b1 + k] = sol->rt[b1 + k + 1];
    }
    sol->rlen[br1] = l1 - 1;
    sol->rload[br1] -= du;
    sol->rcost[br1] += best_rm;

    int64_t b2 = br2 * ROUTE_STRIDE;
    int64_t l2 = sol->rlen[br2];
    for (int64_t k = l2; k > bj; k--) {
        sol->rt[b2 + k] = sol->rt[b2 + k - 1];
    }
    sol->rt[b2 + bj] = u;
    sol->rlen[br2] = l2 + 1;
    sol->rload[br2] += du;
    sol->rcost[br2] += best_ins;

    if (sol->rlen[br1] == 0) {
        int64_t last = sol->nr - 1;
        if (br1 != last) {
            int64_t bl = last * ROUTE_STRIDE;
            int64_t ll = sol->rlen[last];
            for (int64_t k = 0; k < ll; k++) {
                sol->rt[b1 + k] = sol->rt[bl + k];
            }
            sol->rlen[br1] = ll;
            sol->rload[br1] = sol->rload[last];
            sol->rcost[br1] = sol->rcost[last];
        }
        sol->nr = last;
    }
    sol->mr++;
    return 1;
}

static int try_cross_exchange(const Instance *ins, Sol *sol) {
    int64_t best_d = 0;
    int64_t br1 = -1, bi1 = -1, bl1 = 0;
    int64_t br2 = -1, bi2 = -1, bl2 = 0;
    for (int64_t r1 = 0; r1 + 1 < sol->nr; r1++) {
        int64_t len1 = sol->rlen[r1];
        int64_t b1 = r1 * ROUTE_STRIDE;
        int64_t ld1 = sol->rload[r1];
        for (int64_t r2 = r1 + 1; r2 < sol->nr; r2++) {
            int64_t len2 = sol->rlen[r2];
            int64_t b2 = r2 * ROUTE_STRIDE;
            int64_t ld2 = sol->rload[r2];
            for (int64_t l1 = 1; l1 <= 2 && l1 <= len1; l1++) {
                for (int64_t i1 = 0; i1 + l1 <= len1; i1++) {
                    int64_t u1 = sol->rt[b1 + i1];
                    int64_t v1 = sol->rt[b1 + i1 + l1 - 1];
                    int64_t d1 = (l1 == 1) ? ins->dem[u1] : ins->dem[u1] + ins->dem[v1];
                    int64_t a1 = (i1 == 0) ? 0 : sol->rt[b1 + i1 - 1];
                    int64_t c1 = (i1 + l1 == len1) ? 0 : sol->rt[b1 + i1 + l1];
                    int64_t old1 = dat(ins, a1, u1) + dat(ins, v1, c1);
                    for (int64_t l2 = 1; l2 <= 2 && l2 <= len2; l2++) {
                        for (int64_t i2 = 0; i2 + l2 <= len2; i2++) {
                            int64_t u2 = sol->rt[b2 + i2];
                            int64_t v2 = sol->rt[b2 + i2 + l2 - 1];
                            int64_t d2 = (l2 == 1) ? ins->dem[u2] : ins->dem[u2] + ins->dem[v2];
                            if (ld1 - d1 + d2 > CAP || ld2 - d2 + d1 > CAP) continue;
                            int64_t a2 = (i2 == 0) ? 0 : sol->rt[b2 + i2 - 1];
                            int64_t c2 = (i2 + l2 == len2) ? 0 : sol->rt[b2 + i2 + l2];
                            int64_t old2 = dat(ins, a2, u2) + dat(ins, v2, c2);
                            int64_t new1 = dat(ins, a1, u2) + dat(ins, v2, c1);
                            int64_t new2 = dat(ins, a2, u1) + dat(ins, v1, c2);
                            int64_t delta = (new1 + new2) - (old1 + old2);
                            if (delta < best_d) {
                                best_d = delta;
                                br1 = r1;
                                bi1 = i1;
                                bl1 = l1;
                                br2 = r2;
                                bi2 = i2;
                                bl2 = l2;
                            }
                        }
                    }
                }
            }
        }
    }
    if (best_d >= 0) return 0;
    int64_t b1 = br1 * ROUTE_STRIDE;
    int64_t b2 = br2 * ROUTE_STRIDE;
    int64_t len1 = sol->rlen[br1];
    int64_t len2 = sol->rlen[br2];
    int64_t s1_0 = sol->rt[b1 + bi1];
    int64_t s1_1 = (bl1 == 2) ? sol->rt[b1 + bi1 + 1] : 0;
    int64_t s2_0 = sol->rt[b2 + bi2];
    int64_t s2_1 = (bl2 == 2) ? sol->rt[b2 + bi2 + 1] : 0;
    int64_t d1 = (bl1 == 1) ? ins->dem[s1_0] : ins->dem[s1_0] + ins->dem[s1_1];
    int64_t d2 = (bl2 == 1) ? ins->dem[s2_0] : ins->dem[s2_0] + ins->dem[s2_1];

    int64_t n1 = 0;
    for (int64_t k = 0; k < bi1; k++) sol->tmp[n1++] = sol->rt[b1 + k];
    sol->tmp[n1++] = s2_0;
    if (bl2 == 2) sol->tmp[n1++] = s2_1;
    for (int64_t k = bi1 + bl1; k < len1; k++) sol->tmp[n1++] = sol->rt[b1 + k];
    for (int64_t k = 0; k < n1; k++) sol->rt[b1 + k] = sol->tmp[k];
    sol->rlen[br1] = n1;
    sol->rload[br1] = sol->rload[br1] - d1 + d2;
    sol->rcost[br1] = route_cost(ins, sol->rt, b1, n1);

    int64_t n2 = 0;
    for (int64_t k = 0; k < bi2; k++) sol->tmp[n2++] = sol->rt[b2 + k];
    sol->tmp[n2++] = s1_0;
    if (bl1 == 2) sol->tmp[n2++] = s1_1;
    for (int64_t k = bi2 + bl2; k < len2; k++) sol->tmp[n2++] = sol->rt[b2 + k];
    for (int64_t k = 0; k < n2; k++) sol->rt[b2 + k] = sol->tmp[k];
    sol->rlen[br2] = n2;
    sol->rload[br2] = sol->rload[br2] - d2 + d1;
    sol->rcost[br2] = route_cost(ins, sol->rt, b2, n2);

    sol->mx++;
    return 1;
}

static int64_t verify_sol(const Instance *ins, const Sol *sol) {
    int64_t seen[N_NODES];
    for (int i = 0; i < N_NODES; i++) seen[i] = 0;
    for (int64_t r = 0; r < sol->nr; r++) {
        int64_t len = sol->rlen[r];
        if (len <= 0) return 0;
        int64_t base = r * ROUTE_STRIDE;
        int64_t load = 0;
        for (int64_t k = 0; k < len; k++) {
            int64_t c = sol->rt[base + k];
            if (c < 1 || c > N_CUST) return 0;
            seen[c]++;
            load += ins->dem[c];
        }
        if (load != sol->rload[r] || load > CAP) return 0;
        if (route_cost(ins, sol->rt, base, len) != sol->rcost[r]) return 0;
    }
    for (int i = 1; i <= N_CUST; i++) {
        if (seen[i] != 1) return 0;
    }
    return 1;
}

static int64_t parse_pos_int(const char *s, int64_t fallback) {
    if (!s || !s[0]) return fallback;
    int64_t v = 0;
    for (int i = 0; s[i]; i++) {
        if (s[i] < '0' || s[i] > '9') return fallback;
        v = v * 10 + (s[i] - '0');
    }
    return v > 0 ? v : fallback;
}

int main(int argc, char **argv) {
    int64_t scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int64_t n_inst = BASE_INSTANCES * scale;
    Instance *ins = (Instance *)malloc(sizeof(Instance));
    Sol *sol = (Sol *)malloc(sizeof(Sol));
    int64_t *skeys = (int64_t *)malloc((size_t)N_PAIRS * sizeof(int64_t));
    if (!ins || !sol || !skeys) return 1;

    int64_t tot_init_cost = 0;
    int64_t tot_final_cost = 0;
    int64_t tot_vehicles = 0;
    int64_t tot_m2 = 0, tot_mo = 0, tot_mr = 0, tot_mx = 0;
    int64_t valid_cnt = 0;
    Fnv64 h = {FNV_HI_INIT, FNV_LO_INIT};

    for (int64_t inst_idx = 0; inst_idx < n_inst; inst_idx++) {
        gen_instance(ins, inst_idx);
        clarke_wright_init(ins, sol, skeys);
        for (int64_t r = 0; r < sol->nr; r++) tot_init_cost += sol->rcost[r];

        for (int64_t it = 0; it < MAX_VND_ITERS; it++) {
            if (try_2opt(ins, sol)) continue;
            if (try_oropt(ins, sol)) continue;
            if (try_relocate(ins, sol)) continue;
            if (try_cross_exchange(ins, sol)) continue;
            break;
        }

        int64_t inst_cost = 0;
        for (int64_t r = 0; r < sol->nr; r++) inst_cost += sol->rcost[r];
        tot_final_cost += inst_cost;
        tot_vehicles += sol->nr;
        tot_m2 += sol->m2;
        tot_mo += sol->mo;
        tot_mr += sol->mr;
        tot_mx += sol->mx;
        valid_cnt += verify_sol(ins, sol);

        h = fnv_i64(h, inst_cost);
        h = fnv_i64(h, sol->nr);
        for (int64_t r = 0; r < sol->nr; r++) {
            int64_t len = sol->rlen[r];
            h = fnv_i64(h, len);
            h = fnv_i64(h, sol->rload[r]);
            int64_t base = r * ROUTE_STRIDE;
            for (int64_t k = 0; k < len; k++) {
                h = fnv_i64(h, sol->rt[base + k]);
            }
        }
    }

    printf("bench=vroom_vrp_bench scale=%lld instances=%lld customers=%d cap=%d\n",
           (long long)scale, (long long)n_inst, N_CUST, CAP);
    printf("costs init=%lld final=%lld vehicles=%lld valid=%lld/%lld\n",
           (long long)tot_init_cost, (long long)tot_final_cost, (long long)tot_vehicles,
           (long long)valid_cnt, (long long)n_inst);
    printf("moves two_opt=%lld or_opt=%lld relocate=%lld cross_ex=%lld\n",
           (long long)tot_m2, (long long)tot_mo, (long long)tot_mr, (long long)tot_mx);
    printf("digest tour_fnv64=%08llx%08llx\n",
           (unsigned long long)h.hi, (unsigned long long)h.lo);

    free(skeys);
    free(sol);
    free(ins);
    return 0;
}
