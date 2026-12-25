/*
 * Deterministic Linear-Scan + Chaitin-Briggs Graph-Coloring Register Allocator
 * Benchmark (C99 baseline).
 *
 * Evaluates `scale * 64` synthetic CFGs (24 blocks, 144 instructions, 48 vregs,
 * 8 physical registers) through backward dataflow liveness, instruction-level
 * interference graph construction, linear-scan allocation with move-hinting and
 * live-interval splitting, Chaitin-Briggs graph coloring with Briggs conservative
 * coalescing, and independent conflict + spill-cost verification.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    FUNCS_PER_SCALE = 64,
    N_BLK = 24,
    INSNS_PER_BLK = 6,
    N_INSN = 144,
    N_VREG = 48,
    K_REGS = 8,
    MAX_MOVES = 64
};

#define MASK48 281474976710655LL
#define M32 4294967295LL

typedef struct {
    int64_t hi;
    int64_t lo;
} U64;

typedef struct {
    int succ0[N_BLK];
    int succ1[N_BLK];
    int depth[N_BLK];
    int op[N_INSN];
    int dst[N_INSN];
    int s1[N_INSN];
    int s2[N_INSN];
    int mv_u[MAX_MOVES];
    int mv_v[MAX_MOVES];
    int n_mv;
} Cfg;

typedef struct {
    int64_t live_in[N_BLK];
    int64_t live_out[N_BLK];
    int64_t adj[N_VREG];
    int iv_start[N_VREG];
    int iv_end[N_VREG];
    int64_t spill_cost[N_VREG];
} Liveness;

typedef struct {
    int reg[N_VREG];
    int split_pos[N_VREG];
    int spills;
    int splits;
    int64_t cost;
} LsRes;

typedef struct {
    int reg[N_VREG];
    int coalesced;
    int spills;
    int64_t cost;
} GcRes;

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static U64 fnv64_init(void) {
    U64 h;
    h.hi = 3421674724LL;
    h.lo = 2216829733LL;
    return h;
}

static U64 fnv64_byte(U64 h, int64_t b) {
    int64_t lo = (h.lo & M32) ^ (b & 255LL);
    int64_t lo_p = lo * 435LL;
    int64_t hi_p = (h.hi & M32) * 435LL + lo * 256LL + (lo_p >> 32);
    U64 out;
    out.hi = hi_p & M32;
    out.lo = lo_p & M32;
    return out;
}

static U64 fnv64_u32(U64 h, int64_t v) {
    h = fnv64_byte(h, v);
    h = fnv64_byte(h, v >> 8);
    h = fnv64_byte(h, v >> 16);
    return fnv64_byte(h, v >> 24);
}

static U64 fnv64_i64(U64 h, int64_t v) {
    h = fnv64_u32(h, v & M32);
    return fnv64_u32(h, (v >> 32) & M32);
}

static int parse_pos_int(const char *s, int def_val) {
    int64_t acc = 0;
    int len = 0;
    for (const char *p = s; *p != '\0'; p++) {
        int b = (unsigned char)*p;
        if (b < 48 || b > 57 || acc > 1000000LL) {
            return def_val;
        }
        acc = (acc & 1048575LL) * 10LL + (int64_t)(b - 48);
        len++;
    }
    if (len > 0 && acc > 0 && acc <= 1000000LL) {
        return (int)acc;
    }
    return def_val;
}

static int pop48(int64_t x0) {
    int64_t x1 = x0 - ((x0 >> 1) & 93824992236885LL);
    int64_t x2 = (x1 & 56294995342131LL) + ((x1 >> 2) & 56294995342131LL);
    int64_t x3 = (x2 + (x2 >> 4)) & 16557351571215LL;
    int64_t x4 = x3 + (x3 >> 8);
    int64_t x5 = x4 + (x4 >> 16);
    return (int)((x5 + (x5 >> 32)) & 63LL);
}

static int loop_weight(int d) {
    if (d <= 0) {
        return 1;
    }
    if (d == 1) {
        return 10;
    }
    return 100;
}

static void gen_cfg(int64_t seed0, Cfg *c) {
    int64_t s = seed0;
    for (int b = 0; b < N_BLK; b++) {
        c->succ0[b] = (b + 1 < N_BLK) ? (b + 1) : -1;
        c->succ1[b] = -1;
        c->depth[b] = 0;
    }
    for (int b = 1; b < N_BLK - 2; b++) {
        s = lcg_next(s);
        int r = (int)((s >> 16) % 10);
        if (r < 2 && b >= 3 && b <= N_BLK - 4) {
            int span = 2 + (int)((s >> 8) % 3);
            int hdr = (b - span > 0) ? (b - span) : 1;
            c->succ1[b] = hdr;
            for (int j = hdr; j <= b; j++) {
                if (c->depth[j] < 2) {
                    c->depth[j] += 1;
                }
            }
        } else if (r < 5 && b + 2 < N_BLK) {
            int jmp = 2 + (int)((s >> 8) % 2);
            c->succ1[b] = (b + jmp < N_BLK) ? (b + jmp) : (N_BLK - 1);
        }
    }

    c->n_mv = 0;
    int next_v = 4;
    for (int b = 0; b < N_BLK; b++) {
        for (int k = 0; k < INSNS_PER_BLK; k++) {
            int pos = b * INSNS_PER_BLK + k;
            s = lcg_next(s);
            int r0 = (int)((s >> 16) & 1023);
            s = lcg_next(s);
            int r1 = (int)((s >> 16) & 1023);
            s = lcg_next(s);
            int r2 = (int)((s >> 16) & 1023);

            if (pos < 4) {
                c->op[pos] = 0;
                c->dst[pos] = pos;
                c->s1[pos] = (pos > 0) ? (pos - 1) : -1;
                c->s2[pos] = -1;
            } else {
                int lo = (next_v > 5) ? (next_v - 5) : 0;
                int span = next_v - lo;
                int op_kind = r0 % 10;
                int op = (op_kind < 4) ? 0 : ((op_kind < 8) ? 1 : 2);
                int fresh = ((k == 0 || k == 3) && next_v < N_VREG) ? 1 : 0;
                int dst = fresh ? next_v : (((r0 >> 4) % 10 == 0) ? (r1 % 3) : (lo + (r1 % span)));
                if (fresh) {
                    next_v += 1;
                }
                int src1 = (op == 1 && fresh) ? lo
                    : (((r1 >> 4) % 8 == 0) ? (r2 % 3) : (lo + (r2 % span)));
                if (op == 1 && src1 == dst) {
                    src1 = (dst > lo) ? (dst - 1) : lo;
                }
                int src2 = (op == 1) ? -1
                    : (((r2 >> 4) % 9 == 0) ? ((r0 + r2) % 3) : (lo + ((r0 + r2) % span)));
                c->op[pos] = op;
                c->dst[pos] = dst;
                c->s1[pos] = src1;
                c->s2[pos] = src2;
                if (op == 1 && dst != src1 && c->n_mv < MAX_MOVES) {
                    c->mv_u[c->n_mv] = dst;
                    c->mv_v[c->n_mv] = src1;
                    c->n_mv += 1;
                }
            }
        }
    }
}

static void compute_liveness(const Cfg *c, Liveness *lv) {
    int64_t blk_use[N_BLK];
    int64_t blk_def[N_BLK];
    int64_t use_wt[N_VREG];

    for (int v = 0; v < N_VREG; v++) {
        lv->adj[v] = 0;
        lv->iv_start[v] = N_INSN;
        lv->iv_end[v] = -1;
        use_wt[v] = 0;
    }

    for (int b = 0; b < N_BLK; b++) {
        int64_t bu = 0;
        int64_t bd = 0;
        int wt = loop_weight(c->depth[b]);
        for (int k = 0; k < INSNS_PER_BLK; k++) {
            int pos = b * INSNS_PER_BLK + k;
            int d = c->dst[pos];
            int u1 = c->s1[pos];
            int u2 = c->s2[pos];
            if (u1 >= 0) {
                int64_t m = 1LL << u1;
                if ((bd & m) == 0) {
                    bu |= m;
                }
                use_wt[u1] += wt;
            }
            if (u2 >= 0) {
                int64_t m = 1LL << u2;
                if ((bd & m) == 0) {
                    bu |= m;
                }
                use_wt[u2] += wt;
            }
            if (d >= 0) {
                bd |= (1LL << d);
                use_wt[d] += wt * 2;
            }
        }
        blk_use[b] = bu;
        blk_def[b] = bd;
        lv->live_in[b] = bu;
        lv->live_out[b] = 0;
    }

    for (int iter = 0; iter < 32; iter++) {
        int changed = 0;
        for (int b = N_BLK - 1; b >= 0; b--) {
            int64_t lo = 0;
            if (c->succ0[b] >= 0) {
                lo |= lv->live_in[c->succ0[b]];
            }
            if (c->succ1[b] >= 0) {
                lo |= lv->live_in[c->succ1[b]];
            }
            int64_t li = blk_use[b] | (lo & (MASK48 ^ blk_def[b]));
            if (lo != lv->live_out[b] || li != lv->live_in[b]) {
                lv->live_out[b] = lo;
                lv->live_in[b] = li;
                changed = 1;
            }
        }
        if (!changed) {
            break;
        }
    }

    for (int b = 0; b < N_BLK; b++) {
        int b_start = b * INSNS_PER_BLK;
        int b_end = b_start + INSNS_PER_BLK - 1;
        int64_t li = lv->live_in[b];
        int64_t lo = lv->live_out[b];
        for (int v = 0; v < N_VREG; v++) {
            int64_t m = 1LL << v;
            if ((li & m) != 0) {
                if (b_start < lv->iv_start[v]) lv->iv_start[v] = b_start;
                if (b_start > lv->iv_end[v]) lv->iv_end[v] = b_start;
            }
            if ((lo & m) != 0) {
                if (b_end < lv->iv_start[v]) lv->iv_start[v] = b_end;
                if (b_end > lv->iv_end[v]) lv->iv_end[v] = b_end;
            }
        }
        int64_t live = lo;
        for (int k = INSNS_PER_BLK - 1; k >= 0; k--) {
            int pos = b_start + k;
            int d = c->dst[pos];
            int u1 = c->s1[pos];
            int u2 = c->s2[pos];
            if (d >= 0) {
                if (pos < lv->iv_start[d]) lv->iv_start[d] = pos;
                if (pos > lv->iv_end[d]) lv->iv_end[d] = pos;
                int64_t interf = live & (MASK48 ^ (1LL << d));
                if (c->op[pos] == 1 && u1 >= 0) {
                    interf &= (MASK48 ^ (1LL << u1));
                }
                lv->adj[d] |= interf;
                for (int u = 0; u < N_VREG; u++) {
                    if ((interf & (1LL << u)) != 0) {
                        lv->adj[u] |= (1LL << d);
                    }
                }
                live &= (MASK48 ^ (1LL << d));
            }
            if (u1 >= 0) {
                if (pos < lv->iv_start[u1]) lv->iv_start[u1] = pos;
                if (pos > lv->iv_end[u1]) lv->iv_end[u1] = pos;
                live |= (1LL << u1);
            }
            if (u2 >= 0) {
                if (pos < lv->iv_start[u2]) lv->iv_start[u2] = pos;
                if (pos > lv->iv_end[u2]) lv->iv_end[u2] = pos;
                live |= (1LL << u2);
            }
        }
    }

    for (int v = 0; v < N_VREG; v++) {
        if (lv->iv_end[v] >= lv->iv_start[v]) {
            int64_t span = (int64_t)(lv->iv_end[v] - lv->iv_start[v] + 1);
            lv->spill_cost[v] = (use_wt[v] * 100LL) / (span + 1LL);
        } else {
            lv->spill_cost[v] = 0;
        }
    }
}

static void run_linear_scan(const Cfg *c, const Liveness *lv, LsRes *out) {
    int order[N_VREG];
    int n_act = 0;
    for (int v = 0; v < N_VREG; v++) {
        out->reg[v] = -1;
        out->split_pos[v] = -1;
        if (lv->iv_end[v] >= lv->iv_start[v]) {
            order[n_act++] = v;
        }
    }
    for (int i = 1; i < n_act; i++) {
        int key = order[i];
        int j = i - 1;
        while (j >= 0) {
            int prev = order[j];
            if (lv->iv_start[prev] > lv->iv_start[key] ||
                (lv->iv_start[prev] == lv->iv_start[key] && lv->iv_end[prev] > lv->iv_end[key]) ||
                (lv->iv_start[prev] == lv->iv_start[key] && lv->iv_end[prev] == lv->iv_end[key] && prev > key)) {
                order[j + 1] = prev;
                j--;
            } else {
                break;
            }
        }
        order[j + 1] = key;
    }

    int64_t hint_mask[N_VREG];
    for (int v = 0; v < N_VREG; v++) {
        hint_mask[v] = 0;
    }
    for (int i = 0; i < c->n_mv; i++) {
        int u = c->mv_u[i];
        int v = c->mv_v[i];
        hint_mask[u] |= (1LL << v);
        hint_mask[v] |= (1LL << u);
    }

    int active[K_REGS];
    int active_len = 0;
    int reg_used = 0;
    out->spills = 0;
    out->splits = 0;
    out->cost = 0;

    for (int idx = 0; idx < n_act; idx++) {
        int v = order[idx];
        int st = lv->iv_start[v];

        int new_len = 0;
        for (int a = 0; a < active_len; a++) {
            int u = active[a];
            if (lv->iv_end[u] < st) {
                reg_used &= ~(1 << out->reg[u]);
            } else {
                active[new_len++] = u;
            }
        }
        active_len = new_len;

        if (active_len < K_REGS) {
            int chosen = -1;
            for (int p = 0; p < N_VREG; p++) {
                if ((hint_mask[v] & (1LL << p)) != 0 && out->reg[p] >= 0 && out->split_pos[p] < 0) {
                    int pr = out->reg[p];
                    if ((reg_used & (1 << pr)) == 0) {
                        chosen = pr;
                        break;
                    }
                }
            }
            if (chosen < 0) {
                for (int r = 0; r < K_REGS; r++) {
                    if ((reg_used & (1 << r)) == 0) {
                        chosen = r;
                        break;
                    }
                }
            }
            out->reg[v] = chosen;
            reg_used |= (1 << chosen);
            active[active_len++] = v;
        } else {
            int vic_idx = 0;
            for (int a = 1; a < active_len; a++) {
                int u = active[a];
                int cur = active[vic_idx];
                if (lv->iv_end[u] > lv->iv_end[cur] ||
                    (lv->iv_end[u] == lv->iv_end[cur] && lv->spill_cost[u] < lv->spill_cost[cur]) ||
                    (lv->iv_end[u] == lv->iv_end[cur] && lv->spill_cost[u] == lv->spill_cost[cur] && u > cur)) {
                    vic_idx = a;
                }
            }
            int u = active[vic_idx];
            if (lv->iv_end[u] > lv->iv_end[v] && lv->spill_cost[u] <= lv->spill_cost[v] * 2LL) {
                int r = out->reg[u];
                out->split_pos[u] = st;
                out->reg[v] = r;
                active[vic_idx] = v;
                out->splits += 1;
                out->cost += (lv->spill_cost[u] + 1LL) / 2LL;
            } else {
                out->reg[v] = -1;
                out->spills += 1;
                out->cost += lv->spill_cost[v];
            }
        }
    }
}

static int uf_find(const int *uf, int x) {
    while (uf[x] != x) {
        x = uf[x];
    }
    return x;
}

static void run_graph_color(const Cfg *c, const Liveness *lv, GcRes *out) {
    int64_t g_adj[N_VREG];
    int64_t g_cost[N_VREG];
    int uf[N_VREG];
    int active_v[N_VREG];

    for (int v = 0; v < N_VREG; v++) {
        g_adj[v] = lv->adj[v];
        g_cost[v] = lv->spill_cost[v];
        uf[v] = v;
        active_v[v] = (lv->iv_end[v] >= lv->iv_start[v]) ? 1 : 0;
        out->reg[v] = -1;
    }

    out->coalesced = 0;
    for (int i = 0; i < c->n_mv; i++) {
        int ru = uf_find(uf, c->mv_u[i]);
        int rv = uf_find(uf, c->mv_v[i]);
        if (ru == rv || !active_v[ru] || !active_v[rv]) {
            continue;
        }
        if ((g_adj[ru] & (1LL << rv)) != 0) {
            continue;
        }
        int64_t comb = (g_adj[ru] | g_adj[rv]) & (MASK48 ^ (1LL << ru)) & (MASK48 ^ (1LL << rv));
        int hi_deg = 0;
        for (int w = 0; w < N_VREG; w++) {
            if ((comb & (1LL << w)) != 0) {
                int deg_w = pop48(g_adj[w]);
                if ((g_adj[w] & (1LL << ru)) != 0 && (g_adj[w] & (1LL << rv)) != 0) {
                    deg_w -= 1;
                }
                if (deg_w >= K_REGS) {
                    hi_deg += 1;
                }
            }
        }
        if (hi_deg < K_REGS) {
            int keep = (ru < rv) ? ru : rv;
            int drop = (ru < rv) ? rv : ru;
            uf[drop] = keep;
            g_adj[keep] = comb;
            g_cost[keep] += g_cost[drop];
            for (int w = 0; w < N_VREG; w++) {
                if ((g_adj[drop] & (1LL << w)) != 0) {
                    g_adj[w] = (g_adj[w] & (MASK48 ^ (1LL << drop))) | (1LL << keep);
                }
            }
            g_adj[drop] = 0;
            out->coalesced += 1;
        }
    }

    int sel_stk[N_VREG];
    int stk_len = 0;
    int64_t removed = 0;
    int n_canon = 0;
    for (int v = 0; v < N_VREG; v++) {
        if (active_v[v] && uf[v] == v) {
            n_canon += 1;
        } else {
            removed |= (1LL << v);
        }
    }

    for (int step = 0; step < n_canon; step++) {
        int pick = -1;
        for (int v = 0; v < N_VREG; v++) {
            if ((removed & (1LL << v)) == 0) {
                int deg = pop48(g_adj[v] & (MASK48 ^ removed));
                if (deg < K_REGS) {
                    pick = v;
                    break;
                }
            }
        }
        if (pick < 0) {
            int64_t best_metric = 1000000000000LL;
            for (int v = 0; v < N_VREG; v++) {
                if ((removed & (1LL << v)) == 0) {
                    int deg = pop48(g_adj[v] & (MASK48 ^ removed));
                    int64_t metric = (g_cost[v] * 16LL) / (int64_t)(deg + 1);
                    if (pick < 0 || metric < best_metric) {
                        best_metric = metric;
                        pick = v;
                    }
                }
            }
        }
        sel_stk[stk_len++] = pick;
        removed |= (1LL << pick);
    }

    out->spills = 0;
    out->cost = 0;
    for (int i = stk_len - 1; i >= 0; i--) {
        int v = sel_stk[i];
        int used = 0;
        int64_t nb = g_adj[v];
        for (int w = 0; w < N_VREG; w++) {
            if ((nb & (1LL << w)) != 0 && out->reg[w] >= 0) {
                used |= (1 << out->reg[w]);
            }
        }
        int col = -1;
        for (int r = 0; r < K_REGS; r++) {
            if ((used & (1 << r)) == 0) {
                col = r;
                break;
            }
        }
        out->reg[v] = col;
        if (col < 0) {
            out->spills += 1;
            out->cost += g_cost[v];
        }
    }

    for (int v = 0; v < N_VREG; v++) {
        if (active_v[v]) {
            out->reg[v] = out->reg[uf_find(uf, v)];
        }
    }
}

static int verify_allocs(const Liveness *lv, const LsRes *ls, const GcRes *gc) {
    int errs = 0;
    for (int u = 0; u < N_VREG; u++) {
        if (gc->reg[u] >= 0) {
            for (int v = u + 1; v < N_VREG; v++) {
                if ((lv->adj[u] & (1LL << v)) != 0 && gc->reg[v] == gc->reg[u]) {
                    errs += 1;
                }
            }
        }
    }
    for (int pos = 0; pos < N_INSN; pos++) {
        int used = 0;
        for (int v = 0; v < N_VREG; v++) {
            if (ls->reg[v] >= 0 && lv->iv_start[v] <= pos && pos <= lv->iv_end[v]) {
                if (ls->split_pos[v] < 0 || pos < ls->split_pos[v]) {
                    int bit = 1 << ls->reg[v];
                    if ((used & bit) != 0) {
                        errs += 1;
                    }
                    used |= bit;
                }
            }
        }
    }
    int64_t ls_chk = 0;
    int64_t gc_chk = 0;
    for (int v = 0; v < N_VREG; v++) {
        if (lv->iv_end[v] >= lv->iv_start[v]) {
            if (ls->reg[v] < 0) {
                ls_chk += lv->spill_cost[v];
            } else if (ls->split_pos[v] >= 0) {
                ls_chk += (lv->spill_cost[v] + 1LL) / 2LL;
            }
            if (gc->reg[v] < 0) {
                gc_chk += lv->spill_cost[v];
            }
        }
    }
    if (ls_chk != ls->cost) errs += 1;
    if (gc_chk != gc->cost) errs += 1;
    return errs;
}

int main(int argc, char **argv) {
    int scale = argc > 1 ? parse_pos_int(argv[1], 1) : 1;
    int n_funcs = scale * FUNCS_PER_SCALE;

    int64_t tot_ls_spills = 0;
    int64_t tot_ls_splits = 0;
    int64_t tot_ls_cost = 0;
    int64_t tot_gc_coal = 0;
    int64_t tot_gc_spills = 0;
    int64_t tot_gc_cost = 0;
    int64_t tot_errs = 0;
    U64 h = fnv64_init();

    Cfg cfg;
    Liveness lv;
    LsRes ls;
    GcRes gc;

    for (int f = 0; f < n_funcs; f++) {
        int64_t seed = (271828183LL + (int64_t)f * 2654435LL) & 2147483647LL;
        gen_cfg(seed, &cfg);
        compute_liveness(&cfg, &lv);
        run_linear_scan(&cfg, &lv, &ls);
        run_graph_color(&cfg, &lv, &gc);
        int errs = verify_allocs(&lv, &ls, &gc);

        tot_ls_spills += ls.spills;
        tot_ls_splits += ls.splits;
        tot_ls_cost += ls.cost;
        tot_gc_coal += gc.coalesced;
        tot_gc_spills += gc.spills;
        tot_gc_cost += gc.cost;
        tot_errs += errs;

        h = fnv64_u32(h, ls.spills);
        h = fnv64_u32(h, ls.splits);
        h = fnv64_i64(h, ls.cost);
        h = fnv64_u32(h, gc.coalesced);
        h = fnv64_u32(h, gc.spills);
        h = fnv64_i64(h, gc.cost);
        h = fnv64_u32(h, errs);
        for (int v = 0; v < N_VREG; v++) {
            int64_t packed = ((int64_t)(ls.reg[v] + 2) << 16) |
                             ((int64_t)(ls.split_pos[v] + 2) << 8) |
                             (int64_t)(gc.reg[v] + 2);
            h = fnv64_u32(h, packed);
        }
    }

    printf("compiler_regalloc_ls scale=%d funcs=%d blocks=%d vregs=%d kregs=%d\n",
           scale, n_funcs, N_BLK, N_VREG, K_REGS);
    printf("result ls_spills=%lld ls_splits=%lld ls_cost=%lld gc_coalesced=%lld "
           "gc_spills=%lld gc_cost=%lld verify_err=%lld fnv64=%08x%08x\n",
           (long long)tot_ls_spills, (long long)tot_ls_splits, (long long)tot_ls_cost,
           (long long)tot_gc_coal, (long long)tot_gc_spills, (long long)tot_gc_cost,
           (long long)tot_errs, (unsigned)(h.hi & M32), (unsigned)(h.lo & M32));
    return 0;
}
