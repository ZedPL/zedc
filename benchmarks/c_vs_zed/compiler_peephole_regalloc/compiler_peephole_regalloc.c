#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    N_BLOCKS = 8,
    BLK_INS = 8,
    N_INS = 64,
    N_VREGS = 48,
    K_REGS = 6,
    MAX_SLOTS = 48,
    FUNCS_PER_SCALE = 1024
};

enum {
    OP_NOP = 0,
    OP_CONST = 1,
    OP_PARAM = 2,
    OP_MOV = 3,
    OP_ADD = 4,
    OP_SUB = 5,
    OP_MUL = 6,
    OP_XOR = 7,
    OP_AND = 8,
    OP_ADDI = 9,
    OP_MULI = 10,
    OP_STORE = 11,
    OP_RET = 12
};

static const int64_t M32 = 4294967295LL;
static const int64_t M48 = 281474976710655LL;
static const int64_t FNV_HI0 = 3421674724LL;
static const int64_t FNV_LO0 = 2216829733LL;

typedef struct {
    int64_t hi;
    int64_t lo;
} U64;

typedef struct {
    int64_t edges[N_BLOCKS * 2];
    int64_t ins[N_INS * 4];
} FuncIR;

typedef struct {
    int64_t spills;
    int64_t slot_reuses;
    int64_t max_slots;
    int64_t ops_removed;
    int64_t copies_elided;
    int64_t peep_folded;
    int64_t dce_removed;
    int64_t live_ops;
    int64_t liveness_iters;
    U64 h;
} BenchAcc;

static int64_t bhas(int64_t m, int64_t b) {
    return (m & (1LL << b)) != 0;
}

static int64_t bset(int64_t m, int64_t b) {
    return m | (1LL << b);
}

static int64_t bclr(int64_t m, int64_t b) {
    return m & (M48 ^ (1LL << b));
}

static int64_t lcg(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static int64_t low_bit_reg(int64_t mask) {
    for (int64_t r = 0; r < K_REGS; r++) {
        if ((mask & (1LL << r)) != 0) return r;
    }
    return -1;
}

static U64 fnv_u32(U64 h, int64_t v) {
    for (int k = 0; k < 4; k++) {
        int64_t b = (v >> (k * 8)) & 255LL;
        int64_t x = h.lo ^ b;
        int64_t p = x * 435LL;
        h.hi = (h.hi * 435LL + (p >> 32) + ((x & 16777215LL) * 256LL)) & M32;
        h.lo = p & M32;
    }
    return h;
}

static U64 fnv_i64(U64 h, int64_t v) {
    return fnv_u32(fnv_u32(h, v & M32), (v >> 32) & M32);
}

static int64_t uses_s1(int64_t op) {
    return op >= OP_MOV && op <= OP_RET;
}

static int64_t uses_s2(int64_t op) {
    return (op >= OP_ADD && op <= OP_AND) || op == OP_RET;
}

static int64_t pick_vreg(int64_t nv, int64_t pc, int64_t r, int64_t wide) {
    int64_t phase_lo = (pc >= 32 && nv > 24) ? 22 : 0;
    int64_t lo = (!wide && nv - phase_lo > 12) ? (nv - 12) : phase_lo;
    int64_t span = nv - lo;
    int64_t v = lo + (r % span);
    if (v >= 4 && (v % 9) == 7) {
        v = (v - 1 >= lo) ? (v - 1) : lo;
    }
    return v;
}

static void gen_func(FuncIR *f, int64_t seed) {
    int64_t s = seed;
    for (int64_t b = 0; b < N_BLOCKS; b++) {
        s = lcg(s);
        int64_t r = (s >> 16) & 1023LL;
        int64_t s0 = (b + 1 < N_BLOCKS) ? (b + 1) : -1;
        int64_t s1 = -1;
        if (b == 3 || b == 6) {
            s1 = b - 2;
        } else if (b == 1 && (r % 2) == 0) {
            s1 = 3;
        } else if (b == 4 && (r % 3) == 0) {
            s1 = 6;
        }
        f->edges[b * 2] = s0;
        f->edges[b * 2 + 1] = s1;
    }

    int64_t nv = 0;
    for (int64_t pc = 0; pc < N_INS; pc++) {
        s = lcg(s);
        int64_t r0 = (s >> 16) & 1023LL;
        s = lcg(s);
        int64_t r1 = (s >> 16) & 1023LL;
        s = lcg(s);
        int64_t r2 = (s >> 16) & 1023LL;
        int64_t op = OP_NOP;
        int64_t dst = -1;
        int64_t a1 = 0;
        int64_t a2 = 0;

        if (pc < 4) {
            op = (pc < 2) ? OP_CONST : OP_PARAM;
            dst = nv;
            a1 = (pc < 2) ? pc : (pc - 2);
            a2 = 0;
            nv++;
        } else if (pc == N_INS - 1) {
            op = OP_RET;
            dst = -1;
            a1 = pick_vreg(nv, pc, r0, 1);
            a2 = pick_vreg(nv, pc, r1, 0);
        } else if (nv < N_VREGS && ((pc % 4) != 3 || (N_INS - 1 - pc) <= (N_VREGS - nv))) {
            dst = nv;
            nv++;
            int64_t kind = r0 % 12;
            int64_t u1 = pick_vreg(dst, pc, r1, (r0 & 1) == 0);
            int64_t u2 = pick_vreg(dst, pc, r2, (r1 & 1) == 0);
            if (kind == 0) {
                op = (pc == 32) ? OP_PARAM : OP_CONST;
                a1 = (pc == 32) ? 2 : (r1 % 31);
                a2 = 0;
            } else if (kind == 1 || kind == 2) {
                op = OP_MOV;
                a1 = u1;
                a2 = -1;
            } else if (kind == 3) {
                op = OP_ADDI;
                a1 = u1;
                a2 = ((r2 % 3) == 0) ? 0 : ((r2 % 15) + 1);
            } else if (kind == 4) {
                op = OP_MULI;
                a1 = u1;
                a2 = ((r2 % 4) == 0) ? 0 : ((r2 % 4) == 1) ? 1 : ((r2 % 7) + 2);
            } else if (kind == 5 || kind == 10) {
                op = OP_ADD;
                a1 = u1;
                a2 = u2;
            } else if (kind == 6 || kind == 11) {
                op = OP_SUB;
                a1 = u1;
                a2 = ((r2 % 5) == 0) ? u1 : u2;
            } else if (kind == 7) {
                op = OP_MUL;
                a1 = u1;
                a2 = u2;
            } else if (kind == 8) {
                op = OP_XOR;
                a1 = u1;
                a2 = ((r2 % 5) == 0) ? u1 : u2;
            } else {
                op = OP_AND;
                a1 = u1;
                a2 = ((r2 % 5) == 0) ? u1 : u2;
            }
        } else {
            op = OP_STORE;
            dst = -1;
            a1 = pick_vreg(nv, pc, r1, 1);
            a2 = r2 % 4;
        }
        f->ins[pc * 4] = op;
        f->ins[pc * 4 + 1] = dst;
        f->ins[pc * 4 + 2] = a1;
        f->ins[pc * 4 + 3] = a2;
    }
}

static int64_t eval_bin(int64_t op, int64_t x, int64_t y) {
    if (op == OP_ADD || op == OP_ADDI) return (x + y) & M32;
    if (op == OP_SUB) return (x - y) & M32;
    if (op == OP_MUL || op == OP_MULI) return ((x & 65535LL) * (y & 65535LL)) & M32;
    if (op == OP_XOR) return (x ^ y) & M32;
    return (x & y) & M32;
}

static void peephole_pre(FuncIR *f, BenchAcc *acc) {
    int64_t is_c[N_VREGS];
    int64_t cval[N_VREGS];
    int64_t alias[N_VREGS];
    for (int64_t v = 0; v < N_VREGS; v++) {
        is_c[v] = 0;
        cval[v] = 0;
        alias[v] = v;
    }

    for (int64_t pc = 0; pc < N_INS; pc++) {
        int64_t op = f->ins[pc * 4];
        int64_t dst = f->ins[pc * 4 + 1];
        int64_t s1 = f->ins[pc * 4 + 2];
        int64_t s2 = f->ins[pc * 4 + 3];
        if (op == OP_NOP) continue;

        if (uses_s1(op)) s1 = alias[s1];
        if (uses_s2(op)) s2 = alias[s2];

        int64_t folded = 0;
        if (op == OP_ADDI && s2 == 0) {
            op = OP_MOV;
            s2 = -1;
            folded = 1;
        } else if (op == OP_MULI && s2 == 1) {
            op = OP_MOV;
            s2 = -1;
            folded = 1;
        } else if (op == OP_MULI && s2 == 0) {
            op = OP_CONST;
            s1 = 0;
            s2 = 0;
            folded = 1;
        } else if ((op == OP_SUB || op == OP_XOR) && s1 == s2) {
            op = OP_CONST;
            s1 = 0;
            s2 = 0;
            folded = 1;
        } else if (op == OP_AND && s1 == s2) {
            op = OP_MOV;
            s2 = -1;
            folded = 1;
        } else if ((op == OP_ADDI || op == OP_MULI) && is_c[s1]) {
            s1 = eval_bin(op, cval[s1], s2);
            op = OP_CONST;
            s2 = 0;
            folded = 1;
        } else if (op >= OP_ADD && op <= OP_AND && is_c[s1] && is_c[s2]) {
            s1 = eval_bin(op, cval[s1], cval[s2]);
            op = OP_CONST;
            s2 = 0;
            folded = 1;
        }

        if (folded) acc->peep_folded++;

        if (dst >= 0) {
            if (op == OP_CONST) {
                is_c[dst] = 1;
                cval[dst] = s1;
            } else if (op == OP_MOV) {
                alias[dst] = s1;
                if (is_c[s1]) {
                    is_c[dst] = 1;
                    cval[dst] = cval[s1];
                }
            }
        }
        f->ins[pc * 4] = op;
        f->ins[pc * 4 + 1] = dst;
        f->ins[pc * 4 + 2] = s1;
        f->ins[pc * 4 + 3] = s2;
    }
}

static void dce_pass(FuncIR *f, BenchAcc *acc) {
    int64_t needed = 0;
    for (int64_t pc = N_INS - 1; pc >= 0; pc--) {
        int64_t op = f->ins[pc * 4];
        int64_t dst = f->ins[pc * 4 + 1];
        int64_t s1 = f->ins[pc * 4 + 2];
        int64_t s2 = f->ins[pc * 4 + 3];
        if (op == OP_NOP) continue;

        if (op == OP_STORE) {
            needed = bset(needed, s1);
        } else if (op == OP_RET) {
            needed = bset(bset(needed, s1), s2);
        } else if (dst >= 0 && bhas(needed, dst)) {
            if (uses_s1(op)) needed = bset(needed, s1);
            if (uses_s2(op)) needed = bset(needed, s2);
        } else {
            f->ins[pc * 4] = OP_NOP;
            f->ins[pc * 4 + 1] = -1;
            f->ins[pc * 4 + 2] = 0;
            f->ins[pc * 4 + 3] = 0;
            acc->ops_removed++;
            if (op == OP_MOV) {
                acc->copies_elided++;
            } else {
                acc->dce_removed++;
            }
        }
    }
}

static void liveness_intervals(const FuncIR *f, int64_t *iv_s, int64_t *iv_e, BenchAcc *acc) {
    int64_t use_b[N_BLOCKS];
    int64_t def_b[N_BLOCKS];
    int64_t in_b[N_BLOCKS];
    int64_t out_b[N_BLOCKS];

    for (int64_t b = 0; b < N_BLOCKS; b++) {
        int64_t u = 0;
        int64_t d = 0;
        for (int64_t k = 0; k < BLK_INS; k++) {
            int64_t pc = b * BLK_INS + k;
            int64_t op = f->ins[pc * 4];
            int64_t dst = f->ins[pc * 4 + 1];
            int64_t s1 = f->ins[pc * 4 + 2];
            int64_t s2 = f->ins[pc * 4 + 3];
            if (op == OP_NOP) continue;
            if (uses_s1(op) && !bhas(d, s1)) u = bset(u, s1);
            if (uses_s2(op) && !bhas(d, s2)) u = bset(u, s2);
            if (dst >= 0) d = bset(d, dst);
        }
        use_b[b] = u;
        def_b[b] = d;
        in_b[b] = u;
        out_b[b] = 0;
    }

    for (int64_t iter = 0; iter < 16; iter++) {
        int64_t changed = 0;
        acc->liveness_iters++;
        for (int64_t b = N_BLOCKS - 1; b >= 0; b--) {
            int64_t e0 = f->edges[b * 2];
            int64_t e1 = f->edges[b * 2 + 1];
            int64_t on = (e0 >= 0 ? in_b[e0] : 0) | (e1 >= 0 ? in_b[e1] : 0);
            int64_t inn = use_b[b] | (on & (M48 ^ def_b[b]));
            if (on != out_b[b] || inn != in_b[b]) {
                out_b[b] = on;
                in_b[b] = inn;
                changed = 1;
            }
        }
        if (!changed) break;
    }

    for (int64_t v = 0; v < N_VREGS; v++) {
        iv_s[v] = N_INS;
        iv_e[v] = -1;
    }

    for (int64_t b = 0; b < N_BLOCKS; b++) {
        int64_t bs = b * BLK_INS;
        int64_t be = bs + BLK_INS - 1;
        for (int64_t v = 0; v < N_VREGS; v++) {
            if (bhas(in_b[b], v)) {
                if (bs < iv_s[v]) iv_s[v] = bs;
                if (bs > iv_e[v]) iv_e[v] = bs;
            }
            if (bhas(out_b[b], v)) {
                if (be < iv_s[v]) iv_s[v] = be;
                if (be > iv_e[v]) iv_e[v] = be;
            }
        }
        for (int64_t pc = bs; pc <= be; pc++) {
            int64_t op = f->ins[pc * 4];
            int64_t dst = f->ins[pc * 4 + 1];
            int64_t s1 = f->ins[pc * 4 + 2];
            int64_t s2 = f->ins[pc * 4 + 3];
            if (op == OP_NOP) continue;
            if (dst >= 0) {
                if (pc < iv_s[dst]) iv_s[dst] = pc;
                if (pc > iv_e[dst]) iv_e[dst] = pc;
            }
            if (uses_s1(op)) {
                if (pc < iv_s[s1]) iv_s[s1] = pc;
                if (pc > iv_e[s1]) iv_e[s1] = pc;
            }
            if (uses_s2(op)) {
                if (pc < iv_s[s2]) iv_s[s2] = pc;
                if (pc > iv_e[s2]) iv_e[s2] = pc;
            }
        }
    }
}

static int64_t alloc_spill_slot(
    int64_t *slot_end, int64_t *max_slots, int64_t cur_start, int64_t spill_end, BenchAcc *acc
) {
    for (int64_t s = 0; s < *max_slots; s++) {
        if (slot_end[s] < cur_start) {
            slot_end[s] = spill_end;
            acc->slot_reuses++;
            return s;
        }
    }
    int64_t s = *max_slots;
    *max_slots = s + 1;
    slot_end[s] = spill_end;
    return s;
}

static void insert_active(int64_t *av, int64_t *ae, int64_t *na, int64_t v, int64_t en) {
    int64_t pos = *na;
    while (pos > 0 && (ae[pos - 1] > en || (ae[pos - 1] == en && av[pos - 1] > v))) {
        av[pos] = av[pos - 1];
        ae[pos] = ae[pos - 1];
        pos--;
    }
    av[pos] = v;
    ae[pos] = en;
    (*na)++;
}

static void linear_scan(const int64_t *iv_s, const int64_t *iv_e, int64_t *loc, BenchAcc *acc) {
    int64_t order[N_VREGS];
    int64_t n_live = 0;
    for (int64_t v = 0; v < N_VREGS; v++) {
        loc[v] = -1;
        if (iv_e[v] >= iv_s[v]) {
            int64_t pos = n_live;
            while (pos > 0) {
                int64_t pv = order[pos - 1];
                if (iv_s[pv] < iv_s[v] || (iv_s[pv] == iv_s[v] && iv_e[pv] <= iv_e[v])) break;
                order[pos] = pv;
                pos--;
            }
            order[pos] = v;
            n_live++;
        }
    }

    int64_t act_v[K_REGS];
    int64_t act_e[K_REGS];
    int64_t n_act = 0;
    int64_t free_regs = (1LL << K_REGS) - 1;
    int64_t slot_end[MAX_SLOTS];
    for (int64_t s = 0; s < MAX_SLOTS; s++) slot_end[s] = -1;
    int64_t max_slots = 0;

    for (int64_t i = 0; i < n_live; i++) {
        int64_t v = order[i];
        int64_t st = iv_s[v];
        int64_t en = iv_e[v];

        int64_t keep = 0;
        for (int64_t j = 0; j < n_act; j++) {
            if (act_e[j] < st) {
                free_regs = bset(free_regs, loc[act_v[j]]);
            } else {
                act_v[keep] = act_v[j];
                act_e[keep] = act_e[j];
                keep++;
            }
        }
        n_act = keep;

        if (free_regs != 0) {
            int64_t r = low_bit_reg(free_regs);
            free_regs = bclr(free_regs, r);
            loc[v] = r;
            insert_active(act_v, act_e, &n_act, v, en);
        } else {
            acc->spills++;
            int64_t last_v = act_v[n_act - 1];
            int64_t last_e = act_e[n_act - 1];
            if (last_e > en) {
                int64_t r = loc[last_v];
                int64_t sl = alloc_spill_slot(slot_end, &max_slots, st, last_e, acc);
                loc[last_v] = K_REGS + sl;
                loc[v] = r;
                n_act--;
                insert_active(act_v, act_e, &n_act, v, en);
            } else {
                int64_t sl = alloc_spill_slot(slot_end, &max_slots, st, en, acc);
                loc[v] = K_REGS + sl;
            }
        }
    }
    if (max_slots > acc->max_slots) acc->max_slots = max_slots;
}

static void post_ra_and_hash(FuncIR *f, const int64_t *loc, BenchAcc *acc) {
    for (int64_t b = 0; b < N_BLOCKS; b++) {
        int64_t last_store_pc = -1;
        int64_t last_store_slot = -1;
        for (int64_t k = 0; k < BLK_INS; k++) {
            int64_t pc = b * BLK_INS + k;
            int64_t op = f->ins[pc * 4];
            int64_t dst = f->ins[pc * 4 + 1];
            int64_t s1 = f->ins[pc * 4 + 2];
            int64_t s2 = f->ins[pc * 4 + 3];
            if (op == OP_NOP) continue;

            int64_t ldst = (dst >= 0) ? loc[dst] : -1;
            int64_t ls1 = uses_s1(op) ? loc[s1] : s1;
            int64_t ls2 = uses_s2(op) ? loc[s2] : s2;

            if (op == OP_MOV && ldst == ls1) {
                f->ins[pc * 4] = OP_NOP;
                acc->ops_removed++;
                acc->copies_elided++;
                continue;
            }
            if (op == OP_STORE) {
                if (last_store_pc >= 0 && last_store_slot == ls2) {
                    f->ins[last_store_pc * 4] = OP_NOP;
                    acc->ops_removed++;
                    acc->dce_removed++;
                }
                last_store_pc = pc;
                last_store_slot = ls2;
            } else {
                last_store_pc = -1;
                last_store_slot = -1;
            }
            f->ins[pc * 4 + 1] = ldst;
            f->ins[pc * 4 + 2] = ls1;
            f->ins[pc * 4 + 3] = ls2;
        }
    }

    for (int64_t pc = 0; pc < N_INS; pc++) {
        int64_t op = f->ins[pc * 4];
        if (op == OP_NOP) continue;
        acc->live_ops++;
        acc->h = fnv_i64(acc->h, op);
        acc->h = fnv_i64(acc->h, f->ins[pc * 4 + 1]);
        acc->h = fnv_i64(acc->h, f->ins[pc * 4 + 2]);
        acc->h = fnv_i64(acc->h, f->ins[pc * 4 + 3]);
    }
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (int i = 0; s[i]; i++) {
        if (s[i] < '0' || s[i] > '9' || acc > 1000000LL) return def_val;
        acc = acc * 10 + (s[i] - '0');
    }
    return (acc > 0 && acc <= 1000000LL) ? acc : def_val;
}

int main(int argc, char **argv) {
    int64_t scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int64_t n_funcs = scale * FUNCS_PER_SCALE;
    BenchAcc acc = {0, 0, 0, 0, 0, 0, 0, 0, 0, {FNV_HI0, FNV_LO0}};
    FuncIR f;
    int64_t iv_s[N_VREGS];
    int64_t iv_e[N_VREGS];
    int64_t loc[N_VREGS];

    for (int64_t fi = 0; fi < n_funcs; fi++) {
        gen_func(&f, 135792468LL + fi * 7919LL);
        peephole_pre(&f, &acc);
        dce_pass(&f, &acc);
        liveness_intervals(&f, iv_s, iv_e, &acc);
        linear_scan(iv_s, iv_e, loc, &acc);
        post_ra_and_hash(&f, loc, &acc);
    }

    acc.h = fnv_i64(acc.h, acc.spills);
    acc.h = fnv_i64(acc.h, acc.slot_reuses);
    acc.h = fnv_i64(acc.h, acc.max_slots);
    acc.h = fnv_i64(acc.h, acc.ops_removed);
    acc.h = fnv_i64(acc.h, acc.copies_elided);
    acc.h = fnv_i64(acc.h, acc.peep_folded);
    acc.h = fnv_i64(acc.h, acc.dce_removed);
    acc.h = fnv_i64(acc.h, acc.live_ops);

    printf("compiler_peephole_regalloc scale=%lld funcs=%lld regs=%d vregs=%d ins_per_fn=%d\n",
           (long long)scale, (long long)n_funcs, K_REGS, N_VREGS, N_INS);
    printf("regalloc spills=%lld slot_reuses=%lld max_slots=%lld liveness_iters=%lld\n",
           (long long)acc.spills, (long long)acc.slot_reuses,
           (long long)acc.max_slots, (long long)acc.liveness_iters);
    printf("cleanup ops_removed=%lld copies_elided=%lld peep_folded=%lld dce_removed=%lld "
           "live_ops=%lld fnv64=%08llx%08llx\n",
           (long long)acc.ops_removed, (long long)acc.copies_elided,
           (long long)acc.peep_folded, (long long)acc.dce_removed, (long long)acc.live_ops,
           (unsigned long long)acc.h.hi, (unsigned long long)acc.h.lo);
    return 0;
}
