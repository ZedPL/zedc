/*
 * Deterministic 2-Watched-Literal DPLL 3-SAT Solver Benchmark (C99 Reference).
 *
 * Features:
 *   - 2-watched-literal (2WL) unit propagation with intrusive watch lists
 *   - Pure-literal detection + VSIDS-like conflict-activity branching
 *   - Iterative chronological backtracking with explicit trail & decision stack
 *   - Deterministic planted-SAT and phase-transition UNSAT 3-SAT suite (n=40, m=168, m/n=4.2)
 *   - Full clause-satisfaction verification (0 violations) and 64-bit FNV-1a checksum
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    NUM_VARS = 40,
    NUM_LITS = 80,
    NUM_CLAUSES = 168,
    BASE_FORMULAS = 32
};

static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;
static const int64_t LCG_MUL = 1103515245LL;
static const int64_t LCG_INC = 12345LL;
static const int64_t LCG_MOD = 2147483647LL;

static inline int64_t lcg_next(int64_t s) {
    return (s * LCG_MUL + LCG_INC) % LCG_MOD;
}

static inline uint64_t fnv64_step(uint64_t h, int64_t v) {
    h ^= (uint64_t)((uint32_t)v);
    h *= FNV64_PRIME;
    return h;
}

static inline int lit_val(const int *val, int lit) {
    int v = val[lit >> 1];
    if (v < 0) {
        return -1;
    }
    return v ^ (lit & 1);
}

static void generate_formula(int formula_id, int *clauses) {
    int64_t seed = 1337001LL + (int64_t)formula_id * 104729LL;
    int is_planted = (formula_id % 2 == 0) ? 1 : 0;
    int planted[NUM_VARS];

    for (int v = 0; v < NUM_VARS; v++) {
        seed = lcg_next(seed);
        planted[v] = (int)((seed >> 8) & 1LL);
    }

    for (int c = 0; c < NUM_CLAUSES; c++) {
        int v0 = 0;
        int v1 = 0;
        int v2 = 0;
        seed = lcg_next(seed);
        v0 = (int)((seed >> 4) % NUM_VARS);

        seed = lcg_next(seed);
        v1 = (int)((seed >> 4) % (NUM_VARS - 1));
        if (v1 >= v0) {
            v1 += 1;
        }

        seed = lcg_next(seed);
        v2 = (int)((seed >> 4) % (NUM_VARS - 2));
        int lo = (v0 < v1) ? v0 : v1;
        int hi = (v0 < v1) ? v1 : v0;
        if (v2 >= lo) {
            v2 += 1;
        }
        if (v2 >= hi) {
            v2 += 1;
        }

        seed = lcg_next(seed);
        int s0 = (int)((seed >> 8) & 1LL);
        int s1 = (int)((seed >> 9) & 1LL);
        int s2 = (int)((seed >> 10) & 1LL);

        if (is_planted) {
            int sat0 = planted[v0] ^ s0;
            int sat1 = planted[v1] ^ s1;
            int sat2 = planted[v2] ^ s2;
            if ((sat0 | sat1 | sat2) == 0) {
                seed = lcg_next(seed);
                int pick = (int)((seed >> 4) % 3);
                if (pick == 0) {
                    s0 ^= 1;
                } else if (pick == 1) {
                    s1 ^= 1;
                } else {
                    s2 ^= 1;
                }
            }
        }

        clauses[3 * c + 0] = (v0 << 1) | s0;
        clauses[3 * c + 1] = (v1 << 1) | s1;
        clauses[3 * c + 2] = (v2 << 1) | s2;
    }
}

typedef struct {
    int sat;
    int64_t decisions;
    int64_t propagations;
    int val[NUM_VARS];
} SolveResult;

static int propagate(
    int *clauses,
    int *watch_head,
    int *watch_next,
    int *val,
    int *trail,
    int *trail_len,
    int *prop_head,
    int64_t *propagations
) {
    while (*prop_head < *trail_len) {
        int v = trail[*prop_head];
        *prop_head += 1;
        /* The literal that just became FALSE */
        int flit = (v << 1) | val[v];

        int head = watch_head[flit];
        watch_head[flit] = -1;
        int cur = head;

        while (cur != -1) {
            int nxt = watch_next[cur];
            int c = cur >> 1;
            int base = 3 * c;
            int l0 = clauses[base];
            int l1 = clauses[base + 1];
            int l2 = clauses[base + 2];

            /* Ensure the falsified literal is in slot 1 (watch entry 2*c + 1) */
            int other = (cur & 1) == 0 ? l1 : l0;
            int other_val = lit_val(val, other);

            if (other_val == 1) {
                /* Clause already satisfied by the other watched literal */
                watch_next[cur] = watch_head[flit];
                watch_head[flit] = cur;
                cur = nxt;
                continue;
            }

            int l2_val = lit_val(val, l2);
            if (l2_val != 0) {
                /* Move watch from flit to l2 by swapping slot with slot 2 */
                if ((cur & 1) == 0) {
                    clauses[base] = l2;
                    clauses[base + 2] = l0;
                } else {
                    clauses[base + 1] = l2;
                    clauses[base + 2] = l1;
                }
                watch_next[cur] = watch_head[l2];
                watch_head[l2] = cur;
                cur = nxt;
                continue;
            }

            /* Keep current watch on flit */
            watch_next[cur] = watch_head[flit];
            watch_head[flit] = cur;

            if (other_val == 0) {
                /* Conflict! Re-attach remaining watch list entries to flit */
                int rem = nxt;
                while (rem != -1) {
                    int rnxt = watch_next[rem];
                    watch_next[rem] = watch_head[flit];
                    watch_head[flit] = rem;
                    rem = rnxt;
                }
                return c;
            }

            /* Unit propagation: assign other literal to true */
            int ov = other >> 1;
            val[ov] = 1 - (other & 1);
            trail[*trail_len] = ov;
            *trail_len += 1;
            *propagations += 1;
            cur = nxt;
        }
    }
    return -1;
}

static void pick_branch(
    const int *clauses,
    const int *val,
    const int *act,
    int *out_var,
    int *out_pol,
    int *out_pure
) {
    int pos_cnt[NUM_VARS];
    int neg_cnt[NUM_VARS];
    for (int v = 0; v < NUM_VARS; v++) {
        pos_cnt[v] = 0;
        neg_cnt[v] = 0;
    }

    for (int c = 0; c < NUM_CLAUSES; c++) {
        int l0 = clauses[3 * c];
        int l1 = clauses[3 * c + 1];
        int l2 = clauses[3 * c + 2];
        if (lit_val(val, l0) == 1 || lit_val(val, l1) == 1 || lit_val(val, l2) == 1) {
            continue;
        }
        int lits[3] = {l0, l1, l2};
        for (int k = 0; k < 3; k++) {
            int l = lits[k];
            int v = l >> 1;
            if (val[v] < 0) {
                if ((l & 1) == 0) {
                    pos_cnt[v] += 1;
                } else {
                    neg_cnt[v] += 1;
                }
            }
        }
    }

    int pure_var = -1;
    int pure_pol = 1;
    int pure_act = -1;

    int best_var = -1;
    int best_pol = 1;
    int best_act = -1;

    for (int v = 0; v < NUM_VARS; v++) {
        if (val[v] >= 0) {
            continue;
        }
        int pc = pos_cnt[v];
        int nc = neg_cnt[v];
        int a = act[v];
        if ((pc > 0 && nc == 0) || (nc > 0 && pc == 0)) {
            if (a > pure_act) {
                pure_act = a;
                pure_var = v;
                pure_pol = (pc > 0) ? 1 : 0;
            }
        }
        if (a > best_act) {
            best_act = a;
            best_var = v;
            best_pol = (pc >= nc) ? 1 : 0;
        }
    }

    if (pure_var >= 0) {
        *out_var = pure_var;
        *out_pol = pure_pol;
        *out_pure = 1;
    } else {
        *out_var = best_var;
        *out_pol = best_pol;
        *out_pure = 0;
    }
}

static SolveResult solve_formula(int *clauses) {
    SolveResult res;
    res.sat = 0;
    res.decisions = 0;
    res.propagations = 0;

    int watch_head[NUM_LITS];
    int watch_next[2 * NUM_CLAUSES];
    int act[NUM_VARS];
    int trail[NUM_VARS];
    int dec_var[NUM_VARS];
    int dec_pol[NUM_VARS];
    int dec_tried[NUM_VARS];
    int dec_tpos[NUM_VARS];

    for (int i = 0; i < NUM_LITS; i++) {
        watch_head[i] = -1;
    }
    for (int v = 0; v < NUM_VARS; v++) {
        res.val[v] = -1;
        act[v] = 0;
    }
    for (int c = 0; c < NUM_CLAUSES; c++) {
        int l0 = clauses[3 * c];
        int l1 = clauses[3 * c + 1];
        int l2 = clauses[3 * c + 2];
        act[l0 >> 1] += 1;
        act[l1 >> 1] += 1;
        act[l2 >> 1] += 1;

        int e0 = 2 * c;
        watch_next[e0] = watch_head[l0];
        watch_head[l0] = e0;

        int e1 = 2 * c + 1;
        watch_next[e1] = watch_head[l1];
        watch_head[l1] = e1;
    }

    int trail_len = 0;
    int prop_head = 0;
    int dec_depth = 0;
    int act_inc = 4;

    for (;;) {
        int conf = propagate(
            clauses, watch_head, watch_next, res.val,
            trail, &trail_len, &prop_head, &res.propagations
        );
        if (conf >= 0) {
            act[clauses[3 * conf] >> 1] += act_inc;
            act[clauses[3 * conf + 1] >> 1] += act_inc;
            act[clauses[3 * conf + 2] >> 1] += act_inc;
            act_inc += 1;
            if (act_inc > 100000) {
                for (int v = 0; v < NUM_VARS; v++) {
                    act[v] >>= 1;
                }
                act_inc = 16;
            }

            while (dec_depth > 0 && dec_tried[dec_depth - 1] == 1) {
                dec_depth -= 1;
                int tpos = dec_tpos[dec_depth];
                while (trail_len > tpos) {
                    trail_len -= 1;
                    res.val[trail[trail_len]] = -1;
                }
            }
            if (dec_depth == 0) {
                res.sat = 0;
                return res;
            }

            int d = dec_depth - 1;
            int tpos = dec_tpos[d];
            while (trail_len > tpos) {
                trail_len -= 1;
                res.val[trail[trail_len]] = -1;
            }
            int dv = dec_var[d];
            int npol = 1 - dec_pol[d];
            dec_pol[d] = npol;
            dec_tried[d] = 1;
            res.val[dv] = npol;
            trail[trail_len] = dv;
            trail_len += 1;
            prop_head = tpos;
            continue;
        }

        if (trail_len == NUM_VARS) {
            res.sat = 1;
            return res;
        }

        int bvar = -1;
        int bpol = 1;
        int bpure = 0;
        pick_branch(clauses, res.val, act, &bvar, &bpol, &bpure);
        if (bvar < 0) {
            res.sat = 1;
            return res;
        }

        res.decisions += 1;
        dec_var[dec_depth] = bvar;
        dec_pol[dec_depth] = bpol;
        dec_tried[dec_depth] = bpure;
        dec_tpos[dec_depth] = trail_len;
        dec_depth += 1;

        res.val[bvar] = bpol;
        trail[trail_len] = bvar;
        trail_len += 1;
    }
}

static int verify_assignment(const int *clauses, const int *val) {
    int viol = 0;
    for (int c = 0; c < NUM_CLAUSES; c++) {
        int s0 = lit_val(val, clauses[3 * c]);
        int s1 = lit_val(val, clauses[3 * c + 1]);
        int s2 = lit_val(val, clauses[3 * c + 2]);
        if (s0 != 1 && s1 != 1 && s2 != 1) {
            viol += 1;
        }
    }
    return viol;
}

static int parse_pos_int(const char *s, int def_val) {
    if (s == NULL || s[0] == '\0') {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9') {
            return def_val;
        }
        acc = acc * 10 + (s[i] - '0');
        if (acc > 1000000) {
            return def_val;
        }
    }
    return (acc > 0) ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int num_formulas = BASE_FORMULAS * scale;
    int sat_count = 0;
    int unsat_count = 0;
    int total_violations = 0;
    int64_t total_decisions = 0;
    int64_t total_propagations = 0;
    uint64_t chk = FNV64_OFFSET;

    int orig_clauses[3 * NUM_CLAUSES];
    int work_clauses[3 * NUM_CLAUSES];

    for (int f = 0; f < num_formulas; f++) {
        generate_formula(f, orig_clauses);
        for (int i = 0; i < 3 * NUM_CLAUSES; i++) {
            work_clauses[i] = orig_clauses[i];
        }
        SolveResult res = solve_formula(work_clauses);
        total_decisions += res.decisions;
        total_propagations += res.propagations;
        chk = fnv64_step(chk, res.sat);
        if (res.sat) {
            sat_count += 1;
            total_violations += verify_assignment(orig_clauses, res.val);
            for (int v = 0; v < NUM_VARS; v++) {
                chk = fnv64_step(chk, res.val[v]);
            }
        } else {
            unsat_count += 1;
        }
    }

    printf("bench=sat_dpll scale=%d formulas=%d vars=%d clauses=%d\n",
           scale, num_formulas, NUM_VARS, NUM_CLAUSES);
    printf("sat_count=%d unsat_count=%d violations=%d total_decisions=%lld total_propagations=%lld fnv64=%016llx\n",
           sat_count, unsat_count, total_violations,
           (long long)total_decisions, (long long)total_propagations,
           (unsigned long long)chk);
    return (total_violations == 0) ? 0 : 1;
}
