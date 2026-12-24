#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

enum {
    DEFAULT_INST = 10,
    MAX_VARS = 64,
    MAX_CLAUSES = 256,
    MAX_LITS = 768
};

typedef struct {
    int nvars;
    int nclauses;
    int lits[MAX_LITS];
    int c_off[MAX_CLAUSES];
    int c_len[MAX_CLAUSES];
    int lit_len;
} Formula;

typedef struct {
    int sat;
    int decisions;
    int propagations;
    int conflicts;
    int verified_ok;
    int verify_fail;
    uint32_t model_hash;
} SolveRes;

static int64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (int64_t)ts.tv_sec * 1000000000LL + (int64_t)ts.tv_nsec;
}

static inline uint32_t fnv_step(uint32_t h, uint32_t v) {
    h ^= v;
    h *= 16777619u;
    return h;
}

static inline int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) % 2147483647LL;
}

static void add_clause2(Formula *f, int a, int b) {
    int c = f->nclauses++;
    f->c_off[c] = f->lit_len;
    f->c_len[c] = 2;
    f->lits[f->lit_len++] = a;
    f->lits[f->lit_len++] = b;
}

static void add_clause3(Formula *f, int a, int b, int d) {
    int c = f->nclauses++;
    f->c_off[c] = f->lit_len;
    f->c_len[c] = 3;
    f->lits[f->lit_len++] = a;
    f->lits[f->lit_len++] = b;
    f->lits[f->lit_len++] = d;
}

static void gen_sat_instance(Formula *f, int inst_id) {
    f->nvars = 36;
    f->nclauses = 0;
    f->lit_len = 0;
    int64_t s = 104729LL + (int64_t)inst_id * 7919LL;
    int planted[MAX_VARS];
    for (int v = 0; v < f->nvars; v++) {
        s = lcg_next(s);
        planted[v] = (int)(s & 1LL);
    }
    int target = 152;
    while (f->nclauses < target) {
        s = lcg_next(s);
        int v0 = (int)(s % f->nvars);
        s = lcg_next(s);
        int v1 = (int)(s % f->nvars);
        if (v1 == v0) v1 = (v0 + 1) % f->nvars;
        s = lcg_next(s);
        int v2 = (int)(s % f->nvars);
        while (v2 == v0 || v2 == v1) v2 = (v2 + 1) % f->nvars;

        s = lcg_next(s);
        int sg0 = (int)(s & 1LL);
        s = lcg_next(s);
        int sg1 = (int)(s & 1LL);
        s = lcg_next(s);
        int sg2 = (int)(s & 1LL);

        int sat0 = (sg0 == 0) ? (planted[v0] == 1) : (planted[v0] == 0);
        int sat1 = (sg1 == 0) ? (planted[v1] == 1) : (planted[v1] == 0);
        int sat2 = (sg2 == 0) ? (planted[v2] == 1) : (planted[v2] == 0);
        if (sat0 || sat1 || sat2) {
            add_clause3(f, v0 * 2 + sg0, v1 * 2 + sg1, v2 * 2 + sg2);
        }
    }
}

static void gen_unsat_instance(Formula *f, int inst_id) {
    /* Permuted PHP(5, 4): 5 pigeons, 4 holes (20 vars) + 5 Tseitin vars = 25 vars */
    f->nvars = 25;
    f->nclauses = 0;
    f->lit_len = 0;
    int64_t s = 553177LL + (int64_t)inst_id * 104729LL;
    int perm[25];
    for (int i = 0; i < 25; i++) perm[i] = i;
    for (int i = 24; i > 0; i--) {
        s = lcg_next(s);
        int j = (int)(s % (i + 1));
        int t = perm[i];
        perm[i] = perm[j];
        perm[j] = t;
    }
    /* At-least-one hole per pigeon, split into two 3-clauses via Tseitin var */
    for (int p = 0; p < 5; p++) {
        int a = perm[p * 4 + 0] * 2;
        int b = perm[p * 4 + 1] * 2;
        int c = perm[p * 4 + 2] * 2;
        int d = perm[p * 4 + 3] * 2;
        int t = perm[20 + p] * 2;
        add_clause3(f, a, b, t);
        add_clause3(f, t ^ 1, c, d);
    }
    /* At-most-one pigeon per hole */
    for (int h = 0; h < 4; h++) {
        for (int p1 = 0; p1 < 5; p1++) {
            for (int p2 = p1 + 1; p2 < 5; p2++) {
                int l1 = perm[p1 * 4 + h] * 2 + 1;
                int l2 = perm[p2 * 4 + h] * 2 + 1;
                add_clause2(f, l1, l2);
            }
        }
    }
    /* Add 16 deterministic random 3-clauses to diversify watch-list traffic */
    for (int k = 0; k < 16; k++) {
        s = lcg_next(s);
        int v0 = (int)(s % 25);
        s = lcg_next(s);
        int v1 = (int)(s % 25);
        if (v1 == v0) v1 = (v0 + 1) % 25;
        s = lcg_next(s);
        int v2 = (int)(s % 25);
        while (v2 == v0 || v2 == v1) v2 = (v2 + 1) % 25;
        s = lcg_next(s);
        int sg0 = (int)(s & 1LL);
        s = lcg_next(s);
        int sg1 = (int)(s & 1LL);
        s = lcg_next(s);
        int sg2 = (int)(s & 1LL);
        add_clause3(f, v0 * 2 + sg0, v1 * 2 + sg1, v2 * 2 + sg2);
    }
}

static inline int lit_val(const int *val, int lit) {
    int v = val[lit >> 1];
    if (v == 0) return 0;
    if ((lit & 1) == 0) return v;
    return (v == 1) ? 2 : 1;
}

static int verify_model(const Formula *f, const int *val) {
    for (int c = 0; c < f->nclauses; c++) {
        int off = f->c_off[c];
        int clen = f->c_len[c];
        int ok = 0;
        for (int k = 0; k < clen; k++) {
            if (lit_val(val, f->lits[off + k]) == 1) {
                ok = 1;
                break;
            }
        }
        if (!ok) return 0;
    }
    return 1;
}

static SolveRes solve_formula(Formula *f) {
    SolveRes res = { 0, 0, 0, 0, 0, 0, 2166136261u };
    int nv = f->nvars;
    int nc = f->nclauses;
    int val[MAX_VARS];
    int activity[MAX_VARS];
    int watch_head[MAX_VARS * 2];
    int watch_next[MAX_CLAUSES * 2];
    int trail[MAX_VARS];
    int trail_lim[MAX_VARS];
    int dec_lit[MAX_VARS];
    int dec_flip[MAX_VARS];

    for (int v = 0; v < nv; v++) {
        val[v] = 0;
        activity[v] = 0;
        watch_head[v * 2] = -1;
        watch_head[v * 2 + 1] = -1;
    }
    for (int c = 0; c < nc; c++) {
        int l0 = f->lits[f->c_off[c]];
        int l1 = f->lits[f->c_off[c] + 1];
        watch_next[c * 2] = watch_head[l0];
        watch_head[l0] = c * 2;
        watch_next[c * 2 + 1] = watch_head[l1];
        watch_head[l1] = c * 2 + 1;
    }

    int trail_len = 0;
    int qhead = 0;
    int dlevel = 0;

    for (;;) {
        int conflict_clause = -1;
        while (qhead < trail_len && conflict_clause < 0) {
            int p = trail[qhead++];
            int flit = p ^ 1;
            int slot = watch_head[flit];
            int keep_head = -1;
            int keep_tail = -1;
            while (slot >= 0) {
                int nxt = watch_next[slot];
                int c = slot >> 1;
                int off = f->c_off[c];
                int clen = f->c_len[c];
                if (f->lits[off] == flit) {
                    int tmp = f->lits[off];
                    f->lits[off] = f->lits[off + 1];
                    f->lits[off + 1] = tmp;
                }
                int other = f->lits[off];
                int oval = lit_val(val, other);
                if (oval == 1) {
                    watch_next[slot] = -1;
                    if (keep_tail >= 0) watch_next[keep_tail] = slot;
                    else keep_head = slot;
                    keep_tail = slot;
                } else {
                    int rep = -1;
                    for (int k = 2; k < clen; k++) {
                        if (lit_val(val, f->lits[off + k]) != 2) {
                            rep = k;
                            break;
                        }
                    }
                    if (rep >= 0) {
                        int cand = f->lits[off + rep];
                        f->lits[off + rep] = flit;
                        f->lits[off + 1] = cand;
                        watch_next[slot] = watch_head[cand];
                        watch_head[cand] = slot;
                    } else {
                        watch_next[slot] = -1;
                        if (keep_tail >= 0) watch_next[keep_tail] = slot;
                        else keep_head = slot;
                        keep_tail = slot;
                        if (oval == 2) {
                            conflict_clause = c;
                            watch_next[keep_tail] = nxt;
                            break;
                        } else {
                            int v = other >> 1;
                            val[v] = ((other & 1) == 0) ? 1 : 2;
                            trail[trail_len++] = other;
                            res.propagations++;
                        }
                    }
                }
                slot = nxt;
            }
            watch_head[flit] = keep_head;
        }

        if (conflict_clause >= 0) {
            res.conflicts++;
            int off = f->c_off[conflict_clause];
            int clen = f->c_len[conflict_clause];
            for (int k = 0; k < clen; k++) {
                activity[f->lits[off + k] >> 1]++;
            }
            while (dlevel > 0 && dec_flip[dlevel - 1] == 1) {
                dlevel--;
                int lim = trail_lim[dlevel];
                while (trail_len > lim) {
                    trail_len--;
                    val[trail[trail_len] >> 1] = 0;
                }
            }
            if (dlevel == 0) {
                res.sat = 0;
                return res;
            }
            int lim = trail_lim[dlevel - 1];
            while (trail_len > lim) {
                trail_len--;
                val[trail[trail_len] >> 1] = 0;
            }
            int flipped = dec_lit[dlevel - 1] ^ 1;
            dec_lit[dlevel - 1] = flipped;
            dec_flip[dlevel - 1] = 1;
            val[flipped >> 1] = ((flipped & 1) == 0) ? 1 : 2;
            trail[trail_len++] = flipped;
            qhead = trail_len - 1;
        } else {
            int best_v = -1;
            int best_act = -1;
            for (int v = 0; v < nv; v++) {
                if (val[v] == 0 && activity[v] > best_act) {
                    best_act = activity[v];
                    best_v = v;
                }
            }
            if (best_v < 0) {
                res.sat = 1;
                if (verify_model(f, val)) res.verified_ok = 1;
                else res.verify_fail = 1;
                uint32_t h = 2166136261u;
                for (int v = 0; v < nv; v++) h = fnv_step(h, (uint32_t)val[v]);
                res.model_hash = h;
                return res;
            }
            res.decisions++;
            int lit = best_v * 2;
            trail_lim[dlevel] = trail_len;
            dec_lit[dlevel] = lit;
            dec_flip[dlevel] = 0;
            dlevel++;
            val[best_v] = 1;
            trail[trail_len++] = lit;
            qhead = trail_len - 1;
        }
    }
}

int main(int argc, char **argv) {
    int n_inst = DEFAULT_INST;
    if (argc > 1) {
        int v = atoi(argv[1]);
        if (v > 0) n_inst = v;
    }

    int n_sat = 0, n_unsat = 0, v_ok = 0, v_fail = 0;
    int tot_dec = 0, tot_prop = 0, tot_conf = 0;
    uint32_t checksum = 2166136261u;
    Formula f;

    int64_t t0 = now_ns();
    for (int i = 0; i < n_inst; i++) {
        if ((i & 1) == 0) gen_sat_instance(&f, i);
        else gen_unsat_instance(&f, i);
        SolveRes r = solve_formula(&f);
        if (r.sat) n_sat++;
        else n_unsat++;
        v_ok += r.verified_ok;
        v_fail += r.verify_fail;
        tot_dec += r.decisions;
        tot_prop += r.propagations;
        tot_conf += r.conflicts;
        checksum = fnv_step(checksum, (uint32_t)r.sat);
        checksum = fnv_step(checksum, (uint32_t)r.decisions);
        checksum = fnv_step(checksum, (uint32_t)r.propagations);
        checksum = fnv_step(checksum, (uint32_t)r.conflicts);
        checksum = fnv_step(checksum, r.model_hash);
    }
    int64_t t1 = now_ns();

    printf("bench=sat_cdcl instances=%d sat=%d unsat=%d verified_ok=%d verify_fail=%d\n",
           n_inst, n_sat, n_unsat, v_ok, v_fail);
    printf("stats decisions=%d propagations=%d conflicts=%d checksum=%u\n",
           tot_dec, tot_prop, tot_conf, checksum);
    fprintf(stderr, "elapsed_ns=%lld\n", (long long)(t1 - t0));
    return (v_fail == 0) ? 0 : 1;
}
