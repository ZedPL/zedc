/* Deterministic CDCL SAT Solver Benchmark (2-Watched Literals, 1-UIP, VSIDS Heap, Luby Restarts). */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    MAX_VARS = 128,
    MAX_CL = 32768,
    MAX_LITS = 262144,
    RESTART_BASE = 32,
    VSIDS_INIT_INC = 1024,
    PHP_PER_SCALE = 2,
    SAT3_PER_SCALE = 6,
    PHP_PIGEONS = 7,
    SAT3_VARS = 58,
    SAT3_CLAUSES = 247
};

#define VSIDS_RESCALE_LIM ((int64_t)1 << 50)
#define FNV_OFFSET_HI UINT32_C(0xcbf29ce4)
#define FNV_OFFSET_LO UINT32_C(0x84222325)

typedef struct {
    uint32_t hi;
    uint32_t lo;
} U64;

typedef struct {
    int64_t nv;
    int64_t n_orig;
    int64_t nc;
    int64_t lit_len;
    int64_t *lits;
    int64_t *c_off;
    int64_t *c_len;
    int64_t *w_head;
    int64_t *w_next;
    int64_t *val;
    int64_t *phase;
    int64_t *level;
    int64_t *reason;
    int64_t *trail;
    int64_t *trail_lim;
    int64_t t_len;
    int64_t qhead;
    int64_t dl;
    int64_t *seen;
    int64_t *learnt;
    int64_t stamp;
    int64_t *act;
    int64_t *heap;
    int64_t *h_pos;
    int64_t h_sz;
    int64_t var_inc;
    int64_t confls;
    int64_t props;
    int64_t decs;
    int64_t restarts;
    int64_t learnt_cnt;
    int64_t unsat;
} Solver;

static inline int64_t xs32(int64_t s) {
    uint32_t x = (uint32_t)(s & 0xffffffffLL);
    x ^= x << 13;
    x ^= x >> 17;
    x ^= x << 5;
    return (int64_t)x;
}

static inline U64 fnv64_byte(U64 h, int64_t b) {
    uint64_t lo = (uint64_t)(h.lo ^ (uint32_t)(b & 255));
    uint64_t lo_p = lo * 435ULL;
    uint64_t hi_p = (uint64_t)h.hi * 435ULL + lo * 256ULL + (lo_p >> 32);
    U64 out;
    out.hi = (uint32_t)(hi_p & 0xffffffffULL);
    out.lo = (uint32_t)(lo_p & 0xffffffffULL);
    return out;
}

static inline U64 fnv64_u32(U64 h, int64_t v) {
    h = fnv64_byte(h, v);
    h = fnv64_byte(h, v >> 8);
    h = fnv64_byte(h, v >> 16);
    return fnv64_byte(h, v >> 24);
}

static inline U64 fnv64_i64(U64 h, int64_t v) {
    h = fnv64_u32(h, v & 0xffffffffLL);
    return fnv64_u32(h, (v >> 32) & 0xffffffffLL);
}

static inline int64_t lit_eval(const int64_t *val, int64_t lit) {
    int64_t a = val[lit >> 1];
    return (lit & 1) == 0 ? a : -a;
}

static inline int heap_better(const int64_t *act, int64_t a, int64_t b) {
    return act[a] > act[b] || (act[a] == act[b] && a < b);
}

static void vsids_sift_up(Solver *s, int64_t v) {
    int64_t pos = s->h_pos[v];
    while (pos > 0) {
        int64_t par = (pos - 1) >> 1;
        int64_t pv = s->heap[par];
        if (!heap_better(s->act, v, pv)) break;
        s->heap[pos] = pv;
        s->h_pos[pv] = pos;
        pos = par;
    }
    s->heap[pos] = v;
    s->h_pos[v] = pos;
}

static void vsids_insert(Solver *s, int64_t v) {
    if (s->h_pos[v] >= 0) return;
    int64_t pos = s->h_sz++;
    s->heap[pos] = v;
    s->h_pos[v] = pos;
    vsids_sift_up(s, v);
}

static int64_t vsids_pop(Solver *s) {
    while (s->h_sz > 0) {
        int64_t top = s->heap[0];
        s->h_sz--;
        s->h_pos[top] = -1;
        if (s->h_sz > 0) {
            int64_t last = s->heap[s->h_sz];
            int64_t pos = 0;
            for (;;) {
                int64_t l = (pos << 1) + 1;
                if (l >= s->h_sz) break;
                int64_t r = l + 1;
                int64_t best = (r < s->h_sz && heap_better(s->act, s->heap[r], s->heap[l])) ? r : l;
                if (!heap_better(s->act, s->heap[best], last)) break;
                s->heap[pos] = s->heap[best];
                s->h_pos[s->heap[pos]] = pos;
                pos = best;
            }
            s->heap[pos] = last;
            s->h_pos[last] = pos;
        }
        if (s->val[top] == 0) return top;
    }
    return -1;
}

static void vsids_rescale(Solver *s) {
    for (int64_t i = 0; i < s->nv; ++i) {
        s->act[i] >>= 25;
    }
    s->var_inc >>= 25;
    if (s->var_inc < VSIDS_INIT_INC) s->var_inc = VSIDS_INIT_INC;
}

static void vsids_bump(Solver *s, int64_t v) {
    s->act[v] += s->var_inc;
    if (s->act[v] > VSIDS_RESCALE_LIM) vsids_rescale(s);
    if (s->h_pos[v] >= 0) vsids_sift_up(s, v);
}

static void enqueue(Solver *s, int64_t lit, int64_t cid) {
    int64_t v = lit >> 1;
    s->val[v] = (lit & 1) == 0 ? 1 : -1;
    s->level[v] = s->dl;
    s->reason[v] = cid;
    s->trail[s->t_len++] = lit;
}

static int64_t add_clause(Solver *s, const int64_t *buf, int64_t len) {
    if (len == 0) {
        s->unsat = 1;
        return -1;
    }
    if (len == 1) {
        int64_t ev = lit_eval(s->val, buf[0]);
        if (ev == -1) s->unsat = 1;
        else if (ev == 0) enqueue(s, buf[0], -1);
        return -1;
    }
    if (s->nc >= MAX_CL || s->lit_len + len > MAX_LITS) return -1;
    int64_t cid = s->nc++;
    int64_t off = s->lit_len;
    s->c_off[cid] = off;
    s->c_len[cid] = len;
    for (int64_t i = 0; i < len; ++i) s->lits[off + i] = buf[i];
    s->lit_len = off + len;
    int64_t l0 = buf[0];
    int64_t l1 = buf[1];
    int64_t sl0 = cid << 1;
    int64_t sl1 = sl0 + 1;
    s->w_next[sl0] = s->w_head[l0];
    s->w_head[l0] = sl0;
    s->w_next[sl1] = s->w_head[l1];
    s->w_head[l1] = sl1;
    return cid;
}

static int64_t propagate(Solver *s) {
    while (s->qhead < s->t_len) {
        int64_t p = s->trail[s->qhead++];
        s->props++;
        int64_t flit = p ^ 1;
        int64_t prev = -1;
        int64_t slot = s->w_head[flit];
        while (slot >= 0) {
            int64_t nxt = s->w_next[slot];
            int64_t cid = slot >> 1;
            int64_t off = s->c_off[cid];
            int64_t clen = s->c_len[cid];
            if (s->lits[off] == flit) {
                s->lits[off] = s->lits[off + 1];
                s->lits[off + 1] = flit;
            }
            int64_t first = s->lits[off];
            if (lit_eval(s->val, first) == 1) {
                prev = slot;
                slot = nxt;
                continue;
            }
            int64_t found = -1;
            for (int64_t k = 2; k < clen; ++k) {
                if (lit_eval(s->val, s->lits[off + k]) != -1) {
                    found = k;
                    break;
                }
            }
            if (found >= 0) {
                int64_t nlit = s->lits[off + found];
                s->lits[off + found] = flit;
                s->lits[off + 1] = nlit;
                if (prev < 0) s->w_head[flit] = nxt;
                else s->w_next[prev] = nxt;
                s->w_next[slot] = s->w_head[nlit];
                s->w_head[nlit] = slot;
                slot = nxt;
            } else {
                prev = slot;
                slot = nxt;
                if (lit_eval(s->val, first) == -1) {
                    s->qhead = s->t_len;
                    return cid;
                }
                enqueue(s, first, cid);
            }
        }
    }
    return -1;
}

static void backtrack(Solver *s, int64_t target_dl) {
    int64_t lim = s->trail_lim[target_dl];
    for (int64_t i = s->t_len - 1; i >= lim; --i) {
        int64_t lit = s->trail[i];
        int64_t v = lit >> 1;
        s->phase[v] = lit & 1;
        s->val[v] = 0;
        s->reason[v] = -1;
        vsids_insert(s, v);
    }
    s->t_len = lim;
    s->qhead = lim;
    s->dl = target_dl;
}

static int64_t analyze(Solver *s, int64_t confl, int64_t *out_len) {
    s->stamp++;
    int64_t st = s->stamp;
    int64_t l_len = 1;
    int64_t counter = 0;
    int64_t idx = s->t_len - 1;
    int64_t c = confl;
    int64_t p = -1;
    for (;;) {
        int64_t off = s->c_off[c];
        int64_t clen = s->c_len[c];
        for (int64_t k = 0; k < clen; ++k) {
            int64_t q = s->lits[off + k];
            int64_t v = q >> 1;
            if (q != p && s->seen[v] != st && s->level[v] > 0) {
                s->seen[v] = st;
                vsids_bump(s, v);
                if (s->level[v] == s->dl) counter++;
                else s->learnt[l_len++] = q;
            }
        }
        while (idx >= 0 && s->seen[s->trail[idx] >> 1] != st) idx--;
        p = s->trail[idx];
        c = s->reason[p >> 1];
        counter--;
        idx--;
        if (counter <= 0) break;
    }
    s->learnt[0] = p ^ 1;
    int64_t bt_dl = 0;
    if (l_len > 1) {
        int64_t max_i = 1;
        int64_t max_lv = s->level[s->learnt[1] >> 1];
        for (int64_t i = 2; i < l_len; ++i) {
            int64_t lv = s->level[s->learnt[i] >> 1];
            if (lv > max_lv) {
                max_lv = lv;
                max_i = i;
            }
        }
        int64_t tmp = s->learnt[1];
        s->learnt[1] = s->learnt[max_i];
        s->learnt[max_i] = tmp;
        bt_dl = max_lv;
    }
    *out_len = l_len;
    return bt_dl;
}

static int64_t luby(int64_t i) {
    int64_t x = i;
    for (;;) {
        int64_t size = 1;
        while (size - 1 < x) size <<= 1;
        if (x == size - 1) return size >> 1;
        x -= (size >> 1) - 1;
    }
}

static void solver_reset(Solver *s, int64_t nv) {
    s->nv = nv;
    s->n_orig = 0;
    s->nc = 0;
    s->lit_len = 0;
    s->t_len = 0;
    s->qhead = 0;
    s->dl = 0;
    s->stamp = 0;
    s->h_sz = nv;
    s->var_inc = VSIDS_INIT_INC;
    s->confls = 0;
    s->props = 0;
    s->decs = 0;
    s->restarts = 0;
    s->learnt_cnt = 0;
    s->unsat = 0;
    for (int64_t i = 0; i < 2 * nv; ++i) s->w_head[i] = -1;
    for (int64_t v = 0; v < nv; ++v) {
        s->val[v] = 0;
        s->phase[v] = 1;
        s->level[v] = 0;
        s->reason[v] = -1;
        s->seen[v] = 0;
        s->act[v] = 0;
        s->heap[v] = v;
        s->h_pos[v] = v;
    }
}

static int64_t solve_cdcl(Solver *s) {
    if (s->unsat) return 0;
    int64_t r_idx = 1;
    int64_t confl_lim = RESTART_BASE * luby(r_idx);
    int64_t confl_since = 0;
    for (;;) {
        int64_t confl = propagate(s);
        if (confl >= 0) {
            s->confls++;
            confl_since++;
            if (s->dl == 0) return 0;
            int64_t l_len = 0;
            int64_t bt_dl = analyze(s, confl, &l_len);
            backtrack(s, bt_dl);
            if (l_len == 1) {
                enqueue(s, s->learnt[0], -1);
            } else {
                int64_t cid = add_clause(s, s->learnt, l_len);
                enqueue(s, s->learnt[0], cid);
            }
            s->learnt_cnt++;
            s->var_inc += (s->var_inc >> 4);
            if (s->var_inc > VSIDS_RESCALE_LIM) vsids_rescale(s);
        } else {
            if (confl_since >= confl_lim && s->dl > 0) {
                backtrack(s, 0);
                s->restarts++;
                r_idx++;
                confl_lim = RESTART_BASE * luby(r_idx);
                confl_since = 0;
            }
            int64_t next_v = vsids_pop(s);
            if (next_v < 0) return 1;
            s->trail_lim[s->dl] = s->t_len;
            s->dl++;
            s->decs++;
            enqueue(s, (next_v << 1) | s->phase[next_v], -1);
        }
    }
}

static int64_t verify_model(const Solver *s) {
    for (int64_t cid = 0; cid < s->n_orig; ++cid) {
        int64_t off = s->c_off[cid];
        int64_t clen = s->c_len[cid];
        int sat = 0;
        for (int64_t k = 0; k < clen; ++k) {
            if (lit_eval(s->val, s->lits[off + k]) == 1) {
                sat = 1;
                break;
            }
        }
        if (!sat) return 0;
    }
    return 1;
}

static void build_php(Solver *s, int64_t p, int64_t seed0) {
    int64_t h = p - 1;
    int64_t nv = p * h;
    solver_reset(s, nv);
    int64_t perm[MAX_VARS];
    for (int64_t i = 0; i < nv; ++i) perm[i] = i;
    int64_t rng = seed0;
    for (int64_t i = nv - 1; i > 0; --i) {
        rng = xs32(rng);
        int64_t j = rng % (i + 1);
        int64_t tmp = perm[i];
        perm[i] = perm[j];
        perm[j] = tmp;
    }
    int64_t buf[MAX_VARS];
    for (int64_t i = 0; i < p; ++i) {
        for (int64_t j = 0; j < h; ++j) {
            buf[j] = perm[i * h + j] << 1;
        }
        add_clause(s, buf, h);
    }
    for (int64_t j = 0; j < h; ++j) {
        for (int64_t i1 = 0; i1 < p; ++i1) {
            for (int64_t i2 = i1 + 1; i2 < p; ++i2) {
                buf[0] = (perm[i1 * h + j] << 1) | 1;
                buf[1] = (perm[i2 * h + j] << 1) | 1;
                add_clause(s, buf, 2);
            }
        }
    }
    s->n_orig = s->nc;
}

static void build_rand_3sat(Solver *s, int64_t nv, int64_t m, int64_t seed0) {
    solver_reset(s, nv);
    int64_t rng = seed0;
    int64_t buf[3];
    for (int64_t c = 0; c < m; ++c) {
        rng = xs32(rng);
        int64_t v0 = rng % nv;
        int64_t v1 = v0;
        while (v1 == v0) {
            rng = xs32(rng);
            v1 = rng % nv;
        }
        int64_t v2 = v0;
        while (v2 == v0 || v2 == v1) {
            rng = xs32(rng);
            v2 = rng % nv;
        }
        rng = xs32(rng);
        buf[0] = (v0 << 1) | (rng & 1);
        buf[1] = (v1 << 1) | ((rng >> 1) & 1);
        buf[2] = (v2 << 1) | ((rng >> 2) & 1);
        add_clause(s, buf, 3);
    }
    s->n_orig = s->nc;
}

static int64_t parse_pos_int(const char *arg, int64_t def_val) {
    if (!arg || !arg[0]) return def_val;
    int64_t acc = 0;
    for (int64_t i = 0; arg[i]; ++i) {
        char ch = arg[i];
        if (ch < '0' || ch > '9') return def_val;
        acc = acc * 10 + (int64_t)(ch - '0');
        if (acc > 1000000) return def_val;
    }
    return acc > 0 ? acc : def_val;
}

int main(int argc, char **argv) {
    int64_t scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    Solver s;
    s.lits = (int64_t *)calloc((size_t)MAX_LITS, sizeof(int64_t));
    s.c_off = (int64_t *)calloc((size_t)MAX_CL, sizeof(int64_t));
    s.c_len = (int64_t *)calloc((size_t)MAX_CL, sizeof(int64_t));
    s.w_head = (int64_t *)calloc((size_t)(2 * MAX_VARS), sizeof(int64_t));
    s.w_next = (int64_t *)calloc((size_t)(2 * MAX_CL), sizeof(int64_t));
    s.val = (int64_t *)calloc((size_t)MAX_VARS, sizeof(int64_t));
    s.phase = (int64_t *)calloc((size_t)MAX_VARS, sizeof(int64_t));
    s.level = (int64_t *)calloc((size_t)MAX_VARS, sizeof(int64_t));
    s.reason = (int64_t *)calloc((size_t)MAX_VARS, sizeof(int64_t));
    s.trail = (int64_t *)calloc((size_t)MAX_VARS, sizeof(int64_t));
    s.trail_lim = (int64_t *)calloc((size_t)(MAX_VARS + 1), sizeof(int64_t));
    s.seen = (int64_t *)calloc((size_t)MAX_VARS, sizeof(int64_t));
    s.learnt = (int64_t *)calloc((size_t)(MAX_VARS + 2), sizeof(int64_t));
    s.act = (int64_t *)calloc((size_t)MAX_VARS, sizeof(int64_t));
    s.heap = (int64_t *)calloc((size_t)MAX_VARS, sizeof(int64_t));
    s.h_pos = (int64_t *)calloc((size_t)MAX_VARS, sizeof(int64_t));

    int64_t n_php = scale * PHP_PER_SCALE;
    int64_t n_3sat = scale * SAT3_PER_SCALE;
    int64_t sat_cnt = 0;
    int64_t unsat_cnt = 0;
    int64_t verify_err = 0;
    int64_t tot_confls = 0;
    int64_t tot_props = 0;
    int64_t tot_decs = 0;
    int64_t tot_restarts = 0;
    int64_t tot_learnt = 0;
    U64 h = {FNV_OFFSET_HI, FNV_OFFSET_LO};

    for (int64_t i = 0; i < n_php; ++i) {
        int64_t seed = 0x12345679LL + i * 2654435761LL;
        build_php(&s, PHP_PIGEONS, seed);
        int64_t res = solve_cdcl(&s);
        if (res != 0) verify_err++;
        else unsat_cnt++;
        tot_confls += s.confls;
        tot_props += s.props;
        tot_decs += s.decs;
        tot_restarts += s.restarts;
        tot_learnt += s.learnt_cnt;
        h = fnv64_i64(h, res);
        h = fnv64_i64(h, s.confls);
        h = fnv64_i64(h, s.props);
        h = fnv64_i64(h, s.learnt_cnt);
    }

    for (int64_t i = 0; i < n_3sat; ++i) {
        int64_t seed = 0x9e3779b9LL + i * 1597334677LL;
        build_rand_3sat(&s, SAT3_VARS, SAT3_CLAUSES, seed);
        int64_t res = solve_cdcl(&s);
        if (res == 1) {
            sat_cnt++;
            if (!verify_model(&s)) verify_err++;
            for (int64_t v = 0; v < s.nv; ++v) h = fnv64_byte(h, s.val[v] + 2);
        } else {
            unsat_cnt++;
        }
        tot_confls += s.confls;
        tot_props += s.props;
        tot_decs += s.decs;
        tot_restarts += s.restarts;
        tot_learnt += s.learnt_cnt;
        h = fnv64_i64(h, res);
        h = fnv64_i64(h, s.confls);
        h = fnv64_i64(h, s.props);
        h = fnv64_i64(h, s.learnt_cnt);
    }

    printf("sat_cdcl_watched scale=%lld php=%lld sat3=%lld\n",
           (long long)scale, (long long)n_php, (long long)n_3sat);
    printf("result sat=%lld unsat=%lld verify_err=%lld conflicts=%lld props=%lld decs=%lld "
           "restarts=%lld learnt=%lld fnv64=%08x%08x\n",
           (long long)sat_cnt, (long long)unsat_cnt, (long long)verify_err,
           (long long)tot_confls, (long long)tot_props, (long long)tot_decs,
           (long long)tot_restarts, (long long)tot_learnt, h.hi, h.lo);

    free(s.lits);
    free(s.c_off);
    free(s.c_len);
    free(s.w_head);
    free(s.w_next);
    free(s.val);
    free(s.phase);
    free(s.level);
    free(s.reason);
    free(s.trail);
    free(s.trail_lim);
    free(s.seen);
    free(s.learnt);
    free(s.act);
    free(s.heap);
    free(s.h_pos);
    return 0;
}
