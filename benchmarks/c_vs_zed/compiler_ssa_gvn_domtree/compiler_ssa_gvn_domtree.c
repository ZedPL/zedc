/*
 * Deterministic Compiler Middle-End Benchmark (C99 Reference):
 * Cooper-Harvey-Kennedy iterative dominator tree + dominance frontiers +
 * Cytron minimal SSA phi placement + scoped hash-based GVN on synthetic CFGs.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    N_BLOCKS = 60,
    MAX_SUCC = 3,
    N_VARS = 24,
    INSTS_PER_BLK = 8,
    N_INSTS = N_BLOCKS * INSTS_PER_BLK,
    HT_SIZE = 1024,
    HT_MASK = 1023,
    MAX_VN = 2048,
    CFGS_PER_SCALE = 256
};

enum {
    OP_CONST = 0,
    OP_ADD = 1,
    OP_SUB = 2,
    OP_MUL = 3,
    OP_XOR = 4,
    OP_AND = 5,
    OP_SHL = 6,
    OP_COPY = 7
};

typedef struct {
    int64_t hi;
    int64_t lo;
} U64;

typedef struct {
    int64_t succ[N_BLOCKS * MAX_SUCC];
    int64_t ins[N_INSTS * 4];
} Cfg;

typedef struct {
    int64_t n_rpo;
    int64_t blk[N_BLOCKS];
    int64_t rpo[N_BLOCKS];
    int64_t poff[N_BLOCKS + 1];
    int64_t plist[N_BLOCKS * MAX_SUCC];
} RpoGraph;

typedef struct {
    int64_t idom[N_BLOCKS];
    int64_t depth[N_BLOCKS];
    int64_t doff[N_BLOCKS + 1];
    int64_t dch[N_BLOCKS];
    int64_t iters;
} DomRes;

typedef struct {
    int64_t cvn[N_VARS];
    int64_t cval[MAX_VN];
    int64_t ht_key[HT_SIZE];
    int64_t ht_val[HT_SIZE];
    int64_t vu_var[2048];
    int64_t vu_old[2048];
    int64_t vt;
    int64_t hu[HT_SIZE];
    int64_t ht;
    int64_t nvn;
    int64_t hits;
    int64_t folded;
    int64_t alg;
    int64_t copied;
    U64 h;
} GvnState;

static inline int64_t lcg(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static inline U64 fnv_u32(U64 h, int64_t v) {
    const int64_t m = 4294967295LL;
    int64_t hi = h.hi;
    int64_t lo = h.lo;
    for (int k = 0; k < 4; k++) {
        int64_t x = lo ^ ((v >> (k * 8)) & 255LL);
        int64_t p = x * 435LL;
        hi = (hi * 435LL + (p >> 32) + (x & 16777215LL) * 256LL) & m;
        lo = p & m;
    }
    U64 out = {hi, lo};
    return out;
}

static inline U64 fnv_i64(U64 h, int64_t v) {
    h = fnv_u32(h, v & 4294967295LL);
    return fnv_u32(h, (v >> 32) & 4294967295LL);
}

static int64_t parse_pos_int(const char *s, int64_t d) {
    if (!s || !s[0]) return d;
    int64_t a = 0;
    for (int i = 0; s[i]; i++) {
        unsigned char b = (unsigned char)s[i];
        if (b < 48 || b > 57 || a > 1000000) return d;
        a = a * 10 + (int64_t)(b - 48);
    }
    return (a > 0 && a <= 1000000) ? a : d;
}

static void gen_cfg(int64_t seed0, Cfg *c) {
    int64_t s = seed0;
    for (int b = 0; b < N_BLOCKS; b++) {
        int base = b * MAX_SUCC;
        int64_t s0 = -1, s1 = -1, s2 = -1;
        if (b == 0) {
            s0 = 1;
            s = lcg(s);
            if (((s >> 16) & 3) == 0) {
                s1 = 2 + ((s >> 8) % 3);
            }
        } else if (b < N_BLOCKS - 1) {
            s0 = b + 1;
            s = lcg(s);
            int64_t mode = (s >> 16) % 20;
            if (mode < 7) {
                int64_t t = b + 2 + ((s >> 8) % 7);
                if (t >= N_BLOCKS) t = N_BLOCKS - 1;
                if (t != s0) s1 = t;
            } else if (mode < 13) {
                int64_t span = b < 12 ? b : 12;
                int64_t t = b - 1 - ((s >> 8) % span);
                if (t >= 0 && t != s0) s1 = t;
            }
            if (s1 >= 0) {
                s = lcg(s);
                if (((s >> 16) % 5) == 0) {
                    int64_t t = b + 3 + ((s >> 8) % 11);
                    if (t >= N_BLOCKS) t = N_BLOCKS - 1;
                    if (t != s0 && t != s1) s2 = t;
                }
            }
        }
        c->succ[base] = s0;
        c->succ[base + 1] = s1;
        c->succ[base + 2] = s2;
    }

    for (int i = 0; i < N_INSTS; i++) {
        s = lcg(s);
        int64_t r0 = (s >> 12) & 1023;
        int64_t op;
        if (r0 < 184) {
            op = OP_CONST;
        } else if (r0 < 286) {
            op = OP_COPY;
        } else {
            op = 1 + ((r0 - 286) % 6);
        }
        s = lcg(s);
        int64_t dst = ((s >> 16) & 1) ? ((s >> 8) % 8) : ((s >> 8) % N_VARS);
        s = lcg(s);
        int64_t src1;
        int64_t src2;
        if (op == OP_CONST) {
            src1 = (s >> 12) & 15;
            src2 = 0;
        } else {
            src1 = ((s >> 20) & 1) ? ((s >> 12) % 8) : ((s >> 12) % N_VARS);
            s = lcg(s);
            src2 = ((s >> 20) & 1) ? ((s >> 12) % 8) : ((s >> 12) % N_VARS);
        }
        int base = i * 4;
        c->ins[base] = op;
        c->ins[base + 1] = dst;
        c->ins[base + 2] = src1;
        c->ins[base + 3] = src2;
    }
}

static void compute_rpo(const Cfg *c, RpoGraph *g) {
    int64_t vis[N_BLOCKS];
    int64_t post[N_BLOCKS];
    int64_t stk_b[N_BLOCKS + 4];
    int64_t stk_i[N_BLOCKS + 4];
    for (int i = 0; i < N_BLOCKS; i++) {
        vis[i] = 0;
        g->rpo[i] = -1;
        g->blk[i] = -1;
    }
    int64_t sp = 1;
    int64_t np = 0;
    stk_b[0] = 0;
    stk_i[0] = 0;
    vis[0] = 1;
    while (sp > 0) {
        int64_t b = stk_b[sp - 1];
        int64_t idx = stk_i[sp - 1];
        if (idx < MAX_SUCC) {
            stk_i[sp - 1] = idx + 1;
            int64_t nx = c->succ[b * MAX_SUCC + idx];
            if (nx >= 0 && vis[nx] == 0) {
                vis[nx] = 1;
                stk_b[sp] = nx;
                stk_i[sp] = 0;
                sp++;
            }
        } else {
            sp--;
            post[np++] = b;
        }
    }
    g->n_rpo = np;
    for (int64_t r = 0; r < np; r++) {
        int64_t b = post[np - 1 - r];
        g->blk[r] = b;
        g->rpo[b] = r;
    }
    int64_t cnt[N_BLOCKS];
    for (int i = 0; i < N_BLOCKS; i++) cnt[i] = 0;
    for (int64_t r = 0; r < np; r++) {
        int64_t b = g->blk[r];
        for (int k = 0; k < MAX_SUCC; k++) {
            int64_t nx = c->succ[b * MAX_SUCC + k];
            if (nx >= 0) {
                int64_t nr = g->rpo[nx];
                if (nr >= 0) cnt[nr]++;
            }
        }
    }
    int64_t acc = 0;
    for (int64_t r = 0; r < np; r++) {
        g->poff[r] = acc;
        acc += cnt[r];
    }
    g->poff[np] = acc;
    int64_t cur[N_BLOCKS];
    for (int64_t r = 0; r < np; r++) cur[r] = g->poff[r];
    for (int64_t r = 0; r < np; r++) {
        int64_t b = g->blk[r];
        for (int k = 0; k < MAX_SUCC; k++) {
            int64_t nx = c->succ[b * MAX_SUCC + k];
            if (nx >= 0) {
                int64_t nr = g->rpo[nx];
                if (nr >= 0) {
                    g->plist[cur[nr]++] = r;
                }
            }
        }
    }
}

static inline int64_t chk_intersect(const int64_t *idom, int64_t b1, int64_t b2) {
    while (b1 != b2) {
        while (b1 > b2) b1 = idom[b1];
        while (b2 > b1) b2 = idom[b2];
    }
    return b1;
}

static void compute_dom(const RpoGraph *g, DomRes *dom) {
    int64_t n = g->n_rpo;
    for (int i = 0; i < N_BLOCKS; i++) {
        dom->idom[i] = -1;
        dom->depth[i] = 0;
    }
    dom->idom[0] = 0;
    int64_t iters = 0;
    int changed = 1;
    while (changed) {
        changed = 0;
        iters++;
        for (int64_t r = 1; r < n; r++) {
            int64_t lo = g->poff[r];
            int64_t hi = g->poff[r + 1];
            int64_t new_idom = -1;
            for (int64_t k = lo; k < hi; k++) {
                int64_t p = g->plist[k];
                if (dom->idom[p] >= 0) {
                    if (new_idom < 0) {
                        new_idom = p;
                    } else {
                        new_idom = chk_intersect(dom->idom, p, new_idom);
                    }
                }
            }
            if (new_idom >= 0 && dom->idom[r] != new_idom) {
                dom->idom[r] = new_idom;
                changed = 1;
            }
        }
    }
    dom->iters = iters;

    int64_t cnt[N_BLOCKS];
    for (int i = 0; i < N_BLOCKS; i++) cnt[i] = 0;
    for (int64_t r = 1; r < n; r++) {
        int64_t p = dom->idom[r];
        if (p >= 0) {
            cnt[p]++;
            dom->depth[r] = dom->depth[p] + 1;
        }
    }
    int64_t acc = 0;
    for (int64_t r = 0; r < n; r++) {
        dom->doff[r] = acc;
        acc += cnt[r];
    }
    dom->doff[n] = acc;
    int64_t cur[N_BLOCKS];
    for (int64_t r = 0; r < n; r++) cur[r] = dom->doff[r];
    for (int64_t r = 1; r < n; r++) {
        int64_t p = dom->idom[r];
        if (p >= 0) dom->dch[cur[p]++] = r;
    }
}

static int64_t compute_df(const RpoGraph *g, const int64_t *idom, int64_t *df) {
    int64_t n = g->n_rpo;
    for (int i = 0; i < N_BLOCKS; i++) df[i] = 0;
    int64_t edges = 0;
    for (int64_t r = 0; r < n; r++) {
        int64_t lo = g->poff[r];
        int64_t hi = g->poff[r + 1];
        if (hi - lo >= 2) {
            int64_t bit = 1LL << r;
            int64_t stop = idom[r];
            for (int64_t k = lo; k < hi; k++) {
                int64_t runner = g->plist[k];
                while (runner >= 0 && runner != stop) {
                    if ((df[runner] & bit) == 0) {
                        df[runner] |= bit;
                        edges++;
                    }
                    if (runner == idom[runner]) break;
                    runner = idom[runner];
                }
            }
        }
    }
    return edges;
}

static int64_t insert_phis(const Cfg *c, const RpoGraph *g, const int64_t *df, int64_t *phi_vars) {
    int64_t n = g->n_rpo;
    int64_t def_mask[N_VARS];
    for (int v = 0; v < N_VARS; v++) def_mask[v] = 0;
    for (int i = 0; i < N_BLOCKS; i++) phi_vars[i] = 0;

    for (int64_t r = 0; r < n; r++) {
        int64_t b = g->blk[r];
        int64_t bit = 1LL << r;
        int64_t base = b * INSTS_PER_BLK;
        for (int k = 0; k < INSTS_PER_BLK; k++) {
            int64_t dst = c->ins[(base + k) * 4 + 1];
            def_mask[dst] |= bit;
        }
    }

    int64_t total_phis = 0;
    int64_t wl[N_BLOCKS + 4];
    for (int v = 0; v < N_VARS; v++) {
        int64_t dm = def_mask[v];
        if (dm == 0) continue;
        int64_t in_wl = dm;
        int64_t has_phi = 0;
        int64_t wp = 0;
        for (int64_t r = 0; r < n; r++) {
            if ((dm & (1LL << r)) != 0) wl[wp++] = r;
        }
        int64_t vbit = 1LL << v;
        while (wp > 0) {
            int64_t x = wl[--wp];
            int64_t dfx = df[x];
            if (dfx == 0) continue;
            for (int64_t y = 0; y < n; y++) {
                int64_t ybit = 1LL << y;
                if ((dfx & ybit) != 0 && (has_phi & ybit) == 0) {
                    has_phi |= ybit;
                    phi_vars[y] |= vbit;
                    total_phis++;
                    if ((in_wl & ybit) == 0) {
                        in_wl |= ybit;
                        wl[wp++] = y;
                    }
                }
            }
        }
    }
    return total_phis;
}

static inline int64_t gvn_hash_slot(int64_t key) {
    return ((key * 2654435761LL) >> 12) & HT_MASK;
}

static int64_t gvn_ht_intern(GvnState *st, int64_t key, int64_t cval, int count_hit) {
    int64_t slot = gvn_hash_slot(key);
    for (int probe = 0; probe < HT_SIZE; probe++) {
        int64_t k = st->ht_key[slot];
        if (k == key) {
            if (count_hit) st->hits++;
            return st->ht_val[slot];
        }
        if (k < 0) {
            int64_t vn = st->nvn++;
            st->cval[vn] = cval;
            st->ht_key[slot] = key;
            st->ht_val[slot] = vn;
            st->hu[st->ht++] = slot;
            return vn;
        }
        slot = (slot + 1) & HT_MASK;
    }
    int64_t vn = st->nvn++;
    st->cval[vn] = cval;
    return vn;
}

static inline int64_t fold_binop(int64_t op, int64_t a, int64_t b) {
    if (op == OP_ADD) return (a + b) & 2147483647LL;
    if (op == OP_SUB) return (a - b) & 2147483647LL;
    if (op == OP_MUL) return (a * b) & 2147483647LL;
    if (op == OP_XOR) return (a ^ b) & 2147483647LL;
    if (op == OP_AND) return (a & b) & 2147483647LL;
    return ((a & 16777215LL) << (b & 7)) & 2147483647LL;
}

static void gvn_enter(const Cfg *c, const RpoGraph *g, int64_t pmask, int64_t r, GvnState *st) {
    for (int v = 0; v < N_VARS; v++) {
        if ((pmask & (1LL << v)) != 0) {
            int64_t vn = st->nvn++;
            st->cval[vn] = -1;
            st->vu_var[st->vt] = v;
            st->vu_old[st->vt] = st->cvn[v];
            st->vt++;
            st->cvn[v] = vn;
        }
    }
    int64_t b = g->blk[r];
    int64_t base = b * INSTS_PER_BLK;
    for (int k = 0; k < INSTS_PER_BLK; k++) {
        int64_t ib = (base + k) * 4;
        int64_t op = c->ins[ib];
        int64_t dst = c->ins[ib + 1];
        int64_t s1 = c->ins[ib + 2];
        int64_t s2 = c->ins[ib + 3];
        int64_t vn;
        if (op == OP_CONST) {
            int64_t key = s1 << 4;
            vn = gvn_ht_intern(st, key, s1, 0);
        } else if (op == OP_COPY) {
            vn = st->cvn[s1];
            st->copied++;
        } else {
            int64_t v1 = st->cvn[s1];
            int64_t v2 = st->cvn[s2];
            int64_t c1 = st->cval[v1];
            int64_t c2 = st->cval[v2];
            if (c1 >= 0 && c2 >= 0) {
                int64_t fv = fold_binop(op, c1, c2);
                st->folded++;
                vn = gvn_ht_intern(st, fv << 4, fv, 0);
            } else if ((op == OP_ADD && c2 == 0) || (op == OP_SUB && c2 == 0) ||
                       (op == OP_MUL && c2 == 1) || (op == OP_XOR && c2 == 0) ||
                       (op == OP_AND && v1 == v2) || (op == OP_SHL && c2 == 0)) {
                vn = v1;
                st->alg++;
            } else if ((op == OP_ADD && c1 == 0) || (op == OP_MUL && c1 == 1) ||
                       (op == OP_XOR && c1 == 0)) {
                vn = v2;
                st->alg++;
            } else if ((op == OP_SUB && v1 == v2) || (op == OP_XOR && v1 == v2) ||
                       (op == OP_MUL && (c1 == 0 || c2 == 0)) ||
                       (op == OP_AND && (c1 == 0 || c2 == 0))) {
                st->alg++;
                vn = gvn_ht_intern(st, 0, 0, 0);
            } else {
                if ((op == OP_ADD || op == OP_MUL || op == OP_XOR || op == OP_AND) && v1 > v2) {
                    int64_t tmp = v1;
                    v1 = v2;
                    v2 = tmp;
                }
                int64_t key = op | (v1 << 4) | (v2 << 24);
                vn = gvn_ht_intern(st, key, -1, 1);
            }
        }
        st->vu_var[st->vt] = dst;
        st->vu_old[st->vt] = st->cvn[dst];
        st->vt++;
        st->cvn[dst] = vn;
        st->h = fnv_u32(st->h, (r << 16) | (dst << 11) | (vn & 2047LL));
    }
}

static void gvn_exit(GvnState *st, int64_t svt, int64_t sht) {
    while (st->vt > svt) {
        st->vt--;
        st->cvn[st->vu_var[st->vt]] = st->vu_old[st->vt];
    }
    while (st->ht > sht) {
        st->ht--;
        st->ht_key[st->hu[st->ht]] = -1;
    }
}

static void run_gvn(const Cfg *c, const RpoGraph *g, const DomRes *dom, const int64_t *phi_vars,
                    GvnState *st, U64 h0) {
    for (int v = 0; v < N_VARS; v++) {
        st->cvn[v] = v;
        st->cval[v] = -1;
    }
    for (int i = 0; i < HT_SIZE; i++) {
        st->ht_key[i] = -1;
        st->ht_val[i] = 0;
    }
    st->vt = 0;
    st->ht = 0;
    st->nvn = N_VARS;
    st->hits = 0;
    st->folded = 0;
    st->alg = 0;
    st->copied = 0;
    st->h = h0;

    int64_t stk[N_BLOCKS * 8];
    int64_t sp = 1;
    stk[0] = 0;
    stk[1] = 0;
    stk[2] = 0;
    stk[3] = 0;
    while (sp > 0) {
        sp--;
        int64_t f = sp * 4;
        int64_t r = stk[f];
        if (stk[f + 1] == 1) {
            gvn_exit(st, stk[f + 2], stk[f + 3]);
        } else {
            int64_t svt = st->vt;
            int64_t sht = st->ht;
            gvn_enter(c, g, phi_vars[r], r, st);
            stk[f] = r;
            stk[f + 1] = 1;
            stk[f + 2] = svt;
            stk[f + 3] = sht;
            sp++;
            int64_t lo = dom->doff[r];
            int64_t hi = dom->doff[r + 1];
            for (int64_t k = 0; k < hi - lo; k++) {
                int64_t nf = sp * 4;
                stk[nf] = dom->dch[hi - 1 - k];
                stk[nf + 1] = 0;
                stk[nf + 2] = 0;
                stk[nf + 3] = 0;
                sp++;
            }
        }
    }
}

int main(int argc, char **argv) {
    int64_t scale = (argc > 1 ? parse_pos_int(argv[1], 1) : 1) & 1048575LL;
    int64_t n_cfgs = scale * CFGS_PER_SCALE;
    int64_t tot_dom_sum = 0;
    int64_t tot_depth_sum = 0;
    int64_t tot_dom_iters = 0;
    int64_t tot_df_edges = 0;
    int64_t tot_phis = 0;
    int64_t tot_hits = 0;
    int64_t tot_folded = 0;
    int64_t tot_alg = 0;
    int64_t tot_copied = 0;
    int64_t tot_vns = 0;
    U64 h = {3421674724LL, 2216829733LL};

    Cfg cfg;
    RpoGraph g;
    DomRes dom;
    int64_t df[N_BLOCKS];
    int64_t phi_vars[N_BLOCKS];
    GvnState st;

    for (int64_t ci = 0; ci < n_cfgs; ci++) {
        int64_t seed = (246813579LL + ci * 2654435761LL) & 2147483647LL;
        gen_cfg(seed, &cfg);
        compute_rpo(&cfg, &g);
        compute_dom(&g, &dom);
        int64_t dfe = compute_df(&g, dom.idom, df);
        int64_t phis = insert_phis(&cfg, &g, df, phi_vars);

        int64_t dsum = 0;
        int64_t deps = 0;
        for (int64_t r = 0; r < g.n_rpo; r++) {
            int64_t idr = dom.idom[r];
            int64_t idb = idr >= 0 ? g.blk[idr] : -1;
            dsum += idb;
            deps += dom.depth[r];
            h = fnv_i64(h, idb);
            h = fnv_i64(h, df[r]);
            h = fnv_u32(h, phi_vars[r]);
        }

        run_gvn(&cfg, &g, &dom, phi_vars, &st, h);
        h = st.h;
        tot_dom_sum += dsum;
        tot_depth_sum += deps;
        tot_dom_iters += dom.iters;
        tot_df_edges += dfe;
        tot_phis += phis;
        tot_hits += st.hits;
        tot_folded += st.folded;
        tot_alg += st.alg;
        tot_copied += st.copied;
        tot_vns += st.nvn;
    }

    printf("compiler_ssa_gvn_domtree scale=%lld cfgs=%lld blocks=%d vars=%d insts=%d\n",
           (long long)scale, (long long)n_cfgs, N_BLOCKS, N_VARS, N_INSTS);
    printf("dom dom_sum=%lld depth_sum=%lld dom_iters=%lld df_edges=%lld\n",
           (long long)tot_dom_sum, (long long)tot_depth_sum,
           (long long)tot_dom_iters, (long long)tot_df_edges);
    printf("ssa phi_count=%lld gvn_hits=%lld gvn_folded=%lld gvn_alg=%lld gvn_copied=%lld gvn_vns=%lld fnv64=%08x%08x\n",
           (long long)tot_phis, (long long)tot_hits, (long long)tot_folded,
           (long long)tot_alg, (long long)tot_copied, (long long)tot_vns,
           (unsigned int)h.hi, (unsigned int)h.lo);
    return 0;
}
