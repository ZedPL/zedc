/*
 * Deterministic Compiler Mid-End Benchmark:
 * Cooper-Harvey-Kennedy Dominator Tree + Dominance Frontiers + Minimal SSA Phi
 * Insertion + Scoped Hash-Based Global Value Numbering (GVN) over synthetic
 * multi-loop CFGs. Bit-identical C99 reference for compiler_ssa_gvn_dom.zed.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define NB 48
#define NV 16
#define IPB 6
#define NI (NB * IPB)
#define MAX_VN 1280
#define HT_SZ 512
#define HT_MASK 511
#define CFGS_PER_SCALE 64
#define M48 UINT64_C(281474976710655)
#define M32 UINT64_C(4294967295)
#define M24 UINT64_C(16777215)

typedef struct {
    uint32_t hi;
    uint32_t lo;
} U64;

static U64 fnv_u32(U64 h, uint32_t v) {
    uint64_t hi = h.hi;
    uint64_t lo = h.lo;
    for (int k = 0; k < 4; k++) {
        uint64_t x = lo ^ ((v >> (k * 8)) & 255u);
        uint64_t p = x * 435u;
        hi = (hi * 435u + (p >> 32) + (x & M24) * 256u) & M32;
        lo = p & M32;
    }
    U64 out = {(uint32_t)hi, (uint32_t)lo};
    return out;
}

static U64 fnv_i64(U64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    h = fnv_u32(h, (uint32_t)(uv & M32));
    return fnv_u32(h, (uint32_t)((uv >> 32) & M32));
}

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !*s) return def_val;
    int64_t acc = 0;
    for (const unsigned char *p = (const unsigned char *)s; *p; p++) {
        if (*p < '0' || *p > '9' || acc > 1000000) return def_val;
        acc = acc * 10 + (*p - '0');
    }
    return (acc > 0 && acc <= 1000000) ? (int)acc : def_val;
}

typedef struct {
    int succ[NB * 2];
    int ins[NI * 4];
} Cfg;

static void gen_cfg(int64_t seed0, Cfg *c) {
    for (int b = 0; b < NB; b++) {
        c->succ[b * 2] = (b + 1 < NB) ? (b + 1) : -1;
        c->succ[b * 2 + 1] = -1;
    }
    int64_t s = seed0;
    for (int b = 1; b < NB - 1; b++) {
        int64_t sn = lcg_next(s);
        int r = (int)((sn >> 16) % 12);
        if (r < 3 && b >= 3 && b <= NB - 3) {
            int span = 2 + (int)((sn >> 8) % 6);
            int hdr = (b - span > 0) ? (b - span) : 1;
            c->succ[b * 2 + 1] = hdr;
        } else if (r < 7 && b + 2 < NB) {
            int jmp = 2 + (int)((sn >> 8) % 4);
            int tgt = (b + jmp < NB) ? (b + jmp) : (NB - 1);
            c->succ[b * 2 + 1] = tgt;
        } else if (r == 7 && b >= 6 && b <= NB - 4) {
            int span = 6 + (int)((sn >> 8) % 8);
            int hdr = (b - span > 0) ? (b - span) : 1;
            c->succ[b * 2 + 1] = hdr;
        }
        s = sn;
    }
    for (int pos = 0; pos < NI; pos++) {
        int64_t s0 = lcg_next(s);
        int64_t s1 = lcg_next(s0);
        int64_t s2 = lcg_next(s1);
        int r0 = (int)((s0 >> 16) & 1023);
        int r1 = (int)((s1 >> 16) & 1023);
        int r2 = (int)((s2 >> 16) & 1023);
        int dst = r1 % NV;
        int kind = r0 % 16;
        int op, a1, a2;
        if (kind < 3) {
            op = 0;
            a1 = r2 % 8;
            a2 = -1;
        } else if (kind < 5) {
            op = 5;
            a1 = r2 % NV;
            a2 = -1;
        } else {
            op = 1 + (r0 % 4);
            a1 = ((r0 >> 4) % 3 == 0) ? (r2 % 4) : (r2 % NV);
            a2 = ((r1 >> 4) % 3 == 0) ? ((r0 + r2) % 4) : ((r0 + r2) % NV);
        }
        c->ins[pos * 4] = op;
        c->ins[pos * 4 + 1] = dst;
        c->ins[pos * 4 + 2] = a1;
        c->ins[pos * 4 + 3] = a2;
        s = s2;
    }
}

typedef struct {
    int n_rpo;
    int blk_of[NB];
    int rpo_of[NB];
    int pred_off[NB + 1];
    int pred_list[NB * 2];
} RpoGraph;

static void compute_rpo(const Cfg *c, RpoGraph *g) {
    int vis[NB] = {0};
    int stk_b[NB], stk_i[NB], post[NB];
    int top = 1, n_post = 0;
    vis[0] = 1;
    stk_b[0] = 0;
    stk_i[0] = 0;
    while (top > 0) {
        int u = stk_b[top - 1];
        int ei = stk_i[top - 1];
        if (ei < 2) {
            stk_i[top - 1] = ei + 1;
            int w = c->succ[u * 2 + ei];
            if (w >= 0 && !vis[w]) {
                vis[w] = 1;
                stk_b[top] = w;
                stk_i[top] = 0;
                top++;
            }
        } else {
            top--;
            post[n_post++] = u;
        }
    }
    for (int i = 0; i < NB; i++) {
        g->blk_of[i] = -1;
        g->rpo_of[i] = -1;
    }
    g->n_rpo = n_post;
    for (int r = 0; r < n_post; r++) {
        int b = post[n_post - 1 - r];
        g->blk_of[r] = b;
        g->rpo_of[b] = r;
    }
    int pcnt[NB] = {0};
    for (int r = 0; r < n_post; r++) {
        int u = g->blk_of[r];
        for (int e = 0; e < 2; e++) {
            int w = c->succ[u * 2 + e];
            if (w >= 0 && g->rpo_of[w] >= 0) pcnt[g->rpo_of[w]]++;
        }
    }
    int acc = 0;
    for (int r = 0; r < n_post; r++) {
        g->pred_off[r] = acc;
        acc += pcnt[r];
    }
    g->pred_off[n_post] = acc;
    int cur[NB];
    memcpy(cur, g->pred_off, (size_t)n_post * sizeof(int));
    for (int r = 0; r < n_post; r++) {
        int u = g->blk_of[r];
        for (int e = 0; e < 2; e++) {
            int w = c->succ[u * 2 + e];
            if (w >= 0) {
                int wr = g->rpo_of[w];
                if (wr >= 0) g->pred_list[cur[wr]++] = r;
            }
        }
    }
}

static int chk_intersect(const int *idom, int b1, int b2) {
    int f1 = b1, f2 = b2;
    while (f1 != f2) {
        if (f1 > f2) f1 = idom[f1];
        else f2 = idom[f2];
    }
    return f1;
}

static int compute_dom(const RpoGraph *g, int *idom, int *dom_off, int *dom_ch) {
    int n = g->n_rpo;
    for (int i = 0; i < NB; i++) idom[i] = -1;
    idom[0] = 0;
    int iters = 0;
    int changed = 1;
    while (changed) {
        changed = 0;
        iters++;
        for (int r = 1; r < n; r++) {
            int new_id = -1;
            for (int p = g->pred_off[r]; p < g->pred_off[r + 1]; p++) {
                int pr = g->pred_list[p];
                if (idom[pr] >= 0) {
                    new_id = (new_id < 0) ? pr : chk_intersect(idom, pr, new_id);
                }
            }
            if (new_id >= 0 && new_id != idom[r]) {
                idom[r] = new_id;
                changed = 1;
            }
        }
    }
    int ccnt[NB] = {0};
    for (int r = 1; r < n; r++) {
        if (idom[r] >= 0) ccnt[idom[r]]++;
    }
    int acc = 0;
    for (int r = 0; r < n; r++) {
        dom_off[r] = acc;
        acc += ccnt[r];
    }
    dom_off[n] = acc;
    int cur[NB];
    memcpy(cur, dom_off, (size_t)n * sizeof(int));
    for (int r = 1; r < n; r++) {
        if (idom[r] >= 0) dom_ch[cur[idom[r]]++] = r;
    }
    return iters;
}

static int compute_df(const RpoGraph *g, const int *idom, uint64_t *df) {
    int n = g->n_rpo;
    for (int i = 0; i < NB; i++) df[i] = 0;
    int edges = 0;
    for (int r = 0; r < n; r++) {
        int lo = g->pred_off[r], hi = g->pred_off[r + 1];
        if (hi - lo >= 2) {
            int idr = idom[r];
            uint64_t bit_r = UINT64_C(1) << r;
            for (int p = lo; p < hi; p++) {
                int runner = g->pred_list[p];
                while (runner >= 0 && runner != idr) {
                    if ((df[runner] & bit_r) == 0) {
                        df[runner] |= bit_r;
                        edges++;
                    }
                    runner = idom[runner];
                }
            }
        }
    }
    return edges;
}

static int insert_phis(const Cfg *c, const RpoGraph *g, const uint64_t *df, int *phi_vars) {
    int n = g->n_rpo;
    uint64_t def_m[NV];
    for (int v = 0; v < NV; v++) def_m[v] = 1u;
    for (int r = 0; r < n; r++) {
        int b = g->blk_of[r];
        uint64_t bit_r = UINT64_C(1) << r;
        for (int k = 0; k < IPB; k++) {
            int dst = c->ins[(b * IPB + k) * 4 + 1];
            def_m[dst] |= bit_r;
        }
    }
    for (int r = 0; r < NB; r++) phi_vars[r] = 0;
    int phi_cnt = 0;
    for (int v = 0; v < NV; v++) {
        uint64_t wl = def_m[v];
        uint64_t ever = wl;
        uint64_t has_phi = 0;
        while (wl != 0) {
            int x = 0;
            while (x < n && ((wl >> x) & 1u) == 0) x++;
            wl &= M48 ^ (UINT64_C(1) << x);
            uint64_t add = df[x] & (M48 ^ has_phi);
            has_phi |= add;
            uint64_t nwl = add & (M48 ^ ever);
            wl |= nwl;
            ever |= nwl;
        }
        for (int r = 0; r < n; r++) {
            if ((has_phi >> r) & 1u) {
                phi_vars[r] |= (1 << v);
                phi_cnt++;
            }
        }
    }
    return phi_cnt;
}

typedef struct {
    int cur_vn[NV];
    int is_c[MAX_VN];
    int cval[MAX_VN];
    int64_t ht_k[HT_SZ];
    int ht_v[HT_SZ];
    int var_uv[2048];
    int var_uo[2048];
    int var_ut;
    int ht_us[1024];
    int ht_ut;
    int next_vn;
    int folded;
    U64 h;
} GvnState;

static int gvn_ht_get_or_put(GvnState *st, int64_t key, int *was_hit) {
    int h0 = (int)((((key & 67108863LL) * 2654435761LL) >> 16) & HT_MASK);
    for (int step = 0; step < HT_SZ; step++) {
        int slot = (h0 + step) & HT_MASK;
        int64_t ek = st->ht_k[slot];
        if (ek == key) {
            *was_hit = 1;
            return st->ht_v[slot];
        }
        if (ek == 0) {
            int vn = st->next_vn;
            if (vn < MAX_VN - 1) st->next_vn = vn + 1;
            st->ht_k[slot] = key;
            st->ht_v[slot] = vn;
            st->ht_us[st->ht_ut++] = slot;
            *was_hit = 0;
            return vn;
        }
    }
    *was_hit = 0;
    return st->next_vn;
}

static int gvn_const_node(GvnState *st, int cv, int *was_hit) {
    int cvm = cv & (int)M24;
    int64_t key = (int64_t)cvm * 8LL + 1LL;
    int vn = gvn_ht_get_or_put(st, key, was_hit);
    if (!*was_hit) {
        st->is_c[vn] = 1;
        st->cval[vn] = cvm;
    }
    return vn;
}

static int gvn_eval_inst(GvnState *st, int op, int s1, int s2) {
    int hit = 0;
    if (op == 5) {
        st->folded++;
        return st->cur_vn[s1];
    }
    if (op == 0) {
        int vn = gvn_const_node(st, s1, &hit);
        if (hit) st->folded++;
        return vn;
    }
    int v1 = st->cur_vn[s1];
    int v2 = st->cur_vn[s2];
    if ((op == 1 || op == 3 || op == 4) && v1 > v2) {
        int t = v1; v1 = v2; v2 = t;
    }
    int c1 = st->is_c[v1], c2 = st->is_c[v2];
    int k1 = st->cval[v1], k2 = st->cval[v2];
    if (c1 && c2) {
        int cv = (op == 1) ? ((k1 + k2) & (int)M24)
               : (op == 2) ? ((k1 - k2 + 16777216) & (int)M24)
               : (op == 3) ? (int)(((int64_t)k1 * (int64_t)k2) & (int64_t)M24)
                           : (k1 ^ k2);
        st->folded++;
        return gvn_const_node(st, cv, &hit);
    }
    if (op == 1) {
        if (c1 && k1 == 0) { st->folded++; return v2; }
        if (c2 && k2 == 0) { st->folded++; return v1; }
    } else if (op == 2) {
        if (v1 == v2) { st->folded++; return gvn_const_node(st, 0, &hit); }
        if (c2 && k2 == 0) { st->folded++; return v1; }
    } else if (op == 3) {
        if ((c1 && k1 == 0) || (c2 && k2 == 0)) {
            st->folded++;
            return gvn_const_node(st, 0, &hit);
        }
        if (c1 && k1 == 1) { st->folded++; return v2; }
        if (c2 && k2 == 1) { st->folded++; return v1; }
    } else if (op == 4) {
        if (v1 == v2) { st->folded++; return gvn_const_node(st, 0, &hit); }
        if (c1 && k1 == 0) { st->folded++; return v2; }
        if (c2 && k2 == 0) { st->folded++; return v1; }
    }
    int64_t key = ((int64_t)v1 * 2048LL + (int64_t)v2) * 8LL + (int64_t)(op + 1);
    int vn = gvn_ht_get_or_put(st, key, &hit);
    if (hit) st->folded++;
    return vn;
}

static void run_gvn(
    const Cfg *c, const RpoGraph *g, const int *dom_off, const int *dom_ch,
    const int *phi_vars, GvnState *st
) {
    memset(st->is_c, 0, sizeof(st->is_c));
    memset(st->cval, 0, sizeof(st->cval));
    memset(st->ht_k, 0, sizeof(st->ht_k));
    memset(st->ht_v, 0, sizeof(st->ht_v));
    for (int v = 0; v < NV; v++) st->cur_vn[v] = v;
    st->var_ut = 0;
    st->ht_ut = 0;
    st->next_vn = NV;
    st->folded = 0;

    int stk_r[128], stk_m[128], stk_vm[128], stk_hm[128];
    int sp = 1;
    stk_r[0] = 0;
    stk_m[0] = 0;
    stk_vm[0] = 0;
    stk_hm[0] = 0;

    while (sp > 0) {
        sp--;
        int r = stk_r[sp];
        int mode = stk_m[sp];
        if (mode == 1) {
            int hm = stk_hm[sp];
            int vm = stk_vm[sp];
            while (st->ht_ut > hm) {
                st->ht_ut--;
                st->ht_k[st->ht_us[st->ht_ut]] = 0;
            }
            while (st->var_ut > vm) {
                st->var_ut--;
                st->cur_vn[st->var_uv[st->var_ut]] = st->var_uo[st->var_ut];
            }
        } else {
            int vm = st->var_ut;
            int hm = st->ht_ut;
            int pv = phi_vars[r];
            for (int v = 0; v < NV; v++) {
                if ((pv >> v) & 1) {
                    int vn = st->next_vn;
                    if (vn < MAX_VN - 1) st->next_vn = vn + 1;
                    st->var_uv[st->var_ut] = v;
                    st->var_uo[st->var_ut] = st->cur_vn[v];
                    st->var_ut++;
                    st->cur_vn[v] = vn;
                    st->h = fnv_u32(st->h, (uint32_t)vn);
                }
            }
            int b = g->blk_of[r];
            for (int k = 0; k < IPB; k++) {
                int i4 = (b * IPB + k) * 4;
                int op = c->ins[i4];
                int dst = c->ins[i4 + 1];
                int s1 = c->ins[i4 + 2];
                int s2 = c->ins[i4 + 3];
                int vn = gvn_eval_inst(st, op, s1, s2);
                st->var_uv[st->var_ut] = dst;
                st->var_uo[st->var_ut] = st->cur_vn[dst];
                st->var_ut++;
                st->cur_vn[dst] = vn;
                st->h = fnv_u32(st->h, (uint32_t)vn);
            }
            stk_r[sp] = r;
            stk_m[sp] = 1;
            stk_vm[sp] = vm;
            stk_hm[sp] = hm;
            sp++;
            for (int ci = dom_off[r + 1] - 1; ci >= dom_off[r]; ci--) {
                stk_r[sp] = dom_ch[ci];
                stk_m[sp] = 0;
                stk_vm[sp] = 0;
                stk_hm[sp] = 0;
                sp++;
            }
        }
    }
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int n_cfgs = scale * CFGS_PER_SCALE;

    int64_t dom_sum = 0;
    int64_t dom_iters = 0;
    int64_t df_edges = 0;
    int64_t phi_count = 0;
    int64_t gvn_folded = 0;
    int64_t gvn_vns = 0;
    U64 h = {3421674724u, 2216829733u};

    Cfg cfg;
    RpoGraph g;
    int idom[NB], dom_off[NB + 1], dom_ch[NB], phi_vars[NB];
    uint64_t df[NB];
    GvnState st;

    for (int ci = 0; ci < n_cfgs; ci++) {
        int64_t seed0 = (135792468LL + (int64_t)ci * 2654435761LL) & 2147483647LL;
        gen_cfg(seed0, &cfg);
        compute_rpo(&cfg, &g);
        int iters = compute_dom(&g, idom, dom_off, dom_ch);
        int dfe = compute_df(&g, idom, df);
        int phis = insert_phis(&cfg, &g, df, phi_vars);

        int64_t dsum = 0;
        for (int r = 0; r < g.n_rpo; r++) {
            int id_b = (idom[r] >= 0) ? g.blk_of[idom[r]] : -1;
            dsum += id_b;
            h = fnv_i64(h, id_b);
            h = fnv_i64(h, (int64_t)df[r]);
            h = fnv_u32(h, (uint32_t)phi_vars[r]);
        }

        st.h = h;
        run_gvn(&cfg, &g, dom_off, dom_ch, phi_vars, &st);
        h = st.h;

        dom_sum += dsum;
        dom_iters += iters;
        df_edges += dfe;
        phi_count += phis;
        gvn_folded += st.folded;
        gvn_vns += st.next_vn;
    }

    printf("compiler_ssa_gvn_dom scale=%d cfgs=%d blocks=%d vars=%d insts=%d\n",
           scale, n_cfgs, NB, NV, NI);
    printf("dom dom_sum=%lld dom_iters=%lld df_edges=%lld\n",
           (long long)dom_sum, (long long)dom_iters, (long long)df_edges);
    printf("ssa phi_count=%lld gvn_folded=%lld gvn_vns=%lld fnv64=%08x%08x\n",
           (long long)phi_count, (long long)gvn_folded, (long long)gvn_vns, h.hi, h.lo);
    return 0;
}
