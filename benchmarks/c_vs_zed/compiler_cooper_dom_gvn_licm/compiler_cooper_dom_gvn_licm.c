/*
 * Compiler Middle-End Benchmark (C99):
 * Cooper-Harvey-Kennedy iterative dominator tree + scoped hash-based GVN + natural-loop LICM on SSA CFG.
 * Deterministic PRNG, zero UB, bit-exact 64-bit FNV-1a checksum parity with Pure Zed.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    N_BLKS = 64,
    MAX_SUCC = 3,
    INSTS_PER_BLK = 8,
    N_INSTS = N_BLKS * INSTS_PER_BLK, /* 512 */
    HT_SIZE = 2048,
    HT_MASK = HT_SIZE - 1,
    VAL_MASK = 0x7fffffff,
    OP_CONST = 0,
    OP_ADD = 1,
    OP_SUB = 2,
    OP_MUL = 3,
    OP_XOR = 4,
    OP_AND = 5,
    OP_SHL = 6,
    OP_PHI = 7,
    OP_LOAD_INV = 8,
    OP_STORE_EFF = 9
};

typedef struct {
    int succ[N_BLKS * MAX_SUCC];
    int op[N_INSTS];
    int arg0[N_INSTS];
    int arg1[N_INSTS];
    int imm[N_INSTS];
    int def_blk[N_INSTS];
} Cfg;

typedef struct {
    int n_rpo;
    int blk[N_BLKS];     /* rpo_idx -> orig_blk */
    int rpo[N_BLKS];     /* orig_blk -> rpo_idx (-1 if unreachable) */
    int poff[N_BLKS + 1];
    int plist[N_BLKS * MAX_SUCC];
} RpoGraph;

typedef struct {
    int idom[N_BLKS];    /* rpo_idx -> rpo_idx */
    int depth[N_BLKS];
    int doff[N_BLKS + 1];
    int dch[N_BLKS];
    int tin[N_BLKS];
    int tout[N_BLKS];
    int iters;
} DomTree;

typedef struct {
    int inst_vn[N_INSTS];
    int vn_is_const[N_INSTS + 16];
    int vn_cval[N_INSTS + 16];
    int ht_key0[HT_SIZE];
    int ht_key1[HT_SIZE];
    int ht_val[HT_SIZE];
    int ht_gen[HT_SIZE];
    int gen;
    int trail_slot[N_INSTS + 16];
    int trail_prev_k0[N_INSTS + 16];
    int trail_prev_k1[N_INSTS + 16];
    int trail_prev_val[N_INSTS + 16];
    int trail_prev_gen[N_INSTS + 16];
    int trail_top;
    int next_vn;
    int gvn_hits;
    int gvn_folded;
    int gvn_alg;
    int gvn_phi_simp;
} GvnCtx;

typedef struct {
    int backedges;
    int loops_found;
    int loop_body_blks;
    int licm_hoisted;
    int licm_load_hoisted;
    int licm_iters;
    int loop_depth[N_BLKS];
} LicmRes;

static inline int lcg_next(int s) {
    uint64_t u = (uint64_t)(s & VAL_MASK);
    return (int)((u * 1103515245ULL + 12345ULL) & (uint64_t)VAL_MASK);
}

static inline uint64_t fnv_u32(uint64_t h, int v) {
    uint32_t u = (uint32_t)v;
    for (int k = 0; k < 4; k++) {
        h ^= (uint64_t)((u >> (k * 8)) & 0xffU);
        h *= 1099511628211ULL;
    }
    return h;
}

static void gen_cfg(Cfg *cfg, int seed0) {
    int s = seed0 & VAL_MASK;
    for (int i = 0; i < N_BLKS * MAX_SUCC; i++) {
        cfg->succ[i] = -1;
    }

    /* Build structured reducible-rich CFG with explicit nested loops + branches */
    for (int b = 0; b < N_BLKS; b++) {
        int s0 = -1, s1 = -1, s2 = -1;
        if (b == 0) {
            s = lcg_next(s);
            s0 = 1;
            if (((s >> 16) & 3) == 0) {
                s1 = 2 + ((s >> 8) % 3);
            }
        } else if (b < N_BLKS - 1) {
            s0 = b + 1;
            s = lcg_next(s);
            int mode = (s >> 16) % 20;
            if (mode < 6) {
                /* Forward branch / diamond */
                int c1 = b + 2 + ((s >> 8) % 7);
                if (c1 >= N_BLKS) c1 = N_BLKS - 1;
                if (c1 != s0) s1 = c1;
            } else if (mode < 14) {
                /* Backedge forming a natural loop (short or outer nest) */
                int span = (mode < 11) ? 5 : 14;
                int lim = (b < span) ? b : span;
                if (lim > 0) {
                    int back = b - 1 - ((s >> 8) % lim);
                    if (back >= 1 && back != s0) s1 = back;
                }
            }
            if (s1 >= 0) {
                s = lcg_next(s);
                if (((s >> 16) % 5) == 0) {
                    int c2 = b + 3 + ((s >> 8) % 10);
                    if (c2 >= N_BLKS) c2 = N_BLKS - 1;
                    if (c2 != s0 && c2 != s1) s2 = c2;
                }
            }
        }
        cfg->succ[b * MAX_SUCC + 0] = s0;
        cfg->succ[b * MAX_SUCC + 1] = s1;
        cfg->succ[b * MAX_SUCC + 2] = s2;
    }

    /* Generate SSA instructions per block with deliberate GVN & LICM opportunities */
    for (int b = 0; b < N_BLKS; b++) {
        int base = b * INSTS_PER_BLK;
        for (int k = 0; k < INSTS_PER_BLK; k++) {
            int id = base + k;
            cfg->def_blk[id] = b;
            s = lcg_next(s);
            int r1 = (s >> 8) & 0x7fff;
            s = lcg_next(s);
            int r2 = (s >> 8) & 0x7fff;
            int op = 0, a0 = -1, a1 = -1, im = 0;
            if (b == 0 && k < 4) {
                op = OP_CONST;
                im = (r1 % 17) + 1;
            } else if (k == 0 && b > 0 && (r1 % 3) == 0) {
                op = OP_PHI;
                int max_prev = base;
                a0 = r1 % max_prev;
                a1 = ((r2 % 5) == 0) ? a0 : (r2 % max_prev);
            } else {
                int sel = r1 % 16;
                if (sel < 2) {
                    op = OP_CONST;
                    im = r2 % 13;
                } else if (sel < 12) {
                    /* Pure ALU ops: ADD, SUB, MUL, XOR, AND, SHL */
                    op = OP_ADD + (sel % 6);
                    /* Bias operands toward entry/earlier blocks to create loop invariants & GVN hits */
                    int pool = (b == 0) ? k : base + k;
                    int early = (b > 0 && (r1 % 3) != 0) ? ((b > 2 ? 2 * INSTS_PER_BLK : INSTS_PER_BLK)) : pool;
                    if (early > pool) early = pool;
                    a0 = r1 % early;
                    if (op == OP_SHL) {
                        a1 = r2 % 5; /* small shift count, includes 0 */
                    } else {
                        a1 = r2 % early;
                    }
                } else if (sel < 14) {
                    op = OP_LOAD_INV;
                    int pool = (b == 0) ? k : base + k;
                    int early = (b > 0) ? INSTS_PER_BLK : pool;
                    if (early > pool) early = pool;
                    a0 = r1 % early;
                    a1 = r2 % 4;
                } else {
                    op = OP_STORE_EFF;
                    int pool = (b == 0) ? k : base + k;
                    a0 = r1 % pool;
                    a1 = r2 % pool;
                }
            }
            cfg->op[id] = op;
            cfg->arg0[id] = a0;
            cfg->arg1[id] = a1;
            cfg->imm[id] = im;
        }
    }
}

static void compute_rpo(const Cfg *cfg, RpoGraph *g) {
    int vis[N_BLKS];
    int stk_b[N_BLKS];
    int stk_e[N_BLKS];
    int po[N_BLKS];
    for (int i = 0; i < N_BLKS; i++) {
        vis[i] = 0;
        g->rpo[i] = -1;
        g->blk[i] = -1;
    }

    int sp = 0;
    int n_po = 0;
    vis[0] = 1;
    stk_b[0] = 0;
    stk_e[0] = 0;
    sp = 1;

    while (sp > 0) {
        int b = stk_b[sp - 1];
        int e = stk_e[sp - 1];
        if (e < MAX_SUCC) {
            stk_e[sp - 1] = e + 1;
            int nb = cfg->succ[b * MAX_SUCC + e];
            if (nb >= 0 && !vis[nb]) {
                vis[nb] = 1;
                stk_b[sp] = nb;
                stk_e[sp] = 0;
                sp++;
            }
        } else {
            sp--;
            po[n_po++] = b;
        }
    }

    g->n_rpo = n_po;
    for (int i = 0; i < n_po; i++) {
        int b = po[n_po - 1 - i];
        g->blk[i] = b;
        g->rpo[b] = i;
    }

    /* Build CSR predecessor lists in RPO space */
    int pcnt[N_BLKS];
    for (int i = 0; i < n_po; i++) pcnt[i] = 0;
    for (int r = 0; r < n_po; r++) {
        int b = g->blk[r];
        for (int e = 0; e < MAX_SUCC; e++) {
            int nb = cfg->succ[b * MAX_SUCC + e];
            if (nb >= 0 && g->rpo[nb] >= 0) {
                pcnt[g->rpo[nb]]++;
            }
        }
    }
    int acc = 0;
    for (int r = 0; r < n_po; r++) {
        g->poff[r] = acc;
        acc += pcnt[r];
    }
    g->poff[n_po] = acc;
    int cur[N_BLKS];
    for (int r = 0; r < n_po; r++) cur[r] = g->poff[r];
    for (int r = 0; r < n_po; r++) {
        int b = g->blk[r];
        for (int e = 0; e < MAX_SUCC; e++) {
            int nb = cfg->succ[b * MAX_SUCC + e];
            if (nb >= 0 && g->rpo[nb] >= 0) {
                int nr = g->rpo[nb];
                g->plist[cur[nr]++] = r;
            }
        }
    }
}

static inline int chk_intersect(const int *idom, int b1, int b2) {
    while (b1 != b2) {
        while (b1 > b2) b1 = idom[b1];
        while (b2 > b1) b2 = idom[b2];
    }
    return b1;
}

static void compute_dom_chk(const RpoGraph *g, DomTree *dom) {
    int n = g->n_rpo;
    for (int i = 0; i < n; i++) {
        dom->idom[i] = -1;
        dom->depth[i] = 0;
    }
    dom->idom[0] = 0;
    int iters = 0;
    int changed = 1;
    while (changed) {
        changed = 0;
        iters++;
        for (int r = 1; r < n; r++) {
            int new_idom = -1;
            int ps = g->poff[r];
            int pe = g->poff[r + 1];
            for (int p = ps; p < pe; p++) {
                int pr = g->plist[p];
                if (dom->idom[pr] >= 0) {
                    if (new_idom < 0) {
                        new_idom = pr;
                    } else {
                        new_idom = chk_intersect(dom->idom, pr, new_idom);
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

    /* Compute dominator depths and CSR children */
    int ccnt[N_BLKS];
    for (int i = 0; i < n; i++) ccnt[i] = 0;
    for (int r = 1; r < n; r++) {
        int id = dom->idom[r];
        dom->depth[r] = dom->depth[id] + 1;
        ccnt[id]++;
    }
    int acc = 0;
    for (int r = 0; r < n; r++) {
        dom->doff[r] = acc;
        acc += ccnt[r];
    }
    dom->doff[n] = acc;
    int cur[N_BLKS];
    for (int r = 0; r < n; r++) cur[r] = dom->doff[r];
    for (int r = 1; r < n; r++) {
        int id = dom->idom[r];
        dom->dch[cur[id]++] = r;
    }

    /* Iterative DFS on dominator tree for O(1) dominance queries (tin/tout) */
    int stk_n[N_BLKS];
    int stk_c[N_BLKS];
    int sp = 0;
    int timer = 0;
    stk_n[0] = 0;
    stk_c[0] = dom->doff[0];
    dom->tin[0] = timer++;
    sp = 1;
    while (sp > 0) {
        int u = stk_n[sp - 1];
        int ci = stk_c[sp - 1];
        if (ci < dom->doff[u + 1]) {
            stk_c[sp - 1] = ci + 1;
            int v = dom->dch[ci];
            dom->tin[v] = timer++;
            stk_n[sp] = v;
            stk_c[sp] = dom->doff[v];
            sp++;
        } else {
            dom->tout[u] = timer;
            sp--;
        }
    }
}

static inline int dominates(const DomTree *dom, int a, int b) {
    return dom->tin[a] <= dom->tin[b] && dom->tout[b] <= dom->tout[a];
}

static inline int gvn_hash(int k0, int k1) {
    uint64_t x = ((uint64_t)(k0 & VAL_MASK) * 2654435761ULL) ^
                 ((uint64_t)(k1 & VAL_MASK) * 2246822519ULL);
    return (int)((x ^ (x >> 13)) & (uint64_t)HT_MASK);
}

static int gvn_lookup_or_insert(GvnCtx *ctx, int k0, int k1, int *inserted) {
    int h = gvn_hash(k0, k1);
    int g = ctx->gen;
    for (int step = 0; step < HT_SIZE; step++) {
        int idx = (h + step) & HT_MASK;
        if (ctx->ht_gen[idx] != g) {
            int vn = ctx->next_vn++;
            ctx->vn_is_const[vn] = 0;
            ctx->vn_cval[vn] = 0;
            int t = ctx->trail_top++;
            ctx->trail_slot[t] = idx;
            ctx->trail_prev_k0[t] = ctx->ht_key0[idx];
            ctx->trail_prev_k1[t] = ctx->ht_key1[idx];
            ctx->trail_prev_val[t] = ctx->ht_val[idx];
            ctx->trail_prev_gen[t] = ctx->ht_gen[idx];
            ctx->ht_key0[idx] = k0;
            ctx->ht_key1[idx] = k1;
            ctx->ht_val[idx] = vn;
            ctx->ht_gen[idx] = g;
            *inserted = 1;
            return vn;
        }
        if (ctx->ht_key0[idx] == k0 && ctx->ht_key1[idx] == k1) {
            *inserted = 0;
            return ctx->ht_val[idx];
        }
    }
    *inserted = 1;
    int vn = ctx->next_vn++;
    ctx->vn_is_const[vn] = 0;
    ctx->vn_cval[vn] = 0;
    return vn;
}

static int gvn_const_vn(GvnCtx *ctx, int cval) {
    int cv = cval & VAL_MASK;
    int ins = 0;
    int vn = gvn_lookup_or_insert(ctx, (OP_CONST << 24) | 1, cv, &ins);
    if (ins) {
        ctx->vn_is_const[vn] = 1;
        ctx->vn_cval[vn] = cv;
    }
    return vn;
}

static void run_scoped_gvn(const Cfg *cfg, const RpoGraph *g, const DomTree *dom, GvnCtx *ctx) {
    ctx->gen++;
    if (ctx->gen <= 0) {
        memset(ctx->ht_gen, 0, sizeof(ctx->ht_gen));
        ctx->gen = 1;
    }
    ctx->trail_top = 0;
    ctx->next_vn = 1;
    ctx->gvn_hits = 0;
    ctx->gvn_folded = 0;
    ctx->gvn_alg = 0;
    ctx->gvn_phi_simp = 0;
    for (int i = 0; i < N_INSTS; i++) ctx->inst_vn[i] = 0;

    int stk_u[N_BLKS];
    int stk_c[N_BLKS];
    int stk_mark[N_BLKS];
    int sp = 0;

    stk_u[0] = 0;
    stk_c[0] = -1; /* -1 means enter block and process instructions */
    stk_mark[0] = 0;
    sp = 1;

    while (sp > 0) {
        int u = stk_u[sp - 1];
        int ci = stk_c[sp - 1];
        if (ci == -1) {
            stk_mark[sp - 1] = ctx->trail_top;
            int b = g->blk[u];
            int base = b * INSTS_PER_BLK;
            for (int k = 0; k < INSTS_PER_BLK; k++) {
                int id = base + k;
                int op = cfg->op[id];
                if (op == OP_STORE_EFF) {
                    int vn = ctx->next_vn++;
                    ctx->vn_is_const[vn] = 0;
                    ctx->vn_cval[vn] = 0;
                    ctx->inst_vn[id] = vn;
                    continue;
                }
                if (op == OP_CONST) {
                    int vn = gvn_const_vn(ctx, cfg->imm[id]);
                    ctx->inst_vn[id] = vn;
                    continue;
                }
                if (op == OP_PHI) {
                    int v0 = ctx->inst_vn[cfg->arg0[id]];
                    int v1 = ctx->inst_vn[cfg->arg1[id]];
                    if (v0 > 0 && v0 == v1) {
                        ctx->inst_vn[id] = v0;
                        ctx->gvn_phi_simp++;
                    } else {
                        int vn = ctx->next_vn++;
                        ctx->vn_is_const[vn] = 0;
                        ctx->vn_cval[vn] = 0;
                        ctx->inst_vn[id] = vn;
                    }
                    continue;
                }
                if (op == OP_LOAD_INV) {
                    int v0 = ctx->inst_vn[cfg->arg0[id]];
                    int off = cfg->arg1[id];
                    int k0 = (op << 24) | (off & 0xffffff);
                    int k1 = v0;
                    int ins = 0;
                    int vn = gvn_lookup_or_insert(ctx, k0, k1, &ins);
                    if (!ins) ctx->gvn_hits++;
                    ctx->inst_vn[id] = vn;
                    continue;
                }

                /* Pure ALU ops */
                int v0 = ctx->inst_vn[cfg->arg0[id]];
                int v1 = (op == OP_SHL) ? (cfg->arg1[id] & 31) : ctx->inst_vn[cfg->arg1[id]];
                int c0 = (v0 > 0) ? ctx->vn_is_const[v0] : 0;
                int c1 = (op == OP_SHL) ? 1 : ((v1 > 0) ? ctx->vn_is_const[v1] : 0);
                int val0 = c0 ? ctx->vn_cval[v0] : 0;
                int val1 = (op == OP_SHL) ? v1 : (c1 ? ctx->vn_cval[v1] : 0);

                if (c0 && c1) {
                    int folded = 0;
                    if (op == OP_ADD) folded = (val0 + val1) & VAL_MASK;
                    else if (op == OP_SUB) folded = (val0 - val1) & VAL_MASK;
                    else if (op == OP_MUL) folded = (int)(((uint64_t)val0 * (uint64_t)val1) & (uint64_t)VAL_MASK);
                    else if (op == OP_XOR) folded = (val0 ^ val1) & VAL_MASK;
                    else if (op == OP_AND) folded = (val0 & val1) & VAL_MASK;
                    else if (op == OP_SHL) folded = (int)(((uint64_t)val0 << (val1 & 15)) & (uint64_t)VAL_MASK);
                    ctx->inst_vn[id] = gvn_const_vn(ctx, folded);
                    ctx->gvn_folded++;
                    continue;
                }

                /* Algebraic identities */
                int alg_vn = -1;
                if (op == OP_ADD && c1 && val1 == 0) alg_vn = v0;
                else if (op == OP_ADD && c0 && val0 == 0) alg_vn = v1;
                else if (op == OP_SUB && v0 == v1) alg_vn = gvn_const_vn(ctx, 0);
                else if (op == OP_SUB && c1 && val1 == 0) alg_vn = v0;
                else if (op == OP_MUL && ((c0 && val0 == 0) || (c1 && val1 == 0))) alg_vn = gvn_const_vn(ctx, 0);
                else if (op == OP_MUL && c1 && val1 == 1) alg_vn = v0;
                else if (op == OP_MUL && c0 && val0 == 1) alg_vn = v1;
                else if (op == OP_XOR && v0 == v1) alg_vn = gvn_const_vn(ctx, 0);
                else if (op == OP_XOR && c1 && val1 == 0) alg_vn = v0;
                else if (op == OP_XOR && c0 && val0 == 0) alg_vn = v1;
                else if (op == OP_AND && ((c0 && val0 == 0) || (c1 && val1 == 0))) alg_vn = gvn_const_vn(ctx, 0);
                else if (op == OP_AND && v0 == v1) alg_vn = v0;
                else if (op == OP_SHL && val1 == 0) alg_vn = v0;

                if (alg_vn > 0) {
                    ctx->inst_vn[id] = alg_vn;
                    ctx->gvn_alg++;
                    continue;
                }

                /* Commutative canonicalization */
                if ((op == OP_ADD || op == OP_MUL || op == OP_XOR || op == OP_AND) && v0 > v1) {
                    int tmp = v0;
                    v0 = v1;
                    v1 = tmp;
                }
                int k0 = (op << 24) | (v0 & 0xffffff);
                int k1 = v1;
                int ins = 0;
                int vn = gvn_lookup_or_insert(ctx, k0, k1, &ins);
                if (!ins) ctx->gvn_hits++;
                ctx->inst_vn[id] = vn;
            }
            stk_c[sp - 1] = dom->doff[u];
        } else if (ci < dom->doff[u + 1]) {
            stk_c[sp - 1] = ci + 1;
            int v = dom->dch[ci];
            stk_u[sp] = v;
            stk_c[sp] = -1;
            stk_mark[sp] = 0;
            sp++;
        } else {
            /* Pop scoped hash table insertions for block u */
            int mark = stk_mark[sp - 1];
            while (ctx->trail_top > mark) {
                ctx->trail_top--;
                int slot = ctx->trail_slot[ctx->trail_top];
                ctx->ht_key0[slot] = ctx->trail_prev_k0[ctx->trail_top];
                ctx->ht_key1[slot] = ctx->trail_prev_k1[ctx->trail_top];
                ctx->ht_val[slot] = ctx->trail_prev_val[ctx->trail_top];
                ctx->ht_gen[slot] = ctx->trail_prev_gen[ctx->trail_top];
            }
            sp--;
        }
    }
}

static void run_natural_loop_licm(Cfg *cfg, const RpoGraph *g, const DomTree *dom, LicmRes *res) {
    int n = g->n_rpo;
    res->backedges = 0;
    res->loops_found = 0;
    res->loop_body_blks = 0;
    res->licm_hoisted = 0;
    res->licm_load_hoisted = 0;
    res->licm_iters = 0;
    for (int i = 0; i < N_BLKS; i++) res->loop_depth[i] = 0;

    int latch_cnt[N_BLKS];
    int latches[N_BLKS * MAX_SUCC];
    int latch_off[N_BLKS];
    for (int i = 0; i < n; i++) latch_cnt[i] = 0;

    /* Detect all backedges u -> h where h dominates u */
    for (int u = 0; u < n; u++) {
        int bu = g->blk[u];
        for (int e = 0; e < MAX_SUCC; e++) {
            int bh = cfg->succ[bu * MAX_SUCC + e];
            if (bh >= 0) {
                int h = g->rpo[bh];
                if (h >= 0 && dominates(dom, h, u)) {
                    latch_cnt[h]++;
                    res->backedges++;
                }
            }
        }
    }

    int acc = 0;
    for (int h = 0; h < n; h++) {
        latch_off[h] = acc;
        acc += latch_cnt[h];
    }
    int cur[N_BLKS];
    for (int h = 0; h < n; h++) cur[h] = latch_off[h];
    for (int u = 0; u < n; u++) {
        int bu = g->blk[u];
        for (int e = 0; e < MAX_SUCC; e++) {
            int bh = cfg->succ[bu * MAX_SUCC + e];
            if (bh >= 0) {
                int h = g->rpo[bh];
                if (h >= 0 && dominates(dom, h, u)) {
                    latches[cur[h]++] = u;
                }
            }
        }
    }

    /* Order loop headers deepest-dom first (innermost loops first) */
    int hdrs[N_BLKS];
    int n_hdrs = 0;
    for (int h = 0; h < n; h++) {
        if (latch_cnt[h] > 0) hdrs[n_hdrs++] = h;
    }
    for (int i = 1; i < n_hdrs; i++) {
        int key = hdrs[i];
        int kd = dom->depth[key];
        int j = i - 1;
        while (j >= 0 && (dom->depth[hdrs[j]] < kd || (dom->depth[hdrs[j]] == kd && hdrs[j] < key))) {
            hdrs[j + 1] = hdrs[j];
            j--;
        }
        hdrs[j + 1] = key;
    }

    res->loops_found = n_hdrs;
    int in_loop[N_BLKS];
    int wl[N_BLKS];
    int body[N_BLKS];
    int is_inv[N_INSTS];

    for (int hi = 0; hi < n_hdrs; hi++) {
        int h = hdrs[hi];
        for (int i = 0; i < n; i++) in_loop[i] = 0;
        in_loop[h] = 1;
        int wtop = 0;
        int bcnt = 0;
        body[bcnt++] = h;

        int ls = latch_off[h];
        int le = ls + latch_cnt[h];
        for (int li = ls; li < le; li++) {
            int lt = latches[li];
            if (!in_loop[lt]) {
                in_loop[lt] = 1;
                wl[wtop++] = lt;
                body[bcnt++] = lt;
            }
        }
        while (wtop > 0) {
            int v = wl[--wtop];
            int ps = g->poff[v];
            int pe = g->poff[v + 1];
            for (int p = ps; p < pe; p++) {
                int pr = g->plist[p];
                if (!in_loop[pr]) {
                    in_loop[pr] = 1;
                    wl[wtop++] = pr;
                    body[bcnt++] = pr;
                }
            }
        }

        /* Sort body in ascending RPO order for deterministic scanning */
        for (int i = 1; i < bcnt; i++) {
            int kv = body[i];
            int j = i - 1;
            while (j >= 0 && body[j] > kv) {
                body[j + 1] = body[j];
                j--;
            }
            body[j + 1] = kv;
        }

        res->loop_body_blks += bcnt;
        for (int i = 0; i < bcnt; i++) {
            res->loop_depth[body[i]]++;
        }

        int preheader = (h > 0) ? dom->idom[h] : -1;
        if (preheader < 0 || in_loop[preheader]) continue;
        int preheader_blk = g->blk[preheader];

        /* Precompute which loop blocks dominate all latches (safe for speculative load hoisting) */
        int dom_all_latches[N_BLKS];
        for (int i = 0; i < bcnt; i++) {
            int br = body[i];
            int ok = 1;
            for (int li = ls; li < le; li++) {
                if (!dominates(dom, br, latches[li])) {
                    ok = 0;
                    break;
                }
            }
            dom_all_latches[i] = ok;
        }

        for (int i = 0; i < N_INSTS; i++) is_inv[i] = 0;

        int changed = 1;
        while (changed) {
            changed = 0;
            res->licm_iters++;
            for (int bi = 0; bi < bcnt; bi++) {
                int br = body[bi];
                int orig_b = g->blk[br];
                int base = orig_b * INSTS_PER_BLK;
                for (int k = 0; k < INSTS_PER_BLK; k++) {
                    int id = base + k;
                    if (is_inv[id]) continue;
                    /* Skip if already hoisted out of this loop */
                    int cur_r = g->rpo[cfg->def_blk[id]];
                    if (cur_r < 0 || !in_loop[cur_r]) continue;

                    int op = cfg->op[id];
                    if (op == OP_STORE_EFF || op == OP_PHI) continue;
                    if (op == OP_LOAD_INV && !dom_all_latches[bi]) continue;

                    int ok = 1;
                    if (op != OP_CONST) {
                        int a0 = cfg->arg0[id];
                        int r0 = g->rpo[cfg->def_blk[a0]];
                        if (r0 >= 0 && in_loop[r0] && !is_inv[a0]) ok = 0;
                        if (ok && op != OP_SHL && op != OP_LOAD_INV) {
                            int a1 = cfg->arg1[id];
                            int r1 = g->rpo[cfg->def_blk[a1]];
                            if (r1 >= 0 && in_loop[r1] && !is_inv[a1]) ok = 0;
                        }
                    }
                    if (ok) {
                        is_inv[id] = 1;
                        cfg->def_blk[id] = preheader_blk;
                        res->licm_hoisted++;
                        if (op == OP_LOAD_INV) res->licm_load_hoisted++;
                        changed = 1;
                    }
                }
            }
        }
    }
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        long v = strtol(argv[1], NULL, 10);
        if (v > 0 && v <= 1000000) scale = (int)v;
    }
    int n_cfgs = scale * 256;

    Cfg cfg;
    RpoGraph g;
    DomTree dom;
    GvnCtx gvn;
    memset(&gvn, 0, sizeof(gvn));
    LicmRes licm;

    int64_t tot_dom_sum = 0;
    int64_t tot_depth_sum = 0;
    int64_t tot_dom_iters = 0;
    int64_t tot_gvn_hits = 0;
    int64_t tot_gvn_folded = 0;
    int64_t tot_gvn_alg = 0;
    int64_t tot_gvn_phi = 0;
    int64_t tot_gvn_vns = 0;
    int64_t tot_backedges = 0;
    int64_t tot_loops = 0;
    int64_t tot_loop_blks = 0;
    int64_t tot_hoisted = 0;
    int64_t tot_load_hoisted = 0;
    int64_t tot_licm_iters = 0;
    uint64_t h = 14695981039346656037ULL;

    for (int ci = 0; ci < n_cfgs; ci++) {
        int seed = (int)(((uint64_t)246813579ULL + (uint64_t)ci * 2654435761ULL) & (uint64_t)VAL_MASK);
        gen_cfg(&cfg, seed);
        compute_rpo(&cfg, &g);
        compute_dom_chk(&g, &dom);
        run_scoped_gvn(&cfg, &g, &dom, &gvn);
        run_natural_loop_licm(&cfg, &g, &dom, &licm);

        for (int r = 0; r < g.n_rpo; r++) {
            int idb = g.blk[dom.idom[r]];
            tot_dom_sum += idb;
            tot_depth_sum += dom.depth[r];
            h = fnv_u32(h, idb);
            h = fnv_u32(h, dom.depth[r]);
            h = fnv_u32(h, dom.tin[r]);
            h = fnv_u32(h, licm.loop_depth[r]);
        }
        for (int i = 0; i < N_INSTS; i++) {
            h = fnv_u32(h, gvn.inst_vn[i]);
            h = fnv_u32(h, cfg.def_blk[i]);
        }

        tot_dom_iters += dom.iters;
        tot_gvn_hits += gvn.gvn_hits;
        tot_gvn_folded += gvn.gvn_folded;
        tot_gvn_alg += gvn.gvn_alg;
        tot_gvn_phi += gvn.gvn_phi_simp;
        tot_gvn_vns += gvn.next_vn;
        tot_backedges += licm.backedges;
        tot_loops += licm.loops_found;
        tot_loop_blks += licm.loop_body_blks;
        tot_hoisted += licm.licm_hoisted;
        tot_load_hoisted += licm.licm_load_hoisted;
        tot_licm_iters += licm.licm_iters;
    }

    printf("compiler_cooper_dom_gvn_licm scale=%d cfgs=%d blocks=%d insts=%d\n",
           scale, n_cfgs, N_BLKS, N_INSTS);
    printf("dom dom_sum=%lld depth_sum=%lld dom_iters=%lld\n",
           (long long)tot_dom_sum, (long long)tot_depth_sum, (long long)tot_dom_iters);
    printf("gvn hits=%lld folded=%lld alg=%lld phi_simp=%lld vns=%lld\n",
           (long long)tot_gvn_hits, (long long)tot_gvn_folded, (long long)tot_gvn_alg,
           (long long)tot_gvn_phi, (long long)tot_gvn_vns);
    printf("licm backedges=%lld loops=%lld loop_blks=%lld hoisted=%lld load_hoisted=%lld iters=%lld fnv64=%016llx\n",
           (long long)tot_backedges, (long long)tot_loops, (long long)tot_loop_blks,
           (long long)tot_hoisted, (long long)tot_load_hoisted, (long long)tot_licm_iters,
           (unsigned long long)h);
    return 0;
}
