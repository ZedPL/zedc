/* Compiler Middle-End Benchmark: Cooper-Harvey-Kennedy Dominator Tree + Dominance Frontiers
 * + Minimal SSA Phi Insertion & Renaming + Scoped Hash GVN + Poletto-Sarkar Linear-Scan RegAlloc.
 *
 * Pure deterministic integer computation (C99 Reference), bit-exact parity with Pure-Zed counterpart.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define BASE_FUNCS 160
#define N_BLOCKS 96
#define N_VARS 16
#define INSTS_PER_BLK 8
#define MAX_INSTS (N_BLOCKS * INSTS_PER_BLK)
#define MAX_EDGES (N_BLOCKS * 2)
#define MAX_DF (N_BLOCKS * 16)
#define MAX_PHIS (N_BLOCKS * N_VARS)
#define MAX_SSA (N_VARS + MAX_INSTS + MAX_PHIS + 16)
#define VSTK_STRIDE 1024
#define GVN_TAB_SZ 2048
#define GVN_TAB_MASK (GVN_TAB_SZ - 1)
#define MAX_GVN_UNDO (MAX_INSTS + MAX_PHIS + 64)
#define NUM_REGS 8

#define OP_CONST 0
#define OP_ADD 1
#define OP_SUB 2
#define OP_MUL 3
#define OP_XOR 4
#define OP_AND 5
#define OP_SHL 6
#define OP_LOAD 7
#define OP_STORE 8

#define FNV_OFFSET_BASIS 14695981039346656037ULL
#define FNV_PRIME 1099511628211ULL

static inline uint32_t xorshift32(uint32_t *state) {
    uint32_t x = *state;
    x ^= (x << 13);
    x ^= (x >> 17);
    x ^= (x << 5);
    *state = x;
    return x;
}

static inline uint64_t fnv64_step(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        uint64_t b = (u >> (k * 8)) & 0xFFULL;
        h = (h ^ b) * FNV_PRIME;
    }
    return h;
}

typedef struct {
    /* CFG */
    int32_t succ0[N_BLOCKS];
    int32_t succ1[N_BLOCKS];
    int32_t pred_cnt[N_BLOCKS];
    int32_t pred_off[N_BLOCKS + 1];
    int32_t pred_cur[N_BLOCKS];
    int32_t pred_list[MAX_EDGES];

    /* RPO & Dominator Tree */
    int32_t visited[N_BLOCKS];
    int32_t dfs_blk[N_BLOCKS];
    int32_t dfs_st[N_BLOCKS];
    int32_t postorder[N_BLOCKS];
    int32_t rpo[N_BLOCKS];
    int32_t rpo_num[N_BLOCKS];
    int32_t idom[N_BLOCKS];
    int32_t dom_cnt[N_BLOCKS];
    int32_t dom_off[N_BLOCKS + 1];
    int32_t dom_cur[N_BLOCKS];
    int32_t dom_child[N_BLOCKS];

    /* Dominance Frontiers */
    int32_t df_cnt[N_BLOCKS];
    int32_t df_off[N_BLOCKS + 1];
    int32_t df_cur[N_BLOCKS];
    int32_t df_list[MAX_DF];
    int32_t df_edge_src[MAX_DF];
    int32_t df_edge_dst[MAX_DF];
    int32_t df_mark[N_BLOCKS];

    /* Base IR instructions */
    int32_t inst_op[MAX_INSTS];
    int32_t inst_dst[MAX_INSTS];
    int32_t inst_lhs[MAX_INSTS];
    int32_t inst_rhs[MAX_INSTS];
    int32_t inst_imm[MAX_INSTS];
    int32_t inst_def_ssa[MAX_INSTS];
    int32_t inst_lhs_ssa[MAX_INSTS];
    int32_t inst_rhs_ssa[MAX_INSTS];

    /* SSA Phi placement & renaming */
    int32_t var_def_mark[N_BLOCKS];
    int32_t phi_mark[N_BLOCKS];
    int32_t wl_mark[N_BLOCKS];
    int32_t worklist[N_BLOCKS];

    int32_t phi_blk_cnt[N_BLOCKS];
    int32_t phi_blk_off[N_BLOCKS + 1];
    int32_t phi_blk_cur[N_BLOCKS];
    int32_t phi_tmp_blk[MAX_PHIS];
    int32_t phi_tmp_var[MAX_PHIS];
    int32_t phi_var[MAX_PHIS];
    int32_t phi_def_ssa[MAX_PHIS];
    int32_t phi_arg_cnt[MAX_PHIS];
    int32_t phi_arg0[MAX_PHIS];
    int32_t phi_arg1[MAX_PHIS];
    int32_t phi_arg_more[MAX_PHIS];
    int32_t phi_arg_hash[MAX_PHIS];

    int32_t vstk[N_VARS * VSTK_STRIDE];
    int32_t vtop[N_VARS];
    int32_t push_cnt[N_BLOCKS];
    int32_t push_var[MAX_SSA];
    int32_t push_off[N_BLOCKS];

    /* GVN */
    int32_t gvn_k_op[GVN_TAB_SZ];
    int32_t gvn_k_lhs[GVN_TAB_SZ];
    int32_t gvn_k_rhs[GVN_TAB_SZ];
    int32_t gvn_k_ep[GVN_TAB_SZ];
    int32_t gvn_val[GVN_TAB_SZ];
    int32_t gvn_undo_slot[MAX_GVN_UNDO];
    int32_t gvn_undo_mark[N_BLOCKS];
    int32_t canon_vn[MAX_SSA];
    int32_t vn_is_const[MAX_SSA];
    int32_t vn_const_val[MAX_SSA];

    /* Linear-scan register allocation */
    int32_t blk_start_pos[N_BLOCKS];
    int32_t blk_end_pos[N_BLOCKS];
    int32_t iv_start[MAX_SSA];
    int32_t iv_end[MAX_SSA];
    int32_t sort_cnt[MAX_INSTS + MAX_PHIS + N_VARS + 32];
    int32_t sort_off[MAX_INSTS + MAX_PHIS + N_VARS + 32];
    int32_t sorted_vn[MAX_SSA];
    int32_t active_vn[NUM_REGS + 2];
    int32_t active_end[NUM_REGS + 2];
    int32_t active_reg[NUM_REGS + 2];
    int32_t vn_reg[MAX_SSA];
    int32_t vn_spill[MAX_SSA];

    /* Accumulated benchmark statistics & checksums */
    int64_t total_blocks;
    int64_t total_edges;
    int64_t total_dom_iters;
    int64_t total_df_entries;
    int64_t total_phis;
    int64_t total_ssa_vals;
    int64_t total_gvn_cse;
    int64_t total_gvn_fold;
    int64_t total_gvn_phi_elim;
    int64_t total_intervals;
    int64_t total_reg_assigned;
    int64_t total_spills;
    int64_t max_spill_slots;
    uint64_t dom_fnv64;
    uint64_t ssa_gvn_fnv64;
    uint64_t ra_fnv64;
} BenchCtx;

static void generate_cfg_and_ir(BenchCtx *c, uint32_t *rng) {
    for (int b = 0; b < N_BLOCKS; b++) {
        c->pred_cnt[b] = 0;
    }

    int edges = 0;
    for (int b = 0; b < N_BLOCKS; b++) {
        if (b == N_BLOCKS - 1) {
            c->succ0[b] = -1;
            c->succ1[b] = -1;
        } else {
            int s0 = b + 1;
            int s1 = -1;
            uint32_t r = xorshift32(rng) % 100U;
            if (b < N_BLOCKS - 2) {
                if (r < 40U) {
                    int jump = 2 + (int)(xorshift32(rng) % 7U);
                    s1 = b + jump;
                    if (s1 >= N_BLOCKS) s1 = N_BLOCKS - 1;
                } else if (r < 68U && b >= 2) {
                    int back = 1 + (int)(xorshift32(rng) % 8U);
                    s1 = b - back;
                    if (s1 < 1) s1 = 1;
                } else if (r < 84U) {
                    s1 = b + 2;
                }
            }
            if (s1 == s0) s1 = -1;
            c->succ0[b] = s0;
            c->succ1[b] = s1;
            c->pred_cnt[s0]++;
            edges++;
            if (s1 >= 0) {
                c->pred_cnt[s1]++;
                edges++;
            }
        }
    }

    c->pred_off[0] = 0;
    for (int b = 0; b < N_BLOCKS; b++) {
        c->pred_cur[b] = c->pred_off[b];
        c->pred_off[b + 1] = c->pred_off[b] + c->pred_cnt[b];
    }
    for (int b = 0; b < N_BLOCKS; b++) {
        int s0 = c->succ0[b];
        int s1 = c->succ1[b];
        if (s0 >= 0) {
            c->pred_list[c->pred_cur[s0]++] = b;
        }
        if (s1 >= 0) {
            c->pred_list[c->pred_cur[s1]++] = b;
        }
    }

    /* Generate 3-address IR instructions */
    for (int b = 0; b < N_BLOCKS; b++) {
        for (int k = 0; k < INSTS_PER_BLK; k++) {
            int idx = b * INSTS_PER_BLK + k;
            uint32_t r = xorshift32(rng);
            int op = 0;
            int dst = (int)((r >> 4) & 15U);
            int lhs = (int)((r >> 8) & 15U);
            int rhs = (int)((r >> 12) & 15U);
            int imm = (int)((r >> 16) & 255U) - 128;

            /* 28% chance to reuse a previous instruction's (op, lhs, rhs) for GVN CSE stress */
            if (idx > 4 && (r & 31U) < 9U) {
                int src = idx - 1 - (int)((r >> 24) % 4U);
                int sop = c->inst_op[src];
                if (sop >= OP_ADD && sop <= OP_SHL) {
                    op = sop;
                    lhs = c->inst_lhs[src];
                    rhs = c->inst_rhs[src];
                    imm = c->inst_imm[src];
                } else {
                    op = OP_ADD;
                }
            } else {
                uint32_t sel = r % 20U;
                if (sel < 3U) {
                    op = OP_CONST;
                } else if (sel < 7U) {
                    op = OP_ADD;
                } else if (sel < 10U) {
                    op = OP_SUB;
                } else if (sel < 12U) {
                    op = OP_MUL;
                } else if (sel < 14U) {
                    op = OP_XOR;
                } else if (sel < 16U) {
                    op = OP_AND;
                } else if (sel < 17U) {
                    op = OP_SHL;
                    imm = (int)((r >> 20) & 7U);
                } else if (sel < 19U) {
                    op = OP_LOAD;
                } else {
                    op = OP_STORE;
                    dst = -1;
                }
            }
            c->inst_op[idx] = op;
            c->inst_dst[idx] = dst;
            c->inst_lhs[idx] = lhs;
            c->inst_rhs[idx] = rhs;
            c->inst_imm[idx] = imm;
        }
    }

    c->total_blocks += N_BLOCKS;
    c->total_edges += edges;
}

static inline int32_t chk_intersect(const BenchCtx *c, int32_t f1, int32_t f2) {
    while (f1 != f2) {
        while (c->rpo_num[f1] > c->rpo_num[f2]) {
            f1 = c->idom[f1];
        }
        while (c->rpo_num[f2] > c->rpo_num[f1]) {
            f2 = c->idom[f2];
        }
    }
    return f1;
}

static int compute_dom_and_df(BenchCtx *c) {
    /* 1. Iterative DFS for Postorder -> RPO */
    for (int b = 0; b < N_BLOCKS; b++) {
        c->visited[b] = 0;
        c->rpo_num[b] = -1;
        c->idom[b] = -1;
        c->dom_cnt[b] = 0;
        c->df_cnt[b] = 0;
        c->df_mark[b] = -1;
    }

    int sp = 0;
    int po_len = 0;
    c->visited[0] = 1;
    c->dfs_blk[0] = 0;
    c->dfs_st[0] = 0;
    sp = 1;

    while (sp > 0) {
        int top = sp - 1;
        int b = c->dfs_blk[top];
        int st = c->dfs_st[top];
        if (st == 0) {
            c->dfs_st[top] = 1;
            int s0 = c->succ0[b];
            if (s0 >= 0 && !c->visited[s0]) {
                c->visited[s0] = 1;
                c->dfs_blk[sp] = s0;
                c->dfs_st[sp] = 0;
                sp++;
            }
        } else if (st == 1) {
            c->dfs_st[top] = 2;
            int s1 = c->succ1[b];
            if (s1 >= 0 && !c->visited[s1]) {
                c->visited[s1] = 1;
                c->dfs_blk[sp] = s1;
                c->dfs_st[sp] = 0;
                sp++;
            }
        } else {
            sp--;
            c->postorder[po_len++] = b;
        }
    }

    int n_reach = po_len;
    for (int i = 0; i < n_reach; i++) {
        int b = c->postorder[n_reach - 1 - i];
        c->rpo[i] = b;
        c->rpo_num[b] = i;
    }

    /* 2. Cooper-Harvey-Kennedy iterative dominator algorithm */
    c->idom[0] = 0;
    int changed = 1;
    int iters = 0;
    while (changed) {
        changed = 0;
        iters++;
        for (int ri = 1; ri < n_reach; ri++) {
            int b = c->rpo[ri];
            int p_start = c->pred_off[b];
            int p_end = c->pred_off[b + 1];
            int new_idom = -1;
            for (int pi = p_start; pi < p_end; pi++) {
                int p = c->pred_list[pi];
                if (c->idom[p] != -1) {
                    if (new_idom == -1) {
                        new_idom = p;
                    } else {
                        new_idom = chk_intersect(c, p, new_idom);
                    }
                }
            }
            if (new_idom != -1 && c->idom[b] != new_idom) {
                c->idom[b] = new_idom;
                changed = 1;
            }
        }
    }
    c->total_dom_iters += iters;

    /* 3. Build dominator tree children CSR */
    for (int ri = 1; ri < n_reach; ri++) {
        int b = c->rpo[ri];
        int d = c->idom[b];
        if (d >= 0) c->dom_cnt[d]++;
    }
    c->dom_off[0] = 0;
    for (int b = 0; b < N_BLOCKS; b++) {
        c->dom_cur[b] = c->dom_off[b];
        c->dom_off[b + 1] = c->dom_off[b] + c->dom_cnt[b];
    }
    for (int ri = 1; ri < n_reach; ri++) {
        int b = c->rpo[ri];
        int d = c->idom[b];
        if (d >= 0) {
            c->dom_child[c->dom_cur[d]++] = b;
        }
    }

    /* 4. Dominance Frontiers (CHK Section 5) */
    int df_edges = 0;
    for (int ri = 0; ri < n_reach; ri++) {
        int b = c->rpo[ri];
        int p_start = c->pred_off[b];
        int p_end = c->pred_off[b + 1];
        if (p_end - p_start >= 2) {
            int idb = c->idom[b];
            for (int pi = p_start; pi < p_end; pi++) {
                int runner = c->pred_list[pi];
                if (c->rpo_num[runner] < 0) continue;
                while (runner != idb && runner != -1) {
                    if (c->df_mark[runner] != b) {
                        c->df_mark[runner] = b;
                        if (df_edges < MAX_DF) {
                            c->df_edge_src[df_edges] = runner;
                            c->df_edge_dst[df_edges] = b;
                            df_edges++;
                            c->df_cnt[runner]++;
                        }
                    }
                    if (runner == 0) break;
                    runner = c->idom[runner];
                }
            }
        }
    }

    c->df_off[0] = 0;
    for (int b = 0; b < N_BLOCKS; b++) {
        c->df_cur[b] = c->df_off[b];
        c->df_off[b + 1] = c->df_off[b] + c->df_cnt[b];
    }
    for (int i = 0; i < df_edges; i++) {
        int src = c->df_edge_src[i];
        c->df_list[c->df_cur[src]++] = c->df_edge_dst[i];
    }

    c->total_df_entries += df_edges;
    for (int b = 0; b < N_BLOCKS; b++) {
        int64_t tag = ((int64_t)(c->idom[b] + 2) << 16) ^ ((int64_t)c->df_cnt[b] << 8) ^ (int64_t)(c->rpo_num[b] + 2);
        c->dom_fnv64 = fnv64_step(c->dom_fnv64, tag);
    }

    return n_reach;
}

static int build_ssa_and_rename(BenchCtx *c, int n_reach) {
    /* 1. Minimal SSA Phi placement via Iterated Dominance Frontier */
    for (int b = 0; b < N_BLOCKS; b++) {
        c->phi_blk_cnt[b] = 0;
        c->var_def_mark[b] = -1;
        c->phi_mark[b] = -1;
        c->wl_mark[b] = -1;
    }

    int n_phis = 0;
    for (int v = 0; v < N_VARS; v++) {
        int wl_head = 0;
        int wl_tail = 0;
        for (int ri = 0; ri < n_reach; ri++) {
            int b = c->rpo[ri];
            int base = b * INSTS_PER_BLK;
            int has_d = 0;
            for (int k = 0; k < INSTS_PER_BLK; k++) {
                if (c->inst_dst[base + k] == v) {
                    has_d = 1;
                    break;
                }
            }
            if (has_d) {
                c->var_def_mark[b] = v;
                c->wl_mark[b] = v;
                c->worklist[wl_tail++] = b;
            }
        }

        while (wl_head < wl_tail) {
            int d = c->worklist[wl_head++];
            int ds = c->df_off[d];
            int de = c->df_off[d + 1];
            for (int i = ds; i < de; i++) {
                int y = c->df_list[i];
                if (c->phi_mark[y] != v) {
                    c->phi_mark[y] = v;
                    if (n_phis < MAX_PHIS) {
                        c->phi_tmp_blk[n_phis] = y;
                        c->phi_tmp_var[n_phis] = v;
                        n_phis++;
                        c->phi_blk_cnt[y]++;
                    }
                    if (c->var_def_mark[y] != v && c->wl_mark[y] != v) {
                        c->wl_mark[y] = v;
                        c->worklist[wl_tail++] = y;
                    }
                }
            }
        }
    }

    c->phi_blk_off[0] = 0;
    for (int b = 0; b < N_BLOCKS; b++) {
        c->phi_blk_cur[b] = c->phi_blk_off[b];
        c->phi_blk_off[b + 1] = c->phi_blk_off[b] + c->phi_blk_cnt[b];
    }
    for (int i = 0; i < n_phis; i++) {
        int b = c->phi_tmp_blk[i];
        int p = c->phi_blk_cur[b]++;
        c->phi_var[p] = c->phi_tmp_var[i];
        c->phi_def_ssa[p] = -1;
        c->phi_arg_cnt[p] = 0;
        c->phi_arg0[p] = -1;
        c->phi_arg1[p] = -1;
        c->phi_arg_more[p] = 0;
        c->phi_arg_hash[p] = 0;
    }

    /* 2. Dominator-Tree Iterative SSA Renaming */
    for (int v = 0; v < N_VARS; v++) {
        c->vstk[v * VSTK_STRIDE] = v;
        c->vtop[v] = 1;
    }

    int next_ssa = N_VARS;
    int push_top = 0;
    int sp = 0;
    c->dfs_blk[0] = 0;
    c->dfs_st[0] = 0;
    sp = 1;

    while (sp > 0) {
        int top = sp - 1;
        int b = c->dfs_blk[top];
        int st = c->dfs_st[top];
        if (st == 0) {
            c->push_off[b] = push_top;
            /* Define Phis in block b */
            int ps = c->phi_blk_off[b];
            int pe = c->phi_blk_off[b + 1];
            for (int pi = ps; pi < pe; pi++) {
                int v = c->phi_var[pi];
                int id = next_ssa++;
                c->phi_def_ssa[pi] = id;
                int vt = c->vtop[v];
                c->vstk[v * VSTK_STRIDE + vt] = id;
                c->vtop[v] = vt + 1;
                c->push_var[push_top++] = v;
            }
            /* Rename instructions in block b */
            int base = b * INSTS_PER_BLK;
            for (int k = 0; k < INSTS_PER_BLK; k++) {
                int idx = base + k;
                int op = c->inst_op[idx];
                int lv = c->inst_lhs[idx];
                int rv = c->inst_rhs[idx];
                int dv = c->inst_dst[idx];
                if (op != OP_CONST) {
                    c->inst_lhs_ssa[idx] = c->vstk[lv * VSTK_STRIDE + c->vtop[lv] - 1];
                } else {
                    c->inst_lhs_ssa[idx] = -1;
                }
                if ((op >= OP_ADD && op <= OP_AND) || op == OP_STORE) {
                    c->inst_rhs_ssa[idx] = c->vstk[rv * VSTK_STRIDE + c->vtop[rv] - 1];
                } else {
                    c->inst_rhs_ssa[idx] = -1;
                }
                if (dv >= 0) {
                    int id = next_ssa++;
                    c->inst_def_ssa[idx] = id;
                    int vt = c->vtop[dv];
                    c->vstk[dv * VSTK_STRIDE + vt] = id;
                    c->vtop[dv] = vt + 1;
                    c->push_var[push_top++] = dv;
                } else {
                    c->inst_def_ssa[idx] = -1;
                }
            }
            c->push_cnt[b] = push_top - c->push_off[b];

            /* Fill incoming Phi operands in successors */
            for (int edge = 0; edge < 2; edge++) {
                int s = (edge == 0) ? c->succ0[b] : c->succ1[b];
                if (s < 0) continue;
                int sps = c->phi_blk_off[s];
                int spe = c->phi_blk_off[s + 1];
                for (int pi = sps; pi < spe; pi++) {
                    int v = c->phi_var[pi];
                    int cur_id = c->vstk[v * VSTK_STRIDE + c->vtop[v] - 1];
                    int def_id = c->phi_def_ssa[pi];
                    c->phi_arg_cnt[pi]++;
                    if (cur_id != def_id) {
                        if (c->phi_arg0[pi] == -1 || c->phi_arg0[pi] == cur_id) {
                            c->phi_arg0[pi] = cur_id;
                        } else if (c->phi_arg1[pi] == -1 || c->phi_arg1[pi] == cur_id) {
                            c->phi_arg1[pi] = cur_id;
                        } else {
                            c->phi_arg_more[pi] = 1;
                        }
                    }
                    uint32_t h = (uint32_t)c->phi_arg_hash[pi];
                    h = (h * 16777619U) ^ (uint32_t)(cur_id + 1);
                    c->phi_arg_hash[pi] = (int32_t)(h & 0x7FFFFFFFU);
                }
            }

            c->dfs_st[top] = c->dom_off[b] + 1;
        } else {
            int child_idx = st - 1;
            int child_end = c->dom_off[b + 1];
            if (child_idx < child_end) {
                c->dfs_st[top] = st + 1;
                int ch = c->dom_child[child_idx];
                c->dfs_blk[sp] = ch;
                c->dfs_st[sp] = 0;
                sp++;
            } else {
                int po = c->push_off[b];
                int pc = c->push_cnt[b];
                for (int i = po + pc - 1; i >= po; i--) {
                    int v = c->push_var[i];
                    c->vtop[v]--;
                }
                push_top = po;
                sp--;
            }
        }
    }

    c->total_phis += n_phis;
    c->total_ssa_vals += next_ssa;
    return next_ssa;
}

static inline int32_t gvn_hash_key(int32_t op, int32_t lhs, int32_t rhs, int32_t ep) {
    uint32_t h = 2166136261U;
    h = (h ^ (uint32_t)(op + 3)) * 16777619U;
    h = (h ^ (uint32_t)(lhs + 7)) * 16777619U;
    h = (h ^ (uint32_t)(rhs + 13)) * 16777619U;
    h = (h ^ (uint32_t)(ep + 19)) * 16777619U;
    return (int32_t)(h & (uint32_t)GVN_TAB_MASK);
}

static void run_scoped_gvn(BenchCtx *c, int next_ssa) {
    for (int i = 0; i < GVN_TAB_SZ; i++) {
        c->gvn_val[i] = -1;
    }
    for (int i = 0; i < next_ssa; i++) {
        c->canon_vn[i] = i;
        c->vn_is_const[i] = 0;
        c->vn_const_val[i] = 0;
    }

    int undo_top = 0;
    int mem_epoch = 0;
    int sp = 0;
    c->dfs_blk[0] = 0;
    c->dfs_st[0] = 0;
    sp = 1;

    while (sp > 0) {
        int top = sp - 1;
        int b = c->dfs_blk[top];
        int st = c->dfs_st[top];
        if (st == 0) {
            c->gvn_undo_mark[b] = undo_top;

            /* Process Phis: trivial and GVN-congruent Phi elimination */
            int ps = c->phi_blk_off[b];
            int pe = c->phi_blk_off[b + 1];
            for (int pi = ps; pi < pe; pi++) {
                int def_id = c->phi_def_ssa[pi];
                if (def_id < 0) continue;
                if (!c->phi_arg_more[pi] && c->phi_arg0[pi] >= 0) {
                    int v0 = c->canon_vn[c->phi_arg0[pi]];
                    int a1 = c->phi_arg1[pi];
                    if (a1 == -1 || c->canon_vn[a1] == v0) {
                        c->canon_vn[def_id] = v0;
                        c->total_gvn_phi_elim++;
                    } else {
                        c->canon_vn[def_id] = def_id;
                    }
                } else {
                    c->canon_vn[def_id] = def_id;
                }
            }

            /* Process Instructions: constant folding + scoped hash GVN */
            int base = b * INSTS_PER_BLK;
            for (int k = 0; k < INSTS_PER_BLK; k++) {
                int idx = base + k;
                int op = c->inst_op[idx];
                int def_id = c->inst_def_ssa[idx];
                if (op == OP_STORE) {
                    mem_epoch++;
                    continue;
                }
                if (def_id < 0) continue;

                if (op == OP_CONST) {
                    int imm = c->inst_imm[idx];
                    int slot = gvn_hash_key(OP_CONST, imm, 0, 0);
                    int found = -1;
                    for (int probe = 0; probe < 16; probe++) {
                        int s = (slot + probe) & GVN_TAB_MASK;
                        if (c->gvn_val[s] == -1) {
                            c->gvn_k_op[s] = OP_CONST;
                            c->gvn_k_lhs[s] = imm;
                            c->gvn_k_rhs[s] = 0;
                            c->gvn_k_ep[s] = 0;
                            c->gvn_val[s] = def_id;
                            c->gvn_undo_slot[undo_top++] = s;
                            break;
                        }
                        if (c->gvn_k_op[s] == OP_CONST && c->gvn_k_lhs[s] == imm) {
                            found = c->gvn_val[s];
                            break;
                        }
                    }
                    if (found >= 0) {
                        c->canon_vn[def_id] = found;
                        c->total_gvn_cse++;
                    } else {
                        c->canon_vn[def_id] = def_id;
                        c->vn_is_const[def_id] = 1;
                        c->vn_const_val[def_id] = imm;
                    }
                    continue;
                }

                int l_vn = c->canon_vn[c->inst_lhs_ssa[idx]];
                int r_vn = (c->inst_rhs_ssa[idx] >= 0) ? c->canon_vn[c->inst_rhs_ssa[idx]] : c->inst_imm[idx];

                /* Canonicalize commutative ops */
                if (op == OP_ADD || op == OP_MUL || op == OP_XOR || op == OP_AND) {
                    if (l_vn > r_vn) {
                        int tmp = l_vn;
                        l_vn = r_vn;
                        r_vn = tmp;
                    }
                }

                /* Constant folding for pure binary/shift ops */
                int folded = 0;
                int32_t fval = 0;
                if (op >= OP_ADD && op <= OP_AND && c->vn_is_const[l_vn] && c->vn_is_const[r_vn]) {
                    int64_t a = (int64_t)c->vn_const_val[l_vn];
                    int64_t bv = (int64_t)c->vn_const_val[r_vn];
                    int64_t res = 0;
                    if (op == OP_ADD) res = a + bv;
                    else if (op == OP_SUB) res = a - bv;
                    else if (op == OP_MUL) res = a * bv;
                    else if (op == OP_XOR) res = a ^ bv;
                    else res = a & bv;
                    fval = (int32_t)((res & 0xFFFF) - 32768);
                    folded = 1;
                } else if (op == OP_SHL && c->vn_is_const[l_vn]) {
                    int64_t a = (int64_t)c->vn_const_val[l_vn];
                    int sh = r_vn & 7;
                    int64_t res = (a & 0xFFFF) << sh;
                    fval = (int32_t)((res & 0xFFFF) - 32768);
                    folded = 1;
                }

                if (folded) {
                    c->total_gvn_fold++;
                    int slot = gvn_hash_key(OP_CONST, fval, 0, 0);
                    int found = -1;
                    for (int probe = 0; probe < 16; probe++) {
                        int s = (slot + probe) & GVN_TAB_MASK;
                        if (c->gvn_val[s] == -1) {
                            c->gvn_k_op[s] = OP_CONST;
                            c->gvn_k_lhs[s] = fval;
                            c->gvn_k_rhs[s] = 0;
                            c->gvn_k_ep[s] = 0;
                            c->gvn_val[s] = def_id;
                            c->gvn_undo_slot[undo_top++] = s;
                            break;
                        }
                        if (c->gvn_k_op[s] == OP_CONST && c->gvn_k_lhs[s] == fval) {
                            found = c->gvn_val[s];
                            break;
                        }
                    }
                    if (found >= 0) {
                        c->canon_vn[def_id] = found;
                    } else {
                        c->canon_vn[def_id] = def_id;
                        c->vn_is_const[def_id] = 1;
                        c->vn_const_val[def_id] = fval;
                    }
                    continue;
                }

                int ep = (op == OP_LOAD) ? mem_epoch : 0;
                int slot = gvn_hash_key(op, l_vn, r_vn, ep);
                int found = -1;
                for (int probe = 0; probe < 16; probe++) {
                    int s = (slot + probe) & GVN_TAB_MASK;
                    if (c->gvn_val[s] == -1) {
                        c->gvn_k_op[s] = op;
                        c->gvn_k_lhs[s] = l_vn;
                        c->gvn_k_rhs[s] = r_vn;
                        c->gvn_k_ep[s] = ep;
                        c->gvn_val[s] = def_id;
                        c->gvn_undo_slot[undo_top++] = s;
                        break;
                    }
                    if (c->gvn_k_op[s] == op && c->gvn_k_lhs[s] == l_vn &&
                        c->gvn_k_rhs[s] == r_vn && c->gvn_k_ep[s] == ep) {
                        found = c->gvn_val[s];
                        break;
                    }
                }
                if (found >= 0) {
                    c->canon_vn[def_id] = found;
                    c->total_gvn_cse++;
                } else {
                    c->canon_vn[def_id] = def_id;
                }
            }

            c->dfs_st[top] = c->dom_off[b] + 1;
        } else {
            int child_idx = st - 1;
            int child_end = c->dom_off[b + 1];
            if (child_idx < child_end) {
                c->dfs_st[top] = st + 1;
                int ch = c->dom_child[child_idx];
                c->dfs_blk[sp] = ch;
                c->dfs_st[sp] = 0;
                sp++;
            } else {
                int mark = c->gvn_undo_mark[b];
                while (undo_top > mark) {
                    undo_top--;
                    int s = c->gvn_undo_slot[undo_top];
                    c->gvn_val[s] = -1;
                }
                sp--;
            }
        }
    }

    for (int i = 0; i < next_ssa; i++) {
        int64_t tag = ((int64_t)c->canon_vn[i] << 1) | (int64_t)c->vn_is_const[i];
        c->ssa_gvn_fnv64 = fnv64_step(c->ssa_gvn_fnv64, tag);
    }
}

static inline void extend_iv(BenchCtx *c, int vn, int pos) {
    if (vn < 0) return;
    if (c->iv_start[vn] == -1 || pos < c->iv_start[vn]) c->iv_start[vn] = pos;
    if (pos > c->iv_end[vn]) c->iv_end[vn] = pos;
}

static void run_linear_scan_regalloc(BenchCtx *c, int n_reach, int next_ssa) {
    for (int i = 0; i < next_ssa; i++) {
        c->iv_start[i] = -1;
        c->iv_end[i] = -1;
        c->vn_reg[i] = -1;
        c->vn_spill[i] = -1;
    }
    for (int v = 0; v < N_VARS; v++) {
        c->iv_start[v] = 0;
        c->iv_end[v] = 0;
    }

    /* 1. Linearize RPO blocks & build live intervals */
    int pos = 1;
    for (int ri = 0; ri < n_reach; ri++) {
        int b = c->rpo[ri];
        c->blk_start_pos[b] = pos;
        int ps = c->phi_blk_off[b];
        int pe = c->phi_blk_off[b + 1];
        for (int pi = ps; pi < pe; pi++) {
            int d = c->phi_def_ssa[pi];
            if (d >= 0) {
                extend_iv(c, c->canon_vn[d], pos);
            }
            if (c->phi_arg0[pi] >= 0) {
                extend_iv(c, c->canon_vn[c->phi_arg0[pi]], pos);
            }
            if (c->phi_arg1[pi] >= 0) {
                extend_iv(c, c->canon_vn[c->phi_arg1[pi]], pos);
            }
            pos++;
        }
        int base = b * INSTS_PER_BLK;
        for (int k = 0; k < INSTS_PER_BLK; k++) {
            int idx = base + k;
            int ls = c->inst_lhs_ssa[idx];
            int rs = c->inst_rhs_ssa[idx];
            int ds = c->inst_def_ssa[idx];
            if (ls >= 0) extend_iv(c, c->canon_vn[ls], pos);
            if (rs >= 0) extend_iv(c, c->canon_vn[rs], pos);
            if (ds >= 0) extend_iv(c, c->canon_vn[ds], pos);
            pos++;
        }
        c->blk_end_pos[b] = pos - 1;
    }

    /* Extend intervals across back-edges (loop-carried liveness) */
    for (int ri = 0; ri < n_reach; ri++) {
        int b = c->rpo[ri];
        int bend = c->blk_end_pos[b];
        for (int edge = 0; edge < 2; edge++) {
            int s = (edge == 0) ? c->succ0[b] : c->succ1[b];
            if (s >= 0 && c->rpo_num[s] <= ri) {
                int hstart = c->blk_start_pos[s];
                for (int vn = 0; vn < next_ssa; vn++) {
                    if (c->iv_start[vn] >= 0 && c->iv_start[vn] <= hstart && c->iv_end[vn] >= hstart) {
                        if (bend > c->iv_end[vn]) c->iv_end[vn] = bend;
                    }
                }
            }
        }
    }

    /* 2. Counting-sort intervals by iv_start (deterministic tie-break by vn) */
    int max_pos = pos + 1;
    for (int p = 0; p <= max_pos; p++) {
        c->sort_cnt[p] = 0;
    }
    int n_iv = 0;
    for (int vn = 0; vn < next_ssa; vn++) {
        if (c->iv_start[vn] >= 0 && c->iv_end[vn] > c->iv_start[vn]) {
            c->sort_cnt[c->iv_start[vn]]++;
            n_iv++;
        }
    }
    int acc = 0;
    for (int p = 0; p <= max_pos; p++) {
        c->sort_off[p] = acc;
        acc += c->sort_cnt[p];
    }
    for (int vn = 0; vn < next_ssa; vn++) {
        if (c->iv_start[vn] >= 0 && c->iv_end[vn] > c->iv_start[vn]) {
            int st = c->iv_start[vn];
            c->sorted_vn[c->sort_off[st]++] = vn;
        }
    }

    /* 3. Poletto-Sarkar Linear-Scan Allocation (K = NUM_REGS) */
    int active_len = 0;
    int free_mask = (1 << NUM_REGS) - 1;
    int next_spill = 0;
    int reg_ok = 0;
    int spills = 0;

    for (int i = 0; i < n_iv; i++) {
        int vn = c->sorted_vn[i];
        int st = c->iv_start[vn];
        int en = c->iv_end[vn];

        /* Expire old intervals */
        int keep = 0;
        for (int a = 0; a < active_len; a++) {
            if (c->active_end[a] < st) {
                free_mask |= (1 << c->active_reg[a]);
            } else {
                c->active_vn[keep] = c->active_vn[a];
                c->active_end[keep] = c->active_end[a];
                c->active_reg[keep] = c->active_reg[a];
                keep++;
            }
        }
        active_len = keep;

        if (active_len == NUM_REGS) {
            /* Spill at interval */
            int last_idx = active_len - 1;
            int last_vn = c->active_vn[last_idx];
            int last_end = c->active_end[last_idx];
            int last_reg = c->active_reg[last_idx];
            if (last_end > en) {
                c->vn_reg[vn] = last_reg;
                c->vn_reg[last_vn] = -1;
                c->vn_spill[last_vn] = next_spill++;
                spills++;
                int ins = last_idx;
                while (ins > 0 && c->active_end[ins - 1] > en) {
                    c->active_vn[ins] = c->active_vn[ins - 1];
                    c->active_end[ins] = c->active_end[ins - 1];
                    c->active_reg[ins] = c->active_reg[ins - 1];
                    ins--;
                }
                c->active_vn[ins] = vn;
                c->active_end[ins] = en;
                c->active_reg[ins] = last_reg;
            } else {
                c->vn_spill[vn] = next_spill++;
                spills++;
            }
        } else {
            /* Pick lowest free register */
            int r = 0;
            while (r < NUM_REGS && ((free_mask & (1 << r)) == 0)) {
                r++;
            }
            free_mask &= ~(1 << r);
            c->vn_reg[vn] = r;
            reg_ok++;
            int ins = active_len;
            while (ins > 0 && c->active_end[ins - 1] > en) {
                c->active_vn[ins] = c->active_vn[ins - 1];
                c->active_end[ins] = c->active_end[ins - 1];
                c->active_reg[ins] = c->active_reg[ins - 1];
                ins--;
            }
            c->active_vn[ins] = vn;
            c->active_end[ins] = en;
            c->active_reg[ins] = r;
            active_len++;
        }
    }

    c->total_intervals += n_iv;
    c->total_reg_assigned += reg_ok;
    c->total_spills += spills;
    if (next_spill > c->max_spill_slots) {
        c->max_spill_slots = next_spill;
    }

    for (int i = 0; i < n_iv; i++) {
        int vn = c->sorted_vn[i];
        int64_t tag = ((int64_t)(c->vn_reg[vn] + 2) << 16) ^ ((int64_t)(c->vn_spill[vn] + 2) << 4) ^ (int64_t)(vn & 15);
        c->ra_fnv64 = fnv64_step(c->ra_fnv64, tag);
    }
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        long v = strtol(argv[1], NULL, 10);
        if (v > 0 && v <= 1000000) scale = (int)v;
    }
    int n_funcs = BASE_FUNCS * scale;

    BenchCtx *c = (BenchCtx *)calloc(1, sizeof(BenchCtx));
    if (!c) return 1;
    c->dom_fnv64 = FNV_OFFSET_BASIS;
    c->ssa_gvn_fnv64 = FNV_OFFSET_BASIS;
    c->ra_fnv64 = FNV_OFFSET_BASIS;

    uint32_t rng = 0x9E3779B9U;
    for (int f = 0; f < n_funcs; f++) {
        generate_cfg_and_ir(c, &rng);
        int n_reach = compute_dom_and_df(c);
        int next_ssa = build_ssa_and_rename(c, n_reach);
        run_scoped_gvn(c, next_ssa);
        run_linear_scan_regalloc(c, n_reach, next_ssa);
    }

    printf("ssa_cfg_dom_gvn_regalloc scale=%d funcs=%d blocks=%d vars=%d regs=%d\n",
           scale, n_funcs, N_BLOCKS, N_VARS, NUM_REGS);
    printf("cfg_dom total_blocks=%lld total_edges=%lld dom_iters=%lld df_entries=%lld\n",
           (long long)c->total_blocks, (long long)c->total_edges,
           (long long)c->total_dom_iters, (long long)c->total_df_entries);
    printf("ssa_gvn phis=%lld ssa_vals=%lld gvn_cse=%lld gvn_fold=%lld gvn_phi_elim=%lld\n",
           (long long)c->total_phis, (long long)c->total_ssa_vals,
           (long long)c->total_gvn_cse, (long long)c->total_gvn_fold,
           (long long)c->total_gvn_phi_elim);
    printf("regalloc intervals=%lld reg_assigned=%lld spills=%lld max_spill_slots=%lld\n",
           (long long)c->total_intervals, (long long)c->total_reg_assigned,
           (long long)c->total_spills, (long long)c->max_spill_slots);
    printf("result dom_fnv64=%016llx ssa_gvn_fnv64=%016llx ra_fnv64=%016llx\n",
           (unsigned long long)c->dom_fnv64,
           (unsigned long long)c->ssa_gvn_fnv64,
           (unsigned long long)c->ra_fnv64);

    free(c);
    return 0;
}
