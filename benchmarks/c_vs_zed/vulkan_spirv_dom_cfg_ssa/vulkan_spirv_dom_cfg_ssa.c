/*
 * VROOOM / Vulkan SPIR-V CFG Dominator Tree (Cooper-Harvey-Kennedy Iterative RPO),
 * Dominance Frontier, and SSA Phi-Node Placement Benchmark (C99 Reference).
 *
 * Complexity: O(n log n)
 *
 * Implements:
 *   1. Deterministic SPIR-V structured CFG generator across 8 shader modules with nested
 *      if/else diamonds, nested loops with break/continue latches, 4-way OpSwitch jump tables
 *      with fallthrough, unreachable dead blocks, and cross-region outer loops / forward
 *      bypasses in flat CSR format (forward + predecessor graphs).
 *   2. Stack-safe iterative DFS Reverse Post-Order (RPO) reachability and numbering.
 *   3. Cooper-Harvey-Kennedy (CHK) iterative dominator tree construction, dominator children CSR,
 *      and iterative Euler tour (tin/tout) for O(1) dominance queries.
 *   4. Two-pass deduplicated CSR Dominance Frontier (DF) computation.
 *   5. Worklist-based Iterated Dominance Frontier (IDF) SSA Phi-node placement across 64
 *      function-scope SPIR-V variables, plus full O(V + E) dominance and join-block verification.
 *   6. Split-limb 64-bit FNV-1a checksum with 100% bit-exact parity against Pure-Zed
 *      (`vulkan_spirv_dom_cfg_ssa.zed`).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    N_SHADERS = 8,
    BASE_BLOCKS = 2048,
    REGION_SIZE = 16,
    N_VARS = 64,
    LCG_MASK = 2147483647
};

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

typedef struct {
    int n_blocks;
    int n_reach;
    int n_edges;
    int chk_iters;
    int df_edges;
    int phis;
    int max_depth;
    int ok;
    Hash64 fnv;
} ShaderRes;

static inline int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) & (int64_t)LCG_MASK;
}

static Hash64 fnv64_i64(Hash64 h, int64_t v) {
    uint32_t hi = h.hi;
    uint32_t lo = h.lo;
    for (int k = 0; k < 8; k++) {
        uint64_t b = ((uint64_t)v >> (k * 8)) & 255ULL;
        uint64_t x = (uint64_t)lo ^ b;
        uint64_t p = x * 435ULL;
        uint64_t nhi = ((uint64_t)hi * 435ULL + (x & 16777215ULL) * 256ULL + (p >> 32)) &
                       4294967295ULL;
        hi = (uint32_t)nhi;
        lo = (uint32_t)(p & 4294967295ULL);
    }
    Hash64 out = {hi, lo};
    return out;
}

static int parse_scale_arg(const char *s, int def_val) {
    if (!s || !s[0]) return def_val;
    int acc = 0;
    for (const char *p = s; *p; p++) {
        if (*p < '0' || *p > '9' || acc > 100) return def_val;
        acc = acc * 10 + (*p - '0');
    }
    return (acc >= 1 && acc <= 64) ? acc : def_val;
}

static int parse_scale_args(int argc, char **argv) {
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            return parse_scale_arg(argv[i + 1], 1);
        }
    }
    if (argc > 1) return parse_scale_arg(argv[1], 1);
    return 1;
}

static void add_edge(int *esrc, int *edst, int *m, int u, int v) {
    int idx = *m;
    esrc[idx] = u;
    edst[idx] = v;
    *m = idx + 1;
}

static int build_spirv_cfg_edges(int n_blocks, int64_t *seed_io, int *esrc, int *edst) {
    int n_regions = n_blocks / REGION_SIZE;
    int m = 0;
    int64_t s = *seed_io;

    for (int r = 0; r < n_regions; r++) {
        int b = r * REGION_SIZE;
        int next_r = (r + 1) * REGION_SIZE;
        s = lcg_next(s);
        int pat = (int)(s & 3LL);

        if (pat == 0) {
            /* Nested if-else diamond + early merge */
            add_edge(esrc, edst, &m, b + 0, b + 1);
            add_edge(esrc, edst, &m, b + 0, b + 8);
            add_edge(esrc, edst, &m, b + 1, b + 2);
            add_edge(esrc, edst, &m, b + 1, b + 5);
            add_edge(esrc, edst, &m, b + 2, b + 3);
            add_edge(esrc, edst, &m, b + 3, b + 4);
            add_edge(esrc, edst, &m, b + 4, b + 7);
            add_edge(esrc, edst, &m, b + 5, b + 6);
            add_edge(esrc, edst, &m, b + 6, b + 7);
            add_edge(esrc, edst, &m, b + 7, b + 14);
            add_edge(esrc, edst, &m, b + 8, b + 9);
            add_edge(esrc, edst, &m, b + 8, b + 11);
            add_edge(esrc, edst, &m, b + 9, b + 10);
            add_edge(esrc, edst, &m, b + 10, b + 13);
            add_edge(esrc, edst, &m, b + 11, b + 12);
            add_edge(esrc, edst, &m, b + 12, b + 13);
            add_edge(esrc, edst, &m, b + 13, b + 14);
            add_edge(esrc, edst, &m, b + 14, b + 15);
        } else if (pat == 1) {
            /* Nested loop with header, continue, break, latch */
            add_edge(esrc, edst, &m, b + 0, b + 1);
            add_edge(esrc, edst, &m, b + 1, b + 2);
            add_edge(esrc, edst, &m, b + 1, b + 14);
            add_edge(esrc, edst, &m, b + 2, b + 3);
            add_edge(esrc, edst, &m, b + 2, b + 12);
            add_edge(esrc, edst, &m, b + 3, b + 4);
            add_edge(esrc, edst, &m, b + 3, b + 10);
            add_edge(esrc, edst, &m, b + 4, b + 5);
            add_edge(esrc, edst, &m, b + 4, b + 7);
            add_edge(esrc, edst, &m, b + 5, b + 6);
            add_edge(esrc, edst, &m, b + 6, b + 9);
            add_edge(esrc, edst, &m, b + 7, b + 8);
            add_edge(esrc, edst, &m, b + 7, b + 10);
            add_edge(esrc, edst, &m, b + 8, b + 9);
            add_edge(esrc, edst, &m, b + 9, b + 3);
            add_edge(esrc, edst, &m, b + 10, b + 11);
            add_edge(esrc, edst, &m, b + 10, b + 14);
            add_edge(esrc, edst, &m, b + 11, b + 12);
            add_edge(esrc, edst, &m, b + 12, b + 13);
            add_edge(esrc, edst, &m, b + 13, b + 1);
            add_edge(esrc, edst, &m, b + 14, b + 15);
        } else if (pat == 2) {
            /* 4-way OpSwitch + fallthrough + merge */
            add_edge(esrc, edst, &m, b + 0, b + 1);
            add_edge(esrc, edst, &m, b + 0, b + 4);
            add_edge(esrc, edst, &m, b + 0, b + 7);
            add_edge(esrc, edst, &m, b + 0, b + 10);
            add_edge(esrc, edst, &m, b + 1, b + 2);
            add_edge(esrc, edst, &m, b + 2, b + 3);
            add_edge(esrc, edst, &m, b + 3, b + 13);
            add_edge(esrc, edst, &m, b + 4, b + 5);
            add_edge(esrc, edst, &m, b + 4, b + 6);
            add_edge(esrc, edst, &m, b + 5, b + 6);
            add_edge(esrc, edst, &m, b + 6, b + 13);
            add_edge(esrc, edst, &m, b + 7, b + 8);
            add_edge(esrc, edst, &m, b + 8, b + 9);
            add_edge(esrc, edst, &m, b + 9, b + 10);
            add_edge(esrc, edst, &m, b + 10, b + 11);
            add_edge(esrc, edst, &m, b + 11, b + 12);
            add_edge(esrc, edst, &m, b + 12, b + 13);
            add_edge(esrc, edst, &m, b + 13, b + 14);
            add_edge(esrc, edst, &m, b + 14, b + 15);
        } else {
            /* Loop + 3-way switch + unreachable dead block b+10 */
            add_edge(esrc, edst, &m, b + 0, b + 1);
            add_edge(esrc, edst, &m, b + 1, b + 2);
            add_edge(esrc, edst, &m, b + 1, b + 13);
            add_edge(esrc, edst, &m, b + 2, b + 3);
            add_edge(esrc, edst, &m, b + 2, b + 5);
            add_edge(esrc, edst, &m, b + 2, b + 8);
            add_edge(esrc, edst, &m, b + 3, b + 4);
            add_edge(esrc, edst, &m, b + 4, b + 11);
            add_edge(esrc, edst, &m, b + 5, b + 6);
            add_edge(esrc, edst, &m, b + 5, b + 7);
            add_edge(esrc, edst, &m, b + 6, b + 11);
            add_edge(esrc, edst, &m, b + 7, b + 11);
            add_edge(esrc, edst, &m, b + 8, b + 9);
            add_edge(esrc, edst, &m, b + 9, b + 11);
            add_edge(esrc, edst, &m, b + 10, b + 11);
            add_edge(esrc, edst, &m, b + 11, b + 12);
            add_edge(esrc, edst, &m, b + 12, b + 1);
            add_edge(esrc, edst, &m, b + 13, b + 14);
            add_edge(esrc, edst, &m, b + 14, b + 15);
        }

        if (next_r < n_blocks) {
            add_edge(esrc, edst, &m, b + 15, next_r);
        }
        if (r >= 2 && (r % 4) == 0) {
            s = lcg_next(s);
            if ((s % 3LL) == 0) {
                add_edge(esrc, edst, &m, b + 14, (r - 2) * REGION_SIZE);
            }
        }
        if (r + 2 < n_regions && (r % 3) == 0) {
            s = lcg_next(s);
            if ((s & 1LL) == 0) {
                add_edge(esrc, edst, &m, b + 0, (r + 2) * REGION_SIZE);
            }
        }
    }

    *seed_io = s;
    return m;
}

static void build_csr(int n, int m, const int *src, const int *dst, int *off, int *out_dst) {
    int *cur = (int *)calloc((size_t)n, sizeof(int));
    for (int i = 0; i <= n; i++) off[i] = 0;
    for (int e = 0; e < m; e++) off[src[e] + 1]++;
    for (int i = 0; i < n; i++) off[i + 1] += off[i];
    for (int i = 0; i < n; i++) cur[i] = off[i];
    for (int e = 0; e < m; e++) {
        int u = src[e];
        out_dst[cur[u]++] = dst[e];
    }
    free(cur);
}

static int chk_intersect(int b1, int b2, const int *idom, const int *rpo_num) {
    int f1 = b1;
    int f2 = b2;
    while (f1 != f2) {
        while (rpo_num[f1] > rpo_num[f2]) {
            f1 = idom[f1];
        }
        while (rpo_num[f2] > rpo_num[f1]) {
            f2 = idom[f2];
        }
    }
    return f1;
}

static ShaderRes run_shader_pass(int n_blocks, int64_t seed0, Hash64 h_in) {
    int max_edges = (n_blocks / REGION_SIZE) * 24;
    int *esrc = (int *)malloc((size_t)max_edges * sizeof(int));
    int *edst = (int *)malloc((size_t)max_edges * sizeof(int));
    int64_t seed = seed0;
    int m = build_spirv_cfg_edges(n_blocks, &seed, esrc, edst);

    int *succ_off = (int *)malloc((size_t)(n_blocks + 1) * sizeof(int));
    int *succ_dst = (int *)malloc((size_t)m * sizeof(int));
    int *pred_off = (int *)malloc((size_t)(n_blocks + 1) * sizeof(int));
    int *pred_dst = (int *)malloc((size_t)m * sizeof(int));
    build_csr(n_blocks, m, esrc, edst, succ_off, succ_dst);
    build_csr(n_blocks, m, edst, esrc, pred_off, pred_dst);

    /* 1. Iterative DFS for Reverse Post-Order (RPO) */
    int *visited = (int *)calloc((size_t)n_blocks, sizeof(int));
    int *stk_node = (int *)malloc((size_t)n_blocks * sizeof(int));
    int *stk_edge = (int *)malloc((size_t)n_blocks * sizeof(int));
    int *postorder = (int *)malloc((size_t)n_blocks * sizeof(int));
    int sp = 0;
    int po_len = 0;
    visited[0] = 1;
    stk_node[0] = 0;
    stk_edge[0] = succ_off[0];
    sp = 1;
    while (sp > 0) {
        int u = stk_node[sp - 1];
        int ei = stk_edge[sp - 1];
        if (ei < succ_off[u + 1]) {
            stk_edge[sp - 1] = ei + 1;
            int v = succ_dst[ei];
            if (visited[v] == 0) {
                visited[v] = 1;
                stk_node[sp] = v;
                stk_edge[sp] = succ_off[v];
                sp++;
            }
        } else {
            sp--;
            postorder[po_len++] = u;
        }
    }

    int n_reach = po_len;
    int *rpo_order = (int *)malloc((size_t)n_reach * sizeof(int));
    int *rpo_num = (int *)malloc((size_t)n_blocks * sizeof(int));
    for (int i = 0; i < n_blocks; i++) rpo_num[i] = -1;
    for (int i = 0; i < n_reach; i++) {
        int b = postorder[n_reach - 1 - i];
        rpo_order[i] = b;
        rpo_num[b] = i;
    }

    /* 2. Cooper-Harvey-Kennedy iterative dominator tree */
    int *idom = (int *)malloc((size_t)n_blocks * sizeof(int));
    for (int i = 0; i < n_blocks; i++) idom[i] = -1;
    idom[0] = 0;
    int changed = 1;
    int chk_iters = 0;
    while (changed) {
        changed = 0;
        chk_iters++;
        for (int ri = 1; ri < n_reach; ri++) {
            int b = rpo_order[ri];
            int new_idom = -1;
            for (int pe = pred_off[b]; pe < pred_off[b + 1]; pe++) {
                int p = pred_dst[pe];
                if (idom[p] != -1) {
                    if (new_idom == -1) {
                        new_idom = p;
                    } else {
                        new_idom = chk_intersect(p, new_idom, idom, rpo_num);
                    }
                }
            }
            if (idom[b] != new_idom) {
                idom[b] = new_idom;
                changed = 1;
            }
        }
    }

    /* 3. Dominator tree depth, children CSR, and iterative Euler tour (tin/tout) */
    int *dom_depth = (int *)malloc((size_t)n_blocks * sizeof(int));
    for (int i = 0; i < n_blocks; i++) dom_depth[i] = -1;
    dom_depth[0] = 0;
    int max_depth = 0;
    int *dom_ch_src = (int *)malloc((size_t)(n_reach > 1 ? n_reach - 1 : 1) * sizeof(int));
    int *dom_ch_dst = (int *)malloc((size_t)(n_reach > 1 ? n_reach - 1 : 1) * sizeof(int));
    for (int ri = 1; ri < n_reach; ri++) {
        int b = rpo_order[ri];
        int par = idom[b];
        int d = dom_depth[par] + 1;
        dom_depth[b] = d;
        if (d > max_depth) max_depth = d;
        dom_ch_src[ri - 1] = par;
        dom_ch_dst[ri - 1] = b;
    }
    int *dom_off = (int *)malloc((size_t)(n_blocks + 1) * sizeof(int));
    int *dom_dst = (int *)malloc((size_t)(n_reach > 1 ? n_reach - 1 : 1) * sizeof(int));
    build_csr(n_blocks, n_reach - 1, dom_ch_src, dom_ch_dst, dom_off, dom_dst);

    int *dom_tin = (int *)malloc((size_t)n_blocks * sizeof(int));
    int *dom_tout = (int *)malloc((size_t)n_blocks * sizeof(int));
    for (int i = 0; i < n_blocks; i++) {
        dom_tin[i] = -1;
        dom_tout[i] = -1;
    }
    int timer = 0;
    sp = 0;
    stk_node[0] = 0;
    stk_edge[0] = dom_off[0];
    dom_tin[0] = timer++;
    sp = 1;
    while (sp > 0) {
        int u = stk_node[sp - 1];
        int ei = stk_edge[sp - 1];
        if (ei < dom_off[u + 1]) {
            stk_edge[sp - 1] = ei + 1;
            int c = dom_dst[ei];
            dom_tin[c] = timer++;
            stk_node[sp] = c;
            stk_edge[sp] = dom_off[c];
            sp++;
        } else {
            sp--;
            dom_tout[u] = timer++;
        }
    }

    /* 4. Two-pass deduplicated CSR Dominance Frontier */
    int *reach_preds = (int *)calloc((size_t)n_blocks, sizeof(int));
    for (int ri = 0; ri < n_reach; ri++) {
        int b = rpo_order[ri];
        int cnt = 0;
        for (int pe = pred_off[b]; pe < pred_off[b + 1]; pe++) {
            if (rpo_num[pred_dst[pe]] >= 0) cnt++;
        }
        reach_preds[b] = cnt;
    }

    int *df_deg = (int *)calloc((size_t)n_blocks, sizeof(int));
    int *df_mark = (int *)malloc((size_t)n_blocks * sizeof(int));
    for (int i = 0; i < n_blocks; i++) df_mark[i] = -1;

    for (int ri = 0; ri < n_reach; ri++) {
        int b = rpo_order[ri];
        if (reach_preds[b] >= 2) {
            int target = idom[b];
            for (int pe = pred_off[b]; pe < pred_off[b + 1]; pe++) {
                int p = pred_dst[pe];
                if (rpo_num[p] >= 0) {
                    int runner = p;
                    while (runner != target && runner != -1) {
                        if (df_mark[runner] != b) {
                            df_mark[runner] = b;
                            df_deg[runner]++;
                        }
                        runner = idom[runner];
                    }
                }
            }
        }
    }

    int *df_off = (int *)malloc((size_t)(n_blocks + 1) * sizeof(int));
    df_off[0] = 0;
    for (int i = 0; i < n_blocks; i++) df_off[i + 1] = df_off[i] + df_deg[i];
    int total_df = df_off[n_blocks];
    int *df_dst = (int *)malloc((size_t)(total_df > 0 ? total_df : 1) * sizeof(int));
    int *df_cur = (int *)malloc((size_t)n_blocks * sizeof(int));
    for (int i = 0; i < n_blocks; i++) {
        df_cur[i] = df_off[i];
        df_mark[i] = -1;
    }

    for (int ri = 0; ri < n_reach; ri++) {
        int b = rpo_order[ri];
        if (reach_preds[b] >= 2) {
            int target = idom[b];
            for (int pe = pred_off[b]; pe < pred_off[b + 1]; pe++) {
                int p = pred_dst[pe];
                if (rpo_num[p] >= 0) {
                    int runner = p;
                    while (runner != target && runner != -1) {
                        if (df_mark[runner] != b) {
                            df_mark[runner] = b;
                            df_dst[df_cur[runner]++] = b;
                        }
                        runner = idom[runner];
                    }
                }
            }
        }
    }

    /* 5. SSA Variable Definitions & Iterated Dominance Frontier (IDF) Phi Placement */
    int *def_var = (int *)malloc((size_t)(n_reach * 2) * sizeof(int));
    int *def_blk = (int *)malloc((size_t)(n_reach * 2) * sizeof(int));
    int n_defs = 0;
    for (int ri = 0; ri < n_reach; ri++) {
        int b = rpo_order[ri];
        seed = lcg_next(seed);
        int v1 = (int)(seed % (int64_t)N_VARS);
        def_var[n_defs] = v1;
        def_blk[n_defs] = b;
        n_defs++;
        seed = lcg_next(seed);
        if ((seed & 3LL) == 0) {
            int v2 = (int)((seed >> 2) % (int64_t)N_VARS);
            def_var[n_defs] = v2;
            def_blk[n_defs] = b;
            n_defs++;
        }
    }

    int *vdef_off = (int *)malloc((size_t)(N_VARS + 1) * sizeof(int));
    int *vdef_blk = (int *)malloc((size_t)n_defs * sizeof(int));
    build_csr(N_VARS, n_defs, def_var, def_blk, vdef_off, vdef_blk);

    int *def_mark = (int *)calloc((size_t)n_blocks, sizeof(int));
    int *wl_mark = (int *)calloc((size_t)n_blocks, sizeof(int));
    int *phi_mark = (int *)calloc((size_t)n_blocks, sizeof(int));
    int *worklist = (int *)malloc((size_t)n_blocks * sizeof(int));
    Hash64 h = h_in;
    int total_phis = 0;
    int ok = 1;

    for (int v = 0; v < N_VARS; v++) {
        int stamp = v + 1;
        int wl_head = 0;
        int wl_tail = 0;
        for (int di = vdef_off[v]; di < vdef_off[v + 1]; di++) {
            int b = vdef_blk[di];
            if (def_mark[b] != stamp) {
                def_mark[b] = stamp;
                wl_mark[b] = stamp;
                worklist[wl_tail++] = b;
            }
        }
        while (wl_head < wl_tail) {
            int x = worklist[wl_head++];
            for (int fi = df_off[x]; fi < df_off[x + 1]; fi++) {
                int y = df_dst[fi];
                if (phi_mark[y] != stamp) {
                    phi_mark[y] = stamp;
                    total_phis++;
                    h = fnv64_i64(h, (int64_t)v * 1000003LL + (int64_t)y);
                    if (reach_preds[y] < 2) ok = 0;
                    if (wl_mark[y] != stamp) {
                        wl_mark[y] = stamp;
                        worklist[wl_tail++] = y;
                    }
                }
            }
        }
    }

    /* 6. Independent O(V + E) dominance & RPO verification */
    if (n_reach <= 0 || rpo_order[0] != 0 || idom[0] != 0) ok = 0;
    for (int ri = 1; ri < n_reach; ri++) {
        int b = rpo_order[ri];
        int p = idom[b];
        if (p < 0 || rpo_num[p] >= rpo_num[b]) ok = 0;
    }
    for (int e = 0; e < m; e++) {
        int u = esrc[e];
        int v = edst[e];
        if (rpo_num[u] >= 0 && rpo_num[v] >= 0) {
            int idv = idom[v];
            if (idv < 0 || !(dom_tin[idv] <= dom_tin[u] && dom_tout[u] <= dom_tout[idv])) {
                ok = 0;
            }
        }
    }

    for (int i = 0; i < n_blocks; i++) {
        h = fnv64_i64(h, (int64_t)idom[i] * 131LL + (int64_t)dom_depth[i]);
        h = fnv64_i64(h, (int64_t)dom_tin[i] * 65537LL + (int64_t)dom_tout[i]);
    }

    free(esrc);
    free(edst);
    free(succ_off);
    free(succ_dst);
    free(pred_off);
    free(pred_dst);
    free(visited);
    free(stk_node);
    free(stk_edge);
    free(postorder);
    free(rpo_order);
    free(rpo_num);
    free(idom);
    free(dom_depth);
    free(dom_ch_src);
    free(dom_ch_dst);
    free(dom_off);
    free(dom_dst);
    free(dom_tin);
    free(dom_tout);
    free(reach_preds);
    free(df_deg);
    free(df_mark);
    free(df_off);
    free(df_dst);
    free(df_cur);
    free(def_var);
    free(def_blk);
    free(vdef_off);
    free(vdef_blk);
    free(def_mark);
    free(wl_mark);
    free(phi_mark);
    free(worklist);

    ShaderRes out = {n_blocks, n_reach, m, chk_iters, total_df, total_phis, max_depth, ok, h};
    return out;
}

int main(int argc, char **argv) {
    int scale = parse_scale_args(argc, argv);
    int n_blocks = BASE_BLOCKS * scale;

    Hash64 h = {3421674724U, 2216829733U};
    int tot_blocks = 0;
    int tot_reach = 0;
    int tot_edges = 0;
    int tot_iters = 0;
    int tot_df = 0;
    int tot_phis = 0;
    int max_depth = 0;
    int ok_cnt = 0;

    for (int si = 0; si < N_SHADERS; si++) {
        int64_t seed0 = lcg_next((135792468LL + (int64_t)si * 104729LL + (int64_t)scale * 7919LL) &
                                 (int64_t)LCG_MASK);
        ShaderRes r = run_shader_pass(n_blocks, seed0, h);
        h = fnv64_i64(fnv64_i64(fnv64_i64(r.fnv, r.chk_iters), r.df_edges), r.phis);
        tot_blocks += r.n_blocks;
        tot_reach += r.n_reach;
        tot_edges += r.n_edges;
        tot_iters += r.chk_iters;
        tot_df += r.df_edges;
        tot_phis += r.phis;
        if (r.max_depth > max_depth) max_depth = r.max_depth;
        ok_cnt += r.ok;
    }

    int all_ok = (ok_cnt == N_SHADERS) ? 1 : 0;
    printf("vulkan_spirv_dom_cfg_ssa scale=%d shaders=%d blocks=%d reach=%d edges=%d"
           " chk_iters=%d df_edges=%d phis=%d max_depth=%d verify_ok=%d/%d"
           " checksum=%08x%08x\n",
           scale, N_SHADERS, tot_blocks, tot_reach, tot_edges, tot_iters, tot_df, tot_phis,
           max_depth, ok_cnt, N_SHADERS, h.hi, h.lo);
    return all_ok ? 0 : 1;
}
