/*
 * Chaitin-Briggs Graph-Coloring SSA Register Allocator Benchmark (C99 Reference).
 *
 * Implements a self-contained, deterministic iterated Chaitin-Briggs / George-Appel
 * graph-coloring register allocator over synthetic 200-block SSA control-flow graphs:
 *   1. Procedural 200-block CFG generator with 3 structured region archetypes (nested loops
 *      with inner diamonds, double diamonds with call-heavy loops, and 4-way fan-out
 *      switches with early-exit loops), SSA move/phi copies, ABI call clobbers (r0..r3),
 *      and high-pressure live ranges exceeding K = 12 physical registers.
 *   2. Iterative backward bitset dataflow liveness analysis (live_in / live_out).
 *   3. Interference graph & move-list construction with loop-depth weighted spill costs.
 *   4. Worklist Simplify, Briggs/George conservative Coalesce, Freeze, Potential Spill
 *      (exact integer cross-multiplied cost/degree heuristic), and LIFO Optimistic Select.
 *   5. Spill rewrite inserting short-lived reload/spill temporaries with iterated
 *      re-allocation rounds, followed by interference coloring verification and FNV-1a
 *      64-bit digesting.
 *
 * Emits 100% bit-identical deterministic stdout matching sys_ssa_regalloc_graph_color.zed.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    BASE_CFGS = 64,
    NUM_BLOCKS = 200,
    NUM_REGIONS = 18,
    REGION_BLKS = 11,
    K_REGS = 12,
    CALLER_SAVED = 4,
    MAX_VREGS = 256,
    WORDS = 8,
    MAX_INSNS = 2048,
    MAX_MOVES = 1024,
    MAX_ROUNDS = 4,

    OP_ALU = 0,
    OP_MOVE = 1,
    OP_CALL = 2,
    OP_LOAD = 3,
    OP_STORE = 4,
    OP_SPILL_LD = 5,
    OP_SPILL_ST = 6,

    NODE_PRECOLORED = 0,
    NODE_ACTIVE = 1,
    NODE_SIMPLIFIED = 2,
    NODE_COALESCED = 3,
    NODE_COLORED = 4,
    NODE_SPILLED = 5,

    MV_ACTIVE = 0,
    MV_COALESCED = 1,
    MV_CONSTRAINED = 2,
    MV_FROZEN = 3
};

static const uint64_t FNV_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV_PRIME = 1099511628211ULL;

static int64_t xorshift32(int64_t s) {
    uint32_t x = (uint32_t)(s & 0xFFFFFFFFLL);
    if (x == 0U) {
        x = 2463534242U;
    }
    x ^= (x << 13);
    x ^= (x >> 17);
    x ^= (x << 5);
    return (int64_t)x;
}

static uint64_t fnv64_u32(uint64_t h, int64_t v) {
    uint32_t u = (uint32_t)(v & 0xFFFFFFFFLL);
    for (int k = 0; k < 4; k++) {
        h ^= (uint64_t)((u >> (k * 8)) & 0xFFU);
        h *= FNV_PRIME;
    }
    return h;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        char c = s[i];
        if (c < '0' || c > '9') {
            return def_val;
        }
        acc = acc * 10 + (int64_t)(c - '0');
        if (acc > 1000000) {
            return def_val;
        }
    }
    return acc > 0 ? (int)acc : def_val;
}

typedef struct {
    int64_t succ0[NUM_BLOCKS];
    int64_t succ1[NUM_BLOCKS];
    int64_t depth[NUM_BLOCKS];
    int64_t bstart[NUM_BLOCKS];
    int64_t blen[NUM_BLOCKS];
    int64_t code[MAX_INSNS * 4];
    int64_t code2[MAX_INSNS * 4];
    int64_t bstart2[NUM_BLOCKS];
    int64_t blen2[NUM_BLOCKS];

    int64_t use_set[NUM_BLOCKS * WORDS];
    int64_t def_set[NUM_BLOCKS * WORDS];
    int64_t live_in[NUM_BLOCKS * WORDS];
    int64_t live_out[NUM_BLOCKS * WORDS];
    int64_t live_tmp[WORDS];

    int64_t adj[MAX_VREGS * WORDS];
    int64_t deg[MAX_VREGS];
    int64_t spill_cost[MAX_VREGS];
    int64_t move_cnt[MAX_VREGS];
    int64_t state[MAX_VREGS];
    int64_t alias[MAX_VREGS];
    int64_t color[MAX_VREGS];
    int64_t sel_stack[MAX_VREGS];

    int64_t mv_u[MAX_MOVES];
    int64_t mv_v[MAX_MOVES];
    int64_t mv_st[MAX_MOVES];

    int64_t n_vregs;
    int64_t n_insns;
    int64_t n_moves;
} RegAllocCtx;

static void emit_ins(RegAllocCtx *c, int64_t op, int64_t dst, int64_t s1, int64_t s2) {
    if (c->n_insns < MAX_INSNS) {
        int64_t off = c->n_insns * 4;
        c->code[off] = op;
        c->code[off + 1] = dst;
        c->code[off + 2] = s1;
        c->code[off + 3] = s2;
        c->n_insns++;
    }
}

static void gen_cfg(RegAllocCtx *c, int64_t cfg_idx) {
    int64_t rng = xorshift32(0x13579BDFLL ^ (cfg_idx * 2654435761LL + 97LL));

    /* Entry block 0 */
    c->succ0[0] = 1;
    c->succ1[0] = -1;
    c->depth[0] = 0;

    /* 18 regions of 11 blocks = blocks 1..198 */
    for (int64_t r = 0; r < NUM_REGIONS; r++) {
        int64_t b = 1 + r * REGION_BLKS;
        int64_t nxt = (r + 1 < NUM_REGIONS) ? (b + REGION_BLKS) : 199;
        int64_t arch = (cfg_idx + r) % 3;
        if (arch == 0) {
            /* Nested loop with inner diamond */
            c->succ0[b + 0] = b + 1;  c->succ1[b + 0] = b + 10; c->depth[b + 0] = 1;
            c->succ0[b + 1] = b + 2;  c->succ1[b + 1] = -1;     c->depth[b + 1] = 1;
            c->succ0[b + 2] = b + 3;  c->succ1[b + 2] = b + 8;  c->depth[b + 2] = 2;
            c->succ0[b + 3] = b + 4;  c->succ1[b + 3] = b + 5;  c->depth[b + 3] = 2;
            c->succ0[b + 4] = b + 6;  c->succ1[b + 4] = -1;     c->depth[b + 4] = 2;
            c->succ0[b + 5] = b + 6;  c->succ1[b + 5] = -1;     c->depth[b + 5] = 2;
            c->succ0[b + 6] = b + 7;  c->succ1[b + 6] = -1;     c->depth[b + 6] = 2;
            c->succ0[b + 7] = b + 2;  c->succ1[b + 7] = b + 8;  c->depth[b + 7] = 2;
            c->succ0[b + 8] = b + 9;  c->succ1[b + 8] = -1;     c->depth[b + 8] = 1;
            c->succ0[b + 9] = b + 0;  c->succ1[b + 9] = b + 10; c->depth[b + 9] = 1;
            c->succ0[b + 10] = nxt;   c->succ1[b + 10] = -1;    c->depth[b + 10] = 0;
        } else if (arch == 1) {
            /* Double diamond + call-heavy loop */
            c->succ0[b + 0] = b + 1;  c->succ1[b + 0] = b + 2;  c->depth[b + 0] = 0;
            c->succ0[b + 1] = b + 3;  c->succ1[b + 1] = -1;     c->depth[b + 1] = 0;
            c->succ0[b + 2] = b + 3;  c->succ1[b + 2] = -1;     c->depth[b + 2] = 0;
            c->succ0[b + 3] = b + 4;  c->succ1[b + 3] = b + 5;  c->depth[b + 3] = 0;
            c->succ0[b + 4] = b + 6;  c->succ1[b + 4] = -1;     c->depth[b + 4] = 0;
            c->succ0[b + 5] = b + 6;  c->succ1[b + 5] = -1;     c->depth[b + 5] = 0;
            c->succ0[b + 6] = b + 7;  c->succ1[b + 6] = -1;     c->depth[b + 6] = 0;
            c->succ0[b + 7] = b + 8;  c->succ1[b + 7] = b + 10; c->depth[b + 7] = 1;
            c->succ0[b + 8] = b + 9;  c->succ1[b + 8] = -1;     c->depth[b + 8] = 1;
            c->succ0[b + 9] = b + 7;  c->succ1[b + 9] = b + 10; c->depth[b + 9] = 1;
            c->succ0[b + 10] = nxt;   c->succ1[b + 10] = -1;    c->depth[b + 10] = 0;
        } else {
            /* 4-way switch fan-out + early-exit loop */
            c->succ0[b + 0] = b + 1;  c->succ1[b + 0] = b + 2;  c->depth[b + 0] = 0;
            c->succ0[b + 1] = b + 3;  c->succ1[b + 1] = b + 4;  c->depth[b + 1] = 0;
            c->succ0[b + 2] = b + 5;  c->succ1[b + 2] = b + 6;  c->depth[b + 2] = 0;
            c->succ0[b + 3] = b + 7;  c->succ1[b + 3] = -1;     c->depth[b + 3] = 0;
            c->succ0[b + 4] = b + 7;  c->succ1[b + 4] = -1;     c->depth[b + 4] = 0;
            c->succ0[b + 5] = b + 7;  c->succ1[b + 5] = -1;     c->depth[b + 5] = 0;
            c->succ0[b + 6] = b + 7;  c->succ1[b + 6] = -1;     c->depth[b + 6] = 0;
            c->succ0[b + 7] = b + 8;  c->succ1[b + 7] = b + 10; c->depth[b + 7] = 1;
            c->succ0[b + 8] = b + 9;  c->succ1[b + 8] = b + 10; c->depth[b + 8] = 1;
            c->succ0[b + 9] = b + 7;  c->succ1[b + 9] = b + 10; c->depth[b + 9] = 1;
            c->succ0[b + 10] = nxt;   c->succ1[b + 10] = -1;    c->depth[b + 10] = 0;
        }
    }

    /* Exit block 199 */
    c->succ0[199] = -1;
    c->succ1[199] = -1;
    c->depth[199] = 0;

    c->n_insns = 0;
    c->n_vregs = K_REGS;

    /* Block 0: copy incoming ABI args r0..r3 into v12..v15 and initialize 12 pinned vregs */
    c->bstart[0] = 0;
    for (int64_t i = 0; i < CALLER_SAVED; i++) {
        emit_ins(c, OP_MOVE, c->n_vregs, i, -1);
        c->n_vregs++;
    }
    for (int64_t i = 0; i < 12; i++) {
        int64_t base_v = K_REGS + (i % CALLER_SAVED);
        emit_ins(c, OP_LOAD, c->n_vregs, base_v, -1);
        c->n_vregs++;
    }
    c->blen[0] = c->n_insns - c->bstart[0];

    /* Blocks 1..198: emit 4-6 SSA instructions per block with realistic pressure & moves */
    for (int64_t blk = 1; blk < NUM_BLOCKS - 1; blk++) {
        c->bstart[blk] = c->n_insns;
        rng = xorshift32(rng);
        int64_t cnt = 4 + (rng % 3);
        for (int64_t j = 0; j < cnt; j++) {
            rng = xorshift32(rng);
            int64_t kind = rng % 10;
            int64_t pool_lo = c->n_vregs - 20;
            if (pool_lo < K_REGS) {
                pool_lo = K_REGS;
            }
            int64_t pool_sz = c->n_vregs - pool_lo;

            rng = xorshift32(rng);
            int64_t s1 = ((rng & 3) == 0)
                ? (K_REGS + ((rng >> 2) % 16))
                : (pool_lo + ((rng >> 2) % pool_sz));
            rng = xorshift32(rng);
            int64_t s2 = ((rng & 3) == 0)
                ? (K_REGS + ((rng >> 2) % 16))
                : (pool_lo + ((rng >> 2) % pool_sz));

            int64_t dst = -1;
            if (kind < 4) {
                /* OP_ALU: allocate fresh vreg up to 148, else reuse from sliding window */
                if (c->n_vregs < 148) {
                    dst = c->n_vregs;
                    c->n_vregs++;
                } else {
                    rng = xorshift32(rng);
                    dst = K_REGS + 16 + (rng % (c->n_vregs - K_REGS - 16));
                }
                emit_ins(c, OP_ALU, dst, s1, s2);
            } else if (kind < 7) {
                /* OP_MOVE: phi-lowering / copy coalescing candidate */
                if (c->n_vregs < 148 && (rng & 1) == 0) {
                    dst = c->n_vregs;
                    c->n_vregs++;
                } else {
                    rng = xorshift32(rng);
                    dst = K_REGS + (rng % (c->n_vregs - K_REGS));
                }
                if (dst == s1) {
                    s1 = K_REGS + ((dst - K_REGS + 1) % (c->n_vregs - K_REGS));
                }
                emit_ins(c, OP_MOVE, dst, s1, -1);
            } else if (kind == 7) {
                /* OP_CALL: clobbers r0..r3, creates ABI register pressure */
                if (c->n_vregs < 148) {
                    dst = c->n_vregs;
                    c->n_vregs++;
                } else {
                    rng = xorshift32(rng);
                    dst = K_REGS + 16 + (rng % (c->n_vregs - K_REGS - 16));
                }
                emit_ins(c, OP_CALL, dst, s1, s2);
            } else if (kind == 8) {
                /* OP_LOAD */
                if (c->n_vregs < 148) {
                    dst = c->n_vregs;
                    c->n_vregs++;
                } else {
                    rng = xorshift32(rng);
                    dst = K_REGS + 16 + (rng % (c->n_vregs - K_REGS - 16));
                }
                emit_ins(c, OP_LOAD, dst, s1, -1);
            } else {
                /* OP_STORE */
                emit_ins(c, OP_STORE, -1, s1, s2);
            }
        }
        c->blen[blk] = c->n_insns - c->bstart[blk];
    }

    /* Block 199: consume pinned vregs so they stay live across the CFG, then move to r0 */
    c->bstart[199] = c->n_insns;
    for (int64_t i = 0; i < 16; i += 2) {
        emit_ins(c, OP_STORE, -1, K_REGS + i, K_REGS + i + 1);
    }
    emit_ins(c, OP_MOVE, 0, c->n_vregs - 1, -1);
    c->blen[199] = c->n_insns - c->bstart[199];
}

static int64_t bs_has(const int64_t *arr, int64_t base, int64_t bit) {
    return (arr[base + (bit >> 5)] >> (bit & 31)) & 1;
}

static void bs_set(int64_t *arr, int64_t base, int64_t bit) {
    arr[base + (bit >> 5)] |= (1LL << (bit & 31));
}

static void bs_clr(int64_t *arr, int64_t base, int64_t bit) {
    arr[base + (bit >> 5)] &= (0xFFFFFFFFLL ^ (1LL << (bit & 31)));
}

static void compute_liveness(RegAllocCtx *c) {
    for (int64_t i = 0; i < NUM_BLOCKS * WORDS; i++) {
        c->use_set[i] = 0;
        c->def_set[i] = 0;
        c->live_in[i] = 0;
        c->live_out[i] = 0;
    }

    for (int64_t b = 0; b < NUM_BLOCKS; b++) {
        int64_t wb = b * WORDS;
        int64_t st = c->bstart[b];
        int64_t en = st + c->blen[b];
        for (int64_t i = st; i < en; i++) {
            int64_t off = i * 4;
            int64_t op = c->code[off];
            int64_t dst = c->code[off + 1];
            int64_t s1 = c->code[off + 2];
            int64_t s2 = c->code[off + 3];

            if (op != OP_SPILL_LD && s1 >= 0 && !bs_has(c->def_set, wb, s1)) {
                bs_set(c->use_set, wb, s1);
            }
            if (op != OP_SPILL_LD && op != OP_SPILL_ST && s2 >= 0 && !bs_has(c->def_set, wb, s2)) {
                bs_set(c->use_set, wb, s2);
            }
            if (dst >= 0) {
                bs_set(c->def_set, wb, dst);
            }
            if (op == OP_CALL) {
                c->def_set[wb] |= 15LL;
            }
        }
    }

    for (int64_t iter = 0; iter < 32; iter++) {
        int64_t changed = 0;
        for (int64_t b = NUM_BLOCKS - 1; b >= 0; b--) {
            int64_t wb = b * WORDS;
            int64_t s0 = c->succ0[b];
            int64_t s1 = c->succ1[b];
            for (int64_t w = 0; w < WORDS; w++) {
                int64_t lo = 0;
                if (s0 >= 0) {
                    lo |= c->live_in[s0 * WORDS + w];
                }
                if (s1 >= 0) {
                    lo |= c->live_in[s1 * WORDS + w];
                }
                c->live_out[wb + w] = lo;
                int64_t li = c->use_set[wb + w] | (lo & (0xFFFFFFFFLL ^ c->def_set[wb + w]));
                if (li != c->live_in[wb + w]) {
                    c->live_in[wb + w] = li;
                    changed = 1;
                }
            }
        }
        if (!changed) {
            break;
        }
    }
}

static int64_t add_edge(RegAllocCtx *c, int64_t u, int64_t v) {
    if (u == v || u < 0 || v < 0) {
        return 0;
    }
    if (bs_has(c->adj, u * WORDS, v)) {
        return 0;
    }
    bs_set(c->adj, u * WORDS, v);
    bs_set(c->adj, v * WORDS, u);
    if (u >= K_REGS) {
        c->deg[u]++;
    }
    if (v >= K_REGS) {
        c->deg[v]++;
    }
    return 1;
}

static int64_t add_edges_from_live(RegAllocCtx *c, int64_t d) {
    int64_t added = 0;
    for (int64_t w = 0; w < WORDS; w++) {
        int64_t bits = c->live_tmp[w];
        if (bits != 0) {
            int64_t base = w << 5;
            for (int64_t b = 0; b < 32; b++) {
                if ((bits >> b) & 1) {
                    added += add_edge(c, d, base + b);
                }
            }
        }
    }
    return added;
}

static int64_t build_interference(RegAllocCtx *c) {
    for (int64_t i = 0; i < MAX_VREGS * WORDS; i++) {
        c->adj[i] = 0;
    }
    for (int64_t i = 0; i < MAX_VREGS; i++) {
        c->deg[i] = 0;
        c->spill_cost[i] = 0;
        c->move_cnt[i] = 0;
    }
    c->n_moves = 0;

    int64_t edges = 0;
    for (int64_t b = 0; b < NUM_BLOCKS; b++) {
        int64_t wb = b * WORDS;
        int64_t wt = (c->depth[b] == 0) ? 1 : ((c->depth[b] == 1) ? 10 : 100);
        for (int64_t w = 0; w < WORDS; w++) {
            c->live_tmp[w] = c->live_out[wb + w];
        }
        int64_t st = c->bstart[b];
        int64_t en = st + c->blen[b];
        for (int64_t i = en - 1; i >= st; i--) {
            int64_t off = i * 4;
            int64_t op = c->code[off];
            int64_t dst = c->code[off + 1];
            int64_t s1 = c->code[off + 2];
            int64_t s2 = c->code[off + 3];

            if (dst >= K_REGS) {
                c->spill_cost[dst] += (op == OP_SPILL_LD) ? 1000000 : wt;
            }
            if (op != OP_SPILL_LD && s1 >= K_REGS) {
                c->spill_cost[s1] += (op == OP_SPILL_ST) ? 1000000 : wt;
            }
            if (op != OP_SPILL_LD && op != OP_SPILL_ST && s2 >= K_REGS) {
                c->spill_cost[s2] += wt;
            }

            if (op == OP_MOVE && dst >= 0 && s1 >= 0 && dst != s1) {
                bs_clr(c->live_tmp, 0, s1);
                if (c->n_moves < MAX_MOVES) {
                    int64_t m = c->n_moves;
                    c->mv_u[m] = dst;
                    c->mv_v[m] = s1;
                    c->mv_st[m] = MV_ACTIVE;
                    c->n_moves++;
                    if (dst >= K_REGS) {
                        c->move_cnt[dst]++;
                    }
                    if (s1 >= K_REGS) {
                        c->move_cnt[s1]++;
                    }
                }
            }

            if (dst >= 0) {
                edges += add_edges_from_live(c, dst);
                bs_clr(c->live_tmp, 0, dst);
            }

            if (op == OP_CALL) {
                for (int64_t r = 0; r < CALLER_SAVED; r++) {
                    edges += add_edges_from_live(c, r);
                }
                c->live_tmp[0] &= (0xFFFFFFFFLL ^ 15LL);
            }

            if (op != OP_SPILL_LD && s1 >= 0) {
                bs_set(c->live_tmp, 0, s1);
            }
            if (op != OP_SPILL_LD && op != OP_SPILL_ST && s2 >= 0) {
                bs_set(c->live_tmp, 0, s2);
            }
        }
    }

    /* Filter moves that already interfere */
    for (int64_t m = 0; m < c->n_moves; m++) {
        int64_t u = c->mv_u[m];
        int64_t v = c->mv_v[m];
        if (bs_has(c->adj, u * WORDS, v) || (u < K_REGS && v < K_REGS)) {
            c->mv_st[m] = MV_CONSTRAINED;
            if (u >= K_REGS) {
                c->move_cnt[u]--;
            }
            if (v >= K_REGS) {
                c->move_cnt[v]--;
            }
        }
    }
    return edges;
}

static int64_t get_alias(const int64_t *alias, int64_t u) {
    int64_t cur = u;
    for (int64_t step = 0; step < 32 && alias[cur] != cur; step++) {
        cur = alias[cur];
    }
    return cur;
}

static void dec_neighbors_deg(RegAllocCtx *c, int64_t u) {
    int64_t ub = u * WORDS;
    for (int64_t w = 0; w < WORDS; w++) {
        int64_t bits = c->adj[ub + w];
        if (bits != 0) {
            int64_t base = w << 5;
            for (int64_t b = 0; b < 32; b++) {
                if ((bits >> b) & 1) {
                    int64_t t = base + b;
                    if (t >= K_REGS && c->state[t] == NODE_ACTIVE && c->deg[t] > 0) {
                        c->deg[t]--;
                    }
                }
            }
        }
    }
}

static int64_t george_ok(const RegAllocCtx *c, int64_t pre, int64_t v) {
    int64_t vb = v * WORDS;
    int64_t pb = pre * WORDS;
    for (int64_t w = 0; w < WORDS; w++) {
        int64_t bits = c->adj[vb + w];
        if (bits != 0) {
            int64_t base = w << 5;
            for (int64_t b = 0; b < 32; b++) {
                if ((bits >> b) & 1) {
                    int64_t t = base + b;
                    if (t >= K_REGS && c->state[t] == NODE_ACTIVE && c->deg[t] >= K_REGS) {
                        if (!bs_has(c->adj, pb, t)) {
                            return 0;
                        }
                    }
                }
            }
        }
    }
    return 1;
}

static int64_t briggs_ok(const RegAllocCtx *c, int64_t u, int64_t v) {
    int64_t ub = u * WORDS;
    int64_t vb = v * WORDS;
    int64_t hi = 0;
    for (int64_t w = 0; w < WORDS; w++) {
        int64_t bits = c->adj[ub + w] | c->adj[vb + w];
        if (bits != 0) {
            int64_t base = w << 5;
            for (int64_t b = 0; b < 32; b++) {
                if ((bits >> b) & 1) {
                    int64_t t = base + b;
                    if (t < K_REGS) {
                        hi++;
                    } else if (c->state[t] == NODE_ACTIVE && c->deg[t] >= K_REGS) {
                        hi++;
                    }
                    if (hi >= K_REGS) {
                        return 0;
                    }
                }
            }
        }
    }
    return 1;
}

static void combine_nodes(RegAllocCtx *c, int64_t u, int64_t v) {
    c->state[v] = NODE_COALESCED;
    c->alias[v] = u;
    if (u >= K_REGS) {
        c->spill_cost[u] += c->spill_cost[v];
    }
    int64_t vb = v * WORDS;
    int64_t ub = u * WORDS;
    for (int64_t w = 0; w < WORDS; w++) {
        int64_t bits = c->adj[vb + w];
        if (bits != 0) {
            int64_t base = w << 5;
            for (int64_t b = 0; b < 32; b++) {
                if ((bits >> b) & 1) {
                    int64_t t = base + b;
                    if (t != u && (t < K_REGS || c->state[t] == NODE_ACTIVE)) {
                        if (bs_has(c->adj, ub, t)) {
                            if (t >= K_REGS && c->deg[t] > 0) {
                                c->deg[t]--;
                            }
                        } else {
                            bs_set(c->adj, ub, t);
                            bs_set(c->adj, t * WORDS, u);
                            if (u >= K_REGS) {
                                c->deg[u]++;
                            }
                        }
                    }
                }
            }
        }
    }

    /* Refresh active moves & exact move_cnt */
    for (int64_t i = K_REGS; i < c->n_vregs; i++) {
        c->move_cnt[i] = 0;
    }
    for (int64_t m = 0; m < c->n_moves; m++) {
        if (c->mv_st[m] == MV_ACTIVE) {
            int64_t mu = get_alias(c->alias, c->mv_u[m]);
            int64_t mv = get_alias(c->alias, c->mv_v[m]);
            c->mv_u[m] = mu;
            c->mv_v[m] = mv;
            if (mu == mv) {
                c->mv_st[m] = MV_COALESCED;
            } else if ((mu < K_REGS && mv < K_REGS) || bs_has(c->adj, mu * WORDS, mv)) {
                c->mv_st[m] = MV_CONSTRAINED;
            } else {
                if (mu >= K_REGS) {
                    c->move_cnt[mu]++;
                }
                if (mv >= K_REGS) {
                    c->move_cnt[mv]++;
                }
            }
        }
    }
}

static void freeze_node_moves(RegAllocCtx *c, int64_t u) {
    for (int64_t m = 0; m < c->n_moves; m++) {
        if (c->mv_st[m] == MV_ACTIVE) {
            int64_t mu = c->mv_u[m];
            int64_t mv = c->mv_v[m];
            if (mu == u || mv == u) {
                c->mv_st[m] = MV_FROZEN;
                if (mu >= K_REGS && c->move_cnt[mu] > 0) {
                    c->move_cnt[mu]--;
                }
                if (mv >= K_REGS && c->move_cnt[mv] > 0) {
                    c->move_cnt[mv]--;
                }
            }
        }
    }
}

typedef struct {
    int64_t simplified;
    int64_t coalesced;
    int64_t frozen;
    int64_t pot_spills;
    int64_t act_spills;
} ColorStats;

static ColorStats color_graph(RegAllocCtx *c) {
    ColorStats st = {0, 0, 0, 0, 0};
    for (int64_t i = 0; i < c->n_vregs; i++) {
        c->alias[i] = i;
        if (i < K_REGS) {
            c->state[i] = NODE_PRECOLORED;
            c->color[i] = i;
        } else {
            c->state[i] = NODE_ACTIVE;
            c->color[i] = -1;
        }
    }

    int64_t sel_top = 0;
    int64_t remaining = c->n_vregs - K_REGS;

    while (remaining > 0) {
        /* 1. Simplify */
        int64_t simp = -1;
        for (int64_t u = K_REGS; u < c->n_vregs; u++) {
            if (c->state[u] == NODE_ACTIVE && c->deg[u] < K_REGS && c->move_cnt[u] == 0) {
                simp = u;
                break;
            }
        }
        if (simp >= 0) {
            c->state[simp] = NODE_SIMPLIFIED;
            c->sel_stack[sel_top] = simp;
            sel_top++;
            remaining--;
            st.simplified++;
            dec_neighbors_deg(c, simp);
            continue;
        }

        /* 2. Coalesce (George / Briggs) */
        int64_t did_coal = 0;
        for (int64_t m = 0; m < c->n_moves; m++) {
            if (c->mv_st[m] != MV_ACTIVE) {
                continue;
            }
            int64_t u = get_alias(c->alias, c->mv_u[m]);
            int64_t v = get_alias(c->alias, c->mv_v[m]);
            if (v < K_REGS) {
                int64_t tmp = u;
                u = v;
                v = tmp;
            }
            if (u == v) {
                c->mv_st[m] = MV_COALESCED;
                continue;
            }
            if (v < K_REGS || bs_has(c->adj, u * WORDS, v)) {
                c->mv_st[m] = MV_CONSTRAINED;
                if (u >= K_REGS && c->move_cnt[u] > 0) {
                    c->move_cnt[u]--;
                }
                if (v >= K_REGS && c->move_cnt[v] > 0) {
                    c->move_cnt[v]--;
                }
                continue;
            }
            if (c->state[v] != NODE_ACTIVE || (u >= K_REGS && c->state[u] != NODE_ACTIVE)) {
                c->mv_st[m] = MV_FROZEN;
                continue;
            }
            int64_t ok = (u < K_REGS) ? george_ok(c, u, v) : briggs_ok(c, u, v);
            if (ok) {
                c->mv_st[m] = MV_COALESCED;
                combine_nodes(c, u, v);
                remaining--;
                st.coalesced++;
                did_coal = 1;
                break;
            }
        }
        if (did_coal) {
            continue;
        }

        /* 3. Freeze */
        int64_t frz = -1;
        for (int64_t u = K_REGS; u < c->n_vregs; u++) {
            if (c->state[u] == NODE_ACTIVE && c->deg[u] < K_REGS && c->move_cnt[u] > 0) {
                frz = u;
                break;
            }
        }
        if (frz >= 0) {
            freeze_node_moves(c, frz);
            st.frozen++;
            continue;
        }

        /* 4. Potential spill (min spill_cost / max(deg, 1) via exact cross-multiply) */
        int64_t best = -1;
        int64_t best_cost = 0;
        int64_t best_deg = 1;
        for (int64_t u = K_REGS; u < c->n_vregs; u++) {
            if (c->state[u] == NODE_ACTIVE) {
                int64_t d = c->deg[u] > 0 ? c->deg[u] : 1;
                int64_t cost = c->spill_cost[u];
                if (best < 0 || cost * best_deg < best_cost * d) {
                    best = u;
                    best_cost = cost;
                    best_deg = d;
                }
            }
        }
        if (best >= 0) {
            freeze_node_moves(c, best);
            c->state[best] = NODE_SIMPLIFIED;
            c->sel_stack[sel_top] = best;
            sel_top++;
            remaining--;
            st.pot_spills++;
            dec_neighbors_deg(c, best);
        } else {
            break;
        }
    }

    /* 5. Select & optimistic coloring */
    for (int64_t k = sel_top - 1; k >= 0; k--) {
        int64_t u = c->sel_stack[k];
        int64_t ub = u * WORDS;
        int64_t used = 0;
        for (int64_t w = 0; w < WORDS; w++) {
            int64_t bits = c->adj[ub + w];
            if (bits != 0) {
                int64_t base = w << 5;
                for (int64_t b = 0; b < 32; b++) {
                    if ((bits >> b) & 1) {
                        int64_t rw = get_alias(c->alias, base + b);
                        if (c->state[rw] == NODE_PRECOLORED || c->state[rw] == NODE_COLORED) {
                            used |= (1LL << c->color[rw]);
                        }
                    }
                }
            }
        }
        int64_t chosen = -1;
        for (int64_t col = 0; col < K_REGS; col++) {
            if (((used >> col) & 1) == 0) {
                chosen = col;
                break;
            }
        }
        if (chosen >= 0) {
            c->color[u] = chosen;
            c->state[u] = NODE_COLORED;
        } else {
            c->color[u] = -1;
            c->state[u] = NODE_SPILLED;
            st.act_spills++;
        }
    }

    /* Assign coalesced nodes their representative color */
    for (int64_t u = K_REGS; u < c->n_vregs; u++) {
        if (c->state[u] == NODE_COALESCED) {
            int64_t ru = get_alias(c->alias, u);
            c->color[u] = c->color[ru];
            c->state[u] = (c->color[ru] >= 0) ? NODE_COLORED : NODE_SPILLED;
        }
    }

    return st;
}

static void emit_ins2(RegAllocCtx *c, int64_t *n2, int64_t op, int64_t dst, int64_t s1, int64_t s2) {
    if (*n2 < MAX_INSNS) {
        int64_t off = (*n2) * 4;
        c->code2[off] = op;
        c->code2[off + 1] = dst;
        c->code2[off + 2] = s1;
        c->code2[off + 3] = s2;
        (*n2)++;
    }
}

static void rewrite_spills(RegAllocCtx *c) {
    int64_t n2 = 0;
    for (int64_t b = 0; b < NUM_BLOCKS; b++) {
        c->bstart2[b] = n2;
        int64_t st = c->bstart[b];
        int64_t en = st + c->blen[b];
        for (int64_t i = st; i < en; i++) {
            int64_t off = i * 4;
            int64_t op = c->code[off];
            int64_t dst = c->code[off + 1];
            int64_t s1 = c->code[off + 2];
            int64_t s2 = c->code[off + 3];

            int64_t ns1 = s1;
            int64_t ns2 = s2;
            int64_t ndst = dst;
            int64_t need_store = 0;

            if (op != OP_SPILL_LD && s1 >= K_REGS && c->state[s1] == NODE_SPILLED
                && c->n_vregs < MAX_VREGS && n2 + 4 < MAX_INSNS) {
                ns1 = c->n_vregs;
                c->n_vregs++;
                emit_ins2(c, &n2, OP_SPILL_LD, ns1, s1, -1);
            }
            if (op != OP_SPILL_LD && op != OP_SPILL_ST && s2 >= K_REGS
                && c->state[s2] == NODE_SPILLED && c->n_vregs < MAX_VREGS && n2 + 3 < MAX_INSNS) {
                ns2 = c->n_vregs;
                c->n_vregs++;
                emit_ins2(c, &n2, OP_SPILL_LD, ns2, s2, -1);
            }
            if (dst >= K_REGS && c->state[dst] == NODE_SPILLED
                && c->n_vregs < MAX_VREGS && n2 + 2 < MAX_INSNS) {
                ndst = c->n_vregs;
                c->n_vregs++;
                need_store = 1;
            }
            emit_ins2(c, &n2, op, ndst, ns1, ns2);
            if (need_store) {
                emit_ins2(c, &n2, OP_SPILL_ST, -1, ndst, dst);
            }
        }
        c->blen2[b] = n2 - c->bstart2[b];
    }

    for (int64_t b = 0; b < NUM_BLOCKS; b++) {
        c->bstart[b] = c->bstart2[b];
        c->blen[b] = c->blen2[b];
    }
    for (int64_t i = 0; i < n2 * 4; i++) {
        c->code[i] = c->code2[i];
    }
    c->n_insns = n2;
}

static int64_t verify_coloring(const RegAllocCtx *c) {
    int64_t conflicts = 0;
    for (int64_t u = K_REGS; u < c->n_vregs; u++) {
        if (c->state[u] != NODE_COLORED) {
            continue;
        }
        int64_t cu = c->color[u];
        if (cu < 0 || cu >= K_REGS) {
            conflicts++;
            continue;
        }
        int64_t ub = u * WORDS;
        for (int64_t w = 0; w < WORDS; w++) {
            int64_t bits = c->adj[ub + w];
            if (bits != 0) {
                int64_t base = w << 5;
                for (int64_t b = 0; b < 32; b++) {
                    if ((bits >> b) & 1) {
                        int64_t v = base + b;
                        if (v < u && (c->state[v] == NODE_PRECOLORED || c->state[v] == NODE_COLORED)) {
                            if (c->color[v] == cu) {
                                conflicts++;
                            }
                        }
                    }
                }
            }
        }
    }
    return conflicts;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int64_t total_cfgs = (int64_t)scale * BASE_CFGS;

    RegAllocCtx *c = (RegAllocCtx *)calloc(1, sizeof(RegAllocCtx));
    if (!c) {
        return 1;
    }

    int64_t tot_insns = 0;
    int64_t tot_rounds = 0;
    int64_t tot_edges = 0;
    int64_t tot_simp = 0;
    int64_t tot_coal = 0;
    int64_t tot_frz = 0;
    int64_t tot_pspill = 0;
    int64_t tot_aspill = 0;
    int64_t tot_conflicts = 0;
    uint64_t chk = FNV_OFFSET;

    for (int64_t ci = 0; ci < total_cfgs; ci++) {
        gen_cfg(c, ci);
        int64_t rounds_used = 0;
        for (int64_t rd = 0; rd < MAX_ROUNDS; rd++) {
            rounds_used++;
            compute_liveness(c);
            int64_t edges = build_interference(c);
            ColorStats cs = color_graph(c);
            tot_edges += edges;
            tot_simp += cs.simplified;
            tot_coal += cs.coalesced;
            tot_frz += cs.frozen;
            tot_pspill += cs.pot_spills;
            tot_aspill += cs.act_spills;
            chk = fnv64_u32(chk, edges);
            chk = fnv64_u32(chk, cs.simplified);
            chk = fnv64_u32(chk, cs.coalesced);
            chk = fnv64_u32(chk, cs.frozen);
            chk = fnv64_u32(chk, cs.pot_spills);
            chk = fnv64_u32(chk, cs.act_spills);
            if (cs.act_spills == 0 || rd + 1 == MAX_ROUNDS) {
                break;
            }
            rewrite_spills(c);
        }
        int64_t conflicts = verify_coloring(c);
        tot_insns += c->n_insns;
        tot_rounds += rounds_used;
        tot_conflicts += conflicts;
        chk = fnv64_u32(chk, c->n_vregs);
        chk = fnv64_u32(chk, c->n_insns);
        chk = fnv64_u32(chk, conflicts);
        for (int64_t u = K_REGS; u < c->n_vregs; u++) {
            chk = fnv64_u32(chk, c->color[u] + 2);
        }
    }

    printf("sys_ssa_regalloc_graph_color scale=%d cfgs=%lld blocks=%lld k=%d\n",
           scale, (long long)total_cfgs, (long long)(total_cfgs * NUM_BLOCKS), K_REGS);
    printf("alloc rounds=%lld insns=%lld edges=%lld conflicts=%lld\n",
           (long long)tot_rounds, (long long)tot_insns,
           (long long)tot_edges, (long long)tot_conflicts);
    printf("phases simplified=%lld coalesced=%lld frozen=%lld pot_spills=%lld act_spills=%lld fnv64=%016llx\n",
           (long long)tot_simp, (long long)tot_coal, (long long)tot_frz,
           (long long)tot_pspill, (long long)tot_aspill, (unsigned long long)chk);

    free(c);
    return 0;
}
