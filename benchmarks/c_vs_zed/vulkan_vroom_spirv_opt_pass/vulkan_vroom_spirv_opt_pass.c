/*
 * VROOM-inspired Vulkan 1.4 / SPIR-V SSA Optimization Pipeline Benchmark (C99).
 *
 * Implements deterministic synthetic SPIR-V SSA shader IR generation followed by:
 *   1. Fixed-point CFG reachability & dead-block pruning
 *   2. Constant propagation, copy propagation, Phi & branch folding
 *   3. Algebraic folding & power-of-two strength reduction
 *   4. Mark-and-sweep Dead-Code Elimination (DCE)
 *   5. Linear-scan liveness & loop-backedge register-pressure estimation
 *   6. Post-pass SSA def-use verification and split-limb 64-bit FNV-1a checksum
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    OP_DEAD = 0,
    OP_CONST = 1,
    OP_LOAD = 2,
    OP_COPY = 3,
    OP_ADD = 4,
    OP_SUB = 5,
    OP_MUL = 6,
    OP_AND = 7,
    OP_OR = 8,
    OP_XOR = 9,
    OP_SHL = 10,
    OP_SHR = 11,
    OP_EQ = 12,
    OP_SLT = 13,
    OP_SEL = 14,
    OP_PHI = 15,
    OP_STORE = 16,
    OP_BR = 17,
    OP_BR_COND = 18,
    OP_RET = 19,
    OP_SHL_IMM = 20
};

enum {
    STRIDE = 7,
    N_REGIONS = 6,
    N_BLKS = 26,
    MAX_INS = 384,
    MAX_IDS = 384,
    BASE_SHADERS = 64,
    VGPR_LIMIT = 8
};

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

typedef struct {
    int64_t ins[MAX_INS * STRIDE];
    int64_t blk_start[N_BLKS];
    int64_t blk_end[N_BLKS];
    int64_t blk_reach[N_BLKS];
    int64_t blk_pruned[N_BLKS];
    int64_t id_def[MAX_IDS];
    int64_t id_is_c[MAX_IDS];
    int64_t id_cval[MAX_IDS];
    int64_t id_alias[MAX_IDS];
    int64_t n_ins;
    int64_t n_ids;
    int64_t const_prop;
    int64_t alg_fold;
    int64_t dead_blks;
    int64_t dce_rem;
    int64_t changed;
} ShaderIR;

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static int64_t mul_u32(int64_t a, int64_t b) {
    uint32_t ua = (uint32_t)(a & 4294967295LL);
    uint32_t ub = (uint32_t)(b & 4294967295LL);
    return (int64_t)(uint32_t)(ua * ub);
}

static Hash64 fnv64_u32(Hash64 h, int64_t v) {
    uint32_t hi = h.hi;
    uint32_t lo = h.lo;
    uint32_t u = (uint32_t)(v & 4294967295LL);
    for (int k = 0; k < 4; k++) {
        uint32_t x = lo ^ ((u >> (k * 8)) & 255U);
        uint64_t p = (uint64_t)x * 435ULL;
        hi = (uint32_t)(((uint64_t)hi * 435ULL + (p >> 32) + ((uint64_t)(x & 16777215U) * 256ULL)) &
                        4294967295ULL);
        lo = (uint32_t)(p & 4294967295ULL);
    }
    Hash64 out = {hi, lo};
    return out;
}

static int is_binop(int64_t op) {
    return op >= OP_ADD && op <= OP_SLT;
}

static int64_t eval_binop(int64_t op, int64_t va, int64_t vb) {
    uint32_t a = (uint32_t)(va & 4294967295LL);
    uint32_t b = (uint32_t)(vb & 4294967295LL);
    if (op == OP_ADD) return (int64_t)(uint32_t)(a + b);
    if (op == OP_SUB) return (int64_t)(uint32_t)(a - b);
    if (op == OP_MUL) return mul_u32(va, vb);
    if (op == OP_AND) return (int64_t)(a & b);
    if (op == OP_OR) return (int64_t)(a | b);
    if (op == OP_XOR) return (int64_t)(a ^ b);
    if (op == OP_SHL) return (int64_t)(uint32_t)(a << (b & 31U));
    if (op == OP_SHR) return (int64_t)(a >> (b & 31U));
    if (op == OP_EQ) return (a == b) ? 1 : 0;
    if (op == OP_SLT) return ((int32_t)a < (int32_t)b) ? 1 : 0;
    return 0;
}

static int64_t pow2_shift(int64_t v) {
    if (v == 2) return 1;
    if (v == 4) return 2;
    if (v == 8) return 3;
    if (v == 16) return 4;
    return 0;
}

static int64_t emit_ins(ShaderIR *ir, int64_t op, int64_t blk, int64_t has_res,
                        int64_t a, int64_t b, int64_t c, int64_t d) {
    int64_t idx = ir->n_ins;
    int64_t res = has_res ? ir->n_ids : -1;
    int64_t o = idx * STRIDE;
    ir->ins[o + 0] = op;
    ir->ins[o + 1] = blk;
    ir->ins[o + 2] = res;
    ir->ins[o + 3] = a;
    ir->ins[o + 4] = b;
    ir->ins[o + 5] = c;
    ir->ins[o + 6] = d;
    ir->n_ins = idx + 1;
    if (has_res) {
        ir->id_def[res] = idx;
        ir->id_is_c[res] = (op == OP_CONST) ? 1 : 0;
        ir->id_cval[res] = (op == OP_CONST) ? (a & 4294967295LL) : 0;
        ir->id_alias[res] = res;
        ir->n_ids = res + 1;
    }
    return res;
}

static int64_t resolve_alias(const ShaderIR *ir, int64_t id) {
    int64_t cur = id;
    for (int step = 0; step < 16; step++) {
        if (cur < 0 || cur >= ir->n_ids) break;
        int64_t nxt = ir->id_alias[cur];
        if (nxt == cur) break;
        cur = nxt;
    }
    return cur;
}

static void set_const_ins(ShaderIR *ir, int64_t idx, int64_t res, int64_t val) {
    int64_t o = idx * STRIDE;
    int64_t v = val & 4294967295LL;
    ir->ins[o + 0] = OP_CONST;
    ir->ins[o + 3] = v;
    ir->ins[o + 4] = 0;
    ir->ins[o + 5] = 0;
    ir->ins[o + 6] = 0;
    ir->id_is_c[res] = 1;
    ir->id_cval[res] = v;
    ir->id_alias[res] = res;
}

static void set_copy_ins(ShaderIR *ir, int64_t idx, int64_t res, int64_t src) {
    int64_t o = idx * STRIDE;
    ir->ins[o + 0] = OP_COPY;
    ir->ins[o + 3] = src;
    ir->ins[o + 4] = 0;
    ir->ins[o + 5] = 0;
    ir->ins[o + 6] = 0;
    ir->id_alias[res] = src;
    if (ir->id_is_c[src]) {
        ir->id_is_c[res] = 1;
        ir->id_cval[res] = ir->id_cval[src];
    }
}

static void gen_shader(ShaderIR *ir, int64_t seed0) {
    memset(ir, 0, sizeof(*ir));
    for (int i = 0; i < MAX_IDS; i++) {
        ir->id_def[i] = -1;
        ir->id_alias[i] = i;
    }
    int64_t s = seed0;

    /* Block 0: entry with loads and constants */
    ir->blk_start[0] = ir->n_ins;
    int64_t l0 = emit_ins(ir, OP_LOAD, 0, 1, 0, 0, 0, 0);
    int64_t l1 = emit_ins(ir, OP_LOAD, 0, 1, 0, 4, 0, 0);
    int64_t l2 = emit_ins(ir, OP_LOAD, 0, 1, 0, 8, 0, 0);
    int64_t c0 = emit_ins(ir, OP_CONST, 0, 1, 0, 0, 0, 0);
    int64_t c1 = emit_ins(ir, OP_CONST, 0, 1, 1, 0, 0, 0);
    int64_t c4 = emit_ins(ir, OP_CONST, 0, 1, 4, 0, 0, 0);
    int64_t c8 = emit_ins(ir, OP_CONST, 0, 1, 8, 0, 0, 0);
    int64_t cm = emit_ins(ir, OP_CONST, 0, 1, 4294967295LL, 0, 0, 0);
    s = lcg_next(s);
    int64_t ck = emit_ins(ir, OP_CONST, 0, 1, (s & 1023) + 17, 0, 0, 0);
    emit_ins(ir, OP_BR, 0, 0, 1, 0, 0, 0);
    ir->blk_end[0] = ir->n_ins;

    int64_t acc = l0;
    int64_t prev_blk = 0;

    for (int r = 0; r < N_REGIONS; r++) {
        int64_t base = 1 + r * 4;
        int64_t next_b = (r + 1 < N_REGIONS) ? (base + 4) : (N_BLKS - 1);
        int rtype = r % 3;
        s = lcg_next(s);
        int64_t bit = (s >> 8) & 1;

        if (rtype == 0) {
            /* Constant-folded diamond + dead branch + algebraic identities */
            ir->blk_start[base] = ir->n_ins;
            int64_t a0 = emit_ins(ir, OP_ADD, base, 1, acc, c0, 0, 0);
            int64_t a1 = emit_ins(ir, OP_MUL, base, 1, a0, c8, 0, 0);
            int64_t a2 = emit_ins(ir, OP_COPY, base, 1, a1, 0, 0, 0);
            int64_t d0 = emit_ins(ir, OP_XOR, base, 1, l1, ck, 0, 0);
            (void)emit_ins(ir, OP_ADD, base, 1, d0, l2, 0, 0);
            int64_t cond = emit_ins(ir, bit ? OP_EQ : OP_SLT, base, 1, ck, ck, 0, 0);
            emit_ins(ir, OP_BR_COND, base, 0, cond, base + 1, base + 2, 0);
            ir->blk_end[base] = ir->n_ins;

            ir->blk_start[base + 1] = ir->n_ins;
            int64_t t0 = emit_ins(ir, OP_ADD, base + 1, 1, a2, l1, 0, 0);
            int64_t t1 = emit_ins(ir, OP_MUL, base + 1, 1, t0, c1, 0, 0);
            (void)emit_ins(ir, OP_SUB, base + 1, 1, l2, l1, 0, 0);
            emit_ins(ir, OP_BR, base + 1, 0, base + 3, 0, 0, 0);
            ir->blk_end[base + 1] = ir->n_ins;

            ir->blk_start[base + 2] = ir->n_ins;
            int64_t f0 = emit_ins(ir, OP_SUB, base + 2, 1, a2, l2, 0, 0);
            int64_t f1 = emit_ins(ir, OP_XOR, base + 2, 1, f0, ck, 0, 0);
            (void)emit_ins(ir, OP_OR, base + 2, 1, f1, l1, 0, 0);
            emit_ins(ir, OP_BR, base + 2, 0, base + 3, 0, 0, 0);
            ir->blk_end[base + 2] = ir->n_ins;

            ir->blk_start[base + 3] = ir->n_ins;
            int64_t phi = emit_ins(ir, OP_PHI, base + 3, 1, t1, f1, base + 1, base + 2);
            int64_t m0 = emit_ins(ir, OP_XOR, base + 3, 1, phi, c0, 0, 0);
            emit_ins(ir, OP_STORE, base + 3, 0, r, m0, 0, 0);
            emit_ins(ir, OP_BR, base + 3, 0, next_b, 0, 0, 0);
            ir->blk_end[base + 3] = ir->n_ins;
            acc = m0;
        } else if (rtype == 1) {
            /* Dynamic diamond + algebraic simplification + dead ops */
            ir->blk_start[base] = ir->n_ins;
            int64_t u0 = emit_ins(ir, OP_AND, base, 1, acc, cm, 0, 0);
            int64_t u1 = emit_ins(ir, OP_OR, base, 1, u0, c0, 0, 0);
            int64_t u2 = emit_ins(ir, OP_SHL, base, 1, u1, c0, 0, 0);
            int64_t z0 = emit_ins(ir, OP_SUB, base, 1, l1, l1, 0, 0);
            int64_t u3 = emit_ins(ir, OP_ADD, base, 1, u2, z0, 0, 0);
            int64_t cond = emit_ins(ir, OP_SLT, base, 1, u3, l2, 0, 0);
            emit_ins(ir, OP_BR_COND, base, 0, cond, base + 1, base + 2, 0);
            ir->blk_end[base] = ir->n_ins;

            ir->blk_start[base + 1] = ir->n_ins;
            int64_t t0 = emit_ins(ir, OP_MUL, base + 1, 1, u3, c4, 0, 0);
            int64_t t1 = emit_ins(ir, OP_SEL, base + 1, 1, c1, t0, l1, 0);
            (void)emit_ins(ir, OP_MUL, base + 1, 1, l2, c0, 0, 0);
            emit_ins(ir, OP_BR, base + 1, 0, base + 3, 0, 0, 0);
            ir->blk_end[base + 1] = ir->n_ins;

            ir->blk_start[base + 2] = ir->n_ins;
            int64_t f0 = emit_ins(ir, OP_XOR, base + 2, 1, u3, l1, 0, 0);
            int64_t f1 = emit_ins(ir, OP_ADD, base + 2, 1, f0, ck, 0, 0);
            (void)emit_ins(ir, OP_AND, base + 2, 1, f1, c0, 0, 0);
            emit_ins(ir, OP_BR, base + 2, 0, base + 3, 0, 0, 0);
            ir->blk_end[base + 2] = ir->n_ins;

            ir->blk_start[base + 3] = ir->n_ins;
            int64_t phi = emit_ins(ir, OP_PHI, base + 3, 1, t1, f1, base + 1, base + 2);
            int64_t m0 = emit_ins(ir, OP_SEL, base + 3, 1, cond, phi, phi, 0);
            emit_ins(ir, OP_STORE, base + 3, 0, r, m0, 0, 0);
            emit_ins(ir, OP_BR, base + 3, 0, next_b, 0, 0, 0);
            ir->blk_end[base + 3] = ir->n_ins;
            acc = m0;
        } else {
            /* Structured loop with backedge + unreachable dead block */
            ir->blk_start[base] = ir->n_ins;
            int64_t phi_idx = ir->n_ins;
            int64_t lphi = emit_ins(ir, OP_PHI, base, 1, acc, acc, prev_blk, base + 1);
            int64_t h0 = emit_ins(ir, OP_ADD, base, 1, lphi, c1, 0, 0);
            int64_t h1 = emit_ins(ir, OP_XOR, base, 1, h0, l1, 0, 0);
            emit_ins(ir, OP_BR, base, 0, base + 1, 0, 0, 0);
            ir->blk_end[base] = ir->n_ins;

            ir->blk_start[base + 1] = ir->n_ins;
            int64_t b0 = emit_ins(ir, OP_SHR, base + 1, 1, h1, c1, 0, 0);
            int64_t b1 = emit_ins(ir, OP_ADD, base + 1, 1, b0, l2, 0, 0);
            int64_t b2 = emit_ins(ir, OP_SUB, base + 1, 1, b1, c0, 0, 0);
            ir->ins[phi_idx * STRIDE + 4] = b2;
            (void)emit_ins(ir, OP_OR, base + 1, 1, b2, cm, 0, 0);
            int64_t exit_c = emit_ins(ir, OP_EQ, base + 1, 1, b2, l0, 0, 0);
            emit_ins(ir, OP_BR_COND, base + 1, 0, exit_c, base + 3, base, 0);
            ir->blk_end[base + 1] = ir->n_ins;

            /* Unreachable dead block (base + 2) */
            ir->blk_start[base + 2] = ir->n_ins;
            int64_t db0 = emit_ins(ir, OP_MUL, base + 2, 1, acc, ck, 0, 0);
            emit_ins(ir, OP_STORE, base + 2, 0, 99, db0, 0, 0);
            emit_ins(ir, OP_BR, base + 2, 0, base + 3, 0, 0, 0);
            ir->blk_end[base + 2] = ir->n_ins;

            ir->blk_start[base + 3] = ir->n_ins;
            int64_t e0 = emit_ins(ir, OP_COPY, base + 3, 1, b2, 0, 0, 0);
            int64_t e1 = emit_ins(ir, OP_AND, base + 3, 1, e0, e0, 0, 0);
            emit_ins(ir, OP_STORE, base + 3, 0, r, e1, 0, 0);
            emit_ins(ir, OP_BR, base + 3, 0, next_b, 0, 0, 0);
            ir->blk_end[base + 3] = ir->n_ins;
            acc = e1;
        }
        prev_blk = base + 3;
    }

    /* Exit block (N_BLKS - 1) */
    int64_t eb = N_BLKS - 1;
    ir->blk_start[eb] = ir->n_ins;
    int64_t f0 = emit_ins(ir, OP_XOR, eb, 1, acc, l1, 0, 0);
    int64_t f1 = emit_ins(ir, OP_ADD, eb, 1, f0, ck, 0, 0);
    emit_ins(ir, OP_STORE, eb, 0, 15, f1, 0, 0);
    emit_ins(ir, OP_RET, eb, 0, f1, 0, 0, 0);
    ir->blk_end[eb] = ir->n_ins;
}

static void pass_cfg_reach(ShaderIR *ir) {
    int64_t wl[N_BLKS];
    int64_t head = 0, tail = 0;
    for (int b = 0; b < N_BLKS; b++) ir->blk_reach[b] = 0;
    ir->blk_reach[0] = 1;
    wl[tail++] = 0;

    while (head < tail) {
        int64_t b = wl[head++];
        int64_t term = ir->blk_end[b] - 1;
        if (term < ir->blk_start[b]) continue;
        int64_t o = term * STRIDE;
        int64_t op = ir->ins[o];
        if (op == OP_BR) {
            int64_t t = ir->ins[o + 3];
            if (t >= 0 && t < N_BLKS && !ir->blk_reach[t]) {
                ir->blk_reach[t] = 1;
                wl[tail++] = t;
            }
        } else if (op == OP_BR_COND) {
            int64_t t = ir->ins[o + 4];
            int64_t f = ir->ins[o + 5];
            if (t >= 0 && t < N_BLKS && !ir->blk_reach[t]) {
                ir->blk_reach[t] = 1;
                wl[tail++] = t;
            }
            if (f >= 0 && f < N_BLKS && !ir->blk_reach[f]) {
                ir->blk_reach[f] = 1;
                wl[tail++] = f;
            }
        }
    }

    for (int b = 0; b < N_BLKS; b++) {
        if (!ir->blk_reach[b] && !ir->blk_pruned[b]) {
            ir->blk_pruned[b] = 1;
            ir->dead_blks++;
            ir->changed = 1;
            for (int64_t i = ir->blk_start[b]; i < ir->blk_end[b]; i++) {
                ir->ins[i * STRIDE] = OP_DEAD;
            }
        }
    }
}

static void pass_const_copy_prop(ShaderIR *ir) {
    for (int64_t i = 0; i < ir->n_ins; i++) {
        int64_t o = i * STRIDE;
        int64_t op = ir->ins[o];
        if (op == OP_DEAD || op == OP_CONST || op == OP_LOAD || op == OP_BR) continue;
        int64_t res = ir->ins[o + 2];

        if (op == OP_COPY) {
            int64_t a = resolve_alias(ir, ir->ins[o + 3]);
            ir->ins[o + 3] = a;
            if (ir->id_is_c[a]) {
                set_const_ins(ir, i, res, ir->id_cval[a]);
                ir->const_prop++;
                ir->changed = 1;
            } else if (ir->id_alias[res] != a) {
                ir->id_alias[res] = a;
                ir->const_prop++;
                ir->changed = 1;
            }
        } else if (is_binop(op)) {
            int64_t a = resolve_alias(ir, ir->ins[o + 3]);
            int64_t b = resolve_alias(ir, ir->ins[o + 4]);
            if (a != ir->ins[o + 3] || b != ir->ins[o + 4]) {
                ir->ins[o + 3] = a;
                ir->ins[o + 4] = b;
                ir->changed = 1;
            }
        } else if (op == OP_SHL_IMM) {
            int64_t a = resolve_alias(ir, ir->ins[o + 3]);
            if (a != ir->ins[o + 3]) {
                ir->ins[o + 3] = a;
                ir->changed = 1;
            }
            if (ir->id_is_c[a]) {
                int64_t val = eval_binop(OP_SHL, ir->id_cval[a], ir->ins[o + 4]);
                set_const_ins(ir, i, res, val);
                ir->const_prop++;
                ir->changed = 1;
            }
        } else if (op == OP_SEL) {
            int64_t c = resolve_alias(ir, ir->ins[o + 3]);
            int64_t tv = resolve_alias(ir, ir->ins[o + 4]);
            int64_t fv = resolve_alias(ir, ir->ins[o + 5]);
            ir->ins[o + 3] = c;
            ir->ins[o + 4] = tv;
            ir->ins[o + 5] = fv;
            if (tv == fv) {
                set_copy_ins(ir, i, res, tv);
                ir->alg_fold++;
                ir->changed = 1;
            } else if (ir->id_is_c[c]) {
                int64_t chosen = ir->id_cval[c] != 0 ? tv : fv;
                set_copy_ins(ir, i, res, chosen);
                ir->const_prop++;
                ir->changed = 1;
            }
        } else if (op == OP_PHI) {
            int64_t v0 = resolve_alias(ir, ir->ins[o + 3]);
            int64_t v1 = resolve_alias(ir, ir->ins[o + 4]);
            int64_t p0 = ir->ins[o + 5];
            int64_t p1 = ir->ins[o + 6];
            ir->ins[o + 3] = v0;
            ir->ins[o + 4] = v1;
            int64_t r0 = ir->blk_reach[p0];
            int64_t r1 = ir->blk_reach[p1];
            if (r0 && !r1) {
                set_copy_ins(ir, i, res, v0);
                ir->const_prop++;
                ir->changed = 1;
            } else if (!r0 && r1) {
                set_copy_ins(ir, i, res, v1);
                ir->const_prop++;
                ir->changed = 1;
            } else if (v0 == v1) {
                set_copy_ins(ir, i, res, v0);
                ir->const_prop++;
                ir->changed = 1;
            } else if (ir->id_is_c[v0] && ir->id_is_c[v1] && ir->id_cval[v0] == ir->id_cval[v1]) {
                set_const_ins(ir, i, res, ir->id_cval[v0]);
                ir->const_prop++;
                ir->changed = 1;
            }
        } else if (op == OP_STORE) {
            int64_t v = resolve_alias(ir, ir->ins[o + 4]);
            if (v != ir->ins[o + 4]) {
                ir->ins[o + 4] = v;
                ir->changed = 1;
            }
        } else if (op == OP_RET) {
            int64_t v = resolve_alias(ir, ir->ins[o + 3]);
            if (v != ir->ins[o + 3]) {
                ir->ins[o + 3] = v;
                ir->changed = 1;
            }
        } else if (op == OP_BR_COND) {
            int64_t c = resolve_alias(ir, ir->ins[o + 3]);
            ir->ins[o + 3] = c;
            int64_t tb = ir->ins[o + 4];
            int64_t fb = ir->ins[o + 5];
            if (tb == fb || ir->id_is_c[c]) {
                int64_t tgt = (tb == fb) ? tb : (ir->id_cval[c] != 0 ? tb : fb);
                ir->ins[o + 0] = OP_BR;
                ir->ins[o + 3] = tgt;
                ir->ins[o + 4] = 0;
                ir->ins[o + 5] = 0;
                ir->const_prop++;
                ir->changed = 1;
            }
        }
    }
}

static void pass_alg_fold(ShaderIR *ir) {
    for (int64_t i = 0; i < ir->n_ins; i++) {
        int64_t o = i * STRIDE;
        int64_t op = ir->ins[o];
        if (!is_binop(op)) continue;
        int64_t res = ir->ins[o + 2];
        int64_t a = ir->ins[o + 3];
        int64_t b = ir->ins[o + 4];
        int64_t ca = ir->id_is_c[a];
        int64_t cb = ir->id_is_c[b];
        int64_t va = ir->id_cval[a];
        int64_t vb = ir->id_cval[b];

        if (ca && cb) {
            set_const_ins(ir, i, res, eval_binop(op, va, vb));
            ir->const_prop++;
            ir->changed = 1;
            continue;
        }
        if (op == OP_ADD) {
            if (cb && vb == 0) { set_copy_ins(ir, i, res, a); ir->alg_fold++; ir->changed = 1; }
            else if (ca && va == 0) { set_copy_ins(ir, i, res, b); ir->alg_fold++; ir->changed = 1; }
        } else if (op == OP_SUB) {
            if (cb && vb == 0) { set_copy_ins(ir, i, res, a); ir->alg_fold++; ir->changed = 1; }
            else if (a == b) { set_const_ins(ir, i, res, 0); ir->alg_fold++; ir->changed = 1; }
        } else if (op == OP_MUL) {
            if ((ca && va == 0) || (cb && vb == 0)) {
                set_const_ins(ir, i, res, 0); ir->alg_fold++; ir->changed = 1;
            } else if (cb && vb == 1) {
                set_copy_ins(ir, i, res, a); ir->alg_fold++; ir->changed = 1;
            } else if (ca && va == 1) {
                set_copy_ins(ir, i, res, b); ir->alg_fold++; ir->changed = 1;
            } else if (cb && pow2_shift(vb) > 0) {
                ir->ins[o + 0] = OP_SHL_IMM;
                ir->ins[o + 4] = pow2_shift(vb);
                ir->alg_fold++;
                ir->changed = 1;
            }
        } else if (op == OP_AND) {
            if ((ca && va == 0) || (cb && vb == 0)) {
                set_const_ins(ir, i, res, 0); ir->alg_fold++; ir->changed = 1;
            } else if (cb && vb == 4294967295LL) {
                set_copy_ins(ir, i, res, a); ir->alg_fold++; ir->changed = 1;
            } else if (ca && va == 4294967295LL) {
                set_copy_ins(ir, i, res, b); ir->alg_fold++; ir->changed = 1;
            } else if (a == b) {
                set_copy_ins(ir, i, res, a); ir->alg_fold++; ir->changed = 1;
            }
        } else if (op == OP_OR) {
            if (cb && vb == 0) { set_copy_ins(ir, i, res, a); ir->alg_fold++; ir->changed = 1; }
            else if (ca && va == 0) { set_copy_ins(ir, i, res, b); ir->alg_fold++; ir->changed = 1; }
            else if ((ca && va == 4294967295LL) || (cb && vb == 4294967295LL)) {
                set_const_ins(ir, i, res, 4294967295LL); ir->alg_fold++; ir->changed = 1;
            } else if (a == b) { set_copy_ins(ir, i, res, a); ir->alg_fold++; ir->changed = 1; }
        } else if (op == OP_XOR) {
            if (cb && vb == 0) { set_copy_ins(ir, i, res, a); ir->alg_fold++; ir->changed = 1; }
            else if (ca && va == 0) { set_copy_ins(ir, i, res, b); ir->alg_fold++; ir->changed = 1; }
            else if (a == b) { set_const_ins(ir, i, res, 0); ir->alg_fold++; ir->changed = 1; }
        } else if (op == OP_SHL || op == OP_SHR) {
            if (cb && vb == 0) { set_copy_ins(ir, i, res, a); ir->alg_fold++; ir->changed = 1; }
        } else if (op == OP_EQ) {
            if (a == b) { set_const_ins(ir, i, res, 1); ir->alg_fold++; ir->changed = 1; }
        } else if (op == OP_SLT) {
            if (a == b) { set_const_ins(ir, i, res, 0); ir->alg_fold++; ir->changed = 1; }
        }
    }
}

static void mark_use(const ShaderIR *ir, int64_t id, int64_t *live, int64_t *wl, int64_t *top) {
    if (id < 0 || id >= ir->n_ids) return;
    int64_t def = ir->id_def[id];
    if (def >= 0 && def < ir->n_ins && !live[def] && ir->ins[def * STRIDE] != OP_DEAD) {
        live[def] = 1;
        wl[(*top)++] = def;
    }
}

static void pass_dce(ShaderIR *ir) {
    int64_t live[MAX_INS];
    int64_t wl[MAX_INS];
    int64_t top = 0;
    for (int64_t i = 0; i < ir->n_ins; i++) live[i] = 0;

    for (int64_t i = 0; i < ir->n_ins; i++) {
        int64_t op = ir->ins[i * STRIDE];
        if (op == OP_STORE || op == OP_BR || op == OP_BR_COND || op == OP_RET) {
            live[i] = 1;
            wl[top++] = i;
        }
    }

    while (top > 0) {
        int64_t idx = wl[--top];
        int64_t o = idx * STRIDE;
        int64_t op = ir->ins[o];
        if (op == OP_COPY || op == OP_SHL_IMM || op == OP_RET || op == OP_BR_COND) {
            mark_use(ir, ir->ins[o + 3], live, wl, &top);
        } else if (op == OP_STORE) {
            mark_use(ir, ir->ins[o + 4], live, wl, &top);
        } else if (is_binop(op)) {
            mark_use(ir, ir->ins[o + 3], live, wl, &top);
            mark_use(ir, ir->ins[o + 4], live, wl, &top);
        } else if (op == OP_SEL) {
            mark_use(ir, ir->ins[o + 3], live, wl, &top);
            mark_use(ir, ir->ins[o + 4], live, wl, &top);
            mark_use(ir, ir->ins[o + 5], live, wl, &top);
        } else if (op == OP_PHI) {
            if (ir->blk_reach[ir->ins[o + 5]]) mark_use(ir, ir->ins[o + 3], live, wl, &top);
            if (ir->blk_reach[ir->ins[o + 6]]) mark_use(ir, ir->ins[o + 4], live, wl, &top);
        }
    }

    for (int64_t i = 0; i < ir->n_ins; i++) {
        int64_t o = i * STRIDE;
        if (ir->ins[o] != OP_DEAD && !live[i]) {
            ir->ins[o] = OP_DEAD;
            ir->dce_rem++;
        }
    }
}

static void record_use(int64_t id, int64_t pos, int64_t *last_use, int64_t n_ids) {
    if (id >= 0 && id < n_ids && pos > last_use[id]) last_use[id] = pos;
}

static void estimate_reg_pressure(const ShaderIR *ir, int64_t *out_live_ins,
                                  int64_t *out_peak, int64_t *out_span, int64_t *out_spills) {
    int64_t def_pos[MAX_IDS];
    int64_t last_use[MAX_IDS];
    int64_t blk_first[N_BLKS];
    int64_t blk_last[N_BLKS];
    int64_t delta[MAX_INS + 2];

    for (int64_t i = 0; i < ir->n_ids; i++) {
        def_pos[i] = -1;
        last_use[i] = -1;
    }
    for (int b = 0; b < N_BLKS; b++) {
        blk_first[b] = -1;
        blk_last[b] = -1;
    }

    int64_t pos = 0;
    for (int64_t i = 0; i < ir->n_ins; i++) {
        int64_t o = i * STRIDE;
        int64_t op = ir->ins[o];
        if (op == OP_DEAD) continue;
        int64_t blk = ir->ins[o + 1];
        if (blk_first[blk] < 0) blk_first[blk] = pos;
        blk_last[blk] = pos;
        int64_t res = ir->ins[o + 2];
        if (res >= 0) {
            def_pos[res] = pos;
            if (pos > last_use[res]) last_use[res] = pos;
        }
        if (op == OP_COPY || op == OP_SHL_IMM || op == OP_RET || op == OP_BR_COND) {
            record_use(ir->ins[o + 3], pos, last_use, ir->n_ids);
        } else if (op == OP_STORE) {
            record_use(ir->ins[o + 4], pos, last_use, ir->n_ids);
        } else if (is_binop(op)) {
            record_use(ir->ins[o + 3], pos, last_use, ir->n_ids);
            record_use(ir->ins[o + 4], pos, last_use, ir->n_ids);
        } else if (op == OP_SEL) {
            record_use(ir->ins[o + 3], pos, last_use, ir->n_ids);
            record_use(ir->ins[o + 4], pos, last_use, ir->n_ids);
            record_use(ir->ins[o + 5], pos, last_use, ir->n_ids);
        } else if (op == OP_PHI) {
            record_use(ir->ins[o + 3], pos, last_use, ir->n_ids);
            record_use(ir->ins[o + 4], pos, last_use, ir->n_ids);
        }
        pos++;
    }

    /* Extend live ranges across loop backedges (target block <= source block) */
    for (int b = 0; b < N_BLKS; b++) {
        if (!ir->blk_reach[b] || blk_last[b] < 0) continue;
        int64_t term = ir->blk_end[b] - 1;
        int64_t o = term * STRIDE;
        int64_t op = ir->ins[o];
        int64_t targets[2] = {-1, -1};
        if (op == OP_BR) targets[0] = ir->ins[o + 3];
        else if (op == OP_BR_COND) { targets[0] = ir->ins[o + 4]; targets[1] = ir->ins[o + 5]; }
        for (int ti = 0; ti < 2; ti++) {
            int64_t t = targets[ti];
            if (t >= 0 && t <= b && blk_first[t] >= 0) {
                int64_t hp = blk_first[t];
                int64_t lp = blk_last[b];
                for (int64_t id = 0; id < ir->n_ids; id++) {
                    if (def_pos[id] >= 0 && def_pos[id] <= hp && last_use[id] >= hp &&
                        last_use[id] < lp) {
                        last_use[id] = lp;
                    }
                }
            }
        }
    }

    for (int64_t k = 0; k <= pos + 1; k++) delta[k] = 0;
    int64_t span = 0;
    for (int64_t id = 0; id < ir->n_ids; id++) {
        if (def_pos[id] >= 0 && last_use[id] >= def_pos[id]) {
            delta[def_pos[id]]++;
            delta[last_use[id] + 1]--;
            span += (last_use[id] - def_pos[id] + 1);
        }
    }
    int64_t cur = 0, peak = 0;
    for (int64_t k = 0; k < pos; k++) {
        cur += delta[k];
        if (cur > peak) peak = cur;
    }
    *out_live_ins = pos;
    *out_peak = peak;
    *out_span = span;
    *out_spills = (peak > VGPR_LIMIT) ? (peak - VGPR_LIMIT) : 0;
}

static int check_def_live(const ShaderIR *ir, int64_t id) {
    if (id < 0 || id >= ir->n_ids) return 0;
    int64_t d = ir->id_def[id];
    return d >= 0 && d < ir->n_ins && ir->ins[d * STRIDE] != OP_DEAD;
}

static int verify_shader(const ShaderIR *ir, int64_t live_ins, int64_t peak) {
    if (!ir->blk_reach[0] || live_ins <= 0 || live_ins > ir->n_ins) return 0;
    if (peak < 0 || peak > ir->n_ids) return 0;
    for (int64_t i = 0; i < ir->n_ins; i++) {
        int64_t o = i * STRIDE;
        int64_t op = ir->ins[o];
        if (op == OP_DEAD) continue;
        if (!ir->blk_reach[ir->ins[o + 1]]) return 0;
        if (op == OP_COPY || op == OP_SHL_IMM || op == OP_RET || op == OP_BR_COND) {
            if (!check_def_live(ir, ir->ins[o + 3])) return 0;
        } else if (op == OP_STORE) {
            if (!check_def_live(ir, ir->ins[o + 4])) return 0;
        } else if (is_binop(op)) {
            if (!check_def_live(ir, ir->ins[o + 3]) || !check_def_live(ir, ir->ins[o + 4])) return 0;
        } else if (op == OP_SEL) {
            if (!check_def_live(ir, ir->ins[o + 3]) || !check_def_live(ir, ir->ins[o + 4]) ||
                !check_def_live(ir, ir->ins[o + 5])) return 0;
        } else if (op == OP_PHI) {
            if (ir->blk_reach[ir->ins[o + 5]] && !check_def_live(ir, ir->ins[o + 3])) return 0;
            if (ir->blk_reach[ir->ins[o + 6]] && !check_def_live(ir, ir->ins[o + 4])) return 0;
        }
    }
    return 1;
}

static Hash64 hash_shader(Hash64 h, const ShaderIR *ir, int64_t peak, int64_t span, int64_t spills) {
    for (int64_t i = 0; i < ir->n_ins; i++) {
        int64_t o = i * STRIDE;
        if (ir->ins[o] == OP_DEAD) continue;
        for (int k = 0; k < STRIDE; k++) {
            h = fnv64_u32(h, ir->ins[o + k]);
        }
    }
    h = fnv64_u32(h, peak);
    h = fnv64_u32(h, span);
    h = fnv64_u32(h, spills);
    return h;
}

static int parse_scale(int argc, char **argv) {
    int scale = 1;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            long v = strtol(argv[i + 1], NULL, 10);
            if (v >= 1 && v <= 64) return (int)v;
        }
    }
    if (argc > 1) {
        long v = strtol(argv[1], NULL, 10);
        if (v >= 1 && v <= 64) scale = (int)v;
    }
    return scale;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    int n_shaders = BASE_SHADERS * scale;

    Hash64 h = {3421674724U, 2216829733U};
    int64_t tot_blks = 0, tot_reach = 0, tot_dead = 0;
    int64_t tot_before = 0, tot_after = 0;
    int64_t tot_cp = 0, tot_af = 0, tot_dce = 0;
    int64_t max_vgpr = 0, tot_span = 0, tot_spills = 0;
    int64_t ok_cnt = 0;

    ShaderIR ir;
    for (int si = 0; si < n_shaders; si++) {
        int64_t seed0 = lcg_next((271828183LL + (int64_t)si * 104729LL + (int64_t)scale * 7919LL) &
                                 2147483647LL);
        gen_shader(&ir, seed0);
        tot_before += ir.n_ins;
        tot_blks += N_BLKS;

        for (int it = 0; it < 4; it++) {
            ir.changed = 0;
            pass_cfg_reach(&ir);
            pass_const_copy_prop(&ir);
            pass_alg_fold(&ir);
            if (!ir.changed) break;
        }
        pass_cfg_reach(&ir);
        pass_dce(&ir);

        int64_t live_ins = 0, peak = 0, span = 0, spills = 0;
        estimate_reg_pressure(&ir, &live_ins, &peak, &span, &spills);

        int64_t reach_cnt = 0;
        for (int b = 0; b < N_BLKS; b++) reach_cnt += ir.blk_reach[b];

        tot_reach += reach_cnt;
        tot_dead += ir.dead_blks;
        tot_after += live_ins;
        tot_cp += ir.const_prop;
        tot_af += ir.alg_fold;
        tot_dce += ir.dce_rem;
        if (peak > max_vgpr) max_vgpr = peak;
        tot_span += span;
        tot_spills += spills;
        ok_cnt += verify_shader(&ir, live_ins, peak);
        h = hash_shader(h, &ir, peak, span, spills);
    }

    int ok = (ok_cnt == n_shaders && tot_dead > 0 && tot_cp > 0 && tot_af > 0 && tot_dce > 0) ? 1 : 0;
    printf("vulkan_vroom_spirv_opt_pass scale=%d shaders=%d blocks=%lld reach=%lld dead_blks=%lld"
           " insns_before=%lld insns_after=%lld const_prop=%lld alg_fold=%lld dce=%lld"
           " peak_vgpr=%lld live_span=%lld spills=%lld ok=%d checksum=%08x%08x\n",
           scale, n_shaders, (long long)tot_blks, (long long)tot_reach, (long long)tot_dead,
           (long long)tot_before, (long long)tot_after, (long long)tot_cp, (long long)tot_af,
           (long long)tot_dce, (long long)max_vgpr, (long long)tot_span, (long long)tot_spills,
           ok, h.hi, h.lo);
    return ok ? 0 : 1;
}
