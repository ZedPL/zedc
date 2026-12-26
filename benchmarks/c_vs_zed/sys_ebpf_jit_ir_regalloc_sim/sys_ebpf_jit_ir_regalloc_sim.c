/*
 * eBPF-Style JIT SSA IR Liveness, Linear-Scan Register Allocator & Register-VM
 * Simulator (C99 Reference).
 *
 * Deterministic 4-stage pipeline over procedurally generated SSA IR programs:
 *   1. Procedural SSA IR generator with high virtual-register pressure
 *      (32..48 vregs > K=8 physical regs), forward diamond branches, and
 *      counted backward loops.
 *   2. Iterative backward bitset dataflow liveness analysis (live_in/live_out)
 *      and live-interval extraction [start, end].
 *   3. Poletto-Sarkar linear-scan register allocation over K=8 physical regs
 *      (r0..r7) with farthest-end spill eviction and scratch regs (r8, r9).
 *   4. Spill/reload IR rewriting with branch-target remapping, followed by
 *      physical-register VM execution and virtual-VM equivalence verification.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define BASE_ROUNDS 200
#define PROGS_PER_ROUND 8
#define PKTS_PER_PROG 160
#define K_REGS 8
#define NUM_PHYS_REGS 10
#define SCRATCH_R0 8
#define SCRATCH_R1 9
#define MAX_VREGS 64
#define MAX_SPILLS 64
#define CTX_WORDS 16
#define MAX_VIRT_INSNS 160
#define MAX_PHYS_INSNS 512
#define MAX_VM_STEPS 4096
#define INSN_STRIDE 4
#define MASK32 UINT64_C(0xFFFFFFFF)

enum {
    OP_CONST = 0,
    OP_LDCTX = 1,
    OP_ADD = 2,
    OP_SUB = 3,
    OP_XOR = 4,
    OP_AND = 5,
    OP_OR = 6,
    OP_MUL = 7,
    OP_SHL = 8,
    OP_SHR = 9,
    OP_ADDI = 10,
    OP_XORI = 11,
    OP_CMOV = 12,
    OP_BR_LT = 13,
    OP_JMP = 14,
    OP_RET = 15,
    OP_RELOAD = 16,
    OP_SPILL = 17
};

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Fnv64;

static uint32_t xorshift32(uint32_t s) {
    uint32_t x = (s == 0u) ? 2463534242u : s;
    x ^= (x << 13);
    x ^= (x >> 17);
    x ^= (x << 5);
    return x;
}

static Fnv64 fnv64_u32(Fnv64 h, uint32_t v) {
    for (int k = 0; k < 4; k++) {
        uint64_t xlo = (uint64_t)(h.lo ^ ((v >> (k * 8)) & 255u));
        uint64_t tlo = xlo * UINT64_C(435);
        uint64_t nhi = ((uint64_t)h.hi * UINT64_C(435) + xlo * UINT64_C(256) + (tlo >> 32)) & MASK32;
        h.hi = (uint32_t)nhi;
        h.lo = (uint32_t)(tlo & MASK32);
    }
    return h;
}

static int op_has_dst(int op) {
    return (op <= OP_CMOV) || (op == OP_RELOAD);
}

static int op_has_src1(int op) {
    return (op >= OP_ADD && op <= OP_CMOV) || op == OP_BR_LT || op == OP_RET || op == OP_SPILL;
}

static int op_has_src2(int op) {
    return (op >= OP_ADD && op <= OP_MUL) || op == OP_CMOV || op == OP_BR_LT;
}

static void emit_op(int32_t *code, int *n, int op, int dst, int s1, int s2) {
    int b = (*n) * INSN_STRIDE;
    code[b] = op;
    code[b + 1] = dst;
    code[b + 2] = s1;
    code[b + 3] = s2;
    *n = (*n) + 1;
}

static int gen_ssa_prog(int32_t *code, uint32_t seed, int *out_nvregs) {
    uint32_t rng = xorshift32(seed);
    int n = 0;
    int nv = 0;
    int base_v = 12 + (int)(rng & 3u);
    int loop_iters = 4 + (int)((rng >> 2) & 3u);
    int tail_ops = 14 + (int)((rng >> 4) & 7u);

    /* Phase 1: Seed initial virtual registers from context and constants. */
    for (int i = 0; i < base_v; i++) {
        rng = xorshift32(rng);
        if ((i & 3) == 3) {
            emit_op(code, &n, OP_CONST, nv, 0, (int)(rng & 65535u));
        } else {
            emit_op(code, &n, OP_LDCTX, nv, 0, (int)(rng & 15u));
        }
        nv++;
    }

    /* Phase 2: High-pressure arithmetic DAG (overlapping live ranges). */
    int dag_ops = 14 + (int)(rng & 7u);
    for (int i = 0; i < dag_ops && nv < 40; i++) {
        rng = xorshift32(rng);
        int op = OP_ADD + (int)(rng % 11u);
        int s1 = (int)((rng >> 4) % (uint32_t)nv);
        int s2 = (op == OP_SHL || op == OP_SHR)
            ? (int)((rng >> 12) & 7u)
            : ((op == OP_ADDI || op == OP_XORI)
                ? (int)((rng >> 12) & 4095u)
                : (int)((rng >> 12) % (uint32_t)nv));
        emit_op(code, &n, op, nv, s1, s2);
        nv++;
    }

    /* Phase 3: Forward diamond branch (if v_a < v_b) merging into v_merge. */
    int v_merge = nv++;
    int v_a = (int)(rng % (uint32_t)(nv - 1));
    rng = xorshift32(rng);
    int v_b = (int)(rng % (uint32_t)(nv - 1));
    emit_op(code, &n, OP_CONST, v_merge, 0, 0);
    int br_pc = n;
    emit_op(code, &n, OP_BR_LT, 0, v_a, v_b);
    /* False path */
    int v_f1 = nv++;
    int s_f1 = (int)((rng >> 5) % (uint32_t)base_v);
    emit_op(code, &n, OP_XOR, v_f1, v_a, s_f1);
    emit_op(code, &n, OP_ADDI, v_merge, v_f1, (int)((rng >> 9) & 1023u));
    int jmp_pc = n;
    emit_op(code, &n, OP_JMP, 0, 0, 0);
    /* True path */
    int true_pc = n;
    int v_t1 = nv++;
    int s_t1 = (int)((rng >> 11) % (uint32_t)base_v);
    emit_op(code, &n, OP_ADD, v_t1, v_b, s_t1);
    emit_op(code, &n, OP_XORI, v_merge, v_t1, (int)((rng >> 15) & 1023u));
    int join_pc = n;
    code[br_pc * INSN_STRIDE + 1] = true_pc;
    code[jmp_pc * INSN_STRIDE + 3] = join_pc;

    /* Phase 4: Counted backward loop with cross-iteration live values. */
    int v_idx = nv++;
    int v_lim = nv++;
    int v_acc = nv++;
    emit_op(code, &n, OP_CONST, v_idx, 0, 0);
    emit_op(code, &n, OP_CONST, v_lim, 0, loop_iters);
    emit_op(code, &n, OP_XOR, v_acc, v_merge, 0);
    int loop_hdr = n;
    int v_lt1 = nv++;
    int v_lt2 = nv++;
    int tap0 = (int)(rng % (uint32_t)base_v);
    int tap1 = (int)((rng >> 7) % (uint32_t)base_v);
    emit_op(code, &n, OP_ADD, v_lt1, v_acc, tap0);
    emit_op(code, &n, OP_MUL, v_lt2, v_lt1, tap1);
    emit_op(code, &n, OP_XOR, v_acc, v_acc, v_lt2);
    emit_op(code, &n, OP_ADDI, v_idx, v_idx, 1);
    emit_op(code, &n, OP_BR_LT, loop_hdr, v_idx, v_lim);

    /* Phase 5: Post-loop reduction touching earlier vregs (forces long spans). */
    int cur = v_acc;
    for (int i = 0; i < tail_ops && nv < MAX_VREGS - 1 && n < MAX_VIRT_INSNS - 2; i++) {
        rng = xorshift32(rng);
        int tap = (int)(rng % (uint32_t)(nv - 1));
        int op = ((i & 3) == 0) ? OP_ADD : (((i & 3) == 1) ? OP_XOR : (((i & 3) == 2) ? OP_SUB : OP_CMOV));
        emit_op(code, &n, op, nv, cur, tap);
        cur = nv;
        nv++;
    }
    emit_op(code, &n, OP_RET, 0, cur, 0);
    *out_nvregs = nv;
    return n;
}

typedef struct {
    int live_iters;
    int intervals;
    int reg_assigned;
    int spilled;
    int reloads;
    int stores;
    int phys_len;
} AllocStats;

static int compute_liveness(
    const int32_t *code,
    int n,
    int nv,
    uint32_t *in_lo,
    uint32_t *in_hi,
    uint32_t *out_lo,
    uint32_t *out_hi,
    int32_t *iv_start,
    int32_t *iv_end
) {
    uint32_t use_lo[MAX_VIRT_INSNS];
    uint32_t use_hi[MAX_VIRT_INSNS];
    uint32_t def_lo[MAX_VIRT_INSNS];
    uint32_t def_hi[MAX_VIRT_INSNS];
    int succ0[MAX_VIRT_INSNS];
    int succ1[MAX_VIRT_INSNS];

    for (int pc = 0; pc < n; pc++) {
        int b = pc * INSN_STRIDE;
        int op = code[b];
        int dst = code[b + 1];
        int s1 = code[b + 2];
        int s2 = code[b + 3];
        uint32_t ul = 0u, uh = 0u, dl = 0u, dh = 0u;
        if (op_has_src1(op)) {
            if (s1 < 32) ul |= (1u << s1);
            else uh |= (1u << (s1 - 32));
        }
        if (op_has_src2(op)) {
            if (s2 < 32) ul |= (1u << s2);
            else uh |= (1u << (s2 - 32));
        }
        if (op_has_dst(op)) {
            if (dst < 32) dl |= (1u << dst);
            else dh |= (1u << (dst - 32));
        }
        use_lo[pc] = ul;
        use_hi[pc] = uh;
        def_lo[pc] = dl;
        def_hi[pc] = dh;
        in_lo[pc] = 0u;
        in_hi[pc] = 0u;
        out_lo[pc] = 0u;
        out_hi[pc] = 0u;

        if (op == OP_RET) {
            succ0[pc] = -1;
            succ1[pc] = -1;
        } else if (op == OP_JMP) {
            succ0[pc] = s2;
            succ1[pc] = -1;
        } else if (op == OP_BR_LT) {
            succ0[pc] = pc + 1;
            succ1[pc] = dst;
        } else {
            succ0[pc] = (pc + 1 < n) ? (pc + 1) : -1;
            succ1[pc] = -1;
        }
    }

    int iters = 0;
    int changed = 1;
    while (changed && iters < 64) {
        changed = 0;
        iters++;
        for (int pc = n - 1; pc >= 0; pc--) {
            uint32_t ol = 0u, oh = 0u;
            if (succ0[pc] >= 0) {
                ol |= in_lo[succ0[pc]];
                oh |= in_hi[succ0[pc]];
            }
            if (succ1[pc] >= 0) {
                ol |= in_lo[succ1[pc]];
                oh |= in_hi[succ1[pc]];
            }
            uint32_t nl = use_lo[pc] | (ol & (~def_lo[pc]));
            uint32_t nh = use_hi[pc] | (oh & (~def_hi[pc]));
            if (ol != out_lo[pc] || oh != out_hi[pc] || nl != in_lo[pc] || nh != in_hi[pc]) {
                out_lo[pc] = ol;
                out_hi[pc] = oh;
                in_lo[pc] = nl;
                in_hi[pc] = nh;
                changed = 1;
            }
        }
    }

    for (int v = 0; v < nv; v++) {
        iv_start[v] = n;
        iv_end[v] = -1;
    }
    for (int pc = 0; pc < n; pc++) {
        uint32_t ml = in_lo[pc] | out_lo[pc] | def_lo[pc] | use_lo[pc];
        uint32_t mh = in_hi[pc] | out_hi[pc] | def_hi[pc] | use_hi[pc];
        for (int v = 0; v < nv; v++) {
            int live = (v < 32) ? (int)((ml >> v) & 1u) : (int)((mh >> (v - 32)) & 1u);
            if (live) {
                if (pc < iv_start[v]) iv_start[v] = pc;
                if (pc > iv_end[v]) iv_end[v] = pc;
            }
        }
    }
    return iters;
}

static void insert_active_sorted(int32_t *active, int *act_len, const int32_t *iv_end, int v) {
    int pos = *act_len;
    while (pos > 0 && iv_end[active[pos - 1]] > iv_end[v]) {
        active[pos] = active[pos - 1];
        pos--;
    }
    active[pos] = v;
    *act_len = (*act_len) + 1;
}

static void linear_scan_alloc(
    int nv,
    const int32_t *iv_start,
    const int32_t *iv_end,
    int32_t *v_phys,
    int32_t *v_spill,
    int *out_intervals,
    int *out_reg_assigned,
    int *out_spilled
) {
    int32_t order[MAX_VREGS];
    int ord_len = 0;
    for (int v = 0; v < nv; v++) {
        v_phys[v] = -1;
        v_spill[v] = -1;
        if (iv_end[v] >= iv_start[v]) {
            int pos = ord_len;
            while (pos > 0 && (iv_start[order[pos - 1]] > iv_start[v]
                || (iv_start[order[pos - 1]] == iv_start[v] && order[pos - 1] > v))) {
                order[pos] = order[pos - 1];
                pos--;
            }
            order[pos] = v;
            ord_len++;
        }
    }

    int32_t active[K_REGS + 1];
    int act_len = 0;
    uint32_t free_mask = (1u << K_REGS) - 1u;
    int next_spill = 0;

    for (int idx = 0; idx < ord_len; idx++) {
        int v = order[idx];
        int vs = iv_start[v];

        /* Expire intervals with end < vs. */
        int keep = 0;
        for (int a = 0; a < act_len; a++) {
            int av = active[a];
            if (iv_end[av] < vs) {
                free_mask |= (1u << v_phys[av]);
            } else {
                active[keep++] = av;
            }
        }
        act_len = keep;

        if (free_mask != 0u) {
            int r = 0;
            while (((free_mask >> r) & 1u) == 0u) r++;
            free_mask &= ~(1u << r);
            v_phys[v] = r;
            insert_active_sorted(active, &act_len, iv_end, v);
        } else {
            int cand = active[act_len - 1];
            if (iv_end[cand] > iv_end[v]) {
                int r = v_phys[cand];
                v_phys[cand] = -1;
                v_spill[cand] = next_spill++;
                act_len--;
                v_phys[v] = r;
                insert_active_sorted(active, &act_len, iv_end, v);
            } else {
                v_spill[v] = next_spill++;
            }
        }
    }

    int ra = 0, sp = 0;
    for (int v = 0; v < nv; v++) {
        if (v_phys[v] >= 0) ra++;
        if (v_spill[v] >= 0) sp++;
    }
    *out_intervals = ord_len;
    *out_reg_assigned = ra;
    *out_spilled = sp;
}

static int rewrite_spills(
    const int32_t *vcode,
    int n,
    const int32_t *v_phys,
    const int32_t *v_spill,
    int32_t *pcode,
    int *out_reloads,
    int *out_stores
) {
    int32_t pc_map[MAX_VIRT_INSNS];
    int out_n = 0;
    int reloads = 0;
    int stores = 0;

    for (int pc = 0; pc < n; pc++) {
        pc_map[pc] = out_n;
        int b = pc * INSN_STRIDE;
        int op = vcode[b];
        int dst = vcode[b + 1];
        int s1 = vcode[b + 2];
        int s2 = vcode[b + 3];

        int p_s1 = s1;
        if (op_has_src1(op)) {
            if (v_phys[s1] >= 0) {
                p_s1 = v_phys[s1];
            } else {
                emit_op(pcode, &out_n, OP_RELOAD, SCRATCH_R0, 0, v_spill[s1]);
                p_s1 = SCRATCH_R0;
                reloads++;
            }
        }

        int p_s2 = s2;
        if (op_has_src2(op)) {
            if (v_phys[s2] >= 0) {
                p_s2 = v_phys[s2];
            } else {
                emit_op(pcode, &out_n, OP_RELOAD, SCRATCH_R1, 0, v_spill[s2]);
                p_s2 = SCRATCH_R1;
                reloads++;
            }
        }

        int p_dst = dst;
        int need_store = 0;
        int store_slot = 0;
        if (op_has_dst(op)) {
            if (v_phys[dst] >= 0) {
                p_dst = v_phys[dst];
            } else {
                p_dst = SCRATCH_R0;
                need_store = 1;
                store_slot = v_spill[dst];
            }
        }

        emit_op(pcode, &out_n, op, p_dst, p_s1, p_s2);
        if (need_store) {
            emit_op(pcode, &out_n, OP_SPILL, 0, SCRATCH_R0, store_slot);
            stores++;
        }
    }

    for (int pc = 0; pc < out_n; pc++) {
        int b = pc * INSN_STRIDE;
        int op = pcode[b];
        if (op == OP_BR_LT) {
            pcode[b + 1] = pc_map[pcode[b + 1]];
        } else if (op == OP_JMP) {
            pcode[b + 3] = pc_map[pcode[b + 3]];
        }
    }

    *out_reloads = reloads;
    *out_stores = stores;
    return out_n;
}

static uint32_t exec_vm(
    const int32_t *code,
    int n,
    const uint32_t *ctx,
    int num_regs,
    int *out_steps
) {
    uint32_t regs[MAX_VREGS];
    uint32_t spills[MAX_SPILLS];
    for (int i = 0; i < num_regs; i++) regs[i] = 0u;
    for (int i = 0; i < MAX_SPILLS; i++) spills[i] = 0u;

    int pc = 0;
    int steps = 0;
    uint32_t ret_val = 0u;

    while (pc >= 0 && pc < n && steps < MAX_VM_STEPS) {
        int b = pc * INSN_STRIDE;
        int op = code[b];
        int dst = code[b + 1];
        int s1 = code[b + 2];
        int s2 = code[b + 3];
        steps++;

        if (op == OP_CONST) {
            regs[dst] = (uint32_t)s2;
            pc++;
        } else if (op == OP_LDCTX) {
            regs[dst] = ctx[s2 & 15];
            pc++;
        } else if (op == OP_ADD) {
            regs[dst] = (uint32_t)(((uint64_t)regs[s1] + (uint64_t)regs[s2]) & MASK32);
            pc++;
        } else if (op == OP_SUB) {
            regs[dst] = (uint32_t)(((uint64_t)regs[s1] + UINT64_C(4294967296) - (uint64_t)regs[s2]) & MASK32);
            pc++;
        } else if (op == OP_XOR) {
            regs[dst] = regs[s1] ^ regs[s2];
            pc++;
        } else if (op == OP_AND) {
            regs[dst] = regs[s1] & regs[s2];
            pc++;
        } else if (op == OP_OR) {
            regs[dst] = regs[s1] | regs[s2];
            pc++;
        } else if (op == OP_MUL) {
            uint64_t a = (uint64_t)(regs[s1] & 65535u);
            uint64_t c = (uint64_t)((regs[s2] & 65535u) | 1u);
            regs[dst] = (uint32_t)((a * c) & MASK32);
            pc++;
        } else if (op == OP_SHL) {
            regs[dst] = (uint32_t)(((uint64_t)regs[s1] << (s2 & 7)) & MASK32);
            pc++;
        } else if (op == OP_SHR) {
            regs[dst] = regs[s1] >> (s2 & 7);
            pc++;
        } else if (op == OP_ADDI) {
            regs[dst] = (uint32_t)(((uint64_t)regs[s1] + (uint64_t)s2) & MASK32);
            pc++;
        } else if (op == OP_XORI) {
            regs[dst] = regs[s1] ^ (uint32_t)s2;
            pc++;
        } else if (op == OP_CMOV) {
            regs[dst] = (((regs[s1] ^ regs[s2]) & 1u) != 0u) ? regs[s1] : regs[s2];
            pc++;
        } else if (op == OP_BR_LT) {
            pc = (regs[s1] < regs[s2]) ? dst : (pc + 1);
        } else if (op == OP_JMP) {
            pc = s2;
        } else if (op == OP_RELOAD) {
            regs[dst] = spills[s2];
            pc++;
        } else if (op == OP_SPILL) {
            spills[s2] = regs[s1];
            pc++;
        } else {
            ret_val = regs[s1];
            break;
        }
    }

    *out_steps = steps;
    return ret_val;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || s[0] == '\0') return def_val;
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9') return def_val;
        acc = acc * 10 + (s[i] - '0');
        if (acc > 1000000) return def_val;
    }
    return (acc > 0) ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int rounds = scale * BASE_ROUNDS;

    int32_t vcode[MAX_VIRT_INSNS * INSN_STRIDE];
    int32_t pcode[MAX_PHYS_INSNS * INSN_STRIDE];
    uint32_t in_lo[MAX_VIRT_INSNS], in_hi[MAX_VIRT_INSNS];
    uint32_t out_lo[MAX_VIRT_INSNS], out_hi[MAX_VIRT_INSNS];
    int32_t iv_start[MAX_VREGS], iv_end[MAX_VREGS];
    int32_t v_phys[MAX_VREGS], v_spill[MAX_VREGS];
    uint32_t ctx[CTX_WORDS];

    Fnv64 alloc_chk = { 3421674724u, 2216829733u };
    Fnv64 vm_chk = { 3421674724u, 2216829733u };

    int64_t tot_progs = 0;
    int64_t tot_liters = 0;
    int64_t tot_intervals = 0;
    int64_t tot_ra = 0;
    int64_t tot_sp = 0;
    int64_t tot_rl = 0;
    int64_t tot_st = 0;
    int64_t tot_pinsns = 0;
    int64_t tot_vchecks = 0;
    int64_t tot_mismatches = 0;

    uint32_t pkt_rng = 0x9E3779B9u;

    for (int r = 0; r < rounds; r++) {
        for (int p = 0; p < PROGS_PER_ROUND; p++) {
            uint32_t pseed = (uint32_t)(r * 1315423911u + p * 2654435761u + 0x517CC1B7u);
            int nv = 0;
            int vn = gen_ssa_prog(vcode, pseed, &nv);

            int liters = compute_liveness(vcode, vn, nv, in_lo, in_hi, out_lo, out_hi, iv_start, iv_end);

            int iv_cnt = 0, ra = 0, sp = 0;
            linear_scan_alloc(nv, iv_start, iv_end, v_phys, v_spill, &iv_cnt, &ra, &sp);

            int rl = 0, st = 0;
            int pn = rewrite_spills(vcode, vn, v_phys, v_spill, pcode, &rl, &st);

            AllocStats as = { liters, iv_cnt, ra, sp, rl, st, pn };
            alloc_chk = fnv64_u32(alloc_chk, (uint32_t)as.live_iters);
            alloc_chk = fnv64_u32(alloc_chk, (uint32_t)as.phys_len);
            for (int v = 0; v < nv; v++) {
                uint32_t packed = (uint32_t)((iv_start[v] & 255)
                    | ((iv_end[v] & 255) << 8)
                    | (((v_phys[v] + 1) & 15) << 16)
                    | (((v_spill[v] + 1) & 255) << 20));
                alloc_chk = fnv64_u32(alloc_chk, packed);
            }

            tot_progs++;
            tot_liters += as.live_iters;
            tot_intervals += as.intervals;
            tot_ra += as.reg_assigned;
            tot_sp += as.spilled;
            tot_rl += as.reloads;
            tot_st += as.stores;

            for (int k = 0; k < PKTS_PER_PROG; k++) {
                for (int w = 0; w < CTX_WORDS; w++) {
                    pkt_rng = xorshift32(pkt_rng);
                    ctx[w] = pkt_rng;
                }
                int psteps = 0;
                uint32_t pval = exec_vm(pcode, pn, ctx, NUM_PHYS_REGS, &psteps);
                tot_pinsns += psteps;
                vm_chk = fnv64_u32(vm_chk, pval);
                vm_chk = fnv64_u32(vm_chk, (uint32_t)psteps);

                if ((k & 15) == 0) {
                    int vsteps = 0;
                    uint32_t vval = exec_vm(vcode, vn, ctx, nv, &vsteps);
                    tot_vchecks++;
                    if (vval != pval) tot_mismatches++;
                }
            }
        }
    }

    printf("sys_ebpf_jit_ir_regalloc_sim scale=%d rounds=%d progs=%lld k=%d\n",
        scale, rounds, (long long)tot_progs, K_REGS);
    printf("regalloc liveness_iters=%lld intervals=%lld reg_assigned=%lld spilled=%lld reloads=%lld stores=%lld fnv64=%08x%08x\n",
        (long long)tot_liters, (long long)tot_intervals, (long long)tot_ra,
        (long long)tot_sp, (long long)tot_rl, (long long)tot_st,
        alloc_chk.hi, alloc_chk.lo);
    printf("vm_exec phys_insns=%lld virt_checks=%lld mismatches=%lld fnv64=%08x%08x\n",
        (long long)tot_pinsns, (long long)tot_vchecks, (long long)tot_mismatches,
        vm_chk.hi, vm_chk.lo);
    return 0;
}
