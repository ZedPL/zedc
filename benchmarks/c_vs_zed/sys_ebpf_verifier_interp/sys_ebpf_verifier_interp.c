/*
 * eBPF-Style 64-Bit Register Bytecode Abstract-Interpretation Verifier & VM Interpreter
 * Benchmark (C99 Reference).
 *
 * Implements a self-contained, deterministic 27-opcode eBPF-style 64-bit register ISA:
 *   1. Deterministic program generator producing 5 valid program archetypes (packet filter,
 *      map aggregator with null-check narrowing, unrolled packet hash, diamond policy DAG,
 *      stack-spill arithmetic pipeline) plus 7 fault-injected invalid programs.
 *   2. Two-pass eBPF Verifier:
 *      - Pass A: Structural validation + iterative 3-color DFS CFG/DAG cycle rejection.
 *      - Pass B: Path-sensitive abstract interpretation tracking register types (NOT_INIT,
 *        SCALAR, PTR_TO_CTX, PTR_TO_STACK, PTR_TO_MAP_VAL, PTR_TO_MAP_OR_NULL), signed
 *        interval bounds [smin, smax], stack slot initialization, null-check promotion,
 *        division-by-zero safety, memory bounds/alignment, and DAG state subsumption pruning.
 *   3. Tight 64-bit register VM interpreter executing every verified-safe program across a
 *      deterministic batch of synthetic network packets and persistent map memory.
 *
 * Emits 100% bit-identical deterministic stdout matching sys_ebpf_verifier_interp.zed.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    BASE_ROUNDS = 48,
    PROGS_PER_ROUND = 16,
    PKTS_PER_PROG = 768,

    NUM_REGS = 11,
    CTX_WORDS = 64,
    CTX_BYTES = 256,
    STACK_SLOTS = 32,
    STACK_BYTES = 256,
    MAP_ENTRIES = 64,
    MAP_VAL_SLOTS = 8,
    MAP_VAL_BYTES = 64,

    MAX_INSNS = 256,
    MAX_WS = 256,
    MAX_VERIFY_STEPS = 4096,

    STATE_STACK_OFF = 33,
    STATE_PC_OFF = 65,
    STATE_STRIDE = 66,

    REG_NOT_INIT = 0,
    REG_SCALAR = 1,
    REG_PTR_CTX = 2,
    REG_PTR_STACK = 3,
    REG_PTR_MAP_VAL = 4,
    REG_PTR_MAP_OR_NULL = 5,

    VER_OK = 0,
    VER_ERR_BAD_INSN = 1,
    VER_ERR_CYCLE = 2,
    VER_ERR_FALLTHROUGH = 3,
    VER_ERR_UNINIT_REG = 4,
    VER_ERR_BAD_PTR_ALU = 5,
    VER_ERR_DIV_ZERO = 6,
    VER_ERR_OOB_MEM = 7,
    VER_ERR_UNINIT_STACK = 8,
    VER_ERR_STATE_LIMIT = 9,

    OP_MOV_IMM = 0,
    OP_ADD_IMM = 1,
    OP_SUB_IMM = 2,
    OP_MUL_IMM = 3,
    OP_AND_IMM = 4,
    OP_OR_IMM = 5,
    OP_XOR_IMM = 6,
    OP_LSH_IMM = 7,
    OP_RSH_IMM = 8,
    OP_MOV_REG = 9,
    OP_ADD_REG = 10,
    OP_SUB_REG = 11,
    OP_MUL_REG = 12,
    OP_DIV_REG = 13,
    OP_MOD_REG = 14,
    OP_XOR_REG = 15,
    OP_LDX_W = 16,
    OP_LDX_DW = 17,
    OP_STX_DW = 18,
    OP_JA = 19,
    OP_JEQ_IMM = 20,
    OP_JNE_IMM = 21,
    OP_JGT_IMM = 22,
    OP_JLT_IMM = 23,
    OP_JGT_REG = 24,
    OP_CALL = 25,
    OP_EXIT = 26
};

static const int64_t MASK24 = 16777215LL;
static const int64_t MASK32 = 4294967295LL;
static const int64_t MASK48 = 281474976710655LL;
static const int64_t SBOUND = 1000000000000LL;
static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

static inline int64_t clamp_s(int64_t x) {
    if (x < -SBOUND) return -SBOUND;
    if (x > SBOUND) return SBOUND;
    return x;
}

static inline int64_t min_i(int64_t a, int64_t b) { return a < b ? a : b; }
static inline int64_t max_i(int64_t a, int64_t b) { return a > b ? a : b; }

static inline int64_t xorshift32(int64_t s) {
    int64_t x = s & MASK32;
    if (x == 0) x = 2463534242LL;
    x = (x ^ ((x << 13) & MASK32)) & MASK32;
    x = (x ^ (x >> 17)) & MASK32;
    x = (x ^ ((x << 5) & MASK32)) & MASK32;
    return x;
}

static inline uint64_t fnv64_u32(uint64_t h, int64_t v) {
    uint32_t u = (uint32_t)((uint64_t)v & 0xFFFFFFFFULL);
    for (int k = 0; k < 4; k++) {
        h = (h ^ (uint64_t)((u >> (k * 8)) & 0xFFu)) * FNV64_PRIME;
    }
    return h;
}

static inline int emit_insn(int64_t *code, int len, int64_t op, int64_t dst, int64_t src, int64_t imm) {
    int base = len * 4;
    code[base] = op;
    code[base + 1] = dst;
    code[base + 2] = src;
    code[base + 3] = imm;
    return len + 1;
}

static int gen_pkt_filter(int64_t *code, int64_t seed) {
    int n = 0;
    int64_t s1 = xorshift32(seed);
    int64_t s2 = xorshift32(s1);
    int64_t port_lim = 1024 + (s1 & 4095);
    int64_t mask_k = 255 + ((s2 & 15) << 4);
    int64_t off_a = (s1 & 7) * 4;
    int64_t off_b = 32 + ((s2 & 7) * 4);

    n = emit_insn(code, n, OP_LDX_W, 2, 1, off_a);
    n = emit_insn(code, n, OP_LDX_W, 3, 1, off_b);
    n = emit_insn(code, n, OP_MOV_REG, 4, 2, 0);
    n = emit_insn(code, n, OP_AND_IMM, 4, 0, 15);
    n = emit_insn(code, n, OP_LSH_IMM, 4, 0, 2);
    n = emit_insn(code, n, OP_MOV_REG, 5, 1, 0);
    n = emit_insn(code, n, OP_ADD_REG, 5, 4, 0);
    n = emit_insn(code, n, OP_LDX_W, 6, 5, 64);
    n = emit_insn(code, n, OP_LDX_W, 7, 5, 128);

    n = emit_insn(code, n, OP_MOV_REG, 8, 2, 0);
    n = emit_insn(code, n, OP_AND_IMM, 8, 0, 65535);
    n = emit_insn(code, n, OP_JGT_IMM, 8, 5, port_lim);
    n = emit_insn(code, n, OP_XOR_REG, 6, 7, 0);
    n = emit_insn(code, n, OP_ADD_IMM, 6, 0, mask_k);
    n = emit_insn(code, n, OP_RSH_IMM, 6, 0, 3);
    n = emit_insn(code, n, OP_MOV_REG, 0, 6, 0);
    n = emit_insn(code, n, OP_JA, 0, 0, 6);

    n = emit_insn(code, n, OP_MOV_REG, 9, 1, 0);
    n = emit_insn(code, n, OP_MOV_REG, 1, 6, 0);
    n = emit_insn(code, n, OP_MOV_REG, 2, 3, 0);
    n = emit_insn(code, n, OP_CALL, 0, 0, 2);
    n = emit_insn(code, n, OP_XOR_REG, 0, 7, 0);
    n = emit_insn(code, n, OP_AND_IMM, 0, 0, MASK32);

    n = emit_insn(code, n, OP_MOV_REG, 4, 0, 0);
    n = emit_insn(code, n, OP_AND_IMM, 4, 0, 3);
    n = emit_insn(code, n, OP_JEQ_IMM, 4, 2, 0);
    n = emit_insn(code, n, OP_OR_IMM, 0, 0, 1);
    n = emit_insn(code, n, OP_EXIT, 0, 0, 0);
    n = emit_insn(code, n, OP_AND_IMM, 0, 0, MASK24);
    n = emit_insn(code, n, OP_EXIT, 0, 0, 0);
    return n;
}

static int gen_map_agg(int64_t *code, int64_t seed) {
    int n = 0;
    int64_t s1 = xorshift32(seed);
    int64_t slot_off = (s1 & 3) * 8;
    int64_t pkt_off = ((s1 >> 4) & 15) * 4;
    int64_t add_k = 17 + (s1 & 127);

    n = emit_insn(code, n, OP_MOV_REG, 6, 1, 0);
    n = emit_insn(code, n, OP_LDX_W, 7, 6, pkt_off);
    n = emit_insn(code, n, OP_LDX_W, 8, 6, pkt_off + 64);
    n = emit_insn(code, n, OP_MOV_REG, 1, 7, 0);
    n = emit_insn(code, n, OP_XOR_REG, 1, 8, 0);
    n = emit_insn(code, n, OP_AND_IMM, 1, 0, 63);
    n = emit_insn(code, n, OP_CALL, 0, 0, 1);

    n = emit_insn(code, n, OP_JEQ_IMM, 0, 12, 0);
    n = emit_insn(code, n, OP_LDX_DW, 2, 0, slot_off);
    n = emit_insn(code, n, OP_ADD_IMM, 2, 0, 1);
    n = emit_insn(code, n, OP_STX_DW, 0, 2, slot_off);
    n = emit_insn(code, n, OP_LDX_DW, 3, 0, slot_off + 32);
    n = emit_insn(code, n, OP_ADD_REG, 3, 7, 0);
    n = emit_insn(code, n, OP_AND_IMM, 3, 0, MASK32);
    n = emit_insn(code, n, OP_STX_DW, 10, 3, -8);
    n = emit_insn(code, n, OP_LDX_DW, 4, 10, -8);
    n = emit_insn(code, n, OP_XOR_REG, 4, 8, 0);
    n = emit_insn(code, n, OP_STX_DW, 0, 4, slot_off + 32);
    n = emit_insn(code, n, OP_MOV_REG, 0, 4, 0);
    n = emit_insn(code, n, OP_EXIT, 0, 0, 0);

    n = emit_insn(code, n, OP_MOV_REG, 0, 7, 0);
    n = emit_insn(code, n, OP_ADD_IMM, 0, 0, add_k);
    n = emit_insn(code, n, OP_XOR_REG, 0, 8, 0);
    n = emit_insn(code, n, OP_EXIT, 0, 0, 0);
    return n;
}

static int gen_pkt_hash(int64_t *code, int64_t seed) {
    int n = 0;
    int64_t s1 = xorshift32(seed);
    int64_t mul_k = 2654435 + (s1 & 4095);
    int64_t base_off = (s1 & 7) * 4;

    n = emit_insn(code, n, OP_MOV_REG, 6, 1, 0);
    n = emit_insn(code, n, OP_MOV_IMM, 7, 0, 2166136261LL);
    for (int k = 0; k < 6; k++) {
        int64_t off = base_off + k * 32;
        n = emit_insn(code, n, OP_LDX_W, 2, 6, off);
        n = emit_insn(code, n, OP_XOR_REG, 7, 2, 0);
        n = emit_insn(code, n, OP_MUL_IMM, 7, 0, mul_k + k * 13);
        n = emit_insn(code, n, OP_AND_IMM, 7, 0, MASK32);
        n = emit_insn(code, n, OP_MOV_REG, 3, 7, 0);
        n = emit_insn(code, n, OP_RSH_IMM, 3, 0, 11);
        n = emit_insn(code, n, OP_XOR_REG, 7, 3, 0);
    }
    n = emit_insn(code, n, OP_MOV_REG, 1, 6, 0);
    n = emit_insn(code, n, OP_MOV_IMM, 2, 0, base_off);
    n = emit_insn(code, n, OP_MOV_IMM, 3, 0, 16);
    n = emit_insn(code, n, OP_CALL, 0, 0, 3);
    n = emit_insn(code, n, OP_JGT_REG, 0, 7, 2);
    n = emit_insn(code, n, OP_ADD_REG, 0, 7, 0);
    n = emit_insn(code, n, OP_JA, 0, 0, 1);
    n = emit_insn(code, n, OP_XOR_REG, 0, 7, 0);
    n = emit_insn(code, n, OP_AND_IMM, 0, 0, MASK32);
    n = emit_insn(code, n, OP_EXIT, 0, 0, 0);
    return n;
}

static int gen_policy_dag(int64_t *code, int64_t seed) {
    int n = 0;
    int64_t s1 = xorshift32(seed);
    int64_t t1 = 1000 + (s1 & 2047);
    int64_t t2 = 500 + ((s1 >> 6) & 1023);
    int64_t t3 = 100 + ((s1 >> 12) & 255);

    n = emit_insn(code, n, OP_LDX_W, 2, 1, 0);
    n = emit_insn(code, n, OP_LDX_W, 3, 1, 16);
    n = emit_insn(code, n, OP_AND_IMM, 2, 0, 4095);
    n = emit_insn(code, n, OP_AND_IMM, 3, 0, 2047);
    n = emit_insn(code, n, OP_LDX_W, 0, 1, 8);
    n = emit_insn(code, n, OP_AND_IMM, 0, 0, 1023);

    n = emit_insn(code, n, OP_JGT_IMM, 2, 3, t1);
    n = emit_insn(code, n, OP_AND_IMM, 0, 0, 511);
    n = emit_insn(code, n, OP_MOV_IMM, 2, 0, 0);
    n = emit_insn(code, n, OP_JA, 0, 0, 2);
    n = emit_insn(code, n, OP_AND_IMM, 0, 0, 255);
    n = emit_insn(code, n, OP_MOV_IMM, 2, 0, 0);

    n = emit_insn(code, n, OP_JLT_IMM, 3, 3, t2);
    n = emit_insn(code, n, OP_AND_IMM, 0, 0, 255);
    n = emit_insn(code, n, OP_MOV_IMM, 3, 0, 0);
    n = emit_insn(code, n, OP_JA, 0, 0, 2);
    n = emit_insn(code, n, OP_AND_IMM, 0, 0, 127);
    n = emit_insn(code, n, OP_MOV_IMM, 3, 0, 0);

    n = emit_insn(code, n, OP_LDX_W, 4, 1, 32);
    n = emit_insn(code, n, OP_AND_IMM, 4, 0, 511);
    n = emit_insn(code, n, OP_JGT_IMM, 4, 2, t3);
    n = emit_insn(code, n, OP_ADD_IMM, 0, 0, 37);
    n = emit_insn(code, n, OP_JA, 0, 0, 1);
    n = emit_insn(code, n, OP_ADD_REG, 0, 4, 0);

    n = emit_insn(code, n, OP_LDX_W, 5, 1, 40);
    n = emit_insn(code, n, OP_AND_IMM, 5, 0, 63);
    n = emit_insn(code, n, OP_JLT_IMM, 5, 3, 1);
    n = emit_insn(code, n, OP_DIV_REG, 0, 5, 0);
    n = emit_insn(code, n, OP_ADD_REG, 0, 5, 0);
    n = emit_insn(code, n, OP_JA, 0, 0, 1);
    n = emit_insn(code, n, OP_ADD_IMM, 0, 0, 97);

    n = emit_insn(code, n, OP_AND_IMM, 0, 0, MASK32);
    n = emit_insn(code, n, OP_EXIT, 0, 0, 0);
    return n;
}

static int gen_stack_pipe(int64_t *code, int64_t seed) {
    int n = 0;
    int64_t s1 = xorshift32(seed);
    int64_t off0 = (s1 & 7) * 4;

    n = emit_insn(code, n, OP_MOV_REG, 6, 1, 0);
    for (int k = 0; k < 5; k++) {
        n = emit_insn(code, n, OP_LDX_W, 2, 6, off0 + k * 24);
        n = emit_insn(code, n, OP_AND_IMM, 2, 0, MASK24);
        n = emit_insn(code, n, OP_STX_DW, 10, 2, -8 * (k + 1));
    }
    n = emit_insn(code, n, OP_LDX_DW, 1, 10, -8);
    n = emit_insn(code, n, OP_LDX_DW, 2, 10, -16);
    n = emit_insn(code, n, OP_CALL, 0, 0, 2);
    n = emit_insn(code, n, OP_MOV_REG, 7, 0, 0);

    n = emit_insn(code, n, OP_LDX_DW, 1, 10, -24);
    n = emit_insn(code, n, OP_LDX_DW, 2, 10, -32);
    n = emit_insn(code, n, OP_CALL, 0, 0, 2);
    n = emit_insn(code, n, OP_ADD_REG, 7, 0, 0);
    n = emit_insn(code, n, OP_AND_IMM, 7, 0, MASK32);

    n = emit_insn(code, n, OP_LDX_DW, 8, 10, -40);
    n = emit_insn(code, n, OP_AND_IMM, 8, 0, 31);
    n = emit_insn(code, n, OP_ADD_IMM, 8, 0, 1);
    n = emit_insn(code, n, OP_MOD_REG, 7, 8, 0);
    n = emit_insn(code, n, OP_MOV_REG, 0, 7, 0);
    n = emit_insn(code, n, OP_EXIT, 0, 0, 0);
    return n;
}

static int gen_invalid_prog(int64_t *code, int64_t fault_kind) {
    int n = 0;
    if (fault_kind == 0) {
        n = emit_insn(code, n, OP_MOV_IMM, 0, 0, 1);
        n = emit_insn(code, n, OP_ADD_IMM, 0, 0, 1);
        n = emit_insn(code, n, OP_JA, 0, 0, -2);
        n = emit_insn(code, n, OP_EXIT, 0, 0, 0);
    } else if (fault_kind == 1) {
        n = emit_insn(code, n, OP_LDX_W, 0, 1, 256);
        n = emit_insn(code, n, OP_EXIT, 0, 0, 0);
    } else if (fault_kind == 2) {
        n = emit_insn(code, n, OP_MOV_IMM, 1, 0, 3);
        n = emit_insn(code, n, OP_CALL, 0, 0, 1);
        n = emit_insn(code, n, OP_LDX_DW, 0, 0, 0);
        n = emit_insn(code, n, OP_EXIT, 0, 0, 0);
    } else if (fault_kind == 3) {
        n = emit_insn(code, n, OP_LDX_DW, 0, 10, -24);
        n = emit_insn(code, n, OP_EXIT, 0, 0, 0);
    } else if (fault_kind == 4) {
        n = emit_insn(code, n, OP_LDX_W, 0, 1, 0);
        n = emit_insn(code, n, OP_LDX_W, 2, 1, 4);
        n = emit_insn(code, n, OP_AND_IMM, 2, 0, 15);
        n = emit_insn(code, n, OP_DIV_REG, 0, 2, 0);
        n = emit_insn(code, n, OP_EXIT, 0, 0, 0);
    } else if (fault_kind == 5) {
        n = emit_insn(code, n, OP_MOV_IMM, 10, 0, 0);
        n = emit_insn(code, n, OP_MOV_IMM, 0, 0, 1);
        n = emit_insn(code, n, OP_EXIT, 0, 0, 0);
    } else {
        n = emit_insn(code, n, OP_MOV_REG, 0, 5, 0);
        n = emit_insn(code, n, OP_EXIT, 0, 0, 0);
    }
    return n;
}

static int check_cfg_dag(const int64_t *code, int n_insns) {
    if (n_insns <= 0 || n_insns > MAX_INSNS) return VER_ERR_BAD_INSN;
    for (int i = 0; i < n_insns; i++) {
        int b = i * 4;
        int64_t op = code[b], dst = code[b + 1], src = code[b + 2], imm = code[b + 3];
        if (op < 0 || op > OP_EXIT) return VER_ERR_BAD_INSN;
        if (op <= OP_LDX_DW) {
            if (dst < 0 || dst >= 10) return VER_ERR_BAD_INSN;
            if ((op >= OP_MOV_REG && op <= OP_LDX_DW) && (src < 0 || src >= NUM_REGS)) {
                return VER_ERR_BAD_INSN;
            }
        } else if (op == OP_STX_DW) {
            if (dst < 0 || dst >= NUM_REGS || src < 0 || src >= NUM_REGS) return VER_ERR_BAD_INSN;
        } else if (op == OP_JA) {
            int64_t tgt = i + 1 + imm;
            if (tgt < 0 || tgt >= n_insns) return VER_ERR_BAD_INSN;
        } else if (op >= OP_JEQ_IMM && op <= OP_JLT_IMM) {
            int64_t tgt = i + 1 + src;
            if (dst < 0 || dst >= NUM_REGS || tgt < 0 || tgt >= n_insns) return VER_ERR_BAD_INSN;
            if (i + 1 >= n_insns) return VER_ERR_FALLTHROUGH;
        } else if (op == OP_JGT_REG) {
            int64_t tgt = i + 1 + imm;
            if (dst < 0 || dst >= NUM_REGS || src < 0 || src >= NUM_REGS) return VER_ERR_BAD_INSN;
            if (tgt < 0 || tgt >= n_insns) return VER_ERR_BAD_INSN;
            if (i + 1 >= n_insns) return VER_ERR_FALLTHROUGH;
        } else if (op == OP_CALL) {
            if (imm < 1 || imm > 3) return VER_ERR_BAD_INSN;
            if (i + 1 >= n_insns) return VER_ERR_FALLTHROUGH;
        } else if (op != OP_EXIT) {
            return VER_ERR_BAD_INSN;
        }
        if (op != OP_EXIT && op != OP_JA && i + 1 >= n_insns) return VER_ERR_FALLTHROUGH;
    }

    int color[MAX_INSNS];
    int dfs_pc[MAX_INSNS * 2];
    int dfs_ph[MAX_INSNS * 2];
    for (int i = 0; i < n_insns; i++) color[i] = 0;
    int top = 0;
    dfs_pc[top] = 0;
    dfs_ph[top] = 0;
    top++;
    while (top > 0) {
        top--;
        int pc = dfs_pc[top];
        int ph = dfs_ph[top];
        if (ph == 1) {
            color[pc] = 2;
            continue;
        }
        if (color[pc] == 2) continue;
        if (color[pc] == 1) return VER_ERR_CYCLE;
        color[pc] = 1;
        dfs_pc[top] = pc;
        dfs_ph[top] = 1;
        top++;
        int b = pc * 4;
        int64_t op = code[b], src = code[b + 2], imm = code[b + 3];
        int s1 = -1, s2 = -1;
        if (op == OP_EXIT) {
            s1 = -1;
        } else if (op == OP_JA) {
            s1 = (int)(pc + 1 + imm);
        } else if (op >= OP_JEQ_IMM && op <= OP_JLT_IMM) {
            s1 = pc + 1;
            s2 = (int)(pc + 1 + src);
        } else if (op == OP_JGT_REG) {
            s1 = pc + 1;
            s2 = (int)(pc + 1 + imm);
        } else {
            s1 = pc + 1;
        }
        if (s2 >= 0) {
            if (color[s2] == 1) return VER_ERR_CYCLE;
            if (color[s2] == 0) {
                dfs_pc[top] = s2;
                dfs_ph[top] = 0;
                top++;
            }
        }
        if (s1 >= 0) {
            if (color[s1] == 1) return VER_ERR_CYCLE;
            if (color[s1] == 0) {
                dfs_pc[top] = s1;
                dfs_ph[top] = 0;
                top++;
            }
        }
    }
    return VER_OK;
}

static inline void copy_state(int64_t *dst, int dst_off, const int64_t *src, int src_off) {
    for (int i = 0; i < STATE_STRIDE; i++) {
        dst[dst_off + i] = src[src_off + i];
    }
}

static int state_subsumes(const int64_t *prev, int p_off, const int64_t *cur, int c_off) {
    for (int r = 0; r < NUM_REGS; r++) {
        int po = p_off + r * 3;
        int co = c_off + r * 3;
        int64_t pt = prev[po];
        if (pt == REG_NOT_INIT) continue;
        if (pt != cur[co]) return 0;
        if (prev[po + 1] > cur[co + 1] || prev[po + 2] < cur[co + 2]) return 0;
    }
    for (int s = 0; s < STACK_SLOTS; s++) {
        if (prev[p_off + STATE_STACK_OFF + s] > cur[c_off + STATE_STACK_OFF + s]) return 0;
    }
    return 1;
}

typedef struct {
    int err;
    int64_t states_explored;
    int64_t states_pruned;
    int64_t insns_verified;
} VerifyRes;

static int verify_mem_access(const int64_t *st, int reg, int64_t off, int64_t sz, int is_write) {
    int64_t rt = st[reg * 3];
    int64_t rmin = st[reg * 3 + 1];
    int64_t rmax = st[reg * 3 + 2];
    if (rt == REG_PTR_CTX) {
        if (is_write || (off & (sz - 1)) != 0) return VER_ERR_OOB_MEM;
        if (rmin + off < 0 || rmax + off + sz > CTX_BYTES) return VER_ERR_OOB_MEM;
        return VER_OK;
    } else if (rt == REG_PTR_STACK) {
        if (sz != 8 || rmin != rmax) return VER_ERR_OOB_MEM;
        int64_t so = rmin + off;
        if (so < -STACK_BYTES || so > -8 || ((-so) & 7) != 0) return VER_ERR_OOB_MEM;
        int slot = (int)((STACK_BYTES + so) / 8);
        if (!is_write && st[STATE_STACK_OFF + slot] == 0) return VER_ERR_UNINIT_STACK;
        return VER_OK;
    } else if (rt == REG_PTR_MAP_VAL) {
        if ((off & (sz - 1)) != 0) return VER_ERR_OOB_MEM;
        if (rmin + off < 0 || rmax + off + sz > MAP_VAL_BYTES) return VER_ERR_OOB_MEM;
        return VER_OK;
    }
    return VER_ERR_OOB_MEM;
}

static VerifyRes verify_program(const int64_t *code, int n_insns, int64_t *ws, int64_t *vis, int64_t *vis_has) {
    VerifyRes res = { VER_OK, 0, 0, 0 };
    int dag_err = check_cfg_dag(code, n_insns);
    if (dag_err != VER_OK) {
        res.err = dag_err;
        return res;
    }
    for (int i = 0; i < n_insns; i++) vis_has[i] = 0;

    int64_t cur[STATE_STRIDE];
    for (int i = 0; i < STATE_STRIDE; i++) cur[i] = 0;
    cur[1 * 3] = REG_PTR_CTX;
    cur[10 * 3] = REG_PTR_STACK;
    cur[STATE_PC_OFF] = 0;

    copy_state(ws, 0, cur, 0);
    int ws_top = 1;

    int64_t steps = 0;
    while (ws_top > 0) {
        ws_top--;
        copy_state(cur, 0, ws, ws_top * STATE_STRIDE);
        int pc = (int)cur[STATE_PC_OFF];
        res.states_explored++;

        if (vis_has[pc] && state_subsumes(vis, pc * STATE_STRIDE, cur, 0)) {
            res.states_pruned++;
            continue;
        }
        copy_state(vis, pc * STATE_STRIDE, cur, 0);
        vis_has[pc] = 1;

        while (1) {
            steps++;
            if (steps > MAX_VERIFY_STEPS) {
                res.err = VER_ERR_STATE_LIMIT;
                return res;
            }
            res.insns_verified++;
            int b = pc * 4;
            int64_t op = code[b], dst = code[b + 1], src = code[b + 2], imm = code[b + 3];
            int d = (int)dst * 3;
            int s = (int)src * 3;

            if (op == OP_EXIT) {
                if (cur[0] != REG_SCALAR) {
                    res.err = VER_ERR_UNINIT_REG;
                    return res;
                }
                break;
            } else if (op == OP_JA) {
                pc = (int)(pc + 1 + imm);
                if (vis_has[pc] && state_subsumes(vis, pc * STATE_STRIDE, cur, 0)) {
                    res.states_pruned++;
                    break;
                }
                copy_state(vis, pc * STATE_STRIDE, cur, 0);
                vis_has[pc] = 1;
                continue;
            } else if (op == OP_MOV_IMM) {
                cur[d] = REG_SCALAR;
                cur[d + 1] = clamp_s(imm);
                cur[d + 2] = clamp_s(imm);
                pc++;
            } else if (op >= OP_ADD_IMM && op <= OP_RSH_IMM) {
                int64_t dt = cur[d];
                if (dt == REG_NOT_INIT) { res.err = VER_ERR_UNINIT_REG; return res; }
                if (dt != REG_SCALAR) {
                    if (op == OP_ADD_IMM) {
                        cur[d + 1] = clamp_s(cur[d + 1] + imm);
                        cur[d + 2] = clamp_s(cur[d + 2] + imm);
                    } else if (op == OP_SUB_IMM) {
                        cur[d + 1] = clamp_s(cur[d + 1] - imm);
                        cur[d + 2] = clamp_s(cur[d + 2] - imm);
                    } else {
                        res.err = VER_ERR_BAD_PTR_ALU;
                        return res;
                    }
                } else {
                    int64_t lo = cur[d + 1], hi = cur[d + 2];
                    if (op == OP_ADD_IMM) {
                        cur[d + 1] = clamp_s(lo + imm);
                        cur[d + 2] = clamp_s(hi + imm);
                    } else if (op == OP_SUB_IMM) {
                        cur[d + 1] = clamp_s(lo - imm);
                        cur[d + 2] = clamp_s(hi - imm);
                    } else if (op == OP_MUL_IMM) {
                        cur[d + 1] = 0;
                        cur[d + 2] = clamp_s(MASK48);
                    } else if (op == OP_AND_IMM) {
                        if (imm >= 0) {
                            cur[d + 1] = 0;
                            cur[d + 2] = (lo >= 0) ? min_i(hi, imm) : imm;
                        } else {
                            cur[d + 1] = -SBOUND;
                            cur[d + 2] = SBOUND;
                        }
                    } else if (op == OP_OR_IMM) {
                        cur[d + 1] = (lo >= 0 && imm >= 0) ? max_i(lo, imm) : -SBOUND;
                        cur[d + 2] = (lo >= 0 && imm >= 0) ? clamp_s(hi + imm) : SBOUND;
                    } else if (op == OP_XOR_IMM) {
                        cur[d + 1] = (lo >= 0 && imm >= 0) ? 0 : -SBOUND;
                        cur[d + 2] = (lo >= 0 && imm >= 0) ? clamp_s(hi + imm) : SBOUND;
                    } else if (op == OP_LSH_IMM) {
                        int64_t sh = imm & 15;
                        if (lo >= 0 && hi <= MASK32) {
                            cur[d + 1] = clamp_s((lo << sh) & MASK48);
                            cur[d + 2] = clamp_s(min_i(hi << sh, MASK48));
                        } else {
                            cur[d + 1] = 0;
                            cur[d + 2] = clamp_s(MASK48);
                        }
                    } else {
                        int64_t sh = imm & 31;
                        if (lo >= 0 && hi <= MASK48) {
                            cur[d + 1] = lo >> sh;
                            cur[d + 2] = hi >> sh;
                        } else {
                            cur[d + 1] = 0;
                            cur[d + 2] = clamp_s(MASK48 >> sh);
                        }
                    }
                }
                pc++;
            } else if (op == OP_MOV_REG) {
                if (cur[s] == REG_NOT_INIT) { res.err = VER_ERR_UNINIT_REG; return res; }
                cur[d] = cur[s];
                cur[d + 1] = cur[s + 1];
                cur[d + 2] = cur[s + 2];
                pc++;
            } else if (op >= OP_ADD_REG && op <= OP_XOR_REG) {
                int64_t dt = cur[d], st_t = cur[s];
                if (dt == REG_NOT_INIT || st_t == REG_NOT_INIT) {
                    res.err = VER_ERR_UNINIT_REG;
                    return res;
                }
                if (dt != REG_SCALAR) {
                    if (op == OP_ADD_REG && st_t == REG_SCALAR) {
                        cur[d + 1] = clamp_s(cur[d + 1] + cur[s + 1]);
                        cur[d + 2] = clamp_s(cur[d + 2] + cur[s + 2]);
                    } else {
                        res.err = VER_ERR_BAD_PTR_ALU;
                        return res;
                    }
                } else if (st_t != REG_SCALAR) {
                    res.err = VER_ERR_BAD_PTR_ALU;
                    return res;
                } else {
                    int64_t dlo = cur[d + 1], dhi = cur[d + 2];
                    int64_t slo = cur[s + 1], shi = cur[s + 2];
                    if (op == OP_ADD_REG) {
                        cur[d + 1] = clamp_s(dlo + slo);
                        cur[d + 2] = clamp_s(dhi + shi);
                    } else if (op == OP_SUB_REG) {
                        cur[d + 1] = clamp_s(dlo - shi);
                        cur[d + 2] = clamp_s(dhi - slo);
                    } else if (op == OP_MUL_REG) {
                        cur[d + 1] = 0;
                        cur[d + 2] = clamp_s(MASK48);
                    } else if (op == OP_DIV_REG) {
                        if (slo <= 0 || dlo < 0) { res.err = VER_ERR_DIV_ZERO; return res; }
                        cur[d + 1] = dlo / shi;
                        cur[d + 2] = dhi / slo;
                    } else if (op == OP_MOD_REG) {
                        if (slo <= 0 || dlo < 0) { res.err = VER_ERR_DIV_ZERO; return res; }
                        cur[d + 1] = 0;
                        cur[d + 2] = min_i(dhi, shi - 1);
                    } else {
                        cur[d + 1] = (dlo >= 0 && slo >= 0) ? 0 : -SBOUND;
                        cur[d + 2] = (dlo >= 0 && slo >= 0) ? clamp_s(max_i(dhi, shi) * 2 + 1) : SBOUND;
                    }
                }
                pc++;
            } else if (op == OP_LDX_W || op == OP_LDX_DW) {
                int64_t sz = (op == OP_LDX_W) ? 4 : 8;
                int merr = verify_mem_access(cur, (int)src, imm, sz, 0);
                if (merr != VER_OK) { res.err = merr; return res; }
                cur[d] = REG_SCALAR;
                cur[d + 1] = 0;
                cur[d + 2] = (op == OP_LDX_W) ? MASK32 : SBOUND;
                pc++;
            } else if (op == OP_STX_DW) {
                if (cur[s] != REG_SCALAR) { res.err = VER_ERR_UNINIT_REG; return res; }
                int merr = verify_mem_access(cur, (int)dst, imm, 8, 1);
                if (merr != VER_OK) { res.err = merr; return res; }
                if (cur[d] == REG_PTR_STACK) {
                    int slot = (int)((STACK_BYTES + cur[d + 1] + imm) / 8);
                    cur[STATE_STACK_OFF + slot] = 1;
                }
                pc++;
            } else if (op == OP_CALL) {
                if (imm == 1) {
                    if (cur[1 * 3] != REG_SCALAR) { res.err = VER_ERR_UNINIT_REG; return res; }
                    cur[0] = REG_PTR_MAP_OR_NULL;
                    cur[1] = 0;
                    cur[2] = 0;
                } else if (imm == 2) {
                    if (cur[1 * 3] != REG_SCALAR || cur[2 * 3] != REG_SCALAR) {
                        res.err = VER_ERR_UNINIT_REG;
                        return res;
                    }
                    cur[0] = REG_SCALAR;
                    cur[1] = 0;
                    cur[2] = MASK32;
                } else {
                    if (cur[1 * 3] != REG_PTR_CTX || cur[2 * 3] != REG_SCALAR || cur[3 * 3] != REG_SCALAR) {
                        res.err = VER_ERR_UNINIT_REG;
                        return res;
                    }
                    if (cur[2 * 3 + 1] < 0 || cur[3 * 3 + 1] < 0 ||
                        cur[2 * 3 + 2] + cur[3 * 3 + 2] * 4 > CTX_BYTES) {
                        res.err = VER_ERR_OOB_MEM;
                        return res;
                    }
                    cur[0] = REG_SCALAR;
                    cur[1] = 0;
                    cur[2] = MASK32;
                }
                for (int r = 1; r <= 5; r++) {
                    cur[r * 3] = REG_NOT_INIT;
                    cur[r * 3 + 1] = 0;
                    cur[r * 3 + 2] = 0;
                }
                pc++;
            } else if (op >= OP_JEQ_IMM && op <= OP_JGT_REG) {
                int64_t dt = cur[d];
                if (dt == REG_NOT_INIT) { res.err = VER_ERR_UNINIT_REG; return res; }
                int tgt = (op == OP_JGT_REG) ? (int)(pc + 1 + imm) : (int)(pc + 1 + src);
                int fall = pc + 1;
                int64_t taken_st[STATE_STRIDE];
                copy_state(taken_st, 0, cur, 0);
                int can_take = 1, can_fall = 1;

                if (op == OP_JEQ_IMM) {
                    if (dt == REG_PTR_MAP_OR_NULL && imm == 0) {
                        taken_st[d] = REG_SCALAR;
                        taken_st[d + 1] = 0;
                        taken_st[d + 2] = 0;
                        cur[d] = REG_PTR_MAP_VAL;
                    } else if (dt == REG_SCALAR) {
                        if (imm < cur[d + 1] || imm > cur[d + 2]) can_take = 0;
                        if (cur[d + 1] == imm && cur[d + 2] == imm) can_fall = 0;
                        taken_st[d + 1] = imm;
                        taken_st[d + 2] = imm;
                    }
                } else if (op == OP_JNE_IMM) {
                    if (dt == REG_PTR_MAP_OR_NULL && imm == 0) {
                        taken_st[d] = REG_PTR_MAP_VAL;
                        cur[d] = REG_SCALAR;
                        cur[d + 1] = 0;
                        cur[d + 2] = 0;
                    } else if (dt == REG_SCALAR) {
                        if (cur[d + 1] == imm && cur[d + 2] == imm) can_take = 0;
                        if (imm < cur[d + 1] || imm > cur[d + 2]) can_fall = 0;
                        cur[d + 1] = imm;
                        cur[d + 2] = imm;
                    }
                } else if (op == OP_JGT_IMM) {
                    if (dt != REG_SCALAR) { res.err = VER_ERR_BAD_PTR_ALU; return res; }
                    if (cur[d + 2] <= imm) can_take = 0;
                    if (cur[d + 1] > imm) can_fall = 0;
                    taken_st[d + 1] = max_i(taken_st[d + 1], imm + 1);
                    cur[d + 2] = min_i(cur[d + 2], imm);
                } else if (op == OP_JLT_IMM) {
                    if (dt != REG_SCALAR) { res.err = VER_ERR_BAD_PTR_ALU; return res; }
                    if (cur[d + 1] >= imm) can_take = 0;
                    if (cur[d + 2] < imm) can_fall = 0;
                    taken_st[d + 2] = min_i(taken_st[d + 2], imm - 1);
                    cur[d + 1] = max_i(cur[d + 1], imm);
                } else {
                    if (dt != REG_SCALAR || cur[s] != REG_SCALAR) {
                        res.err = VER_ERR_BAD_PTR_ALU;
                        return res;
                    }
                    if (cur[d + 2] <= cur[s + 1]) can_take = 0;
                    if (cur[d + 1] > cur[s + 2]) can_fall = 0;
                    taken_st[d + 1] = max_i(taken_st[d + 1], cur[s + 1] + 1);
                    cur[d + 2] = min_i(cur[d + 2], cur[s + 2]);
                }

                if (can_take) {
                    if (ws_top >= MAX_WS) { res.err = VER_ERR_STATE_LIMIT; return res; }
                    taken_st[STATE_PC_OFF] = tgt;
                    copy_state(ws, ws_top * STATE_STRIDE, taken_st, 0);
                    ws_top++;
                }
                if (can_fall) {
                    pc = fall;
                } else {
                    break;
                }
            }
        }
    }
    return res;
}

typedef struct {
    int64_t ret;
    int64_t insns;
    int64_t calls;
} VmRes;

static VmRes vm_exec(
    const int64_t *code,
    int n_insns,
    const int64_t *ctx,
    int64_t *map_mem,
    int64_t *stack,
    int64_t *regs
) {
    for (int i = 0; i < NUM_REGS; i++) regs[i] = 0;
    regs[1] = 0;
    regs[10] = STACK_BYTES;
    int pc = 0;
    int64_t insns = 0;
    int64_t calls = 0;

    while (pc >= 0 && pc < n_insns) {
        int b = pc * 4;
        int64_t op = code[b], dst = code[b + 1], src = code[b + 2], imm = code[b + 3];
        insns++;
        if (op == OP_LDX_W) {
            regs[dst] = ctx[(regs[src] + imm) >> 2];
            pc++;
        } else if (op == OP_LDX_DW) {
            if (src == 10) {
                regs[dst] = stack[(regs[10] + imm) >> 3];
            } else {
                regs[dst] = map_mem[(regs[src] - MAP_VAL_BYTES + imm) >> 3];
            }
            pc++;
        } else if (op == OP_STX_DW) {
            if (dst == 10) {
                stack[(regs[10] + imm) >> 3] = regs[src];
            } else {
                map_mem[(regs[dst] - MAP_VAL_BYTES + imm) >> 3] = regs[src];
            }
            pc++;
        } else if (op == OP_MOV_IMM) {
            regs[dst] = imm;
            pc++;
        } else if (op == OP_ADD_IMM) {
            regs[dst] = regs[dst] + imm;
            pc++;
        } else if (op == OP_SUB_IMM) {
            regs[dst] = regs[dst] - imm;
            pc++;
        } else if (op == OP_MUL_IMM) {
            regs[dst] = ((regs[dst] & MASK24) * (imm & MASK24)) & MASK48;
            pc++;
        } else if (op == OP_AND_IMM) {
            regs[dst] = regs[dst] & imm;
            pc++;
        } else if (op == OP_OR_IMM) {
            regs[dst] = regs[dst] | imm;
            pc++;
        } else if (op == OP_XOR_IMM) {
            regs[dst] = regs[dst] ^ imm;
            pc++;
        } else if (op == OP_LSH_IMM) {
            regs[dst] = ((regs[dst] & MASK32) << (imm & 15)) & MASK48;
            pc++;
        } else if (op == OP_RSH_IMM) {
            regs[dst] = (regs[dst] & MASK48) >> (imm & 31);
            pc++;
        } else if (op == OP_MOV_REG) {
            regs[dst] = regs[src];
            pc++;
        } else if (op == OP_ADD_REG) {
            regs[dst] = regs[dst] + regs[src];
            pc++;
        } else if (op == OP_SUB_REG) {
            regs[dst] = regs[dst] - regs[src];
            pc++;
        } else if (op == OP_MUL_REG) {
            regs[dst] = ((regs[dst] & MASK24) * (regs[src] & MASK24)) & MASK48;
            pc++;
        } else if (op == OP_DIV_REG) {
            regs[dst] = regs[dst] / regs[src];
            pc++;
        } else if (op == OP_MOD_REG) {
            regs[dst] = regs[dst] % regs[src];
            pc++;
        } else if (op == OP_XOR_REG) {
            regs[dst] = regs[dst] ^ regs[src];
            pc++;
        } else if (op == OP_JA) {
            pc = (int)(pc + 1 + imm);
        } else if (op == OP_JEQ_IMM) {
            pc = (regs[dst] == imm) ? (int)(pc + 1 + src) : pc + 1;
        } else if (op == OP_JNE_IMM) {
            pc = (regs[dst] != imm) ? (int)(pc + 1 + src) : pc + 1;
        } else if (op == OP_JGT_IMM) {
            pc = (regs[dst] > imm) ? (int)(pc + 1 + src) : pc + 1;
        } else if (op == OP_JLT_IMM) {
            pc = (regs[dst] < imm) ? (int)(pc + 1 + src) : pc + 1;
        } else if (op == OP_JGT_REG) {
            pc = (regs[dst] > regs[src]) ? (int)(pc + 1 + imm) : pc + 1;
        } else if (op == OP_CALL) {
            calls++;
            if (imm == 1) {
                int64_t k = regs[1] & 63;
                regs[0] = ((k & 7) == 7) ? 0 : (k + 1) * MAP_VAL_BYTES;
            } else if (imm == 2) {
                int64_t a = regs[1] & MASK32;
                int64_t c = regs[2] & MASK32;
                int64_t m = ((a ^ (c >> 3)) + ((c & MASK24) * 2654435LL)) & MASK32;
                regs[0] = m ^ (m >> 16);
            } else {
                int64_t off = (regs[1] + regs[2]) >> 2;
                int64_t cnt = regs[3];
                int64_t acc = 2166136261LL;
                for (int64_t i = 0; i < cnt; i++) {
                    acc = ((acc ^ ctx[off + i]) * 16777619LL) & MASK32;
                }
                regs[0] = acc;
            }
            pc++;
        } else {
            break;
        }
    }
    VmRes out = { regs[0], insns, calls };
    return out;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (int i = 0; s[i]; i++) {
        if (s[i] < '0' || s[i] > '9') return def_val;
        acc = acc * 10 + (s[i] - '0');
        if (acc > 1000000) return def_val;
    }
    return acc > 0 ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int rounds = scale * BASE_ROUNDS;

    int64_t code[MAX_INSNS * 4];
    int64_t ws[MAX_WS * STATE_STRIDE];
    int64_t vis[MAX_INSNS * STATE_STRIDE];
    int64_t vis_has[MAX_INSNS];
    int64_t ctx[CTX_WORDS];
    int64_t map_mem[MAP_ENTRIES * MAP_VAL_SLOTS];
    int64_t stack[STACK_SLOTS];
    int64_t regs[NUM_REGS];

    for (int i = 0; i < MAP_ENTRIES * MAP_VAL_SLOTS; i++) map_mem[i] = 0;
    for (int i = 0; i < STACK_SLOTS; i++) stack[i] = 0;

    int64_t progs_ok = 0, progs_rej = 0;
    int64_t states_explored = 0, states_pruned = 0, insns_verified = 0;
    int64_t vm_insns = 0, vm_calls = 0, vm_drops = 0, vm_passes = 0;
    uint64_t ver_chk = FNV64_OFFSET;
    uint64_t vm_chk = FNV64_OFFSET;
    int64_t rng = 13374242LL;

    for (int r = 0; r < rounds; r++) {
        for (int p = 0; p < PROGS_PER_ROUND; p++) {
            rng = xorshift32(rng + r * 997 + p * 31 + 7);
            int n_insns = 0;
            if (p < 3) {
                n_insns = gen_pkt_filter(code, rng);
            } else if (p < 6) {
                n_insns = gen_map_agg(code, rng);
            } else if (p < 8) {
                n_insns = gen_pkt_hash(code, rng);
            } else if (p < 10) {
                n_insns = gen_policy_dag(code, rng);
            } else if (p < 12) {
                n_insns = gen_stack_pipe(code, rng);
            } else {
                n_insns = gen_invalid_prog(code, (r * 4 + (p - 12)) % 7);
            }

            VerifyRes vr = verify_program(code, n_insns, ws, vis, vis_has);
            if (vr.err == VER_OK) {
                progs_ok++;
            } else {
                progs_rej++;
            }
            states_explored += vr.states_explored;
            states_pruned += vr.states_pruned;
            insns_verified += vr.insns_verified;
            ver_chk = fnv64_u32(ver_chk, vr.err);
            ver_chk = fnv64_u32(ver_chk, vr.states_explored);
            ver_chk = fnv64_u32(ver_chk, vr.states_pruned);
            ver_chk = fnv64_u32(ver_chk, vr.insns_verified);

            if (vr.err == VER_OK) {
                int64_t pkt_rng = xorshift32(rng ^ 0x5A5A5A5ALL);
                for (int k = 0; k < PKTS_PER_PROG; k++) {
                    for (int w = 0; w < CTX_WORDS; w++) {
                        pkt_rng = xorshift32(pkt_rng);
                        ctx[w] = pkt_rng;
                    }
                    VmRes xr = vm_exec(code, n_insns, ctx, map_mem, stack, regs);
                    vm_insns += xr.insns;
                    vm_calls += xr.calls;
                    if ((xr.ret & 1) == 0) {
                        vm_drops++;
                    } else {
                        vm_passes++;
                    }
                    vm_chk = fnv64_u32(vm_chk, xr.ret);
                }
            }
        }
    }

    for (int i = 0; i < MAP_ENTRIES * MAP_VAL_SLOTS; i++) {
        vm_chk = fnv64_u32(vm_chk, map_mem[i]);
    }

    printf("sys_ebpf_verifier_interp scale=%d rounds=%d progs_ok=%lld progs_rej=%lld\n",
           scale, rounds, (long long)progs_ok, (long long)progs_rej);
    printf("verifier states=%lld pruned=%lld insns=%lld fnv64=%016llx\n",
           (long long)states_explored, (long long)states_pruned,
           (long long)insns_verified, (unsigned long long)ver_chk);
    printf("vm insns=%lld calls=%lld drops=%lld passes=%lld fnv64=%016llx\n",
           (long long)vm_insns, (long long)vm_calls,
           (long long)vm_drops, (long long)vm_passes, (unsigned long long)vm_chk);
    return 0;
}
