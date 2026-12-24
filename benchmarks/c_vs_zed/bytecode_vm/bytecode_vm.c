/*
 * Register/Stack Bytecode Virtual Machine Interpreter Benchmark (C99 Reference).
 *
 * Implements a 24-opcode Register/Stack Bytecode VM over flat bytecode, stack, heap, and
 * register-frame int64 buffers executing N * 8 full runs of a 4-program assembled bytecode
 * suite:
 *   1. Sieve of Eratosthenes (prime counting + weighted prime digest)
 *   2. Iterative Quicksort (512-element xorshift32 array, explicit heap partition stack,
 *      order verification, and 32-bit rolling sort checksum)
 *   3. 16x16 Integer Matrix Multiplication (base-indexed A/B/C heap windows, trace + hash)
 *   4. Ackermann-bounded Recursion (true CALL/RET register frames with explicit depth bound)
 *
 * Emits 100% bit-identical deterministic stdout matching benchmarks/c_vs_zed/bytecode_vm/bytecode_vm.zed.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    BASE_RUNS = 8,
    STACK_CAP = 1024,
    HEAP_CAP = 5120,
    FRAME_STRIDE = 12,
    SLOT_RET = 10,
    SLOT_FP = 11,
    FRAME_CAP = 3600,
    HEAP0 = -1,
    HEAP256 = -257,
    HEAP512 = -513,
    OP_PUSH = 0,
    OP_POP = 1,
    OP_DUP = 2,
    OP_SWAP = 3,
    OP_ADD = 4,
    OP_SUB = 5,
    OP_MUL = 6,
    OP_DIV = 7,
    OP_MOD = 8,
    OP_AND = 9,
    OP_OR = 10,
    OP_XOR = 11,
    OP_SHL = 12,
    OP_SHR = 13,
    OP_CMP_LT = 14,
    OP_CMP_EQ = 15,
    OP_JMP = 16,
    OP_JZ = 17,
    OP_JNZ = 18,
    OP_LOAD = 19,
    OP_STORE = 20,
    OP_CALL = 21,
    OP_RET = 22,
    OP_HALT = 23
};

static const int64_t U32_MASK = 4294967295LL;
static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

typedef struct {
    int64_t *data;
    int len;
    int cap;
} CodeBuf;

static void cb_init(CodeBuf *c) {
    c->cap = 512;
    c->len = 0;
    c->data = (int64_t *)malloc((size_t)c->cap * sizeof(int64_t));
}

static void cb_free(CodeBuf *c) {
    free(c->data);
    c->data = NULL;
    c->len = 0;
    c->cap = 0;
}

static void cb_append(CodeBuf *c, const int64_t *xs, int count) {
    while (c->len + count > c->cap) {
        c->cap *= 2;
        c->data = (int64_t *)realloc(c->data, (size_t)c->cap * sizeof(int64_t));
    }
    for (int i = 0; i < count; i++) {
        c->data[c->len++] = xs[i];
    }
}

#define EMIT(c, ...) do { \
    const int64_t _p[] = { __VA_ARGS__ }; \
    cb_append((c), _p, (int)(sizeof(_p) / sizeof(_p[0]))); \
} while (0)

static void cb_patch(CodeBuf *c, int at_pc, int target) {
    c->data[at_pc + 1] = (int64_t)target;
}

static inline uint64_t fnv64_u32(uint64_t h, int64_t v) {
    uint32_t u = (uint32_t)((uint64_t)v & 0xFFFFFFFFULL);
    for (int k = 0; k < 4; k++) {
        h = (h ^ (uint64_t)((u >> (k * 8)) & 0xFFu)) * FNV64_PRIME;
    }
    return h;
}

static inline int64_t exec_binop(int64_t op, int64_t a, int64_t b) {
    switch (op) {
        case OP_ADD:    return a + b;
        case OP_SUB:    return a - b;
        case OP_MUL:    return a * b;
        case OP_DIV:    return (b != 0) ? (a / b) : 0;
        case OP_MOD:    return (b != 0) ? (a % b) : 0;
        case OP_AND:    return a & b;
        case OP_OR:     return a | b;
        case OP_XOR:    return a ^ b;
        case OP_SHL:    return (int64_t)(((uint64_t)(a & U32_MASK) << (uint64_t)(b & 31)) & 0xFFFFFFFFULL);
        case OP_SHR:    return (int64_t)(((uint64_t)(a & U32_MASK)) >> (uint64_t)(b & 31));
        case OP_CMP_LT: return (a < b) ? 1 : 0;
        default:        return (a == b) ? 1 : 0;
    }
}

typedef struct {
    int64_t top;
    int64_t hval;
    int64_t insns;
} VmOut;

static VmOut vm_run(
    const CodeBuf *code,
    int64_t *st,
    int64_t *hp,
    int64_t *fr,
    int64_t a0,
    int64_t a1,
    int64_t a2,
    int h_idx
) {
    fr[0] = a0;
    fr[1] = a1;
    fr[2] = a2;
    int sp = 0;
    int fp = 0;
    int pc = 0;
    int halted = 0;
    int64_t insns = 0;
    const int64_t *cd = code->data;
    int clen = code->len;

    while (!halted && pc >= 0 && pc < clen) {
        int64_t op = cd[pc];
        int64_t arg = cd[pc + 1];
        insns++;
        switch (op) {
            case OP_LOAD:
                if (arg >= 0) {
                    st[sp++] = fr[fp + (int)arg];
                } else {
                    int addr = (int)(st[sp - 1] - 1 - arg);
                    st[sp - 1] = (addr >= 0 && addr < HEAP_CAP) ? hp[addr] : 0;
                }
                pc += 2;
                break;
            case OP_STORE:
                if (arg >= 0) {
                    fr[fp + (int)arg] = st[--sp];
                } else {
                    int64_t val = st[sp - 1];
                    int addr = (int)(st[sp - 2] - 1 - arg);
                    if (addr >= 0 && addr < HEAP_CAP) {
                        hp[addr] = val;
                    }
                    sp -= 2;
                }
                pc += 2;
                break;
            case OP_PUSH:
                st[sp++] = arg;
                pc += 2;
                break;
            case OP_ADD:
            case OP_SUB:
            case OP_MUL:
            case OP_DIV:
            case OP_MOD:
            case OP_AND:
            case OP_OR:
            case OP_XOR:
            case OP_SHL:
            case OP_SHR:
            case OP_CMP_LT:
            case OP_CMP_EQ:
                st[sp - 2] = exec_binop(op, st[sp - 2], st[sp - 1]);
                sp--;
                pc += 2;
                break;
            case OP_JZ: {
                int64_t v = st[--sp];
                pc = (v == 0) ? (int)arg : (pc + 2);
                break;
            }
            case OP_JNZ: {
                int64_t v = st[--sp];
                pc = (v != 0) ? (int)arg : (pc + 2);
                break;
            }
            case OP_JMP:
                pc = (int)arg;
                break;
            case OP_CALL: {
                int nfp = fp + FRAME_STRIDE;
                fr[nfp + SLOT_RET] = (int64_t)(pc + 2);
                fr[nfp + SLOT_FP] = (int64_t)fp;
                fp = nfp;
                pc = (int)arg;
                break;
            }
            case OP_RET:
                pc = (int)fr[fp + SLOT_RET];
                fp = (int)fr[fp + SLOT_FP];
                break;
            case OP_DUP:
                st[sp] = st[sp - 1];
                sp++;
                pc += 2;
                break;
            case OP_SWAP: {
                int64_t tmp = st[sp - 2];
                st[sp - 2] = st[sp - 1];
                st[sp - 1] = tmp;
                pc += 2;
                break;
            }
            case OP_POP:
                sp--;
                pc += 2;
                break;
            default:
                halted = 1;
                break;
        }
    }

    VmOut out;
    out.top = (sp > 0) ? st[sp - 1] : 0;
    out.hval = hp[h_idx];
    out.insns = insns;
    return out;
}

static void build_sieve(CodeBuf *c) {
    EMIT(c, OP_LOAD, 0, OP_STORE, 7, OP_PUSH, 2, OP_STORE, 0);
    int lp_init = c->len;
    EMIT(c, OP_LOAD, 0, OP_LOAD, 7, OP_CMP_LT, 0);
    int j_init_end = c->len;
    EMIT(c, OP_JZ, 0, OP_LOAD, 0, OP_PUSH, 1, OP_STORE, HEAP0);
    EMIT(c, OP_LOAD, 0, OP_PUSH, 1, OP_ADD, 0, OP_STORE, 0, OP_JMP, lp_init);
    int init_end = c->len;

    EMIT(c, OP_PUSH, 2, OP_STORE, 0);
    int lp_out = c->len;
    EMIT(c, OP_LOAD, 0, OP_DUP, 0, OP_MUL, 0, OP_LOAD, 7, OP_CMP_LT, 0);
    int j_out_end = c->len;
    EMIT(c, OP_JZ, 0, OP_LOAD, 0, OP_LOAD, HEAP0);
    int j_skip = c->len;
    EMIT(c, OP_JZ, 0, OP_LOAD, 0, OP_DUP, 0, OP_MUL, 0, OP_STORE, 1);
    int lp_in = c->len;
    EMIT(c, OP_LOAD, 1, OP_LOAD, 7, OP_CMP_LT, 0);
    int j_in_end = c->len;
    EMIT(c, OP_JZ, 0, OP_LOAD, 1, OP_PUSH, 0, OP_STORE, HEAP0);
    EMIT(c, OP_LOAD, 1, OP_LOAD, 0, OP_ADD, 0, OP_STORE, 1, OP_JMP, lp_in);
    int skip_p = c->len;
    EMIT(c, OP_LOAD, 0, OP_PUSH, 1, OP_ADD, 0, OP_STORE, 0, OP_JMP, lp_out);
    int out_end = c->len;

    EMIT(c, OP_PUSH, 0, OP_STORE, 2, OP_PUSH, 0, OP_STORE, 3, OP_PUSH, 2, OP_STORE, 0);
    int lp_cnt = c->len;
    EMIT(c, OP_LOAD, 0, OP_LOAD, 7, OP_CMP_LT, 0);
    int j_cnt_end = c->len;
    EMIT(c, OP_JZ, 0, OP_LOAD, 0, OP_LOAD, HEAP0);
    int j_not_p = c->len;
    EMIT(c, OP_JZ, 0, OP_LOAD, 2, OP_PUSH, 1, OP_ADD, 0, OP_STORE, 2);
    EMIT(c, OP_LOAD, 3, OP_LOAD, 0, OP_LOAD, 2, OP_PUSH, 97, OP_MOD, 0);
    EMIT(c, OP_PUSH, 1, OP_ADD, 0, OP_MUL, 0, OP_LOAD, 0, OP_PUSH, 3, OP_DIV, 0);
    EMIT(c, OP_ADD, 0, OP_ADD, 0, OP_PUSH, 1000000007, OP_MOD, 0, OP_STORE, 3);
    int not_p = c->len;
    EMIT(c, OP_LOAD, 0, OP_PUSH, 1, OP_ADD, 0, OP_STORE, 0, OP_JMP, lp_cnt);
    int cnt_end = c->len;
    EMIT(c, OP_PUSH, 0, OP_LOAD, 3, OP_STORE, HEAP0, OP_LOAD, 2, OP_HALT, 0);

    cb_patch(c, j_init_end, init_end);
    cb_patch(c, j_out_end, out_end);
    cb_patch(c, j_skip, skip_p);
    cb_patch(c, j_in_end, skip_p);
    cb_patch(c, j_cnt_end, cnt_end);
    cb_patch(c, j_not_p, not_p);
}

static void build_qsort(CodeBuf *c) {
    EMIT(c, OP_LOAD, 0, OP_STORE, 7, OP_PUSH, 0, OP_STORE, 0);
    int lp_gen = c->len;
    EMIT(c, OP_LOAD, 0, OP_LOAD, 7, OP_CMP_LT, 0);
    int j_gen_end = c->len;
    EMIT(c, OP_JZ, 0, OP_LOAD, 1, OP_DUP, 0, OP_PUSH, 13, OP_SHL, 0, OP_XOR, 0, OP_STORE, 1);
    EMIT(c, OP_LOAD, 1, OP_DUP, 0, OP_PUSH, 17, OP_SHR, 0, OP_XOR, 0, OP_STORE, 1);
    EMIT(c, OP_LOAD, 1, OP_DUP, 0, OP_PUSH, 5, OP_SHL, 0, OP_XOR, 0, OP_STORE, 1);
    EMIT(c, OP_LOAD, 0, OP_LOAD, 1, OP_PUSH, 65535, OP_AND, 0, OP_STORE, HEAP0);
    EMIT(c, OP_LOAD, 0, OP_PUSH, 1, OP_ADD, 0, OP_STORE, 0, OP_JMP, lp_gen);
    int gen_end = c->len;

    EMIT(c, OP_PUSH, 0, OP_PUSH, 0, OP_STORE, HEAP512);
    EMIT(c, OP_PUSH, 1, OP_LOAD, 7, OP_PUSH, 1, OP_SUB, 0, OP_STORE, HEAP512);
    EMIT(c, OP_PUSH, 2, OP_STORE, 2);
    int lp_qs = c->len;
    EMIT(c, OP_LOAD, 2);
    int j_qs_end = c->len;
    EMIT(c, OP_JZ, 0, OP_LOAD, 2, OP_PUSH, 1, OP_SUB, 0, OP_DUP, 0, OP_STORE, 2);
    EMIT(c, OP_LOAD, HEAP512, OP_STORE, 4);
    EMIT(c, OP_LOAD, 2, OP_PUSH, 1, OP_SUB, 0, OP_DUP, 0, OP_STORE, 2);
    EMIT(c, OP_LOAD, HEAP512, OP_STORE, 3);
    EMIT(c, OP_LOAD, 3, OP_LOAD, 4, OP_CMP_LT, 0, OP_JZ, lp_qs);

    EMIT(c, OP_LOAD, 3, OP_LOAD, 4, OP_ADD, 0, OP_PUSH, 2, OP_DIV, 0, OP_STORE, 0);
    EMIT(c, OP_LOAD, 0, OP_LOAD, HEAP0, OP_STORE, 5);
    EMIT(c, OP_LOAD, 0, OP_LOAD, 4, OP_LOAD, HEAP0, OP_STORE, HEAP0);
    EMIT(c, OP_LOAD, 4, OP_LOAD, 5, OP_STORE, HEAP0);
    EMIT(c, OP_LOAD, 3, OP_STORE, 6, OP_LOAD, 3, OP_STORE, 0);
    int lp_part = c->len;
    EMIT(c, OP_LOAD, 0, OP_LOAD, 4, OP_CMP_LT, 0);
    int j_part_end = c->len;
    EMIT(c, OP_JZ, 0, OP_LOAD, 0, OP_LOAD, HEAP0, OP_DUP, 0, OP_LOAD, 5, OP_CMP_LT, 0);
    int j_pskip = c->len;
    EMIT(c, OP_JZ, 0, OP_LOAD, 0, OP_LOAD, 6, OP_LOAD, HEAP0, OP_STORE, HEAP0);
    EMIT(c, OP_LOAD, 6, OP_SWAP, 0, OP_STORE, HEAP0);
    EMIT(c, OP_LOAD, 6, OP_PUSH, 1, OP_ADD, 0, OP_STORE, 6);
    int j_pnext = c->len;
    EMIT(c, OP_JMP, 0);
    int pskip = c->len;
    EMIT(c, OP_POP, 0);
    int pnext = c->len;
    EMIT(c, OP_LOAD, 0, OP_PUSH, 1, OP_ADD, 0, OP_STORE, 0, OP_JMP, lp_part);
    int part_end = c->len;

    EMIT(c, OP_LOAD, 4, OP_LOAD, 6, OP_LOAD, HEAP0, OP_STORE, HEAP0);
    EMIT(c, OP_LOAD, 6, OP_LOAD, 5, OP_STORE, HEAP0);
    EMIT(c, OP_LOAD, 3, OP_LOAD, 6, OP_PUSH, 1, OP_SUB, 0, OP_CMP_LT, 0);
    int j_no_left = c->len;
    EMIT(c, OP_JZ, 0, OP_LOAD, 2, OP_LOAD, 3, OP_STORE, HEAP512);
    EMIT(c, OP_LOAD, 2, OP_PUSH, 1, OP_ADD, 0, OP_LOAD, 6, OP_PUSH, 1, OP_SUB, 0, OP_STORE, HEAP512);
    EMIT(c, OP_LOAD, 2, OP_PUSH, 2, OP_ADD, 0, OP_STORE, 2);
    int no_left = c->len;
    EMIT(c, OP_LOAD, 6, OP_PUSH, 1, OP_ADD, 0, OP_LOAD, 4, OP_CMP_LT, 0, OP_JZ, lp_qs);
    EMIT(c, OP_LOAD, 2, OP_LOAD, 6, OP_PUSH, 1, OP_ADD, 0, OP_STORE, HEAP512);
    EMIT(c, OP_LOAD, 2, OP_PUSH, 1, OP_ADD, 0, OP_LOAD, 4, OP_STORE, HEAP512);
    EMIT(c, OP_LOAD, 2, OP_PUSH, 2, OP_ADD, 0, OP_STORE, 2, OP_JMP, lp_qs);
    int qs_end = c->len;

    EMIT(c, OP_PUSH, 0, OP_STORE, 0, OP_PUSH, 0, OP_STORE, 1, OP_PUSH, 1, OP_STORE, 8);
    int lp_chk = c->len;
    EMIT(c, OP_LOAD, 0, OP_LOAD, 7, OP_CMP_LT, 0);
    int j_chk_end = c->len;
    EMIT(c, OP_JZ, 0, OP_LOAD, 0);
    int j_mix0 = c->len;
    EMIT(c, OP_JZ, 0, OP_LOAD, 0, OP_LOAD, HEAP0);
    EMIT(c, OP_LOAD, 0, OP_PUSH, 1, OP_SUB, 0, OP_LOAD, HEAP0, OP_CMP_LT, 0);
    int j_mix1 = c->len;
    EMIT(c, OP_JZ, 0, OP_PUSH, 0, OP_STORE, 8);
    int chk_mix = c->len;
    EMIT(c, OP_LOAD, 1, OP_PUSH, 5, OP_SHL, 0, OP_LOAD, 1, OP_PUSH, 27, OP_SHR, 0, OP_OR, 0);
    EMIT(c, OP_LOAD, 0, OP_LOAD, HEAP0, OP_LOAD, 0, OP_PUSH, 17, OP_MUL, 0, OP_ADD, 0, OP_XOR, 0);
    EMIT(c, OP_PUSH, U32_MASK, OP_AND, 0, OP_STORE, 1);
    EMIT(c, OP_LOAD, 0, OP_PUSH, 1, OP_ADD, 0, OP_STORE, 0, OP_JMP, lp_chk);
    int chk_end = c->len;
    EMIT(c, OP_PUSH, 1024, OP_LOAD, 8, OP_STORE, HEAP0, OP_LOAD, 8);
    int j_ok = c->len;
    EMIT(c, OP_JNZ, 0, OP_PUSH, -1, OP_HALT, 0);
    int qs_ok = c->len;
    EMIT(c, OP_LOAD, 1, OP_HALT, 0);

    cb_patch(c, j_gen_end, gen_end);
    cb_patch(c, j_qs_end, qs_end);
    cb_patch(c, j_part_end, part_end);
    cb_patch(c, j_pskip, pskip);
    cb_patch(c, j_pnext, pnext);
    cb_patch(c, j_no_left, no_left);
    cb_patch(c, j_chk_end, chk_end);
    cb_patch(c, j_mix0, chk_mix);
    cb_patch(c, j_mix1, chk_mix);
    cb_patch(c, j_ok, qs_ok);
}

static void build_matmul(CodeBuf *c) {
    EMIT(c, OP_LOAD, 0, OP_STORE, 5, OP_PUSH, 0, OP_STORE, 0);
    int lp_mi = c->len;
    EMIT(c, OP_LOAD, 0, OP_PUSH, 256, OP_CMP_LT, 0);
    int j_mi_end = c->len;
    EMIT(c, OP_JZ, 0, OP_LOAD, 5, OP_PUSH, 1103515245, OP_MUL, 0, OP_PUSH, 12345, OP_ADD, 0);
    EMIT(c, OP_PUSH, 2147483647, OP_AND, 0, OP_STORE, 5);
    EMIT(c, OP_LOAD, 0, OP_LOAD, 5, OP_PUSH, 31, OP_MOD, 0, OP_PUSH, 15, OP_SUB, 0, OP_STORE, HEAP0);
    EMIT(c, OP_LOAD, 0, OP_LOAD, 5, OP_PUSH, 7, OP_SHR, 0, OP_PUSH, 31, OP_MOD, 0);
    EMIT(c, OP_PUSH, 15, OP_SUB, 0, OP_STORE, HEAP256);
    EMIT(c, OP_LOAD, 0, OP_PUSH, 1, OP_ADD, 0, OP_STORE, 0, OP_JMP, lp_mi);
    int mi_end = c->len;

    EMIT(c, OP_PUSH, 0, OP_STORE, 0);
    int lp_i = c->len;
    EMIT(c, OP_LOAD, 0, OP_PUSH, 16, OP_CMP_LT, 0);
    int j_i_end = c->len;
    EMIT(c, OP_JZ, 0, OP_LOAD, 0, OP_PUSH, 4, OP_SHL, 0, OP_STORE, 6, OP_PUSH, 0, OP_STORE, 1);
    int lp_j = c->len;
    EMIT(c, OP_LOAD, 1, OP_PUSH, 16, OP_CMP_LT, 0);
    int j_j_end = c->len;
    EMIT(c, OP_JZ, 0, OP_PUSH, 0, OP_STORE, 3, OP_PUSH, 0, OP_STORE, 2);
    int lp_k = c->len;
    EMIT(c, OP_LOAD, 2, OP_PUSH, 16, OP_CMP_LT, 0);
    int j_k_end = c->len;
    EMIT(c, OP_JZ, 0, OP_LOAD, 6, OP_LOAD, 2, OP_ADD, 0, OP_LOAD, HEAP0);
    EMIT(c, OP_LOAD, 2, OP_PUSH, 4, OP_SHL, 0, OP_LOAD, 1, OP_ADD, 0, OP_LOAD, HEAP256);
    EMIT(c, OP_MUL, 0, OP_LOAD, 3, OP_ADD, 0, OP_STORE, 3);
    EMIT(c, OP_LOAD, 2, OP_PUSH, 1, OP_ADD, 0, OP_STORE, 2, OP_JMP, lp_k);
    int k_end = c->len;
    EMIT(c, OP_LOAD, 6, OP_LOAD, 1, OP_ADD, 0, OP_LOAD, 3, OP_STORE, HEAP512);
    EMIT(c, OP_LOAD, 1, OP_PUSH, 1, OP_ADD, 0, OP_STORE, 1, OP_JMP, lp_j);
    int j_end = c->len;
    EMIT(c, OP_LOAD, 0, OP_PUSH, 1, OP_ADD, 0, OP_STORE, 0, OP_JMP, lp_i);
    int i_end = c->len;

    EMIT(c, OP_PUSH, 0, OP_STORE, 3, OP_PUSH, 0, OP_STORE, 0);
    int lp_tr = c->len;
    EMIT(c, OP_LOAD, 0, OP_PUSH, 16, OP_CMP_LT, 0);
    int j_tr_end = c->len;
    EMIT(c, OP_JZ, 0, OP_LOAD, 0, OP_PUSH, 4, OP_SHL, 0, OP_LOAD, 0, OP_ADD, 0);
    EMIT(c, OP_LOAD, HEAP512, OP_LOAD, 3, OP_ADD, 0, OP_STORE, 3);
    EMIT(c, OP_LOAD, 0, OP_PUSH, 1, OP_ADD, 0, OP_STORE, 0, OP_JMP, lp_tr);
    int tr_end = c->len;

    EMIT(c, OP_PUSH, 0, OP_STORE, 4, OP_PUSH, 0, OP_STORE, 0);
    int lp_mh = c->len;
    EMIT(c, OP_LOAD, 0, OP_PUSH, 256, OP_CMP_LT, 0);
    int j_mh_end = c->len;
    EMIT(c, OP_JZ, 0, OP_LOAD, 4, OP_PUSH, 5, OP_SHL, 0, OP_LOAD, 4, OP_PUSH, 3, OP_SHR, 0, OP_OR, 0);
    EMIT(c, OP_LOAD, 0, OP_LOAD, HEAP512, OP_PUSH, U32_MASK, OP_AND, 0, OP_XOR, 0);
    EMIT(c, OP_PUSH, U32_MASK, OP_AND, 0, OP_STORE, 4);
    EMIT(c, OP_LOAD, 0, OP_PUSH, 1, OP_ADD, 0, OP_STORE, 0, OP_JMP, lp_mh);
    int mh_end = c->len;
    EMIT(c, OP_PUSH, 768, OP_LOAD, 4, OP_STORE, HEAP0, OP_LOAD, 3, OP_HALT, 0);

    cb_patch(c, j_mi_end, mi_end);
    cb_patch(c, j_i_end, i_end);
    cb_patch(c, j_j_end, j_end);
    cb_patch(c, j_k_end, k_end);
    cb_patch(c, j_tr_end, tr_end);
    cb_patch(c, j_mh_end, mh_end);
}

static void build_ack(CodeBuf *c) {
    EMIT(c, OP_LOAD, 0, OP_LOAD, 1, OP_LOAD, 2);
    int j_call_main = c->len;
    EMIT(c, OP_CALL, 0, OP_DUP, 0, OP_PUSH, 0, OP_SWAP, 0, OP_STORE, HEAP0, OP_HALT, 0);

    int ack_pc = c->len;
    EMIT(c, OP_STORE, 2, OP_STORE, 1, OP_STORE, 0, OP_LOAD, 2);
    int j_chk_m = c->len;
    EMIT(c, OP_JNZ, 0, OP_LOAD, 1, OP_PUSH, 1, OP_ADD, 0, OP_RET, 0);

    int chk_m = c->len;
    EMIT(c, OP_LOAD, 0, OP_PUSH, 0, OP_CMP_EQ, 0);
    int j_chk_n = c->len;
    EMIT(c, OP_JZ, 0, OP_LOAD, 1, OP_PUSH, 1, OP_ADD, 0, OP_RET, 0);

    int chk_n = c->len;
    EMIT(c, OP_LOAD, 1, OP_PUSH, 0, OP_CMP_EQ, 0);
    int j_rec_both = c->len;
    EMIT(c, OP_JZ, 0, OP_LOAD, 0, OP_PUSH, 1, OP_SUB, 0, OP_PUSH, 1);
    EMIT(c, OP_LOAD, 2, OP_PUSH, 1, OP_SUB, 0, OP_CALL, ack_pc, OP_RET, 0);

    int rec_both = c->len;
    EMIT(c, OP_LOAD, 0, OP_PUSH, 1, OP_SUB, 0);
    EMIT(c, OP_LOAD, 0, OP_LOAD, 1, OP_PUSH, 1, OP_SUB, 0, OP_LOAD, 2, OP_PUSH, 1, OP_SUB, 0);
    EMIT(c, OP_CALL, ack_pc, OP_LOAD, 2, OP_PUSH, 1, OP_SUB, 0, OP_CALL, ack_pc, OP_RET, 0);

    cb_patch(c, j_call_main, ack_pc);
    cb_patch(c, j_chk_m, chk_m);
    cb_patch(c, j_chk_n, chk_n);
    cb_patch(c, j_rec_both, rec_both);
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        char ch = s[i];
        if (ch < '0' || ch > '9') {
            return def_val;
        }
        acc = acc * 10 + (int64_t)(ch - '0');
        if (acc > 1000000) {
            return def_val;
        }
    }
    return acc > 0 ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int runs = scale * BASE_RUNS;

    CodeBuf p_sieve, p_qsort, p_matmul, p_ack;
    cb_init(&p_sieve); build_sieve(&p_sieve);
    cb_init(&p_qsort); build_qsort(&p_qsort);
    cb_init(&p_matmul); build_matmul(&p_matmul);
    cb_init(&p_ack); build_ack(&p_ack);

    int64_t *st = (int64_t *)calloc((size_t)STACK_CAP, sizeof(int64_t));
    int64_t *hp = (int64_t *)calloc((size_t)HEAP_CAP, sizeof(int64_t));
    int64_t *fr = (int64_t *)calloc((size_t)FRAME_CAP, sizeof(int64_t));

    int64_t total_insns = 0;
    int64_t total_primes = 0;
    int64_t sort_ck = 0;
    int64_t matmul_trace = 0;
    int64_t ack_sum = 0;
    uint64_t chk = FNV64_OFFSET;

    for (int r = 0; r < runs; r++) {
        int64_t s_lim = 4000 + (r % 4) * 256;
        VmOut rs = vm_run(&p_sieve, st, hp, fr, s_lim, 0, 0, 0);

        int64_t q_seed = ((2463534242LL + (int64_t)r * 104729LL) & 2147483647LL) | 1LL;
        VmOut rq = vm_run(&p_qsort, st, hp, fr, 512, q_seed, 0, 1024);

        int64_t m_seed = 1337 + (int64_t)r * 97;
        VmOut rm = vm_run(&p_matmul, st, hp, fr, m_seed, 0, 0, 768);

        int64_t a_bound = 200 + (r % 4) * 20;
        VmOut ra = vm_run(&p_ack, st, hp, fr, 3, 5, a_bound, 0);

        total_insns += rs.insns + rq.insns + rm.insns + ra.insns;
        total_primes += rs.top;
        sort_ck ^= rq.top;
        matmul_trace += rm.top;
        ack_sum += ra.top;

        chk = fnv64_u32(chk, rs.top);
        chk = fnv64_u32(chk, rs.hval);
        chk = fnv64_u32(chk, rs.insns);
        chk = fnv64_u32(chk, rq.top);
        chk = fnv64_u32(chk, rq.hval);
        chk = fnv64_u32(chk, rq.insns);
        chk = fnv64_u32(chk, rm.top);
        chk = fnv64_u32(chk, rm.hval);
        chk = fnv64_u32(chk, rm.insns);
        chk = fnv64_u32(chk, ra.top);
        chk = fnv64_u32(chk, ra.hval);
        chk = fnv64_u32(chk, ra.insns);
    }

    printf("bytecode_vm scale=%d runs=%d insns=%lld\n", scale, runs, (long long)total_insns);
    printf("result primes=%lld sort_ck=%lld matmul_trace=%lld ack=%lld fnv64=%016llx\n",
           (long long)total_primes,
           (long long)sort_ck,
           (long long)matmul_trace,
           (long long)ack_sum,
           (unsigned long long)chk);

    free(st);
    free(hp);
    free(fr);
    cb_free(&p_sieve);
    cb_free(&p_qsort);
    cb_free(&p_matmul);
    cb_free(&p_ack);
    return 0;
}
