#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum {
    BASE_ROUNDS = 8,
    FRAME_SLOTS = 8,
    STACK_CAP = 256,
    CSTACK_CAP = 256,
    LOCALS_CAP = 512,
    OP_CONST = 0,
    OP_ADD = 1,
    OP_SUB = 2,
    OP_MUL = 3,
    OP_DIV = 4,
    OP_MOD = 5,
    OP_AND = 6,
    OP_OR = 7,
    OP_XOR = 8,
    OP_SHL = 9,
    OP_SHR = 10,
    OP_LT = 11,
    OP_EQ = 12,
    OP_JMP = 13,
    OP_JZ = 14,
    OP_CALL = 15,
    OP_RET = 16,
    OP_LOAD_LOCAL = 17,
    OP_STORE_LOCAL = 18,
    OP_LOAD_MEM = 19,
    OP_STORE_MEM = 20,
    OP_DUP = 21,
    OP_SWAP = 22,
    OP_HALT = 23,
    OP_POP = 24
};

static const int64_t MASK32 = 4294967295LL;

static int64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (int64_t)ts.tv_sec * 1000000000LL + (int64_t)ts.tv_nsec;
}

static uint32_t fnv1a_step(uint32_t h, int64_t v) {
    return (uint32_t)(((uint64_t)(h ^ (uint32_t)(v & MASK32)) * 16777619ULL) & 0xFFFFFFFFULL);
}

typedef struct {
    int64_t *data;
    int len;
    int cap;
} CodeBuf;

static void cb_init(CodeBuf *b) {
    b->cap = 256;
    b->len = 0;
    b->data = (int64_t *)malloc((size_t)b->cap * sizeof(int64_t));
}

static void cb_free(CodeBuf *b) {
    free(b->data);
    b->data = NULL;
    b->len = 0;
    b->cap = 0;
}

static void ins(CodeBuf *b, int64_t op, int64_t arg) {
    if (b->len + 2 > b->cap) {
        b->cap *= 2;
        b->data = (int64_t *)realloc(b->data, (size_t)b->cap * sizeof(int64_t));
    }
    b->data[b->len++] = op;
    b->data[b->len++] = arg;
}

static int pc_of(const CodeBuf *b) { return b->len / 2; }

static void patch_arg(CodeBuf *b, int at_pc, int target) {
    b->data[at_pc * 2 + 1] = (int64_t)target;
}

static int64_t exec_binop(int64_t op, int64_t a, int64_t b) {
    switch (op) {
        case OP_ADD: return a + b;
        case OP_SUB: return a - b;
        case OP_MUL: return a * b;
        case OP_DIV: return (b == 0) ? 0 : (a / b);
        case OP_MOD: return (b == 0) ? 0 : (a % b);
        case OP_AND: return a & b;
        case OP_OR:  return a | b;
        case OP_XOR: return a ^ b;
        case OP_SHL: return (int64_t)(((uint64_t)a << ((uint64_t)b & 31ULL)) & 0xFFFFFFFFULL);
        case OP_SHR: return (int64_t)(((uint64_t)a & 0xFFFFFFFFULL) >> ((uint64_t)b & 31ULL));
        case OP_LT:  return (a < b) ? 1 : 0;
        default:     return (a == b) ? 1 : 0;
    }
}

static uint32_t hash_mem(const int64_t *mem, int n) {
    uint32_t h = 2166136261u;
    for (int i = 0; i < n; i++) h = fnv1a_step(h, mem[i]);
    return h;
}

typedef struct {
    int64_t top_val;
    uint32_t mem_hash;
    int64_t insns;
} VmResult;

static VmResult vm_run(const CodeBuf *code, int mem_size) {
    int64_t st[STACK_CAP], cst[CSTACK_CAP], loc[LOCALS_CAP];
    int64_t *mem = (int64_t *)calloc((size_t)mem_size, sizeof(int64_t));
    memset(st, 0, sizeof(st));
    memset(cst, 0, sizeof(cst));
    memset(loc, 0, sizeof(loc));

    int sp = 0, csp = 0, fp = 0, pc = 0, halted = 0;
    int ncode = code->len / 2;
    int64_t insns = 0;

    while (!halted && pc >= 0 && pc < ncode) {
        int64_t op = code->data[pc * 2];
        int64_t arg = code->data[pc * 2 + 1];
        insns++;
        if (op == OP_CONST) {
            st[sp++] = arg; pc++;
        } else if (op >= OP_ADD && op <= OP_EQ) {
            st[sp - 2] = exec_binop(op, st[sp - 2], st[sp - 1]);
            sp--; pc++;
        } else if (op == OP_JMP) {
            pc = (int)arg;
        } else if (op == OP_JZ) {
            pc = (st[--sp] == 0) ? (int)arg : (pc + 1);
        } else if (op == OP_CALL) {
            cst[csp] = (int64_t)(pc + 1);
            cst[csp + 1] = (int64_t)fp;
            csp += 2; fp += FRAME_SLOTS; pc = (int)arg;
        } else if (op == OP_RET) {
            pc = (int)cst[csp - 2]; fp = (int)cst[csp - 1]; csp -= 2;
        } else if (op == OP_LOAD_LOCAL) {
            st[sp++] = loc[fp + (int)arg]; pc++;
        } else if (op == OP_STORE_LOCAL) {
            loc[fp + (int)arg] = st[--sp]; pc++;
        } else if (op == OP_LOAD_MEM) {
            int addr = (int)st[sp - 1];
            st[sp - 1] = (addr >= 0 && addr < mem_size) ? mem[addr] : 0;
            pc++;
        } else if (op == OP_STORE_MEM) {
            int64_t val = st[sp - 1];
            int addr = (int)st[sp - 2];
            if (addr >= 0 && addr < mem_size) mem[addr] = val;
            sp -= 2; pc++;
        } else if (op == OP_DUP) {
            st[sp] = st[sp - 1]; sp++; pc++;
        } else if (op == OP_SWAP) {
            int64_t top = st[sp - 1];
            st[sp - 1] = st[sp - 2]; st[sp - 2] = top; pc++;
        } else if (op == OP_POP) {
            sp--; pc++;
        } else {
            halted = 1;
        }
    }

    VmResult res = { (sp > 0) ? st[sp - 1] : 0, hash_mem(mem, mem_size), insns };
    free(mem);
    return res;
}

static void build_fib_prog(CodeBuf *c, int n_iter, int n_rec) {
    ins(c, OP_CONST, n_iter); int j_call_iter = pc_of(c); ins(c, OP_CALL, 0);
    ins(c, OP_CONST, 0); ins(c, OP_SWAP, 0); ins(c, OP_STORE_MEM, 0);
    ins(c, OP_CONST, n_rec); int j_call_rec = pc_of(c); ins(c, OP_CALL, 0);
    ins(c, OP_DUP, 0); ins(c, OP_CONST, 1); ins(c, OP_SWAP, 0); ins(c, OP_STORE_MEM, 0);
    ins(c, OP_CONST, 0); ins(c, OP_LOAD_MEM, 0); ins(c, OP_XOR, 0);
    ins(c, OP_DUP, 0); ins(c, OP_POP, 0); ins(c, OP_HALT, 0);

    int iter_pc = pc_of(c);
    ins(c, OP_STORE_LOCAL, 0); ins(c, OP_CONST, 0); ins(c, OP_STORE_LOCAL, 1);
    ins(c, OP_CONST, 1); ins(c, OP_STORE_LOCAL, 2); ins(c, OP_CONST, 0); ins(c, OP_STORE_LOCAL, 3);
    int loop_pc = pc_of(c);
    ins(c, OP_LOAD_LOCAL, 3); ins(c, OP_LOAD_LOCAL, 0); ins(c, OP_LT, 0);
    int j_iter_done = pc_of(c); ins(c, OP_JZ, 0);
    ins(c, OP_LOAD_LOCAL, 1); ins(c, OP_LOAD_LOCAL, 2); ins(c, OP_ADD, 0);
    ins(c, OP_LOAD_LOCAL, 2); ins(c, OP_STORE_LOCAL, 1); ins(c, OP_STORE_LOCAL, 2);
    ins(c, OP_LOAD_LOCAL, 3); ins(c, OP_CONST, 1); ins(c, OP_ADD, 0);
    ins(c, OP_STORE_LOCAL, 3); ins(c, OP_JMP, loop_pc);
    int iter_end = pc_of(c);
    ins(c, OP_LOAD_LOCAL, 1); ins(c, OP_RET, 0);

    int rec_pc = pc_of(c);
    ins(c, OP_STORE_LOCAL, 0); ins(c, OP_LOAD_LOCAL, 0); ins(c, OP_CONST, 2); ins(c, OP_LT, 0);
    int j_rec_body = pc_of(c); ins(c, OP_JZ, 0);
    ins(c, OP_LOAD_LOCAL, 0); ins(c, OP_RET, 0);
    int rec_body = pc_of(c);
    ins(c, OP_LOAD_LOCAL, 0); ins(c, OP_CONST, 1); ins(c, OP_SUB, 0); ins(c, OP_CALL, rec_pc);
    ins(c, OP_LOAD_LOCAL, 0); ins(c, OP_CONST, 2); ins(c, OP_SUB, 0); ins(c, OP_CALL, rec_pc);
    ins(c, OP_ADD, 0); ins(c, OP_RET, 0);

    patch_arg(c, j_call_iter, iter_pc);
    patch_arg(c, j_call_rec, rec_pc);
    patch_arg(c, j_iter_done, iter_end);
    patch_arg(c, j_rec_body, rec_body);
}

static void build_sieve_prog(CodeBuf *c, int limit) {
    ins(c, OP_CONST, 2); ins(c, OP_STORE_LOCAL, 0);
    int lp_init = pc_of(c);
    ins(c, OP_LOAD_LOCAL, 0); ins(c, OP_CONST, limit); ins(c, OP_LT, 0);
    int j_init_end = pc_of(c); ins(c, OP_JZ, 0);
    ins(c, OP_LOAD_LOCAL, 0); ins(c, OP_CONST, 1); ins(c, OP_STORE_MEM, 0);
    ins(c, OP_LOAD_LOCAL, 0); ins(c, OP_CONST, 1); ins(c, OP_ADD, 0);
    ins(c, OP_STORE_LOCAL, 0); ins(c, OP_JMP, lp_init);
    int init_end = pc_of(c);

    ins(c, OP_CONST, 2); ins(c, OP_STORE_LOCAL, 0);
    int lp_outer = pc_of(c);
    ins(c, OP_LOAD_LOCAL, 0); ins(c, OP_DUP, 0); ins(c, OP_MUL, 0);
    ins(c, OP_CONST, limit); ins(c, OP_LT, 0);
    int j_outer_end = pc_of(c); ins(c, OP_JZ, 0);
    ins(c, OP_LOAD_LOCAL, 0); ins(c, OP_LOAD_MEM, 0);
    int j_skip = pc_of(c); ins(c, OP_JZ, 0);
    ins(c, OP_LOAD_LOCAL, 0); ins(c, OP_DUP, 0); ins(c, OP_MUL, 0); ins(c, OP_STORE_LOCAL, 1);
    int lp_inner = pc_of(c);
    ins(c, OP_LOAD_LOCAL, 1); ins(c, OP_CONST, limit); ins(c, OP_LT, 0);
    int j_inner_end = pc_of(c); ins(c, OP_JZ, 0);
    ins(c, OP_LOAD_LOCAL, 1); ins(c, OP_CONST, 0); ins(c, OP_STORE_MEM, 0);
    ins(c, OP_LOAD_LOCAL, 1); ins(c, OP_LOAD_LOCAL, 0); ins(c, OP_ADD, 0);
    ins(c, OP_STORE_LOCAL, 1); ins(c, OP_JMP, lp_inner);
    int skip_pc = pc_of(c);
    ins(c, OP_LOAD_LOCAL, 0); ins(c, OP_CONST, 1); ins(c, OP_ADD, 0);
    ins(c, OP_STORE_LOCAL, 0); ins(c, OP_JMP, lp_outer);
    int outer_end = pc_of(c);

    ins(c, OP_CONST, 0); ins(c, OP_STORE_LOCAL, 2);
    ins(c, OP_CONST, 0); ins(c, OP_STORE_LOCAL, 3);
    ins(c, OP_CONST, 2); ins(c, OP_STORE_LOCAL, 0);
    int lp_sum = pc_of(c);
    ins(c, OP_LOAD_LOCAL, 0); ins(c, OP_CONST, limit); ins(c, OP_LT, 0);
    int j_sum_end = pc_of(c); ins(c, OP_JZ, 0);
    ins(c, OP_LOAD_LOCAL, 0); ins(c, OP_LOAD_MEM, 0);
    int j_not_prime = pc_of(c); ins(c, OP_JZ, 0);
    ins(c, OP_LOAD_LOCAL, 2); ins(c, OP_CONST, 1); ins(c, OP_ADD, 0); ins(c, OP_STORE_LOCAL, 2);
    ins(c, OP_LOAD_LOCAL, 3); ins(c, OP_LOAD_LOCAL, 0); ins(c, OP_LOAD_LOCAL, 2);
    ins(c, OP_CONST, 97); ins(c, OP_MOD, 0); ins(c, OP_CONST, 1); ins(c, OP_ADD, 0);
    ins(c, OP_MUL, 0); ins(c, OP_LOAD_LOCAL, 0); ins(c, OP_CONST, 3); ins(c, OP_DIV, 0);
    ins(c, OP_ADD, 0); ins(c, OP_ADD, 0); ins(c, OP_CONST, 1000000007); ins(c, OP_MOD, 0);
    ins(c, OP_STORE_LOCAL, 3);
    int not_prime = pc_of(c);
    ins(c, OP_LOAD_LOCAL, 0); ins(c, OP_CONST, 1); ins(c, OP_ADD, 0);
    ins(c, OP_STORE_LOCAL, 0); ins(c, OP_JMP, lp_sum);
    int sum_end = pc_of(c);
    ins(c, OP_LOAD_LOCAL, 3); ins(c, OP_LOAD_LOCAL, 2); ins(c, OP_ADD, 0); ins(c, OP_HALT, 0);

    patch_arg(c, j_init_end, init_end);
    patch_arg(c, j_outer_end, outer_end);
    patch_arg(c, j_skip, skip_pc);
    patch_arg(c, j_inner_end, skip_pc);
    patch_arg(c, j_sum_end, sum_end);
    patch_arg(c, j_not_prime, not_prime);
}

static void build_matmul_prog(CodeBuf *c, int n, int seed) {
    int nn = n * n;
    ins(c, OP_CONST, seed); ins(c, OP_STORE_LOCAL, 5);
    ins(c, OP_CONST, 0); ins(c, OP_STORE_LOCAL, 0);
    int lp_init = pc_of(c);
    ins(c, OP_LOAD_LOCAL, 0); ins(c, OP_CONST, nn); ins(c, OP_LT, 0);
    int j_init_end = pc_of(c); ins(c, OP_JZ, 0);
    ins(c, OP_LOAD_LOCAL, 5); ins(c, OP_CONST, 1103515245); ins(c, OP_MUL, 0);
    ins(c, OP_CONST, 12345); ins(c, OP_ADD, 0); ins(c, OP_CONST, 2147483647);
    ins(c, OP_AND, 0); ins(c, OP_STORE_LOCAL, 5);
    ins(c, OP_LOAD_LOCAL, 0); ins(c, OP_LOAD_LOCAL, 5); ins(c, OP_CONST, 31);
    ins(c, OP_MOD, 0); ins(c, OP_CONST, 15); ins(c, OP_SUB, 0); ins(c, OP_STORE_MEM, 0);
    ins(c, OP_LOAD_LOCAL, 0); ins(c, OP_CONST, nn); ins(c, OP_ADD, 0);
    ins(c, OP_LOAD_LOCAL, 5); ins(c, OP_CONST, 7); ins(c, OP_SHR, 0);
    ins(c, OP_CONST, 31); ins(c, OP_MOD, 0); ins(c, OP_CONST, 15);
    ins(c, OP_SUB, 0); ins(c, OP_STORE_MEM, 0);
    ins(c, OP_LOAD_LOCAL, 0); ins(c, OP_CONST, 1); ins(c, OP_ADD, 0);
    ins(c, OP_STORE_LOCAL, 0); ins(c, OP_JMP, lp_init);
    patch_arg(c, j_init_end, pc_of(c));

    ins(c, OP_CONST, 0); ins(c, OP_STORE_LOCAL, 0);
    int lp_i = pc_of(c);
    ins(c, OP_LOAD_LOCAL, 0); ins(c, OP_CONST, n); ins(c, OP_LT, 0);
    int j_i_end = pc_of(c); ins(c, OP_JZ, 0);
    ins(c, OP_CONST, 0); ins(c, OP_STORE_LOCAL, 1);
    int lp_j = pc_of(c);
    ins(c, OP_LOAD_LOCAL, 1); ins(c, OP_CONST, n); ins(c, OP_LT, 0);
    int j_j_end = pc_of(c); ins(c, OP_JZ, 0);
    ins(c, OP_CONST, 0); ins(c, OP_STORE_LOCAL, 3);
    ins(c, OP_CONST, 0); ins(c, OP_STORE_LOCAL, 2);
    int lp_k = pc_of(c);
    ins(c, OP_LOAD_LOCAL, 2); ins(c, OP_CONST, n); ins(c, OP_LT, 0);
    int j_k_end = pc_of(c); ins(c, OP_JZ, 0);
    ins(c, OP_LOAD_LOCAL, 0); ins(c, OP_CONST, n); ins(c, OP_MUL, 0);
    ins(c, OP_LOAD_LOCAL, 2); ins(c, OP_ADD, 0); ins(c, OP_LOAD_MEM, 0);
    ins(c, OP_LOAD_LOCAL, 2); ins(c, OP_CONST, n); ins(c, OP_MUL, 0);
    ins(c, OP_LOAD_LOCAL, 1); ins(c, OP_ADD, 0); ins(c, OP_CONST, nn);
    ins(c, OP_ADD, 0); ins(c, OP_LOAD_MEM, 0); ins(c, OP_MUL, 0);
    ins(c, OP_LOAD_LOCAL, 3); ins(c, OP_ADD, 0); ins(c, OP_STORE_LOCAL, 3);
    ins(c, OP_LOAD_LOCAL, 2); ins(c, OP_CONST, 1); ins(c, OP_ADD, 0);
    ins(c, OP_STORE_LOCAL, 2); ins(c, OP_JMP, lp_k);
    int k_end = pc_of(c);
    ins(c, OP_LOAD_LOCAL, 0); ins(c, OP_CONST, n); ins(c, OP_MUL, 0);
    ins(c, OP_LOAD_LOCAL, 1); ins(c, OP_ADD, 0); ins(c, OP_CONST, nn * 2);
    ins(c, OP_ADD, 0); ins(c, OP_LOAD_LOCAL, 3); ins(c, OP_STORE_MEM, 0);
    ins(c, OP_LOAD_LOCAL, 1); ins(c, OP_CONST, 1); ins(c, OP_ADD, 0);
    ins(c, OP_STORE_LOCAL, 1); ins(c, OP_JMP, lp_j);
    int j_end = pc_of(c);
    ins(c, OP_LOAD_LOCAL, 0); ins(c, OP_CONST, 1); ins(c, OP_ADD, 0);
    ins(c, OP_STORE_LOCAL, 0); ins(c, OP_JMP, lp_i);
    int i_end = pc_of(c);

    ins(c, OP_CONST, 0); ins(c, OP_STORE_LOCAL, 4);
    ins(c, OP_CONST, 0); ins(c, OP_STORE_LOCAL, 0);
    int lp_f = pc_of(c);
    ins(c, OP_LOAD_LOCAL, 0); ins(c, OP_CONST, nn); ins(c, OP_LT, 0);
    int j_f_end = pc_of(c); ins(c, OP_JZ, 0);
    ins(c, OP_LOAD_LOCAL, 4); ins(c, OP_CONST, 5); ins(c, OP_SHL, 0);
    ins(c, OP_LOAD_LOCAL, 4); ins(c, OP_CONST, 3); ins(c, OP_SHR, 0); ins(c, OP_OR, 0);
    ins(c, OP_LOAD_LOCAL, 0); ins(c, OP_CONST, nn * 2); ins(c, OP_ADD, 0);
    ins(c, OP_LOAD_MEM, 0); ins(c, OP_CONST, MASK32); ins(c, OP_AND, 0);
    ins(c, OP_XOR, 0); ins(c, OP_STORE_LOCAL, 4);
    ins(c, OP_LOAD_LOCAL, 0); ins(c, OP_CONST, 1); ins(c, OP_ADD, 0);
    ins(c, OP_STORE_LOCAL, 0); ins(c, OP_JMP, lp_f);
    int f_end = pc_of(c);
    ins(c, OP_LOAD_LOCAL, 4); ins(c, OP_HALT, 0);

    patch_arg(c, j_i_end, i_end);
    patch_arg(c, j_j_end, j_end);
    patch_arg(c, j_k_end, k_end);
    patch_arg(c, j_f_end, f_end);
}

static void build_crc32_prog(CodeBuf *c, int len, int seed) {
    ins(c, OP_CONST, seed); ins(c, OP_STORE_LOCAL, 3);
    ins(c, OP_CONST, 0); ins(c, OP_STORE_LOCAL, 0);
    int lp_init = pc_of(c);
    ins(c, OP_LOAD_LOCAL, 0); ins(c, OP_CONST, len); ins(c, OP_LT, 0);
    int j_init_end = pc_of(c); ins(c, OP_JZ, 0);
    ins(c, OP_LOAD_LOCAL, 3); ins(c, OP_CONST, 1103515245); ins(c, OP_MUL, 0);
    ins(c, OP_CONST, 12345); ins(c, OP_ADD, 0); ins(c, OP_CONST, 2147483647);
    ins(c, OP_AND, 0); ins(c, OP_STORE_LOCAL, 3);
    ins(c, OP_LOAD_LOCAL, 0); ins(c, OP_LOAD_LOCAL, 3); ins(c, OP_CONST, 8);
    ins(c, OP_SHR, 0); ins(c, OP_CONST, 255); ins(c, OP_AND, 0); ins(c, OP_STORE_MEM, 0);
    ins(c, OP_LOAD_LOCAL, 0); ins(c, OP_CONST, 1); ins(c, OP_ADD, 0);
    ins(c, OP_STORE_LOCAL, 0); ins(c, OP_JMP, lp_init);
    int init_end = pc_of(c);

    ins(c, OP_CONST, MASK32); ins(c, OP_STORE_LOCAL, 2);
    ins(c, OP_CONST, 0); ins(c, OP_STORE_LOCAL, 0);
    int lp_byte = pc_of(c);
    ins(c, OP_LOAD_LOCAL, 0); ins(c, OP_CONST, len); ins(c, OP_LT, 0);
    int j_byte_end = pc_of(c); ins(c, OP_JZ, 0);
    ins(c, OP_LOAD_LOCAL, 2); ins(c, OP_LOAD_LOCAL, 0); ins(c, OP_LOAD_MEM, 0);
    ins(c, OP_XOR, 0); ins(c, OP_STORE_LOCAL, 2);
    ins(c, OP_CONST, 0); ins(c, OP_STORE_LOCAL, 1);
    int lp_bit = pc_of(c);
    ins(c, OP_LOAD_LOCAL, 1); ins(c, OP_CONST, 8); ins(c, OP_LT, 0);
    int j_bit_end = pc_of(c); ins(c, OP_JZ, 0);
    ins(c, OP_LOAD_LOCAL, 2); ins(c, OP_CONST, 1); ins(c, OP_AND, 0);
    ins(c, OP_CONST, 1); ins(c, OP_EQ, 0);
    int j_no_poly = pc_of(c); ins(c, OP_JZ, 0);
    ins(c, OP_LOAD_LOCAL, 2); ins(c, OP_CONST, 1); ins(c, OP_SHR, 0);
    ins(c, OP_CONST, 3988292384LL); ins(c, OP_XOR, 0); ins(c, OP_STORE_LOCAL, 2);
    int j_after_bit = pc_of(c); ins(c, OP_JMP, 0);
    int no_poly = pc_of(c);
    ins(c, OP_LOAD_LOCAL, 2); ins(c, OP_CONST, 1); ins(c, OP_SHR, 0); ins(c, OP_STORE_LOCAL, 2);
    int after_bit = pc_of(c);
    ins(c, OP_LOAD_LOCAL, 1); ins(c, OP_CONST, 1); ins(c, OP_ADD, 0);
    ins(c, OP_STORE_LOCAL, 1); ins(c, OP_JMP, lp_bit);
    int bit_end = pc_of(c);
    ins(c, OP_LOAD_LOCAL, 0); ins(c, OP_CONST, 1); ins(c, OP_ADD, 0);
    ins(c, OP_STORE_LOCAL, 0); ins(c, OP_JMP, lp_byte);
    int byte_end = pc_of(c);
    ins(c, OP_LOAD_LOCAL, 2); ins(c, OP_CONST, MASK32); ins(c, OP_XOR, 0); ins(c, OP_HALT, 0);

    patch_arg(c, j_init_end, init_end);
    patch_arg(c, j_byte_end, byte_end);
    patch_arg(c, j_bit_end, bit_end);
    patch_arg(c, j_no_poly, no_poly);
    patch_arg(c, j_after_bit, after_bit);
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        int v = atoi(argv[1]);
        if (v > 0) scale = v;
    }
    int rounds = scale * BASE_ROUNDS;

    int64_t t0 = now_ns();
    int64_t insns = 0, fib_acc = 0, sieve_acc = 0, mat_acc = 0, crc_acc = 0;
    uint32_t ck = 2166136261u;

    for (int r = 0; r < rounds; r++) {
        CodeBuf cf, cs, cm, cc;
        cb_init(&cf); build_fib_prog(&cf, 32 + (r % 4), 17 + (r % 2));
        VmResult rf = vm_run(&cf, 16);
        cb_free(&cf);

        cb_init(&cs); build_sieve_prog(&cs, 1500 + (r % 4) * 100);
        VmResult rs = vm_run(&cs, 2048);
        cb_free(&cs);

        cb_init(&cm); build_matmul_prog(&cm, 12, 1337 + r * 97);
        VmResult rm = vm_run(&cm, 512);
        cb_free(&cm);

        cb_init(&cc); build_crc32_prog(&cc, 256, 424242 + r * 131);
        VmResult rc = vm_run(&cc, 300);
        cb_free(&cc);

        insns += rf.insns + rs.insns + rm.insns + rc.insns;
        fib_acc = (fib_acc + rf.top_val) & MASK32;
        sieve_acc = (sieve_acc + rs.top_val) & MASK32;
        mat_acc ^= rm.top_val;
        crc_acc ^= rc.top_val;

        ck = fnv1a_step(fnv1a_step(ck, rf.top_val), (int64_t)rf.mem_hash);
        ck = fnv1a_step(fnv1a_step(ck, rs.top_val), (int64_t)rs.mem_hash);
        ck = fnv1a_step(fnv1a_step(ck, rm.top_val), (int64_t)rm.mem_hash);
        ck = fnv1a_step(fnv1a_step(ck, rc.top_val), (int64_t)rc.mem_hash);
    }
    int64_t t1 = now_ns();

    printf("bench=wasm_vm scale=%d rounds=%d insns=%lld\n", scale, rounds, (long long)insns);
    printf("stats fib=%lld sieve=%lld matmul=%lld crc32=%lld checksum=%u\n",
           (long long)fib_acc, (long long)sieve_acc, (long long)mat_acc,
           (long long)crc_acc, ck);
    fprintf(stderr, "elapsed_ns=%lld\n", (long long)(t1 - t0));
    return 0;
}
