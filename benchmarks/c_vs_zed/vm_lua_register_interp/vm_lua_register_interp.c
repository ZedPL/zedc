/*
 * Lua-Style Register-Based Bytecode VM Interpreter (24 Opcodes) Executing
 * Recursive & Iterative Guest Programs with Tables and Closures (C99).
 *
 * Bit-exact C99 counterpart to `vm_lua_register_interp.zed`.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BASE_ROUNDS = 120,
    M31 = 2147483647,
    LCG_MUL = 1103515245,
    LCG_INC = 12345,
    SEED_BASE = 246813579,
    SEED_STRIDE = 26544357,
    ALL_OPS_MASK = 16777215,
    MAX_REGS = 512,
    MAX_FRAMES = 128,
    MAX_HEAP = 2048,
    MAX_TABLES = 64,
    MAX_CLOSURES = 64,
    MAX_UPVALS = 256,
    MAX_CODE = 256,
    MAX_CONSTS = 16,
    MAX_PROTOS = 8,
    MAX_STEPS = 2000000
};

enum {
    OP_MOVE = 0,
    OP_LOADI = 1,
    OP_LOADK = 2,
    OP_ADD = 3,
    OP_SUB = 4,
    OP_MUL = 5,
    OP_DIV = 6,
    OP_MOD = 7,
    OP_BAND = 8,
    OP_BXOR = 9,
    OP_SHR = 10,
    OP_ADDI = 11,
    OP_JMP = 12,
    OP_EQ = 13,
    OP_LT = 14,
    OP_LE = 15,
    OP_FORLOOP = 16,
    OP_NEWTABLE = 17,
    OP_GETTABLE = 18,
    OP_SETTABLE = 19,
    OP_CLOSURE = 20,
    OP_GETUPVAL = 21,
    OP_CALL = 22,
    OP_RETURN = 23
};

static const uint64_t M32 = 4294967295ULL;
static const uint64_t FNV_INIT_HI = 3421674724ULL;
static const uint64_t FNV_INIT_LO = 2216829733ULL;

typedef struct {
    uint64_t hi;
    uint64_t lo;
} U64;

typedef struct {
    int64_t code[MAX_CODE];
    int64_t code_len;
    int64_t consts[MAX_CONSTS];
    int64_t proto_start[MAX_PROTOS];
} VmProgram;

typedef struct {
    int64_t regs[MAX_REGS];
    int64_t f_pc[MAX_FRAMES];
    int64_t f_base[MAX_FRAMES];
    int64_t f_cl[MAX_FRAMES];
    int64_t f_ret[MAX_FRAMES];
    int64_t f_nret[MAX_FRAMES];
    int64_t heap[MAX_HEAP];
    int64_t tbl_off[MAX_TABLES];
    int64_t tbl_len[MAX_TABLES];
    int64_t cl_proto[MAX_CLOSURES];
    int64_t cl_up_off[MAX_CLOSURES];
    int64_t cl_up_cnt[MAX_CLOSURES];
    int64_t upvals[MAX_UPVALS];
} VmState;

typedef struct {
    int64_t value;
    int64_t insts;
    int64_t calls;
    int64_t tables;
    int64_t closures;
    int64_t op_mask;
    int64_t err;
} RunResult;

typedef struct {
    int64_t total_insts;
    int64_t total_calls;
    int64_t total_tables;
    int64_t total_closures;
    int64_t op_mask;
    int64_t err_count;
    U64 h;
} BenchSummary;

static int64_t lcg_next(int64_t s) {
    return ((s & M31) * (int64_t)LCG_MUL + (int64_t)LCG_INC) & M31;
}

static U64 fnv_init(void) {
    U64 h;
    h.hi = FNV_INIT_HI;
    h.lo = FNV_INIT_LO;
    return h;
}

static U64 fnv_i64(U64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; ++k) {
        uint64_t byte = (uv >> (k * 8)) & 255ULL;
        uint64_t x = h.lo ^ byte;
        uint64_t prod = x * 435ULL;
        uint64_t nh = (h.hi * 435ULL + (prod >> 32) + (x & 16777215ULL) * 256ULL) & M32;
        h.hi = nh;
        h.lo = prod & M32;
    }
    return h;
}

static int64_t enc_abc(int64_t op, int64_t a, int64_t b, int64_t c) {
    return (op & 63) | ((a & 255) << 6) | ((b & 255) << 14) | ((c & 255) << 22);
}

static int64_t enc_abx(int64_t op, int64_t a, int64_t bx) {
    return (op & 63) | ((a & 255) << 6) | ((bx & 65535) << 14);
}

static int64_t enc_asbx(int64_t op, int64_t a, int64_t sbx) {
    return enc_abx(op, a, sbx + 32768);
}

static int64_t enc_sc(int64_t op, int64_t a, int64_t b, int64_t sc) {
    return enc_abc(op, a, b, sc + 128);
}

static void emit(VmProgram *p, int64_t ins) {
    p->code[p->code_len++] = ins;
}

static void build_program(VmProgram *p) {
    memset(p, 0, sizeof(*p));
    p->consts[0] = LCG_MUL;
    p->consts[1] = LCG_INC;
    p->consts[2] = M31;
    p->consts[3] = SEED_STRIDE;
    p->consts[4] = 65521;
    p->consts[5] = 997;
    p->consts[6] = 1;
    p->consts[7] = 3;

    /* Proto 0: rec_fib_closure(self_cl, n) with upvalues (up0, up1) */
    p->proto_start[0] = p->code_len;
    emit(p, enc_asbx(OP_LOADI, 2, 1));
    emit(p, enc_abc(OP_LE, 0, 1, 2));
    emit(p, enc_asbx(OP_JMP, 0, 3));
    emit(p, enc_abc(OP_GETUPVAL, 3, 0, 0));
    emit(p, enc_abc(OP_ADD, 3, 1, 3));
    emit(p, enc_abc(OP_RETURN, 3, 1, 0));
    emit(p, enc_abc(OP_MOVE, 3, 0, 0));
    emit(p, enc_abc(OP_MOVE, 4, 0, 0));
    emit(p, enc_sc(OP_ADDI, 5, 1, -1));
    emit(p, enc_abc(OP_CALL, 3, 2, 1));
    emit(p, enc_abc(OP_MOVE, 4, 0, 0));
    emit(p, enc_abc(OP_MOVE, 5, 0, 0));
    emit(p, enc_sc(OP_ADDI, 6, 1, -2));
    emit(p, enc_abc(OP_CALL, 4, 2, 1));
    emit(p, enc_abc(OP_ADD, 3, 3, 4));
    emit(p, enc_abc(OP_GETUPVAL, 4, 1, 0));
    emit(p, enc_abc(OP_ADD, 3, 3, 4));
    emit(p, enc_abx(OP_LOADK, 4, 2));
    emit(p, enc_abc(OP_BAND, 3, 3, 4));
    emit(p, enc_abc(OP_RETURN, 3, 1, 0));

    /* Proto 1: driver_rec(n, up0, up1) */
    p->proto_start[1] = p->code_len;
    emit(p, enc_abc(OP_MOVE, 4, 1, 0));
    emit(p, enc_abc(OP_MOVE, 5, 2, 0));
    emit(p, enc_abc(OP_CLOSURE, 3, 0, 2));
    emit(p, enc_abc(OP_MOVE, 4, 3, 0));
    emit(p, enc_abc(OP_MOVE, 5, 0, 0));
    emit(p, enc_abc(OP_CALL, 3, 2, 1));
    emit(p, enc_abc(OP_RETURN, 3, 1, 0));

    /* Proto 2: table_sieve_sort(seed, len) */
    p->proto_start[2] = p->code_len;
    emit(p, enc_abc(OP_NEWTABLE, 2, 1, 0));
    emit(p, enc_abx(OP_LOADK, 3, 0));
    emit(p, enc_abx(OP_LOADK, 4, 1));
    emit(p, enc_abx(OP_LOADK, 5, 2));
    emit(p, enc_asbx(OP_LOADI, 6, -1));
    emit(p, enc_sc(OP_ADDI, 7, 1, -1));
    emit(p, enc_asbx(OP_LOADI, 8, 1));
    emit(p, enc_asbx(OP_JMP, 0, 6));
    emit(p, enc_abc(OP_MUL, 0, 0, 3));
    emit(p, enc_abc(OP_ADD, 0, 0, 4));
    emit(p, enc_abc(OP_BAND, 0, 0, 5));
    emit(p, enc_asbx(OP_LOADI, 10, 8));
    emit(p, enc_abc(OP_SHR, 11, 0, 10));
    emit(p, enc_abc(OP_SETTABLE, 2, 9, 11));
    emit(p, enc_asbx(OP_FORLOOP, 6, -7));
    emit(p, enc_asbx(OP_LOADI, 6, -1));
    emit(p, enc_asbx(OP_LOADI, 7, 2));
    emit(p, enc_asbx(OP_LOADI, 8, 1));
    emit(p, enc_asbx(OP_JMP, 0, 19));
    emit(p, enc_asbx(OP_LOADI, 10, -1));
    emit(p, enc_sc(OP_ADDI, 11, 1, -2));
    emit(p, enc_asbx(OP_LOADI, 12, 1));
    emit(p, enc_asbx(OP_JMP, 0, 14));
    emit(p, enc_abc(OP_GETTABLE, 14, 2, 13));
    emit(p, enc_sc(OP_ADDI, 15, 13, 1));
    emit(p, enc_abc(OP_GETTABLE, 16, 2, 15));
    emit(p, enc_abc(OP_LT, 0, 16, 14));
    emit(p, enc_asbx(OP_JMP, 0, 2));
    emit(p, enc_abc(OP_SETTABLE, 2, 13, 16));
    emit(p, enc_abc(OP_SETTABLE, 2, 15, 14));
    emit(p, enc_abc(OP_GETTABLE, 14, 2, 13));
    emit(p, enc_abx(OP_LOADK, 16, 5));
    emit(p, enc_abc(OP_DIV, 17, 14, 16));
    emit(p, enc_abc(OP_MOD, 18, 14, 16));
    emit(p, enc_abc(OP_SUB, 14, 14, 18));
    emit(p, enc_abc(OP_BXOR, 14, 14, 17));
    emit(p, enc_abc(OP_SETTABLE, 2, 13, 14));
    emit(p, enc_asbx(OP_FORLOOP, 10, -15));
    emit(p, enc_asbx(OP_FORLOOP, 6, -20));
    emit(p, enc_asbx(OP_LOADI, 14, 0));
    emit(p, enc_asbx(OP_LOADI, 6, -1));
    emit(p, enc_sc(OP_ADDI, 7, 1, -1));
    emit(p, enc_asbx(OP_LOADI, 8, 1));
    emit(p, enc_asbx(OP_JMP, 0, 4));
    emit(p, enc_abc(OP_GETTABLE, 15, 2, 9));
    emit(p, enc_abc(OP_ADD, 14, 14, 15));
    emit(p, enc_abc(OP_BXOR, 14, 14, 9));
    emit(p, enc_abc(OP_BAND, 14, 14, 5));
    emit(p, enc_asbx(OP_FORLOOP, 6, -5));
    emit(p, enc_abc(OP_RETURN, 14, 1, 0));

    /* Proto 3: mapper_fn(x, i) with upvalues (mul_k, xor_k, div_k) */
    p->proto_start[3] = p->code_len;
    emit(p, enc_abc(OP_GETUPVAL, 2, 0, 0));
    emit(p, enc_abc(OP_GETUPVAL, 3, 1, 0));
    emit(p, enc_abc(OP_GETUPVAL, 4, 2, 0));
    emit(p, enc_abc(OP_MUL, 5, 0, 2));
    emit(p, enc_abc(OP_ADD, 6, 1, 3));
    emit(p, enc_abc(OP_BXOR, 5, 5, 6));
    emit(p, enc_abc(OP_DIV, 6, 5, 4));
    emit(p, enc_abc(OP_MOD, 7, 0, 4));
    emit(p, enc_abc(OP_ADD, 5, 6, 7));
    emit(p, enc_abc(OP_RETURN, 5, 1, 0));

    /* Proto 4: map_fold_driver(seed, len, mul_k, xor_k, div_k) */
    p->proto_start[4] = p->code_len;
    emit(p, enc_abc(OP_NEWTABLE, 5, 1, 0));
    emit(p, enc_abc(OP_MOVE, 7, 2, 0));
    emit(p, enc_abc(OP_MOVE, 8, 3, 0));
    emit(p, enc_abc(OP_MOVE, 9, 4, 0));
    emit(p, enc_abc(OP_CLOSURE, 6, 3, 3));
    emit(p, enc_abx(OP_LOADK, 7, 3));
    emit(p, enc_abx(OP_LOADK, 8, 2));
    emit(p, enc_asbx(OP_LOADI, 9, 0));
    emit(p, enc_asbx(OP_LOADI, 10, -1));
    emit(p, enc_sc(OP_ADDI, 11, 1, -1));
    emit(p, enc_asbx(OP_LOADI, 12, 1));
    emit(p, enc_asbx(OP_JMP, 0, 11));
    emit(p, enc_abc(OP_MUL, 0, 0, 7));
    emit(p, enc_sc(OP_ADDI, 0, 0, 17));
    emit(p, enc_abc(OP_BAND, 0, 0, 8));
    emit(p, enc_abc(OP_SETTABLE, 5, 13, 0));
    emit(p, enc_abc(OP_MOVE, 14, 6, 0));
    emit(p, enc_abc(OP_GETTABLE, 15, 5, 13));
    emit(p, enc_abc(OP_MOVE, 16, 13, 0));
    emit(p, enc_abc(OP_CALL, 14, 2, 1));
    emit(p, enc_abc(OP_SETTABLE, 5, 13, 14));
    emit(p, enc_abc(OP_ADD, 9, 9, 14));
    emit(p, enc_abc(OP_BAND, 9, 9, 8));
    emit(p, enc_asbx(OP_FORLOOP, 10, -12));
    emit(p, enc_abc(OP_RETURN, 9, 1, 0));

    /* Proto 5: collatz_branch_mix(seed, count) */
    p->proto_start[5] = p->code_len;
    emit(p, enc_asbx(OP_LOADI, 2, 0));
    emit(p, enc_asbx(OP_LOADI, 3, 1));
    emit(p, enc_asbx(OP_LOADI, 4, 3));
    emit(p, enc_abx(OP_LOADK, 5, 4));
    emit(p, enc_asbx(OP_LOADI, 6, -1));
    emit(p, enc_sc(OP_ADDI, 7, 1, -1));
    emit(p, enc_asbx(OP_LOADI, 8, 1));
    emit(p, enc_asbx(OP_JMP, 0, 20));
    emit(p, enc_abc(OP_ADD, 10, 0, 9));
    emit(p, enc_abc(OP_MOD, 10, 10, 5));
    emit(p, enc_sc(OP_ADDI, 10, 10, 2));
    emit(p, enc_asbx(OP_LOADI, 11, 0));
    emit(p, enc_abc(OP_EQ, 1, 10, 3));
    emit(p, enc_asbx(OP_JMP, 0, 12));
    emit(p, enc_asbx(OP_LOADI, 12, 40));
    emit(p, enc_abc(OP_LT, 0, 11, 12));
    emit(p, enc_asbx(OP_JMP, 0, 9));
    emit(p, enc_abc(OP_BAND, 13, 10, 3));
    emit(p, enc_abc(OP_EQ, 1, 13, 3));
    emit(p, enc_asbx(OP_JMP, 0, 2));
    emit(p, enc_abc(OP_SHR, 10, 10, 3));
    emit(p, enc_asbx(OP_JMP, 0, 2));
    emit(p, enc_abc(OP_MUL, 10, 10, 4));
    emit(p, enc_sc(OP_ADDI, 10, 10, 1));
    emit(p, enc_sc(OP_ADDI, 11, 11, 1));
    emit(p, enc_asbx(OP_JMP, 0, -14));
    emit(p, enc_abc(OP_ADD, 2, 2, 11));
    emit(p, enc_abc(OP_BXOR, 2, 2, 10));
    emit(p, enc_asbx(OP_FORLOOP, 6, -21));
    emit(p, enc_abc(OP_RETURN, 2, 1, 0));
}

static RunResult vm_exec(
    const VmProgram *prog,
    VmState *vm,
    int64_t entry_proto,
    const int64_t *args,
    int64_t nargs
) {
    for (int64_t i = 0; i < nargs; ++i) {
        vm->regs[i] = args[i];
    }
    int64_t pc = prog->proto_start[entry_proto];
    int64_t base = 0;
    int64_t fp = 0;
    int64_t cur_cl = 0;
    int64_t heap_top = 0;
    int64_t tbl_cnt = 0;
    int64_t cl_cnt = 0;
    int64_t up_top = 0;
    int64_t insts = 0;
    int64_t calls = 0;
    int64_t op_mask = 0;
    int64_t result = 0;
    int64_t err = 0;
    int done = 0;

    while (!done && insts < MAX_STEPS) {
        int64_t ins = prog->code[pc];
        pc += 1;
        insts += 1;
        int64_t op = ins & 63;
        int64_t a = (ins >> 6) & 255;
        int64_t b = (ins >> 14) & 255;
        int64_t c = (ins >> 22) & 255;
        int64_t bx = (ins >> 14) & 65535;
        int64_t sbx = bx - 32768;
        int64_t sc = c - 128;
        op_mask |= ((int64_t)1 << op);

        if (op == OP_MOVE) {
            vm->regs[base + a] = vm->regs[base + b];
        } else if (op == OP_LOADI) {
            vm->regs[base + a] = sbx;
        } else if (op == OP_LOADK) {
            vm->regs[base + a] = prog->consts[bx];
        } else if (op == OP_ADD) {
            vm->regs[base + a] = vm->regs[base + b] + vm->regs[base + c];
        } else if (op == OP_SUB) {
            vm->regs[base + a] = vm->regs[base + b] - vm->regs[base + c];
        } else if (op == OP_MUL) {
            int64_t lhs = vm->regs[base + b] & M31;
            int64_t rhs = vm->regs[base + c] & M31;
            vm->regs[base + a] = (lhs * rhs) & M31;
        } else if (op == OP_DIV) {
            int64_t d = vm->regs[base + c];
            vm->regs[base + a] = d > 0 ? ((vm->regs[base + b] & M31) / d) : 0;
        } else if (op == OP_MOD) {
            int64_t d = vm->regs[base + c];
            vm->regs[base + a] = d > 0 ? ((vm->regs[base + b] & M31) % d) : 0;
        } else if (op == OP_BAND) {
            vm->regs[base + a] = vm->regs[base + b] & vm->regs[base + c];
        } else if (op == OP_BXOR) {
            vm->regs[base + a] = vm->regs[base + b] ^ vm->regs[base + c];
        } else if (op == OP_SHR) {
            int64_t sh = vm->regs[base + c] & 15;
            vm->regs[base + a] = (vm->regs[base + b] & M31) >> sh;
        } else if (op == OP_ADDI) {
            vm->regs[base + a] = vm->regs[base + b] + sc;
        } else if (op == OP_JMP) {
            pc += sbx;
        } else if (op == OP_EQ) {
            int cond = (vm->regs[base + b] == vm->regs[base + c]) ? 1 : 0;
            if (cond != (a != 0 ? 1 : 0)) {
                pc += 1;
            }
        } else if (op == OP_LT) {
            int cond = (vm->regs[base + b] < vm->regs[base + c]) ? 1 : 0;
            if (cond != (a != 0 ? 1 : 0)) {
                pc += 1;
            }
        } else if (op == OP_LE) {
            int cond = (vm->regs[base + b] <= vm->regs[base + c]) ? 1 : 0;
            if (cond != (a != 0 ? 1 : 0)) {
                pc += 1;
            }
        } else if (op == OP_FORLOOP) {
            int64_t idx = vm->regs[base + a] + vm->regs[base + a + 2];
            vm->regs[base + a] = idx;
            if (idx <= vm->regs[base + a + 1]) {
                vm->regs[base + a + 3] = idx;
                pc += sbx;
            }
        } else if (op == OP_NEWTABLE) {
            int64_t sz = vm->regs[base + b];
            if (sz < 1) {
                sz = 1;
            } else if (sz > 128) {
                sz = 128;
            }
            int64_t tid = tbl_cnt;
            vm->tbl_off[tid] = heap_top;
            vm->tbl_len[tid] = sz;
            for (int64_t k = 0; k < sz; ++k) {
                vm->heap[heap_top + k] = 0;
            }
            heap_top += sz;
            tbl_cnt += 1;
            vm->regs[base + a] = tid;
        } else if (op == OP_GETTABLE) {
            int64_t tid = vm->regs[base + b];
            int64_t len = vm->tbl_len[tid];
            int64_t slot = (vm->regs[base + c] & M31) % len;
            vm->regs[base + a] = vm->heap[vm->tbl_off[tid] + slot];
        } else if (op == OP_SETTABLE) {
            int64_t tid = vm->regs[base + a];
            int64_t len = vm->tbl_len[tid];
            int64_t slot = (vm->regs[base + b] & M31) % len;
            vm->heap[vm->tbl_off[tid] + slot] = vm->regs[base + c];
        } else if (op == OP_CLOSURE) {
            int64_t cid = cl_cnt;
            vm->cl_proto[cid] = b;
            vm->cl_up_off[cid] = up_top;
            vm->cl_up_cnt[cid] = c;
            for (int64_t k = 0; k < c; ++k) {
                vm->upvals[up_top + k] = vm->regs[base + a + 1 + k];
            }
            up_top += c;
            cl_cnt += 1;
            vm->regs[base + a] = cid;
        } else if (op == OP_GETUPVAL) {
            int64_t off = vm->cl_up_off[cur_cl];
            int64_t cnt = vm->cl_up_cnt[cur_cl];
            vm->regs[base + a] = b < cnt ? vm->upvals[off + b] : 0;
        } else if (op == OP_CALL) {
            int64_t cid = vm->regs[base + a];
            vm->f_pc[fp] = pc;
            vm->f_base[fp] = base;
            vm->f_cl[fp] = cur_cl;
            vm->f_ret[fp] = base + a;
            vm->f_nret[fp] = c;
            fp += 1;
            base = base + a + 1;
            cur_cl = cid;
            pc = prog->proto_start[vm->cl_proto[cid]];
            calls += 1;
        } else if (op == OP_RETURN) {
            if (fp == 0) {
                result = vm->regs[base + a];
                done = 1;
            } else {
                int64_t old_base = base;
                fp -= 1;
                pc = vm->f_pc[fp];
                base = vm->f_base[fp];
                cur_cl = vm->f_cl[fp];
                int64_t ret_reg = vm->f_ret[fp];
                int64_t nret = vm->f_nret[fp];
                for (int64_t k = 0; k < nret; ++k) {
                    vm->regs[ret_reg + k] = k < b ? vm->regs[old_base + a + k] : 0;
                }
            }
        } else {
            err += 1;
            done = 1;
        }
    }

    if (!done) {
        err += 1;
    }

    RunResult rr;
    rr.value = result;
    rr.insts = insts;
    rr.calls = calls;
    rr.tables = tbl_cnt;
    rr.closures = cl_cnt;
    rr.op_mask = op_mask;
    rr.err = err;
    return rr;
}

static void run_round(const VmProgram *prog, VmState *vm, int64_t r_idx, BenchSummary *sum) {
    int64_t s = lcg_next((SEED_BASE + r_idx * SEED_STRIDE) & M31);
    int64_t n_rec = 10 + (r_idx % 4);
    int64_t up0 = 1 + ((s >> 8) % 13);
    int64_t up1 = 1 + ((s >> 14) % 19);
    int64_t args0[3] = {n_rec, up0, up1};
    RunResult r0 = vm_exec(prog, vm, 1, args0, 3);

    s = lcg_next(s);
    int64_t tbl_len = 24 + (r_idx % 5) * 6;
    int64_t args1[2] = {s, tbl_len};
    RunResult r1 = vm_exec(prog, vm, 2, args1, 2);

    s = lcg_next(s);
    int64_t map_len = 32 + (r_idx % 4) * 8;
    int64_t mul_k = 7 + ((s >> 6) % 29);
    int64_t xor_k = 13 + ((s >> 12) % 97);
    int64_t div_k = 3 + ((s >> 19) % 17);
    int64_t args2[5] = {s, map_len, mul_k, xor_k, div_k};
    RunResult r2 = vm_exec(prog, vm, 4, args2, 5);

    s = lcg_next(s);
    int64_t col_cnt = 40 + (r_idx % 4) * 10;
    int64_t args3[2] = {s, col_cnt};
    RunResult r3 = vm_exec(prog, vm, 5, args3, 2);

    sum->total_insts += r0.insts + r1.insts + r2.insts + r3.insts;
    sum->total_calls += r0.calls + r1.calls + r2.calls + r3.calls;
    sum->total_tables += r0.tables + r1.tables + r2.tables + r3.tables;
    sum->total_closures += r0.closures + r1.closures + r2.closures + r3.closures;
    sum->op_mask |= r0.op_mask | r1.op_mask | r2.op_mask | r3.op_mask;
    sum->err_count += r0.err + r1.err + r2.err + r3.err;

    U64 h = sum->h;
    h = fnv_i64(h, r0.value);
    h = fnv_i64(h, r1.value);
    h = fnv_i64(h, r2.value);
    h = fnv_i64(h, r3.value);
    sum->h = h;
}

static int64_t parse_pos_int(const char *s) {
    if (!s || !s[0]) {
        return 0;
    }
    int64_t acc = 0;
    for (size_t i = 0; s[i] != '\0'; ++i) {
        if (s[i] < '0' || s[i] > '9') {
            return 0;
        }
        if (acc > 1000000) {
            return 0;
        }
        acc = acc * 10 + (int64_t)(s[i] - '0');
    }
    return (acc > 0 && acc <= 1000000) ? acc : 0;
}

static int64_t parse_scale(int argc, char **argv) {
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            int64_t v = parse_pos_int(argv[i + 1]);
            return v > 0 ? v : 1;
        }
    }
    if (argc > 1) {
        int64_t v = parse_pos_int(argv[1]);
        if (v > 0) {
            return v;
        }
    }
    return 1;
}

int main(int argc, char **argv) {
    int64_t scale = parse_scale(argc, argv);
    int64_t total_rounds = (int64_t)BASE_ROUNDS * scale;

    VmProgram prog;
    build_program(&prog);

    VmState *vm = (VmState *)calloc(1, sizeof(VmState));
    if (!vm) {
        fprintf(stderr, "oom\n");
        return 2;
    }

    BenchSummary sum;
    memset(&sum, 0, sizeof(sum));
    sum.h = fnv_init();

    for (int64_t r = 0; r < total_rounds; ++r) {
        run_round(&prog, vm, r, &sum);
    }

    free(vm);

    U64 hf = sum.h;
    hf = fnv_i64(hf, total_rounds);
    hf = fnv_i64(hf, sum.total_insts);
    hf = fnv_i64(hf, sum.total_calls);
    hf = fnv_i64(hf, sum.total_tables);
    hf = fnv_i64(hf, sum.total_closures);
    hf = fnv_i64(hf, sum.op_mask);

    int64_t ok = (sum.err_count == 0 && sum.op_mask == ALL_OPS_MASK && sum.total_insts > 0 &&
                  sum.total_calls > 0 && sum.total_tables > 0 && sum.total_closures > 0)
                     ? 1
                     : 0;

    printf(
        "vm_lua_register_interp scale=%" PRId64 " rounds=%" PRId64
        " insts=%" PRId64 " calls=%" PRId64 " tables=%" PRId64
        " closures=%" PRId64 " ops=24 ok=%" PRId64
        " checksum=%08" PRIx32 "%08" PRIx32 "\n",
        scale,
        total_rounds,
        sum.total_insts,
        sum.total_calls,
        sum.total_tables,
        sum.total_closures,
        ok,
        (uint32_t)hf.hi,
        (uint32_t)hf.lo
    );

    return ok ? 0 : 1;
}
