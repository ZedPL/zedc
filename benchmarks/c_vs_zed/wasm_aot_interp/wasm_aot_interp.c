/*
 * Compact WebAssembly-Style AOT-Decoded Stack Bytecode Interpreter Benchmark (C99).
 *
 * Deterministic numeric, loop, direct-call, and signature-checked indirect-table-dispatch
 * workload over 4096-byte little-endian linear memory; prints executed instruction/call
 * counts and final linear-memory 64-bit FNV-1a checksum.
 */

#include <stdint.h>
#include <stdio.h>

enum {
    BASE_ROUNDS = 48,
    MEM_WORDS = 1024,
    MEM_BYTES = 4096,
    MEM_WMASK = 1023,
    STACK_CAP = 256,
    LOCALS_CAP = 512,
    CSTACK_CAP = 128,
    FRAME_STRIDE = 8,
    CODE_CAP = 256,
    N_FUNCS = 8,
    N_TABLE = 16,
    N_GLOBALS = 4
};

enum {
    OP_I32_CONST = 0,
    OP_LOCAL_GET = 1,
    OP_LOCAL_SET = 2,
    OP_LOCAL_TEE = 3,
    OP_GLOBAL_GET = 4,
    OP_GLOBAL_SET = 5,
    OP_DROP = 6,
    OP_SELECT = 7,
    OP_I32_ADD = 8,
    OP_I32_SUB = 9,
    OP_I32_MUL = 10,
    OP_I32_AND = 11,
    OP_I32_OR = 12,
    OP_I32_XOR = 13,
    OP_I32_SHL = 14,
    OP_I32_SHR_U = 15,
    OP_I32_ROTL = 16,
    OP_I32_EQZ = 17,
    OP_I32_LT_U = 18,
    OP_I32_GE_U = 19,
    OP_I32_LOAD = 20,
    OP_I32_STORE = 21,
    OP_I32_LOAD8_U = 22,
    OP_I32_STORE8 = 23,
    OP_BR = 24,
    OP_BR_IF = 25,
    OP_CALL = 26,
    OP_CALL_INDIRECT = 27,
    OP_RETURN = 28
};

typedef struct {
    int32_t op[CODE_CAP];
    int64_t imm[CODE_CAP];
    int len;
    int fn_pc[N_FUNCS];
    int fn_nparams[N_FUNCS];
    int fn_nlocals[N_FUNCS];
    int fn_sig[N_FUNCS];
    int tbl_fn[N_TABLE];
} Module;

typedef struct {
    uint32_t stk[STACK_CAP];
    uint32_t loc[LOCALS_CAP];
    uint32_t mem[MEM_WORDS];
    uint32_t glb[N_GLOBALS];
    int cstk_pc[CSTACK_CAP];
    int cstk_fp[CSTACK_CAP];
    int64_t insts;
    int64_t calls;
    int64_t icalls;
    int64_t traps;
    uint32_t ret_val;
} Vm;

static void emit(Module *m, int op, int64_t imm) {
    m->op[m->len] = op;
    m->imm[m->len] = imm;
    m->len++;
}

static void reg_fn(Module *m, int id, int nparams, int nlocals, int sig) {
    m->fn_pc[id] = m->len;
    m->fn_nparams[id] = nparams;
    m->fn_nlocals[id] = nlocals;
    m->fn_sig[id] = sig;
}

static void build_kernels(Module *m) {
    /* fn 0: mix_xorshift(x, y) -> i32 (sig 1) */
    reg_fn(m, 0, 2, 2, 1);
    emit(m, OP_LOCAL_GET, 0);
    emit(m, OP_LOCAL_GET, 1);
    emit(m, OP_I32_CONST, 5);
    emit(m, OP_I32_SHL, 0);
    emit(m, OP_I32_XOR, 0);
    emit(m, OP_I32_CONST, 2654435761LL);
    emit(m, OP_I32_MUL, 0);
    emit(m, OP_I32_CONST, 7);
    emit(m, OP_I32_ROTL, 0);
    emit(m, OP_LOCAL_GET, 1);
    emit(m, OP_I32_CONST, 3);
    emit(m, OP_I32_SHR_U, 0);
    emit(m, OP_I32_XOR, 0);
    emit(m, OP_RETURN, 0);

    /* fn 1: feistel_round(x, y) -> i32 (sig 1) */
    reg_fn(m, 1, 2, 2, 1);
    emit(m, OP_LOCAL_GET, 0);
    emit(m, OP_I32_CONST, 2246822507LL);
    emit(m, OP_I32_MUL, 0);
    emit(m, OP_LOCAL_GET, 1);
    emit(m, OP_I32_CONST, 668265261LL);
    emit(m, OP_I32_ADD, 0);
    emit(m, OP_I32_XOR, 0);
    emit(m, OP_I32_CONST, 11);
    emit(m, OP_I32_ROTL, 0);
    emit(m, OP_LOCAL_GET, 0);
    emit(m, OP_I32_CONST, 4);
    emit(m, OP_I32_SHR_U, 0);
    emit(m, OP_LOCAL_GET, 1);
    emit(m, OP_I32_XOR, 0);
    emit(m, OP_I32_ADD, 0);
    emit(m, OP_RETURN, 0);

    /* fn 2: poly_acc(x, y) -> i32 (sig 1) */
    reg_fn(m, 2, 2, 2, 1);
    emit(m, OP_LOCAL_GET, 0);
    emit(m, OP_LOCAL_GET, 0);
    emit(m, OP_I32_MUL, 0);
    emit(m, OP_LOCAL_GET, 1);
    emit(m, OP_I32_CONST, 3);
    emit(m, OP_I32_MUL, 0);
    emit(m, OP_I32_ADD, 0);
    emit(m, OP_I32_CONST, 17);
    emit(m, OP_I32_ADD, 0);
    emit(m, OP_LOCAL_GET, 0);
    emit(m, OP_LOCAL_GET, 1);
    emit(m, OP_I32_ADD, 0);
    emit(m, OP_I32_CONST, 9);
    emit(m, OP_I32_ROTL, 0);
    emit(m, OP_I32_XOR, 0);
    emit(m, OP_RETURN, 0);

    /* fn 3: bit_diffuse(x, y) -> i32 (sig 1) */
    reg_fn(m, 3, 2, 2, 1);
    emit(m, OP_LOCAL_GET, 0);
    emit(m, OP_LOCAL_GET, 0);
    emit(m, OP_I32_CONST, 13);
    emit(m, OP_I32_SHR_U, 0);
    emit(m, OP_I32_XOR, 0);
    emit(m, OP_LOCAL_GET, 1);
    emit(m, OP_LOCAL_GET, 1);
    emit(m, OP_I32_CONST, 11);
    emit(m, OP_I32_SHR_U, 0);
    emit(m, OP_I32_XOR, 0);
    emit(m, OP_I32_ADD, 0);
    emit(m, OP_I32_CONST, 73244475LL);
    emit(m, OP_I32_MUL, 0);
    emit(m, OP_LOCAL_GET, 1);
    emit(m, OP_I32_CONST, 13);
    emit(m, OP_I32_ROTL, 0);
    emit(m, OP_I32_XOR, 0);
    emit(m, OP_RETURN, 0);
}

static void build_mem_kernels(Module *m) {
    /* fn 4: mem_word_step(addr, acc) -> i32 (sig 2) */
    reg_fn(m, 4, 2, 3, 2);
    emit(m, OP_LOCAL_GET, 0);
    emit(m, OP_I32_LOAD, 0);
    emit(m, OP_LOCAL_GET, 1);
    emit(m, OP_I32_XOR, 0);
    emit(m, OP_LOCAL_GET, 0);
    emit(m, OP_I32_LOAD, 4);
    emit(m, OP_CALL, 0);
    emit(m, OP_LOCAL_SET, 2);
    emit(m, OP_LOCAL_GET, 0);
    emit(m, OP_LOCAL_GET, 2);
    emit(m, OP_I32_STORE, 0);
    emit(m, OP_LOCAL_GET, 2);
    emit(m, OP_LOCAL_GET, 1);
    emit(m, OP_I32_XOR, 0);
    emit(m, OP_RETURN, 0);

    /* fn 5: mem_byte_step(addr, acc) -> i32 (sig 2) */
    reg_fn(m, 5, 2, 3, 2);
    emit(m, OP_LOCAL_GET, 1);
    emit(m, OP_LOCAL_GET, 0);
    emit(m, OP_I32_LOAD8_U, 0);
    emit(m, OP_I32_XOR, 0);
    emit(m, OP_LOCAL_GET, 0);
    emit(m, OP_I32_LOAD8_U, 1);
    emit(m, OP_I32_CONST, 31);
    emit(m, OP_I32_ADD, 0);
    emit(m, OP_CALL, 1);
    emit(m, OP_LOCAL_TEE, 2);
    emit(m, OP_LOCAL_GET, 0);
    emit(m, OP_LOCAL_GET, 2);
    emit(m, OP_I32_STORE8, 0);
    emit(m, OP_RETURN, 0);
}

static void build_drivers(Module *m) {
    /* fn 6: sweep_memory(n_words) -> i32 (sig 3) */
    reg_fn(m, 6, 1, 5, 3);
    emit(m, OP_GLOBAL_GET, 0);
    emit(m, OP_LOCAL_SET, 3);
    emit(m, OP_I32_CONST, 0);
    emit(m, OP_LOCAL_SET, 1);
    int loop6 = m->len;
    emit(m, OP_LOCAL_GET, 1);
    emit(m, OP_LOCAL_GET, 0);
    emit(m, OP_I32_GE_U, 0);
    int br_exit6 = m->len;
    emit(m, OP_BR_IF, 0);
    emit(m, OP_LOCAL_GET, 1);
    emit(m, OP_I32_CONST, 2);
    emit(m, OP_I32_SHL, 0);
    emit(m, OP_LOCAL_TEE, 2);
    emit(m, OP_I32_LOAD, 0);
    emit(m, OP_LOCAL_GET, 3);
    emit(m, OP_LOCAL_GET, 1);
    emit(m, OP_I32_ADD, 0);
    emit(m, OP_LOCAL_GET, 1);
    emit(m, OP_LOCAL_GET, 3);
    emit(m, OP_I32_XOR, 0);
    emit(m, OP_I32_CONST, 7);
    emit(m, OP_I32_AND, 0);
    emit(m, OP_CALL_INDIRECT, 1);
    emit(m, OP_LOCAL_SET, 4);
    emit(m, OP_LOCAL_GET, 2);
    emit(m, OP_LOCAL_GET, 4);
    emit(m, OP_I32_STORE, 0);
    emit(m, OP_LOCAL_GET, 2);
    emit(m, OP_LOCAL_GET, 3);
    emit(m, OP_LOCAL_GET, 4);
    emit(m, OP_I32_XOR, 0);
    emit(m, OP_LOCAL_GET, 1);
    emit(m, OP_LOCAL_GET, 4);
    emit(m, OP_I32_ADD, 0);
    emit(m, OP_I32_CONST, 7);
    emit(m, OP_I32_AND, 0);
    emit(m, OP_I32_CONST, 8);
    emit(m, OP_I32_ADD, 0);
    emit(m, OP_CALL_INDIRECT, 2);
    emit(m, OP_LOCAL_SET, 3);
    emit(m, OP_LOCAL_GET, 1);
    emit(m, OP_I32_CONST, 1);
    emit(m, OP_I32_ADD, 0);
    emit(m, OP_LOCAL_SET, 1);
    emit(m, OP_BR, loop6);
    m->imm[br_exit6] = m->len;
    emit(m, OP_LOCAL_GET, 3);
    emit(m, OP_GLOBAL_SET, 0);
    emit(m, OP_LOCAL_GET, 3);
    emit(m, OP_RETURN, 0);

    /* fn 7: main_wasm(rounds) -> i32 (sig 0) */
    reg_fn(m, 7, 1, 5, 0);
    emit(m, OP_I32_CONST, 0);
    emit(m, OP_LOCAL_SET, 1);
    emit(m, OP_GLOBAL_GET, 1);
    emit(m, OP_LOCAL_SET, 2);
    int outer7 = m->len;
    emit(m, OP_LOCAL_GET, 1);
    emit(m, OP_LOCAL_GET, 0);
    emit(m, OP_I32_GE_U, 0);
    int br_outer7 = m->len;
    emit(m, OP_BR_IF, 0);
    emit(m, OP_I32_CONST, 128);
    emit(m, OP_CALL, 6);
    emit(m, OP_LOCAL_GET, 2);
    emit(m, OP_I32_XOR, 0);
    emit(m, OP_LOCAL_SET, 2);
    emit(m, OP_I32_CONST, 0);
    emit(m, OP_LOCAL_SET, 3);
    int fold7 = m->len;
    emit(m, OP_LOCAL_GET, 3);
    emit(m, OP_I32_CONST, 128);
    emit(m, OP_I32_GE_U, 0);
    int br_fold7 = m->len;
    emit(m, OP_BR_IF, 0);
    emit(m, OP_LOCAL_GET, 3);
    emit(m, OP_I32_CONST, 2);
    emit(m, OP_I32_SHL, 0);
    emit(m, OP_LOCAL_TEE, 4);
    emit(m, OP_I32_LOAD, 0);
    emit(m, OP_LOCAL_GET, 4);
    emit(m, OP_I32_LOAD, 512);
    emit(m, OP_LOCAL_GET, 2);
    emit(m, OP_I32_CONST, 1);
    emit(m, OP_I32_AND, 0);
    emit(m, OP_SELECT, 0);
    emit(m, OP_LOCAL_GET, 2);
    emit(m, OP_I32_ADD, 0);
    emit(m, OP_I32_CONST, 5);
    emit(m, OP_I32_ROTL, 0);
    emit(m, OP_LOCAL_SET, 2);
    emit(m, OP_LOCAL_GET, 4);
    emit(m, OP_LOCAL_GET, 2);
    emit(m, OP_I32_STORE, 512);
    emit(m, OP_LOCAL_GET, 3);
    emit(m, OP_I32_CONST, 1);
    emit(m, OP_I32_ADD, 0);
    emit(m, OP_LOCAL_SET, 3);
    emit(m, OP_BR, fold7);
    m->imm[br_fold7] = m->len;
    emit(m, OP_LOCAL_GET, 2);
    emit(m, OP_GLOBAL_SET, 1);
    emit(m, OP_LOCAL_GET, 1);
    emit(m, OP_I32_CONST, 1);
    emit(m, OP_I32_ADD, 0);
    emit(m, OP_LOCAL_SET, 1);
    emit(m, OP_BR, outer7);
    m->imm[br_outer7] = m->len;
    emit(m, OP_LOCAL_GET, 2);
    emit(m, OP_RETURN, 0);
}

static void build_module(Module *m) {
    static const int init_tbl[N_TABLE] = {
        0, 1, 2, 3, 2, 0, 3, 1,
        4, 5, 4, 5, 5, 4, 4, 5
    };
    m->len = 0;
    build_kernels(m);
    build_mem_kernels(m);
    build_drivers(m);
    for (int i = 0; i < N_TABLE; i++) {
        m->tbl_fn[i] = init_tbl[i];
    }
}

static uint32_t exec_binop(int op, uint32_t a, uint32_t b) {
    uint32_t s = b & 31u;
    switch (op) {
        case OP_I32_ADD: return a + b;
        case OP_I32_SUB: return a - b;
        case OP_I32_MUL: return a * b;
        case OP_I32_AND: return a & b;
        case OP_I32_OR: return a | b;
        case OP_I32_XOR: return a ^ b;
        case OP_I32_SHL: return a << s;
        case OP_I32_SHR_U: return a >> s;
        case OP_I32_ROTL: return s == 0 ? a : ((a << s) | (a >> (32u - s)));
        case OP_I32_LT_U: return a < b ? 1u : 0u;
        case OP_I32_GE_U: return a >= b ? 1u : 0u;
        default: return 0u;
    }
}

static void run_vm(const Module *m, Vm *vm, uint32_t rounds) {
    for (int i = 0; i < STACK_CAP; i++) vm->stk[i] = 0;
    for (int i = 0; i < LOCALS_CAP; i++) vm->loc[i] = 0;
    for (int i = 0; i < MEM_WORDS; i++) {
        vm->mem[i] = ((uint32_t)i * 2654435761u) ^ 0x13579bdfu;
    }
    vm->glb[0] = 0x243f6a88u;
    vm->glb[1] = 0x85a308d3u;
    vm->glb[2] = 0u;
    vm->glb[3] = 0u;

    int pc = m->fn_pc[7];
    int sp = 0;
    int fp = 0;
    int csp = 0;
    vm->loc[0] = rounds;
    vm->insts = 0;
    vm->calls = 0;
    vm->icalls = 0;
    vm->traps = 0;

    while (pc >= 0 && pc < m->len) {
        int op = m->op[pc];
        int64_t imm = m->imm[pc];
        pc++;
        vm->insts++;

        if (op == OP_I32_CONST) {
            vm->stk[sp++] = (uint32_t)imm;
        } else if (op == OP_LOCAL_GET) {
            vm->stk[sp++] = vm->loc[fp + (int)imm];
        } else if (op == OP_LOCAL_SET) {
            vm->loc[fp + (int)imm] = vm->stk[--sp];
        } else if (op == OP_LOCAL_TEE) {
            vm->loc[fp + (int)imm] = vm->stk[sp - 1];
        } else if (op == OP_GLOBAL_GET) {
            vm->stk[sp++] = vm->glb[(int)imm];
        } else if (op == OP_GLOBAL_SET) {
            vm->glb[(int)imm] = vm->stk[--sp];
        } else if (op == OP_DROP) {
            sp--;
        } else if (op == OP_SELECT) {
            uint32_t c = vm->stk[--sp];
            uint32_t b = vm->stk[--sp];
            uint32_t a = vm->stk[--sp];
            vm->stk[sp++] = (c != 0u) ? a : b;
        } else if (op == OP_I32_EQZ) {
            uint32_t a = vm->stk[sp - 1];
            vm->stk[sp - 1] = (a == 0u) ? 1u : 0u;
        } else if (op >= OP_I32_ADD && op <= OP_I32_GE_U) {
            uint32_t b = vm->stk[--sp];
            uint32_t a = vm->stk[sp - 1];
            vm->stk[sp - 1] = exec_binop(op, a, b);
        } else if (op == OP_I32_LOAD) {
            uint32_t ea = vm->stk[sp - 1] + (uint32_t)imm;
            vm->stk[sp - 1] = vm->mem[(ea >> 2) & MEM_WMASK];
        } else if (op == OP_I32_STORE) {
            uint32_t v = vm->stk[--sp];
            uint32_t ea = vm->stk[--sp] + (uint32_t)imm;
            vm->mem[(ea >> 2) & MEM_WMASK] = v;
        } else if (op == OP_I32_LOAD8_U) {
            uint32_t ea = vm->stk[sp - 1] + (uint32_t)imm;
            uint32_t w = vm->mem[(ea >> 2) & MEM_WMASK];
            vm->stk[sp - 1] = (w >> ((ea & 3u) * 8u)) & 255u;
        } else if (op == OP_I32_STORE8) {
            uint32_t v = vm->stk[--sp] & 255u;
            uint32_t ea = vm->stk[--sp] + (uint32_t)imm;
            uint32_t wi = (ea >> 2) & MEM_WMASK;
            uint32_t sh = (ea & 3u) * 8u;
            vm->mem[wi] = (vm->mem[wi] & ~(255u << sh)) | (v << sh);
        } else if (op == OP_BR) {
            pc = (int)imm;
        } else if (op == OP_BR_IF) {
            uint32_t c = vm->stk[--sp];
            if (c != 0u) pc = (int)imm;
        } else if (op == OP_CALL || op == OP_CALL_INDIRECT) {
            int fid;
            if (op == OP_CALL_INDIRECT) {
                uint32_t tidx = vm->stk[--sp];
                fid = m->tbl_fn[tidx & 15u];
                vm->icalls++;
                if (m->fn_sig[fid] != (int)imm) {
                    vm->traps++;
                    break;
                }
            } else {
                fid = (int)imm;
                vm->calls++;
            }
            vm->cstk_pc[csp] = pc;
            vm->cstk_fp[csp] = fp;
            csp++;
            int nfp = fp + FRAME_STRIDE;
            int np = m->fn_nparams[fid];
            int nl = m->fn_nlocals[fid];
            for (int k = np - 1; k >= 0; k--) {
                vm->loc[nfp + k] = vm->stk[--sp];
            }
            for (int k = np; k < nl; k++) {
                vm->loc[nfp + k] = 0u;
            }
            fp = nfp;
            pc = m->fn_pc[fid];
        } else if (op == OP_RETURN) {
            if (csp == 0) {
                break;
            }
            csp--;
            pc = vm->cstk_pc[csp];
            fp = vm->cstk_fp[csp];
        } else {
            vm->traps++;
            break;
        }
    }
    vm->ret_val = (sp > 0) ? vm->stk[sp - 1] : 0u;
}

static uint64_t hash_mem_fnv64(const uint32_t *mem) {
    uint64_t h = 14695981039346656037ULL;
    for (int i = 0; i < MEM_WORDS; i++) {
        uint32_t w = mem[i];
        h = (h ^ (uint64_t)(w & 255u)) * 1099511628211ULL;
        h = (h ^ (uint64_t)((w >> 8) & 255u)) * 1099511628211ULL;
        h = (h ^ (uint64_t)((w >> 16) & 255u)) * 1099511628211ULL;
        h = (h ^ (uint64_t)((w >> 24) & 255u)) * 1099511628211ULL;
    }
    return h;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !*s) return def_val;
    int64_t acc = 0;
    for (int i = 0; s[i]; i++) {
        if (s[i] < '0' || s[i] > '9' || acc > 100000) return def_val;
        acc = acc * 10 + (s[i] - '0');
    }
    return (acc > 0 && acc <= 1000000) ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    uint32_t rounds = (uint32_t)(BASE_ROUNDS * scale);

    Module mod;
    Vm vm;
    build_module(&mod);
    run_vm(&mod, &vm, rounds);

    uint64_t mem_hash = hash_mem_fnv64(vm.mem);
    printf("wasm_aot_interp scale=%d rounds=%u mem_bytes=%d funcs=%d\n",
           scale, rounds, MEM_BYTES, N_FUNCS);
    printf("exec insts=%lld calls=%lld indirect_calls=%lld traps=%lld ret=%u\n",
           (long long)vm.insts, (long long)vm.calls, (long long)vm.icalls,
           (long long)vm.traps, vm.ret_val);
    printf("checksum mem_fnv64=%016llx\n", (unsigned long long)mem_hash);
    return 0;
}
