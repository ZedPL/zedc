/*
 * Register-based 32-opcode Bytecode VM Benchmark (C99 reference).
 *
 * Executes a ~12M-instruction composite workload inside a 16-register,
 * 32-bit fixed-width register VM with 64K-word linear memory and call stack:
 *   1. Recursive Quicksort (with xorshift32 fill & sortedness verification)
 *   2. Sieve of Eratosthenes up to 32,768 (prime count & sum)
 *   3. HalfSipHash-2-4 over 4,096 words using CALL/RET SIPROUND + bitop mix
 *
 * Outputs one deterministic summary line with final registers and FNV-1a 64-bit hash.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    OP_HALT   = 0,
    OP_LOADI  = 1,
    OP_LOADHI = 2,
    OP_MOV    = 3,
    OP_ADD    = 4,
    OP_SUB    = 5,
    OP_MUL    = 6,
    OP_ADDI   = 7,
    OP_DIV    = 8,
    OP_MOD    = 9,
    OP_AND    = 10,
    OP_OR     = 11,
    OP_XOR    = 12,
    OP_NOT    = 13,
    OP_SHL    = 14,
    OP_SHR    = 15,
    OP_ROTL   = 16,
    OP_ROTR   = 17,
    OP_ANDI   = 18,
    OP_XORI   = 19,
    OP_SLT    = 20,
    OP_LOAD   = 21,
    OP_STORE  = 22,
    OP_LOADX  = 23,
    OP_STOREX = 24,
    OP_JMP    = 25,
    OP_BEQ    = 26,
    OP_BNE    = 27,
    OP_BLT    = 28,
    OP_BGE    = 29,
    OP_CALL   = 30,
    OP_RET    = 31
};

enum {
    NUM_REGS    = 16,
    MEM_SIZE    = 65536,
    MEM_MASK    = 65535,
    CSTACK_SIZE = 1024,
    CSTACK_MASK = 1023,
    MAX_CODE    = 512,
    MAX_LABELS  = 64,
    MAX_FIXUPS  = 128,
    IMM_BIAS    = 8192,
    QS_BASE     = 0,
    QS_LEN      = 4096,
    QS_PASSES   = 9,
    SIEVE_BASE  = 8192,
    SIEVE_LIMIT = 32768,
    SIEVE_PASSES = 6,
    SIP_BASE    = 40960,
    SIP_WORDS   = 4096,
    SIP_PASSES  = 28,
    SP_INIT     = 65530
};

enum {
    L_QS_PASS = 0,
    L_QS_FILL = 1,
    L_QS_CHK = 2,
    L_QS_CHK_OK = 3,
    L_QS_DONE = 4,
    L_SIEVE_PASS = 5,
    L_SIEVE_CLR = 6,
    L_SIEVE_OUTER = 7,
    L_SIEVE_INNER = 8,
    L_SIEVE_NEXT = 9,
    L_SIEVE_CNT = 10,
    L_SIEVE_SKIP = 11,
    L_SIEVE_DONE = 12,
    L_SIP_PREP = 13,
    L_SIP_PASS = 14,
    L_SIP_WORD = 15,
    L_SIP_DONE = 16,
    L_QSORT = 17,
    L_QSORT_LOOP = 18,
    L_QSORT_NOSWAP = 19,
    L_QSORT_PART_END = 20,
    L_QSORT_SKIP_L = 21,
    L_QSORT_RET = 22,
    L_SIPROUND = 23,
    L_SIP_FIN = 31
};

typedef struct {
    uint32_t code[MAX_CODE];
    int len;
    int labels[MAX_LABELS];
    int fix_pc[MAX_FIXUPS];
    int fix_lbl[MAX_FIXUPS];
    int fix_kind[MAX_FIXUPS];
    int nfix;
} Asm;

static uint32_t enc_r(int op, int rd, int ra, int rb, int imm14) {
    return ((uint32_t)op << 26) | ((uint32_t)(rd & 15) << 22) |
           ((uint32_t)(ra & 15) << 18) | ((uint32_t)(rb & 15) << 14) |
           ((uint32_t)imm14 & 16383U);
}

static uint32_t enc_i18(int op, int rd, uint32_t imm18) {
    return ((uint32_t)op << 26) | ((uint32_t)(rd & 15) << 22) | (imm18 & 262143U);
}

static uint32_t enc_j18(int op, uint32_t target) {
    return ((uint32_t)op << 26) | (target & 262143U);
}

static void emit(Asm *a, uint32_t inst) {
    a->code[a->len++] = inst;
}

static void bind(Asm *a, int lbl) {
    a->labels[lbl] = a->len;
}

static void emit_br(Asm *a, int op, int ra, int rb, int lbl) {
    a->fix_pc[a->nfix] = a->len;
    a->fix_lbl[a->nfix] = lbl;
    a->fix_kind[a->nfix] = 0;
    a->nfix++;
    emit(a, enc_r(op, 0, ra, rb, 0));
}

static void emit_j(Asm *a, int op, int lbl) {
    a->fix_pc[a->nfix] = a->len;
    a->fix_lbl[a->nfix] = lbl;
    a->fix_kind[a->nfix] = 1;
    a->nfix++;
    emit(a, enc_j18(op, 0));
}

static void emit_u32(Asm *a, int rd, uint32_t val) {
    emit(a, enc_i18(OP_LOADI, rd, val & 262143U));
    if ((val >> 18) != 0U) {
        emit(a, enc_r(OP_LOADHI, rd, 0, 0, (int)(val >> 18)));
    }
}

/* Let's assemble cleanly with explicit labels in build_program below. */
static void build_program(Asm *a) {
    a->len = 0;
    a->nfix = 0;

    enum {
        L_QS_VER_LOOP = 24,
        L_QS_VER_END  = 25,
        L_QS_VER_OK   = 26
    };

    /* ================= 1. QUICKSORT WORKLOAD ================= */
    emit_u32(a, 12, 0U);
    emit_u32(a, 11, 0U);
    emit_u32(a, 10, 0x12345678U);
    emit_u32(a, 15, (uint32_t)SP_INIT);

    bind(a, L_QS_PASS);
    emit_u32(a, 8, (uint32_t)QS_PASSES);
    emit_br(a, OP_BGE, 11, 8, L_QS_DONE);

    emit_u32(a, 0, (uint32_t)QS_BASE);
    emit_u32(a, 1, 0U);
    emit_u32(a, 2, (uint32_t)QS_LEN);
    bind(a, L_QS_FILL);
    emit_br(a, OP_BGE, 1, 2, L_QS_CHK);
    emit(a, enc_r(OP_SHL, 3, 10, 0, 13));
    emit(a, enc_r(OP_XOR, 10, 10, 3, 0));
    emit(a, enc_r(OP_SHR, 3, 10, 0, 17));
    emit(a, enc_r(OP_XOR, 10, 10, 3, 0));
    emit(a, enc_r(OP_SHL, 3, 10, 0, 5));
    emit(a, enc_r(OP_XOR, 10, 10, 3, 0));
    emit(a, enc_r(OP_STOREX, 10, 0, 1, 0));
    emit(a, enc_r(OP_ADDI, 1, 1, 0, IMM_BIAS + 1));
    emit_j(a, OP_JMP, L_QS_FILL);

    bind(a, L_QS_CHK);
    emit_u32(a, 0, 0U);
    emit_u32(a, 1, (uint32_t)(QS_LEN - 1));
    emit_j(a, OP_CALL, L_QSORT);

    emit_u32(a, 0, (uint32_t)QS_BASE);
    emit_u32(a, 1, 0U);
    emit_u32(a, 2, (uint32_t)(QS_LEN - 1));
    emit_u32(a, 7, 33U);
    bind(a, L_QS_VER_LOOP);
    emit_br(a, OP_BGE, 1, 2, L_QS_VER_END);
    emit(a, enc_r(OP_LOADX, 3, 0, 1, 0));
    emit(a, enc_r(OP_ADDI, 4, 1, 0, IMM_BIAS + 1));
    emit(a, enc_r(OP_LOADX, 5, 0, 4, 0));
    emit(a, enc_r(OP_SLT, 6, 5, 3, 0)); /* 1 if mem[i+1] < mem[i] (disorder) */
    emit_u32(a, 8, 0U);
    emit_br(a, OP_BEQ, 6, 8, L_QS_VER_OK);
    emit(a, enc_r(OP_XORI, 12, 12, 0, 16383));
    bind(a, L_QS_VER_OK);
    emit(a, enc_r(OP_MUL, 12, 12, 7, 0));
    emit(a, enc_r(OP_XOR, 12, 12, 3, 0));
    emit(a, enc_r(OP_ADDI, 1, 1, 0, IMM_BIAS + 1));
    emit_j(a, OP_JMP, L_QS_VER_LOOP);

    bind(a, L_QS_VER_END);
    emit(a, enc_r(OP_ADDI, 11, 11, 0, IMM_BIAS + 1));
    emit_j(a, OP_JMP, L_QS_PASS);

    /* ================= 2. SIEVE OF ERATOSTHENES ================= */
    bind(a, L_QS_DONE);
    emit_u32(a, 13, 0U);
    emit_u32(a, 11, 0U);

    bind(a, L_SIEVE_PASS);
    emit_u32(a, 8, (uint32_t)SIEVE_PASSES);
    emit_br(a, OP_BGE, 11, 8, L_SIEVE_DONE);

    emit_u32(a, 0, (uint32_t)SIEVE_BASE);
    emit_u32(a, 1, 0U);
    emit_u32(a, 2, (uint32_t)SIEVE_LIMIT);
    emit_u32(a, 3, 0U);
    bind(a, L_SIEVE_CLR);
    emit_br(a, OP_BGE, 1, 2, L_SIEVE_OUTER);
    emit(a, enc_r(OP_STOREX, 3, 0, 1, 0));
    emit(a, enc_r(OP_ADDI, 1, 1, 0, IMM_BIAS + 1));
    emit_j(a, OP_JMP, L_SIEVE_CLR);

    bind(a, L_SIEVE_OUTER);
    emit_u32(a, 4, 1U);
    emit(a, enc_r(OP_STORE, 4, 0, 0, IMM_BIAS + 0));
    emit(a, enc_r(OP_STORE, 4, 0, 0, IMM_BIAS + 1));
    emit_u32(a, 5, 2U); /* p = 2 */

    bind(a, L_SIEVE_NEXT);
    emit(a, enc_r(OP_MUL, 6, 5, 5, 0)); /* p2 = p * p */
    emit_br(a, OP_BGE, 6, 2, L_SIEVE_CNT);
    emit(a, enc_r(OP_LOADX, 7, 0, 5, 0));
    emit_br(a, OP_BNE, 7, 3, L_SIEVE_SKIP);
    bind(a, L_SIEVE_INNER);
    emit_br(a, OP_BGE, 6, 2, L_SIEVE_SKIP);
    emit(a, enc_r(OP_STOREX, 4, 0, 6, 0));
    emit(a, enc_r(OP_ADD, 6, 6, 5, 0));
    emit_j(a, OP_JMP, L_SIEVE_INNER);

    bind(a, L_SIEVE_SKIP);
    emit(a, enc_r(OP_ADDI, 5, 5, 0, IMM_BIAS + 1));
    emit_j(a, OP_JMP, L_SIEVE_NEXT);

    bind(a, L_SIEVE_CNT);
    emit_u32(a, 5, 2U);
    emit_u32(a, 6, 0U); /* prime count */
    emit_u32(a, 7, 0U); /* prime sum */
    enum { L_SIEVE_SUM = 27, L_SIEVE_SUM_N = 28 };
    bind(a, L_SIEVE_SUM);
    emit_br(a, OP_BGE, 5, 2, L_SIEVE_SUM_N);
    emit(a, enc_r(OP_LOADX, 8, 0, 5, 0));
    enum { L_SIEVE_NOTP = 29 };
    emit_br(a, OP_BNE, 8, 3, L_SIEVE_NOTP);
    emit(a, enc_r(OP_ADDI, 6, 6, 0, IMM_BIAS + 1));
    emit(a, enc_r(OP_ADD, 7, 7, 5, 0));
    bind(a, L_SIEVE_NOTP);
    emit(a, enc_r(OP_ADDI, 5, 5, 0, IMM_BIAS + 1));
    emit_j(a, OP_JMP, L_SIEVE_SUM);

    bind(a, L_SIEVE_SUM_N);
    emit(a, enc_r(OP_XOR, 13, 13, 7, 0));
    emit(a, enc_r(OP_ADD, 13, 13, 6, 0));
    emit(a, enc_r(OP_ADDI, 11, 11, 0, IMM_BIAS + 1));
    emit_j(a, OP_JMP, L_SIEVE_PASS);

    /* ================= 3. HALFSIPHASH-2-4 WORKLOAD ================= */
    bind(a, L_SIEVE_DONE);
    /* Populate SIP_BASE[0..SIP_WORDS-1] mixing sorted array and sieve flags */
    emit_u32(a, 0, (uint32_t)QS_BASE);
    emit_u32(a, 1, (uint32_t)SIEVE_BASE);
    emit_u32(a, 2, (uint32_t)SIP_BASE);
    emit_u32(a, 3, 0U);
    emit_u32(a, 4, (uint32_t)SIP_WORDS);
    bind(a, L_SIP_PREP);
    emit(a, enc_r(OP_LOADX, 5, 0, 3, 0));
    emit(a, enc_r(OP_LOADX, 6, 1, 3, 0));
    emit(a, enc_r(OP_ADD, 5, 5, 6, 0));
    emit(a, enc_r(OP_STOREX, 5, 2, 3, 0));
    emit(a, enc_r(OP_ADDI, 3, 3, 0, IMM_BIAS + 1));
    emit_br(a, OP_BLT, 3, 4, L_SIP_PREP);

    /* Key init: r8=k0, r9=k1, r11=pass, r14=digest_acc */
    bind(a, L_SIP_PASS);
    emit(a, enc_r(OP_MOV, 8, 12, 0, 0));
    emit(a, enc_r(OP_MOV, 9, 13, 0, 0));
    emit_u32(a, 11, 0U);
    emit_u32(a, 14, 0U);

    enum { L_SIP_LOOP = 30 };
    bind(a, L_SIP_LOOP);
    emit_u32(a, 7, (uint32_t)SIP_PASSES);
    emit_br(a, OP_BGE, 11, 7, L_SIP_DONE);

    /* v0=k0, v1=k1, v2=0x6c796765^k0, v3=0x74656462^k1 */
    emit(a, enc_r(OP_MOV, 0, 8, 0, 0));
    emit(a, enc_r(OP_MOV, 1, 9, 0, 0));
    emit_u32(a, 2, 0x6c796765U);
    emit(a, enc_r(OP_XOR, 2, 2, 8, 0));
    emit_u32(a, 3, 0x74656462U);
    emit(a, enc_r(OP_XOR, 3, 3, 9, 0));

    emit_u32(a, 4, (uint32_t)SIP_BASE);
    emit_u32(a, 5, 0U);
    emit_u32(a, 6, (uint32_t)SIP_WORDS);
    bind(a, L_SIP_WORD);
    emit_br(a, OP_BGE, 5, 6, L_SIP_FIN);
    emit(a, enc_r(OP_LOADX, 7, 4, 5, 0));
    emit(a, enc_r(OP_XOR, 3, 3, 7, 0));
    emit_j(a, OP_CALL, L_SIPROUND);
    emit_j(a, OP_CALL, L_SIPROUND);
    emit(a, enc_r(OP_XOR, 0, 0, 7, 0));
    emit(a, enc_r(OP_ADDI, 5, 5, 0, IMM_BIAS + 1));
    emit_j(a, OP_JMP, L_SIP_WORD);


    bind(a, L_SIP_FIN);
    /* Finalize: v2 ^= 0xff; 4 x SIPROUND */
    emit(a, enc_r(OP_XORI, 2, 2, 0, 255));
    emit_j(a, OP_CALL, L_SIPROUND);
    emit_j(a, OP_CALL, L_SIPROUND);
    emit_j(a, OP_CALL, L_SIPROUND);
    emit_j(a, OP_CALL, L_SIPROUND);
    emit(a, enc_r(OP_XOR, 7, 1, 3, 0));
    emit(a, enc_r(OP_XOR, 14, 14, 7, 0));

    /* Key schedule mix covering ROTR, NOT, OR, AND, ANDI, DIV, MOD, SUB */
    emit(a, enc_r(OP_ROTR, 5, 7, 0, 11));
    emit(a, enc_r(OP_NOT, 6, 5, 0, 0));
    emit(a, enc_r(OP_ANDI, 4, 9, 0, 1023));
    emit(a, enc_r(OP_ADDI, 4, 4, 0, IMM_BIAS + 1));
    emit(a, enc_r(OP_DIV, 5, 6, 4, 0));
    emit(a, enc_r(OP_MOD, 6, 7, 4, 0));
    emit(a, enc_r(OP_OR, 5, 5, 6, 0));
    emit(a, enc_r(OP_AND, 6, 7, 8, 0));
    emit(a, enc_r(OP_SUB, 8, 8, 5, 0));
    emit(a, enc_r(OP_ADD, 9, 9, 6, 0));
    emit(a, enc_r(OP_ADDI, 11, 11, 0, IMM_BIAS + 1));
    emit_j(a, OP_JMP, L_SIP_LOOP);

    bind(a, L_SIP_DONE);
    emit(a, enc_r(OP_HALT, 0, 0, 0, 0));

    /* ================= SUBROUTINE: QSORT(r0=lo, r1=hi) ================= */
    bind(a, L_QSORT);
    emit_br(a, OP_BGE, 0, 1, L_QSORT_RET);
    emit_u32(a, 9, (uint32_t)QS_BASE);
    /* mid = (lo + hi) >> 1; swap mem[mid] and mem[hi] */
    emit(a, enc_r(OP_ADD, 2, 0, 1, 0));
    emit(a, enc_r(OP_SHR, 2, 2, 0, 1));
    emit(a, enc_r(OP_LOADX, 3, 9, 2, 0)); /* pivot */
    emit(a, enc_r(OP_LOADX, 4, 9, 1, 0)); /* mem[hi] */
    emit(a, enc_r(OP_STOREX, 4, 9, 2, 0));
    emit(a, enc_r(OP_STOREX, 3, 9, 1, 0));

    /* Lomuto partition: r4=i=lo, r5=k=lo, r3=pivot */
    emit(a, enc_r(OP_MOV, 4, 0, 0, 0));
    emit(a, enc_r(OP_MOV, 5, 0, 0, 0));
    bind(a, L_QSORT_LOOP);
    emit_br(a, OP_BGE, 5, 1, L_QSORT_PART_END);
    emit(a, enc_r(OP_LOADX, 6, 9, 5, 0));
    emit_br(a, OP_BGE, 6, 3, L_QSORT_NOSWAP);
    emit(a, enc_r(OP_LOADX, 7, 9, 4, 0));
    emit(a, enc_r(OP_STOREX, 6, 9, 4, 0));
    emit(a, enc_r(OP_STOREX, 7, 9, 5, 0));
    emit(a, enc_r(OP_ADDI, 4, 4, 0, IMM_BIAS + 1));
    bind(a, L_QSORT_NOSWAP);
    emit(a, enc_r(OP_ADDI, 5, 5, 0, IMM_BIAS + 1));
    emit_j(a, OP_JMP, L_QSORT_LOOP);

    bind(a, L_QSORT_PART_END);
    /* swap mem[i] and mem[hi] */
    emit(a, enc_r(OP_LOADX, 6, 9, 4, 0));
    emit(a, enc_r(OP_STOREX, 3, 9, 4, 0));
    emit(a, enc_r(OP_STOREX, 6, 9, 1, 0));

    /* Push right range (i+1, hi) on stack, recurse left (lo, i-1) if lo < i */
    emit(a, enc_r(OP_ADDI, 15, 15, 0, IMM_BIAS - 2));
    emit(a, enc_r(OP_ADDI, 5, 4, 0, IMM_BIAS + 1));
    emit(a, enc_r(OP_STORE, 5, 15, 0, IMM_BIAS + 0));
    emit(a, enc_r(OP_STORE, 1, 15, 0, IMM_BIAS + 1));
    emit_br(a, OP_BGE, 0, 4, L_QSORT_SKIP_L);
    emit(a, enc_r(OP_ADDI, 1, 4, 0, IMM_BIAS - 1));
    emit_j(a, OP_CALL, L_QSORT);

    bind(a, L_QSORT_SKIP_L);
    emit(a, enc_r(OP_LOAD, 0, 15, 0, IMM_BIAS + 0));
    emit(a, enc_r(OP_LOAD, 1, 15, 0, IMM_BIAS + 1));
    emit(a, enc_r(OP_ADDI, 15, 15, 0, IMM_BIAS + 2));
    emit_j(a, OP_JMP, L_QSORT);

    bind(a, L_QSORT_RET);
    emit(a, enc_r(OP_RET, 0, 0, 0, 0));

    /* ================= SUBROUTINE: SIPROUND(r0..r3) ================= */
    bind(a, L_SIPROUND);
    emit(a, enc_r(OP_ADD, 0, 0, 1, 0));
    emit(a, enc_r(OP_ROTL, 1, 1, 0, 5));
    emit(a, enc_r(OP_XOR, 1, 1, 0, 0));
    emit(a, enc_r(OP_ROTL, 0, 0, 0, 16));
    emit(a, enc_r(OP_ADD, 2, 2, 3, 0));
    emit(a, enc_r(OP_ROTL, 3, 3, 0, 8));
    emit(a, enc_r(OP_XOR, 3, 3, 2, 0));
    emit(a, enc_r(OP_ADD, 0, 0, 3, 0));
    emit(a, enc_r(OP_ROTL, 3, 3, 0, 7));
    emit(a, enc_r(OP_XOR, 3, 3, 0, 0));
    emit(a, enc_r(OP_ADD, 2, 2, 1, 0));
    emit(a, enc_r(OP_ROTL, 1, 1, 0, 13));
    emit(a, enc_r(OP_XOR, 1, 1, 2, 0));
    emit(a, enc_r(OP_ROTL, 2, 2, 0, 16));
    emit(a, enc_r(OP_RET, 0, 0, 0, 0));

    /* Fix the branch target in L_SIP_WORD (L_SIP_FIN -> L_SIP_FIN) */
    for (int i = 0; i < a->nfix; i++) {
        int pc = a->fix_pc[i];
        int lbl = a->fix_lbl[i];
        if (lbl == L_SIP_FIN) {
            lbl = L_SIP_FIN;
        }
        uint32_t target = (uint32_t)a->labels[lbl];
        if (a->fix_kind[i] == 0) {
            a->code[pc] = (a->code[pc] & ~16383U) | (target & 16383U);
        } else {
            a->code[pc] = (a->code[pc] & ~262143U) | (target & 262143U);
        }
    }
}

static uint64_t fnv_u32(uint64_t h, uint32_t v) {
    for (int k = 0; k < 4; k++) {
        h ^= (uint64_t)((v >> (k * 8)) & 255U);
        h *= 1099511628211ULL;
    }
    return h;
}

static uint64_t fnv_u64(uint64_t h, uint64_t v) {
    h = fnv_u32(h, (uint32_t)(v & 0xffffffffULL));
    return fnv_u32(h, (uint32_t)(v >> 32));
}

int main(void) {
    Asm a;
    build_program(&a);

    uint32_t regs[NUM_REGS] = {0};
    uint32_t *mem = (uint32_t *)calloc(MEM_SIZE, sizeof(uint32_t));
    uint32_t cstack[CSTACK_SIZE] = {0};
    if (!mem) {
        return 1;
    }

    uint32_t pc = 0;
    uint32_t csp = 0;
    uint64_t steps = 0;
    uint32_t op_mask = 0;
    int running = 1;

    while (running) {
        uint32_t inst = a.code[pc];
        pc++;
        steps++;
        uint32_t op = inst >> 26;
        uint32_t rd = (inst >> 22) & 15U;
        uint32_t ra = (inst >> 18) & 15U;
        uint32_t rb = (inst >> 14) & 15U;
        uint32_t imm14 = inst & 16383U;
        uint32_t imm18 = inst & 262143U;
        op_mask |= (1U << op);

        switch (op) {
            case OP_HALT:
                running = 0;
                break;
            case OP_LOADI:
                regs[rd] = imm18;
                break;
            case OP_LOADHI:
                regs[rd] = (regs[rd] & 262143U) | (imm14 << 18);
                break;
            case OP_MOV:
                regs[rd] = regs[ra];
                break;
            case OP_ADD:
                regs[rd] = regs[ra] + regs[rb];
                break;
            case OP_SUB:
                regs[rd] = regs[ra] - regs[rb];
                break;
            case OP_MUL:
                regs[rd] = regs[ra] * regs[rb];
                break;
            case OP_ADDI:
                regs[rd] = regs[ra] + (uint32_t)((int32_t)imm14 - IMM_BIAS);
                break;
            case OP_DIV:
                regs[rd] = regs[rb] != 0U ? regs[ra] / regs[rb] : 0U;
                break;
            case OP_MOD:
                regs[rd] = regs[rb] != 0U ? regs[ra] % regs[rb] : 0U;
                break;
            case OP_AND:
                regs[rd] = regs[ra] & regs[rb];
                break;
            case OP_OR:
                regs[rd] = regs[ra] | regs[rb];
                break;
            case OP_XOR:
                regs[rd] = regs[ra] ^ regs[rb];
                break;
            case OP_NOT:
                regs[rd] = ~regs[ra];
                break;
            case OP_SHL:
                regs[rd] = regs[ra] << (imm14 & 31U);
                break;
            case OP_SHR:
                regs[rd] = regs[ra] >> (imm14 & 31U);
                break;
            case OP_ROTL: {
                uint32_t s = imm14 & 31U;
                regs[rd] = s == 0U ? regs[ra] : ((regs[ra] << s) | (regs[ra] >> (32U - s)));
                break;
            }
            case OP_ROTR: {
                uint32_t s = imm14 & 31U;
                regs[rd] = s == 0U ? regs[ra] : ((regs[ra] >> s) | (regs[ra] << (32U - s)));
                break;
            }
            case OP_ANDI:
                regs[rd] = regs[ra] & imm14;
                break;
            case OP_XORI:
                regs[rd] = regs[ra] ^ imm14;
                break;
            case OP_SLT:
                regs[rd] = regs[ra] < regs[rb] ? 1U : 0U;
                break;
            case OP_LOAD: {
                uint32_t addr = (regs[ra] + (uint32_t)((int32_t)imm14 - IMM_BIAS)) & MEM_MASK;
                regs[rd] = mem[addr];
                break;
            }
            case OP_STORE: {
                uint32_t addr = (regs[ra] + (uint32_t)((int32_t)imm14 - IMM_BIAS)) & MEM_MASK;
                mem[addr] = regs[rd];
                break;
            }
            case OP_LOADX: {
                uint32_t addr = (regs[ra] + regs[rb]) & MEM_MASK;
                regs[rd] = mem[addr];
                break;
            }
            case OP_STOREX: {
                uint32_t addr = (regs[ra] + regs[rb]) & MEM_MASK;
                mem[addr] = regs[rd];
                break;
            }
            case OP_JMP:
                pc = imm18;
                break;
            case OP_BEQ:
                if (regs[ra] == regs[rb]) {
                    pc = imm14;
                }
                break;
            case OP_BNE:
                if (regs[ra] != regs[rb]) {
                    pc = imm14;
                }
                break;
            case OP_BLT:
                if (regs[ra] < regs[rb]) {
                    pc = imm14;
                }
                break;
            case OP_BGE:
                if (regs[ra] >= regs[rb]) {
                    pc = imm14;
                }
                break;
            case OP_CALL:
                cstack[csp & CSTACK_MASK] = pc;
                csp++;
                pc = imm18;
                break;
            case OP_RET:
                csp--;
                pc = cstack[csp & CSTACK_MASK];
                break;
            default:
                running = 0;
                break;
        }
    }

    int op_cov = 0;
    for (int i = 0; i < 32; i++) {
        if ((op_mask & (1U << i)) != 0U) {
            op_cov++;
        }
    }

    uint64_t h = 14695981039346656037ULL;
    h = fnv_u64(h, steps);
    h = fnv_u32(h, (uint32_t)op_cov);
    for (int i = 0; i < NUM_REGS; i++) {
        h = fnv_u32(h, regs[i]);
    }
    for (int i = 0; i < 64; i++) {
        h = fnv_u32(h, mem[i * 64]);
        h = fnv_u32(h, mem[SIEVE_BASE + i * 512]);
        h = fnv_u32(h, mem[SIP_BASE + i * 64]);
    }

    printf("bytecode_reg_vm insts=%llu code_len=%d opcodes=%d/32 "
           "r0=%u r1=%u r8=%u r9=%u r12=%u r13=%u r14=%u fnv64=%016llx\n",
           (unsigned long long)steps, a.len, op_cov,
           regs[0], regs[1], regs[8], regs[9], regs[12], regs[13], regs[14],
           (unsigned long long)h);

    free(mem);
    return 0;
}
