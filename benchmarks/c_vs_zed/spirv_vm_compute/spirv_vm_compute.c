/*
 * SPIR-V Compute Shader Bytecode Decoder & Execution VM (VROOOM stepping stone, C99 Reference).
 *
 * Encodes, decodes, and validates a deterministic SPIR-V 1.3 binary module (magic 0x07230203,
 * OpType*, OpConstant, OpVariable, OpAccessChain, OpLoad/OpStore, OpFAdd/OpFMul/OpFSub,
 * OpIAdd/OpIMul, OpSLessThan, OpFOrdGreaterThan, OpBranch, OpBranchConditional, OpPhi, OpReturn)
 * and executes a 2D workgroup vector-matrix + piecewise activation compute kernel across all
 * invocations. Produces 100% byte-for-byte identical stdout, executed instruction count, and
 * output-buffer 64-bit FNV-1a digest against Pure-Zed.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    SPV_MAGIC = 0x07230203,
    SPV_VER_13 = 0x00010300,
    SPV_GEN_ZED = 0x00005A45,
    SPV_BOUND = 80,

    OP_MEMORY_MODEL = 14,
    OP_ENTRY_POINT = 15,
    OP_EXECUTION_MODE = 16,
    OP_CAPABILITY = 17,
    OP_TYPE_VOID = 19,
    OP_TYPE_BOOL = 20,
    OP_TYPE_INT = 21,
    OP_TYPE_FLOAT = 22,
    OP_TYPE_VECTOR = 23,
    OP_TYPE_RUNTIME_ARRAY = 29,
    OP_TYPE_POINTER = 32,
    OP_TYPE_FUNCTION = 33,
    OP_CONSTANT = 43,
    OP_FUNCTION = 54,
    OP_FUNCTION_END = 56,
    OP_VARIABLE = 59,
    OP_LOAD = 61,
    OP_STORE = 62,
    OP_ACCESS_CHAIN = 65,
    OP_DECORATE = 71,
    OP_IADD = 128,
    OP_FADD = 129,
    OP_FSUB = 131,
    OP_IMUL = 132,
    OP_FMUL = 133,
    OP_SLESS_THAN = 177,
    OP_FORD_GREATER_THAN = 186,
    OP_PHI = 245,
    OP_LABEL = 248,
    OP_BRANCH = 249,
    OP_BRANCH_COND = 250,
    OP_RETURN = 253,

    SC_INPUT = 1,
    SC_FUNCTION = 7,
    SC_STORAGE_BUFFER = 12,

    DEC_BUILTIN = 11,
    DEC_BINDING = 33,
    EXEC_LOCAL_SIZE = 17,

    BUF_GID = 0,
    BUF_X = 1,
    BUF_W = 2,
    BUF_B = 3,
    BUF_Y = 4,
    BUF_P = 5,
    BUF_LOCAL = 6,

    MAX_WORDS = 512,
    MAX_INSNS = 128
};

typedef struct {
    uint32_t words[MAX_WORDS];
    int len;
} WordBuf;

typedef struct {
    int magic_ok;
    int word_count;
    int insn_count;
    int type_count;
    int var_count;
    int local_x;
    int local_y;
    int local_z;
    int entry_pc;
    int type_kind[SPV_BOUND];
    int var_sc[SPV_BOUND];
    int var_bind[SPV_BOUND];
    int var_builtin[SPV_BOUND];
    int64_t const_i[SPV_BOUND];
    double const_f[SPV_BOUND];
    int label_pc[SPV_BOUND];
    int ins_op[MAX_INSNS];
    int ins_a[MAX_INSNS];
    int ins_b[MAX_INSNS];
    int ins_c[MAX_INSNS];
    int ins_d[MAX_INSNS];
    int ins_e[MAX_INSNS];
} SpvModule;

static void wb_push(WordBuf *wb, uint32_t w) {
    if (wb->len < MAX_WORDS) {
        wb->words[wb->len++] = w;
    }
}

static void emit1(WordBuf *wb, int op) {
    wb_push(wb, (uint32_t)((1 << 16) | op));
}

static void emit2(WordBuf *wb, int op, uint32_t a) {
    wb_push(wb, (uint32_t)((2 << 16) | op));
    wb_push(wb, a);
}

static void emit3(WordBuf *wb, int op, uint32_t a, uint32_t b) {
    wb_push(wb, (uint32_t)((3 << 16) | op));
    wb_push(wb, a);
    wb_push(wb, b);
}

static void emit4(WordBuf *wb, int op, uint32_t a, uint32_t b, uint32_t c) {
    wb_push(wb, (uint32_t)((4 << 16) | op));
    wb_push(wb, a);
    wb_push(wb, b);
    wb_push(wb, c);
}

static void emit5(WordBuf *wb, int op, uint32_t a, uint32_t b, uint32_t c, uint32_t d) {
    wb_push(wb, (uint32_t)((5 << 16) | op));
    wb_push(wb, a);
    wb_push(wb, b);
    wb_push(wb, c);
    wb_push(wb, d);
}

static void emit6(WordBuf *wb, int op, uint32_t a, uint32_t b, uint32_t c, uint32_t d, uint32_t e) {
    wb_push(wb, (uint32_t)((6 << 16) | op));
    wb_push(wb, a);
    wb_push(wb, b);
    wb_push(wb, c);
    wb_push(wb, d);
    wb_push(wb, e);
}

static void emit7(WordBuf *wb, int op, uint32_t a, uint32_t b, uint32_t c, uint32_t d, uint32_t e,
                  uint32_t f) {
    wb_push(wb, (uint32_t)((7 << 16) | op));
    wb_push(wb, a);
    wb_push(wb, b);
    wb_push(wb, c);
    wb_push(wb, d);
    wb_push(wb, e);
    wb_push(wb, f);
}

static void build_spirv_module(WordBuf *wb) {
    wb->len = 0;
    /* SPIR-V 1.3 Header */
    wb_push(wb, SPV_MAGIC);
    wb_push(wb, SPV_VER_13);
    wb_push(wb, SPV_GEN_ZED);
    wb_push(wb, SPV_BOUND);
    wb_push(wb, 0);

    /* Capabilities, MemoryModel, EntryPoint, ExecutionMode, Decorations */
    emit2(wb, OP_CAPABILITY, 1);
    emit3(wb, OP_MEMORY_MODEL, 0, 1);
    emit3(wb, OP_ENTRY_POINT, 5, 20);
    emit6(wb, OP_EXECUTION_MODE, 20, EXEC_LOCAL_SIZE, 8, 8, 1);
    emit4(wb, OP_DECORATE, 15, DEC_BUILTIN, 28);
    emit4(wb, OP_DECORATE, 16, DEC_BINDING, 0);
    emit4(wb, OP_DECORATE, 17, DEC_BINDING, 1);
    emit4(wb, OP_DECORATE, 18, DEC_BINDING, 2);
    emit4(wb, OP_DECORATE, 19, DEC_BINDING, 3);
    emit4(wb, OP_DECORATE, 21, DEC_BINDING, 4);

    /* Type declarations (OpType*) */
    emit2(wb, OP_TYPE_VOID, 1);
    emit2(wb, OP_TYPE_BOOL, 2);
    emit4(wb, OP_TYPE_INT, 3, 32, 1);
    emit3(wb, OP_TYPE_FLOAT, 4, 64);
    emit3(wb, OP_TYPE_RUNTIME_ARRAY, 5, 4);
    emit4(wb, OP_TYPE_POINTER, 6, SC_STORAGE_BUFFER, 5);
    emit4(wb, OP_TYPE_POINTER, 7, SC_STORAGE_BUFFER, 4);
    emit3(wb, OP_TYPE_RUNTIME_ARRAY, 8, 3);
    emit4(wb, OP_TYPE_POINTER, 9, SC_STORAGE_BUFFER, 8);
    emit4(wb, OP_TYPE_POINTER, 10, SC_STORAGE_BUFFER, 3);
    emit4(wb, OP_TYPE_VECTOR, 11, 3, 3);
    emit4(wb, OP_TYPE_POINTER, 12, SC_INPUT, 11);
    emit4(wb, OP_TYPE_POINTER, 13, SC_FUNCTION, 4);
    emit3(wb, OP_TYPE_FUNCTION, 14, 1);

    /* Constants (i32 and IEEE-754 f64 2-word literals) */
    emit4(wb, OP_CONSTANT, 3, 22, 0);
    emit4(wb, OP_CONSTANT, 3, 23, 1);
    emit4(wb, OP_CONSTANT, 3, 24, 2);
    emit5(wb, OP_CONSTANT, 4, 25, 0x00000000U, 0x00000000U); /* 0.0 */
    emit5(wb, OP_CONSTANT, 4, 26, 0x00000000U, 0x3FD00000U); /* 0.25 */
    emit5(wb, OP_CONSTANT, 4, 27, 0x00000000U, 0x3FB00000U); /* 0.0625 */
    emit5(wb, OP_CONSTANT, 4, 28, 0x00000000U, 0x3FC00000U); /* 0.125 */

    /* Global & Interface OpVariables */
    emit4(wb, OP_VARIABLE, 12, 15, SC_INPUT);
    emit4(wb, OP_VARIABLE, 6, 16, SC_STORAGE_BUFFER);
    emit4(wb, OP_VARIABLE, 6, 17, SC_STORAGE_BUFFER);
    emit4(wb, OP_VARIABLE, 6, 18, SC_STORAGE_BUFFER);
    emit4(wb, OP_VARIABLE, 6, 19, SC_STORAGE_BUFFER);
    emit4(wb, OP_VARIABLE, 9, 21, SC_STORAGE_BUFFER);

    /* Compute Shader Entry Function: Y[row, col] = act(dot(X[row, :], W[:, col]) - B[col]) */
    emit5(wb, OP_FUNCTION, 1, 20, 0, 14);
    emit2(wb, OP_LABEL, 30); /* L_entry */
    emit4(wb, OP_VARIABLE, 13, 31, SC_FUNCTION);
    emit5(wb, OP_ACCESS_CHAIN, 10, 32, 15, 22); /* &gid.x */
    emit4(wb, OP_LOAD, 3, 33, 32);              /* col */
    emit5(wb, OP_ACCESS_CHAIN, 10, 34, 15, 23); /* &gid.y */
    emit4(wb, OP_LOAD, 3, 35, 34);              /* row */
    emit5(wb, OP_ACCESS_CHAIN, 10, 36, 21, 23); /* &Params[1] = N */
    emit4(wb, OP_LOAD, 3, 37, 36);              /* N */
    emit5(wb, OP_ACCESS_CHAIN, 10, 38, 21, 24); /* &Params[2] = K */
    emit4(wb, OP_LOAD, 3, 39, 38);              /* K */
    emit5(wb, OP_IMUL, 3, 40, 35, 39);          /* row * K */
    emit5(wb, OP_IMUL, 3, 41, 35, 37);          /* row * N */
    emit5(wb, OP_IADD, 3, 42, 41, 33);          /* out_idx = row * N + col */
    emit2(wb, OP_BRANCH, 43);

    emit2(wb, OP_LABEL, 43); /* L_loop_hdr */
    emit7(wb, OP_PHI, 3, 44, 22, 30, 53, 46); /* k */
    emit7(wb, OP_PHI, 4, 45, 25, 30, 52, 46); /* acc */
    emit5(wb, OP_SLESS_THAN, 2, 54, 44, 39);  /* k < K */
    emit4(wb, OP_BRANCH_COND, 54, 46, 55);

    emit2(wb, OP_LABEL, 46); /* L_loop_body */
    emit5(wb, OP_IADD, 3, 47, 40, 44);          /* x_idx = row * K + k */
    emit5(wb, OP_ACCESS_CHAIN, 7, 48, 16, 47);  /* &X[x_idx] */
    emit4(wb, OP_LOAD, 4, 49, 48);              /* x_val */
    emit5(wb, OP_IMUL, 3, 50, 44, 37);          /* k * N */
    emit5(wb, OP_IADD, 3, 51, 50, 33);          /* w_idx = k * N + col */
    emit5(wb, OP_ACCESS_CHAIN, 7, 56, 17, 51);  /* &W[w_idx] */
    emit4(wb, OP_LOAD, 4, 57, 56);              /* w_val */
    emit5(wb, OP_FMUL, 4, 58, 49, 57);          /* prod = x_val * w_val */
    emit5(wb, OP_FADD, 4, 52, 45, 58);          /* acc_next = acc + prod */
    emit5(wb, OP_IADD, 3, 53, 44, 23);          /* k_next = k + 1 */
    emit2(wb, OP_BRANCH, 43);

    emit2(wb, OP_LABEL, 55); /* L_post_loop */
    emit5(wb, OP_ACCESS_CHAIN, 7, 59, 18, 33); /* &B[col] */
    emit4(wb, OP_LOAD, 4, 60, 59);             /* b_val */
    emit5(wb, OP_FSUB, 4, 61, 45, 60);         /* z = acc - b_val */
    emit3(wb, OP_STORE, 31, 61);               /* local tmp = z */
    emit4(wb, OP_LOAD, 4, 62, 31);             /* z_loc = tmp */
    emit5(wb, OP_FORD_GREATER_THAN, 2, 63, 62, 25); /* z_loc > 0.0 */
    emit4(wb, OP_BRANCH_COND, 63, 64, 67);

    emit2(wb, OP_LABEL, 64); /* L_act_pos */
    emit5(wb, OP_FMUL, 4, 65, 62, 28); /* z_loc * 0.125 */
    emit5(wb, OP_FADD, 4, 66, 62, 65); /* pos = z_loc + 0.125 * z_loc */
    emit2(wb, OP_BRANCH, 70);

    emit2(wb, OP_LABEL, 67); /* L_act_neg */
    emit5(wb, OP_FMUL, 4, 68, 62, 26); /* z_loc * 0.25 */
    emit5(wb, OP_FSUB, 4, 69, 68, 27); /* neg = 0.25 * z_loc - 0.0625 */
    emit2(wb, OP_BRANCH, 70);

    emit2(wb, OP_LABEL, 70); /* L_merge */
    emit7(wb, OP_PHI, 4, 71, 66, 64, 69, 67);  /* act_val */
    emit5(wb, OP_ACCESS_CHAIN, 7, 72, 19, 42); /* &Y[out_idx] */
    emit3(wb, OP_STORE, 72, 71);               /* Y[out_idx] = act_val */
    emit1(wb, OP_RETURN);
    emit1(wb, OP_FUNCTION_END);
}

static double decode_f64_words(uint32_t lo, uint32_t hi) {
    uint32_t sign = (hi >> 31) & 1U;
    uint32_t exp_bits = (hi >> 20) & 2047U;
    uint32_t frac_hi = hi & 0xFFFFFU;
    if (exp_bits == 0 && frac_hi == 0 && lo == 0) {
        return 0.0;
    }
    double mant = 1.0 + ((double)frac_hi * 4294967296.0 + (double)lo) / 4503599627370496.0;
    int exp = (int)exp_bits - 1023;
    double val = mant;
    if (exp > 0) {
        for (int i = 0; i < exp; i++) {
            val *= 2.0;
        }
    } else if (exp < 0) {
        for (int i = 0; i < -exp; i++) {
            val *= 0.5;
        }
    }
    return sign ? -val : val;
}

static int decode_module(const WordBuf *wb, SpvModule *m) {
    for (int i = 0; i < SPV_BOUND; i++) {
        m->type_kind[i] = 0;
        m->var_sc[i] = 0;
        m->var_bind[i] = -1;
        m->var_builtin[i] = -1;
        m->const_i[i] = 0;
        m->const_f[i] = 0.0;
        m->label_pc[i] = -1;
    }
    m->magic_ok = (wb->len >= 5 && wb->words[0] == SPV_MAGIC && wb->words[1] == SPV_VER_13);
    m->word_count = wb->len;
    m->insn_count = 0;
    m->type_count = 0;
    m->var_count = 0;
    m->local_x = 1;
    m->local_y = 1;
    m->local_z = 1;
    m->entry_pc = 0;
    if (!m->magic_ok) {
        return 0;
    }

    int in_fn = 0;
    int pos = 5;
    while (pos < wb->len) {
        uint32_t hdr = wb->words[pos];
        int wc = (int)(hdr >> 16);
        int op = (int)(hdr & 0xFFFFU);
        if (wc <= 0 || pos + wc > wb->len) {
            return 0;
        }
        if (op == OP_EXECUTION_MODE && wc >= 6 && wb->words[pos + 2] == EXEC_LOCAL_SIZE) {
            m->local_x = (int)wb->words[pos + 3];
            m->local_y = (int)wb->words[pos + 4];
            m->local_z = (int)wb->words[pos + 5];
        } else if (op == OP_DECORATE && wc >= 4) {
            int tid = (int)wb->words[pos + 1];
            int dec = (int)wb->words[pos + 2];
            int val = (int)wb->words[pos + 3];
            if (dec == DEC_BINDING) {
                m->var_bind[tid] = val;
            } else if (dec == DEC_BUILTIN) {
                m->var_builtin[tid] = val;
            }
        } else if (op == OP_TYPE_VOID || op == OP_TYPE_BOOL || op == OP_TYPE_INT ||
                   op == OP_TYPE_FLOAT || op == OP_TYPE_VECTOR || op == OP_TYPE_RUNTIME_ARRAY ||
                   op == OP_TYPE_POINTER || op == OP_TYPE_FUNCTION) {
            int tid = (int)wb->words[pos + 1];
            m->type_kind[tid] = op;
            m->type_count++;
        } else if (op == OP_CONSTANT && wc >= 4) {
            int tid = (int)wb->words[pos + 1];
            int rid = (int)wb->words[pos + 2];
            if (m->type_kind[tid] == OP_TYPE_FLOAT && wc >= 5) {
                m->const_f[rid] = decode_f64_words(wb->words[pos + 3], wb->words[pos + 4]);
            } else {
                m->const_i[rid] = (int64_t)(int32_t)wb->words[pos + 3];
            }
        } else if (op == OP_VARIABLE && !in_fn && wc >= 4) {
            int rid = (int)wb->words[pos + 2];
            m->var_sc[rid] = (int)wb->words[pos + 3];
            m->var_count++;
        } else if (op == OP_FUNCTION) {
            in_fn = 1;
            m->entry_pc = m->insn_count;
        } else if (op == OP_FUNCTION_END) {
            in_fn = 0;
        } else if (in_fn && m->insn_count < MAX_INSNS) {
            int idx = m->insn_count++;
            m->ins_op[idx] = op;
            m->ins_a[idx] = 0;
            m->ins_b[idx] = 0;
            m->ins_c[idx] = 0;
            m->ins_d[idx] = 0;
            m->ins_e[idx] = 0;
            if (op == OP_LABEL) {
                int lid = (int)wb->words[pos + 1];
                m->ins_a[idx] = lid;
                m->label_pc[lid] = idx;
            } else if (op == OP_VARIABLE) {
                m->ins_a[idx] = (int)wb->words[pos + 2];
                m->ins_b[idx] = (int)wb->words[pos + 3];
                m->var_sc[m->ins_a[idx]] = m->ins_b[idx];
                m->var_count++;
            } else if (op == OP_ACCESS_CHAIN) {
                m->ins_a[idx] = (int)wb->words[pos + 2];
                m->ins_b[idx] = (int)wb->words[pos + 3];
                m->ins_c[idx] = (int)wb->words[pos + 4];
            } else if (op == OP_LOAD) {
                m->ins_a[idx] = (int)wb->words[pos + 2];
                m->ins_b[idx] = (int)wb->words[pos + 3];
                m->ins_c[idx] = (int)wb->words[pos + 1];
            } else if (op == OP_STORE) {
                m->ins_a[idx] = (int)wb->words[pos + 1];
                m->ins_b[idx] = (int)wb->words[pos + 2];
            } else if (op == OP_IADD || op == OP_IMUL || op == OP_FADD || op == OP_FSUB ||
                       op == OP_FMUL || op == OP_SLESS_THAN || op == OP_FORD_GREATER_THAN) {
                m->ins_a[idx] = (int)wb->words[pos + 2];
                m->ins_b[idx] = (int)wb->words[pos + 3];
                m->ins_c[idx] = (int)wb->words[pos + 4];
            } else if (op == OP_BRANCH) {
                m->ins_a[idx] = (int)wb->words[pos + 1];
            } else if (op == OP_BRANCH_COND) {
                m->ins_a[idx] = (int)wb->words[pos + 1];
                m->ins_b[idx] = (int)wb->words[pos + 2];
                m->ins_c[idx] = (int)wb->words[pos + 3];
            } else if (op == OP_PHI) {
                m->ins_a[idx] = (int)wb->words[pos + 2];
                m->ins_b[idx] = (int)wb->words[pos + 3];
                m->ins_c[idx] = (int)wb->words[pos + 4];
                m->ins_d[idx] = (int)wb->words[pos + 5];
                m->ins_e[idx] = (int)wb->words[pos + 6];
            }
        }
        pos += wc;
    }
    return 1;
}

static uint64_t fnv_u32_le(uint64_t h, uint32_t v) {
    static const uint64_t FNV_PRIME = 1099511628211ULL;
    for (int k = 0; k < 4; k++) {
        h ^= (uint64_t)((v >> (k * 8)) & 255U);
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
        if (s[i] < '0' || s[i] > '9') {
            return def_val;
        }
        acc = acc * 10 + (s[i] - '0');
        if (acc > 1000000) {
            return def_val;
        }
    }
    return acc > 0 ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    WordBuf wb;
    SpvModule m;
    build_spirv_module(&wb);
    if (!decode_module(&wb, &m)) {
        return 1;
    }

    int wg_x = 4;
    int wg_y = 2 * scale;
    int N = wg_x * m.local_x;
    int M = wg_y * m.local_y;
    int K = 32;
    int inv_total = M * N;

    double *buf_x = (double *)malloc((size_t)(M * K) * sizeof(double));
    double *buf_w = (double *)malloc((size_t)(K * N) * sizeof(double));
    double *buf_b = (double *)malloc((size_t)N * sizeof(double));
    double *buf_y = (double *)malloc((size_t)(M * N) * sizeof(double));
    if (!buf_x || !buf_w || !buf_b || !buf_y) {
        free(buf_x);
        free(buf_w);
        free(buf_b);
        free(buf_y);
        return 1;
    }

    for (int r = 0; r < M; r++) {
        for (int k = 0; k < K; k++) {
            buf_x[r * K + k] = (double)(((r * 17 + k * 31 + 7) % 251) - 125) / 64.0;
        }
    }
    for (int k = 0; k < K; k++) {
        for (int c = 0; c < N; c++) {
            buf_w[k * N + c] = (double)(((k * 23 + c * 13 + 11) % 239) - 119) / 64.0;
        }
    }
    for (int c = 0; c < N; c++) {
        buf_b[c] = (double)(((c * 19 + 5) % 127) - 63) / 64.0;
    }
    for (int i = 0; i < M * N; i++) {
        buf_y[i] = 0.0;
    }
    int64_t params[3] = {M, N, K};

    int64_t reg_i[SPV_BOUND];
    double reg_f[SPV_BOUND];
    int ptr_buf[SPV_BOUND];
    int ptr_idx[SPV_BOUND];
    for (int i = 0; i < SPV_BOUND; i++) {
        reg_i[i] = m.const_i[i];
        reg_f[i] = m.const_f[i];
        ptr_idx[i] = 0;
        if (m.var_sc[i] == SC_INPUT) {
            ptr_buf[i] = BUF_GID;
        } else if (m.var_sc[i] == SC_STORAGE_BUFFER) {
            ptr_buf[i] = BUF_X + m.var_bind[i];
        } else if (m.var_sc[i] == SC_FUNCTION) {
            ptr_buf[i] = BUF_LOCAL;
        } else {
            ptr_buf[i] = -1;
        }
    }

    int64_t executed_insns = 0;
    int64_t pos_act = 0;
    int64_t neg_act = 0;

    for (int gy = 0; gy < wg_y; gy++) {
        for (int gx = 0; gx < wg_x; gx++) {
            for (int ly = 0; ly < m.local_y; ly++) {
                for (int lx = 0; lx < m.local_x; lx++) {
                    int64_t gid[3] = {gx * m.local_x + lx, gy * m.local_y + ly, 0};
                    double local_f = 0.0;
                    int pc = m.entry_pc;
                    int cur_blk = -1;
                    int prev_blk = -1;
                    int running = 1;
                    while (running) {
                        int op = m.ins_op[pc];
                        int a = m.ins_a[pc];
                        int b = m.ins_b[pc];
                        int c = m.ins_c[pc];
                        executed_insns++;
                        if (op == OP_LABEL) {
                            cur_blk = a;
                            if (a == 64) {
                                pos_act++;
                            } else if (a == 67) {
                                neg_act++;
                            }
                            pc++;
                        } else if (op == OP_VARIABLE) {
                            ptr_buf[a] = BUF_LOCAL;
                            ptr_idx[a] = 0;
                            local_f = 0.0;
                            pc++;
                        } else if (op == OP_ACCESS_CHAIN) {
                            ptr_buf[a] = ptr_buf[b];
                            ptr_idx[a] = (int)reg_i[c];
                            pc++;
                        } else if (op == OP_LOAD) {
                            int bid = ptr_buf[b];
                            int idx = ptr_idx[b];
                            if (bid == BUF_GID) {
                                reg_i[a] = gid[idx];
                            } else if (bid == BUF_P) {
                                reg_i[a] = params[idx];
                            } else if (bid == BUF_X) {
                                reg_f[a] = buf_x[idx];
                            } else if (bid == BUF_W) {
                                reg_f[a] = buf_w[idx];
                            } else if (bid == BUF_B) {
                                reg_f[a] = buf_b[idx];
                            } else if (bid == BUF_LOCAL) {
                                reg_f[a] = local_f;
                            }
                            pc++;
                        } else if (op == OP_STORE) {
                            int bid = ptr_buf[a];
                            int idx = ptr_idx[a];
                            if (bid == BUF_Y) {
                                buf_y[idx] = reg_f[b];
                            } else if (bid == BUF_LOCAL) {
                                local_f = reg_f[b];
                            }
                            pc++;
                        } else if (op == OP_IADD) {
                            reg_i[a] = reg_i[b] + reg_i[c];
                            pc++;
                        } else if (op == OP_IMUL) {
                            reg_i[a] = reg_i[b] * reg_i[c];
                            pc++;
                        } else if (op == OP_FADD) {
                            reg_f[a] = reg_f[b] + reg_f[c];
                            pc++;
                        } else if (op == OP_FSUB) {
                            reg_f[a] = reg_f[b] - reg_f[c];
                            pc++;
                        } else if (op == OP_FMUL) {
                            reg_f[a] = reg_f[b] * reg_f[c];
                            pc++;
                        } else if (op == OP_SLESS_THAN) {
                            reg_i[a] = (reg_i[b] < reg_i[c]) ? 1 : 0;
                            pc++;
                        } else if (op == OP_FORD_GREATER_THAN) {
                            reg_i[a] = (reg_f[b] > reg_f[c]) ? 1 : 0;
                            pc++;
                        } else if (op == OP_PHI) {
                            int src = (prev_blk == c) ? b : m.ins_d[pc];
                            reg_i[a] = reg_i[src];
                            reg_f[a] = reg_f[src];
                            pc++;
                        } else if (op == OP_BRANCH) {
                            prev_blk = cur_blk;
                            pc = m.label_pc[a];
                        } else if (op == OP_BRANCH_COND) {
                            prev_blk = cur_blk;
                            pc = m.label_pc[reg_i[a] != 0 ? b : c];
                        } else if (op == OP_RETURN) {
                            running = 0;
                        } else {
                            running = 0;
                        }
                    }
                }
            }
        }
    }

    uint64_t fnv = 14695981039346656037ULL;
    double y_sum = 0.0;
    for (int i = 0; i < M * N; i++) {
        double v = buf_y[i];
        y_sum += v;
        int64_t q = (int64_t)floor(v * 1000000.0 + 0.5);
        fnv = fnv_u32_le(fnv, (uint32_t)(q & 0xFFFFFFFFLL));
    }
    int64_t sum_e6 = (int64_t)floor(y_sum * 1000000.0 + 0.5);

    printf("spirv_vm_compute scale=%d wg=%dx%d local=%dx%d grid=%dx%d k=%d invocations=%d\n",
           scale, wg_x, wg_y, m.local_x, m.local_y, M, N, K, inv_total);
    printf("decode magic=0x07230203 version=1.3 words=%d insns=%d types=%d vars=%d\n",
           m.word_count, m.insn_count, m.type_count, m.var_count);
    printf("result executed_insns=%lld pos_act=%lld neg_act=%lld sum_e6=%lld fnv64=%016llx\n",
           (long long)executed_insns, (long long)pos_act, (long long)neg_act, (long long)sum_e6,
           (unsigned long long)fnv);

    free(buf_x);
    free(buf_w);
    free(buf_b);
    free(buf_y);
    return 0;
}
