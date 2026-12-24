/*
 * SPIR-V SSA Optimizer Benchmark (VROOOM ICD stepping stone, C99 reference).
 *
 * Generates deterministic SPIR-V 1.3 compute shader modules, decodes them into
 * flat SSA IR, runs fixed-point Copy Propagation, Constant Folding + Algebraic
 * Simplification, CFG Branch Folding + Reachability + Phi Simplification, and
 * Mark-and-Sweep DCE, then re-encodes surviving instructions and hashes the
 * resulting SPIR-V binary stream with FNV-1a 64-bit.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    SPV_MAGIC = 0x07230203,
    SPV_VER_13 = 0x00010300,
    SPV_GEN_ZE = 0x00005A45,

    OP_CONSTANT = 43,
    OP_FUNCTION = 54,
    OP_FUNCTION_END = 56,
    OP_LOAD = 61,
    OP_STORE = 62,
    OP_COPY_OBJECT = 83,
    OP_IADD = 128,
    OP_ISUB = 130,
    OP_IMUL = 132,
    OP_IEQUAL = 170,
    OP_SLESS_THAN = 177,
    OP_BITWISE_OR = 197,
    OP_BITWISE_XOR = 198,
    OP_BITWISE_AND = 199,
    OP_PHI = 245,
    OP_LABEL = 248,
    OP_BRANCH = 249,
    OP_BRANCH_CONDITIONAL = 250,
    OP_RETURN = 253,

    INS_W = 8,
    N_STAGES = 10,
    MODULES_PER_SCALE = 128,
    MAX_ITERS = 4,
    MAX_WORDS = 4096,
    MAX_INS = 512,
    MAX_IDS = 512,
    MAX_BLKS = 128,

    LCG_MASK = 0x7FFFFFFF
};

typedef struct {
    uint32_t ins[MAX_INS * INS_W];
    int32_t def_ins[MAX_IDS];
    int32_t is_c[MAX_IDS];
    uint32_t c_val[MAX_IDS];
    int32_t alias[MAX_IDS];
    int32_t lbl_blk[MAX_IDS];
    int32_t blk_term[MAX_BLKS];
    int32_t blk_reach[MAX_BLKS];
    int32_t blk_dead[MAX_BLKS];
    int32_t n_ins;
    int32_t n_blks;
    int32_t bound;
    int64_t st[12];
} OptIr;

static int32_t lcg_next(int32_t s) {
    return (int32_t)(((int64_t)s * 1103515245LL + 12345LL) & (int64_t)LCG_MASK);
}

static uint64_t fnv_u32(uint64_t h, uint32_t v) {
    for (int k = 0; k < 4; k++) {
        h ^= (uint64_t)((v >> (k * 8)) & 0xFFu);
        h *= 1099511628211ULL;
    }
    return h;
}

static int32_t parse_pos_int(const char *s, int32_t def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9' || acc > 100000) return def_val;
        acc = acc * 10 + (s[i] - '0');
    }
    return (acc > 0 && acc <= 1000000) ? (int32_t)acc : def_val;
}

static int32_t resolve_id(const int32_t *alias, int32_t bound, int32_t id) {
    int32_t cur = id;
    for (int step = 0; step < 16; step++) {
        if (cur < 0 || cur >= bound) break;
        int32_t nxt = alias[cur];
        if (nxt == cur) break;
        cur = nxt;
    }
    return cur;
}

static uint32_t eval_binop(uint32_t op, uint32_t va, uint32_t vb) {
    switch (op) {
        case OP_IADD: return va + vb;
        case OP_ISUB: return va - vb;
        case OP_IMUL: return va * vb;
        case OP_BITWISE_OR: return va | vb;
        case OP_BITWISE_XOR: return va ^ vb;
        case OP_BITWISE_AND: return va & vb;
        case OP_IEQUAL: return (va == vb) ? 1u : 0u;
        case OP_SLESS_THAN: return ((int32_t)va < (int32_t)vb) ? 1u : 0u;
        default: return 0u;
    }
}

static int is_binop(uint32_t op) {
    return op == OP_IADD || op == OP_ISUB || op == OP_IMUL || op == OP_IEQUAL ||
           op == OP_SLESS_THAN || op == OP_BITWISE_OR || op == OP_BITWISE_XOR ||
           op == OP_BITWISE_AND;
}

static void emit1(uint32_t *ws, int32_t *n, uint32_t op) {
    ws[(*n)++] = (1u << 16) | op;
}

static void emit2(uint32_t *ws, int32_t *n, uint32_t op, uint32_t a) {
    ws[(*n)++] = (2u << 16) | op;
    ws[(*n)++] = a;
}

static void emit3(uint32_t *ws, int32_t *n, uint32_t op, uint32_t a, uint32_t b) {
    ws[(*n)++] = (3u << 16) | op;
    ws[(*n)++] = a;
    ws[(*n)++] = b;
}

static void emit4(uint32_t *ws, int32_t *n, uint32_t op, uint32_t a, uint32_t b, uint32_t c) {
    ws[(*n)++] = (4u << 16) | op;
    ws[(*n)++] = a;
    ws[(*n)++] = b;
    ws[(*n)++] = c;
}

static void emit5(uint32_t *ws, int32_t *n, uint32_t op, uint32_t a, uint32_t b, uint32_t c, uint32_t d) {
    ws[(*n)++] = (5u << 16) | op;
    ws[(*n)++] = a;
    ws[(*n)++] = b;
    ws[(*n)++] = c;
    ws[(*n)++] = d;
}

static void emit7(uint32_t *ws, int32_t *n, uint32_t op, uint32_t a, uint32_t b,
                  uint32_t c, uint32_t d, uint32_t e, uint32_t f) {
    ws[(*n)++] = (7u << 16) | op;
    ws[(*n)++] = a;
    ws[(*n)++] = b;
    ws[(*n)++] = c;
    ws[(*n)++] = d;
    ws[(*n)++] = e;
    ws[(*n)++] = f;
}

static int32_t gen_module(uint32_t *ws, int32_t m_idx) {
    int32_t seed = (int32_t)(((int64_t)135792468 + (int64_t)m_idx * 2654435761LL) & (int64_t)LCG_MASK);
    int32_t n = 5;
    ws[0] = SPV_MAGIC;
    ws[1] = SPV_VER_13;
    ws[2] = SPV_GEN_ZE;
    ws[3] = 0;
    ws[4] = 0;

    /* Constants: IDs 10..15 (c0=0, c1=1, ca, cb, cc, cmask) */
    int32_t s1 = lcg_next(seed);
    int32_t s2 = lcg_next(s1);
    int32_t s3 = lcg_next(s2);
    int32_t s4 = lcg_next(s3);
    seed = s4;
    uint32_t ca = (uint32_t)(((s1 >> 4) % 97) + 3);
    uint32_t cb = (uint32_t)(((s2 >> 4) % 89) + 5);
    uint32_t cc = (uint32_t)(((s3 >> 4) % 31) + 2);
    uint32_t cm = (uint32_t)(((s4 >> 4) & 0xFF) | 0x55);

    emit4(ws, &n, OP_CONSTANT, 3, 10, 0);
    emit4(ws, &n, OP_CONSTANT, 3, 11, 1);
    emit4(ws, &n, OP_CONSTANT, 3, 12, ca);
    emit4(ws, &n, OP_CONSTANT, 3, 13, cb);
    emit4(ws, &n, OP_CONSTANT, 3, 14, cc);
    emit4(ws, &n, OP_CONSTANT, 3, 15, cm);

    /* OpFunction id=16, Entry label=17 */
    emit5(ws, &n, OP_FUNCTION, 1, 16, 0, 2);
    emit2(ws, &n, OP_LABEL, 17);
    /* Loads from SSBO ptrs 1, 2 -> ids 18, 19; copy -> 20 */
    emit4(ws, &n, OP_LOAD, 3, 18, 1);
    emit4(ws, &n, OP_LOAD, 3, 19, 2);
    emit4(ws, &n, OP_COPY_OBJECT, 3, 20, 18);

    uint32_t cur = 20;
    uint32_t aux = 19;
    uint32_t nid = 21;

    for (int32_t stg = 0; stg < N_STAGES; stg++) {
        seed = lcg_next(seed);
        int32_t r = (seed >> 4);
        uint32_t lbl_then = nid++;
        uint32_t lbl_else = nid++;
        uint32_t lbl_mrg = nid++;

        /* Constant-foldable expression chain */
        uint32_t k1 = nid++;
        uint32_t k2 = nid++;
        uint32_t k3 = nid++;
        emit5(ws, &n, OP_IADD, 3, k1, 12, 13);
        emit5(ws, &n, OP_IMUL, 3, k2, k1, 14);
        emit5(ws, &n, OP_BITWISE_XOR, 3, k3, k2, 15);

        /* Copy chain + algebraic identities */
        uint32_t cp1 = nid++;
        uint32_t alg1 = nid++;
        uint32_t alg2 = nid++;
        uint32_t alg3 = nid++;
        emit4(ws, &n, OP_COPY_OBJECT, 3, cp1, cur);
        emit5(ws, &n, OP_IADD, 3, alg1, cp1, 10);
        emit5(ws, &n, OP_IMUL, 3, alg2, alg1, 11);
        emit5(ws, &n, OP_BITWISE_XOR, 3, alg3, aux, aux);

        /* Dead computation chain (never used by stores/branches) */
        uint32_t d1 = nid++;
        uint32_t d2 = nid++;
        emit5(ws, &n, OP_IMUL, 3, d1, alg2, k3);
        emit5(ws, &n, OP_IADD, 3, d2, d1, alg3);

        /* Branch condition: constant on even (stg + r) % 2 == 0, dynamic otherwise */
        uint32_t cond = nid++;
        if (((stg + r) & 1) == 0) {
            uint32_t cmp_rhs = ((r >> 1) & 1) ? 14u : 12u;
            emit5(ws, &n, OP_SLESS_THAN, 4, cond, k3, cmp_rhs);
        } else {
            emit5(ws, &n, OP_SLESS_THAN, 4, cond, alg2, aux);
        }
        emit4(ws, &n, OP_BRANCH_CONDITIONAL, cond, lbl_then, lbl_else);

        /* Then block */
        emit2(ws, &n, OP_LABEL, lbl_then);
        uint32_t vt1 = nid++;
        uint32_t vt2 = nid++;
        emit5(ws, &n, OP_IADD, 3, vt1, alg2, k1);
        emit5(ws, &n, OP_BITWISE_OR, 3, vt2, vt1, 10);
        if (((r >> 2) & 1) == 0) {
            emit3(ws, &n, OP_STORE, 4, vt2);
        }
        emit2(ws, &n, OP_BRANCH, lbl_mrg);

        /* Else block */
        emit2(ws, &n, OP_LABEL, lbl_else);
        uint32_t ve1 = nid++;
        uint32_t ve2 = nid++;
        if (((r >> 3) & 1) == 0) {
            emit4(ws, &n, OP_COPY_OBJECT, 3, ve1, alg2);
            emit5(ws, &n, OP_ISUB, 3, ve2, ve1, 10);
        } else {
            emit5(ws, &n, OP_ISUB, 3, ve1, alg2, k2);
            emit5(ws, &n, OP_BITWISE_XOR, 3, ve2, ve1, 15);
        }
        emit2(ws, &n, OP_BRANCH, lbl_mrg);

        /* Merge block */
        emit2(ws, &n, OP_LABEL, lbl_mrg);
        uint32_t phi = nid++;
        emit7(ws, &n, OP_PHI, 3, phi, vt2, lbl_then, ve2, lbl_else);
        uint32_t nxt = nid++;
        emit5(ws, &n, OP_IADD, 3, nxt, phi, aux);
        aux = cur;
        cur = nxt;
    }

    emit3(ws, &n, OP_STORE, 3, cur);
    emit1(ws, &n, OP_RETURN);
    emit1(ws, &n, OP_FUNCTION_END);

    ws[3] = nid;
    return n;
}

static void decode_spv(OptIr *ir, const uint32_t *ws, int32_t n_words) {
    ir->bound = (int32_t)ws[3];
    ir->n_ins = 0;
    ir->n_blks = 0;
    for (int32_t i = 0; i < 12; i++) ir->st[i] = 0;
    ir->st[2] = n_words;

    for (int32_t id = 0; id < ir->bound; id++) {
        ir->def_ins[id] = -1;
        ir->is_c[id] = 0;
        ir->c_val[id] = 0;
        ir->alias[id] = id;
        ir->lbl_blk[id] = -1;
    }
    for (int32_t b = 0; b < MAX_BLKS; b++) {
        ir->blk_term[b] = -1;
        ir->blk_reach[b] = 0;
        ir->blk_dead[b] = 0;
    }

    int32_t cur_blk = -1;
    int32_t p = 5;
    while (p < n_words) {
        uint32_t w0 = ws[p];
        int32_t wc = (int32_t)(w0 >> 16);
        uint32_t op = w0 & 0xFFFFu;
        int32_t idx = ir->n_ins++;
        uint32_t *slot = &ir->ins[idx * INS_W];
        for (int k = 0; k < INS_W; k++) slot[k] = 0;
        slot[0] = op;

        if (op == OP_LABEL) {
            cur_blk = ir->n_blks++;
            uint32_t lid = ws[p + 1];
            slot[3] = lid;
            ir->lbl_blk[lid] = cur_blk;
        } else if (op == OP_FUNCTION) {
            slot[1] = ws[p + 1];
            slot[2] = ws[p + 2];
            slot[3] = ws[p + 3];
            slot[4] = ws[p + 4];
        } else if (op == OP_CONSTANT) {
            slot[1] = ws[p + 1];
            slot[2] = ws[p + 2];
            slot[3] = ws[p + 3];
            ir->def_ins[slot[2]] = idx;
            ir->is_c[slot[2]] = 1;
            ir->c_val[slot[2]] = slot[3];
        } else if (op == OP_LOAD || op == OP_COPY_OBJECT) {
            slot[1] = ws[p + 1];
            slot[2] = ws[p + 2];
            slot[3] = ws[p + 3];
            ir->def_ins[slot[2]] = idx;
        } else if (op == OP_STORE) {
            slot[3] = ws[p + 1];
            slot[4] = ws[p + 2];
        } else if (is_binop(op)) {
            slot[1] = ws[p + 1];
            slot[2] = ws[p + 2];
            slot[3] = ws[p + 3];
            slot[4] = ws[p + 4];
            ir->def_ins[slot[2]] = idx;
        } else if (op == OP_PHI) {
            slot[1] = ws[p + 1];
            slot[2] = ws[p + 2];
            slot[3] = ws[p + 3];
            slot[4] = ws[p + 4];
            slot[5] = ws[p + 5];
            slot[6] = ws[p + 6];
            ir->def_ins[slot[2]] = idx;
        } else if (op == OP_BRANCH) {
            slot[3] = ws[p + 1];
            if (cur_blk >= 0) ir->blk_term[cur_blk] = idx;
        } else if (op == OP_BRANCH_CONDITIONAL) {
            slot[3] = ws[p + 1];
            slot[4] = ws[p + 2];
            slot[5] = ws[p + 3];
            if (cur_blk >= 0) ir->blk_term[cur_blk] = idx;
        } else if (op == OP_RETURN) {
            if (cur_blk >= 0) ir->blk_term[cur_blk] = idx;
        }

        slot[7] = (uint32_t)(cur_blk + 1);
        p += wc;
    }
    ir->st[0] = ir->n_ins;
}

static void pass_copy_prop(OptIr *ir) {
    for (int32_t i = 0; i < ir->n_ins; i++) {
        uint32_t *s = &ir->ins[i * INS_W];
        uint32_t op = s[0];
        if (op == 0) continue;

        if (op == OP_COPY_OBJECT) {
            int32_t src = resolve_id(ir->alias, ir->bound, (int32_t)s[3]);
            if ((uint32_t)src != s[3]) { s[3] = (uint32_t)src; ir->st[6]++; ir->st[11] = 1; }
            int32_t res = (int32_t)s[2];
            if (ir->alias[res] != src) { ir->alias[res] = src; ir->st[11] = 1; }
            if (ir->is_c[src] && !ir->is_c[res]) {
                ir->is_c[res] = 1;
                ir->c_val[res] = ir->c_val[src];
                ir->st[11] = 1;
            }
        } else if (op == OP_STORE) {
            int32_t v = resolve_id(ir->alias, ir->bound, (int32_t)s[4]);
            if ((uint32_t)v != s[4]) { s[4] = (uint32_t)v; ir->st[6]++; ir->st[11] = 1; }
        } else if (op == OP_BRANCH_CONDITIONAL) {
            int32_t c = resolve_id(ir->alias, ir->bound, (int32_t)s[3]);
            if ((uint32_t)c != s[3]) { s[3] = (uint32_t)c; ir->st[6]++; ir->st[11] = 1; }
        } else if (is_binop(op)) {
            int32_t ra = resolve_id(ir->alias, ir->bound, (int32_t)s[3]);
            int32_t rb = resolve_id(ir->alias, ir->bound, (int32_t)s[4]);
            if ((uint32_t)ra != s[3]) { s[3] = (uint32_t)ra; ir->st[6]++; ir->st[11] = 1; }
            if ((uint32_t)rb != s[4]) { s[4] = (uint32_t)rb; ir->st[6]++; ir->st[11] = 1; }
        } else if (op == OP_PHI) {
            int32_t v0 = resolve_id(ir->alias, ir->bound, (int32_t)s[3]);
            int32_t v1 = resolve_id(ir->alias, ir->bound, (int32_t)s[5]);
            if ((uint32_t)v0 != s[3]) { s[3] = (uint32_t)v0; ir->st[6]++; ir->st[11] = 1; }
            if ((uint32_t)v1 != s[5]) { s[5] = (uint32_t)v1; ir->st[6]++; ir->st[11] = 1; }
            if (v0 == v1) {
                int32_t res = (int32_t)s[2];
                s[0] = OP_COPY_OBJECT;
                s[3] = (uint32_t)v0;
                s[4] = 0; s[5] = 0; s[6] = 0;
                ir->alias[res] = v0;
                if (ir->is_c[v0]) { ir->is_c[res] = 1; ir->c_val[res] = ir->c_val[v0]; }
                ir->st[7]++;
                ir->st[11] = 1;
            }
        }
    }
}

static void pass_const_fold(OptIr *ir) {
    for (int32_t i = 0; i < ir->n_ins; i++) {
        uint32_t *s = &ir->ins[i * INS_W];
        uint32_t op = s[0];
        if (!is_binop(op)) continue;

        int32_t res = (int32_t)s[2];
        int32_t ra = resolve_id(ir->alias, ir->bound, (int32_t)s[3]);
        int32_t rb = resolve_id(ir->alias, ir->bound, (int32_t)s[4]);
        int ca = ir->is_c[ra];
        int cb = ir->is_c[rb];
        uint32_t va = ir->c_val[ra];
        uint32_t vb = ir->c_val[rb];

        if (ca && cb) {
            uint32_t v = eval_binop(op, va, vb);
            s[0] = OP_CONSTANT; s[3] = v; s[4] = 0;
            ir->is_c[res] = 1; ir->c_val[res] = v;
            ir->st[4]++; ir->st[11] = 1;
            continue;
        }

        int kind = 0;
        uint32_t val = 0;
        if (op == OP_IADD) {
            if (cb && vb == 0) { kind = 1; val = (uint32_t)ra; }
            else if (ca && va == 0) { kind = 1; val = (uint32_t)rb; }
        } else if (op == OP_ISUB) {
            if (cb && vb == 0) { kind = 1; val = (uint32_t)ra; }
            else if (ra == rb) { kind = 2; val = 0; }
        } else if (op == OP_IMUL) {
            if ((ca && va == 0) || (cb && vb == 0)) { kind = 2; val = 0; }
            else if (cb && vb == 1) { kind = 1; val = (uint32_t)ra; }
            else if (ca && va == 1) { kind = 1; val = (uint32_t)rb; }
        } else if (op == OP_BITWISE_OR) {
            if (cb && vb == 0) { kind = 1; val = (uint32_t)ra; }
            else if (ca && va == 0) { kind = 1; val = (uint32_t)rb; }
            else if (ra == rb) { kind = 1; val = (uint32_t)ra; }
        } else if (op == OP_BITWISE_AND) {
            if ((ca && va == 0) || (cb && vb == 0)) { kind = 2; val = 0; }
            else if (ra == rb) { kind = 1; val = (uint32_t)ra; }
        } else if (op == OP_BITWISE_XOR) {
            if (cb && vb == 0) { kind = 1; val = (uint32_t)ra; }
            else if (ca && va == 0) { kind = 1; val = (uint32_t)rb; }
            else if (ra == rb) { kind = 2; val = 0; }
        } else if (op == OP_IEQUAL) {
            if (ra == rb) { kind = 2; val = 1; }
        } else if (op == OP_SLESS_THAN) {
            if (ra == rb) { kind = 2; val = 0; }
        }

        if (kind == 1) {
            s[0] = OP_COPY_OBJECT; s[3] = val; s[4] = 0;
            ir->alias[res] = (int32_t)val;
            ir->st[5]++; ir->st[11] = 1;
        } else if (kind == 2) {
            s[0] = OP_CONSTANT; s[3] = val; s[4] = 0;
            ir->is_c[res] = 1; ir->c_val[res] = val;
            ir->st[5]++; ir->st[11] = 1;
        }
    }
}

static void pass_cfg_opt(OptIr *ir) {
    for (int32_t i = 0; i < ir->n_ins; i++) {
        uint32_t *s = &ir->ins[i * INS_W];
        if (s[0] == OP_BRANCH_CONDITIONAL) {
            int32_t c = resolve_id(ir->alias, ir->bound, (int32_t)s[3]);
            if (ir->is_c[c]) {
                uint32_t tgt = (ir->c_val[c] != 0) ? s[4] : s[5];
                s[0] = OP_BRANCH; s[3] = tgt; s[4] = 0; s[5] = 0;
                ir->st[8]++; ir->st[11] = 1;
            } else if (s[4] == s[5]) {
                uint32_t tgt = s[4];
                s[0] = OP_BRANCH; s[3] = tgt; s[4] = 0; s[5] = 0;
                ir->st[8]++; ir->st[11] = 1;
            }
        }
    }

    for (int32_t b = 0; b < ir->n_blks; b++) ir->blk_reach[b] = 0;
    if (ir->n_blks > 0) ir->blk_reach[0] = 1;
    int grew = 1;
    while (grew) {
        grew = 0;
        for (int32_t b = 0; b < ir->n_blks; b++) {
            if (!ir->blk_reach[b]) continue;
            int32_t ti = ir->blk_term[b];
            if (ti < 0) continue;
            uint32_t *s = &ir->ins[ti * INS_W];
            if (s[0] == OP_BRANCH) {
                int32_t tb = ir->lbl_blk[s[3]];
                if (tb >= 0 && !ir->blk_reach[tb]) { ir->blk_reach[tb] = 1; grew = 1; }
            } else if (s[0] == OP_BRANCH_CONDITIONAL) {
                int32_t t1 = ir->lbl_blk[s[4]];
                int32_t t2 = ir->lbl_blk[s[5]];
                if (t1 >= 0 && !ir->blk_reach[t1]) { ir->blk_reach[t1] = 1; grew = 1; }
                if (t2 >= 0 && !ir->blk_reach[t2]) { ir->blk_reach[t2] = 1; grew = 1; }
            }
        }
    }

    for (int32_t b = 0; b < ir->n_blks; b++) {
        if (!ir->blk_reach[b] && !ir->blk_dead[b]) {
            ir->blk_dead[b] = 1;
            ir->st[9]++;
            ir->st[11] = 1;
        }
    }

    for (int32_t i = 0; i < ir->n_ins; i++) {
        uint32_t *s = &ir->ins[i * INS_W];
        if (s[0] == 0) continue;
        int32_t b = (int32_t)s[7] - 1;
        if (b >= 0 && !ir->blk_reach[b]) {
            s[0] = 0;
            ir->st[10]++;
            ir->st[11] = 1;
        } else if (s[0] == OP_PHI) {
            int32_t b0 = ir->lbl_blk[s[4]];
            int32_t b1 = ir->lbl_blk[s[6]];
            int r0 = (b0 >= 0 && ir->blk_reach[b0]);
            int r1 = (b1 >= 0 && ir->blk_reach[b1]);
            if (r0 != r1) {
                int32_t keep = resolve_id(ir->alias, ir->bound, (int32_t)(r0 ? s[3] : s[5]));
                int32_t res = (int32_t)s[2];
                s[0] = OP_COPY_OBJECT; s[3] = (uint32_t)keep; s[4] = 0; s[5] = 0; s[6] = 0;
                ir->alias[res] = keep;
                if (ir->is_c[keep]) { ir->is_c[res] = 1; ir->c_val[res] = ir->c_val[keep]; }
                ir->st[7]++; ir->st[11] = 1;
            }
        }
    }
}

static void pass_dce(OptIr *ir) {
    int32_t live[MAX_INS];
    for (int32_t i = 0; i < ir->n_ins; i++) {
        uint32_t op = ir->ins[i * INS_W];
        live[i] = (op == OP_FUNCTION || op == OP_FUNCTION_END || op == OP_LABEL ||
                   op == OP_BRANCH || op == OP_BRANCH_CONDITIONAL ||
                   op == OP_RETURN || op == OP_STORE) ? 1 : 0;
    }

    int grew = 1;
    while (grew) {
        grew = 0;
        for (int32_t i = ir->n_ins - 1; i >= 0; i--) {
            if (!live[i]) continue;
            uint32_t *s = &ir->ins[i * INS_W];
            uint32_t op = s[0];
            int32_t u0 = -1, u1 = -1;
            if (op == OP_STORE) { u0 = (int32_t)s[4]; }
            else if (op == OP_COPY_OBJECT || op == OP_BRANCH_CONDITIONAL) { u0 = (int32_t)s[3]; }
            else if (is_binop(op)) { u0 = (int32_t)s[3]; u1 = (int32_t)s[4]; }
            else if (op == OP_PHI) { u0 = (int32_t)s[3]; u1 = (int32_t)s[5]; }

            if (u0 >= 0 && u0 < ir->bound) {
                int32_t d = ir->def_ins[u0];
                if (d >= 0 && ir->ins[d * INS_W] != 0 && !live[d]) { live[d] = 1; grew = 1; }
            }
            if (u1 >= 0 && u1 < ir->bound) {
                int32_t d = ir->def_ins[u1];
                if (d >= 0 && ir->ins[d * INS_W] != 0 && !live[d]) { live[d] = 1; grew = 1; }
            }
        }
    }

    for (int32_t i = 0; i < ir->n_ins; i++) {
        uint32_t *s = &ir->ins[i * INS_W];
        if (s[0] != 0 && !live[i]) {
            s[0] = 0;
            ir->st[10]++;
        }
    }
}

static uint64_t encode_and_hash(OptIr *ir, uint64_t h) {
    int32_t ins_after = 0;
    int32_t words_after = 5;
    h = fnv_u32(h, SPV_MAGIC);
    h = fnv_u32(h, SPV_VER_13);
    h = fnv_u32(h, SPV_GEN_ZE);
    h = fnv_u32(h, (uint32_t)ir->bound);
    h = fnv_u32(h, 0);

    for (int32_t i = 0; i < ir->n_ins; i++) {
        uint32_t *s = &ir->ins[i * INS_W];
        uint32_t op = s[0];
        if (op == 0) continue;
        ins_after++;

        if (op == OP_RETURN || op == OP_FUNCTION_END) {
            h = fnv_u32(h, (1u << 16) | op);
            words_after += 1;
        } else if (op == OP_LABEL || op == OP_BRANCH) {
            h = fnv_u32(h, (2u << 16) | op);
            h = fnv_u32(h, s[3]);
            words_after += 2;
        } else if (op == OP_STORE) {
            h = fnv_u32(h, (3u << 16) | op);
            h = fnv_u32(h, s[3]);
            h = fnv_u32(h, s[4]);
            words_after += 3;
        } else if (op == OP_CONSTANT || op == OP_LOAD || op == OP_COPY_OBJECT) {
            h = fnv_u32(h, (4u << 16) | op);
            h = fnv_u32(h, s[1]);
            h = fnv_u32(h, s[2]);
            h = fnv_u32(h, s[3]);
            words_after += 4;
        } else if (op == OP_BRANCH_CONDITIONAL) {
            h = fnv_u32(h, (4u << 16) | op);
            h = fnv_u32(h, s[3]);
            h = fnv_u32(h, s[4]);
            h = fnv_u32(h, s[5]);
            words_after += 4;
        } else if (op == OP_FUNCTION || is_binop(op)) {
            h = fnv_u32(h, (5u << 16) | op);
            h = fnv_u32(h, s[1]);
            h = fnv_u32(h, s[2]);
            h = fnv_u32(h, s[3]);
            h = fnv_u32(h, s[4]);
            words_after += 5;
        } else if (op == OP_PHI) {
            h = fnv_u32(h, (7u << 16) | op);
            h = fnv_u32(h, s[1]);
            h = fnv_u32(h, s[2]);
            h = fnv_u32(h, s[3]);
            h = fnv_u32(h, s[4]);
            h = fnv_u32(h, s[5]);
            h = fnv_u32(h, s[6]);
            words_after += 7;
        }
    }
    ir->st[1] = ins_after;
    ir->st[3] = words_after;
    return h;
}

int main(int argc, char **argv) {
    int32_t scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int32_t modules = scale * MODULES_PER_SCALE;
    uint32_t ws[MAX_WORDS];
    OptIr ir;

    int64_t tot[11] = {0};
    uint64_t h = 0xcbf29ce484222325ULL;

    for (int32_t m = 0; m < modules; m++) {
        int32_t nw = gen_module(ws, m);
        decode_spv(&ir, ws, nw);
        for (int32_t it = 0; it < MAX_ITERS; it++) {
            ir.st[11] = 0;
            pass_copy_prop(&ir);
            pass_const_fold(&ir);
            pass_cfg_opt(&ir);
            if (!ir.st[11]) break;
        }
        pass_dce(&ir);
        h = encode_and_hash(&ir, h);
        for (int k = 0; k < 11; k++) tot[k] += ir.st[k];
    }

    printf("vulkan_spirv_opt scale=%d modules=%d stages=%d\n", scale, modules, N_STAGES);
    printf("ir insns_before=%lld insns_after=%lld words_before=%lld words_after=%lld\n",
           (long long)tot[0], (long long)tot[1], (long long)tot[2], (long long)tot[3]);
    printf("opts const_folded=%lld alg_simp=%lld copies_prop=%lld phis_simp=%lld"
           " branches_folded=%lld dead_blks=%lld dce_removed=%lld\n",
           (long long)tot[4], (long long)tot[5], (long long)tot[6], (long long)tot[7],
           (long long)tot[8], (long long)tot[9], (long long)tot[10]);
    printf("result fnv64=%016llx\n", (unsigned long long)h);
    return 0;
}
