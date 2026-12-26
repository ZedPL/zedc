/*
 * Deterministic Fast Bilinear Matrix Multiplication Benchmark:
 * AxionProofs WR1 <4x4x4 : 48> (168 pure-Z residual + 38 CoB ops) +
 * AxionProofs Thm5 <3x3x3 : 23> (52 pure-Z inner + 3 GL_9(Z) shears)
 * (C99 Reference).
 *
 * Runs batched recursive bilinear matrix multiplications scaled linearly by `scale`
 * (scale=1 default, scale=8 scaling — exact O(N) scaling):
 *   1. Batched f64 WR1 <4x4x4 : 48> recursive multiplication (N4=128, cutoff=8, 2 levels: 128->32->8).
 *   2. Batched f64 Thm5 <3x3x3 : 23> recursive multiplication (N3=81, cutoff=9, 2 levels: 81->27->9).
 *   3. Batched int64 Thm5 <3x3x3 : 23> exact-ring recursive multiplication (N3=81, cutoff=9, 2 levels).
 *   4. Exact naive reference verification (max abs error for f64, exact 0 error for int64) +
 *      split-limb 64-bit FNV-1a digest matching Pure-Zed bit-for-bit.
 *
 * Attribution: Exact rational certificates and SLP schedules from Kias Henry
 * (`AxionProofs/fast-matmul-4x4-48`, MIT License) as packaged in `zed/lib/tensor/fast_matmul*.zed`.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    N4 = 128,
    CUTOFF_4X4 = 8,
    N3 = 81,
    CUTOFF_3X3 = 9,
    BATCH_WR1_PER_SCALE = 2,
    BATCH_M3_F64_PER_SCALE = 2,
    BATCH_M3_I64_PER_SCALE = 2,
    SLP_TILE_LEN = 64,
    LCG_MASK = 2147483647
};

static const int64_t SLP_OP_RADIX = 268435456LL;
static const int64_t SLP_OUT_RADIX = 512LL;
static const double ERR_TOL = 1.0e-9;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

/* ---- AxionProofs WR1 <4x4x4 : 48> packed SLP tables ---- */

static const int64_t WR1_L_ALT_OPS[22] = {
    211454410686480LL, 4504085781418002LL, 282855020430612LL, 4732647835304726LL,
    423731005952792LL, 334671117619482LL, 440156051675676LL, 388067223475998LL,
    4963135645423904LL, 5103186474442274LL, 615736445379108LL, 4822674644673574LL,
    5033987557037096LL, 705554429192234LL, 775236513567788LL, 5314502072208942LL,
    4981831636102960LL, 5385559085026098LL, 4839377221068340LL, 935561737745718LL,
    969234804321336LL, 4824191842859322LL
};

static const int64_t WR1_L_ALT_OUTS[12] = {
    7660637741LL, 145255432LL, 6182408724LL, 1485600266LL,
    3906760751LL, 545533443LL, 2294552610LL, 3357045762LL,
    1754803251LL, 2561422364LL, 2157190670LL, 5381313076LL
};

static const int64_t WR1_R_ALT_OPS[22] = {
    4714847879299600LL, 4785423302590994LL, 4751201557221652LL, 4645855135076886LL,
    423799725296408LL, 158817958952986LL, 4787006552610588LL, 4628746117845278LL,
    564195780859168LL, 457818566500642LL, 5121397657641252LL, 4981210461573414LL,
    5173694270215720LL, 4928503714226986LL, 776061147814700LL, 811452200649518LL,
    5332094795322160LL, 5228328922255154LL, 811041494801972LL, 5070275216740918LL,
    950130803029304LL, 971022063646522LL
};

static const int64_t WR1_R_ALT_OUTS[12] = {
    2160873508LL, 6590300675LL, 2833257015LL, 1487144970LL,
    7655135761LL, 7796448776LL, 4434445358LL, 7259032123LL,
    6449278479LL, 5244205599LL, 3634901518LL, 4029677574LL
};

static const int64_t WR1_P_ALT_OPS[40] = {
    405183190471984LL, 4718155527105330LL, 4980320884302388LL, 4560101803111734LL,
    704458675655480LL, 5510355802863674LL, 866156662362172LL, 5493039584060478LL,
    866432614416192LL, 901686241332546LL, 5704491007743556LL, 5440814910281798LL,
    1113275139049288LL, 811047414993482LL, 849668283910732LL, 5828394909912398LL,
    5793348510812496LL, 1218899643421010LL, 5670479180151636LL, 5934499930908502LL,
    1216152491939672LL, 5424602486102362LL, 5336779532094044LL, 1378057190333790LL,
    1496323946991456LL, 1009515693105506LL, 5829912659231844LL, 5126363179779942LL,
    341426551589480LL, 1164136664476010LL, 1602292582017900LL, 1548210910752110LL,
    6059438932648048LL, 1744543512986226LL, 1671289086571380LL, 1654109767300470LL,
    4592761291634552LL, 406577463196026LL, 1408439253236604LL, 1656310922247550LL
};

static const int64_t WR1_P_ALT_OUTS[4] = {
    16407133311LL, 15331290232LL, 14524407409LL, 13583045226LL
};

static const int64_t WR1_L_COB_OPS[7] = {
    229321458190864LL, 9008441306648850LL, 4609639434946068LL, 4873385307079702LL,
    4558032163963160LL, 123427428171802LL, 9009131186493980LL
};

static const int64_t WR1_L_COB_OUTS[4] = {
    3361216019LL, 3088857606LL, 2016942612LL, 405803009LL
};

static const int64_t WR1_R_COB_OPS[7] = {
    4785354046179344LL, 4697737267249170LL, 4627094165456916LL, 9008717275272470LL,
    4751546227754520LL, 247122486231066LL, 9009131203271196LL
};

static const int64_t WR1_R_COB_OUTS[4] = {
    3363052049LL, 3090162696LL, 2016153108LL, 1879835142LL
};

static const int64_t WR1_P_COB_OPS[5] = {
    281754434930448LL, 4591977992556306LL, 335013103014676LL,
    4733816049109270LL, 4681177466733336LL
};

static const int64_t WR1_P_COB_OUTS[4] = {
    1615074309LL, 1074270740LL, 1880894982LL, 138949141LL
};

/* ---- AxionProofs Thm5 <3x3x3 : 23> packed SLP tables ---- */

static const int64_t M3_P_CONV_OPS[1] = {329737LL};
static const int64_t M3_P_CONV_OUTS[3] = {403177984LL, 941099524LL, 9LL};

static const int64_t M3_Q_CONV_OPS[1] = {521LL};
static const int64_t M3_Q_CONV_OUTS[3] = {405012992LL, 941099524LL, 8LL};

static const int64_t M3_R_CONV_OPS[1] = {133129LL};
static const int64_t M3_R_CONV_OUTS[3] = {403177984LL, 941099524LL, 9LL};

static const int64_t M3_U_INNER_OPS[7] = {
    13616904488944137LL, 88651346414091LL, 106450278485005LL,
    13511559108562447LL, 4645441476104209LL, 54087614009619LL, 267029LL
};
static const int64_t M3_U_INNER_OUTS[6] = {
    402915840LL, 806619140LL, 35772173831LL, 1480071689LL, 37249880335LL, 71837971LL
};

static const int64_t M3_V_INNER_OPS[7] = {
    13616835719071241LL, 4627366626592779LL, 4539681127599117LL,
    88721156869647LL, 13758193830400017LL, 124387638645267LL, 70677LL
};
static const int64_t M3_V_INNER_OUTS[6] = {
    206316034LL, 36106405891LL, 1613236227LL, 71965963LL, 740299269LL, 5644052LL
};

static const int64_t M3_W_INNER_OPS[13] = {
    264164111089687LL, 176822210990617LL, 4681178272106523LL, 105904834218781LL,
    54846782903327LL, 369582490853153LL, 5015706833588515LL, 5085870006801957LL,
    617592677140263LL, 652021722320425LL, 686725544749355LL, 758812812974637LL,
    793241824594991LL
};
static const int64_t M3_W_INNER_OUTS[3] = {4844182576LL, 5916085280LL, 42LL};

/* ---- Utility helpers ---- */

static inline int min_i(int a, int b) { return a < b ? a : b; }
static inline double fabs_d(double x) { return x < 0.0 ? (0.0 - x) : x; }
static inline int64_t iabs64(int64_t x) { return x < 0 ? -x : x; }

static inline int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5);
}

static inline int64_t lcg_next(int64_t s) {
    return ((s & (int64_t)LCG_MASK) * 1103515245LL + 12345LL) & (int64_t)LCG_MASK;
}

static Hash64 fnv64_i64(Hash64 h, int64_t v) {
    uint32_t hi = h.hi;
    uint32_t lo = h.lo;
    for (int k = 0; k < 8; k++) {
        uint64_t b = ((uint64_t)v >> (k * 8)) & 255ULL;
        uint64_t x = (uint64_t)lo ^ b;
        uint64_t p = x * 435ULL;
        uint64_t nhi = ((uint64_t)hi * 435ULL + (x & 16777215ULL) * 256ULL + (p >> 32)) &
                       4294967295ULL;
        hi = (uint32_t)nhi;
        lo = (uint32_t)(p & 4294967295ULL);
    }
    Hash64 out = {hi, lo};
    return out;
}

static int parse_scale_arg(const char *s, int def_val) {
    if (!s || !s[0]) return def_val;
    int acc = 0;
    for (const char *p = s; *p; p++) {
        if (*p < '0' || *p > '9' || acc > 100) return def_val;
        acc = acc * 10 + (*p - '0');
    }
    return (acc >= 1 && acc <= 64) ? acc : def_val;
}

static int parse_scale_args(int argc, char **argv) {
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            return parse_scale_arg(argv[i + 1], 1);
        }
    }
    if (argc > 1) return parse_scale_arg(argv[1], 1);
    return 1;
}

/* ---- SLP evaluators (f64 and int64, L1-tiled) ---- */

static inline int64_t unpack_op_word(const int64_t *packed_ops, int oi) {
    int64_t w = packed_ops[oi / 2];
    return (oi % 2 == 0) ? (w % SLP_OP_RADIX) : (w / SLP_OP_RADIX);
}

static inline int64_t unpack_out_word(const int64_t *packed_outs, int oi) {
    int64_t w = packed_outs[oi / 4];
    int lane = oi % 4;
    int64_t shifted = w;
    if (lane == 1) shifted = w / SLP_OUT_RADIX;
    else if (lane == 2) shifted = w / 262144LL;
    else if (lane == 3) shifted = w / 134217728LL;
    return shifted % SLP_OUT_RADIX;
}

static void eval_slp_f64(
    const double *inp,
    double *out,
    int n_in,
    int n_out,
    int n_nodes,
    int n_ops,
    int block_len,
    const int64_t *packed_ops,
    const int64_t *packed_outs
) {
    double *nd = (double *)malloc((size_t)(n_nodes * SLP_TILE_LEN) * sizeof(double));
    for (int base = 0; base < block_len; base += SLP_TILE_LEN) {
        int tlen = min_i(SLP_TILE_LEN, block_len - base);
        for (int ii = 0; ii < n_in; ii++) {
            int src_base = ii * block_len + base;
            int dst_base = ii * tlen;
            for (int k = 0; k < tlen; k++) {
                nd[dst_base + k] = inp[src_base + k];
            }
        }
        for (int oi = 0; oi < n_ops; oi++) {
            int64_t ow = unpack_op_word(packed_ops, oi);
            int dst_base = (int)(ow % 256LL) * tlen;
            int a_base = (int)((ow / 256LL) % 256LL) * tlen;
            int b_base = (int)((ow / 65536LL) % 256LL) * tlen;
            int kind = (int)(ow / 16777216LL);
            if (kind == 0) {
                for (int k = 0; k < tlen; k++) nd[dst_base + k] = nd[a_base + k] + nd[b_base + k];
            } else if (kind == 1) {
                for (int k = 0; k < tlen; k++) nd[dst_base + k] = nd[a_base + k] - nd[b_base + k];
            } else if (kind == 2) {
                for (int k = 0; k < tlen; k++) nd[dst_base + k] = nd[a_base + k] * 0.5;
            } else if (kind == 3) {
                for (int k = 0; k < tlen; k++) nd[dst_base + k] = nd[b_base + k] - nd[a_base + k];
            } else {
                for (int k = 0; k < tlen; k++) nd[dst_base + k] = -(nd[a_base + k] + nd[b_base + k]);
            }
        }
        for (int oi = 0; oi < n_out; oi++) {
            int64_t ow = unpack_out_word(packed_outs, oi);
            int node_base = (int)(ow % 256LL) * tlen;
            int neg = ow >= 256LL;
            int dst_base = oi * block_len + base;
            if (neg) {
                for (int k = 0; k < tlen; k++) out[dst_base + k] = -nd[node_base + k];
            } else {
                for (int k = 0; k < tlen; k++) out[dst_base + k] = nd[node_base + k];
            }
        }
    }
    free(nd);
}

static void eval_slp_i64(
    const int64_t *inp,
    int64_t *out,
    int n_in,
    int n_out,
    int n_nodes,
    int n_ops,
    int block_len,
    const int64_t *packed_ops,
    const int64_t *packed_outs
) {
    int64_t *nd = (int64_t *)malloc((size_t)(n_nodes * SLP_TILE_LEN) * sizeof(int64_t));
    for (int base = 0; base < block_len; base += SLP_TILE_LEN) {
        int tlen = min_i(SLP_TILE_LEN, block_len - base);
        for (int ii = 0; ii < n_in; ii++) {
            int src_base = ii * block_len + base;
            int dst_base = ii * tlen;
            for (int k = 0; k < tlen; k++) {
                nd[dst_base + k] = inp[src_base + k];
            }
        }
        for (int oi = 0; oi < n_ops; oi++) {
            int64_t ow = unpack_op_word(packed_ops, oi);
            int dst_base = (int)(ow % 256LL) * tlen;
            int a_base = (int)((ow / 256LL) % 256LL) * tlen;
            int b_base = (int)((ow / 65536LL) % 256LL) * tlen;
            int kind = (int)(ow / 16777216LL);
            if (kind == 0) {
                for (int k = 0; k < tlen; k++) nd[dst_base + k] = nd[a_base + k] + nd[b_base + k];
            } else if (kind == 1) {
                for (int k = 0; k < tlen; k++) nd[dst_base + k] = nd[a_base + k] - nd[b_base + k];
            } else if (kind == 3) {
                for (int k = 0; k < tlen; k++) nd[dst_base + k] = nd[b_base + k] - nd[a_base + k];
            } else {
                for (int k = 0; k < tlen; k++) nd[dst_base + k] = -(nd[a_base + k] + nd[b_base + k]);
            }
        }
        for (int oi = 0; oi < n_out; oi++) {
            int64_t ow = unpack_out_word(packed_outs, oi);
            int node_base = (int)(ow % 256LL) * tlen;
            int neg = ow >= 256LL;
            int dst_base = oi * block_len + base;
            if (neg) {
                for (int k = 0; k < tlen; k++) out[dst_base + k] = -nd[node_base + k];
            } else {
                for (int k = 0; k < tlen; k++) out[dst_base + k] = nd[node_base + k];
            }
        }
    }
    free(nd);
}

/* ---- Block split / merge & transposed-B leaf microkernels ---- */

static void split_blocks_f64(const double *mat, double *out, int n, int d) {
    int q = n / d;
    int q2 = q * q;
    for (int bi = 0; bi < d; bi++) {
        for (int bj = 0; bj < d; bj++) {
            int blk_base = (bi * d + bj) * q2;
            for (int r = 0; r < q; r++) {
                int src_row = (bi * q + r) * n + bj * q;
                int dst_row = blk_base + r * q;
                for (int c = 0; c < q; c++) {
                    out[dst_row + c] = mat[src_row + c];
                }
            }
        }
    }
}

static void merge_blocks_f64(const double *blocks, double *out, int n, int d) {
    int q = n / d;
    int q2 = q * q;
    for (int bi = 0; bi < d; bi++) {
        for (int bj = 0; bj < d; bj++) {
            int blk_base = (bi * d + bj) * q2;
            for (int r = 0; r < q; r++) {
                int dst_row = (bi * q + r) * n + bj * q;
                int src_row = blk_base + r * q;
                for (int c = 0; c < q; c++) {
                    out[dst_row + c] = blocks[src_row + c];
                }
            }
        }
    }
}

static void split_blocks_i64(const int64_t *mat, int64_t *out, int n, int d) {
    int q = n / d;
    int q2 = q * q;
    for (int bi = 0; bi < d; bi++) {
        for (int bj = 0; bj < d; bj++) {
            int blk_base = (bi * d + bj) * q2;
            for (int r = 0; r < q; r++) {
                int src_row = (bi * q + r) * n + bj * q;
                int dst_row = blk_base + r * q;
                for (int c = 0; c < q; c++) {
                    out[dst_row + c] = mat[src_row + c];
                }
            }
        }
    }
}

static void merge_blocks_i64(const int64_t *blocks, int64_t *out, int n, int d) {
    int q = n / d;
    int q2 = q * q;
    for (int bi = 0; bi < d; bi++) {
        for (int bj = 0; bj < d; bj++) {
            int blk_base = (bi * d + bj) * q2;
            for (int r = 0; r < q; r++) {
                int dst_row = (bi * q + r) * n + bj * q;
                int src_row = blk_base + r * q;
                for (int c = 0; c < q; c++) {
                    out[dst_row + c] = blocks[src_row + c];
                }
            }
        }
    }
}

static void leaf_mul_sq_f64(int n, const double *a, const double *b, double *c, double *bt) {
    for (int j = 0; j < n; j++) {
        int bt_row = j * n;
        for (int k = 0; k < n; k++) {
            bt[bt_row + k] = b[k * n + j];
        }
    }
    for (int i = 0; i < n; i++) {
        int a_row = i * n;
        int c_row = i * n;
        for (int j = 0; j < n; j++) {
            int bt_row = j * n;
            double acc = 0.0;
            for (int k = 0; k < n; k++) {
                acc = acc + a[a_row + k] * bt[bt_row + k];
            }
            c[c_row + j] = acc;
        }
    }
}

static void leaf_mul_sq_i64(int n, const int64_t *a, const int64_t *b, int64_t *c, int64_t *bt) {
    for (int j = 0; j < n; j++) {
        int bt_row = j * n;
        for (int k = 0; k < n; k++) {
            bt[bt_row + k] = b[k * n + j];
        }
    }
    for (int i = 0; i < n; i++) {
        int a_row = i * n;
        int c_row = i * n;
        for (int j = 0; j < n; j++) {
            int bt_row = j * n;
            int64_t acc = 0;
            for (int k = 0; k < n; k++) {
                acc = acc + a[a_row + k] * bt[bt_row + k];
            }
            c[c_row + j] = acc;
        }
    }
}

/* ---- WR1 <4x4x4 : 48> recursive bilinear f64 multiplication ---- */

static void wr1_cob_l_f64(const double *x, double *out, int n, int cutoff) {
    if (n <= cutoff || (n % 4) != 0) {
        memcpy(out, x, (size_t)(n * n) * sizeof(double));
        return;
    }
    int q = n / 4;
    int q2 = q * q;
    double *in16 = (double *)malloc((size_t)(16 * q2) * sizeof(double));
    double *rec16 = (double *)malloc((size_t)(16 * q2) * sizeof(double));
    double *out16 = (double *)malloc((size_t)(16 * q2) * sizeof(double));
    split_blocks_f64(x, in16, n, 4);
    for (int i = 0; i < 16; i++) {
        wr1_cob_l_f64(in16 + i * q2, rec16 + i * q2, q, cutoff);
    }
    eval_slp_f64(rec16, out16, 16, 16, 30, 14, q2, WR1_L_COB_OPS, WR1_L_COB_OUTS);
    merge_blocks_f64(out16, out, n, 4);
    free(in16);
    free(rec16);
    free(out16);
}

static void wr1_cob_r_f64(const double *x, double *out, int n, int cutoff) {
    if (n <= cutoff || (n % 4) != 0) {
        memcpy(out, x, (size_t)(n * n) * sizeof(double));
        return;
    }
    int q = n / 4;
    int q2 = q * q;
    double *in16 = (double *)malloc((size_t)(16 * q2) * sizeof(double));
    double *rec16 = (double *)malloc((size_t)(16 * q2) * sizeof(double));
    double *out16 = (double *)malloc((size_t)(16 * q2) * sizeof(double));
    split_blocks_f64(x, in16, n, 4);
    for (int i = 0; i < 16; i++) {
        wr1_cob_r_f64(in16 + i * q2, rec16 + i * q2, q, cutoff);
    }
    eval_slp_f64(rec16, out16, 16, 16, 30, 14, q2, WR1_R_COB_OPS, WR1_R_COB_OUTS);
    merge_blocks_f64(out16, out, n, 4);
    free(in16);
    free(rec16);
    free(out16);
}

static void wr1_cob_p_f64(const double *x, double *out, int n, int cutoff) {
    if (n <= cutoff || (n % 4) != 0) {
        memcpy(out, x, (size_t)(n * n) * sizeof(double));
        return;
    }
    int q = n / 4;
    int q2 = q * q;
    double *in16 = (double *)malloc((size_t)(16 * q2) * sizeof(double));
    double *mid16 = (double *)malloc((size_t)(16 * q2) * sizeof(double));
    double *out16 = (double *)malloc((size_t)(16 * q2) * sizeof(double));
    split_blocks_f64(x, in16, n, 4);
    eval_slp_f64(in16, mid16, 16, 16, 26, 10, q2, WR1_P_COB_OPS, WR1_P_COB_OUTS);
    for (int i = 0; i < 16; i++) {
        wr1_cob_p_f64(mid16 + i * q2, out16 + i * q2, q, cutoff);
    }
    merge_blocks_f64(out16, out, n, 4);
    free(in16);
    free(mid16);
    free(out16);
}

static void mul_wr1_preencoded_f64(
    const double *a_enc,
    const double *b_enc,
    double *out,
    int n,
    int cutoff,
    double *bt_scratch
) {
    if (n <= cutoff || (n % 4) != 0) {
        leaf_mul_sq_f64(n, a_enc, b_enc, out, bt_scratch);
        return;
    }
    int q = n / 4;
    int q2 = q * q;
    double *a16 = (double *)malloc((size_t)(16 * q2) * sizeof(double));
    double *b16 = (double *)malloc((size_t)(16 * q2) * sizeof(double));
    double *la = (double *)malloc((size_t)(48 * q2) * sizeof(double));
    double *rb = (double *)malloc((size_t)(48 * q2) * sizeof(double));
    double *prods = (double *)malloc((size_t)(48 * q2) * sizeof(double));
    double *c16 = (double *)malloc((size_t)(16 * q2) * sizeof(double));
    split_blocks_f64(a_enc, a16, n, 4);
    split_blocks_f64(b_enc, b16, n, 4);
    eval_slp_f64(a16, la, 16, 48, 60, 44, q2, WR1_L_ALT_OPS, WR1_L_ALT_OUTS);
    eval_slp_f64(b16, rb, 16, 48, 60, 44, q2, WR1_R_ALT_OPS, WR1_R_ALT_OUTS);
    for (int i = 0; i < 48; i++) {
        mul_wr1_preencoded_f64(la + i * q2, rb + i * q2, prods + i * q2, q, cutoff, bt_scratch);
    }
    eval_slp_f64(prods, c16, 48, 16, 128, 80, q2, WR1_P_ALT_OPS, WR1_P_ALT_OUTS);
    merge_blocks_f64(c16, out, n, 4);
    free(a16);
    free(b16);
    free(la);
    free(rb);
    free(prods);
    free(c16);
}

static void mul_wr1_f64(const double *a, const double *b, double *c, int n, int cutoff, double *bt) {
    double *a_enc = (double *)malloc((size_t)(n * n) * sizeof(double));
    double *b_enc = (double *)malloc((size_t)(n * n) * sizeof(double));
    double *c_enc = (double *)malloc((size_t)(n * n) * sizeof(double));
    wr1_cob_l_f64(a, a_enc, n, cutoff);
    wr1_cob_r_f64(b, b_enc, n, cutoff);
    mul_wr1_preencoded_f64(a_enc, b_enc, c_enc, n, cutoff, bt);
    wr1_cob_p_f64(c_enc, c, n, cutoff);
    free(a_enc);
    free(b_enc);
    free(c_enc);
}

/* ---- Thm5 <3x3x3 : 23> recursive bilinear f64 multiplication ---- */

static void cob_a_f64(const double *x, double *out, int n, int cutoff) {
    if (n <= cutoff || (n % 3) != 0) {
        memcpy(out, x, (size_t)(n * n) * sizeof(double));
        return;
    }
    int q = n / 3;
    int q2 = q * q;
    double *in9 = (double *)malloc((size_t)(9 * q2) * sizeof(double));
    double *rec9 = (double *)malloc((size_t)(9 * q2) * sizeof(double));
    double *out9 = (double *)malloc((size_t)(9 * q2) * sizeof(double));
    split_blocks_f64(x, in9, n, 3);
    for (int i = 0; i < 9; i++) {
        cob_a_f64(in9 + i * q2, rec9 + i * q2, q, cutoff);
    }
    eval_slp_f64(rec9, out9, 9, 9, 10, 1, q2, M3_P_CONV_OPS, M3_P_CONV_OUTS);
    merge_blocks_f64(out9, out, n, 3);
    free(in9);
    free(rec9);
    free(out9);
}

static void cob_b_f64(const double *x, double *out, int n, int cutoff) {
    if (n <= cutoff || (n % 3) != 0) {
        memcpy(out, x, (size_t)(n * n) * sizeof(double));
        return;
    }
    int q = n / 3;
    int q2 = q * q;
    double *in9 = (double *)malloc((size_t)(9 * q2) * sizeof(double));
    double *rec9 = (double *)malloc((size_t)(9 * q2) * sizeof(double));
    double *out9 = (double *)malloc((size_t)(9 * q2) * sizeof(double));
    split_blocks_f64(x, in9, n, 3);
    for (int i = 0; i < 9; i++) {
        cob_b_f64(in9 + i * q2, rec9 + i * q2, q, cutoff);
    }
    eval_slp_f64(rec9, out9, 9, 9, 10, 1, q2, M3_Q_CONV_OPS, M3_Q_CONV_OUTS);
    merge_blocks_f64(out9, out, n, 3);
    free(in9);
    free(rec9);
    free(out9);
}

static void cob_c_f64(const double *x, double *out, int n, int cutoff) {
    if (n <= cutoff || (n % 3) != 0) {
        memcpy(out, x, (size_t)(n * n) * sizeof(double));
        return;
    }
    int q = n / 3;
    int q2 = q * q;
    double *in9 = (double *)malloc((size_t)(9 * q2) * sizeof(double));
    double *mid9 = (double *)malloc((size_t)(9 * q2) * sizeof(double));
    double *out9 = (double *)malloc((size_t)(9 * q2) * sizeof(double));
    split_blocks_f64(x, in9, n, 3);
    eval_slp_f64(in9, mid9, 9, 9, 10, 1, q2, M3_R_CONV_OPS, M3_R_CONV_OUTS);
    for (int i = 0; i < 9; i++) {
        cob_c_f64(mid9 + i * q2, out9 + i * q2, q, cutoff);
    }
    merge_blocks_f64(out9, out, n, 3);
    free(in9);
    free(mid9);
    free(out9);
}

static void res_3x3_23_f64(
    const double *a,
    const double *b,
    double *out,
    int n,
    int cutoff,
    double *bt_scratch
) {
    if (n <= cutoff || (n % 3) != 0) {
        leaf_mul_sq_f64(n, a, b, out, bt_scratch);
        return;
    }
    int q = n / 3;
    int q2 = q * q;
    double *a9 = (double *)malloc((size_t)(9 * q2) * sizeof(double));
    double *b9 = (double *)malloc((size_t)(9 * q2) * sizeof(double));
    double *ua = (double *)malloc((size_t)(23 * q2) * sizeof(double));
    double *vb = (double *)malloc((size_t)(23 * q2) * sizeof(double));
    double *prods = (double *)malloc((size_t)(23 * q2) * sizeof(double));
    double *c9 = (double *)malloc((size_t)(9 * q2) * sizeof(double));
    split_blocks_f64(a, a9, n, 3);
    split_blocks_f64(b, b9, n, 3);
    eval_slp_f64(a9, ua, 9, 23, 22, 13, q2, M3_U_INNER_OPS, M3_U_INNER_OUTS);
    eval_slp_f64(b9, vb, 9, 23, 22, 13, q2, M3_V_INNER_OPS, M3_V_INNER_OUTS);
    for (int i = 0; i < 23; i++) {
        res_3x3_23_f64(ua + i * q2, vb + i * q2, prods + i * q2, q, cutoff, bt_scratch);
    }
    eval_slp_f64(prods, c9, 23, 9, 49, 26, q2, M3_W_INNER_OPS, M3_W_INNER_OUTS);
    merge_blocks_f64(c9, out, n, 3);
    free(a9);
    free(b9);
    free(ua);
    free(vb);
    free(prods);
    free(c9);
}

static void mul_3x3_23_f64(const double *a, const double *b, double *c, int n, int cutoff, double *bt) {
    double *a_enc = (double *)malloc((size_t)(n * n) * sizeof(double));
    double *b_enc = (double *)malloc((size_t)(n * n) * sizeof(double));
    double *c_enc = (double *)malloc((size_t)(n * n) * sizeof(double));
    cob_a_f64(a, a_enc, n, cutoff);
    cob_b_f64(b, b_enc, n, cutoff);
    res_3x3_23_f64(a_enc, b_enc, c_enc, n, cutoff, bt);
    cob_c_f64(c_enc, c, n, cutoff);
    free(a_enc);
    free(b_enc);
    free(c_enc);
}

/* ---- Thm5 <3x3x3 : 23> recursive bilinear int64 multiplication ---- */

static void cob_a_i64(const int64_t *x, int64_t *out, int n, int cutoff) {
    if (n <= cutoff || (n % 3) != 0) {
        memcpy(out, x, (size_t)(n * n) * sizeof(int64_t));
        return;
    }
    int q = n / 3;
    int q2 = q * q;
    int64_t *in9 = (int64_t *)malloc((size_t)(9 * q2) * sizeof(int64_t));
    int64_t *rec9 = (int64_t *)malloc((size_t)(9 * q2) * sizeof(int64_t));
    int64_t *out9 = (int64_t *)malloc((size_t)(9 * q2) * sizeof(int64_t));
    split_blocks_i64(x, in9, n, 3);
    for (int i = 0; i < 9; i++) {
        cob_a_i64(in9 + i * q2, rec9 + i * q2, q, cutoff);
    }
    eval_slp_i64(rec9, out9, 9, 9, 10, 1, q2, M3_P_CONV_OPS, M3_P_CONV_OUTS);
    merge_blocks_i64(out9, out, n, 3);
    free(in9);
    free(rec9);
    free(out9);
}

static void cob_b_i64(const int64_t *x, int64_t *out, int n, int cutoff) {
    if (n <= cutoff || (n % 3) != 0) {
        memcpy(out, x, (size_t)(n * n) * sizeof(int64_t));
        return;
    }
    int q = n / 3;
    int q2 = q * q;
    int64_t *in9 = (int64_t *)malloc((size_t)(9 * q2) * sizeof(int64_t));
    int64_t *rec9 = (int64_t *)malloc((size_t)(9 * q2) * sizeof(int64_t));
    int64_t *out9 = (int64_t *)malloc((size_t)(9 * q2) * sizeof(int64_t));
    split_blocks_i64(x, in9, n, 3);
    for (int i = 0; i < 9; i++) {
        cob_b_i64(in9 + i * q2, rec9 + i * q2, q, cutoff);
    }
    eval_slp_i64(rec9, out9, 9, 9, 10, 1, q2, M3_Q_CONV_OPS, M3_Q_CONV_OUTS);
    merge_blocks_i64(out9, out, n, 3);
    free(in9);
    free(rec9);
    free(out9);
}

static void cob_c_i64(const int64_t *x, int64_t *out, int n, int cutoff) {
    if (n <= cutoff || (n % 3) != 0) {
        memcpy(out, x, (size_t)(n * n) * sizeof(int64_t));
        return;
    }
    int q = n / 3;
    int q2 = q * q;
    int64_t *in9 = (int64_t *)malloc((size_t)(9 * q2) * sizeof(int64_t));
    int64_t *mid9 = (int64_t *)malloc((size_t)(9 * q2) * sizeof(int64_t));
    int64_t *out9 = (int64_t *)malloc((size_t)(9 * q2) * sizeof(int64_t));
    split_blocks_i64(x, in9, n, 3);
    eval_slp_i64(in9, mid9, 9, 9, 10, 1, q2, M3_R_CONV_OPS, M3_R_CONV_OUTS);
    for (int i = 0; i < 9; i++) {
        cob_c_i64(mid9 + i * q2, out9 + i * q2, q, cutoff);
    }
    merge_blocks_i64(out9, out, n, 3);
    free(in9);
    free(mid9);
    free(out9);
}

static void res_3x3_23_i64(
    const int64_t *a,
    const int64_t *b,
    int64_t *out,
    int n,
    int cutoff,
    int64_t *bt_scratch
) {
    if (n <= cutoff || (n % 3) != 0) {
        leaf_mul_sq_i64(n, a, b, out, bt_scratch);
        return;
    }
    int q = n / 3;
    int q2 = q * q;
    int64_t *a9 = (int64_t *)malloc((size_t)(9 * q2) * sizeof(int64_t));
    int64_t *b9 = (int64_t *)malloc((size_t)(9 * q2) * sizeof(int64_t));
    int64_t *ua = (int64_t *)malloc((size_t)(23 * q2) * sizeof(int64_t));
    int64_t *vb = (int64_t *)malloc((size_t)(23 * q2) * sizeof(int64_t));
    int64_t *prods = (int64_t *)malloc((size_t)(23 * q2) * sizeof(int64_t));
    int64_t *c9 = (int64_t *)malloc((size_t)(9 * q2) * sizeof(int64_t));
    split_blocks_i64(a, a9, n, 3);
    split_blocks_i64(b, b9, n, 3);
    eval_slp_i64(a9, ua, 9, 23, 22, 13, q2, M3_U_INNER_OPS, M3_U_INNER_OUTS);
    eval_slp_i64(b9, vb, 9, 23, 22, 13, q2, M3_V_INNER_OPS, M3_V_INNER_OUTS);
    for (int i = 0; i < 23; i++) {
        res_3x3_23_i64(ua + i * q2, vb + i * q2, prods + i * q2, q, cutoff, bt_scratch);
    }
    eval_slp_i64(prods, c9, 23, 9, 49, 26, q2, M3_W_INNER_OPS, M3_W_INNER_OUTS);
    merge_blocks_i64(c9, out, n, 3);
    free(a9);
    free(b9);
    free(ua);
    free(vb);
    free(prods);
    free(c9);
}

static void mul_3x3_23_i64(
    const int64_t *a,
    const int64_t *b,
    int64_t *c,
    int n,
    int cutoff,
    int64_t *bt
) {
    int64_t *a_enc = (int64_t *)malloc((size_t)(n * n) * sizeof(int64_t));
    int64_t *b_enc = (int64_t *)malloc((size_t)(n * n) * sizeof(int64_t));
    int64_t *c_enc = (int64_t *)malloc((size_t)(n * n) * sizeof(int64_t));
    cob_a_i64(a, a_enc, n, cutoff);
    cob_b_i64(b, b_enc, n, cutoff);
    res_3x3_23_i64(a_enc, b_enc, c_enc, n, cutoff, bt);
    cob_c_i64(c_enc, c, n, cutoff);
    free(a_enc);
    free(b_enc);
    free(c_enc);
}

/* ---- Benchmark driver ---- */

int main(int argc, char **argv) {
    int scale = parse_scale_args(argc, argv);
    int wr1_batch = BATCH_WR1_PER_SCALE * scale;
    int m3_f64_batch = BATCH_M3_F64_PER_SCALE * scale;
    int m3_i64_batch = BATCH_M3_I64_PER_SCALE * scale;

    int n4_sq = N4 * N4;
    int n3_sq = N3 * N3;

    double *a4 = (double *)malloc((size_t)n4_sq * sizeof(double));
    double *b4 = (double *)malloc((size_t)n4_sq * sizeof(double));
    double *c4 = (double *)malloc((size_t)n4_sq * sizeof(double));
    double *ref4 = (double *)malloc((size_t)n4_sq * sizeof(double));
    double *bt4 = (double *)malloc((size_t)n4_sq * sizeof(double));

    double *a3f = (double *)malloc((size_t)n3_sq * sizeof(double));
    double *b3f = (double *)malloc((size_t)n3_sq * sizeof(double));
    double *c3f = (double *)malloc((size_t)n3_sq * sizeof(double));
    double *ref3f = (double *)malloc((size_t)n3_sq * sizeof(double));
    double *bt3f = (double *)malloc((size_t)n3_sq * sizeof(double));

    int64_t *a3i = (int64_t *)malloc((size_t)n3_sq * sizeof(int64_t));
    int64_t *b3i = (int64_t *)malloc((size_t)n3_sq * sizeof(int64_t));
    int64_t *c3i = (int64_t *)malloc((size_t)n3_sq * sizeof(int64_t));
    int64_t *ref3i = (int64_t *)malloc((size_t)n3_sq * sizeof(int64_t));
    int64_t *bt3i = (int64_t *)malloc((size_t)n3_sq * sizeof(int64_t));

    Hash64 h = {3421674724U, 2216829733U};
    double wr1_max_err = 0.0;
    double m3_f64_max_err = 0.0;
    int64_t m3_i64_max_err = 0;

    /* 1. Batched f64 WR1 <4x4x4 : 48> */
    for (int bi = 0; bi < wr1_batch; bi++) {
        int64_t s = lcg_next((135792468LL + (int64_t)bi * 104729LL) & (int64_t)LCG_MASK);
        for (int k = 0; k < n4_sq; k++) {
            s = lcg_next(s);
            a4[k] = (double)((s % 2001LL) - 1000LL) * 0.001;
        }
        for (int k = 0; k < n4_sq; k++) {
            s = lcg_next(s);
            b4[k] = (double)((s % 2001LL) - 1000LL) * 0.001;
        }
        mul_wr1_f64(a4, b4, c4, N4, CUTOFF_4X4, bt4);
        leaf_mul_sq_f64(N4, a4, b4, ref4, bt4);
        for (int k = 0; k < n4_sq; k++) {
            double err = fabs_d(c4[k] - ref4[k]);
            if (err > wr1_max_err) wr1_max_err = err;
            h = fnv64_i64(h, round_i64(c4[k] * 1.0e6));
        }
    }

    /* 2. Batched f64 Thm5 <3x3x3 : 23> */
    for (int bi = 0; bi < m3_f64_batch; bi++) {
        int64_t s = lcg_next((246813579LL + (int64_t)bi * 104729LL) & (int64_t)LCG_MASK);
        for (int k = 0; k < n3_sq; k++) {
            s = lcg_next(s);
            a3f[k] = (double)((s % 2001LL) - 1000LL) * 0.001;
        }
        for (int k = 0; k < n3_sq; k++) {
            s = lcg_next(s);
            b3f[k] = (double)((s % 2001LL) - 1000LL) * 0.001;
        }
        mul_3x3_23_f64(a3f, b3f, c3f, N3, CUTOFF_3X3, bt3f);
        leaf_mul_sq_f64(N3, a3f, b3f, ref3f, bt3f);
        for (int k = 0; k < n3_sq; k++) {
            double err = fabs_d(c3f[k] - ref3f[k]);
            if (err > m3_f64_max_err) m3_f64_max_err = err;
            h = fnv64_i64(h, round_i64(c3f[k] * 1.0e6));
        }
    }

    /* 3. Batched int64 Thm5 <3x3x3 : 23> */
    for (int bi = 0; bi < m3_i64_batch; bi++) {
        int64_t s = lcg_next((357924681LL + (int64_t)bi * 104729LL) & (int64_t)LCG_MASK);
        for (int k = 0; k < n3_sq; k++) {
            s = lcg_next(s);
            a3i[k] = (s % 31LL) - 15LL;
        }
        for (int k = 0; k < n3_sq; k++) {
            s = lcg_next(s);
            b3i[k] = (s % 31LL) - 15LL;
        }
        mul_3x3_23_i64(a3i, b3i, c3i, N3, CUTOFF_3X3, bt3i);
        leaf_mul_sq_i64(N3, a3i, b3i, ref3i, bt3i);
        for (int k = 0; k < n3_sq; k++) {
            int64_t err = iabs64(c3i[k] - ref3i[k]);
            if (err > m3_i64_max_err) m3_i64_max_err = err;
            h = fnv64_i64(h, c3i[k]);
        }
    }

    int64_t wr1_err_e15 = round_i64(wr1_max_err * 1.0e15);
    int64_t m3_f64_err_e15 = round_i64(m3_f64_max_err * 1.0e15);
    h = fnv64_i64(h, wr1_err_e15);
    h = fnv64_i64(h, m3_f64_err_e15);
    h = fnv64_i64(h, m3_i64_max_err);

    int ok = (wr1_max_err < ERR_TOL && m3_f64_max_err < ERR_TOL && m3_i64_max_err == 0) ? 1 : 0;

    printf("linalg_fast_matmul_4x4_48 scale=%d wr1_n=%d wr1_cut=%d wr1_batch=%d"
           " m3_n=%d m3_cut=%d m3_f64_batch=%d m3_i64_batch=%d\n",
           scale, N4, CUTOFF_4X4, wr1_batch, N3, CUTOFF_3X3, m3_f64_batch, m3_i64_batch);
    printf("result wr1_max_err_e15=%lld m3_f64_max_err_e15=%lld m3_i64_max_err=%lld"
           " ok=%d fnv64=%08x%08x\n",
           (long long)wr1_err_e15, (long long)m3_f64_err_e15, (long long)m3_i64_max_err,
           ok, h.hi, h.lo);

    free(a4); free(b4); free(c4); free(ref4); free(bt4);
    free(a3f); free(b3f); free(c3f); free(ref3f); free(bt3f);
    free(a3i); free(b3i); free(c3i); free(ref3i); free(bt3i);
    return ok ? 0 : 1;
}
