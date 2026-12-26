/*
 * Deterministic Recursive Tiled 4x4-in-48 (AxionProofs WR1 / AlphaEvolve) Fast Block GEMM
 * Benchmark over N=64 and N=128 double-precision matrices (C99 Reference).
 *
 * Implements:
 *   1. Exact AxionProofs WR1 <4x4x4 : 48> bilinear scheme (168 pure-Z residual + 38 CoB ops)
 *      with L1-tiled SLP evaluation (tile=64 doubles) and cache-friendly 4x4 block packing.
 *   2. Cache-friendly tiled leaf GEMM (packed transposed B + 4x4 micro-panel accumulation) at
 *      recursive cutoffs: N=64 (cutoff=4, 2 levels: 64->16->4, 2304 leaves vs 4096 standard)
 *      and N=128 (cutoff=8, 2 levels: 128->32->8, 2304 leaves vs 4096 standard).
 *   3. Exact naive GEMM verification (max abs error bound + split-limb 64-bit FNV-1a checksum)
 *      with 100% byte-for-byte parity against Pure-Zed (`linalg_fast_matmul_4x4_48_tiled.zed`).
 *
 * Attribution: Exact rational certificates and SLP schedules from Kias Henry
 * (`AxionProofs/fast-matmul-4x4-48`, MIT License) as packaged in `zed/lib/tensor/fast_matmul*.zed`.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    N64 = 64,
    CUT64 = 4,
    N128 = 128,
    CUT128 = 8,
    BATCH_64_PER_SCALE = 12,
    BATCH_128_PER_SCALE = 8,
    SLP_TILE_LEN = 64,
    PACK_TILE = 4,
    LCG_MASK = 2147483647
};

static const int64_t SLP_OP_RADIX = 268435456LL;
static const int64_t SLP_OUT_RADIX = 512LL;
static const double ERR_TOL = 1.0e-9;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

typedef struct {
    double max_err;
    Hash64 fnv;
    int64_t fast_leaves;
    int64_t std_leaves;
} SuiteRes;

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

/* ---- Utility helpers ---- */

static inline int min_i(int a, int b) { return a < b ? a : b; }
static inline double fabs_d(double x) { return x < 0.0 ? (0.0 - x) : x; }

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

/* ---- L1-tiled WR1 SLP evaluator ---- */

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

static void eval_slp_tiled_f64(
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

/* ---- Cache-friendly 4x4 block packing & tiled leaf GEMM ---- */

static void pack_blocks_4x4_f64(const double *mat, double *out, int n) {
    int q = n / 4;
    int q2 = q * q;
    for (int bi = 0; bi < 4; bi++) {
        for (int r0 = 0; r0 < q; r0 += PACK_TILE) {
            int r_end = min_i(q, r0 + PACK_TILE);
            for (int bj = 0; bj < 4; bj++) {
                int blk_base = (bi * 4 + bj) * q2;
                for (int r = r0; r < r_end; r++) {
                    int src_row = (bi * q + r) * n + bj * q;
                    int dst_row = blk_base + r * q;
                    for (int c = 0; c < q; c++) {
                        out[dst_row + c] = mat[src_row + c];
                    }
                }
            }
        }
    }
}

static void unpack_blocks_4x4_f64(const double *blocks, double *out, int n) {
    int q = n / 4;
    int q2 = q * q;
    for (int bi = 0; bi < 4; bi++) {
        for (int r0 = 0; r0 < q; r0 += PACK_TILE) {
            int r_end = min_i(q, r0 + PACK_TILE);
            for (int bj = 0; bj < 4; bj++) {
                int blk_base = (bi * 4 + bj) * q2;
                for (int r = r0; r < r_end; r++) {
                    int dst_row = (bi * q + r) * n + bj * q;
                    int src_row = blk_base + r * q;
                    for (int c = 0; c < q; c++) {
                        out[dst_row + c] = blocks[src_row + c];
                    }
                }
            }
        }
    }
}

static void tiled_leaf_gemm_f64(int n, const double *a, const double *b, double *c, double *bp) {
    for (int j0 = 0; j0 < n; j0 += PACK_TILE) {
        int j_end = min_i(n, j0 + PACK_TILE);
        for (int j = j0; j < j_end; j++) {
            int bp_row = j * n;
            for (int k = 0; k < n; k++) {
                bp[bp_row + k] = b[k * n + j];
            }
        }
    }
    for (int i0 = 0; i0 < n; i0 += PACK_TILE) {
        int i_end = min_i(n, i0 + PACK_TILE);
        for (int j0 = 0; j0 < n; j0 += PACK_TILE) {
            int j_end = min_i(n, j0 + PACK_TILE);
            for (int i = i0; i < i_end; i++) {
                int a_row = i * n;
                int c_row = i * n;
                for (int j = j0; j < j_end; j++) {
                    int bp_row = j * n;
                    double acc = 0.0;
                    for (int k = 0; k < n; k++) {
                        acc = acc + a[a_row + k] * bp[bp_row + k];
                    }
                    c[c_row + j] = acc;
                }
            }
        }
    }
}

static void naive_gemm_f64(int n, const double *a, const double *b, double *c) {
    for (int i = 0; i < n; i++) {
        int a_row = i * n;
        int c_row = i * n;
        for (int j = 0; j < n; j++) {
            double acc = 0.0;
            for (int k = 0; k < n; k++) {
                acc = acc + a[a_row + k] * b[k * n + j];
            }
            c[c_row + j] = acc;
        }
    }
}

/* ---- WR1 <4x4x4 : 48> recursive tiled bilinear GEMM ---- */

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
    pack_blocks_4x4_f64(x, in16, n);
    for (int i = 0; i < 16; i++) {
        wr1_cob_l_f64(in16 + i * q2, rec16 + i * q2, q, cutoff);
    }
    eval_slp_tiled_f64(rec16, out16, 16, 16, 30, 14, q2, WR1_L_COB_OPS, WR1_L_COB_OUTS);
    unpack_blocks_4x4_f64(out16, out, n);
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
    pack_blocks_4x4_f64(x, in16, n);
    for (int i = 0; i < 16; i++) {
        wr1_cob_r_f64(in16 + i * q2, rec16 + i * q2, q, cutoff);
    }
    eval_slp_tiled_f64(rec16, out16, 16, 16, 30, 14, q2, WR1_R_COB_OPS, WR1_R_COB_OUTS);
    unpack_blocks_4x4_f64(out16, out, n);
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
    pack_blocks_4x4_f64(x, in16, n);
    eval_slp_tiled_f64(in16, mid16, 16, 16, 26, 10, q2, WR1_P_COB_OPS, WR1_P_COB_OUTS);
    for (int i = 0; i < 16; i++) {
        wr1_cob_p_f64(mid16 + i * q2, out16 + i * q2, q, cutoff);
    }
    unpack_blocks_4x4_f64(out16, out, n);
    free(in16);
    free(mid16);
    free(out16);
}

static int64_t mul_wr1_preencoded_f64(
    const double *a_enc,
    const double *b_enc,
    double *out,
    int n,
    int cutoff,
    double *bp_scratch
) {
    if (n <= cutoff || (n % 4) != 0) {
        tiled_leaf_gemm_f64(n, a_enc, b_enc, out, bp_scratch);
        return 1;
    }
    int q = n / 4;
    int q2 = q * q;
    double *a16 = (double *)malloc((size_t)(16 * q2) * sizeof(double));
    double *b16 = (double *)malloc((size_t)(16 * q2) * sizeof(double));
    double *la = (double *)malloc((size_t)(48 * q2) * sizeof(double));
    double *rb = (double *)malloc((size_t)(48 * q2) * sizeof(double));
    double *prods = (double *)malloc((size_t)(48 * q2) * sizeof(double));
    double *c16 = (double *)malloc((size_t)(16 * q2) * sizeof(double));
    pack_blocks_4x4_f64(a_enc, a16, n);
    pack_blocks_4x4_f64(b_enc, b16, n);
    eval_slp_tiled_f64(a16, la, 16, 48, 60, 44, q2, WR1_L_ALT_OPS, WR1_L_ALT_OUTS);
    eval_slp_tiled_f64(b16, rb, 16, 48, 60, 44, q2, WR1_R_ALT_OPS, WR1_R_ALT_OUTS);
    int64_t leaves = 0;
    for (int i = 0; i < 48; i++) {
        leaves += mul_wr1_preencoded_f64(
            la + i * q2, rb + i * q2, prods + i * q2, q, cutoff, bp_scratch
        );
    }
    eval_slp_tiled_f64(prods, c16, 48, 16, 128, 80, q2, WR1_P_ALT_OPS, WR1_P_ALT_OUTS);
    unpack_blocks_4x4_f64(c16, out, n);
    free(a16);
    free(b16);
    free(la);
    free(rb);
    free(prods);
    free(c16);
    return leaves;
}

static int64_t mul_wr1_tiled_f64(
    const double *a,
    const double *b,
    double *c,
    int n,
    int cutoff,
    double *bp
) {
    double *a_enc = (double *)malloc((size_t)(n * n) * sizeof(double));
    double *b_enc = (double *)malloc((size_t)(n * n) * sizeof(double));
    double *c_enc = (double *)malloc((size_t)(n * n) * sizeof(double));
    wr1_cob_l_f64(a, a_enc, n, cutoff);
    wr1_cob_r_f64(b, b_enc, n, cutoff);
    int64_t leaves = mul_wr1_preencoded_f64(a_enc, b_enc, c_enc, n, cutoff, bp);
    wr1_cob_p_f64(c_enc, c, n, cutoff);
    free(a_enc);
    free(b_enc);
    free(c_enc);
    return leaves;
}

static int64_t std64_leaf_count(int n, int cutoff) {
    int64_t cnt = 1;
    int cur = n;
    while (cur > cutoff && (cur % 4) == 0) {
        cnt *= 64;
        cur /= 4;
    }
    return cnt;
}

/* ---- Benchmark suite runner ---- */

static SuiteRes run_suite(int n, int cutoff, int batch, int64_t seed_base, SuiteRes prev) {
    int nn = n * n;
    double *a = (double *)malloc((size_t)nn * sizeof(double));
    double *b = (double *)malloc((size_t)nn * sizeof(double));
    double *c = (double *)malloc((size_t)nn * sizeof(double));
    double *ref = (double *)malloc((size_t)nn * sizeof(double));
    double *bp = (double *)malloc((size_t)nn * sizeof(double));
    double max_err = prev.max_err;
    Hash64 h = prev.fnv;
    int64_t fast_lv = prev.fast_leaves;
    int64_t std_lv = prev.std_leaves;
    int64_t std_per = std64_leaf_count(n, cutoff);

    for (int bi = 0; bi < batch; bi++) {
        int64_t s = lcg_next((seed_base + (int64_t)bi * 104729LL) & (int64_t)LCG_MASK);
        for (int k = 0; k < nn; k++) {
            s = lcg_next(s);
            a[k] = (double)((s % 31LL) - 15LL) * 0.0625;
        }
        for (int k = 0; k < nn; k++) {
            s = lcg_next(s);
            b[k] = (double)((s % 31LL) - 15LL) * 0.0625;
        }
        fast_lv += mul_wr1_tiled_f64(a, b, c, n, cutoff, bp);
        std_lv += std_per;
        naive_gemm_f64(n, a, b, ref);
        for (int k = 0; k < nn; k++) {
            double err = fabs_d(c[k] - ref[k]);
            if (err > max_err) max_err = err;
            h = fnv64_i64(h, round_i64(c[k] * 256.0));
        }
    }

    free(a);
    free(b);
    free(c);
    free(ref);
    free(bp);
    SuiteRes out = {max_err, h, fast_lv, std_lv};
    return out;
}

int main(int argc, char **argv) {
    int scale = parse_scale_args(argc, argv);
    int b64 = BATCH_64_PER_SCALE * scale;
    int b128 = BATCH_128_PER_SCALE * scale;

    SuiteRes init = {0.0, {3421674724U, 2216829733U}, 0, 0};
    SuiteRes r1 = run_suite(N64, CUT64, b64, 135792468LL, init);
    SuiteRes r2 = run_suite(N128, CUT128, b128, 246813579LL, r1);

    int64_t err_e15 = round_i64(r2.max_err * 1.0e15);
    Hash64 h = fnv64_i64(fnv64_i64(fnv64_i64(r2.fnv, err_e15), r2.fast_leaves), r2.std_leaves);
    int ok = (r2.max_err < ERR_TOL && r2.fast_leaves < r2.std_leaves) ? 1 : 0;

    printf("linalg_fast_matmul_4x4_48_tiled scale=%d n64=%d cut64=%d b64=%d n128=%d cut128=%d"
           " b128=%d leaves=%lld std_leaves=%lld max_err_e15=%lld ok=%d checksum=%08x%08x\n",
           scale, N64, CUT64, b64, N128, CUT128, b128, (long long)r2.fast_leaves,
           (long long)r2.std_leaves, (long long)err_e15, ok, h.hi, h.lo);
    return ok ? 0 : 1;
}
