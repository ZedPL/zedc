/*
 * Deterministic Recursive Tiled 4x4-in-48 (AxionProofs WR1) Fast Block GEMM Benchmark
 * over N=64 and N=128 Exact Integer (Z) & Prime Modular Ring (Z/pZ) Matrices (C99 Reference).
 *
 * Implements:
 *   1. Exact AxionProofs WR1 <4x4x4 : 48> bilinear scheme (168 pure-Z residual ops + 38 CoB ops)
 *      with L1-tiled SLP evaluation (tile=64 int64s) and cache-friendly 4x4 block packing.
 *   2. Exact Signed Integer Ring (Z, int64_t): pre-scales inputs by 2^depth (depth=2 -> factor 4)
 *      so every CoB halving is an exact integer division by 2, executes the pure-Z bilinear core
 *      and P_cob with zero divisions, and divides the final product by 2^(2*depth) = 16 with
 *      exact zero-remainder verification.
 *   3. Exact Prime Modular Ring (Z/pZ, p = 998244353): executes all WR1 CoB and residual ops
 *      directly in Z/pZ using branch-minimal modular add/sub and exact halving by 2^-1 mod p.
 *   4. Cache-friendly tiled leaf GEMM (packed transposed B + 4x4 micro-panel accumulation) at
 *      recursive cutoffs: N=64 (cutoff=4, 2 levels: 64->16->4, 2304 leaves vs 4096 standard)
 *      and N=128 (cutoff=8, 2 levels: 128->32->8, 2304 leaves vs 4096 standard).
 *   5. Side-by-side verification against naive O(n^3) GEMM in both Z and Z/pZ (exact 0 mismatches)
 *      with 100% bit-exact checksum parity against Pure-Zed (`linalg_matmul_4x4_48_tiled.zed`).
 *
 * Attribution: Exact rational certificate `cert_4x4_48_square16_168ops.json` and SLP schedules
 * by Kias Henry (`AxionProofs/fast-matmul-4x4-48`, MIT License) as packaged in
 * `zed/lib/tensor/fast_matmul_4x4_48_wr1*.zed`.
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
    BATCH_64_PER_SCALE = 4,
    BATCH_128_PER_SCALE = 2,
    SLP_TILE_LEN = 64,
    PACK_TILE = 4,
    LCG_MASK = 2147483647
};

static const int64_t RING_MOD = 998244353LL;
static const int64_t SLP_OP_RADIX = 268435456LL;
static const int64_t SLP_OUT_RADIX = 512LL;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

typedef struct {
    int64_t z_mismatches;
    int64_t ring_mismatches;
    int64_t rem_bad;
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
    281754434930448LL, 4591977992556306LL, 335013103014676LL, 4733816049109270LL,
    4681177466733336LL
};

static const int64_t WR1_P_COB_OUTS[4] = {
    1615074309LL, 1074270740LL, 1880894982LL, 138949141LL
};

/* ---- Deterministic PRNG & split-limb 64-bit FNV-1a ---- */

static inline int64_t lcg_next(int64_t s) {
    return ((s & LCG_MASK) * 1103515245LL + 12345LL) & LCG_MASK;
}

static Hash64 fnv64_init(void) {
    Hash64 h;
    h.hi = 3421674724U;
    h.lo = 2216829733U;
    return h;
}

static Hash64 fnv64_i64(Hash64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        uint64_t b = (uv >> (k * 8)) & 255ULL;
        uint64_t x = (uint64_t)h.lo ^ b;
        uint64_t p = x * 435ULL;
        uint64_t nhi = ((uint64_t)h.hi * 435ULL + (x & 16777215ULL) * 256ULL + (p >> 32)) & 0xffffffffULL;
        h.hi = (uint32_t)nhi;
        h.lo = (uint32_t)(p & 0xffffffffULL);
    }
    return h;
}

static int parse_scale_str(const char *s, int def_val) {
    if (!s || !s[0]) return def_val;
    int acc = 0;
    int saw_digit = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        char ch = s[i];
        if ((ch == 'x' || ch == 'X') && s[i + 1] == '\0' && saw_digit) {
            break;
        }
        if (ch < '0' || ch > '9' || acc > 100) return def_val;
        acc = acc * 10 + (ch - '0');
        saw_digit = 1;
    }
    if (saw_digit && acc >= 1 && acc <= 64) return acc;
    return def_val;
}

static int parse_scale_args(int argc, char **argv) {
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            return parse_scale_str(argv[i + 1], 1);
        }
    }
    if (argc > 1) return parse_scale_str(argv[1], 1);
    return 1;
}

/* ---- Exact modular ring helpers (Z / RING_MOD Z) ---- */

static inline int64_t mod_add(int64_t a, int64_t b) {
    int64_t s = a + b;
    return s >= RING_MOD ? s - RING_MOD : s;
}

static inline int64_t mod_sub(int64_t a, int64_t b) {
    int64_t d = a - b;
    return d < 0 ? d + RING_MOD : d;
}

static inline int64_t mod_neg(int64_t a) {
    return a == 0 ? 0 : RING_MOD - a;
}

static inline int64_t mod_half(int64_t a) {
    return (a & 1LL) == 0 ? (a >> 1) : ((a + RING_MOD) >> 1);
}

/* ---- Shared SLP word unpackers & 4x4 block packing ---- */

static inline int64_t unpack_op_word(const int64_t *packed_ops, int oi) {
    int64_t w = packed_ops[oi >> 1];
    return (oi & 1) == 0 ? (w % SLP_OP_RADIX) : (w / SLP_OP_RADIX);
}

static inline int64_t unpack_out_word(const int64_t *packed_outs, int oi) {
    int64_t w = packed_outs[oi >> 2];
    int lane = oi & 3;
    int64_t shifted = w;
    if (lane == 1) shifted = w / SLP_OUT_RADIX;
    else if (lane == 2) shifted = w / 262144LL;
    else if (lane == 3) shifted = w / 134217728LL;
    return shifted % SLP_OUT_RADIX;
}

static void split_blocks_i64(const int64_t *src, int n, int64_t *dst) {
    int q = n >> 2;
    int q2 = q * q;
    for (int br = 0; br < 4; br++) {
        for (int bc = 0; bc < 4; bc++) {
            int64_t *db = dst + (br * 4 + bc) * q2;
            const int64_t *sb = src + br * q * n + bc * q;
            for (int r = 0; r < q; r++) {
                memcpy(db + r * q, sb + r * n, (size_t)q * sizeof(int64_t));
            }
        }
    }
}

static void merge_blocks_i64(const int64_t *src, int n, int64_t *dst) {
    int q = n >> 2;
    int q2 = q * q;
    for (int br = 0; br < 4; br++) {
        for (int bc = 0; bc < 4; bc++) {
            const int64_t *sb = src + (br * 4 + bc) * q2;
            int64_t *db = dst + br * q * n + bc * q;
            for (int r = 0; r < q; r++) {
                memcpy(db + r * n, sb + r * q, (size_t)q * sizeof(int64_t));
            }
        }
    }
}

static int rec_depth(int n, int cutoff) {
    int d = 0;
    int cur = n;
    while (cur > cutoff && (cur & 3) == 0) {
        d++;
        cur >>= 2;
    }
    return d;
}

static int64_t std64_leaf_count(int n, int cutoff) {
    int64_t cnt = 1;
    int cur = n;
    while (cur > cutoff && (cur & 3) == 0) {
        cnt *= 64;
        cur >>= 2;
    }
    return cnt;
}

/* =========================================================================
 * Domain 1: Exact Signed Integer Ring (Z, int64_t)
 * ========================================================================= */

static void eval_slp_tiled_z(
    const int64_t *inp,
    int64_t *out,
    int n_in,
    int n_out,
    int n_nodes,
    int n_ops,
    int block_len,
    const int64_t *packed_ops,
    const int64_t *packed_outs,
    int64_t *rem_bad_out
) {
    int64_t nd[128 * SLP_TILE_LEN];
    int64_t rem_bad = 0;
    for (int base = 0; base < block_len; base += SLP_TILE_LEN) {
        int tlen = block_len - base;
        if (tlen > SLP_TILE_LEN) tlen = SLP_TILE_LEN;
        for (int ii = 0; ii < n_in; ii++) {
            memcpy(nd + ii * tlen, inp + ii * block_len + base, (size_t)tlen * sizeof(int64_t));
        }
        (void)n_nodes;
        for (int oi = 0; oi < n_ops; oi++) {
            int64_t ow = unpack_op_word(packed_ops, oi);
            int dst_i = (int)(ow & 255LL);
            int a_i = (int)((ow >> 8) & 255LL);
            int b_i = (int)((ow >> 16) & 255LL);
            int kind = (int)(ow >> 24);
            int64_t *d = nd + dst_i * tlen;
            const int64_t *a = nd + a_i * tlen;
            const int64_t *b = nd + b_i * tlen;
            if (kind == 0) {
                for (int k = 0; k < tlen; k++) d[k] = a[k] + b[k];
            } else if (kind == 1) {
                for (int k = 0; k < tlen; k++) d[k] = a[k] - b[k];
            } else if (kind == 2) {
                for (int k = 0; k < tlen; k++) {
                    if ((a[k] & 1LL) != 0) rem_bad++;
                    d[k] = a[k] / 2;
                }
            } else if (kind == 3) {
                for (int k = 0; k < tlen; k++) d[k] = b[k] - a[k];
            } else {
                for (int k = 0; k < tlen; k++) d[k] = -(a[k] + b[k]);
            }
        }
        for (int oi = 0; oi < n_out; oi++) {
            int64_t ow = unpack_out_word(packed_outs, oi);
            int node_i = (int)(ow & 255LL);
            int neg = (ow >= 256LL);
            const int64_t *src = nd + node_i * tlen;
            int64_t *dst = out + oi * block_len + base;
            if (neg) {
                for (int k = 0; k < tlen; k++) dst[k] = -src[k];
            } else {
                memcpy(dst, src, (size_t)tlen * sizeof(int64_t));
            }
        }
    }
    *rem_bad_out += rem_bad;
}

static void leaf_gemm_tiled_z(int n, const int64_t *a, const int64_t *b, int64_t *c, int64_t *bp) {
    for (int j = 0; j < n; j++) {
        for (int k = 0; k < n; k++) {
            bp[j * n + k] = b[k * n + j];
        }
    }
    for (int i = 0; i < n; i += PACK_TILE) {
        for (int j = 0; j < n; j += PACK_TILE) {
            for (int ii = 0; ii < PACK_TILE; ii++) {
                const int64_t *ar = a + (i + ii) * n;
                int64_t *cr = c + (i + ii) * n;
                const int64_t *b0 = bp + (j + 0) * n;
                const int64_t *b1 = bp + (j + 1) * n;
                const int64_t *b2 = bp + (j + 2) * n;
                const int64_t *b3 = bp + (j + 3) * n;
                int64_t s0 = 0, s1 = 0, s2 = 0, s3 = 0;
                for (int k = 0; k < n; k++) {
                    int64_t av = ar[k];
                    s0 += av * b0[k];
                    s1 += av * b1[k];
                    s2 += av * b2[k];
                    s3 += av * b3[k];
                }
                cr[j + 0] = s0;
                cr[j + 1] = s1;
                cr[j + 2] = s2;
                cr[j + 3] = s3;
            }
        }
    }
}

static void naive_gemm_z(int n, const int64_t *a, const int64_t *b, int64_t *c) {
    memset(c, 0, (size_t)(n * n) * sizeof(int64_t));
    for (int i = 0; i < n; i++) {
        const int64_t *ar = a + i * n;
        int64_t *cr = c + i * n;
        for (int k = 0; k < n; k++) {
            int64_t av = ar[k];
            const int64_t *br = b + k * n;
            for (int j = 0; j < n; j++) {
                cr[j] += av * br[j];
            }
        }
    }
}

static void wr1_cob_l_z(const int64_t *x, int64_t *out, int n, int cutoff, int64_t *rem_bad) {
    if (n <= cutoff || (n & 3) != 0) {
        memcpy(out, x, (size_t)(n * n) * sizeof(int64_t));
        return;
    }
    int q = n >> 2;
    int q2 = q * q;
    int64_t *in16 = (int64_t *)malloc((size_t)(16 * q2) * sizeof(int64_t));
    int64_t *rec16 = (int64_t *)malloc((size_t)(16 * q2) * sizeof(int64_t));
    int64_t *out16 = (int64_t *)malloc((size_t)(16 * q2) * sizeof(int64_t));
    split_blocks_i64(x, n, in16);
    for (int i = 0; i < 16; i++) {
        wr1_cob_l_z(in16 + i * q2, rec16 + i * q2, q, cutoff, rem_bad);
    }
    eval_slp_tiled_z(rec16, out16, 16, 16, 30, 14, q2, WR1_L_COB_OPS, WR1_L_COB_OUTS, rem_bad);
    merge_blocks_i64(out16, n, out);
    free(in16);
    free(rec16);
    free(out16);
}

static void wr1_cob_r_z(const int64_t *x, int64_t *out, int n, int cutoff, int64_t *rem_bad) {
    if (n <= cutoff || (n & 3) != 0) {
        memcpy(out, x, (size_t)(n * n) * sizeof(int64_t));
        return;
    }
    int q = n >> 2;
    int q2 = q * q;
    int64_t *in16 = (int64_t *)malloc((size_t)(16 * q2) * sizeof(int64_t));
    int64_t *rec16 = (int64_t *)malloc((size_t)(16 * q2) * sizeof(int64_t));
    int64_t *out16 = (int64_t *)malloc((size_t)(16 * q2) * sizeof(int64_t));
    split_blocks_i64(x, n, in16);
    for (int i = 0; i < 16; i++) {
        wr1_cob_r_z(in16 + i * q2, rec16 + i * q2, q, cutoff, rem_bad);
    }
    eval_slp_tiled_z(rec16, out16, 16, 16, 30, 14, q2, WR1_R_COB_OPS, WR1_R_COB_OUTS, rem_bad);
    merge_blocks_i64(out16, n, out);
    free(in16);
    free(rec16);
    free(out16);
}

static void wr1_cob_p_z(const int64_t *x, int64_t *out, int n, int cutoff, int64_t *rem_bad) {
    if (n <= cutoff || (n & 3) != 0) {
        memcpy(out, x, (size_t)(n * n) * sizeof(int64_t));
        return;
    }
    int q = n >> 2;
    int q2 = q * q;
    int64_t *in16 = (int64_t *)malloc((size_t)(16 * q2) * sizeof(int64_t));
    int64_t *mid16 = (int64_t *)malloc((size_t)(16 * q2) * sizeof(int64_t));
    int64_t *out16 = (int64_t *)malloc((size_t)(16 * q2) * sizeof(int64_t));
    split_blocks_i64(x, n, in16);
    eval_slp_tiled_z(in16, mid16, 16, 16, 26, 10, q2, WR1_P_COB_OPS, WR1_P_COB_OUTS, rem_bad);
    for (int i = 0; i < 16; i++) {
        wr1_cob_p_z(mid16 + i * q2, out16 + i * q2, q, cutoff, rem_bad);
    }
    merge_blocks_i64(out16, n, out);
    free(in16);
    free(mid16);
    free(out16);
}

static int64_t mul_wr1_preencoded_z(
    const int64_t *a,
    const int64_t *b,
    int64_t *c,
    int n,
    int cutoff,
    int64_t *bp,
    int64_t *rem_bad
) {
    if (n <= cutoff || (n & 3) != 0) {
        leaf_gemm_tiled_z(n, a, b, c, bp);
        return 1;
    }
    int q = n >> 2;
    int q2 = q * q;
    int64_t *a16 = (int64_t *)malloc((size_t)(16 * q2) * sizeof(int64_t));
    int64_t *b16 = (int64_t *)malloc((size_t)(16 * q2) * sizeof(int64_t));
    int64_t *u48 = (int64_t *)malloc((size_t)(48 * q2) * sizeof(int64_t));
    int64_t *v48 = (int64_t *)malloc((size_t)(48 * q2) * sizeof(int64_t));
    int64_t *p48 = (int64_t *)malloc((size_t)(48 * q2) * sizeof(int64_t));
    int64_t *c16 = (int64_t *)malloc((size_t)(16 * q2) * sizeof(int64_t));

    split_blocks_i64(a, n, a16);
    split_blocks_i64(b, n, b16);
    eval_slp_tiled_z(a16, u48, 16, 48, 60, 44, q2, WR1_L_ALT_OPS, WR1_L_ALT_OUTS, rem_bad);
    eval_slp_tiled_z(b16, v48, 16, 48, 60, 44, q2, WR1_R_ALT_OPS, WR1_R_ALT_OUTS, rem_bad);

    int64_t leaves = 0;
    for (int m = 0; m < 48; m++) {
        leaves += mul_wr1_preencoded_z(
            u48 + m * q2, v48 + m * q2, p48 + m * q2, q, cutoff, bp, rem_bad
        );
    }

    eval_slp_tiled_z(p48, c16, 48, 16, 128, 80, q2, WR1_P_ALT_OPS, WR1_P_ALT_OUTS, rem_bad);
    merge_blocks_i64(c16, n, c);

    free(a16);
    free(b16);
    free(u48);
    free(v48);
    free(p48);
    free(c16);
    return leaves;
}

static int64_t mul_wr1_tiled_z(
    const int64_t *a,
    const int64_t *b,
    int64_t *c,
    int n,
    int cutoff,
    int64_t *bp,
    int64_t *rem_bad
) {
    int nn = n * n;
    int depth = rec_depth(n, cutoff);
    int64_t scale_in = 1LL << depth;
    int64_t scale_out = scale_in * scale_in;
    int64_t *as = (int64_t *)malloc((size_t)nn * sizeof(int64_t));
    int64_t *bs = (int64_t *)malloc((size_t)nn * sizeof(int64_t));
    int64_t *a_enc = (int64_t *)malloc((size_t)nn * sizeof(int64_t));
    int64_t *b_enc = (int64_t *)malloc((size_t)nn * sizeof(int64_t));
    int64_t *c_enc = (int64_t *)malloc((size_t)nn * sizeof(int64_t));
    for (int k = 0; k < nn; k++) {
        as[k] = a[k] * scale_in;
        bs[k] = b[k] * scale_in;
    }
    wr1_cob_l_z(as, a_enc, n, cutoff, rem_bad);
    wr1_cob_r_z(bs, b_enc, n, cutoff, rem_bad);
    int64_t leaves = mul_wr1_preencoded_z(a_enc, b_enc, c_enc, n, cutoff, bp, rem_bad);
    wr1_cob_p_z(c_enc, c, n, cutoff, rem_bad);
    for (int k = 0; k < nn; k++) {
        if ((c[k] % scale_out) != 0) (*rem_bad)++;
        c[k] /= scale_out;
    }
    free(as);
    free(bs);
    free(a_enc);
    free(b_enc);
    free(c_enc);
    return leaves;
}

/* =========================================================================
 * Domain 2: Exact Prime Modular Ring (Z / pZ, p = 998244353)
 * ========================================================================= */

static void eval_slp_tiled_ring(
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
    int64_t nd[128 * SLP_TILE_LEN];
    for (int base = 0; base < block_len; base += SLP_TILE_LEN) {
        int tlen = block_len - base;
        if (tlen > SLP_TILE_LEN) tlen = SLP_TILE_LEN;
        for (int ii = 0; ii < n_in; ii++) {
            memcpy(nd + ii * tlen, inp + ii * block_len + base, (size_t)tlen * sizeof(int64_t));
        }
        (void)n_nodes;
        for (int oi = 0; oi < n_ops; oi++) {
            int64_t ow = unpack_op_word(packed_ops, oi);
            int dst_i = (int)(ow & 255LL);
            int a_i = (int)((ow >> 8) & 255LL);
            int b_i = (int)((ow >> 16) & 255LL);
            int kind = (int)(ow >> 24);
            int64_t *d = nd + dst_i * tlen;
            const int64_t *a = nd + a_i * tlen;
            const int64_t *b = nd + b_i * tlen;
            if (kind == 0) {
                for (int k = 0; k < tlen; k++) d[k] = mod_add(a[k], b[k]);
            } else if (kind == 1) {
                for (int k = 0; k < tlen; k++) d[k] = mod_sub(a[k], b[k]);
            } else if (kind == 2) {
                for (int k = 0; k < tlen; k++) d[k] = mod_half(a[k]);
            } else if (kind == 3) {
                for (int k = 0; k < tlen; k++) d[k] = mod_sub(b[k], a[k]);
            } else {
                for (int k = 0; k < tlen; k++) d[k] = mod_neg(mod_add(a[k], b[k]));
            }
        }
        for (int oi = 0; oi < n_out; oi++) {
            int64_t ow = unpack_out_word(packed_outs, oi);
            int node_i = (int)(ow & 255LL);
            int neg = (ow >= 256LL);
            const int64_t *src = nd + node_i * tlen;
            int64_t *dst = out + oi * block_len + base;
            if (neg) {
                for (int k = 0; k < tlen; k++) dst[k] = mod_neg(src[k]);
            } else {
                memcpy(dst, src, (size_t)tlen * sizeof(int64_t));
            }
        }
    }
}

static void leaf_gemm_tiled_ring(int n, const int64_t *a, const int64_t *b, int64_t *c, int64_t *bp) {
    for (int j = 0; j < n; j++) {
        for (int k = 0; k < n; k++) {
            bp[j * n + k] = b[k * n + j];
        }
    }
    for (int i = 0; i < n; i += PACK_TILE) {
        for (int j = 0; j < n; j += PACK_TILE) {
            for (int ii = 0; ii < PACK_TILE; ii++) {
                const int64_t *ar = a + (i + ii) * n;
                int64_t *cr = c + (i + ii) * n;
                const int64_t *b0 = bp + (j + 0) * n;
                const int64_t *b1 = bp + (j + 1) * n;
                const int64_t *b2 = bp + (j + 2) * n;
                const int64_t *b3 = bp + (j + 3) * n;
                int64_t s0 = 0, s1 = 0, s2 = 0, s3 = 0;
                for (int k = 0; k < n; k++) {
                    int64_t av = ar[k];
                    s0 = (s0 + av * b0[k]) % RING_MOD;
                    s1 = (s1 + av * b1[k]) % RING_MOD;
                    s2 = (s2 + av * b2[k]) % RING_MOD;
                    s3 = (s3 + av * b3[k]) % RING_MOD;
                }
                cr[j + 0] = s0;
                cr[j + 1] = s1;
                cr[j + 2] = s2;
                cr[j + 3] = s3;
            }
        }
    }
}

static void naive_gemm_ring(int n, const int64_t *a, const int64_t *b, int64_t *c) {
    memset(c, 0, (size_t)(n * n) * sizeof(int64_t));
    for (int i = 0; i < n; i++) {
        const int64_t *ar = a + i * n;
        int64_t *cr = c + i * n;
        for (int k = 0; k < n; k++) {
            int64_t av = ar[k];
            const int64_t *br = b + k * n;
            for (int j = 0; j < n; j++) {
                cr[j] = (cr[j] + av * br[j]) % RING_MOD;
            }
        }
    }
}

static void wr1_cob_l_ring(const int64_t *x, int64_t *out, int n, int cutoff) {
    if (n <= cutoff || (n & 3) != 0) {
        memcpy(out, x, (size_t)(n * n) * sizeof(int64_t));
        return;
    }
    int q = n >> 2;
    int q2 = q * q;
    int64_t *in16 = (int64_t *)malloc((size_t)(16 * q2) * sizeof(int64_t));
    int64_t *rec16 = (int64_t *)malloc((size_t)(16 * q2) * sizeof(int64_t));
    int64_t *out16 = (int64_t *)malloc((size_t)(16 * q2) * sizeof(int64_t));
    split_blocks_i64(x, n, in16);
    for (int i = 0; i < 16; i++) {
        wr1_cob_l_ring(in16 + i * q2, rec16 + i * q2, q, cutoff);
    }
    eval_slp_tiled_ring(rec16, out16, 16, 16, 30, 14, q2, WR1_L_COB_OPS, WR1_L_COB_OUTS);
    merge_blocks_i64(out16, n, out);
    free(in16);
    free(rec16);
    free(out16);
}

static void wr1_cob_r_ring(const int64_t *x, int64_t *out, int n, int cutoff) {
    if (n <= cutoff || (n & 3) != 0) {
        memcpy(out, x, (size_t)(n * n) * sizeof(int64_t));
        return;
    }
    int q = n >> 2;
    int q2 = q * q;
    int64_t *in16 = (int64_t *)malloc((size_t)(16 * q2) * sizeof(int64_t));
    int64_t *rec16 = (int64_t *)malloc((size_t)(16 * q2) * sizeof(int64_t));
    int64_t *out16 = (int64_t *)malloc((size_t)(16 * q2) * sizeof(int64_t));
    split_blocks_i64(x, n, in16);
    for (int i = 0; i < 16; i++) {
        wr1_cob_r_ring(in16 + i * q2, rec16 + i * q2, q, cutoff);
    }
    eval_slp_tiled_ring(rec16, out16, 16, 16, 30, 14, q2, WR1_R_COB_OPS, WR1_R_COB_OUTS);
    merge_blocks_i64(out16, n, out);
    free(in16);
    free(rec16);
    free(out16);
}

static void wr1_cob_p_ring(const int64_t *x, int64_t *out, int n, int cutoff) {
    if (n <= cutoff || (n & 3) != 0) {
        memcpy(out, x, (size_t)(n * n) * sizeof(int64_t));
        return;
    }
    int q = n >> 2;
    int q2 = q * q;
    int64_t *in16 = (int64_t *)malloc((size_t)(16 * q2) * sizeof(int64_t));
    int64_t *mid16 = (int64_t *)malloc((size_t)(16 * q2) * sizeof(int64_t));
    int64_t *out16 = (int64_t *)malloc((size_t)(16 * q2) * sizeof(int64_t));
    split_blocks_i64(x, n, in16);
    eval_slp_tiled_ring(in16, mid16, 16, 16, 26, 10, q2, WR1_P_COB_OPS, WR1_P_COB_OUTS);
    for (int i = 0; i < 16; i++) {
        wr1_cob_p_ring(mid16 + i * q2, out16 + i * q2, q, cutoff);
    }
    merge_blocks_i64(out16, n, out);
    free(in16);
    free(mid16);
    free(out16);
}

static int64_t mul_wr1_preencoded_ring(
    const int64_t *a,
    const int64_t *b,
    int64_t *c,
    int n,
    int cutoff,
    int64_t *bp
) {
    if (n <= cutoff || (n & 3) != 0) {
        leaf_gemm_tiled_ring(n, a, b, c, bp);
        return 1;
    }
    int q = n >> 2;
    int q2 = q * q;
    int64_t *a16 = (int64_t *)malloc((size_t)(16 * q2) * sizeof(int64_t));
    int64_t *b16 = (int64_t *)malloc((size_t)(16 * q2) * sizeof(int64_t));
    int64_t *u48 = (int64_t *)malloc((size_t)(48 * q2) * sizeof(int64_t));
    int64_t *v48 = (int64_t *)malloc((size_t)(48 * q2) * sizeof(int64_t));
    int64_t *p48 = (int64_t *)malloc((size_t)(48 * q2) * sizeof(int64_t));
    int64_t *c16 = (int64_t *)malloc((size_t)(16 * q2) * sizeof(int64_t));

    split_blocks_i64(a, n, a16);
    split_blocks_i64(b, n, b16);
    eval_slp_tiled_ring(a16, u48, 16, 48, 60, 44, q2, WR1_L_ALT_OPS, WR1_L_ALT_OUTS);
    eval_slp_tiled_ring(b16, v48, 16, 48, 60, 44, q2, WR1_R_ALT_OPS, WR1_R_ALT_OUTS);

    int64_t leaves = 0;
    for (int m = 0; m < 48; m++) {
        leaves += mul_wr1_preencoded_ring(
            u48 + m * q2, v48 + m * q2, p48 + m * q2, q, cutoff, bp
        );
    }

    eval_slp_tiled_ring(p48, c16, 48, 16, 128, 80, q2, WR1_P_ALT_OPS, WR1_P_ALT_OUTS);
    merge_blocks_i64(c16, n, c);

    free(a16);
    free(b16);
    free(u48);
    free(v48);
    free(p48);
    free(c16);
    return leaves;
}

static int64_t mul_wr1_tiled_ring(
    const int64_t *a,
    const int64_t *b,
    int64_t *c,
    int n,
    int cutoff,
    int64_t *bp
) {
    int nn = n * n;
    int64_t *a_enc = (int64_t *)malloc((size_t)nn * sizeof(int64_t));
    int64_t *b_enc = (int64_t *)malloc((size_t)nn * sizeof(int64_t));
    int64_t *c_enc = (int64_t *)malloc((size_t)nn * sizeof(int64_t));
    wr1_cob_l_ring(a, a_enc, n, cutoff);
    wr1_cob_r_ring(b, b_enc, n, cutoff);
    int64_t leaves = mul_wr1_preencoded_ring(a_enc, b_enc, c_enc, n, cutoff, bp);
    wr1_cob_p_ring(c_enc, c, n, cutoff);
    free(a_enc);
    free(b_enc);
    free(c_enc);
    return leaves;
}

/* ---- Benchmark suite runner ---- */

static int64_t gen_mat_z(int64_t *buf, int nn, int64_t seed) {
    int64_t s = seed;
    for (int k = 0; k < nn; k++) {
        s = lcg_next(s);
        buf[k] = (s % 31LL) - 15LL;
    }
    return s;
}

static int64_t gen_mat_ring(int64_t *buf, int nn, int64_t seed) {
    int64_t s = seed;
    for (int k = 0; k < nn; k++) {
        s = lcg_next(s);
        buf[k] = s % RING_MOD;
    }
    return s;
}

static SuiteRes run_suite(int n, int cutoff, int batch, int64_t seed_base, SuiteRes prev) {
    int nn = n * n;
    int64_t std_per = std64_leaf_count(n, cutoff);
    int64_t *a = (int64_t *)malloc((size_t)nn * sizeof(int64_t));
    int64_t *b = (int64_t *)malloc((size_t)nn * sizeof(int64_t));
    int64_t *c = (int64_t *)malloc((size_t)nn * sizeof(int64_t));
    int64_t *ref = (int64_t *)malloc((size_t)nn * sizeof(int64_t));
    int64_t *bp = (int64_t *)malloc((size_t)nn * sizeof(int64_t));

    SuiteRes res = prev;
    for (int bi = 0; bi < batch; bi++) {
        int64_t s0 = lcg_next((seed_base + (int64_t)bi * 104729LL) & LCG_MASK);
        int64_t s1 = gen_mat_z(a, nn, s0);
        int64_t s2 = gen_mat_z(b, nn, s1);
        res.fast_leaves += mul_wr1_tiled_z(a, b, c, n, cutoff, bp, &res.rem_bad);
        res.std_leaves += std_per;
        naive_gemm_z(n, a, b, ref);
        for (int k = 0; k < nn; k++) {
            if (c[k] != ref[k]) res.z_mismatches++;
            res.fnv = fnv64_i64(res.fnv, c[k]);
        }

        int64_t s3 = gen_mat_ring(a, nn, s2);
        (void)gen_mat_ring(b, nn, s3);
        res.fast_leaves += mul_wr1_tiled_ring(a, b, c, n, cutoff, bp);
        res.std_leaves += std_per;
        naive_gemm_ring(n, a, b, ref);
        for (int k = 0; k < nn; k++) {
            if (c[k] != ref[k]) res.ring_mismatches++;
            res.fnv = fnv64_i64(res.fnv, c[k]);
        }
    }

    free(a);
    free(b);
    free(c);
    free(ref);
    free(bp);
    return res;
}

int main(int argc, char **argv) {
    int scale = parse_scale_args(argc, argv);
    int b64 = BATCH_64_PER_SCALE * scale;
    int b128 = BATCH_128_PER_SCALE * scale;

    SuiteRes init;
    init.z_mismatches = 0;
    init.ring_mismatches = 0;
    init.rem_bad = 0;
    init.fnv = fnv64_init();
    init.fast_leaves = 0;
    init.std_leaves = 0;

    SuiteRes r1 = run_suite(N64, CUT64, b64, 135792468LL, init);
    SuiteRes r2 = run_suite(N128, CUT128, b128, 246813579LL, r1);

    Hash64 h = fnv64_i64(
        fnv64_i64(
            fnv64_i64(
                fnv64_i64(r2.fnv, r2.z_mismatches + r2.ring_mismatches + r2.rem_bad),
                r2.fast_leaves
            ),
            r2.std_leaves
        ),
        RING_MOD
    );
    int ok = (r2.z_mismatches == 0 && r2.ring_mismatches == 0 && r2.rem_bad == 0 &&
              r2.fast_leaves < r2.std_leaves) ? 1 : 0;

    printf(
        "linalg_matmul_4x4_48_tiled scale=%d n64=%d cut64=%d b64=%d n128=%d cut128=%d b128=%d"
        " mod=%lld leaves=%lld std_leaves=%lld z_mismatches=%lld ring_mismatches=%lld ok=%d"
        " checksum=%08x%08x\n",
        scale, N64, CUT64, b64, N128, CUT128, b128,
        (long long)RING_MOD, (long long)r2.fast_leaves, (long long)r2.std_leaves,
        (long long)r2.z_mismatches, (long long)r2.ring_mismatches, ok,
        h.hi, h.lo
    );
    return ok ? 0 : 1;
}
