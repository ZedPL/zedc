/* 5G NR Quasi-Cyclic LDPC Normalized Min-Sum Belief-Propagation Decoder (C99 Reference).
 *
 * 3GPP TS 38.212 BG2-structured QC-LDPC code (Kb=10, Mb=12, Nb=22, Z=32 -> N=704, K=320, M=384,
 * E=2336 edges): 296-bit payload + 5G NR CRC-24A (0x864CFB), O(N) dual-diagonal systematic
 * encoder, deterministic BPSK + CLT-AWGN channel LLR generator, row-layered Normalized Min-Sum
 * (alpha=0.75) belief-propagation iterative decoder with early-exit syndrome check, CRC-24A
 * verification, and deterministic FNV-1a 64-bit checksum.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    KB = 10,
    MB = 12,
    NB = 22,
    Z_LIFT = 32,
    K_BITS = KB * Z_LIFT,
    M_BITS = MB * Z_LIFT,
    N_BITS = NB * Z_LIFT,
    PAYLOAD_BITS = K_BITS - 24,
    BASE_EDGES = 73,
    TOTAL_EDGES = BASE_EDGES * Z_LIFT,
    MAX_ITER = 20,
    BASE_FRAMES = 64
};

static const uint32_t CRC24A_POLY = 0x864CFBu;
static const uint32_t CRC24A_MASK = 0xFFFFFFu;
static const double NMS_ALPHA = 0.75;
static const double CH_CAP = 24.0;
static const double POST_CAP = 64.0;
static const double INV_2P31 = 1.0 / 2147483648.0;
static const double SQRT_3_4 = 0.8660254037844386;

static const int BG_ROW_OFF[MB + 1] = {0, 8, 16, 25, 33, 38, 43, 48, 53, 58, 63, 68, 73};

static const int BG_COL[BASE_EDGES] = {
    0,  1,  2,  3,  6,  9,  10, 11,
    0,  2,  3,  4,  5,  7,  11, 12,
    1,  4,  5,  6,  7,  8,  10, 12, 13,
    0,  1,  3,  5,  8,  9,  10, 13,
    0,  1,  2,  10, 14,
    0,  3,  4,  11, 15,
    1,  5,  6,  12, 16,
    2,  4,  7,  13, 17,
    0,  6,  8,  9,  18,
    1,  3,  7,  10, 19,
    2,  5,  8,  11, 20,
    4,  6,  9,  12, 21
};

static const int BG_SHIFT[BASE_EDGES] = {
    9,  15, 22, 7,  19, 3,  0,  0,
    27, 5,  14, 21, 11, 29, 0,  0,
    6,  18, 25, 12, 4,  23, 1,  0, 0,
    13, 28, 17, 2,  10, 24, 0,  0,
    3,  11, 29, 17, 0,
    20, 8,  15, 26, 0,
    22, 19, 7,  14, 0,
    16, 9,  31, 5,  0,
    12, 25, 18, 7,  0,
    4,  27, 13, 21, 0,
    10, 30, 6,  19, 0,
    2,  28, 15, 9,  0
};

static const double SIGMA_TABLE[8] = {0.72, 0.80, 0.88, 0.94, 1.00, 1.06, 1.12, 0.84};

typedef struct {
    int chk_off[M_BITS + 1];
    int edge_var[TOTAL_EDGES];
} TannerGraph;

typedef struct {
    int iters;
    int unsat;
    int crc_ok;
    int raw_errs;
    int post_errs;
    int64_t llr_qsum;
} FrameRes;

static uint32_t xorshift32(uint32_t s) {
    s ^= s << 13;
    s ^= s >> 17;
    s ^= s << 5;
    return s;
}

static uint64_t fnv_mix_u32(uint64_t h, uint32_t v) {
    for (int k = 0; k < 4; ++k) {
        h ^= (uint64_t)((v >> (k * 8)) & 0xFFu);
        h *= 1099511628211ULL;
    }
    return h;
}

static double clamp_f64(double x, double lo, double hi) {
    if (x < lo) return lo;
    if (x > hi) return hi;
    return x;
}

static void build_tanner_graph(TannerGraph *g) {
    int e_idx = 0;
    for (int rb = 0; rb < MB; ++rb) {
        int b0 = BG_ROW_OFF[rb];
        int b1 = BG_ROW_OFF[rb + 1];
        for (int j = 0; j < Z_LIFT; ++j) {
            int c = rb * Z_LIFT + j;
            g->chk_off[c] = e_idx;
            for (int b = b0; b < b1; ++b) {
                int col = BG_COL[b];
                int sh = BG_SHIFT[b];
                g->edge_var[e_idx++] = col * Z_LIFT + ((j + sh) & (Z_LIFT - 1));
            }
        }
    }
    g->chk_off[M_BITS] = e_idx;
}

static uint32_t crc24a_bits(const int *bits, int len) {
    uint32_t crc = 0;
    for (int i = 0; i < len; ++i) {
        uint32_t top = ((crc >> 23) & 1u) ^ (uint32_t)(bits[i] & 1);
        crc = (crc << 1) & CRC24A_MASK;
        if (top != 0u) {
            crc ^= CRC24A_POLY;
        }
    }
    return crc;
}

static void encode_qc_ldpc(int *cw) {
    int lam[4][Z_LIFT];
    for (int rb = 0; rb < 4; ++rb) {
        int b0 = BG_ROW_OFF[rb];
        int b1 = BG_ROW_OFF[rb + 1];
        for (int j = 0; j < Z_LIFT; ++j) {
            int acc = 0;
            for (int b = b0; b < b1; ++b) {
                int col = BG_COL[b];
                if (col < KB) {
                    int sh = BG_SHIFT[b];
                    acc ^= cw[col * Z_LIFT + ((j + sh) & (Z_LIFT - 1))];
                }
            }
            lam[rb][j] = acc;
        }
    }
    for (int k = 0; k < Z_LIFT; ++k) {
        int j = (k + Z_LIFT - 1) & (Z_LIFT - 1);
        cw[10 * Z_LIFT + k] = lam[0][j] ^ lam[1][j] ^ lam[2][j] ^ lam[3][j];
    }
    for (int j = 0; j < Z_LIFT; ++j) {
        int p0 = cw[10 * Z_LIFT + j];
        int p1 = lam[0][j] ^ p0;
        int p2 = lam[1][j] ^ p1;
        int p3 = lam[3][j] ^ p0;
        cw[11 * Z_LIFT + j] = p1;
        cw[12 * Z_LIFT + j] = p2;
        cw[13 * Z_LIFT + j] = p3;
    }
    for (int rb = 4; rb < MB; ++rb) {
        int b0 = BG_ROW_OFF[rb];
        int b1 = BG_ROW_OFF[rb + 1];
        for (int j = 0; j < Z_LIFT; ++j) {
            int acc = 0;
            for (int b = b0; b < b1; ++b) {
                int col = BG_COL[b];
                if (col < KB + 4) {
                    int sh = BG_SHIFT[b];
                    acc ^= cw[col * Z_LIFT + ((j + sh) & (Z_LIFT - 1))];
                }
            }
            cw[(KB + rb) * Z_LIFT + j] = acc;
        }
    }
}

static int count_unsat_post(const TannerGraph *g, const double *post) {
    int unsat = 0;
    for (int c = 0; c < M_BITS; ++c) {
        int par = 0;
        for (int e = g->chk_off[c]; e < g->chk_off[c + 1]; ++e) {
            par ^= (post[g->edge_var[e]] < 0.0) ? 1 : 0;
        }
        if (par != 0) unsat++;
    }
    return unsat;
}

static void layered_nms_iter(const TannerGraph *g, double *post, double *c2v) {
    for (int c = 0; c < M_BITS; ++c) {
        int e0 = g->chk_off[c];
        int e1 = g->chk_off[c + 1];
        int sgn = 1;
        double min1 = 1.0e9;
        double min2 = 1.0e9;
        int min1_e = e0;
        for (int e = e0; e < e1; ++e) {
            double v2c = post[g->edge_var[e]] - c2v[e];
            int neg = (v2c < 0.0);
            double mag = neg ? -v2c : v2c;
            if (neg) sgn = -sgn;
            if (mag < min1) {
                min2 = min1;
                min1 = mag;
                min1_e = e;
            } else if (mag < min2) {
                min2 = mag;
            }
        }
        for (int e = e0; e < e1; ++e) {
            int v = g->edge_var[e];
            double v2c = post[v] - c2v[e];
            int out_sgn = (v2c < 0.0) ? -sgn : sgn;
            double out_mag = (e == min1_e) ? min2 : min1;
            double nc2v = (out_sgn < 0) ? (-NMS_ALPHA * out_mag) : (NMS_ALPHA * out_mag);
            c2v[e] = nc2v;
            post[v] = clamp_f64(v2c + nc2v, -POST_CAP, POST_CAP);
        }
    }
}

static FrameRes run_frame(const TannerGraph *g, int frame_idx, uint32_t *rng_io,
                          double *post, double *c2v, int *tx_cw, int *dec_cw, uint64_t *fnv_io) {
    uint32_t rng = *rng_io;
    for (int i = 0; i < PAYLOAD_BITS; ++i) {
        rng = xorshift32(rng);
        tx_cw[i] = (int)(rng & 1u);
    }
    uint32_t tx_crc = crc24a_bits(tx_cw, PAYLOAD_BITS);
    for (int k = 0; k < 24; ++k) {
        tx_cw[PAYLOAD_BITS + k] = (int)((tx_crc >> (23 - k)) & 1u);
    }
    encode_qc_ldpc(tx_cw);

    double sigma = SIGMA_TABLE[frame_idx & 7];
    double inv_var2 = 2.0 / (sigma * sigma);
    int raw_errs = 0;
    for (int v = 0; v < N_BITS; ++v) {
        rng = xorshift32(rng);
        double u0 = (double)rng * INV_2P31 - 1.0;
        rng = xorshift32(rng);
        double u1 = (double)rng * INV_2P31 - 1.0;
        rng = xorshift32(rng);
        double u2 = (double)rng * INV_2P31 - 1.0;
        rng = xorshift32(rng);
        double u3 = (double)rng * INV_2P31 - 1.0;
        double noise = (u0 + u1 + u2 + u3) * SQRT_3_4;
        double bpsk = (tx_cw[v] == 0) ? 1.0 : -1.0;
        double llr = clamp_f64(inv_var2 * (bpsk + sigma * noise), -CH_CAP, CH_CAP);
        post[v] = llr;
        int hard = (llr < 0.0) ? 1 : 0;
        if (hard != tx_cw[v]) raw_errs++;
    }
    for (int e = 0; e < TOTAL_EDGES; ++e) {
        c2v[e] = 0.0;
    }

    int iters = 0;
    int unsat = M_BITS;
    for (int it = 1; it <= MAX_ITER; ++it) {
        layered_nms_iter(g, post, c2v);
        iters = it;
        unsat = count_unsat_post(g, post);
        if (unsat == 0) break;
    }

    int post_errs = 0;
    int64_t llr_qsum = 0;
    for (int v = 0; v < N_BITS; ++v) {
        int b = (post[v] < 0.0) ? 1 : 0;
        dec_cw[v] = b;
        if (b != tx_cw[v]) post_errs++;
        llr_qsum += (int64_t)(post[v] * 100.0);
    }
    int crc_ok = (crc24a_bits(dec_cw, K_BITS) == 0u) ? 1 : 0;

    uint64_t fnv = *fnv_io;
    fnv = fnv_mix_u32(fnv, (uint32_t)frame_idx);
    fnv = fnv_mix_u32(fnv, (uint32_t)iters);
    fnv = fnv_mix_u32(fnv, (uint32_t)unsat);
    fnv = fnv_mix_u32(fnv, (uint32_t)crc_ok);
    fnv = fnv_mix_u32(fnv, (uint32_t)raw_errs);
    fnv = fnv_mix_u32(fnv, (uint32_t)post_errs);
    for (int w = 0; w < NB; ++w) {
        uint32_t word = 0u;
        for (int b = 0; b < 32; ++b) {
            if (dec_cw[w * 32 + b] != 0) word |= (1u << b);
        }
        fnv = fnv_mix_u32(fnv, word);
    }

    *rng_io = rng;
    *fnv_io = fnv;
    FrameRes res = {iters, unsat, crc_ok, raw_errs, post_errs, llr_qsum};
    return res;
}

static int parse_scale(int argc, char **argv) {
    if (argc <= 1 || argv[1][0] == '\0') return 1;
    int64_t acc = 0;
    for (const char *p = argv[1]; *p != '\0'; ++p) {
        int d = *p - '0';
        if (d < 0 || d > 9 || acc * 10 + d > 1000000) return 1;
        acc = acc * 10 + d;
    }
    return acc > 0 ? (int)acc : 1;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    int num_frames = BASE_FRAMES * scale;
    static TannerGraph graph;
    static double post[N_BITS];
    static double c2v[TOTAL_EDGES];
    static int tx_cw[N_BITS];
    static int dec_cw[N_BITS];

    build_tanner_graph(&graph);

    uint32_t rng = 0x13579BDFu;
    uint64_t fnv = 14695981039346656037ULL;
    int64_t converged = 0;
    int64_t crc_pass = 0;
    int64_t total_iters = 0;
    int64_t raw_bit_errs = 0;
    int64_t post_bit_errs = 0;
    int64_t unsat_sum = 0;
    int64_t llr_qsum = 0;

    for (int f = 0; f < num_frames; ++f) {
        FrameRes r = run_frame(&graph, f, &rng, post, c2v, tx_cw, dec_cw, &fnv);
        if (r.unsat == 0) converged++;
        crc_pass += r.crc_ok;
        total_iters += r.iters;
        raw_bit_errs += r.raw_errs;
        post_bit_errs += r.post_errs;
        unsat_sum += r.unsat;
        llr_qsum += r.llr_qsum;
    }

    printf("ldpc_5g_bp_decoder scale=%d frames=%d n=%d k=%d m=%d z=%d edges=%d\n",
           scale, num_frames, N_BITS, K_BITS, M_BITS, Z_LIFT, TOTAL_EDGES);
    printf("result converged=%" PRId64 " crc_pass=%" PRId64 " total_iters=%" PRId64
           " raw_bit_errs=%" PRId64 " post_bit_errs=%" PRId64 " unsat_sum=%" PRId64
           " llr_qsum=%" PRId64 " fnv64=%016" PRIx64 "\n",
           converged, crc_pass, total_iters, raw_bit_errs, post_bit_errs, unsat_sum,
           llr_qsum, fnv);
    return 0;
}
