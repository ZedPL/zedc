/*
 * H.264/AVC 4x4 Integer DCT + Quantization + Zig-Zag + CABAC Residual Codec Benchmark
 *
 * Deterministic C99 reference implementation:
 * - Synthetic 4x4 macroblock residual generator (smooth, diagonal, texture, flat-skip)
 * - ITU-T H.264 Section 8.5.12 4x4 forward/inverse integer butterfly transforms
 * - ITU-T H.264 MF/V quantization & dequantization across varying slice QPs
 * - ITU-T H.264 Section 9.3.4 CABAC binary arithmetic encoder & decoder
 *   (official 64x4 rangeTabLPS, 64-entry transIdxLPS/MPS, 44 residual contexts,
 *    significance map, reverse-order U(14) + UEG0 bypass levels, sign bypass, terminate)
 * - Full round-trip decode verification + reconstruction SSE + 64-bit FNV-1a checksums
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define SLICE_DIM 16
#define BLOCKS_PER_SLICE (SLICE_DIM * SLICE_DIM)
#define NUM_CTX 44
#define MAX_STREAM_BYTES 65536

static const int ZIGZAG[16] = {
    0, 1, 4, 8, 5, 2, 3, 6, 9, 12, 13, 10, 7, 11, 14, 15
};

static const int POS_CLASS[16] = {
    0, 2, 0, 2, 2, 1, 2, 1, 0, 2, 0, 2, 2, 1, 2, 1
};

static const int QUANT_MF[18] = {
    13107, 5243, 8066,
    11916, 4660, 7490,
    10082, 4194, 6554,
     9362, 3647, 5825,
     8192, 3355, 5243,
     7282, 2893, 4559
};

static const int DEQUANT_V[18] = {
    10, 16, 13,
    11, 18, 14,
    13, 20, 16,
    14, 23, 18,
    16, 25, 20,
    18, 29, 23
};

static const int RANGE_TAB_LPS[256] = {
    128, 176, 208, 240, 128, 167, 197, 227, 128, 158, 187, 216, 123, 150, 178, 205,
    116, 142, 169, 195, 111, 135, 160, 185, 105, 128, 152, 175, 100, 122, 144, 166,
     95, 116, 137, 158,  90, 110, 130, 150,  85, 104, 123, 142,  81,  99, 117, 135,
     77,  94, 111, 128,  73,  89, 105, 122,  69,  85, 100, 116,  66,  80,  95, 110,
     62,  76,  90, 104,  59,  72,  86,  99,  56,  69,  81,  94,  53,  65,  77,  89,
     51,  62,  73,  85,  48,  59,  69,  80,  46,  56,  66,  76,  43,  53,  63,  72,
     41,  50,  59,  69,  39,  48,  56,  65,  37,  45,  54,  62,  35,  43,  51,  59,
     33,  41,  48,  56,  32,  39,  46,  53,  30,  37,  43,  50,  29,  35,  41,  48,
     27,  33,  39,  45,  26,  31,  37,  43,  24,  30,  35,  41,  23,  28,  33,  39,
     22,  27,  32,  37,  21,  26,  30,  35,  20,  24,  29,  33,  19,  23,  27,  31,
     18,  22,  26,  30,  17,  21,  25,  28,  16,  20,  23,  27,  15,  19,  22,  25,
     14,  18,  21,  24,  14,  17,  20,  23,  13,  16,  19,  22,  12,  15,  18,  21,
     12,  14,  17,  20,  11,  14,  16,  19,  11,  13,  15,  18,  10,  12,  15,  17,
     10,  12,  14,  16,   9,  11,  13,  15,   9,  11,  12,  14,   8,  10,  12,  14,
      8,   9,  11,  13,   7,   9,  11,  12,   7,   9,  10,  12,   7,   8,  10,  11,
      6,   8,   9,  11,   6,   7,   9,  10,   6,   7,   8,   9,   2,   2,   2,   2
};

static const int TRANS_IDX_LPS[64] = {
     0,  0,  1,  2,  2,  4,  4,  5,  6,  7,  8,  9,  9, 11, 11, 12,
    13, 13, 15, 15, 16, 16, 18, 18, 19, 19, 21, 21, 22, 22, 23, 24,
    24, 25, 26, 26, 27, 27, 28, 29, 29, 30, 30, 30, 31, 32, 32, 33,
    33, 33, 34, 34, 35, 35, 35, 36, 36, 36, 37, 37, 37, 38, 38, 63
};

static inline int clamp_i(int v, int lo, int hi) {
    if (v < lo) return lo;
    if (v > hi) return hi;
    return v;
}

static inline int ashr1(int x) {
    return (x >= 0) ? (x >> 1) : -((-x + 1) >> 1);
}

static inline int ashr4(int x) {
    return (x >= 0) ? (x >> 4) : -((-x + 15) >> 4);
}

static inline int ashr6(int x) {
    return (x >= 0) ? (x >> 6) : -((-x + 63) >> 6);
}

static inline int lcg_next(int s) {
    return (int)(((int64_t)s * 1103515245LL + 12345LL) % 2147483647LL);
}

static inline uint64_t fnv64_byte(uint64_t h, int b) {
    h ^= (uint64_t)(b & 0xff);
    h *= 1099511628211ULL;
    return h;
}

static inline uint64_t fnv64_i32(uint64_t h, int v) {
    uint32_t u = (uint32_t)v;
    h = fnv64_byte(h, (int)(u & 0xffu));
    h = fnv64_byte(h, (int)((u >> 8) & 0xffu));
    h = fnv64_byte(h, (int)((u >> 16) & 0xffu));
    h = fnv64_byte(h, (int)((u >> 24) & 0xffu));
    return h;
}

static void init_contexts(int *ctx, int qp) {
    for (int i = 0; i < NUM_CTX; ++i) {
        int m = (i < 4) ? (12 - i * 4)
              : (i < 19) ? (18 - (i - 4) * 2)
              : (i < 34) ? ((i - 19) * 3 - 12)
              : (i < 39) ? (-6 - (i - 34) * 3)
              : (10 - (i - 39) * 4);
        int n = (i < 4) ? (56 + i * 7)
              : (i < 19) ? (72 - (i - 4) * 3)
              : (i < 34) ? (44 + (i - 19) * 2)
              : (i < 39) ? (62 - (i - 34) * 4)
              : (58 + (i - 39) * 3);
        int pre = clamp_i(ashr4(m * qp) + n, 1, 126);
        int mps = (pre >= 64) ? 1 : 0;
        int st = (mps == 1) ? (pre - 64) : (63 - pre);
        ctx[i] = (st << 1) | mps;
    }
}

static void gen_block(int *orig, int slice_idx, int bx, int by) {
    int mode = (slice_idx * 7 + bx * 3 + by * 5) & 3;
    int seed = ((slice_idx + 1) * 196613 + by * 1543 + bx * 97) % 2147483647;
    if (seed <= 0) seed += 2147483646;
    int dc = ((seed % 181) - 90);
    if (mode == 3) {
        for (int i = 0; i < 16; ++i) {
            seed = lcg_next(seed);
            orig[i] = (seed % 7) - 3;
        }
        return;
    }
    int amp = (mode == 0) ? 24 : (mode == 1) ? 72 : 165;
    for (int r = 0; r < 4; ++r) {
        for (int c = 0; c < 4; ++c) {
            seed = lcg_next(seed);
            int noise = (seed % (amp * 2 + 1)) - amp;
            int grad = (mode == 0) ? ((r - 1) * 14 + (c - 1) * 10)
                     : (mode == 1) ? ((r - c) * 28)
                     : (((r & 1) == (c & 1)) ? 44 : -44);
            orig[r * 4 + c] = clamp_i(dc + grad + noise, -255, 255);
        }
    }
}

static void fdct4x4(const int *in, int *out) {
    int tmp[16];
    for (int r = 0; r < 4; ++r) {
        int b = r * 4;
        int x0 = in[b], x1 = in[b + 1], x2 = in[b + 2], x3 = in[b + 3];
        int s0 = x0 + x3, s1 = x1 + x2, d0 = x0 - x3, d1 = x1 - x2;
        tmp[b]     = s0 + s1;
        tmp[b + 1] = 2 * d0 + d1;
        tmp[b + 2] = s0 - s1;
        tmp[b + 3] = d0 - 2 * d1;
    }
    for (int c = 0; c < 4; ++c) {
        int y0 = tmp[c], y1 = tmp[4 + c], y2 = tmp[8 + c], y3 = tmp[12 + c];
        int s0 = y0 + y3, s1 = y1 + y2, d0 = y0 - y3, d1 = y1 - y2;
        out[c]      = s0 + s1;
        out[4 + c]  = 2 * d0 + d1;
        out[8 + c]  = s0 - s1;
        out[12 + c] = d0 - 2 * d1;
    }
}

static void quant4x4(const int *t, int *q, int qp, int is_intra) {
    int qp_div6 = qp / 6;
    int qp_mod6 = qp % 6;
    int qbits = 15 + qp_div6;
    int f = (1 << qbits) / (is_intra ? 3 : 6);
    for (int i = 0; i < 16; ++i) {
        int v = t[i];
        int av = (v < 0) ? -v : v;
        int mf = QUANT_MF[qp_mod6 * 3 + POS_CLASS[i]];
        int lev = (int)(((int64_t)av * mf + f) >> qbits);
        q[i] = (v < 0) ? -lev : lev;
    }
}

static void dequant4x4(const int *q, int *w, int qp) {
    int qp_div6 = qp / 6;
    int qp_mod6 = qp % 6;
    for (int i = 0; i < 16; ++i) {
        int v = DEQUANT_V[qp_mod6 * 3 + POS_CLASS[i]];
        w[i] = q[i] * v * (1 << qp_div6);
    }
}

static void idct4x4(const int *in, int *out) {
    int tmp[16];
    for (int r = 0; r < 4; ++r) {
        int b = r * 4;
        int a = in[b], bb = in[b + 1], c = in[b + 2], d = in[b + 3];
        int e0 = a + c, e1 = a - c;
        int e2 = ashr1(bb) - d, e3 = bb + ashr1(d);
        tmp[b]     = e0 + e3;
        tmp[b + 1] = e1 + e2;
        tmp[b + 2] = e1 - e2;
        tmp[b + 3] = e0 - e3;
    }
    for (int c = 0; c < 4; ++c) {
        int a = tmp[c], bb = tmp[4 + c], cc = tmp[8 + c], d = tmp[12 + c];
        int e0 = a + cc, e1 = a - cc;
        int e2 = ashr1(bb) - d, e3 = bb + ashr1(d);
        out[c]      = ashr6(e0 + e3 + 32);
        out[4 + c]  = ashr6(e1 + e2 + 32);
        out[8 + c]  = ashr6(e1 - e2 + 32);
        out[12 + c] = ashr6(e0 - e3 + 32);
    }
}

typedef struct {
    int low;
    int range;
    int bits_out;
    int first_bit;
    int cur_byte;
    int cur_bits;
    int buf_len;
    int reg_bins;
    int byp_bins;
    int ctx[NUM_CTX];
    int buf[MAX_STREAM_BYTES];
} CabacEnc;

static void enc_emit_raw(CabacEnc *e, int bit) {
    e->cur_byte = (e->cur_byte << 1) | (bit & 1);
    e->cur_bits += 1;
    if (e->cur_bits == 8) {
        e->buf[e->buf_len++] = e->cur_byte;
        e->cur_byte = 0;
        e->cur_bits = 0;
    }
}

static void enc_put_bit(CabacEnc *e, int bit) {
    if (e->first_bit) {
        e->first_bit = 0;
    } else {
        enc_emit_raw(e, bit);
    }
    while (e->bits_out > 0) {
        enc_emit_raw(e, 1 - bit);
        e->bits_out -= 1;
    }
}

static void enc_renorm(CabacEnc *e) {
    while (e->range < 256) {
        if (e->low < 256) {
            enc_put_bit(e, 0);
        } else if (e->low >= 512) {
            e->low -= 512;
            enc_put_bit(e, 1);
        } else {
            e->low -= 256;
            e->bits_out += 1;
        }
        e->low <<= 1;
        e->range <<= 1;
    }
}

static void enc_decision(CabacEnc *e, int ci, int bin) {
    int st_mps = e->ctx[ci];
    int st = st_mps >> 1;
    int mps = st_mps & 1;
    int q_range = (e->range >> 6) & 3;
    int r_lps = RANGE_TAB_LPS[st * 4 + q_range];
    e->range -= r_lps;
    if (bin != mps) {
        e->low += e->range;
        e->range = r_lps;
        if (st == 0) mps = 1 - mps;
        st = TRANS_IDX_LPS[st];
    } else {
        st = (st < 62) ? (st + 1) : st;
    }
    e->ctx[ci] = (st << 1) | mps;
    e->reg_bins += 1;
    enc_renorm(e);
}

static void enc_bypass(CabacEnc *e, int bin) {
    e->low <<= 1;
    if (bin) e->low += e->range;
    if (e->low >= 1024) {
        enc_put_bit(e, 1);
        e->low -= 1024;
    } else if (e->low < 512) {
        enc_put_bit(e, 0);
    } else {
        e->low -= 512;
        e->bits_out += 1;
    }
    e->byp_bins += 1;
}

static void enc_terminate(CabacEnc *e, int bin) {
    e->range -= 2;
    if (bin) {
        e->low += e->range;
        e->range = 2;
        enc_renorm(e);
        enc_put_bit(e, (e->low >> 9) & 1);
        enc_emit_raw(e, (e->low >> 8) & 1);
        enc_emit_raw(e, 1);
        while (e->cur_bits > 0) {
            enc_emit_raw(e, 0);
        }
    } else {
        enc_renorm(e);
    }
}

static void enc_block_4x4(CabacEnc *e, const int *zz, int ctx_cbf, int *nz_out) {
    int last_pos = -1;
    int nz = 0;
    for (int i = 0; i < 16; ++i) {
        if (zz[i] != 0) {
            last_pos = i;
            nz += 1;
        }
    }
    *nz_out = nz;
    if (last_pos < 0) {
        enc_decision(e, ctx_cbf, 0);
        return;
    }
    enc_decision(e, ctx_cbf, 1);
    for (int i = 0; i <= last_pos && i < 15; ++i) {
        int sig = (zz[i] != 0) ? 1 : 0;
        enc_decision(e, 4 + i, sig);
        if (sig) {
            enc_decision(e, 19 + i, (i == last_pos) ? 1 : 0);
        }
    }
    int num_eq1 = 0, num_gt1 = 0;
    for (int i = last_pos; i >= 0; --i) {
        int c = zz[i];
        if (c == 0) continue;
        int abs_m1 = ((c < 0) ? -c : c) - 1;
        int c1 = (num_gt1 > 0) ? 0 : ((1 + num_eq1 < 4) ? (1 + num_eq1) : 4);
        int c2 = (num_gt1 < 4) ? num_gt1 : 4;
        if (abs_m1 == 0) {
            enc_decision(e, 34 + c1, 0);
            num_eq1 += 1;
        } else {
            enc_decision(e, 34 + c1, 1);
            int pref = (abs_m1 < 14) ? abs_m1 : 14;
            for (int k = 1; k < pref; ++k) {
                enc_decision(e, 39 + c2, 1);
            }
            if (abs_m1 < 14) {
                enc_decision(e, 39 + c2, 0);
            } else {
                int val = abs_m1 - 14;
                int k = 0;
                while (val >= (1 << k)) {
                    enc_bypass(e, 1);
                    val -= (1 << k);
                    k += 1;
                }
                enc_bypass(e, 0);
                for (int b = k - 1; b >= 0; --b) {
                    enc_bypass(e, (val >> b) & 1);
                }
            }
            num_gt1 += 1;
        }
        enc_bypass(e, (c < 0) ? 1 : 0);
    }
}

typedef struct {
    int range;
    int offset;
    int byte_pos;
    int bit_pos;
    int buf_len;
    int ctx[NUM_CTX];
    const int *buf;
} CabacDec;

static int dec_read_bit(CabacDec *d) {
    if (d->byte_pos >= d->buf_len) return 0;
    int b = (d->buf[d->byte_pos] >> (7 - d->bit_pos)) & 1;
    d->bit_pos += 1;
    if (d->bit_pos == 8) {
        d->bit_pos = 0;
        d->byte_pos += 1;
    }
    return b;
}

static void dec_init(CabacDec *d, const int *buf, int buf_len, int qp) {
    d->range = 510;
    d->offset = 0;
    d->byte_pos = 0;
    d->bit_pos = 0;
    d->buf_len = buf_len;
    d->buf = buf;
    init_contexts(d->ctx, qp);
    for (int i = 0; i < 9; ++i) {
        d->offset = (d->offset << 1) | dec_read_bit(d);
    }
}

static int dec_decision(CabacDec *d, int ci) {
    int st_mps = d->ctx[ci];
    int st = st_mps >> 1;
    int mps = st_mps & 1;
    int q_range = (d->range >> 6) & 3;
    int r_lps = RANGE_TAB_LPS[st * 4 + q_range];
    d->range -= r_lps;
    int bin;
    if (d->offset >= d->range) {
        bin = 1 - mps;
        d->offset -= d->range;
        d->range = r_lps;
        if (st == 0) mps = 1 - mps;
        st = TRANS_IDX_LPS[st];
    } else {
        bin = mps;
        st = (st < 62) ? (st + 1) : st;
    }
    d->ctx[ci] = (st << 1) | mps;
    while (d->range < 256) {
        d->range <<= 1;
        d->offset = (d->offset << 1) | dec_read_bit(d);
    }
    return bin;
}

static int dec_bypass(CabacDec *d) {
    d->offset = (d->offset << 1) | dec_read_bit(d);
    if (d->offset >= d->range) {
        d->offset -= d->range;
        return 1;
    }
    return 0;
}

static int dec_terminate(CabacDec *d) {
    d->range -= 2;
    if (d->offset >= d->range) return 1;
    while (d->range < 256) {
        d->range <<= 1;
        d->offset = (d->offset << 1) | dec_read_bit(d);
    }
    return 0;
}

static int dec_block_4x4(CabacDec *d, int *zz, int ctx_cbf) {
    for (int i = 0; i < 16; ++i) zz[i] = 0;
    if (dec_decision(d, ctx_cbf) == 0) return 0;
    int sig_mask = 0;
    int last_pos = 15;
    for (int i = 0; i < 15; ++i) {
        int sig = dec_decision(d, 4 + i);
        if (sig) {
            sig_mask |= (1 << i);
            if (dec_decision(d, 19 + i)) {
                last_pos = i;
                break;
            }
        }
    }
    if (last_pos == 15) sig_mask |= (1 << 15);
    int num_eq1 = 0, num_gt1 = 0;
    for (int i = last_pos; i >= 0; --i) {
        if (((sig_mask >> i) & 1) == 0) continue;
        int c1 = (num_gt1 > 0) ? 0 : ((1 + num_eq1 < 4) ? (1 + num_eq1) : 4);
        int c2 = (num_gt1 < 4) ? num_gt1 : 4;
        int abs_m1 = 0;
        if (dec_decision(d, 34 + c1) == 0) {
            num_eq1 += 1;
        } else {
            abs_m1 = 1;
            while (abs_m1 < 14 && dec_decision(d, 39 + c2) == 1) {
                abs_m1 += 1;
            }
            if (abs_m1 == 14) {
                int k = 0;
                int extra = 0;
                while (dec_bypass(d) == 1) {
                    extra += (1 << k);
                    k += 1;
                }
                int rem = 0;
                for (int b = 0; b < k; ++b) {
                    rem = (rem << 1) | dec_bypass(d);
                }
                abs_m1 = 14 + extra + rem;
            }
            num_gt1 += 1;
        }
        int sign = dec_bypass(d);
        int lev = abs_m1 + 1;
        zz[i] = sign ? -lev : lev;
    }
    return 1;
}

static int parse_scale(int argc, char **argv) {
    if (argc <= 1 || argv[1][0] == '\0') return 1;
    int64_t acc = 0;
    for (const char *p = argv[1]; *p != '\0'; ++p) {
        int d = *p - '0';
        if (d < 0 || d > 9 || acc * 10 + d > 1000000) return 1;
        acc = acc * 10 + d;
    }
    return (acc > 0) ? (int)acc : 1;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    int total_slices = scale * 8;
    int total_blocks = total_slices * BLOCKS_PER_SLICE;

    int64_t coded_blocks = 0;
    int64_t nonzero_coeffs = 0;
    int64_t reg_bins = 0;
    int64_t byp_bins = 0;
    int64_t cabac_bytes = 0;
    int64_t coeff_mismatches = 0;
    int64_t term_ok = 0;
    int64_t total_sse = 0;
    uint64_t bit_fnv = 14695981039346656037ULL;
    uint64_t rec_fnv = 14695981039346656037ULL;

    static int slice_orig[BLOCKS_PER_SLICE * 16];
    static int slice_q[BLOCKS_PER_SLICE * 16];
    static int cbp_enc[BLOCKS_PER_SLICE];
    static int cbp_dec[BLOCKS_PER_SLICE];
    static CabacEnc enc;

    for (int s = 0; s < total_slices; ++s) {
        int qp = 16 + (s % 6) * 3 + ((s / 6) % 3) * 2;
        enc.low = 0;
        enc.range = 510;
        enc.bits_out = 0;
        enc.first_bit = 1;
        enc.cur_byte = 0;
        enc.cur_bits = 0;
        enc.buf_len = 0;
        enc.reg_bins = 0;
        enc.byp_bins = 0;
        init_contexts(enc.ctx, qp);

        for (int by = 0; by < SLICE_DIM; ++by) {
            for (int bx = 0; bx < SLICE_DIM; ++bx) {
                int bidx = by * SLICE_DIM + bx;
                int *orig = &slice_orig[bidx * 16];
                int *q = &slice_q[bidx * 16];
                int t[16], zz[16];
                gen_block(orig, s, bx, by);
                fdct4x4(orig, t);
                quant4x4(t, q, qp, (bidx & 1) == 0);
                for (int i = 0; i < 16; ++i) zz[i] = q[ZIGZAG[i]];
                int left_nz = (bx > 0) ? cbp_enc[bidx - 1] : 0;
                int top_nz = (by > 0) ? cbp_enc[bidx - SLICE_DIM] : 0;
                int nz = 0;
                enc_block_4x4(&enc, zz, left_nz + 2 * top_nz, &nz);
                cbp_enc[bidx] = (nz > 0) ? 1 : 0;
                coded_blocks += cbp_enc[bidx];
                nonzero_coeffs += nz;
            }
        }
        enc_terminate(&enc, 1);
        reg_bins += enc.reg_bins;
        byp_bins += enc.byp_bins;
        cabac_bytes += enc.buf_len;
        for (int i = 0; i < enc.buf_len; ++i) {
            bit_fnv = fnv64_byte(bit_fnv, enc.buf[i]);
        }

        CabacDec dec;
        dec_init(&dec, enc.buf, enc.buf_len, qp);
        for (int by = 0; by < SLICE_DIM; ++by) {
            for (int bx = 0; bx < SLICE_DIM; ++bx) {
                int bidx = by * SLICE_DIM + bx;
                int left_nz = (bx > 0) ? cbp_dec[bidx - 1] : 0;
                int top_nz = (by > 0) ? cbp_dec[bidx - SLICE_DIM] : 0;
                int zz_dec[16], q_dec[16], w_rec[16], rec[16];
                cbp_dec[bidx] = dec_block_4x4(&dec, zz_dec, left_nz + 2 * top_nz);
                for (int i = 0; i < 16; ++i) q_dec[ZIGZAG[i]] = zz_dec[i];
                const int *q_ref = &slice_q[bidx * 16];
                const int *orig = &slice_orig[bidx * 16];
                for (int i = 0; i < 16; ++i) {
                    if (q_dec[i] != q_ref[i]) coeff_mismatches += 1;
                }
                dequant4x4(q_dec, w_rec, qp);
                idct4x4(w_rec, rec);
                for (int i = 0; i < 16; ++i) {
                    int diff = orig[i] - rec[i];
                    total_sse += (int64_t)diff * (int64_t)diff;
                    rec_fnv = fnv64_i32(rec_fnv, rec[i] + 512);
                }
            }
        }
        term_ok += dec_terminate(&dec);
    }

    printf("h264_cabac_residual scale=%d slices=%d blocks=%d\n",
           scale, total_slices, total_blocks);
    printf("cabac coded_blocks=%lld nonzero=%lld reg_bins=%lld byp_bins=%lld bytes=%lld\n",
           (long long)coded_blocks, (long long)nonzero_coeffs,
           (long long)reg_bins, (long long)byp_bins, (long long)cabac_bytes);
    printf("verify mismatches=%lld term_ok=%lld sse=%lld bit_fnv64=%016llx rec_fnv64=%016llx\n",
           (long long)coeff_mismatches, (long long)term_ok, (long long)total_sse,
           (unsigned long long)bit_fnv, (unsigned long long)rec_fnv);

    return (coeff_mismatches == 0 && term_ok == total_slices) ? 0 : 1;
}
