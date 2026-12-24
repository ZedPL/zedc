/*
 * Deterministic Baseline JPEG Codec Benchmark (C99 Reference).
 *
 * Processes N * 4 synthetic 64x64 RGB image tiles (1x: 4 tiles = 256 MCUs = 768 8x8 blocks;
 * 8x: 32 tiles = 2048 MCUs = 6144 8x8 blocks) through ITU-R BT.601 RGB->YCbCr color transform,
 * exact fixed-constant orthonormal 8x8 separable f64 FDCT/IDCT (zero libm drift), standard
 * JPEG Annex K luminance/chrominance quantization, zigzag scan, RLE + canonical Huffman VLC
 * encode/decode round-trip, YCbCr->RGB reconstruction, exact integer SSE/MSE, and 64-bit
 * FNV-1a checksums.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static const double C1 = 0.49039264020161521529;
static const double C2 = 0.46193976625564336924;
static const double C3 = 0.41573480615127261784;
static const double C4 = 0.35355339059327378637;
static const double C5 = 0.27778511650980114434;
static const double C6 = 0.19134171618254491865;
static const double C7 = 0.09754516100806416568;

static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

static const uint64_t Q_LUMA_ROWS[8] = {
    34565628396471696ULL, 31228130113062412ULL, 31830631893960334ULL, 35257743881635982ULL,
    43803908787227410ULL, 52291970261701016ULL, 57389896237817905ULL, 56188510425050696ULL
};

static const uint64_t Q_CHROMA_ROWS[5] = {
    56170880281479441ULL, 56170880321358482ULL, 56170880391056664ULL,
    56170880391766319ULL, 56170880391770595ULL
};

static const uint64_t ZIGZAG_ROWS[8] = {
    5642764842827904ULL,  2832724795067409ULL,  19322278397774220ULL, 15855440600713755ULL,
    20457047729132835ULL, 28905241082841885ULL, 26068297118981562ULL, 35740428465561141ULL
};

static const int DC_LUMA_LENS[12] = {2, 3, 3, 3, 3, 3, 4, 5, 6, 7, 8, 9};
static const int DC_CHROMA_LENS[12] = {2, 2, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11};

typedef struct {
    int lens[256];
    int codes[256];
    int first_code[17];
    int first_idx[17];
    int cnt[17];
    int syms[256];
} HuffTab;

typedef struct {
    uint8_t *buf;
    size_t len;
    size_t cap;
    uint64_t acc;
    int nbits;
} BitWriter;

typedef struct {
    const uint8_t *buf;
    size_t len;
    size_t pos;
    uint64_t acc;
    int nbits;
} BitReader;

static inline uint64_t fnv64_byte(uint64_t h, uint32_t b) {
    return (h ^ (uint64_t)(b & 0xFFu)) * FNV64_PRIME;
}

static inline int64_t round_i64(double x) {
    double adj = (x >= 0.0) ? (x + 0.5) : (x - 0.5);
    return (int64_t)adj;
}

static inline int64_t clamp_i64(int64_t v, int64_t lo, int64_t hi) {
    if (v < lo) return lo;
    if (v > hi) return hi;
    return v;
}

static void unpack_7bit(const uint64_t rows[8], int out[64]) {
    for (int i = 0; i < 64; i++) {
        out[i] = (int)((rows[i / 8] >> ((i % 8) * 7)) & 127ULL);
    }
}

static void make_ac_lens(int is_chroma, int lens[256]) {
    for (int s = 0; s < 256; s++) {
        if (s == 0) {
            lens[s] = is_chroma ? 2 : 4;
        } else if (s == 240) {
            lens[s] = is_chroma ? 10 : 11;
        } else {
            int r = s >> 4;
            int c = s & 15;
            if (c == 0 || c > 10) {
                lens[s] = 0;
            } else {
                if (r == 0 && c == 1) lens[s] = 2;
                else if (r == 0 && c == 2) lens[s] = is_chroma ? 3 : 2;
                else if (r == 0 && c == 3) lens[s] = is_chroma ? 4 : 3;
                else if ((r == 0 && c == 4) || (r == 1 && c == 1)) lens[s] = 4;
                else if (r <= 2 && c <= 2) lens[s] = 5;
                else if (r <= 4 && c <= 3) lens[s] = 8;
                else if (r <= 7 && c <= 5) lens[s] = 11;
                else lens[s] = 15;
            }
        }
    }
}

static void build_huff(const int lens[256], HuffTab *t) {
    for (int i = 0; i < 256; i++) {
        t->lens[i] = lens[i];
        t->codes[i] = 0;
        t->syms[i] = 0;
    }
    for (int i = 0; i <= 16; i++) {
        t->cnt[i] = 0;
        t->first_code[i] = 0;
        t->first_idx[i] = 0;
    }
    for (int s = 0; s < 256; s++) {
        int l = lens[s];
        if (l > 0 && l <= 16) t->cnt[l]++;
    }
    int code = 0;
    int idx = 0;
    for (int l = 1; l <= 16; l++) {
        t->first_code[l] = code;
        t->first_idx[l] = idx;
        code = (code + t->cnt[l]) << 1;
        idx += t->cnt[l];
    }
    int next_code[17];
    int next_idx[17];
    for (int l = 0; l <= 16; l++) {
        next_code[l] = t->first_code[l];
        next_idx[l] = t->first_idx[l];
    }
    for (int s = 0; s < 256; s++) {
        int l = lens[s];
        if (l > 0 && l <= 16) {
            t->codes[s] = next_code[l]++;
            t->syms[next_idx[l]++] = s;
        }
    }
}

static inline void synth_rgb(int t, int py, int px, int *or_v, int *og_v, int *ob_v) {
    int mode = t & 3;
    int base_r = 48 + ((t * 53 + 17) & 127);
    int base_g = 48 + ((t * 37 + 71) & 127);
    int base_b = 48 + ((t * 29 + 113) & 127);
    int tex = 0;
    if (mode == 0) {
        tex = ((px * py) >> 5) - 32;
    } else if (mode == 1) {
        tex = (px + py < 64) ? -28 : 28;
    } else if (mode == 2) {
        tex = ((((px >> 2) ^ (py >> 2)) & 1) == 0) ? 20 : -20;
    } else {
        tex = (((t * 17 + py * 31 + px * 19 + 7) % 29) - 14) * 2;
    }
    int tex_g = (tex + 64) / 2 - 32;
    *or_v = (int)clamp_i64(base_r + (px - 32) * 2 + (py - 32) + tex, 0, 255);
    *og_v = (int)clamp_i64(base_g - (px - 32) + (py - 32) * 2 + tex_g, 0, 255);
    *ob_v = (int)clamp_i64(base_b + (px - 32) - (py - 32) * 2 - tex, 0, 255);
}

static void fill_mcu_ycbcr(int t, int mr, int mc, double wy[64], double wcb[64], double wcr[64]) {
    for (int r = 0; r < 8; r++) {
        int py = mr * 8 + r;
        for (int c = 0; c < 8; c++) {
            int px = mc * 8 + c;
            int rv, gv, bv;
            synth_rgb(t, py, px, &rv, &gv, &bv);
            double rf = (double)rv;
            double gf = (double)gv;
            double bf = (double)bv;
            int idx = r * 8 + c;
            wy[idx] = (0.299 * rf + 0.587 * gf + 0.114 * bf) - 128.0;
            wcb[idx] = (-0.168736 * rf - 0.331264 * gf) + 0.5 * bf;
            wcr[idx] = (0.5 * rf - 0.418688 * gf) - 0.081312 * bf;
        }
    }
}

static inline void dct1d_line(double *b, int base, int stride) {
    double x0 = b[base];
    double x1 = b[base + stride];
    double x2 = b[base + stride * 2];
    double x3 = b[base + stride * 3];
    double x4 = b[base + stride * 4];
    double x5 = b[base + stride * 5];
    double x6 = b[base + stride * 6];
    double x7 = b[base + stride * 7];
    double s0 = x0 + x7, d0 = x0 - x7;
    double s1 = x1 + x6, d1 = x1 - x6;
    double s2 = x2 + x5, d2 = x2 - x5;
    double s3 = x3 + x4, d3 = x3 - x4;
    double e0 = s0 + s3, e1 = s1 + s2;
    double e2 = s0 - s3, e3 = s1 - s2;
    b[base] = C4 * (e0 + e1);
    b[base + stride * 4] = C4 * (e0 - e1);
    b[base + stride * 2] = C2 * e2 + C6 * e3;
    b[base + stride * 6] = C6 * e2 - C2 * e3;
    b[base + stride] = C1 * d0 + C3 * d1 + C5 * d2 + C7 * d3;
    b[base + stride * 3] = C3 * d0 - C7 * d1 - C1 * d2 - C5 * d3;
    b[base + stride * 5] = C5 * d0 - C1 * d1 + C7 * d2 + C3 * d3;
    b[base + stride * 7] = C7 * d0 - C5 * d1 + C3 * d2 - C1 * d3;
}

static inline void idct1d_line(double *b, int base, int stride) {
    double x0 = b[base];
    double x1 = b[base + stride];
    double x2 = b[base + stride * 2];
    double x3 = b[base + stride * 3];
    double x4 = b[base + stride * 4];
    double x5 = b[base + stride * 5];
    double x6 = b[base + stride * 6];
    double x7 = b[base + stride * 7];
    double p0 = C4 * (x0 + x4);
    double p1 = C4 * (x0 - x4);
    double p2 = C2 * x2 + C6 * x6;
    double p3 = C6 * x2 - C2 * x6;
    double ev0 = p0 + p2, ev1 = p1 + p3, ev2 = p1 - p3, ev3 = p0 - p2;
    double od0 = C1 * x1 + C3 * x3 + C5 * x5 + C7 * x7;
    double od1 = C3 * x1 - C7 * x3 - C1 * x5 - C5 * x7;
    double od2 = C5 * x1 - C1 * x3 + C7 * x5 + C3 * x7;
    double od3 = C7 * x1 - C5 * x3 + C3 * x5 - C1 * x7;
    b[base] = ev0 + od0;
    b[base + stride] = ev1 + od1;
    b[base + stride * 2] = ev2 + od2;
    b[base + stride * 3] = ev3 + od3;
    b[base + stride * 4] = ev3 - od3;
    b[base + stride * 5] = ev2 - od2;
    b[base + stride * 6] = ev1 - od1;
    b[base + stride * 7] = ev0 - od0;
}

static void dct2d_8x8(double b[64]) {
    for (int r = 0; r < 8; r++) dct1d_line(b, r * 8, 1);
    for (int c = 0; c < 8; c++) dct1d_line(b, c, 8);
}

static void idct2d_8x8(double b[64]) {
    for (int r = 0; r < 8; r++) idct1d_line(b, r * 8, 1);
    for (int c = 0; c < 8; c++) idct1d_line(b, c, 8);
}

static void quantize_block(const double work[64], int qc[64], const int qtab[64]) {
    for (int i = 0; i < 64; i++) {
        qc[i] = (int)round_i64(work[i] / (double)qtab[i]);
    }
}

static void dequantize_block(double work[64], const int qc[64], const int qtab[64]) {
    for (int i = 0; i < 64; i++) {
        work[i] = (double)(qc[i] * qtab[i]);
    }
}

static inline int bit_cat(int v) {
    int a = (v < 0) ? -v : v;
    int c = 0;
    while (a > 0) {
        a >>= 1;
        c++;
    }
    return c;
}

static void bw_push_byte(BitWriter *bw, uint8_t b) {
    if (bw->len == bw->cap) {
        size_t ncap = bw->cap ? bw->cap * 2u : 256u;
        uint8_t *nb = (uint8_t *)realloc(bw->buf, ncap);
        if (!nb) abort();
        bw->buf = nb;
        bw->cap = ncap;
    }
    bw->buf[bw->len++] = b;
}

static void bw_put_bits(BitWriter *bw, int bits, int n) {
    if (n <= 0) return;
    uint64_t mask = (1ULL << n) - 1ULL;
    bw->acc = (bw->acc << n) | ((uint64_t)bits & mask);
    bw->nbits += n;
    while (bw->nbits >= 8) {
        bw->nbits -= 8;
        uint8_t byte = (uint8_t)((bw->acc >> bw->nbits) & 0xFFu);
        bw_push_byte(bw, byte);
        bw->acc &= (1ULL << bw->nbits) - 1ULL;
    }
}

static void bw_flush(BitWriter *bw) {
    if (bw->nbits > 0) {
        int pad = 8 - bw->nbits;
        uint8_t byte = (uint8_t)((bw->acc << pad) | ((1ULL << pad) - 1ULL));
        bw_push_byte(bw, byte);
        bw->acc = 0;
        bw->nbits = 0;
    }
}

static int br_get_bits(BitReader *br, int n) {
    if (n <= 0) return 0;
    while (br->nbits < n) {
        uint8_t b = (br->pos < br->len) ? br->buf[br->pos++] : 0u;
        br->acc = (br->acc << 8) | (uint64_t)b;
        br->nbits += 8;
    }
    br->nbits -= n;
    int val = (int)((br->acc >> br->nbits) & ((1ULL << n) - 1ULL));
    br->acc &= (1ULL << br->nbits) - 1ULL;
    return val;
}

static int huff_decode_sym(BitReader *br, const HuffTab *tab) {
    int code = 0;
    for (int l = 1; l <= 16; l++) {
        int bit = br_get_bits(br, 1);
        code = (code << 1) | bit;
        int fc = tab->first_code[l];
        int c = tab->cnt[l];
        if (c > 0 && code >= fc && code < fc + c) {
            return tab->syms[tab->first_idx[l] + (code - fc)];
        }
    }
    return 0;
}

static int huff_encode_block(const int qc[64], const int zz[64], const HuffTab *dc_tab,
                             const HuffTab *ac_tab, int prev_dc, BitWriter *bw, int64_t *nz_ac) {
    int dc = qc[0];
    int diff = dc - prev_dc;
    int ssss = bit_cat(diff);
    bw_put_bits(bw, dc_tab->codes[ssss], dc_tab->lens[ssss]);
    if (ssss > 0) {
        int amp = (diff >= 0) ? diff : (diff + (1 << ssss) - 1);
        bw_put_bits(bw, amp, ssss);
    }
    int zr = 0;
    for (int k = 1; k < 64; k++) {
        int val = qc[zz[k]];
        if (val == 0) {
            zr++;
        } else {
            while (zr >= 16) {
                bw_put_bits(bw, ac_tab->codes[0xF0], ac_tab->lens[0xF0]);
                zr -= 16;
            }
            int cat = bit_cat(val);
            int rs = (zr << 4) | cat;
            bw_put_bits(bw, ac_tab->codes[rs], ac_tab->lens[rs]);
            int amp = (val >= 0) ? val : (val + (1 << cat) - 1);
            bw_put_bits(bw, amp, cat);
            (*nz_ac)++;
            zr = 0;
        }
    }
    if (zr > 0) {
        bw_put_bits(bw, ac_tab->codes[0x00], ac_tab->lens[0x00]);
    }
    return dc;
}

static int huff_decode_block(int qc[64], const int zz[64], const HuffTab *dc_tab,
                             const HuffTab *ac_tab, int prev_dc, BitReader *br) {
    for (int i = 0; i < 64; i++) qc[i] = 0;
    int ssss = huff_decode_sym(br, dc_tab);
    int diff = 0;
    if (ssss > 0) {
        int raw = br_get_bits(br, ssss);
        int half = 1 << (ssss - 1);
        diff = (raw < half) ? (raw - (1 << ssss) + 1) : raw;
    }
    int dc = prev_dc + diff;
    qc[0] = dc;
    int k = 1;
    while (k < 64) {
        int rs = huff_decode_sym(br, ac_tab);
        if (rs == 0x00) {
            break;
        }
        if (rs == 0xF0) {
            k += 16;
        } else {
            int run = rs >> 4;
            int cat = rs & 15;
            k += run;
            if (k < 64) {
                int raw = br_get_bits(br, cat);
                int half = 1 << (cat - 1);
                int val = (raw < half) ? (raw - (1 << cat) + 1) : raw;
                qc[zz[k]] = val;
            }
            k++;
        }
    }
    return dc;
}

static uint64_t hash_qcoef(const int qc[64], uint64_t h) {
    for (int i = 0; i < 64; i++) {
        uint32_t u = (uint32_t)qc[i];
        h = fnv64_byte(h, u & 0xFFu);
        h = fnv64_byte(h, (u >> 8) & 0xFFu);
    }
    return h;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        char c = s[i];
        if (c < '0' || c > '9') return def_val;
        acc = acc * 10 + (int64_t)(c - '0');
        if (acc > 1000000) return def_val;
    }
    return acc > 0 ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int num_tiles = scale * 4;
    int q_luma[64], q_chroma[64], zz[64];
    unpack_7bit(Q_LUMA_ROWS, q_luma);
    for (int i = 0; i < 64; i++) {
        int r = (i / 8 < 4) ? (i / 8) : 4;
        q_chroma[i] = (int)((Q_CHROMA_ROWS[r] >> ((i % 8) * 7)) & 127ULL);
    }
    unpack_7bit(ZIGZAG_ROWS, zz);

    int dc_l_lens[256] = {0}, dc_c_lens[256] = {0};
    for (int i = 0; i < 12; i++) {
        dc_l_lens[i] = DC_LUMA_LENS[i];
        dc_c_lens[i] = DC_CHROMA_LENS[i];
    }
    int ac_l_lens[256], ac_c_lens[256];
    make_ac_lens(0, ac_l_lens);
    make_ac_lens(1, ac_c_lens);

    HuffTab dc_luma, dc_chroma, ac_luma, ac_chroma;
    build_huff(dc_l_lens, &dc_luma);
    build_huff(dc_c_lens, &dc_chroma);
    build_huff(ac_l_lens, &ac_luma);
    build_huff(ac_c_lens, &ac_chroma);

    int64_t total_bytes = 0;
    int64_t nz_ac = 0;
    int64_t sse = 0;
    uint64_t bs_hash = FNV64_OFFSET;
    uint64_t eq_hash = FNV64_OFFSET;
    uint64_t dq_hash = FNV64_OFFSET;
    uint64_t pix_hash = FNV64_OFFSET;

    BitWriter bw = {NULL, 0, 0, 0, 0};
    double wy[64], wcb[64], wcr[64];
    int qc[64];

    for (int t = 0; t < num_tiles; t++) {
        bw.len = 0;
        bw.acc = 0;
        bw.nbits = 0;
        int dc_y = 0, dc_cb = 0, dc_cr = 0;
        for (int mr = 0; mr < 8; mr++) {
            for (int mc = 0; mc < 8; mc++) {
                fill_mcu_ycbcr(t, mr, mc, wy, wcb, wcr);
                dct2d_8x8(wy);
                quantize_block(wy, qc, q_luma);
                eq_hash = hash_qcoef(qc, eq_hash);
                dc_y = huff_encode_block(qc, zz, &dc_luma, &ac_luma, dc_y, &bw, &nz_ac);

                dct2d_8x8(wcb);
                quantize_block(wcb, qc, q_chroma);
                eq_hash = hash_qcoef(qc, eq_hash);
                dc_cb = huff_encode_block(qc, zz, &dc_chroma, &ac_chroma, dc_cb, &bw, &nz_ac);

                dct2d_8x8(wcr);
                quantize_block(wcr, qc, q_chroma);
                eq_hash = hash_qcoef(qc, eq_hash);
                dc_cr = huff_encode_block(qc, zz, &dc_chroma, &ac_chroma, dc_cr, &bw, &nz_ac);
            }
        }
        bw_flush(&bw);
        total_bytes += (int64_t)bw.len;
        for (size_t i = 0; i < bw.len; i++) {
            bs_hash = fnv64_byte(bs_hash, bw.buf[i]);
        }

        BitReader br = {bw.buf, bw.len, 0, 0, 0};
        int rdc_y = 0, rdc_cb = 0, rdc_cr = 0;
        for (int mr = 0; mr < 8; mr++) {
            for (int mc = 0; mc < 8; mc++) {
                rdc_y = huff_decode_block(qc, zz, &dc_luma, &ac_luma, rdc_y, &br);
                dq_hash = hash_qcoef(qc, dq_hash);
                dequantize_block(wy, qc, q_luma);
                idct2d_8x8(wy);

                rdc_cb = huff_decode_block(qc, zz, &dc_chroma, &ac_chroma, rdc_cb, &br);
                dq_hash = hash_qcoef(qc, dq_hash);
                dequantize_block(wcb, qc, q_chroma);
                idct2d_8x8(wcb);

                rdc_cr = huff_decode_block(qc, zz, &dc_chroma, &ac_chroma, rdc_cr, &br);
                dq_hash = hash_qcoef(qc, dq_hash);
                dequantize_block(wcr, qc, q_chroma);
                idct2d_8x8(wcr);

                for (int r = 0; r < 8; r++) {
                    int py = mr * 8 + r;
                    for (int c = 0; c < 8; c++) {
                        int px = mc * 8 + c;
                        int idx = r * 8 + c;
                        double yv = wy[idx] + 128.0;
                        double cbv = wcb[idx];
                        double crv = wcr[idx];
                        int rr = (int)clamp_i64(round_i64(yv + 1.402 * crv), 0, 255);
                        int rg = (int)clamp_i64(round_i64((yv - 0.344136 * cbv) - 0.714136 * crv), 0, 255);
                        int rb = (int)clamp_i64(round_i64(yv + 1.772 * cbv), 0, 255);
                        int or_v, og_v, ob_v;
                        synth_rgb(t, py, px, &or_v, &og_v, &ob_v);
                        int64_t dr = (int64_t)(rr - or_v);
                        int64_t dg = (int64_t)(rg - og_v);
                        int64_t db = (int64_t)(rb - ob_v);
                        sse += dr * dr + dg * dg + db * db;
                        pix_hash = fnv64_byte(pix_hash, (uint32_t)rr);
                        pix_hash = fnv64_byte(pix_hash, (uint32_t)rg);
                        pix_hash = fnv64_byte(pix_hash, (uint32_t)rb);
                    }
                }
            }
        }
    }
    free(bw.buf);

    int64_t total_blocks = (int64_t)num_tiles * 192;
    int64_t total_samples = (int64_t)num_tiles * 64 * 64 * 3;
    int64_t mse4 = round_i64((double)sse * 10000.0 / (double)total_samples);
    int rt_ok = (eq_hash == dq_hash) ? 1 : 0;

    printf("jpeg_baseline scale=%d tiles=%d blocks=%lld samples=%lld\n",
           scale, num_tiles, (long long)total_blocks, (long long)total_samples);
    printf("result bytes=%lld nz_ac=%lld rt_ok=%d sse=%lld mse=%lld.%04lld bs_fnv64=%016llx pix_fnv64=%016llx\n",
           (long long)total_bytes, (long long)nz_ac, rt_ok, (long long)sse,
           (long long)(mse4 / 10000), (long long)(mse4 % 10000),
           (unsigned long long)bs_hash, (unsigned long long)pix_hash);
    return 0;
}
