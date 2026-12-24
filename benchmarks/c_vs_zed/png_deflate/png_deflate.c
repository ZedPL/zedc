/*
 * PNG Row Filter (None/Sub/Up/Average/Paeth adaptive min-SAD) + Deflate LZ77 Hash-Chain
 * + Fixed-Huffman Bitstream Encoder/Decoder + IEEE CRC32 & RFC 1950 Adler32 Benchmark (C99).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    IMG_W = 64, IMG_H = 64, BPP = 4, ROW_BYTES = 256,
    RAW_SIZE = 16384, FILT_SIZE = 16448, COMP_CAP = 20480,
    HASH_SIZE = 2048, HASH_MASK = 2047, MAX_DIST = 4096,
    MAX_CHAIN = 16, MIN_MATCH = 3, MAX_MATCH = 258, ADLER_MOD = 65521
};

static const uint32_t CRC_POLY = 0xEDB88320u;
static const int64_t HASH_MUL = 1640531527LL;

static const int LEN_BASE[29] = {
    3,  4,  5,  6,  7,  8,  9,  10, 11,  13,  15,  17,  19,  23, 27,
    31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258
};
static const int LEN_EXTRA[29] = {
    0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2,
    2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0
};
static const int DIST_BASE[30] = {
    1,    2,    3,    4,    5,    7,    9,    13,    17,    25,
    33,   49,   65,   97,   129,  193,  257,  385,   513,   769,
    1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577
};
static const int DIST_EXTRA[30] = {
    0, 0, 0, 0, 1, 1, 2, 2,  3,  3,  4,  4,  5,  5,  6,
    6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13
};

static inline int abs_i(int x) { return x < 0 ? -x : x; }
static inline int min_i(int a, int b) { return a < b ? a : b; }
static inline int signed_abs(int v) { return v < 128 ? v : 256 - v; }
static inline int64_t lcg_next(int64_t s) { return (s * 1103515245LL + 12345LL) & 2147483647LL; }

static inline int paeth(int a, int b, int c) {
    int p = a + b - c;
    int pa = abs_i(p - a), pb = abs_i(p - b), pc = abs_i(p - c);
    return (pa <= pb && pa <= pc) ? a : ((pb <= pc) ? b : c);
}

static inline int bitrev(int v, int nbits) {
    int r = 0;
    for (int i = 0; i < nbits; i++) r = (r << 1) | ((v >> i) & 1);
    return r;
}

static void build_crc_table(uint32_t tbl[256]) {
    for (int i = 0; i < 256; i++) {
        uint32_t c = (uint32_t)i;
        for (int k = 0; k < 8; k++) c = (c & 1u) ? ((c >> 1) ^ CRC_POLY) : (c >> 1);
        tbl[i] = c;
    }
}

static uint32_t crc32_update(uint32_t crc, const uint8_t *buf, int len, const uint32_t tbl[256]) {
    uint32_t c = crc ^ 0xFFFFFFFFu;
    for (int i = 0; i < len; i++) c = (c >> 8) ^ tbl[(c ^ buf[i]) & 0xFFu];
    return c ^ 0xFFFFFFFFu;
}

static uint32_t adler32_buf(const uint8_t *buf, int len) {
    uint32_t s1 = 1u, s2 = 0u;
    for (int i = 0; i < len; i++) {
        s1 = (s1 + buf[i]) % ADLER_MOD;
        s2 = (s2 + s1) % ADLER_MOD;
    }
    return (s2 << 16) | s1;
}

static void build_huff_lut(int lut[512]) {
    for (int i = 0; i < 512; i++) lut[i] = 0;
    for (int sym = 0; sym < 288; sym++) {
        int code = (sym <= 143) ? (48 + sym) : (sym <= 255) ? (400 + sym - 144)
                 : (sym <= 279) ? (sym - 256) : (192 + sym - 280);
        int nb = (sym <= 143) ? 8 : (sym <= 255) ? 9 : (sym <= 279) ? 7 : 8;
        int rev = bitrev(code, nb), step = 1 << nb, entry = (nb << 9) | sym;
        for (int idx = rev; idx < 512; idx += step) lut[idx] = entry;
    }
}

static void generate_image(uint8_t *raw, int img_id) {
    int kind = img_id % 4;
    int64_t s = (135792468LL + (int64_t)img_id * 2654435761LL) & 2147483647LL;
    for (int p = 0; p < IMG_W * IMG_H; p++) {
        int y = p >> 6, x = p & 63;
        s = lcg_next(s);
        int noise = (int)((s >> 24) & 3);
        int r = 0, g = 0, b = 0, a = 255;
        if (kind == 0) {
            if (x >= 12 && x < 52 && y >= 12 && y < 44) {
                r = 220 + ((x - 12) & 15); g = 230; b = 240 - ((y - 12) & 7);
            } else {
                r = (x * 4 + img_id * 11) & 255;
                g = ((x * 3) ^ (y & 48)) & 255;
                b = (128 + ((x & 8) * 8) + noise) & 255;
            }
        } else if (kind == 1) {
            r = (y * 4 + img_id * 17) & 255;
            g = (y * 3 + ((y >> 2) * 5)) & 255;
            b = (255 - y * 3 + noise) & 255;
            a = (200 + (y & 55)) & 255;
        } else if (kind == 2) {
            if (y < 24) {
                int v = (128 + (((x - y) & 3) * 12) + (((x + y) & 1) * 6) + img_id * 5) & 255;
                r = v; g = (v + 3) & 255; b = (v + 7 + noise) & 255; a = 255;
            } else {
                r = (x * 3 + y * 3 + img_id * 13) & 255;
                g = (x * 2 + y * 4 + 40) & 255;
                b = ((x + y) * 2 + ((x * y) >> 5) + noise) & 255;
                a = (128 + x + y) & 255;
            }
        } else if (y < 16) {
            int lo = ((x + y) & 1) ? (2 + noise) : (254 - noise);
            r = lo; g = (255 - lo) & 255; b = (x & 1) ? 1 : 255; a = (y & 1) ? 2 : 254;
        } else {
            int tx = x & 7, ty = y & 7;
            int tile = ((x >> 3) + (y >> 3) * 3 + img_id) & 3;
            int base = tile * 52 + tx * 6 + ty * 4;
            int spk = ((s & 63) == 0) ? (noise * 19) : 0;
            r = (base + spk) & 255; g = (base ^ 90) & 255;
            b = (255 - base) & 255; a = (tx == 0 || ty == 0) ? 255 : 224;
        }
        int idx = p << 2;
        raw[idx] = (uint8_t)r; raw[idx + 1] = (uint8_t)g;
        raw[idx + 2] = (uint8_t)b; raw[idx + 3] = (uint8_t)a;
    }
}

static inline int png_pred(int ft, int a, int b, int c) {
    if (ft == 0) return 0;
    if (ft == 1) return a;
    if (ft == 2) return b;
    if (ft == 3) return (a + b) >> 1;
    return paeth(a, b, c);
}

static void png_filter_image(const uint8_t *raw, uint8_t *filt, int64_t fcounts[5]) {
    for (int y = 0; y < IMG_H; y++) {
        int ro = y * ROW_BYTES, po = (y - 1) * ROW_BYTES;
        int s0 = 0, s1 = 0, s2 = 0, s3 = 0, s4 = 0;
        for (int i = 0; i < ROW_BYTES; i++) {
            int x = raw[ro + i];
            int a = (i >= BPP) ? raw[ro + i - BPP] : 0;
            int b = (y > 0) ? raw[po + i] : 0;
            int c = (y > 0 && i >= BPP) ? raw[po + i - BPP] : 0;
            s0 += signed_abs(x);
            s1 += signed_abs((x - a) & 255);
            s2 += signed_abs((x - b) & 255);
            s3 += signed_abs((x - ((a + b) >> 1)) & 255);
            s4 += signed_abs((x - paeth(a, b, c)) & 255);
        }
        int ft = 0, bs = s0;
        if (s1 < bs) { ft = 1; bs = s1; }
        if (s2 < bs) { ft = 2; bs = s2; }
        if (s3 < bs) { ft = 3; bs = s3; }
        if (s4 < bs) ft = 4;
        fcounts[ft]++;
        int fo = y * (1 + ROW_BYTES);
        filt[fo] = (uint8_t)ft;
        for (int i = 0; i < ROW_BYTES; i++) {
            int x = raw[ro + i];
            int a = (i >= BPP) ? raw[ro + i - BPP] : 0;
            int b = (y > 0) ? raw[po + i] : 0;
            int c = (y > 0 && i >= BPP) ? raw[po + i - BPP] : 0;
            filt[fo + 1 + i] = (uint8_t)((x - png_pred(ft, a, b, c)) & 255);
        }
    }
}

static void png_unfilter_image(const uint8_t *filt, uint8_t *unfilt) {
    for (int y = 0; y < IMG_H; y++) {
        int fo = y * (1 + ROW_BYTES), ro = y * ROW_BYTES, po = (y - 1) * ROW_BYTES;
        int ft = filt[fo];
        for (int i = 0; i < ROW_BYTES; i++) {
            int f = filt[fo + 1 + i];
            int a = (i >= BPP) ? unfilt[ro + i - BPP] : 0;
            int b = (y > 0) ? unfilt[po + i] : 0;
            int c = (y > 0 && i >= BPP) ? unfilt[po + i - BPP] : 0;
            unfilt[ro + i] = (uint8_t)((f + png_pred(ft, a, b, c)) & 255);
        }
    }
}

typedef struct { uint8_t *buf; int len; uint32_t bb; int bc; } BitWriter;

static inline void bw_put(BitWriter *bw, uint32_t bits, int nbits) {
    bw->bb |= (bits << bw->bc);
    bw->bc += nbits;
    while (bw->bc >= 8) {
        bw->buf[bw->len++] = (uint8_t)(bw->bb & 0xFFu);
        bw->bb >>= 8;
        bw->bc -= 8;
    }
}

static inline void bw_emit_litlen(BitWriter *bw, int sym) {
    if (sym <= 143) bw_put(bw, (uint32_t)bitrev(48 + sym, 8), 8);
    else if (sym <= 255) bw_put(bw, (uint32_t)bitrev(400 + sym - 144, 9), 9);
    else if (sym <= 279) bw_put(bw, (uint32_t)bitrev(sym - 256, 7), 7);
    else bw_put(bw, (uint32_t)bitrev(192 + sym - 280, 8), 8);
}

static inline int hash3(const uint8_t *src, int pos) {
    int64_t v = (int64_t)src[pos] | ((int64_t)src[pos + 1] << 8) | ((int64_t)src[pos + 2] << 16);
    return (int)(((v * HASH_MUL) >> 21) & HASH_MASK);
}

static int find_code(int val, const int *base, int n) {
    for (int i = 0; i < n - 1; i++) {
        if (val < base[i + 1]) return i;
    }
    return n - 1;
}

static int deflate_encode(
    const uint8_t *src, int src_len, uint8_t *comp,
    int *head, int *prev, int64_t *out_matches, int64_t *out_lits
) {
    for (int i = 0; i < HASH_SIZE; i++) head[i] = -1;
    BitWriter bw = { comp, 0, 0u, 0 };
    bw_put(&bw, 3u, 3);
    int pos = 0;
    int64_t matches = 0, lits = 0;
    while (pos < src_len) {
        int best_len = 0, best_dist = 0;
        if (pos + MIN_MATCH <= src_len) {
            int h = hash3(src, pos), cand = head[h];
            prev[pos] = cand;
            head[h] = pos;
            int max_l = min_i(MAX_MATCH, src_len - pos), steps = 0;
            while (cand >= 0 && pos - cand <= MAX_DIST && steps < MAX_CHAIN && best_len < max_l) {
                int ml = 0;
                while (ml < max_l && src[cand + ml] == src[pos + ml]) ml++;
                if (ml > best_len) { best_len = ml; best_dist = pos - cand; }
                cand = prev[cand];
                steps++;
            }
        }
        if (best_len >= MIN_MATCH) {
            int li = (best_len == 258) ? 28 : find_code(best_len, LEN_BASE, 29);
            bw_emit_litlen(&bw, 257 + li);
            if (LEN_EXTRA[li] > 0) bw_put(&bw, (uint32_t)(best_len - LEN_BASE[li]), LEN_EXTRA[li]);
            int di = find_code(best_dist, DIST_BASE, 30);
            bw_put(&bw, (uint32_t)bitrev(di, 5), 5);
            if (DIST_EXTRA[di] > 0) bw_put(&bw, (uint32_t)(best_dist - DIST_BASE[di]), DIST_EXTRA[di]);
            for (int k = 1; k < best_len; k++) {
                int p = pos + k;
                if (p + MIN_MATCH <= src_len) {
                    int h = hash3(src, p);
                    prev[p] = head[h];
                    head[h] = p;
                }
            }
            pos += best_len;
            matches++;
        } else {
            bw_emit_litlen(&bw, src[pos++]);
            lits++;
        }
    }
    bw_emit_litlen(&bw, 256);
    if (bw.bc > 0) bw.buf[bw.len++] = (uint8_t)(bw.bb & 0xFFu);
    *out_matches += matches;
    *out_lits += lits;
    return bw.len;
}

static int deflate_decode(
    const uint8_t *comp, int comp_len, uint8_t *dec, int dec_cap, const int huff_lut[512]
) {
    uint32_t bb = 0u;
    int bc = 0, ip = 0, op = 0;
    while (bc < 16 && ip < comp_len) { bb |= ((uint32_t)comp[ip++] << bc); bc += 8; }
    if ((bb & 1u) != 1u || ((bb >> 1) & 3u) != 1u) return -1;
    bb >>= 3; bc -= 3;
    for (;;) {
        while (bc < 16 && ip < comp_len) { bb |= ((uint32_t)comp[ip++] << bc); bc += 8; }
        int entry = huff_lut[bb & 511u], nb = entry >> 9, sym = entry & 511;
        bb >>= nb; bc -= nb;
        if (sym < 256) {
            if (op >= dec_cap) return -1;
            dec[op++] = (uint8_t)sym;
        } else if (sym == 256) {
            return op;
        } else {
            int li = sym - 257, leb = LEN_EXTRA[li];
            while (bc < leb + 5 && ip < comp_len) { bb |= ((uint32_t)comp[ip++] << bc); bc += 8; }
            int lex = (leb > 0) ? (int)(bb & ((1u << leb) - 1u)) : 0;
            bb >>= leb; bc -= leb;
            int mlen = LEN_BASE[li] + lex;
            int di = bitrev((int)(bb & 31u), 5);
            bb >>= 5; bc -= 5;
            int deb = DIST_EXTRA[di];
            while (bc < deb && ip < comp_len) { bb |= ((uint32_t)comp[ip++] << bc); bc += 8; }
            int dex = (deb > 0) ? (int)(bb & ((1u << deb) - 1u)) : 0;
            bb >>= deb; bc -= deb;
            int dist = DIST_BASE[di] + dex;
            if (dist < 1 || dist > op || op + mlen > dec_cap) return -1;
            for (int k = 0; k < mlen; k++) dec[op + k] = dec[op - dist + k];
            op += mlen;
        }
    }
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9') return def_val;
        acc = acc * 10 + (int64_t)(s[i] - '0');
        if (acc > 1000000) return def_val;
    }
    return acc > 0 ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int num_imgs = scale * 4;
    uint32_t crc_tbl[256];
    int huff_lut[512];
    build_crc_table(crc_tbl);
    build_huff_lut(huff_lut);

    uint8_t *raw = (uint8_t *)malloc((size_t)RAW_SIZE);
    uint8_t *filt = (uint8_t *)malloc((size_t)FILT_SIZE);
    uint8_t *comp = (uint8_t *)malloc((size_t)COMP_CAP);
    uint8_t *dec = (uint8_t *)malloc((size_t)FILT_SIZE);
    uint8_t *unfilt = (uint8_t *)malloc((size_t)RAW_SIZE);
    int *head = (int *)malloc((size_t)HASH_SIZE * sizeof(int));
    int *prev = (int *)malloc((size_t)FILT_SIZE * sizeof(int));
    if (!raw || !filt || !comp || !dec || !unfilt || !head || !prev) return 1;

    int64_t fcounts[5] = { 0, 0, 0, 0, 0 };
    int64_t total_comp = 0, total_matches = 0, total_lits = 0, mismatches = 0, bad_imgs = 0;
    uint32_t comp_crc = 0u, raw_s1 = 1u, raw_s2 = 0u;

    for (int img = 0; img < num_imgs; img++) {
        generate_image(raw, img);
        png_filter_image(raw, filt, fcounts);
        uint32_t filt_adler = adler32_buf(filt, FILT_SIZE);
        int comp_len = deflate_encode(filt, FILT_SIZE, comp, head, prev, &total_matches, &total_lits);
        comp_crc = crc32_update(comp_crc, comp, comp_len, crc_tbl);
        int dec_len = deflate_decode(comp, comp_len, dec, FILT_SIZE, huff_lut);
        uint32_t dec_adler = (dec_len == FILT_SIZE) ? adler32_buf(dec, FILT_SIZE) : 0u;
        int64_t img_mm = 0;
        if (dec_len != FILT_SIZE || dec_adler != filt_adler) {
            bad_imgs++;
            img_mm = RAW_SIZE;
        } else {
            png_unfilter_image(dec, unfilt);
            for (int i = 0; i < RAW_SIZE; i++) {
                if (raw[i] != unfilt[i]) img_mm++;
                raw_s1 = (raw_s1 + unfilt[i]) % ADLER_MOD;
                raw_s2 = (raw_s2 + raw_s1) % ADLER_MOD;
            }
            if (img_mm != 0) bad_imgs++;
        }
        mismatches += img_mm;
        total_comp += comp_len;
    }

    int64_t total_raw = (int64_t)num_imgs * RAW_SIZE;
    int64_t total_filt = (int64_t)num_imgs * FILT_SIZE;
    uint32_t raw_adler = (raw_s2 << 16) | raw_s1;
    int64_t ratio = (total_comp > 0) ? (total_raw * 1000LL / total_comp) : 0;
    printf("png_deflate scale=%d images=%d dims=64x64x4 raw_bytes=%lld filt_bytes=%lld\n",
           scale, num_imgs, (long long)total_raw, (long long)total_filt);
    printf("filters none=%lld sub=%lld up=%lld avg=%lld paeth=%lld\n",
           (long long)fcounts[0], (long long)fcounts[1], (long long)fcounts[2],
           (long long)fcounts[3], (long long)fcounts[4]);
    printf("result comp_bytes=%lld ratio_x1000=%lld matches=%lld literals=%lld "
           "mismatches=%lld comp_crc32=%08x raw_adler32=%08x\n",
           (long long)total_comp, (long long)ratio, (long long)total_matches,
           (long long)total_lits, (long long)mismatches, comp_crc, raw_adler);

    free(raw); free(filt); free(comp); free(dec); free(unfilt); free(head); free(prev);
    return (mismatches == 0 && bad_imgs == 0) ? 0 : 1;
}
