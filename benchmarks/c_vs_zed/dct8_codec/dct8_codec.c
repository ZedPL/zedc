/*
 * Deterministic 8x8 2D Separable DCT/IDCT + Quantization + Zigzag RLE Image Block Codec (C99 Reference).
 *
 * Processes N * 256 synthetic 8x8 luminance image blocks (1x: N=1 -> 256 blocks, 8x: N=8 -> 2048 blocks)
 * through exact fixed-constant orthonormal 8-point DCT-II / IDCT-III butterflies (zero libm calls),
 * standard JPEG Annex K luminance quantization, zigzag zero-run-length encoding (ZRL/EOB tokens),
 * dequantization, reconstruction, exact integer SSE/MSE, deterministic atanh-series PSNR, and 64-bit
 * FNV-1a checksums over both the RLE token stream and reconstructed pixels.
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

static const double LN2_VAL = 0.69314718055994530942;
static const double INV_LN10 = 0.43429448190325182765;

static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

static const int QTABLE[64] = {
    16, 11, 10, 16, 24, 40, 51, 61,
    12, 12, 14, 19, 26, 58, 60, 55,
    14, 13, 16, 24, 40, 57, 69, 56,
    14, 17, 22, 29, 51, 87, 80, 62,
    18, 22, 37, 56, 68, 109, 103, 77,
    24, 35, 55, 64, 81, 104, 113, 92,
    49, 64, 78, 87, 103, 121, 120, 101,
    72, 92, 95, 98, 112, 100, 103, 99
};

static const int ZIGZAG[64] = {
     0,  1,  8, 16,  9,  2,  3, 10,
    17, 24, 32, 25, 18, 11,  4,  5,
    12, 19, 26, 33, 40, 48, 41, 34,
    27, 20, 13,  6,  7, 14, 21, 28,
    35, 42, 49, 56, 57, 50, 43, 36,
    29, 22, 15, 23, 30, 37, 44, 51,
    58, 59, 52, 45, 38, 31, 39, 46,
    53, 60, 61, 54, 47, 55, 62, 63
};

static inline uint64_t fnv64_byte(uint64_t h, uint32_t b) {
    return (h ^ (uint64_t)(b & 0xFFu)) * FNV64_PRIME;
}

static inline uint64_t fnv64_i16(uint64_t h, int64_t v) {
    uint32_t u = (uint32_t)(uint64_t)v;
    h = fnv64_byte(h, u & 0xFFu);
    h = fnv64_byte(h, (u >> 8) & 0xFFu);
    return h;
}

static inline int64_t round_i64(double x) {
    return (x >= 0.0) ? (int64_t)(x + 0.5) : (int64_t)(x - 0.5);
}

static inline int64_t clamp_i64(int64_t v, int64_t lo, int64_t hi) {
    if (v < lo) {
        return lo;
    }
    if (v > hi) {
        return hi;
    }
    return v;
}

static double det_log10(double x) {
    if (x <= 0.0) {
        return 0.0;
    }
    int64_t k = 0;
    double m = x;
    while (m >= 2.0) {
        m = m * 0.5;
        k++;
    }
    while (m < 1.0) {
        m = m * 2.0;
        k--;
    }
    double y = (m - 1.0) / (m + 1.0);
    double y2 = y * y;
    double term = y;
    double acc = y;
    for (int i = 1; i < 16; i++) {
        term = term * y2;
        acc = acc + term / (double)(2 * i + 1);
    }
    return (2.0 * acc + (double)k * LN2_VAL) * INV_LN10;
}

static void fill_block(int64_t *orig, double *work, int64_t blk) {
    int64_t base_dc = 64 + ((blk * 37 + 19) & 127);
    int64_t gx = ((blk * 13 + 5) % 15) - 7;
    int64_t gy = ((blk * 29 + 11) % 15) - 7;
    int64_t mode = blk & 3;
    for (int r = 0; r < 8; r++) {
        for (int c = 0; c < 8; c++) {
            int64_t tex = 0;
            if (mode == 0) {
                tex = ((r * c) >> 1) - 12;
            } else if (mode == 1) {
                tex = (r + c < 7) ? -22 : 22;
            } else if (mode == 2) {
                tex = (((r ^ c) & 1) == 0) ? 14 : -14;
            } else {
                tex = (((blk * 17 + r * 31 + c * 19 + 7) % 23) - 11) * 2;
            }
            int64_t pix = clamp_i64(base_dc + gx * (c - 3) + gy * (r - 3) + tex, 0, 255);
            int idx = r * 8 + c;
            orig[idx] = pix;
            work[idx] = (double)pix - 128.0;
        }
    }
}

static void dct1d_line(double *b, int base, int stride) {
    double x0 = b[base];
    double x1 = b[base + stride];
    double x2 = b[base + stride * 2];
    double x3 = b[base + stride * 3];
    double x4 = b[base + stride * 4];
    double x5 = b[base + stride * 5];
    double x6 = b[base + stride * 6];
    double x7 = b[base + stride * 7];
    double s0 = x0 + x7;
    double d0 = x0 - x7;
    double s1 = x1 + x6;
    double d1 = x1 - x6;
    double s2 = x2 + x5;
    double d2 = x2 - x5;
    double s3 = x3 + x4;
    double d3 = x3 - x4;
    double e0 = s0 + s3;
    double e1 = s1 + s2;
    double e2 = s0 - s3;
    double e3 = s1 - s2;
    b[base] = C4 * (e0 + e1);
    b[base + stride * 4] = C4 * (e0 - e1);
    b[base + stride * 2] = C2 * e2 + C6 * e3;
    b[base + stride * 6] = C6 * e2 - C2 * e3;
    b[base + stride] = C1 * d0 + C3 * d1 + C5 * d2 + C7 * d3;
    b[base + stride * 3] = C3 * d0 - C7 * d1 - C1 * d2 - C5 * d3;
    b[base + stride * 5] = C5 * d0 - C1 * d1 + C7 * d2 + C3 * d3;
    b[base + stride * 7] = C7 * d0 - C5 * d1 + C3 * d2 - C1 * d3;
}

static void idct1d_line(double *b, int base, int stride) {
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
    double ev0 = p0 + p2;
    double ev1 = p1 + p3;
    double ev2 = p1 - p3;
    double ev3 = p0 - p2;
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

static void dct2d_8x8(double *b) {
    for (int r = 0; r < 8; r++) {
        dct1d_line(b, r * 8, 1);
    }
    for (int c = 0; c < 8; c++) {
        dct1d_line(b, c, 8);
    }
}

static void idct2d_8x8(double *b) {
    for (int r = 0; r < 8; r++) {
        idct1d_line(b, r * 8, 1);
    }
    for (int c = 0; c < 8; c++) {
        idct1d_line(b, c, 8);
    }
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        char c = s[i];
        if (c < '0' || c > '9') {
            return def_val;
        }
        acc = acc * 10 + (int64_t)(c - '0');
        if (acc > 1000000) {
            return def_val;
        }
    }
    return acc > 0 ? (int)acc : def_val;
}

static void print_fixed4(int64_t scaled) {
    if (scaled < 0) {
        putchar('-');
        scaled = -scaled;
    }
    int64_t whole = scaled / 10000;
    int64_t frac = scaled % 10000;
    printf("%lld.%04lld", (long long)whole, (long long)frac);
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int64_t total_blocks = (int64_t)scale * 256;
    int64_t orig[64];
    double work[64];
    int64_t qcoef[64];

    int64_t prev_dc = 0;
    int64_t nonzero_ac = 0;
    int64_t rle_tokens = 0;
    int64_t sse = 0;
    uint64_t rle_hash = FNV64_OFFSET;
    uint64_t pix_hash = FNV64_OFFSET;

    for (int64_t blk = 0; blk < total_blocks; blk++) {
        fill_block(orig, work, blk);
        dct2d_8x8(work);

        for (int i = 0; i < 64; i++) {
            qcoef[i] = round_i64(work[i] / (double)QTABLE[i]);
        }

        int64_t dc = qcoef[0];
        int64_t dc_diff = dc - prev_dc;
        prev_dc = dc;
        rle_hash = fnv64_i16(rle_hash, dc_diff);

        int64_t zero_run = 0;
        for (int k = 1; k < 64; k++) {
            int64_t val = qcoef[ZIGZAG[k]];
            if (val == 0) {
                zero_run++;
            } else {
                while (zero_run >= 16) {
                    rle_tokens++;
                    rle_hash = fnv64_byte(rle_hash, 15u);
                    rle_hash = fnv64_i16(rle_hash, 0);
                    zero_run -= 16;
                }
                nonzero_ac++;
                rle_tokens++;
                rle_hash = fnv64_byte(rle_hash, (uint32_t)zero_run);
                rle_hash = fnv64_i16(rle_hash, val);
                zero_run = 0;
            }
        }
        if (zero_run > 0) {
            rle_tokens++;
            rle_hash = fnv64_byte(rle_hash, 0u);
            rle_hash = fnv64_i16(rle_hash, 0);
        }

        for (int i = 0; i < 64; i++) {
            work[i] = (double)(qcoef[i] * QTABLE[i]);
        }
        idct2d_8x8(work);

        for (int i = 0; i < 64; i++) {
            int64_t rec = clamp_i64(round_i64(work[i] + 128.0), 0, 255);
            int64_t diff = rec - orig[i];
            sse += diff * diff;
            pix_hash = fnv64_byte(pix_hash, (uint32_t)rec);
        }
    }

    double mse = (double)sse / (double)(total_blocks * 64);
    double psnr = (sse > 0) ? (10.0 * det_log10(65025.0 / mse)) : 99.9999;
    int64_t mse_x10000 = round_i64(mse * 10000.0);
    int64_t psnr_x10000 = round_i64(psnr * 10000.0);

    printf("dct8_codec scale=%d blocks=%lld pixels=%lld\n",
           scale, (long long)total_blocks, (long long)(total_blocks * 64));
    printf("result nonzero_ac=%lld rle_tokens=%lld sse=%lld mse=",
           (long long)nonzero_ac, (long long)rle_tokens, (long long)sse);
    print_fixed4(mse_x10000);
    printf(" psnr_db=");
    print_fixed4(psnr_x10000);
    printf(" rle_fnv64=%016llx pix_fnv64=%016llx\n",
           (unsigned long long)rle_hash, (unsigned long long)pix_hash);
    return 0;
}
