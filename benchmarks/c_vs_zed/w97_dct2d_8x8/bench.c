/*
 * JPEG-Style Separable 8x8 2D DCT-II + Quantization + 2D IDCT-II (C99).
 *
 * Processes 16,384 deterministic 8x8 pixel blocks (1,048,576 pixels, 1024x1024
 * luminance image equivalent) through level shift (-128), separable orthonormal
 * 8x8 DCT-II, standard JPEG Annex K.1 luminance quantization/dequantization,
 * separable orthonormal 8x8 IDCT-II, and [0, 255] pixel reconstruction under
 * `-ffp-contract=off`, printing exact reconstructed pixel and IEEE-754 checksums.
 *
 * Bit-exact IEEE-754 f64 and pixel parity with Pure Zed (`bench.zed`).
 */

#include <inttypes.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#define BLOCK_DIM 8
#define BLOCK_SIZE 64
#define NUM_BLOCKS 16384

#define LCG_MASK 2147483647LL
#define LCG_MUL 1103515245LL
#define LCG_INC 12345LL
#define FNV_INIT_HI 3421674724U
#define FNV_INIT_LO 2216829733U
#define FNV_PRIME_LO 435ULL
#define FNV_PRIME_HI 256ULL

#define DCT_C1 0.49039264020161522
#define DCT_C2 0.46193976625564337
#define DCT_C3 0.41573480615127262
#define DCT_C4 0.35355339059327379
#define DCT_C5 0.27778511650980114
#define DCT_C6 0.19134171618254492
#define DCT_C7 0.09754516100806417

typedef struct {
    uint32_t hi;
    uint32_t lo;
} U64;

static const double JPEG_LUMA_Q[BLOCK_SIZE] = {
    16.0, 11.0, 10.0, 16.0,  24.0,  40.0,  51.0,  61.0,
    12.0, 12.0, 14.0, 19.0,  26.0,  58.0,  60.0,  55.0,
    14.0, 13.0, 16.0, 24.0,  40.0,  57.0,  69.0,  56.0,
    14.0, 17.0, 22.0, 29.0,  51.0,  87.0,  80.0,  62.0,
    18.0, 22.0, 37.0, 56.0,  68.0, 109.0, 103.0,  77.0,
    24.0, 35.0, 55.0, 64.0,  81.0, 104.0, 113.0,  92.0,
    49.0, 64.0, 78.0, 87.0, 103.0, 121.0, 120.0, 101.0,
    72.0, 92.0, 95.0, 98.0, 112.0, 100.0, 103.0,  99.0
};

static int64_t lcg_next(int64_t s) {
    return ((s & LCG_MASK) * LCG_MUL + LCG_INC) & LCG_MASK;
}

static int64_t clamp_u8(int64_t v) {
    if (v < 0) {
        return 0;
    }
    if (v > 255) {
        return 255;
    }
    return v;
}

static int64_t abs_i64(int64_t v) {
    return v < 0 ? -v : v;
}

static int64_t round_i64(double x) {
    if (!isfinite(x)) {
        return 0;
    }
    return (int64_t)(x >= 0.0 ? (x + 0.5) : (x - 0.5));
}

static U64 fnv_init(void) {
    U64 h;
    h.hi = FNV_INIT_HI;
    h.lo = FNV_INIT_LO;
    return h;
}

static U64 fnv_step_u64(U64 h, U64 w) {
    uint64_t xlo = (uint64_t)(h.lo ^ w.lo);
    uint64_t xhi = (uint64_t)(h.hi ^ w.hi);
    uint64_t plo = xlo * FNV_PRIME_LO;
    U64 out;
    out.hi = (uint32_t)((xhi * FNV_PRIME_LO + xlo * FNV_PRIME_HI + (plo >> 32)) & 0xFFFFFFFFULL);
    out.lo = (uint32_t)(plo & 0xFFFFFFFFULL);
    return out;
}

static U64 fnv_step_i64(U64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    U64 w;
    w.hi = (uint32_t)(uv >> 32);
    w.lo = (uint32_t)(uv & 0xFFFFFFFFULL);
    return fnv_step_u64(h, w);
}

static U64 u64_from_f64_bits(double x) {
    U64 out;
    if (x == 0.0) {
        out.hi = 0U;
        out.lo = 0U;
        return out;
    }
    uint64_t bits = 0ULL;
    memcpy(&bits, &x, sizeof(bits));
    out.hi = (uint32_t)(bits >> 32);
    out.lo = (uint32_t)(bits & 0xFFFFFFFFULL);
    return out;
}

static int64_t fill_block(int64_t s, int64_t *in_px, double *src) {
    int64_t s1 = lcg_next(s);
    int64_t dc = (s1 >> 16) & 255;
    int64_t s2 = lcg_next(s1);
    int64_t gx = ((s2 >> 16) & 15) - 7;
    int64_t s3 = lcg_next(s2);
    int64_t gy = ((s3 >> 16) & 15) - 7;
    int64_t cur = s3;
    for (int64_t r = 0; r < BLOCK_DIM; ++r) {
        for (int64_t c = 0; c < BLOCK_DIM; ++c) {
            cur = lcg_next(cur);
            int64_t det = ((cur >> 16) & 31) - 15;
            int64_t px = clamp_u8(dc + gx * (c - 3) + gy * (r - 3) + det);
            int64_t idx = r * BLOCK_DIM + c;
            in_px[idx] = px;
            src[idx] = (double)(px - 128);
        }
    }
    return cur;
}

static void dct2d_8x8(const double *src, double *tmp, double *dst) {
    for (int64_t r = 0; r < BLOCK_DIM; ++r) {
        int64_t b = r * BLOCK_DIM;
        double x0 = src[b + 0], x1 = src[b + 1], x2 = src[b + 2], x3 = src[b + 3];
        double x4 = src[b + 4], x5 = src[b + 5], x6 = src[b + 6], x7 = src[b + 7];
        double s0 = x0 + x7, s1 = x1 + x6, s2 = x2 + x5, s3 = x3 + x4;
        double d0 = x0 - x7, d1 = x1 - x6, d2 = x2 - x5, d3 = x3 - x4;
        double e0 = s0 + s3, e1 = s1 + s2, e2 = s1 - s2, e3 = s0 - s3;
        tmp[b + 0] = DCT_C4 * (e0 + e1);
        tmp[b + 4] = DCT_C4 * (e0 - e1);
        tmp[b + 2] = DCT_C2 * e3 + DCT_C6 * e2;
        tmp[b + 6] = DCT_C6 * e3 - DCT_C2 * e2;
        tmp[b + 1] = DCT_C1 * d0 + DCT_C3 * d1 + DCT_C5 * d2 + DCT_C7 * d3;
        tmp[b + 3] = DCT_C3 * d0 - DCT_C7 * d1 - DCT_C1 * d2 - DCT_C5 * d3;
        tmp[b + 5] = DCT_C5 * d0 - DCT_C1 * d1 + DCT_C7 * d2 + DCT_C3 * d3;
        tmp[b + 7] = DCT_C7 * d0 - DCT_C5 * d1 + DCT_C3 * d2 - DCT_C1 * d3;
    }
    for (int64_t c = 0; c < BLOCK_DIM; ++c) {
        double x0 = tmp[0 + c], x1 = tmp[8 + c], x2 = tmp[16 + c], x3 = tmp[24 + c];
        double x4 = tmp[32 + c], x5 = tmp[40 + c], x6 = tmp[48 + c], x7 = tmp[56 + c];
        double s0 = x0 + x7, s1 = x1 + x6, s2 = x2 + x5, s3 = x3 + x4;
        double d0 = x0 - x7, d1 = x1 - x6, d2 = x2 - x5, d3 = x3 - x4;
        double e0 = s0 + s3, e1 = s1 + s2, e2 = s1 - s2, e3 = s0 - s3;
        dst[0 + c] = DCT_C4 * (e0 + e1);
        dst[32 + c] = DCT_C4 * (e0 - e1);
        dst[16 + c] = DCT_C2 * e3 + DCT_C6 * e2;
        dst[48 + c] = DCT_C6 * e3 - DCT_C2 * e2;
        dst[8 + c] = DCT_C1 * d0 + DCT_C3 * d1 + DCT_C5 * d2 + DCT_C7 * d3;
        dst[24 + c] = DCT_C3 * d0 - DCT_C7 * d1 - DCT_C1 * d2 - DCT_C5 * d3;
        dst[40 + c] = DCT_C5 * d0 - DCT_C1 * d1 + DCT_C7 * d2 + DCT_C3 * d3;
        dst[56 + c] = DCT_C7 * d0 - DCT_C5 * d1 + DCT_C3 * d2 - DCT_C1 * d3;
    }
}

static void idct2d_8x8(const double *src, double *tmp, double *dst) {
    for (int64_t c = 0; c < BLOCK_DIM; ++c) {
        double x0 = src[0 + c], x1 = src[8 + c], x2 = src[16 + c], x3 = src[24 + c];
        double x4 = src[32 + c], x5 = src[40 + c], x6 = src[48 + c], x7 = src[56 + c];
        double t0 = DCT_C4 * (x0 + x4);
        double t1 = DCT_C4 * (x0 - x4);
        double t2 = DCT_C2 * x2 + DCT_C6 * x6;
        double t3 = DCT_C6 * x2 - DCT_C2 * x6;
        double a0 = t0 + t2, a1 = t1 + t3, a2 = t1 - t3, a3 = t0 - t2;
        double b0 = DCT_C1 * x1 + DCT_C3 * x3 + DCT_C5 * x5 + DCT_C7 * x7;
        double b1 = DCT_C3 * x1 - DCT_C7 * x3 - DCT_C1 * x5 - DCT_C5 * x7;
        double b2 = DCT_C5 * x1 - DCT_C1 * x3 + DCT_C7 * x5 + DCT_C3 * x7;
        double b3 = DCT_C7 * x1 - DCT_C5 * x3 + DCT_C3 * x5 - DCT_C1 * x7;
        tmp[0 + c] = a0 + b0;
        tmp[56 + c] = a0 - b0;
        tmp[8 + c] = a1 + b1;
        tmp[48 + c] = a1 - b1;
        tmp[16 + c] = a2 + b2;
        tmp[40 + c] = a2 - b2;
        tmp[24 + c] = a3 + b3;
        tmp[32 + c] = a3 - b3;
    }
    for (int64_t r = 0; r < BLOCK_DIM; ++r) {
        int64_t b = r * BLOCK_DIM;
        double x0 = tmp[b + 0], x1 = tmp[b + 1], x2 = tmp[b + 2], x3 = tmp[b + 3];
        double x4 = tmp[b + 4], x5 = tmp[b + 5], x6 = tmp[b + 6], x7 = tmp[b + 7];
        double t0 = DCT_C4 * (x0 + x4);
        double t1 = DCT_C4 * (x0 - x4);
        double t2 = DCT_C2 * x2 + DCT_C6 * x6;
        double t3 = DCT_C6 * x2 - DCT_C2 * x6;
        double a0 = t0 + t2, a1 = t1 + t3, a2 = t1 - t3, a3 = t0 - t2;
        double b0 = DCT_C1 * x1 + DCT_C3 * x3 + DCT_C5 * x5 + DCT_C7 * x7;
        double b1 = DCT_C3 * x1 - DCT_C7 * x3 - DCT_C1 * x5 - DCT_C5 * x7;
        double b2 = DCT_C5 * x1 - DCT_C1 * x3 + DCT_C7 * x5 + DCT_C3 * x7;
        double b3 = DCT_C7 * x1 - DCT_C5 * x3 + DCT_C3 * x5 - DCT_C1 * x7;
        dst[b + 0] = a0 + b0;
        dst[b + 7] = a0 - b0;
        dst[b + 1] = a1 + b1;
        dst[b + 6] = a1 - b1;
        dst[b + 2] = a2 + b2;
        dst[b + 5] = a2 - b2;
        dst[b + 3] = a3 + b3;
        dst[b + 4] = a3 - b3;
    }
}

int main(void) {
    int64_t in_px[BLOCK_SIZE];
    double buf_a[BLOCK_SIZE];
    double buf_b[BLOCK_SIZE];
    double buf_c[BLOCK_SIZE];

    int64_t seed = 971234567LL;
    int64_t pixel_sum = 0;
    int64_t sad_total = 0;
    int64_t nz_total = 0;
    U64 px_hash = fnv_step_i64(fnv_init(), NUM_BLOCKS);
    U64 f64_hash = fnv_init();

    for (int64_t blk = 0; blk < NUM_BLOCKS; ++blk) {
        seed = fill_block(seed, in_px, buf_a);
        dct2d_8x8(buf_a, buf_b, buf_c);

        for (int64_t i = 0; i < BLOCK_SIZE; ++i) {
            double q = JPEG_LUMA_Q[i];
            int64_t qv = round_i64(buf_c[i] / q);
            if (qv != 0) {
                nz_total += 1;
            }
            buf_c[i] = (double)qv * q;
        }

        idct2d_8x8(buf_c, buf_b, buf_a);

        for (int64_t i = 0; i < BLOCK_SIZE; ++i) {
            int64_t out_px = clamp_u8(round_i64(buf_a[i]) + 128);
            pixel_sum += out_px;
            sad_total += abs_i64(out_px - in_px[i]);
            px_hash = fnv_step_i64(px_hash, out_px);
            if (blk == NUM_BLOCKS - 1) {
                f64_hash = fnv_step_u64(f64_hash, u64_from_f64_bits(buf_a[i]));
            }
        }
    }

    printf(
        "w97_dct2d_8x8 blocks=%d pixels=%d nz_coeffs=%" PRId64
        " pixel_sum=%" PRId64 " sad=%" PRId64
        " pixel_fnv64=%08x%08x last_f64_fnv64=%08x%08x\n",
        NUM_BLOCKS,
        NUM_BLOCKS * BLOCK_SIZE,
        nz_total,
        pixel_sum,
        sad_total,
        px_hash.hi,
        px_hash.lo,
        f64_hash.hi,
        f64_hash.lo
    );
    return 0;
}
