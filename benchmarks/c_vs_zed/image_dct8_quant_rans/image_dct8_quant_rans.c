/*
 * 8x8 2D Forward/Inverse DCT-II/III + Zigzag Deadzone Quantization + 12-bit rANS Entropy Roundtrip
 * Benchmark (C99 reference implementation).
 *
 * Pipeline per frame (256x256 luma = 1024 8x8 blocks):
 *   1. Deterministic procedural natural-like image synthesis (gradients + waves + sharp edges + PRNG texture)
 *   2. Separable 8x8 orthonormal 2D forward DCT-II (exact Chen-Loeffler butterfly in f64)
 *   3. Zigzag scan + perceptual deadzone quantization + DC DPCM + 64-symbol zero-run/EOB/escape tokenization
 *   4. 12-bit rANS (M=4096, L=65536, 16-bit word renorm) frequency normalization, reverse encode, forward decode
 *   5. Exact lossless rANS symbol verification + dequantization + inverse zigzag + 2D 8x8 IDCT-III
 *   6. Exact SAD/SSE/MSE-e4 distortion metrics + 64-bit FNV-1a checksums over coeffs, rANS stream, and pixels
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define IMG_W 256
#define IMG_H 256
#define N_PIX (IMG_W * IMG_H)
#define BLK_W 8
#define N_BX (IMG_W / BLK_W)
#define N_BY (IMG_H / BLK_W)
#define N_BLOCKS (N_BX * N_BY)
#define BLK_SZ 64

#define ALPHA 64
#define PROB_BITS 12
#define PROB_SCALE 4096
#define RANS_L 65536
#define MAX_SYMS (N_BLOCKS * 192)
#define MAX_WORDS (N_BLOCKS * 256)

#define C1 0.98078528040323043058
#define C2 0.92387953251128673848
#define C3 0.83146961230254523708
#define C4 0.70710678118654752440
#define C5 0.55557023301960222474
#define S2 0.38268343236508977173
#define C7 0.19509032201612826785
#define DEADZONE 0.35

static inline int64_t ri64(double v) {
    return (int64_t)(v >= 0.0 ? (v + 0.5) : (v - 0.5));
}

static inline int64_t clamp_i64(int64_t v, int64_t lo, int64_t hi) {
    return v < lo ? lo : (v > hi ? hi : v);
}

static inline uint64_t fnv64_step(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h ^= (u >> (k * 8)) & 0xffULL;
        h *= 1099511628211ULL;
    }
    return h;
}

static inline uint32_t xorshift32(uint32_t x) {
    x ^= (x << 13);
    x ^= (x >> 17);
    x ^= (x << 5);
    return x;
}

static void build_zigzag(int *zz) {
    static const int tbl[64] = {
         0,  1,  8, 16,  9,  2,  3, 10,
        17, 24, 32, 25, 18, 11,  4,  5,
        12, 19, 26, 33, 40, 48, 41, 34,
        27, 20, 13,  6,  7, 14, 21, 28,
        35, 42, 49, 56, 57, 50, 43, 36,
        29, 22, 15, 23, 30, 37, 44, 51,
        58, 59, 52, 45, 38, 31, 39, 46,
        53, 60, 61, 54, 47, 55, 62, 63
    };
    for (int i = 0; i < 64; i++) zz[i] = tbl[i];
}

static void build_qmat(double *qmat, double qscale) {
    static const int base[64] = {
        16, 11, 10, 16,  24,  40,  51,  61,
        12, 12, 14, 19,  26,  58,  60,  55,
        14, 13, 16, 24,  40,  57,  69,  56,
        14, 17, 22, 29,  51,  87,  80,  62,
        18, 22, 37, 56,  68, 109, 103,  77,
        24, 35, 55, 64,  81, 104, 113,  92,
        49, 64, 78, 87, 103, 121, 120, 101,
        72, 92, 95, 98, 112, 100, 103,  99
    };
    for (int i = 0; i < 64; i++) {
        double q = (double)base[i] * qscale;
        qmat[i] = q < 2.0 ? 2.0 : q;
    }
}

static void gen_frame(int frame, int *src) {
    uint32_t rng = (uint32_t)(0x9e3779b9u ^ (uint32_t)(frame * 2654435761u + 1234567u));
    if (rng == 0) rng = 1u;
    int phase_x = (frame * 17) & 255;
    int phase_y = (frame * 29) & 255;

    for (int y = 0; y < IMG_H; y++) {
        for (int x = 0; x < IMG_W; x++) {
            rng = xorshift32(rng);
            int gx = ((x + phase_x) & 255);
            int gy = ((y + phase_y) & 255);
            /* Smooth gradient + low-frequency wave approximation */
            int base = (gx * 3 + gy * 2) / 5;
            int tx = ((x * 5 + frame * 11) & 63) - 32;
            int ty = ((y * 5 + frame * 7) & 63) - 32;
            int wave = (tx * tx + ty * ty) >> 4;
            int v = base + 36 - wave;
            /* Geometric sharp edge band in middle quadrant */
            if (x >= 64 && x < 192 && y >= 64 && y < 192) {
                int cx = ((x + frame * 3) >> 4) & 1;
                int cy = ((y + frame * 5) >> 4) & 1;
                v += (cx ^ cy) ? 28 : -24;
            }
            /* Fine PRNG texture [-7, +7] */
            int noise = (int)(rng % 15u) - 7;
            v += noise;
            src[y * IMG_W + x] = (int)clamp_i64((int64_t)v, 0, 255);
        }
    }
}

static void dct1d_8(const double *in, int in_stride, double *out, int out_stride) {
    double x0 = in[0 * in_stride];
    double x1 = in[1 * in_stride];
    double x2 = in[2 * in_stride];
    double x3 = in[3 * in_stride];
    double x4 = in[4 * in_stride];
    double x5 = in[5 * in_stride];
    double x6 = in[6 * in_stride];
    double x7 = in[7 * in_stride];

    double s0 = x0 + x7;
    double s1 = x1 + x6;
    double s2 = x2 + x5;
    double s3 = x3 + x4;

    double d0 = x0 - x7;
    double d1 = x1 - x6;
    double d2 = x2 - x5;
    double d3 = x3 - x4;

    double e0 = s0 + s3;
    double e1 = s1 + s2;
    double e2 = s0 - s3;
    double e3 = s1 - s2;

    out[0 * out_stride] = 0.5 * C4 * (e0 + e1);
    out[4 * out_stride] = 0.5 * C4 * (e0 - e1);
    out[2 * out_stride] = 0.5 * (C2 * e2 + S2 * e3);
    out[6 * out_stride] = 0.5 * (S2 * e2 - C2 * e3);

    out[1 * out_stride] = 0.5 * (C1 * d0 + C3 * d1 + C5 * d2 + C7 * d3);
    out[3 * out_stride] = 0.5 * (C3 * d0 - C7 * d1 - C1 * d2 - C5 * d3);
    out[5 * out_stride] = 0.5 * (C5 * d0 - C1 * d1 + C7 * d2 + C3 * d3);
    out[7 * out_stride] = 0.5 * (C7 * d0 - C5 * d1 + C3 * d2 - C1 * d3);
}

static void idct1d_8(const double *in, int in_stride, double *out, int out_stride) {
    double X0 = in[0 * in_stride];
    double X1 = in[1 * in_stride];
    double X2 = in[2 * in_stride];
    double X3 = in[3 * in_stride];
    double X4 = in[4 * in_stride];
    double X5 = in[5 * in_stride];
    double X6 = in[6 * in_stride];
    double X7 = in[7 * in_stride];

    double t0 = 0.5 * C4 * (X0 + X4);
    double t1 = 0.5 * C4 * (X0 - X4);
    double t2 = 0.5 * (C2 * X2 + S2 * X6);
    double t3 = 0.5 * (S2 * X2 - C2 * X6);

    double s0 = t0 + t2;
    double s3 = t0 - t2;
    double s1 = t1 + t3;
    double s2 = t1 - t3;

    double d0 = 0.5 * (C1 * X1 + C3 * X3 + C5 * X5 + C7 * X7);
    double d1 = 0.5 * (C3 * X1 - C7 * X3 - C1 * X5 - C5 * X7);
    double d2 = 0.5 * (C5 * X1 - C1 * X3 + C7 * X5 + C3 * X7);
    double d3 = 0.5 * (C7 * X1 - C5 * X3 + C3 * X5 - C1 * X7);

    out[0 * out_stride] = s0 + d0;
    out[7 * out_stride] = s0 - d0;
    out[1 * out_stride] = s1 + d1;
    out[6 * out_stride] = s1 - d1;
    out[2 * out_stride] = s2 + d2;
    out[5 * out_stride] = s2 - d2;
    out[3 * out_stride] = s3 + d3;
    out[4 * out_stride] = s3 - d3;
}

static inline int quant_deadzone(double c, double inv_q) {
    double a = c < 0.0 ? -c : c;
    double scaled = a * inv_q + DEADZONE;
    int m = (int)scaled;
    if (m == 0) return 0;
    int q = c < 0.0 ? -m : m;
    return (int)clamp_i64((int64_t)q, -1023, 1023);
}

static inline int zigzag_u(int v) {
    return v >= 0 ? (v * 2) : (-v * 2 - 1);
}

static inline int unzigzag_s(int u) {
    return (u & 1) == 0 ? (u >> 1) : -((u + 1) >> 1);
}

typedef struct {
    int *src;
    int *recon;
    int *qblocks;
    int *dec_blocks;
    int *syms;
    int *dec_syms;
    int *words;
    int *counts;
    int *freq;
    int *cum;
    int *slot_sym;
    int *zz;
    double *qmat;
    double *inv_qmat;
    double *blk;
    double *tmp;
} Work;

static void normalize_rans_table(const int *counts, int n_syms, int *freq, int *cum, int *slot_sym) {
    int sum = 0;
    int max_s = -1;
    int max_f = -1;
    for (int s = 0; s < ALPHA; s++) {
        if (counts[s] == 0) {
            freq[s] = 0;
        } else {
            int f = (int)(((int64_t)counts[s] * (int64_t)PROB_SCALE) / (int64_t)n_syms);
            if (f < 1) f = 1;
            freq[s] = f;
            sum += f;
            if (f > max_f) {
                max_f = f;
                max_s = s;
            }
        }
    }
    if (sum < PROB_SCALE && max_s >= 0) {
        freq[max_s] += (PROB_SCALE - sum);
    } else {
        while (sum > PROB_SCALE) {
            int best_s = -1;
            int best_f = 1;
            for (int s = 0; s < ALPHA; s++) {
                if (freq[s] > best_f) {
                    best_f = freq[s];
                    best_s = s;
                }
            }
            if (best_s < 0) break;
            int dec = sum - PROB_SCALE;
            int avail = freq[best_s] - 1;
            if (dec > avail) dec = avail;
            freq[best_s] -= dec;
            sum -= dec;
        }
    }
    int acc = 0;
    for (int s = 0; s < ALPHA; s++) {
        cum[s] = acc;
        int f = freq[s];
        for (int j = 0; j < f; j++) {
            slot_sym[acc + j] = s;
        }
        acc += f;
    }
    cum[ALPHA] = acc;
}

static int rans_encode(const int *syms, int n_syms, const int *freq, const int *cum, int *words) {
    int64_t state = RANS_L;
    int n_words = 0;
    for (int i = n_syms - 1; i >= 0; i--) {
        int s = syms[i];
        int64_t f = (int64_t)freq[s];
        int64_t c = (int64_t)cum[s];
        int64_t x_max = 1048576LL * f;
        while (state >= x_max) {
            words[n_words++] = (int)(state & 65535LL);
            state >>= 16;
        }
        int64_t q = state / f;
        int64_t r = state - q * f;
        state = q * (int64_t)PROB_SCALE + c + r;
    }
    words[n_words++] = (int)(state & 65535LL);
    words[n_words++] = (int)((state >> 16) & 65535LL);
    return n_words;
}

static int rans_decode(const int *words, int n_words, int n_syms,
                       const int *freq, const int *cum, const int *slot_sym, int *dec_syms) {
    int pos = n_words;
    int64_t hi = (int64_t)words[--pos];
    int64_t lo = (int64_t)words[--pos];
    int64_t state = (hi << 16) | lo;
    for (int i = 0; i < n_syms; i++) {
        int slot = (int)(state & 4095LL);
        int s = slot_sym[slot];
        dec_syms[i] = s;
        state = (int64_t)freq[s] * (state >> 12) + (int64_t)(slot - cum[s]);
        while (state < RANS_L && pos > 0) {
            int64_t w = (int64_t)words[--pos];
            state = (state << 16) | w;
        }
    }
    return (state == RANS_L && pos == 0) ? 0 : 1;
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        long v = strtol(argv[1], NULL, 10);
        if (v > 0 && v <= 1000000) scale = (int)v;
    }
    int frames = 6 * scale;

    Work w;
    w.src = (int *)calloc(N_PIX, sizeof(int));
    w.recon = (int *)calloc(N_PIX, sizeof(int));
    w.qblocks = (int *)calloc(N_BLOCKS * BLK_SZ, sizeof(int));
    w.dec_blocks = (int *)calloc(N_BLOCKS * BLK_SZ, sizeof(int));
    w.syms = (int *)calloc(MAX_SYMS, sizeof(int));
    w.dec_syms = (int *)calloc(MAX_SYMS, sizeof(int));
    w.words = (int *)calloc(MAX_WORDS, sizeof(int));
    w.counts = (int *)calloc(ALPHA, sizeof(int));
    w.freq = (int *)calloc(ALPHA, sizeof(int));
    w.cum = (int *)calloc(ALPHA + 1, sizeof(int));
    w.slot_sym = (int *)calloc(PROB_SCALE, sizeof(int));
    w.zz = (int *)calloc(BLK_SZ, sizeof(int));
    w.qmat = (double *)calloc(BLK_SZ, sizeof(double));
    w.inv_qmat = (double *)calloc(BLK_SZ, sizeof(double));
    w.blk = (double *)calloc(BLK_SZ, sizeof(double));
    w.tmp = (double *)calloc(BLK_SZ, sizeof(double));

    build_zigzag(w.zz);

    int64_t total_syms = 0;
    int64_t total_words = 0;
    int64_t total_nz = 0;
    int64_t total_eob = 0;
    int64_t total_esc = 0;
    int64_t total_mismatches = 0;
    int64_t total_sad = 0;
    int64_t total_sse = 0;
    uint64_t coeff_fnv = 14695981039346656037ULL;
    uint64_t rans_fnv = 14695981039346656037ULL;
    uint64_t recon_fnv = 14695981039346656037ULL;

    for (int f = 0; f < frames; f++) {
        double qscale = 0.65 + 0.15 * (double)(f % 4);
        build_qmat(w.qmat, qscale);
        for (int i = 0; i < BLK_SZ; i++) w.inv_qmat[i] = 1.0 / w.qmat[i];

        gen_frame(f, w.src);

        /* Forward 8x8 2D DCT + Zigzag Deadzone Quantization + Tokenization */
        for (int s = 0; s < ALPHA; s++) w.counts[s] = 0;
        int n_syms = 0;
        int prev_dc = 0;

        for (int by = 0; by < N_BY; by++) {
            for (int bx = 0; bx < N_BX; bx++) {
                int bid = by * N_BX + bx;
                int base_y = by * BLK_W;
                int base_x = bx * BLK_W;

                for (int r = 0; r < BLK_W; r++) {
                    int row_off = (base_y + r) * IMG_W + base_x;
                    for (int c = 0; c < BLK_W; c++) {
                        w.blk[r * BLK_W + c] = (double)(w.src[row_off + c] - 128);
                    }
                }
                for (int r = 0; r < BLK_W; r++) {
                    dct1d_8(w.blk + r * BLK_W, 1, w.tmp + r * BLK_W, 1);
                }
                for (int c = 0; c < BLK_W; c++) {
                    dct1d_8(w.tmp + c, BLK_W, w.blk + c, BLK_W);
                }

                int *qb = w.qblocks + bid * BLK_SZ;
                int last_nz = 0;
                for (int k = 0; k < BLK_SZ; k++) {
                    int idx = w.zz[k];
                    int qv = quant_deadzone(w.blk[idx], w.inv_qmat[idx]);
                    qb[k] = qv;
                    coeff_fnv = fnv64_step(coeff_fnv, (int64_t)qv);
                    if (qv != 0) {
                        total_nz++;
                        if (k > 0) last_nz = k;
                    }
                }

                /* Emit DC differential symbol */
                int dc_diff = qb[0] - prev_dc;
                prev_dc = qb[0];
                int dc_u = zigzag_u(dc_diff);
                if (dc_u == 0) {
                    w.syms[n_syms++] = 0;
                    w.counts[0]++;
                } else if (dc_u <= 46) {
                    int sym = 16 + dc_u;
                    w.syms[n_syms++] = sym;
                    w.counts[sym]++;
                } else {
                    int hi = dc_u >> 6;
                    int lo = dc_u & 63;
                    w.syms[n_syms++] = 63;
                    w.syms[n_syms++] = hi;
                    w.syms[n_syms++] = lo;
                    w.counts[63]++;
                    w.counts[hi]++;
                    w.counts[lo]++;
                    total_esc++;
                }

                /* Emit AC zigzag zero-runs + values + EOB */
                int k = 1;
                while (k <= last_nz) {
                    int zrun = 0;
                    while (k <= last_nz && qb[k] == 0 && zrun < 16) {
                        zrun++;
                        k++;
                    }
                    if (zrun > 0) {
                        w.syms[n_syms++] = zrun;
                        w.counts[zrun]++;
                    } else {
                        int u = zigzag_u(qb[k]);
                        k++;
                        if (u <= 46) {
                            int sym = 16 + u;
                            w.syms[n_syms++] = sym;
                            w.counts[sym]++;
                        } else {
                            int hi = u >> 6;
                            int lo = u & 63;
                            w.syms[n_syms++] = 63;
                            w.syms[n_syms++] = hi;
                            w.syms[n_syms++] = lo;
                            w.counts[63]++;
                            w.counts[hi]++;
                            w.counts[lo]++;
                            total_esc++;
                        }
                    }
                }
                if (last_nz < 63) {
                    w.syms[n_syms++] = 0;
                    w.counts[0]++;
                    total_eob++;
                }
            }
        }

        /* rANS table normalization, encode, decode, and verify */
        normalize_rans_table(w.counts, n_syms, w.freq, w.cum, w.slot_sym);
        int n_words = rans_encode(w.syms, n_syms, w.freq, w.cum, w.words);
        int dec_err = rans_decode(w.words, n_words, n_syms, w.freq, w.cum, w.slot_sym, w.dec_syms);
        total_mismatches += dec_err;

        for (int i = 0; i < n_words; i++) {
            rans_fnv = fnv64_step(rans_fnv, (int64_t)w.words[i]);
        }
        for (int i = 0; i < n_syms; i++) {
            if (w.dec_syms[i] != w.syms[i]) total_mismatches++;
        }
        total_syms += n_syms;
        total_words += n_words;

        /* Untokenize decoded symbols -> Dequantize -> Inverse Zigzag -> 8x8 2D IDCT */
        int sp = 0;
        int dec_prev_dc = 0;
        for (int by = 0; by < N_BY; by++) {
            for (int bx = 0; bx < N_BX; bx++) {
                int bid = by * N_BX + bx;
                int *db = w.dec_blocks + bid * BLK_SZ;
                for (int k = 0; k < BLK_SZ; k++) db[k] = 0;

                int s0 = w.dec_syms[sp++];
                int dc_u = 0;
                if (s0 == 0) {
                    dc_u = 0;
                } else if (s0 <= 62) {
                    dc_u = s0 - 16;
                } else {
                    int hi = w.dec_syms[sp++];
                    int lo = w.dec_syms[sp++];
                    dc_u = (hi << 6) | lo;
                }
                int dc_val = dec_prev_dc + unzigzag_s(dc_u);
                dec_prev_dc = dc_val;
                db[0] = dc_val;

                int k = 1;
                while (k < BLK_SZ) {
                    int s = w.dec_syms[sp++];
                    if (s == 0) {
                        break;
                    } else if (s <= 16) {
                        k += s;
                    } else if (s <= 62) {
                        db[k] = unzigzag_s(s - 16);
                        k++;
                    } else {
                        int hi = w.dec_syms[sp++];
                        int lo = w.dec_syms[sp++];
                        db[k] = unzigzag_s((hi << 6) | lo);
                        k++;
                    }
                }

                for (int i = 0; i < BLK_SZ; i++) {
                    int idx = w.zz[i];
                    w.blk[idx] = (double)db[i] * w.qmat[idx];
                }
                for (int r = 0; r < BLK_W; r++) {
                    idct1d_8(w.blk + r * BLK_W, 1, w.tmp + r * BLK_W, 1);
                }
                for (int c = 0; c < BLK_W; c++) {
                    idct1d_8(w.tmp + c, BLK_W, w.blk + c, BLK_W);
                }

                int base_y = by * BLK_W;
                int base_x = bx * BLK_W;
                for (int r = 0; r < BLK_W; r++) {
                    int row_off = (base_y + r) * IMG_W + base_x;
                    for (int c = 0; c < BLK_W; c++) {
                        int rv = (int)clamp_i64(ri64(w.blk[r * BLK_W + c] + 128.0), 0, 255);
                        w.recon[row_off + c] = rv;
                        int diff = rv - w.src[row_off + c];
                        total_sad += diff < 0 ? -diff : diff;
                        total_sse += (int64_t)diff * (int64_t)diff;
                    }
                }
            }
        }
        if (sp != n_syms) total_mismatches++;

        for (int p = 0; p < N_PIX; p++) {
            recon_fnv = fnv64_step(recon_fnv, (int64_t)w.recon[p]);
        }
    }

    int64_t total_px = (int64_t)frames * (int64_t)N_PIX;
    int64_t total_bytes = total_words * 2;
    int64_t bpp_e4 = ri64(((double)(total_bytes * 8) * 10000.0) / (double)total_px);
    int64_t mse_e4 = ri64(((double)total_sse * 10000.0) / (double)total_px);

    printf("image_dct8_quant_rans scale=%d res=%dx%d blk=%dx%d frames=%d blocks=%d alpha=%d prob_bits=%d\n",
           scale, IMG_W, IMG_H, BLK_W, BLK_W, frames, frames * N_BLOCKS, ALPHA, PROB_BITS);
    printf("stats nz_coeffs=%lld syms=%lld rans_words=%lld rans_bytes=%lld eob=%lld esc=%lld mismatches=%lld\n",
           (long long)total_nz, (long long)total_syms, (long long)total_words,
           (long long)total_bytes, (long long)total_eob, (long long)total_esc,
           (long long)total_mismatches);
    printf("quality sad=%lld sse=%lld mse_e4=%lld bpp_e4=%lld\n",
           (long long)total_sad, (long long)total_sse, (long long)mse_e4, (long long)bpp_e4);
    printf("result coeff_fnv64=%016llx rans_fnv64=%016llx recon_fnv64=%016llx\n",
           (unsigned long long)coeff_fnv, (unsigned long long)rans_fnv, (unsigned long long)recon_fnv);

    free(w.src);
    free(w.recon);
    free(w.qblocks);
    free(w.dec_blocks);
    free(w.syms);
    free(w.dec_syms);
    free(w.words);
    free(w.counts);
    free(w.freq);
    free(w.cum);
    free(w.slot_sym);
    free(w.zz);
    free(w.qmat);
    free(w.inv_qmat);
    free(w.blk);
    free(w.tmp);
    return 0;
}
