/*
 * Deterministic Radix-4 2D FFT Overlap-Add Spectral Convolution Benchmark (C99).
 *
 * Processes N_PASSES streaming passes of 16 frames each on a 64x64 complex grid:
 *   - 48x48 active complex input tile zero-padded to 64x64 per frame
 *   - 17x17 complex Gabor bandpass FIR kernel (48 + 17 - 1 = 64 exact linear conv)
 *   - Pure 3-stage 64-point Radix-4 DIT FFT along rows and columns using a
 *     precomputed deterministic trigonometric LUT (zero libm sin/cos)
 *   - Pointwise 2D spectral convolution and per-bin spectral power accumulation
 *   - Inverse 2D Radix-4 FFT + streaming 16x64 row-wise overlap-add synthesis
 *   - Emits deterministic energy_e6, peak_bin, and 64-bit FNV-1a digest
 *
 * Uses strict IEEE-754 double arithmetic (compile with -ffp-contract=off) for
 * 100% bit-exact parity with benchmarks/c_vs_zed/dsp/fft_radix4_convolve.zed.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define GRID_N 64
#define GRID_SZ 4096
#define BLK_N 48
#define OVL_N 16
#define OVL_SZ 1024
#define KER_N 17
#define N_FRAMES 16
#define N_PASSES 64

#define PI_D 3.14159265358979323846
#define TWO_PI_D 6.28318530717958647692
#define HALF_PI_D 1.57079632679489661923

typedef struct {
    int64_t hi;
    int64_t lo;
} Hash64;

typedef struct {
    double tw_re[GRID_N];
    double tw_im[GRID_N];
    int64_t rev4[GRID_N];
    double ker_re[GRID_SZ];
    double ker_im[GRID_SZ];
} Tables;

static int64_t round_i64(double v) {
    return (int64_t)(v >= 0.0 ? v + 0.5 : v - 0.5);
}

static int64_t floor_i64(double v) {
    int64_t k = (int64_t)v;
    return ((double)k > v) ? (k - 1) : k;
}

static double wrap_pi(double x) {
    int64_t q = floor_i64((x + PI_D) / TWO_PI_D);
    return x - (double)q * TWO_PI_D;
}

static double sin_a(double x) {
    double r = wrap_pi(x);
    double u = (r > HALF_PI_D) ? (PI_D - r) : ((r < 0.0 - HALF_PI_D) ? (0.0 - PI_D - r) : r);
    double u2 = u * u;
    double p1 = 1.0 / 6227020800.0;
    double p2 = (0.0 - 1.0) / 39916800.0 + u2 * p1;
    double p3 = 1.0 / 362880.0 + u2 * p2;
    double p4 = (0.0 - 1.0) / 5040.0 + u2 * p3;
    double p5 = 1.0 / 120.0 + u2 * p4;
    double p6 = (0.0 - 1.0) / 6.0 + u2 * p5;
    return u * (1.0 + u2 * p6);
}

static double cos_a(double x) {
    return sin_a(x + HALF_PI_D);
}

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static Hash64 fnv64_init(void) {
    Hash64 h;
    h.hi = 3421674724LL;
    h.lo = 2216829733LL;
    return h;
}

static Hash64 fnv64_byte(Hash64 h, int64_t b) {
    int64_t xlo = h.lo ^ (b & 255LL);
    int64_t plo = xlo * 435LL;
    int64_t nhi = (h.hi * 435LL + (xlo & 16777215LL) * 256LL + (plo >> 32)) & 4294967295LL;
    Hash64 out;
    out.hi = nhi;
    out.lo = plo & 4294967295LL;
    return out;
}

static Hash64 fnv64_i64(Hash64 h, int64_t v) {
    for (int k = 0; k < 8; k++) {
        h = fnv64_byte(h, (v >> (k * 8)) & 255LL);
    }
    return h;
}

static void fft1d_radix4(double *re, double *im, int64_t base, int64_t stride, const Tables *tb) {
    for (int64_t i = 0; i < GRID_N; i++) {
        int64_t j = tb->rev4[i];
        if (i < j) {
            int64_t pi = base + i * stride;
            int64_t pj = base + j * stride;
            double tr = re[pi];
            double ti = im[pi];
            re[pi] = re[pj];
            im[pi] = im[pj];
            re[pj] = tr;
            im[pj] = ti;
        }
    }
    int64_t m = 1;
    int64_t tw_stride = 16;
    for (int stage = 0; stage < 3; stage++) {
        int64_t step = m * 4;
        for (int64_t g = 0; g < GRID_N; g += step) {
            for (int64_t j = 0; j < m; j++) {
                int64_t k1 = j * tw_stride;
                int64_t k2 = k1 * 2;
                int64_t k3 = k1 * 3;
                int64_t i0 = base + (g + j) * stride;
                int64_t i1 = i0 + m * stride;
                int64_t i2 = i1 + m * stride;
                int64_t i3 = i2 + m * stride;

                double x0r = re[i0];
                double x0i = im[i0];

                double w1r = tb->tw_re[k1];
                double w1i = tb->tw_im[k1];
                double a1r = re[i1];
                double a1i = im[i1];
                double x1r = a1r * w1r - a1i * w1i;
                double x1i = a1r * w1i + a1i * w1r;

                double w2r = tb->tw_re[k2];
                double w2i = tb->tw_im[k2];
                double a2r = re[i2];
                double a2i = im[i2];
                double x2r = a2r * w2r - a2i * w2i;
                double x2i = a2r * w2i + a2i * w2r;

                double w3r = tb->tw_re[k3];
                double w3i = tb->tw_im[k3];
                double a3r = re[i3];
                double a3i = im[i3];
                double x3r = a3r * w3r - a3i * w3i;
                double x3i = a3r * w3i + a3i * w3r;

                double t0r = x0r + x2r;
                double t0i = x0i + x2i;
                double t1r = x0r - x2r;
                double t1i = x0i - x2i;
                double t2r = x1r + x3r;
                double t2i = x1i + x3i;
                double t3r = x1r - x3r;
                double t3i = x1i - x3i;

                re[i0] = t0r + t2r;
                im[i0] = t0i + t2i;
                re[i1] = t1r + t3i;
                im[i1] = t1i - t3r;
                re[i2] = t0r - t2r;
                im[i2] = t0i - t2i;
                re[i3] = t1r - t3i;
                im[i3] = t1i + t3r;
            }
        }
        m = step;
        tw_stride = tw_stride / 4;
    }
}

static void fft2d_radix4(double *re, double *im, const Tables *tb) {
    for (int64_t r = 0; r < GRID_N; r++) {
        fft1d_radix4(re, im, r * GRID_N, 1, tb);
    }
    for (int64_t c = 0; c < GRID_N; c++) {
        fft1d_radix4(re, im, c, GRID_N, tb);
    }
}

static void ifft2d_radix4(double *re, double *im, const Tables *tb) {
    for (int64_t i = 0; i < GRID_SZ; i++) {
        im[i] = 0.0 - im[i];
    }
    fft2d_radix4(re, im, tb);
    double inv_sz = 1.0 / (double)GRID_SZ;
    for (int64_t i = 0; i < GRID_SZ; i++) {
        re[i] = re[i] * inv_sz;
        im[i] = (0.0 - im[i]) * inv_sz;
    }
}

static void build_tables(Tables *tb) {
    for (int64_t k = 0; k < GRID_N; k++) {
        double ang = (0.0 - TWO_PI_D) * (double)k / (double)GRID_N;
        tb->tw_re[k] = cos_a(ang);
        tb->tw_im[k] = sin_a(ang);
        int64_t d0 = k & 3;
        int64_t d1 = (k >> 2) & 3;
        int64_t d2 = (k >> 4) & 3;
        tb->rev4[k] = d0 * 16 + d1 * 4 + d2;
    }
    for (int64_t i = 0; i < GRID_SZ; i++) {
        tb->ker_re[i] = 0.0;
        tb->ker_im[i] = 0.0;
    }
    double norm = 0.0;
    for (int64_t r = 0; r < KER_N; r++) {
        double wr = 0.5 * (1.0 - cos_a(TWO_PI_D * (double)r / (double)(KER_N - 1)));
        double dr = (double)(r - 8);
        for (int64_t c = 0; c < KER_N; c++) {
            double wc = 0.5 * (1.0 - cos_a(TWO_PI_D * (double)c / (double)(KER_N - 1)));
            double dc = (double)(c - 8);
            double env = wr * wc / (1.0 + 0.08 * (dr * dr + dc * dc));
            double ph = 0.45 * dr + 0.30 * dc;
            double kr = env * cos_a(ph);
            double ki = env * sin_a(ph);
            tb->ker_re[r * GRID_N + c] = kr;
            tb->ker_im[r * GRID_N + c] = ki;
            norm = norm + env;
        }
    }
    double inv_norm = 1.0 / norm;
    for (int64_t r = 0; r < KER_N; r++) {
        for (int64_t c = 0; c < KER_N; c++) {
            int64_t idx = r * GRID_N + c;
            tb->ker_re[idx] = tb->ker_re[idx] * inv_norm;
            tb->ker_im[idx] = tb->ker_im[idx] * inv_norm;
        }
    }
    fft2d_radix4(tb->ker_re, tb->ker_im, tb);
}

int main(void) {
    Tables *tb = (Tables *)malloc(sizeof(Tables));
    double *buf_re = (double *)malloc(GRID_SZ * sizeof(double));
    double *buf_im = (double *)malloc(GRID_SZ * sizeof(double));
    double *ola_re = (double *)malloc(OVL_SZ * sizeof(double));
    double *ola_im = (double *)malloc(OVL_SZ * sizeof(double));
    double *bin_pow = (double *)malloc(GRID_SZ * sizeof(double));
    if (!tb || !buf_re || !buf_im || !ola_re || !ola_im || !bin_pow) {
        return 1;
    }

    build_tables(tb);
    for (int64_t i = 0; i < GRID_SZ; i++) {
        bin_pow[i] = 0.0;
    }

    double total_energy = 0.0;
    Hash64 h = fnv64_init();

    for (int64_t p = 0; p < N_PASSES; p++) {
        for (int64_t i = 0; i < OVL_SZ; i++) {
            ola_re[i] = 0.0;
            ola_im[i] = 0.0;
        }
        int64_t seed = 135792468LL + p * 7919LL;
        for (int64_t f = 0; f < N_FRAMES; f++) {
            for (int64_t i = 0; i < GRID_SZ; i++) {
                buf_re[i] = 0.0;
                buf_im[i] = 0.0;
            }
            for (int64_t r = 0; r < BLK_N; r++) {
                int64_t row_off = r * GRID_N;
                for (int64_t c = 0; c < BLK_N; c++) {
                    seed = lcg_next(seed);
                    int64_t idx1 = (r * 5 + c * 9 + f * 3 + p) & 63;
                    int64_t idx2 = (r * 13 + c * 7 + f * 5 + p * 3) & 63;
                    double noise = ((double)(seed & 65535LL) / 32768.0 - 1.0) * 0.15;
                    buf_re[row_off + c] = 0.65 * tb->tw_re[idx1] + 0.35 * tb->tw_re[idx2] + noise;
                    buf_im[row_off + c] = 0.65 * tb->tw_im[idx1] - 0.35 * tb->tw_im[idx2] + 0.5 * noise;
                }
            }

            fft2d_radix4(buf_re, buf_im, tb);

            for (int64_t i = 0; i < GRID_SZ; i++) {
                double xr = buf_re[i];
                double xi = buf_im[i];
                double kr = tb->ker_re[i];
                double ki = tb->ker_im[i];
                double yr = xr * kr - xi * ki;
                double yi = xr * ki + xi * kr;
                buf_re[i] = yr;
                buf_im[i] = yi;
                bin_pow[i] = bin_pow[i] + yr * yr + yi * yi;
            }

            ifft2d_radix4(buf_re, buf_im, tb);

            for (int64_t r = 0; r < BLK_N; r++) {
                int64_t row_off = r * GRID_N;
                for (int64_t c = 0; c < GRID_N; c++) {
                    int64_t idx = row_off + c;
                    double yr = (r < OVL_N) ? (buf_re[idx] + ola_re[idx]) : buf_re[idx];
                    double yi = (r < OVL_N) ? (buf_im[idx] + ola_im[idx]) : buf_im[idx];
                    total_energy = total_energy + yr * yr + yi * yi;
                    if ((idx & 15) == 0) {
                        h = fnv64_i64(h, round_i64(yr * 100000.0));
                        h = fnv64_i64(h, round_i64(yi * 100000.0));
                    }
                }
            }

            for (int64_t r = 0; r < OVL_N; r++) {
                int64_t dst_off = r * GRID_N;
                int64_t src_off = (r + BLK_N) * GRID_N;
                for (int64_t c = 0; c < GRID_N; c++) {
                    ola_re[dst_off + c] = buf_re[src_off + c];
                    ola_im[dst_off + c] = buf_im[src_off + c];
                }
            }
        }

        for (int64_t i = 0; i < OVL_SZ; i++) {
            double yr = ola_re[i];
            double yi = ola_im[i];
            total_energy = total_energy + yr * yr + yi * yi;
            if ((i & 15) == 0) {
                h = fnv64_i64(h, round_i64(yr * 100000.0));
                h = fnv64_i64(h, round_i64(yi * 100000.0));
            }
        }
    }

    int64_t peak_bin = 0;
    double peak_val = bin_pow[0];
    for (int64_t i = 1; i < GRID_SZ; i++) {
        if (bin_pow[i] > peak_val) {
            peak_val = bin_pow[i];
            peak_bin = i;
        }
    }

    int64_t energy_e6 = round_i64(total_energy * 1000000.0);
    h = fnv64_i64(h, energy_e6);
    h = fnv64_i64(h, peak_bin);
    h = fnv64_i64(h, round_i64(peak_val * 1000.0));

    printf(
        "fft_radix4_convolve grid=64x64 frames=%d passes=%d energy_e6=%lld peak_bin=%lld fnv64=%08x%08x\n",
        N_FRAMES,
        N_PASSES,
        (long long)energy_e6,
        (long long)peak_bin,
        (unsigned int)h.hi,
        (unsigned int)h.lo
    );

    free(bin_pow);
    free(ola_im);
    free(ola_re);
    free(buf_im);
    free(buf_re);
    free(tb);
    return 0;
}
