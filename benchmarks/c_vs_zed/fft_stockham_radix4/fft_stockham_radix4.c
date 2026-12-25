/*
 * Deterministic Radix-4 + Radix-2 Stockham Auto-Sort 1D Complex FFT
 * and Overlap-Add Spectral Convolution Benchmark (C99 Reference).
 *
 * Workload:
 *   - N = 2048 Stockham auto-sort complex FFT (5 radix-4 stages + 1 radix-2 stage)
 *   - 513-tap Blackman-windowed complex bandpass FIR kernel (unit L2 energy)
 *   - Overlap-add linear convolution (block_len = 1536, overlap = 512)
 *   - Per-block forward and inverse Parseval energy conservation checks
 *   - Deterministic 64-bit FNV-1a digest over all quantized complex outputs
 *     and exact IEEE-754 double bit patterns of per-block Parseval energies
 *
 * Compile:
 *   gcc -std=c99 -O3 -march=native -ffp-contract=off -Wall -Wextra -Werror \
 *       fft_stockham_radix4.c -o c_bin -lm
 */

#include <inttypes.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    FFT_N = 2048,
    FILT_LEN = 513,
    BLOCK_LEN = 1536,
    OVERLAP = 512,
    BASE_BLOCKS = 32,
    LCG_INIT = 1337421,
    LCG_MASK = 2147483647,
    LCG_MUL = 1103515245,
    LCG_INC = 12345
};

static const double PI_VAL = 3.14159265358979323846;
static const double TWO_PI = 6.28318530717958647692;
static const double PARSEVAL_TOL = 1.0e-11;
static const double ENERGY_FLOOR = 1.0e-30;
static const double QUANT_SCALE = 1048576.0;

static double abs_f64(double x) {
    return x < 0.0 ? (0.0 - x) : x;
}

static double max_f64(double a, double b) {
    return a > b ? a : b;
}

static double clamp_f64(double x, double lo, double hi) {
    if (x < lo) return lo;
    if (x > hi) return hi;
    return x;
}

static int64_t floor_i64(double x) {
    int64_t k = (int64_t)x;
    return ((double)k > x) ? (k - 1) : k;
}

static int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? (x + 0.5) : (x - 0.5));
}

static double trig_t(double x, int is_sin) {
    int64_t k = floor_i64((x + PI_VAL) / TWO_PI);
    double r = x - (double)k * TWO_PI;
    double r2 = r * r;
    double term = is_sin ? r : 1.0;
    double sum = term;
    for (int i = 1; i <= 16; i++) {
        int denom = is_sin ? (2 * i * (2 * i + 1)) : ((2 * i - 1) * (2 * i));
        term = term * (0.0 - r2) / (double)denom;
        sum = sum + term;
    }
    return sum;
}

static int64_t lcg_next(int64_t s) {
    return ((s & (int64_t)LCG_MASK) * (int64_t)LCG_MUL + (int64_t)LCG_INC) & (int64_t)LCG_MASK;
}

static uint64_t fnv64_byte(uint64_t h, uint32_t b) {
    return (h ^ (uint64_t)(b & 255u)) * UINT64_C(1099511628211);
}

static uint64_t fnv64_u32(uint64_t h, uint32_t v) {
    h = fnv64_byte(h, v);
    h = fnv64_byte(h, v >> 8);
    h = fnv64_byte(h, v >> 16);
    return fnv64_byte(h, v >> 24);
}

static uint64_t fnv64_f64(uint64_t h, double x) {
    double v = (x == 0.0) ? 0.0 : x;
    uint64_t bits = 0;
    memcpy(&bits, &v, sizeof(bits));
    h = fnv64_u32(h, (uint32_t)(bits & UINT64_C(0xffffffff)));
    return fnv64_u32(h, (uint32_t)(bits >> 32));
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || s[0] == '\0') return def_val;
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        unsigned char c = (unsigned char)s[i];
        if (c < '0' || c > '9' || acc > 1000000) return def_val;
        acc = acc * 10 + (int64_t)(c - '0');
    }
    return (acc > 0 && acc <= 1000000) ? (int)acc : def_val;
}

static void stockham_radix4_stage(
    const double *src_re,
    const double *src_im,
    double *dst_re,
    double *dst_im,
    const double *tw_re,
    const double *tw_im,
    int s,
    int m,
    double sign
) {
    int m4 = m / 4;
    int m2 = m4 * 2;
    int m3 = m4 * 3;
    for (int k = 0; k < s; k++) {
        int idx1 = k * m4;
        double w1r = tw_re[idx1];
        double w1i = sign * tw_im[idx1];
        double w2r = tw_re[idx1 * 2];
        double w2i = sign * tw_im[idx1 * 2];
        double w3r = tw_re[idx1 * 3];
        double w3i = sign * tw_im[idx1 * 3];
        int in_base = k * m;
        int out0 = k * m4;
        int out1 = (k + s) * m4;
        int out2 = (k + 2 * s) * m4;
        int out3 = (k + 3 * s) * m4;
        for (int j = 0; j < m4; j++) {
            int p0 = in_base + j;
            double x0r = src_re[p0];
            double x0i = src_im[p0];
            double x1r = src_re[p0 + m4];
            double x1i = src_im[p0 + m4];
            double x2r = src_re[p0 + m2];
            double x2i = src_im[p0 + m2];
            double x3r = src_re[p0 + m3];
            double x3i = src_im[p0 + m3];

            double u1r = x1r * w1r - x1i * w1i;
            double u1i = x1r * w1i + x1i * w1r;
            double u2r = x2r * w2r - x2i * w2i;
            double u2i = x2r * w2i + x2i * w2r;
            double u3r = x3r * w3r - x3i * w3i;
            double u3i = x3r * w3i + x3i * w3r;

            double t0r = x0r + u2r;
            double t0i = x0i + u2i;
            double t1r = x0r - u2r;
            double t1i = x0i - u2i;
            double t2r = u1r + u3r;
            double t2i = u1i + u3i;
            double st3r = sign * (u1r - u3r);
            double st3i = sign * (u1i - u3i);

            dst_re[out0 + j] = t0r + t2r;
            dst_im[out0 + j] = t0i + t2i;
            dst_re[out1 + j] = t1r - st3i;
            dst_im[out1 + j] = t1i + st3r;
            dst_re[out2 + j] = t0r - t2r;
            dst_im[out2 + j] = t0i - t2i;
            dst_re[out3 + j] = t1r + st3i;
            dst_im[out3 + j] = t1i - st3r;
        }
    }
}

static void stockham_radix2_stage(
    const double *src_re,
    const double *src_im,
    double *dst_re,
    double *dst_im,
    const double *tw_re,
    const double *tw_im,
    int s,
    int m,
    double sign
) {
    int m2 = m / 2;
    for (int k = 0; k < s; k++) {
        int idx = k * m2;
        double wr = tw_re[idx];
        double wi = sign * tw_im[idx];
        int in_base = k * m;
        int out0 = k * m2;
        int out1 = (k + s) * m2;
        for (int j = 0; j < m2; j++) {
            int p0 = in_base + j;
            double x0r = src_re[p0];
            double x0i = src_im[p0];
            double x1r = src_re[p0 + m2];
            double x1i = src_im[p0 + m2];
            double u1r = x1r * wr - x1i * wi;
            double u1i = x1r * wi + x1i * wr;
            dst_re[out0 + j] = x0r + u1r;
            dst_im[out0 + j] = x0i + u1i;
            dst_re[out1 + j] = x0r - u1r;
            dst_im[out1 + j] = x0i - u1i;
        }
    }
}

static void stockham_fft_2048(
    double *a_re,
    double *a_im,
    double *b_re,
    double *b_im,
    const double *tw_re,
    const double *tw_im,
    double sign
) {
    /* 5 radix-4 stages + 1 radix-2 stage = 6 stages (even -> result returns in a_re/a_im). */
    stockham_radix4_stage(a_re, a_im, b_re, b_im, tw_re, tw_im, 1, 2048, sign);
    stockham_radix4_stage(b_re, b_im, a_re, a_im, tw_re, tw_im, 4, 512, sign);
    stockham_radix4_stage(a_re, a_im, b_re, b_im, tw_re, tw_im, 16, 128, sign);
    stockham_radix4_stage(b_re, b_im, a_re, a_im, tw_re, tw_im, 64, 32, sign);
    stockham_radix4_stage(a_re, a_im, b_re, b_im, tw_re, tw_im, 256, 8, sign);
    stockham_radix2_stage(b_re, b_im, a_re, a_im, tw_re, tw_im, 1024, 2, sign);
}

static void build_tables(
    double *tw_re,
    double *tw_im,
    double *filt_re,
    double *filt_im,
    double *tmp_re,
    double *tmp_im
) {
    double inv_n = 1.0 / (double)FFT_N;
    for (int k = 0; k < FFT_N; k++) {
        double ang = TWO_PI * (double)k * inv_n;
        tw_re[k] = trig_t(ang, 0);
        tw_im[k] = trig_t(ang, 1);
        filt_re[k] = 0.0;
        filt_im[k] = 0.0;
    }
    int half = (FILT_LEN - 1) / 2;
    double inv_lm1 = 1.0 / (double)(FILT_LEN - 1);
    double w0 = TWO_PI * 0.125;
    double energy = 0.0;
    for (int n = 0; n < FILT_LEN; n++) {
        double a = TWO_PI * (double)n * inv_lm1;
        double win = 0.42 - 0.5 * trig_t(a, 0) + 0.08 * trig_t(2.0 * a, 0);
        int d = n - half;
        double sinc = (d == 0) ? 0.36 : (trig_t(TWO_PI * 0.18 * (double)d, 1) / (PI_VAL * (double)d));
        double env = win * sinc;
        double hr = env * trig_t(w0 * (double)d, 0);
        double hi = env * trig_t(w0 * (double)d, 1);
        filt_re[n] = hr;
        filt_im[n] = hi;
        energy = energy + hr * hr + hi * hi;
    }
    double norm = 1.0 / sqrt(energy);
    for (int n = 0; n < FILT_LEN; n++) {
        filt_re[n] = filt_re[n] * norm;
        filt_im[n] = filt_im[n] * norm;
    }
    stockham_fft_2048(filt_re, filt_im, tmp_re, tmp_im, tw_re, tw_im, -1.0);
}

static double complex_energy(const double *re, const double *im, int len) {
    double sum = 0.0;
    for (int i = 0; i < len; i++) {
        sum = sum + re[i] * re[i] + im[i] * im[i];
    }
    return sum;
}

static uint64_t hash_sample(uint64_t h, double re, double im) {
    int64_t qr = round_i64(clamp_f64(re, -4.0, 4.0) * QUANT_SCALE);
    int64_t qi = round_i64(clamp_f64(im, -4.0, 4.0) * QUANT_SCALE);
    h = fnv64_u32(h, (uint32_t)(qr & INT64_C(0xffffffff)));
    return fnv64_u32(h, (uint32_t)(qi & INT64_C(0xffffffff)));
}

int main(int argc, char **argv) {
    int scale = argc > 1 ? parse_pos_int(argv[1], 1) : 1;
    int n_blocks = BASE_BLOCKS * scale;
    int total_samples = n_blocks * BLOCK_LEN + OVERLAP;

    double tw_re[FFT_N];
    double tw_im[FFT_N];
    double filt_re[FFT_N];
    double filt_im[FFT_N];
    double a_re[FFT_N];
    double a_im[FFT_N];
    double b_re[FFT_N];
    double b_im[FFT_N];
    double ola_re[OVERLAP];
    double ola_im[OVERLAP];

    build_tables(tw_re, tw_im, filt_re, filt_im, b_re, b_im);
    for (int i = 0; i < OVERLAP; i++) {
        ola_re[i] = 0.0;
        ola_im[i] = 0.0;
    }

    int64_t lcg = LCG_INIT;
    double in_energy_total = 0.0;
    double out_energy_total = 0.0;
    double peak_sq = 0.0;
    double max_parseval_err = 0.0;
    int64_t parseval_fails = 0;
    uint64_t h = UINT64_C(14695981039346656037);
    double inv_n = 1.0 / (double)FFT_N;
    double inv_noise = 1.0 / 131072.0;

    for (int blk = 0; blk < n_blocks; blk++) {
        int base_g = blk * BLOCK_LEN;
        for (int i = 0; i < BLOCK_LEN; i++) {
            int g = base_g + i;
            int p1 = (g * 17) & (FFT_N - 1);
            int p2 = (g * 257 + blk * 13) & (FFT_N - 1);
            int p3 = (g * 701) & (FFT_N - 1);
            lcg = lcg_next(lcg);
            double nr = ((double)((lcg >> 15) & 32767) - 16384.0) * inv_noise;
            lcg = lcg_next(lcg);
            double ni = ((double)((lcg >> 15) & 32767) - 16384.0) * inv_noise;
            a_re[i] = 0.45 * tw_re[p1] + 0.55 * tw_re[p2] + 0.25 * tw_re[p3] + nr;
            a_im[i] = 0.45 * tw_im[p1] + 0.55 * tw_im[p2] - 0.25 * tw_im[p3] + ni;
        }
        for (int i = BLOCK_LEN; i < FFT_N; i++) {
            a_re[i] = 0.0;
            a_im[i] = 0.0;
        }

        double e_in = complex_energy(a_re, a_im, BLOCK_LEN);
        in_energy_total = in_energy_total + e_in;

        stockham_fft_2048(a_re, a_im, b_re, b_im, tw_re, tw_im, -1.0);
        double e_freq_in = complex_energy(a_re, a_im, FFT_N) * inv_n;
        double err_fwd = abs_f64(e_in - e_freq_in) / max_f64(e_in, ENERGY_FLOOR);

        double e_spec_raw = 0.0;
        for (int k = 0; k < FFT_N; k++) {
            double xr = a_re[k];
            double xi = a_im[k];
            double hr = filt_re[k];
            double hi = filt_im[k];
            double yr = xr * hr - xi * hi;
            double yi = xr * hi + xi * hr;
            a_re[k] = yr;
            a_im[k] = yi;
            e_spec_raw = e_spec_raw + yr * yr + yi * yi;
        }
        double e_spec_out = e_spec_raw * inv_n;

        stockham_fft_2048(a_re, a_im, b_re, b_im, tw_re, tw_im, 1.0);
        double e_time_out = 0.0;
        for (int i = 0; i < FFT_N; i++) {
            double yr = a_re[i] * inv_n;
            double yi = a_im[i] * inv_n;
            a_re[i] = yr;
            a_im[i] = yi;
            e_time_out = e_time_out + yr * yr + yi * yi;
        }
        double err_inv = abs_f64(e_spec_out - e_time_out) / max_f64(e_spec_out, ENERGY_FLOOR);

        max_parseval_err = max_f64(max_parseval_err, max_f64(err_fwd, err_inv));
        if (err_fwd > PARSEVAL_TOL) parseval_fails++;
        if (err_inv > PARSEVAL_TOL) parseval_fails++;

        h = fnv64_f64(fnv64_f64(fnv64_f64(fnv64_f64(h, e_in), e_freq_in), e_spec_out), e_time_out);

        for (int i = 0; i < BLOCK_LEN; i++) {
            double ore = (i < OVERLAP) ? (a_re[i] + ola_re[i]) : a_re[i];
            double oim = (i < OVERLAP) ? (a_im[i] + ola_im[i]) : a_im[i];
            double mag2 = ore * ore + oim * oim;
            out_energy_total = out_energy_total + mag2;
            peak_sq = max_f64(peak_sq, mag2);
            h = hash_sample(h, ore, oim);
        }
        for (int i = 0; i < OVERLAP; i++) {
            ola_re[i] = a_re[BLOCK_LEN + i];
            ola_im[i] = a_im[BLOCK_LEN + i];
        }
    }

    for (int i = 0; i < OVERLAP; i++) {
        double ore = ola_re[i];
        double oim = ola_im[i];
        double mag2 = ore * ore + oim * oim;
        out_energy_total = out_energy_total + mag2;
        peak_sq = max_f64(peak_sq, mag2);
        h = hash_sample(h, ore, oim);
    }

    int64_t in_e6 = round_i64(in_energy_total * 1.0e6);
    int64_t out_e6 = round_i64(out_energy_total * 1.0e6);
    int64_t peak_e6 = round_i64(sqrt(peak_sq) * 1.0e6);
    int64_t parseval_e15 = round_i64(max_parseval_err * 1.0e15);

    printf(
        "fft_stockham_radix4 scale=%d blocks=%d fft_n=%d filt_len=%d samples=%d\n"
        "result in_energy_e6=%" PRId64 " out_energy_e6=%" PRId64 " peak_e6=%" PRId64
        " max_parseval_e15=%" PRId64 " parseval_fails=%" PRId64 " fnv64=%016" PRIx64 "\n",
        scale, n_blocks, FFT_N, FILT_LEN, total_samples,
        in_e6, out_e6, peak_e6, parseval_e15, parseval_fails, h
    );
    return 0;
}
