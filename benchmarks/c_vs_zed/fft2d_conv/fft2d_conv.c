/* C99 (-O3 -march=native -ffp-contract=off) 2D Radix-2 FFT + Spectral Convolution Filter:
 * Synthesizes deterministic N x N frames, runs 2D forward Cooley-Tukey radix-2 FFT
 * (rows + in-place transpose + cols + transpose), multiplies by a Hermitian-symmetric
 * Gaussian-Laplacian phase-shifted spectral kernel, runs 2D inverse FFT, and verifies
 * Parseval energy conservation and real-output Hermiticity.
 */

#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

static const double PI = 3.14159265358979323846;
static const double TWO_PI = 6.28318530717958647692;
static const int64_t GRID_N = 128;

static int64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (int64_t)ts.tv_sec * 1000000000LL + (int64_t)ts.tv_nsec;
}

static double abs_f64(double x) {
    return (x < 0.0) ? (0.0 - x) : x;
}

static int64_t round_i64(double x) {
    return (x >= 0.0) ? (int64_t)(x + 0.5) : (int64_t)(x - 0.5);
}

static int64_t floor_i64(double x) {
    int64_t k = (int64_t)x;
    return ((double)k > x) ? (k - 1) : k;
}

static double wrap_pi(double x) {
    int64_t k = floor_i64((x + PI) / TWO_PI);
    return x - (double)k * TWO_PI;
}

/* Pure-arithmetic Taylor sin matching Pure-Zed bit-for-bit. */
static double sin_t(double x) {
    double r = wrap_pi(x);
    double r2 = r * r;
    double term = r;
    double sum = r;
    for (int64_t i = 1; i <= 16; i++) {
        term = term * (0.0 - r2) / (double)((2 * i) * (2 * i + 1));
        sum = sum + term;
    }
    return sum;
}

/* Pure-arithmetic Taylor cos matching Pure-Zed bit-for-bit. */
static double cos_t(double x) {
    double r = wrap_pi(x);
    double r2 = r * r;
    double term = 1.0;
    double sum = 1.0;
    for (int64_t i = 1; i <= 16; i++) {
        term = term * (0.0 - r2) / (double)((2 * i - 1) * (2 * i));
        sum = sum + term;
    }
    return sum;
}

/* Pure-arithmetic exp(-u) for u >= 0 via argument halving (u / 16) + 4 squarings. */
static double exp_neg(double u) {
    if (u <= 0.0) return 1.0;
    if (u > 64.0) return 0.0;
    double m = u * 0.0625;
    double term = 1.0;
    double sum = 1.0;
    for (int64_t i = 1; i <= 20; i++) {
        term = term * (0.0 - m) / (double)i;
        sum = sum + term;
    }
    double s1 = sum * sum;
    double s2 = s1 * s1;
    double s3 = s2 * s2;
    return s3 * s3;
}

/* Precomputes bit-reversal permutation indices for power-of-two length n. */
static void build_bitrev(int64_t *rev, int64_t n) {
    int64_t logn = 0;
    int64_t tmp = n;
    while (tmp > 1) {
        logn++;
        tmp >>= 1;
    }
    for (int64_t i = 0; i < n; i++) {
        int64_t x = i;
        int64_t r = 0;
        for (int64_t b = 0; b < logn; b++) {
            r = (r << 1) | (x & 1);
            x >>= 1;
        }
        rev[i] = r;
    }
}

/* Synthesizes deterministic real N x N image for a given frame and returns its energy. */
static double synth_tile(double *re, double *im, int64_t n, int64_t frame) {
    double inv_n = 1.0 / (double)n;
    double e_in = 0.0;
    for (int64_t y = 0; y < n; y++) {
        int64_t row = y * n;
        for (int64_t x = 0; x < n; x++) {
            double a1 = TWO_PI * (double)(3 * x + 5 * y + frame) * inv_n;
            double a2 = TWO_PI * (double)(7 * x - 4 * y + 2 * frame) * inv_n;
            double tex = (double)(((x * 17 + y * 31 + frame * 13 + 7) % 19) - 9) / 9.0;
            double val = sin_t(a1) + 0.5 * cos_t(a2) + 0.25 * tex;
            re[row + x] = val;
            im[row + x] = 0.0;
            e_in = e_in + val * val;
        }
    }
    return e_in;
}

/* Runs iterative radix-2 1D FFT on all n rows of an n x n complex grid. */
static void fft_rows(double *re, double *im, const int64_t *rev, int64_t n, double dir) {
    for (int64_t y = 0; y < n; y++) {
        int64_t base = y * n;
        for (int64_t i = 0; i < n; i++) {
            int64_t j = rev[i];
            if (i < j) {
                double tr = re[base + i];
                re[base + i] = re[base + j];
                re[base + j] = tr;
                double ti = im[base + i];
                im[base + i] = im[base + j];
                im[base + j] = ti;
            }
        }
        for (int64_t blen = 2; blen <= n; blen <<= 1) {
            int64_t half = blen >> 1;
            double ang = dir * TWO_PI / (double)blen;
            double wlen_r = cos_t(ang);
            double wlen_i = sin_t(ang);
            for (int64_t i = 0; i < n; i += blen) {
                double wr = 1.0;
                double wi = 0.0;
                for (int64_t k = 0; k < half; k++) {
                    int64_t p = base + i + k;
                    int64_t q = p + half;
                    double ur = re[p];
                    double ui = im[p];
                    double qr = re[q];
                    double qi = im[q];
                    double vr = qr * wr - qi * wi;
                    double vi = qr * wi + qi * wr;
                    re[p] = ur + vr;
                    im[p] = ui + vi;
                    re[q] = ur - vr;
                    im[q] = ui - vi;
                    double nwr = wr * wlen_r - wi * wlen_i;
                    double nwi = wr * wlen_i + wi * wlen_r;
                    wr = nwr;
                    wi = nwi;
                }
            }
        }
    }
}

/* In-place transpose of an n x n complex grid. */
static void transpose_2d(double *re, double *im, int64_t n) {
    for (int64_t y = 0; y < n; y++) {
        for (int64_t x = y + 1; x < n; x++) {
            int64_t a = y * n + x;
            int64_t b = x * n + y;
            double tr = re[a];
            re[a] = re[b];
            re[b] = tr;
            double ti = im[a];
            im[a] = im[b];
            im[b] = ti;
        }
    }
}

/* Executes 2D radix-2 FFT via rows -> transpose -> cols -> transpose. */
static void fft2d(double *re, double *im, const int64_t *rev, int64_t n, double dir) {
    fft_rows(re, im, rev, n, dir);
    transpose_2d(re, im, n);
    fft_rows(re, im, rev, n, dir);
    transpose_2d(re, im, n);
}

/* Multiplies 2D spectrum pointwise by a Hermitian-symmetric Gaussian-Laplacian kernel. */
static double apply_spectral_kernel(double *re, double *im, int64_t n, int64_t frame) {
    int64_t half = n >> 1;
    double inv_n = 1.0 / (double)n;
    double inv_n2 = inv_n * inv_n;
    double sigma2 = 18.0 + (double)(frame % 5) * 2.0;
    double e_spec = 0.0;
    for (int64_t ky = 0; ky < n; ky++) {
        int64_t fy = (ky <= half) ? ky : (ky - n);
        int64_t row = ky * n;
        for (int64_t kx = 0; kx < n; kx++) {
            int64_t fx = (kx <= half) ? kx : (kx - n);
            double r2 = (double)(fx * fx + fy * fy) * inv_n2;
            double gauss = exp_neg(r2 * sigma2);
            double lap = 1.0 + 2.0 * PI * PI * r2;
            double amp = gauss * lap;
            int64_t is_nyq = (ky == half || kx == half) ? 1 : 0;
            double kr = amp;
            double ki = 0.0;
            if (is_nyq == 0) {
                double ang = (0.0 - TWO_PI) * ((double)fx * 0.25 + (double)fy * 0.125) * inv_n;
                kr = amp * cos_t(ang);
                ki = amp * sin_t(ang);
            }
            int64_t idx = row + kx;
            double sr = re[idx];
            double si = im[idx];
            double nr = sr * kr - si * ki;
            double ni = sr * ki + si * kr;
            re[idx] = nr;
            im[idx] = ni;
            e_spec = e_spec + nr * nr + ni * ni;
        }
    }
    return e_spec;
}

typedef struct {
    int64_t pixel_chk;
    int64_t ein_chk;
    int64_t eout_chk;
    int64_t parseval_ok;
    int64_t herm_ok;
} FrameRes;

static FrameRes run_frame(double *re, double *im, const int64_t *rev, int64_t n, int64_t frame) {
    int64_t total = n * n;
    double inv_n2 = 1.0 / (double)total;
    double e_in = synth_tile(re, im, n, frame);
    fft2d(re, im, rev, n, -1.0);

    double e_freq = 0.0;
    for (int64_t i = 0; i < total; i++) {
        e_freq = e_freq + re[i] * re[i] + im[i] * im[i];
    }
    double fwd_err = abs_f64(e_freq * inv_n2 - e_in) / (e_in + 1.0e-30);

    double e_spec = apply_spectral_kernel(re, im, n, frame);
    fft2d(re, im, rev, n, 1.0);

    double wsum = 0.0;
    double e_out = 0.0;
    double max_im = 0.0;
    for (int64_t i = 0; i < total; i++) {
        double pr = re[i] * inv_n2;
        double pi_v = im[i] * inv_n2;
        re[i] = pr;
        im[i] = pi_v;
        wsum = wsum + pr * (double)((i % 97) + 1);
        e_out = e_out + pr * pr + pi_v * pi_v;
        double aim = abs_f64(pi_v);
        if (aim > max_im) max_im = aim;
    }
    double inv_err = abs_f64(e_out - e_spec * inv_n2) / (e_out + 1.0e-30);

    FrameRes res;
    res.pixel_chk = round_i64(wsum * 1000.0);
    res.ein_chk = round_i64(e_in * 1000.0);
    res.eout_chk = round_i64(e_out * 1000.0);
    res.parseval_ok = (fwd_err < 1.0e-11 && inv_err < 1.0e-11) ? 1 : 0;
    res.herm_ok = (max_im < 1.0e-11) ? 1 : 0;
    return res;
}

int main(int argc, char **argv) {
    int64_t frames = 1;
    if (argc > 1) {
        int v = atoi(argv[1]);
        if (v > 0) frames = (int64_t)v;
    }
    int64_t n = GRID_N;
    int64_t total = n * n;
    double *re = (double *)malloc((size_t)total * sizeof(double));
    double *im = (double *)malloc((size_t)total * sizeof(double));
    int64_t *rev = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    if (!re || !im || !rev) {
        free(re);
        free(im);
        free(rev);
        return 1;
    }

    int64_t t0 = now_ns();
    build_bitrev(rev, n);
    int64_t tot_pix = 0;
    int64_t tot_ein = 0;
    int64_t tot_eout = 0;
    int64_t all_pars = 1;
    int64_t all_herm = 1;
    for (int64_t f = 0; f < frames; f++) {
        FrameRes r = run_frame(re, im, rev, n, f);
        tot_pix += r.pixel_chk;
        tot_ein += r.ein_chk;
        tot_eout += r.eout_chk;
        if (r.parseval_ok == 0) all_pars = 0;
        if (r.herm_ok == 0) all_herm = 0;
    }
    int64_t t1 = now_ns();

    printf("fft2d_conv frames=%lld grid=%lldx%lld\n", (long long)frames, (long long)n, (long long)n);
    printf("pixel_chk=%lld\n", (long long)tot_pix);
    printf("energy_in_chk=%lld\n", (long long)tot_ein);
    printf("energy_out_chk=%lld\n", (long long)tot_eout);
    printf("parseval_ok=%lld herm_ok=%lld\n", (long long)all_pars, (long long)all_herm);
    fprintf(stderr, "elapsed_us=%lld\n", (long long)((t1 - t0) / 1000));

    free(re);
    free(im);
    free(rev);
    return 0;
}
