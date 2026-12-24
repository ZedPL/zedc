/*
 * 2D Acoustic Wave FDTD 5-Point Stencil + Sponge Absorbing Boundary Benchmark (C99).
 *
 * Implements:
 *   - 64x64 triple-buffered double wavefield (u_prev, u_curr, u_next)
 *   - CFL-stable 5-point acoustic leapfrog stencil (c = 1.0, dx = 1.0, dt = 0.5, r^2 = 0.25)
 *   - Cerjan exponential sponge absorbing boundary (width 8) using deterministic polynomial exp
 *   - Periodic Ricker-wavelet point source at (28, 30) using the same deterministic polynomial exp
 *   - Total acoustic energy (kinetic + strain), peak amplitude, and 64-bit FNV-1a digest
 *     over N * 128 time steps (1x: N=1 -> 128, 8x: N=8 -> 1024).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define GRID_NX 64
#define GRID_NY 64
#define BASE_STEPS 128
#define SPONGE_W 8
#define SRC_X 28
#define SRC_Y 30

static const double DT = 0.5;
static const double INV_DT = 2.0;
static const double HALF_INV_DX = 0.5;
static const double COURANT_SQ = 0.25;
static const double SPONGE_ALPHA = 0.035;
static const double PI = 3.141592653589793;
static const double SRC_F0 = 0.08;
static const double SRC_T0 = 18.0;
static const double LN2 = 0.6931471805599453;
static const double INV_LN2 = 1.4426950408889634;
static const double EXP_CLAMP = 40.0;
static const double SCALE_E6 = 1.0e6;

static const uint64_t FNV64_OFFSET = UINT64_C(0xcbf29ce484222325);
static const uint64_t FNV64_PRIME = UINT64_C(0x00000100000001b3);

static inline int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5);
}

static inline uint64_t fnv64_step(uint64_t h, int64_t v) {
    return (h ^ (uint64_t)v) * FNV64_PRIME;
}

static inline double abs_f64(double x) {
    return x < 0.0 ? (0.0 - x) : x;
}

/*
 * Deterministic polynomial approximation of exp(-z) for z >= 0.
 * Uses range reduction z = k * ln(2) + r (0 <= r < ln(2)), a 14-term Horner
 * Taylor polynomial for exp(-r), and exact binary exponent scaling by 0.5^k.
 */
static double poly_exp_neg(double z) {
    if (z <= 0.0) {
        return 1.0;
    }
    if (z >= EXP_CLAMP) {
        return 0.0;
    }
    int k = (int)(z * INV_LN2);
    double r = z - ((double)k) * LN2;
    double u = 0.0 - r;
    double p = 1.0;
    p = 1.0 + u * p / 14.0;
    p = 1.0 + u * p / 13.0;
    p = 1.0 + u * p / 12.0;
    p = 1.0 + u * p / 11.0;
    p = 1.0 + u * p / 10.0;
    p = 1.0 + u * p / 9.0;
    p = 1.0 + u * p / 8.0;
    p = 1.0 + u * p / 7.0;
    p = 1.0 + u * p / 6.0;
    p = 1.0 + u * p / 5.0;
    p = 1.0 + u * p / 4.0;
    p = 1.0 + u * p / 3.0;
    p = 1.0 + u * p / 2.0;
    p = 1.0 + u * p;
    for (int i = 0; i < k; i++) {
        p = p * 0.5;
    }
    return p;
}

static double ricker_wavelet(double t) {
    double tau = t - SRC_T0;
    double a = PI * SRC_F0 * tau;
    double a2 = a * a;
    return (1.0 - 2.0 * a2) * poly_exp_neg(a2);
}

static void init_sponge(double *damp, int nx, int ny) {
    for (int y = 0; y < ny; y++) {
        int dy = (y < (ny - 1 - y)) ? y : (ny - 1 - y);
        for (int x = 0; x < nx; x++) {
            int dx = (x < (nx - 1 - x)) ? x : (nx - 1 - x);
            int dist = (dx < dy) ? dx : dy;
            double w = 1.0;
            if (dist < SPONGE_W) {
                double s = SPONGE_ALPHA * (double)(SPONGE_W - dist);
                w = poly_exp_neg(s * s);
            }
            damp[y * nx + x] = w;
        }
    }
}

static void step_wave(
    const double *u_prev,
    const double *u_curr,
    double *u_next,
    const double *damp,
    int nx,
    int ny,
    int src_idx,
    double src_val
) {
    for (int y = 1; y < ny - 1; y++) {
        int row = y * nx;
        for (int x = 1; x < nx - 1; x++) {
            int idx = row + x;
            double c = u_curr[idx];
            double lap = ((u_curr[idx - 1] + u_curr[idx + 1]) +
                          (u_curr[idx - nx] + u_curr[idx + nx])) -
                         4.0 * c;
            double raw = (2.0 * c - u_prev[idx]) + COURANT_SQ * lap;
            u_next[idx] = damp[idx] * raw;
        }
    }
    u_next[src_idx] = u_next[src_idx] + src_val;
}

typedef struct {
    double energy;
    double peak;
    uint64_t digest;
} WaveSummary;

static WaveSummary summarize_field(
    const double *u_prev,
    const double *u_curr,
    int nx,
    int ny
) {
    double energy = 0.0;
    for (int y = 1; y < ny - 1; y++) {
        int row = y * nx;
        for (int x = 1; x < nx - 1; x++) {
            int idx = row + x;
            double vel = (u_curr[idx] - u_prev[idx]) * INV_DT;
            double dux = (u_curr[idx + 1] - u_curr[idx - 1]) * HALF_INV_DX;
            double duy = (u_curr[idx + nx] - u_curr[idx - nx]) * HALF_INV_DX;
            energy = energy + 0.5 * (vel * vel + (dux * dux + duy * duy));
        }
    }

    int n = nx * ny;
    double peak = 0.0;
    uint64_t h = FNV64_OFFSET;
    for (int i = 0; i < n; i++) {
        double v = u_curr[i];
        double av = abs_f64(v);
        if (av > peak) {
            peak = av;
        }
        h = fnv64_step(h, round_i64(v * SCALE_E6));
    }

    WaveSummary out;
    out.energy = energy;
    out.peak = peak;
    out.digest = h;
    return out;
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

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int nx = GRID_NX;
    int ny = GRID_NY;
    int n = nx * ny;
    int steps = BASE_STEPS * scale;
    int src_idx = SRC_Y * nx + SRC_X;

    double *u_prev = (double *)calloc((size_t)n, sizeof(double));
    double *u_curr = (double *)calloc((size_t)n, sizeof(double));
    double *u_next = (double *)calloc((size_t)n, sizeof(double));
    double *damp = (double *)malloc((size_t)n * sizeof(double));
    if (!u_prev || !u_curr || !u_next || !damp) {
        free(u_prev);
        free(u_curr);
        free(u_next);
        free(damp);
        return 1;
    }

    init_sponge(damp, nx, ny);

    for (int step = 0; step < steps; step++) {
        double t_local = (double)(step % BASE_STEPS) * DT;
        double src_val = ricker_wavelet(t_local);
        step_wave(u_prev, u_curr, u_next, damp, nx, ny, src_idx, src_val);
        double *tmp = u_prev;
        u_prev = u_curr;
        u_curr = u_next;
        u_next = tmp;
    }

    WaveSummary st = summarize_field(u_prev, u_curr, nx, ny);
    int64_t energy_e6 = round_i64(st.energy * SCALE_E6);
    int64_t peak_e6 = round_i64(st.peak * SCALE_E6);

    printf("bench=wave_fdtd scale=%d nx=%d ny=%d steps=%d\n", scale, nx, ny, steps);
    printf("result energy_e6=%lld peak_e6=%lld fnv64=%016llx\n",
           (long long)energy_e6,
           (long long)peak_e6,
           (unsigned long long)st.digest);

    free(u_prev);
    free(u_curr);
    free(u_next);
    free(damp);
    return 0;
}
