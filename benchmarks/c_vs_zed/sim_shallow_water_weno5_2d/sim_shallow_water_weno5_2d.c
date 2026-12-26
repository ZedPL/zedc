/*
 * 2D Shallow-Water Equations Finite-Volume WENO5 + HLL + SSP-RK3 Solver (C99).
 *
 * Implements on an NxN basin grid (N = 64, dx = dy = 1.0 m, g = 9.81 m/s^2):
 *   - Smooth submerged twin-shoal bathymetry with fixed-seed PRNG surface ripples
 *   - 5th-order Jiang-Shu WENO5 spatial reconstruction of (eta, hu, hv) in X and Y
 *   - Audusse hydrostatic reconstruction for well-balanced bed-slope source terms
 *   - HLL approximate Riemann flux with exact reflective wall boundary conditions
 *   - Chezy bottom drag and 3rd-order Shu-Osher SSP Runge-Kutta time integration
 *   - Adaptive CFL time-stepping (CFL = 0.40) and 64-bit FNV-1a verification digest.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define GRID_N 64
#define CELLS (GRID_N * GRID_N)
#define BASE_STEPS 40

static const double GRAV = 9.81;
static const double HALF_G = 0.5 * 9.81;
static const double DX = 1.0;
static const double INV_DX = 1.0;
static const double CFL = 0.40;
static const double DT_MAX = 0.12;
static const double H_MIN = 1.0e-6;
static const double WENO_EPS = 1.0e-6;
static const double CHEZY_CF = 0.0025;
static const double SCALE_E6 = 1.0e6;
static const double SCALE_E9 = 1.0e9;

static const uint32_t PRNG_SEED = UINT32_C(2463534242);
static const uint64_t FNV64_OFFSET = UINT64_C(0xcbf29ce484222325);
static const uint64_t FNV64_PRIME = UINT64_C(0x00000100000001b3);

typedef struct {
    double fh;
    double fhn;
    double fht;
    double sl_corr;
    double sr_corr;
} HllFlux;

static inline double fmin2(double a, double b) { return a < b ? a : b; }
static inline double fmax2(double a, double b) { return a > b ? a : b; }
static inline double abs_f64(double x) { return x < 0.0 ? (0.0 - x) : x; }
static inline int64_t round_i64(double x) { return (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5); }

static inline uint32_t xorshift32(uint32_t s) {
    s ^= (s << 13);
    s ^= (s >> 17);
    s ^= (s << 5);
    return s;
}

static inline double prng_unit(uint32_t s) {
    return ((double)(s & UINT32_C(0x00ffffff)) / 16777216.0) * 2.0 - 1.0;
}

static inline uint64_t fnv64_step(uint64_t h, int64_t v) {
    return (h ^ (uint64_t)v) * FNV64_PRIME;
}

static inline double weno5_left(double v0, double v1, double v2, double v3, double v4) {
    double p0 = (2.0 * v0 - 7.0 * v1 + 11.0 * v2) / 6.0;
    double p1 = (0.0 - v1 + 5.0 * v2 + 2.0 * v3) / 6.0;
    double p2 = (2.0 * v2 + 5.0 * v3 - v4) / 6.0;

    double d0a = v0 - 2.0 * v1 + v2;
    double d0b = v0 - 4.0 * v1 + 3.0 * v2;
    double b0 = (13.0 / 12.0) * d0a * d0a + 0.25 * d0b * d0b;

    double d1a = v1 - 2.0 * v2 + v3;
    double d1b = v1 - v3;
    double b1 = (13.0 / 12.0) * d1a * d1a + 0.25 * d1b * d1b;

    double d2a = v2 - 2.0 * v3 + v4;
    double d2b = 3.0 * v2 - 4.0 * v3 + v4;
    double b2 = (13.0 / 12.0) * d2a * d2a + 0.25 * d2b * d2b;

    double t0 = WENO_EPS + b0;
    double t1 = WENO_EPS + b1;
    double t2 = WENO_EPS + b2;
    double a0 = 0.1 / (t0 * t0);
    double a1 = 0.6 / (t1 * t1);
    double a2 = 0.3 / (t2 * t2);
    double inv_sum = 1.0 / (a0 + a1 + a2);
    return (a0 * p0 + a1 * p1 + a2 * p2) * inv_sum;
}

static inline int mirror_idx(int k) {
    if (k < 0) return -1 - k;
    if (k >= GRID_N) return 2 * GRID_N - 1 - k;
    return k;
}

static inline double mirror_sign(int k) {
    return (k < 0 || k >= GRID_N) ? -1.0 : 1.0;
}

static inline int axis_cell(int line, int k, int is_y) {
    return is_y ? (k * GRID_N + line) : (line * GRID_N + k);
}

static double bed_elevation(int i, int j) {
    double x = (double)i + 0.5;
    double y = (double)j + 0.5;
    double sx1 = (x - 24.0) / 8.0;
    double sy1 = (y - 32.0) / 10.0;
    double sx2 = (x - 44.0) / 9.0;
    double sy2 = (y - 22.0) / 7.0;
    double shoal1 = 0.35 / (1.0 + sx1 * sx1 + sy1 * sy1);
    double shoal2 = 0.25 / (1.0 + sx2 * sx2 + sy2 * sy2);
    return shoal1 + shoal2 - 0.15;
}

static double init_fields(double *z, double *h, double *hu, double *hv) {
    uint32_t rng = PRNG_SEED;
    double mass0 = 0.0;
    for (int idx = 0; idx < CELLS; idx++) {
        int j = idx / GRID_N;
        int i = idx - j * GRID_N;
        double zi = bed_elevation(i, j);
        z[idx] = zi;
        double x = (double)i + 0.5;
        double y = (double)j + 0.5;
        double dx1 = (x - 20.0) / 5.5;
        double dy1 = (y - 32.0) / 5.5;
        double r2_1 = dx1 * dx1 + dy1 * dy1;
        double dam = 1.15 / (1.0 + r2_1 * r2_1);

        double dx2 = (x - 44.0) / 5.5;
        double dy2 = (y - 38.0) / 5.5;
        double mound = 0.55 / (1.0 + dx2 * dx2 + dy2 * dy2);

        rng = xorshift32(rng);
        double rip = 0.04 * prng_unit(rng);
        rng = xorshift32(rng);
        double u0 = 0.06 * prng_unit(rng);
        rng = xorshift32(rng);
        double v0 = 0.06 * prng_unit(rng);

        double eta = 2.0 + dam + mound + rip;
        double hi = fmax2(eta - zi, H_MIN);
        h[idx] = hi;
        hu[idx] = hi * u0;
        hv[idx] = hi * v0;
        mass0 += hi * DX * DX;
    }
    return mass0;
}

static HllFlux hll_face_flux(
    double eta_l, double hn_l, double ht_l, double zl,
    double eta_r, double hn_r, double ht_r, double zr
) {
    double hl_raw = fmax2(eta_l - zl, H_MIN);
    double hr_raw = fmax2(eta_r - zr, H_MIN);
    double ul = hn_l / hl_raw;
    double vl = ht_l / hl_raw;
    double ur = hn_r / hr_raw;
    double vr = ht_r / hr_raw;

    double z_star = fmax2(zl, zr);
    double hl = fmax2(eta_l - z_star, H_MIN);
    double hr = fmax2(eta_r - z_star, H_MIN);

    double cl = sqrt(GRAV * hl);
    double cr = sqrt(GRAV * hr);
    double sl = fmin2(ul - cl, ur - cr);
    double sr = fmax2(ul + cl, ur + cr);

    double fh_l = hl * ul;
    double fhn_l = hl * ul * ul + HALF_G * hl * hl;
    double fht_l = hl * ul * vl;

    double fh_r = hr * ur;
    double fhn_r = hr * ur * ur + HALF_G * hr * hr;
    double fht_r = hr * ur * vr;

    HllFlux out;
    out.sl_corr = HALF_G * (hl_raw * hl_raw - hl * hl);
    out.sr_corr = HALF_G * (hr_raw * hr_raw - hr * hr);

    if (sl >= 0.0) {
        out.fh = fh_l;
        out.fhn = fhn_l;
        out.fht = fht_l;
    } else if (sr <= 0.0) {
        out.fh = fh_r;
        out.fhn = fhn_r;
        out.fht = fht_r;
    } else {
        double inv = 1.0 / (sr - sl);
        out.fh = (sr * fh_l - sl * fh_r + sl * sr * (hr - hl)) * inv;
        out.fhn = (sr * fhn_l - sl * fhn_r + sl * sr * (hr * ur - hl * ul)) * inv;
        out.fht = (sr * fht_l - sl * fht_r + sl * sr * (hr * vr - hl * vl)) * inv;
    }
    return out;
}

static double compute_dt(const double *h, const double *hu, const double *hv) {
    double max_wave = 1.0e-6;
    for (int idx = 0; idx < CELLS; idx++) {
        double hi = h[idx];
        double u = hu[idx] / hi;
        double v = hv[idx] / hi;
        double c = sqrt(GRAV * hi);
        double w = abs_f64(u) + abs_f64(v) + c;
        if (w > max_wave) max_wave = w;
    }
    return fmin2(DT_MAX, CFL * DX / max_wave);
}

static void init_drag_rhs(
    const double *h, const double *hu, const double *hv,
    double *rh, double *rhu, double *rhv
) {
    for (int idx = 0; idx < CELLS; idx++) {
        double hi = h[idx];
        double hui = hu[idx];
        double hvi = hv[idx];
        double u = hui / hi;
        double v = hvi / hi;
        double spd = sqrt(u * u + v * v);
        double drag = CHEZY_CF * spd / hi;
        rh[idx] = 0.0;
        rhu[idx] = 0.0 - drag * hui;
        rhv[idx] = 0.0 - drag * hvi;
    }
}

static void sweep_axis_weno5(
    const double *z, const double *h, const double *hu, const double *hv,
    double *rh, double *rhu, double *rhv, int is_y
) {
    const double *hn_arr = is_y ? hv : hu;
    const double *ht_arr = is_y ? hu : hv;
    double *rhn_arr = is_y ? rhv : rhu;
    double *rht_arr = is_y ? rhu : rhv;

    for (int line = 0; line < GRID_N; line++) {
        for (int f = 0; f <= GRID_N; f++) {
            int i0 = axis_cell(line, mirror_idx(f - 3), is_y);
            int i1 = axis_cell(line, mirror_idx(f - 2), is_y);
            int i2 = axis_cell(line, mirror_idx(f - 1), is_y);
            int i3 = axis_cell(line, mirror_idx(f), is_y);
            int i4 = axis_cell(line, mirror_idx(f + 1), is_y);
            int i5 = axis_cell(line, mirror_idx(f + 2), is_y);

            double s0 = mirror_sign(f - 3);
            double s1 = mirror_sign(f - 2);
            double s2 = mirror_sign(f - 1);
            double s3 = mirror_sign(f);
            double s4 = mirror_sign(f + 1);
            double s5 = mirror_sign(f + 2);

            double e0 = h[i0] + z[i0];
            double e1 = h[i1] + z[i1];
            double e2 = h[i2] + z[i2];
            double e3 = h[i3] + z[i3];
            double e4 = h[i4] + z[i4];
            double e5 = h[i5] + z[i5];

            double eta_l = weno5_left(e0, e1, e2, e3, e4);
            double eta_r = weno5_left(e5, e4, e3, e2, e1);
            double hn_l = weno5_left(
                s0 * hn_arr[i0], s1 * hn_arr[i1], s2 * hn_arr[i2], s3 * hn_arr[i3], s4 * hn_arr[i4]);
            double hn_r = weno5_left(
                s5 * hn_arr[i5], s4 * hn_arr[i4], s3 * hn_arr[i3], s2 * hn_arr[i2], s1 * hn_arr[i1]);
            double ht_l = weno5_left(ht_arr[i0], ht_arr[i1], ht_arr[i2], ht_arr[i3], ht_arr[i4]);
            double ht_r = weno5_left(ht_arr[i5], ht_arr[i4], ht_arr[i3], ht_arr[i2], ht_arr[i1]);

            HllFlux fl = hll_face_flux(eta_l, hn_l, ht_l, z[i2], eta_r, hn_r, ht_r, z[i3]);

            if (f > 0) {
                int cl = axis_cell(line, f - 1, is_y);
                rh[cl] -= INV_DX * fl.fh;
                rhn_arr[cl] -= INV_DX * (fl.fhn + fl.sl_corr);
                rht_arr[cl] -= INV_DX * fl.fht;
            }
            if (f < GRID_N) {
                int cr = axis_cell(line, f, is_y);
                rh[cr] += INV_DX * fl.fh;
                rhn_arr[cr] += INV_DX * (fl.fhn + fl.sr_corr);
                rht_arr[cr] += INV_DX * fl.fht;
            }
        }
    }
}

static void compute_rhs(
    const double *z, const double *h, const double *hu, const double *hv,
    double *rh, double *rhu, double *rhv
) {
    init_drag_rhs(h, hu, hv, rh, rhu, rhv);
    sweep_axis_weno5(z, h, hu, hv, rh, rhu, rhv, 0);
    sweep_axis_weno5(z, h, hu, hv, rh, rhu, rhv, 1);
}

static void rk3_combine(
    double a, const double *h0, const double *hu0, const double *hv0,
    double b, const double *h1, const double *hu1, const double *hv1,
    double c, const double *rh, const double *rhu, const double *rhv,
    double *ho, double *huo, double *hvo
) {
    for (int idx = 0; idx < CELLS; idx++) {
        double hn = a * h0[idx] + b * h1[idx] + c * rh[idx];
        ho[idx] = fmax2(hn, H_MIN);
        huo[idx] = a * hu0[idx] + b * hu1[idx] + c * rhu[idx];
        hvo[idx] = a * hv0[idx] + b * hv1[idx] + c * rhv[idx];
    }
}

static void summarize_and_print(
    int scale, int steps, double sim_time, double mass0,
    const double *z, const double *h, const double *hu, const double *hv
) {
    double mass = 0.0;
    double energy = 0.0;
    double min_h = 1.0e9;
    double max_eta = -1.0e9;
    double max_spd = 0.0;
    uint64_t digest = FNV64_OFFSET;

    for (int idx = 0; idx < CELLS; idx++) {
        double hi = h[idx];
        double hui = hu[idx];
        double hvi = hv[idx];
        double zi = z[idx];
        mass += hi * DX * DX;
        if (hi < min_h) min_h = hi;
        double u = hui / hi;
        double v = hvi / hi;
        double spd = sqrt(u * u + v * v);
        if (spd > max_spd) max_spd = spd;
        double eta = hi + zi;
        if (eta > max_eta) max_eta = eta;
        energy += (0.5 * hi * (u * u + v * v) + HALF_G * hi * (hi + 2.0 * zi)) * DX * DX;
        digest = fnv64_step(digest, round_i64(hi * SCALE_E6));
        digest = fnv64_step(digest, round_i64(hui * SCALE_E6));
        digest = fnv64_step(digest, round_i64(hvi * SCALE_E6));
    }

    double mass_err = abs_f64(mass - mass0);
    printf("bench=sim_shallow_water_weno5_2d scale=%d n=%d steps=%d sim_time_e6=%lld\n",
           scale, GRID_N, steps, (long long)round_i64(sim_time * SCALE_E6));
    printf("result mass0_e6=%lld mass_e6=%lld mass_err_e9=%lld min_h_e6=%lld "
           "max_eta_e6=%lld max_speed_e6=%lld energy_e6=%lld fnv64=%016llx\n",
           (long long)round_i64(mass0 * SCALE_E6),
           (long long)round_i64(mass * SCALE_E6),
           (long long)round_i64(mass_err * SCALE_E9),
           (long long)round_i64(min_h * SCALE_E6),
           (long long)round_i64(max_eta * SCALE_E6),
           (long long)round_i64(max_spd * SCALE_E6),
           (long long)round_i64(energy * SCALE_E6),
           (unsigned long long)digest);
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !*s) return def_val;
    int acc = 0;
    for (const char *p = s; *p; p++) {
        if (*p < '0' || *p > '9') return def_val;
        acc = acc * 10 + (*p - '0');
    }
    return acc > 0 ? acc : def_val;
}

int main(int argc, char **argv) {
    int scale = argc > 1 ? parse_pos_int(argv[1], 1) : 1;
    int steps = BASE_STEPS * scale;

    double *buf = (double *)calloc((size_t)(CELLS * 13), sizeof(double));
    if (!buf) return 1;
    double *z = buf + CELLS * 0;
    double *h = buf + CELLS * 1;
    double *hu = buf + CELLS * 2;
    double *hv = buf + CELLS * 3;
    double *h1 = buf + CELLS * 4;
    double *hu1 = buf + CELLS * 5;
    double *hv1 = buf + CELLS * 6;
    double *h2 = buf + CELLS * 7;
    double *hu2 = buf + CELLS * 8;
    double *hv2 = buf + CELLS * 9;
    double *rh = buf + CELLS * 10;
    double *rhu = buf + CELLS * 11;
    double *rhv = buf + CELLS * 12;

    double mass0 = init_fields(z, h, hu, hv);
    double sim_time = 0.0;
    for (int s = 0; s < steps; s++) {
        double dt = compute_dt(h, hu, hv);
        compute_rhs(z, h, hu, hv, rh, rhu, rhv);
        rk3_combine(1.0, h, hu, hv, 0.0, h, hu, hv, dt, rh, rhu, rhv, h1, hu1, hv1);
        compute_rhs(z, h1, hu1, hv1, rh, rhu, rhv);
        rk3_combine(0.75, h, hu, hv, 0.25, h1, hu1, hv1, 0.25 * dt, rh, rhu, rhv, h2, hu2, hv2);
        compute_rhs(z, h2, hu2, hv2, rh, rhu, rhv);
        rk3_combine(
            1.0 / 3.0, h, hu, hv, 2.0 / 3.0, h2, hu2, hv2,
            (2.0 / 3.0) * dt, rh, rhu, rhv, h1, hu1, hv1
        );
        double *th = h; h = h1; h1 = th;
        double *thu = hu; hu = hu1; hu1 = thu;
        double *thv = hv; hv = hv1; hv1 = thv;
        sim_time += dt;
    }

    summarize_and_print(scale, steps, sim_time, mass0, z, h, hu, hv);
    free(buf);
    return 0;
}
