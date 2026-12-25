/*
 * 2D Saint-Venant Shallow-Water Equations Finite-Volume HLL Solver (C99).
 *
 * Implements on an NxN coastal grid (N = 64, dx = dy = 1.0 m, g = 9.81 m/s^2):
 *   - Curved coastal bathymetry: offshore shelf, submerged shoal, sloping beach with bay/headland
 *   - Audusse et al. (2004) hydrostatic reconstruction (well-balanced & positivity-preserving)
 *   - HLL approximate Riemann solver with Einfeldt/dry-bed wave speed estimates
 *   - Exact reflective wall hydrostatic pressure BCs for discrete mass conservation & C-property
 *   - Semi-implicit Chezy bottom friction with wet/dry front momentum clamping
 *   - Adaptive CFL time-stepping (CFL = 0.45) and 64-bit FNV-1a field digest.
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
static const double CFL = 0.45;
static const double DT_MAX = 0.15;
static const double H_DRY = 1.0e-4;
static const double H_ZERO = 1.0e-9;
static const double CHEZY_CF = 0.008;
static const double SCALE_E6 = 1.0e6;
static const double SCALE_E9 = 1.0e9;

static const uint64_t FNV64_OFFSET = UINT64_C(0xcbf29ce484222325);
static const uint64_t FNV64_PRIME = UINT64_C(0x00000100000001b3);

typedef struct {
    double fh;
    double fhn;
    double fht;
    double sl_corr;
    double sr_corr;
} HllFlux;

static inline double fmin2(double a, double b) {
    return a < b ? a : b;
}

static inline double fmax2(double a, double b) {
    return a > b ? a : b;
}

static inline double abs_f64(double x) {
    return x < 0.0 ? (0.0 - x) : x;
}

static inline int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5);
}

static inline uint64_t fnv64_step(uint64_t h, int64_t v) {
    return (h ^ (uint64_t)v) * FNV64_PRIME;
}

static double bed_elevation(int i, int j) {
    double x = (double)i + 0.5;
    double y = (double)j + 0.5;
    double dy_bay = (y - 32.0) / 14.0;
    double headland = 4.0 / (1.0 + dy_bay * dy_bay) - 2.0 / (1.0 + (dy_bay - 1.4) * (dy_bay - 1.4));
    double beach_x = 34.0 + headland;
    double base = x < beach_x ? -2.4 : (-2.4 + 0.16 * (x - beach_x));
    double sx = (x - 22.0) / 5.5;
    double sy = (y - 30.0) / 7.0;
    double shoal = 1.35 / (1.0 + sx * sx + sy * sy);
    return base + shoal;
}

static void init_fields(double *z, double *h, double *hu, double *hv) {
    for (int j = 0; j < GRID_N; j++) {
        for (int i = 0; i < GRID_N; i++) {
            int idx = j * GRID_N + i;
            double zb = bed_elevation(i, j);
            z[idx] = zb;
            double h0 = zb < 0.0 ? (0.0 - zb) : 0.0;
            double x = (double)i + 0.5;
            double y = (double)j + 0.5;
            double wx = (x - 11.0) / 4.2;
            double wy = (y - 32.0) / 14.0;
            double wave = 1.25 / (1.0 + wx * wx + wy * wy);
            double sx = (x - 15.0) / 5.0;
            double sy = (y - 18.0) / 6.0;
            double swell = 0.45 / (1.0 + sx * sx + sy * sy);
            double eta_w = h0 > H_DRY ? (wave + swell) : 0.0;
            double hi = h0 + eta_w;
            h[idx] = hi;
            if (hi > H_DRY && h0 > H_DRY) {
                double c0 = sqrt(GRAV * h0);
                double u0 = (wave / h0) * c0 * 0.85;
                double v0 = (swell / h0) * c0 * 0.35;
                hu[idx] = hi * u0;
                hv[idx] = hi * v0;
            } else {
                hu[idx] = 0.0;
                hv[idx] = 0.0;
            }
        }
    }
}

static HllFlux hll_interface(
    double hl, double qnl, double qtl, double zl,
    double hr, double qnr, double qtr, double zr
) {
    HllFlux out = {0.0, 0.0, 0.0, 0.0, 0.0};
    double ul = hl > H_DRY ? (qnl / hl) : 0.0;
    double vl = hl > H_DRY ? (qtl / hl) : 0.0;
    double ur = hr > H_DRY ? (qnr / hr) : 0.0;
    double vr = hr > H_DRY ? (qtr / hr) : 0.0;

    double z_face = fmax2(zl, zr);
    double hls = fmax2(0.0, hl + zl - z_face);
    double hrs = fmax2(0.0, hr + zr - z_face);

    out.sl_corr = HALF_G * (hls * hls - hl * hl);
    out.sr_corr = HALF_G * (hrs * hrs - hr * hr);

    if (hls <= H_DRY && hrs <= H_DRY) {
        return out;
    }

    double cl = hls > H_DRY ? sqrt(GRAV * hls) : 0.0;
    double cr = hrs > H_DRY ? sqrt(GRAV * hrs) : 0.0;

    double sl = 0.0;
    double sr = 0.0;
    if (hls <= H_DRY) {
        sl = ur - 2.0 * cr;
        sr = ur + cr;
    } else if (hrs <= H_DRY) {
        sl = ul - cl;
        sr = ul + 2.0 * cl;
    } else {
        double u_star = 0.5 * (ul + ur) + cl - cr;
        double c_star = 0.5 * (cl + cr) + 0.25 * (ul - ur);
        sl = fmin2(ul - cl, u_star - c_star);
        sr = fmax2(ur + cr, u_star + c_star);
    }

    double qnl_s = hls * ul;
    double qtl_s = hls * vl;
    double qnr_s = hrs * ur;
    double qtr_s = hrs * vr;

    double fl_h = qnl_s;
    double fl_n = qnl_s * ul + HALF_G * hls * hls;
    double fl_t = qnl_s * vl;

    double fr_h = qnr_s;
    double fr_n = qnr_s * ur + HALF_G * hrs * hrs;
    double fr_t = qnr_s * vr;

    if (sl >= 0.0) {
        out.fh = fl_h;
        out.fhn = fl_n;
        out.fht = fl_t;
    } else if (sr <= 0.0) {
        out.fh = fr_h;
        out.fhn = fr_n;
        out.fht = fr_t;
    } else {
        double inv_ds = 1.0 / (sr - sl);
        double sl_sr = sl * sr;
        out.fh = (sr * fl_h - sl * fr_h + sl_sr * (hrs - hls)) * inv_ds;
        out.fhn = (sr * fl_n - sl * fr_n + sl_sr * (qnr_s - qnl_s)) * inv_ds;
        out.fht = (sr * fl_t - sl * fr_t + sl_sr * (qtr_s - qtl_s)) * inv_ds;
    }
    return out;
}

static double compute_dt(const double *h, const double *hu, const double *hv) {
    double max_s = 1.0e-6;
    for (int idx = 0; idx < CELLS; idx++) {
        double hi = h[idx];
        if (hi > H_DRY) {
            double c = sqrt(GRAV * hi);
            double sx = abs_f64(hu[idx] / hi) + c;
            double sy = abs_f64(hv[idx] / hi) + c;
            double s = fmax2(sx, sy);
            if (s > max_s) max_s = s;
        }
    }
    double dt = CFL * DX / max_s;
    return dt > DT_MAX ? DT_MAX : dt;
}

static void step_swe(
    const double *z,
    const double *h, const double *hu, const double *hv,
    double *hn, double *hun, double *hvn,
    double dt
) {
    double lam = dt / DX;
    for (int idx = 0; idx < CELLS; idx++) {
        hn[idx] = h[idx];
        hun[idx] = hu[idx];
        hvn[idx] = hv[idx];
    }

    for (int j = 0; j < GRID_N; j++) {
        int row = j * GRID_N;
        double h_left = h[row];
        double h_right = h[row + GRID_N - 1];
        hun[row] = hun[row] + lam * (HALF_G * h_left * h_left);
        hun[row + GRID_N - 1] = hun[row + GRID_N - 1] - lam * (HALF_G * h_right * h_right);
        for (int i = 0; i < GRID_N - 1; i++) {
            int il = row + i;
            int ir = il + 1;
            HllFlux fx = hll_interface(
                h[il], hu[il], hv[il], z[il],
                h[ir], hu[ir], hv[ir], z[ir]
            );
            hn[il] = hn[il] - lam * fx.fh;
            hn[ir] = hn[ir] + lam * fx.fh;
            hun[il] = hun[il] - lam * (fx.fhn - fx.sl_corr);
            hun[ir] = hun[ir] + lam * (fx.fhn - fx.sr_corr);
            hvn[il] = hvn[il] - lam * fx.fht;
            hvn[ir] = hvn[ir] + lam * fx.fht;
        }
    }

    for (int i = 0; i < GRID_N; i++) {
        int top_idx = (GRID_N - 1) * GRID_N + i;
        double h_bot = h[i];
        double h_top = h[top_idx];
        hvn[i] = hvn[i] + lam * (HALF_G * h_bot * h_bot);
        hvn[top_idx] = hvn[top_idx] - lam * (HALF_G * h_top * h_top);
    }

    for (int j = 0; j < GRID_N - 1; j++) {
        int row = j * GRID_N;
        for (int i = 0; i < GRID_N; i++) {
            int ib = row + i;
            int it = ib + GRID_N;
            HllFlux fy = hll_interface(
                h[ib], hv[ib], hu[ib], z[ib],
                h[it], hv[it], hu[it], z[it]
            );
            hn[ib] = hn[ib] - lam * fy.fh;
            hn[it] = hn[it] + lam * fy.fh;
            hvn[ib] = hvn[ib] - lam * (fy.fhn - fy.sl_corr);
            hvn[it] = hvn[it] + lam * (fy.fhn - fy.sr_corr);
            hun[ib] = hun[ib] - lam * fy.fht;
            hun[it] = hun[it] + lam * fy.fht;
        }
    }

    for (int idx = 0; idx < CELLS; idx++) {
        double hi = hn[idx];
        if (hi <= H_ZERO) {
            hn[idx] = hi < 0.0 ? 0.0 : hi;
            hun[idx] = 0.0;
            hvn[idx] = 0.0;
        } else if (hi <= H_DRY) {
            hun[idx] = 0.0;
            hvn[idx] = 0.0;
        } else {
            double u = hun[idx] / hi;
            double v = hvn[idx] / hi;
            double spd = sqrt(u * u + v * v);
            double damp = 1.0 / (1.0 + dt * CHEZY_CF * spd / hi);
            hun[idx] = hun[idx] * damp;
            hvn[idx] = hvn[idx] * damp;
        }
    }
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        int v = atoi(argv[1]);
        if (v > 0) scale = v;
    }

    int steps = BASE_STEPS * scale;
    double *z = (double *)calloc((size_t)CELLS, sizeof(double));
    double *h = (double *)calloc((size_t)CELLS, sizeof(double));
    double *hu = (double *)calloc((size_t)CELLS, sizeof(double));
    double *hv = (double *)calloc((size_t)CELLS, sizeof(double));
    double *hn = (double *)calloc((size_t)CELLS, sizeof(double));
    double *hun = (double *)calloc((size_t)CELLS, sizeof(double));
    double *hvn = (double *)calloc((size_t)CELLS, sizeof(double));
    if (!z || !h || !hu || !hv || !hn || !hun || !hvn) {
        free(z);
        free(h);
        free(hu);
        free(hv);
        free(hn);
        free(hun);
        free(hvn);
        return 1;
    }

    init_fields(z, h, hu, hv);

    double mass0 = 0.0;
    for (int idx = 0; idx < CELLS; idx++) {
        mass0 += h[idx] * DX * DX;
    }

    double sim_time = 0.0;
    for (int s = 0; s < steps; s++) {
        double dt = compute_dt(h, hu, hv);
        step_swe(z, h, hu, hv, hn, hun, hvn, dt);
        sim_time += dt;
        double *th = h; h = hn; hn = th;
        double *thu = hu; hu = hun; hun = thu;
        double *thv = hv; hv = hvn; hvn = thv;
    }

    double mass = 0.0;
    double energy = 0.0;
    double max_eta = -1.0e9;
    double max_spd = 0.0;
    int wet_cells = 0;
    int dry_cells = 0;
    int inundated = 0;
    uint64_t digest = FNV64_OFFSET;

    for (int idx = 0; idx < CELLS; idx++) {
        double hi = h[idx];
        double hui = hu[idx];
        double hvi = hv[idx];
        double zi = z[idx];
        mass += hi * DX * DX;
        if (hi > H_DRY) {
            wet_cells++;
            if (zi >= 0.0) inundated++;
            double u = hui / hi;
            double v = hvi / hi;
            double spd = sqrt(u * u + v * v);
            if (spd > max_spd) max_spd = spd;
            double eta = hi + zi;
            if (eta > max_eta) max_eta = eta;
            energy += (0.5 * hi * (u * u + v * v) + HALF_G * hi * (hi + 2.0 * zi)) * DX * DX;
        } else {
            dry_cells++;
        }
        digest = fnv64_step(digest, round_i64(hi * SCALE_E6));
        digest = fnv64_step(digest, round_i64(hui * SCALE_E6));
        digest = fnv64_step(digest, round_i64(hvi * SCALE_E6));
    }

    double mass_err = abs_f64(mass - mass0);
    printf("bench=sim_shallow_water_2d scale=%d n=%d steps=%d sim_time_e6=%lld\n",
           scale, GRID_N, steps, (long long)round_i64(sim_time * SCALE_E6));
    printf("result mass0_e6=%lld mass_e6=%lld mass_err_e9=%lld wet_cells=%d dry_cells=%d "
           "inundated=%d max_eta_e6=%lld max_speed_e6=%lld energy_e6=%lld fnv64=%016llx\n",
           (long long)round_i64(mass0 * SCALE_E6),
           (long long)round_i64(mass * SCALE_E6),
           (long long)round_i64(mass_err * SCALE_E9),
           wet_cells,
           dry_cells,
           inundated,
           (long long)round_i64(max_eta * SCALE_E6),
           (long long)round_i64(max_spd * SCALE_E6),
           (long long)round_i64(energy * SCALE_E6),
           (unsigned long long)digest);

    free(z);
    free(h);
    free(hu);
    free(hv);
    free(hn);
    free(hun);
    free(hvn);
    return 0;
}
