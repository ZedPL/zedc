/* 2D Ideal Magnetohydrodynamics (MHD) Finite-Volume Rusanov Solver (C99 Reference).
 *
 * Workload: Orszag-Tang 2D plasma vortex evolution on a periodic NxN grid (N = 64,
 *           dx = dy = 1/64, gamma = 5/3) using MUSCL minmod piecewise-linear
 *           reconstruction, 1D rotationally symmetric Rusanov (local Lax-Friedrichs)
 *           conservative numerical fluxes, and 2-stage SSP-RK2 time integration with
 *           adaptive CFL stepping based on fast magnetosonic wave speeds.
 * Invariants: Exact discrete conservation of mass, total energy, and net Bx/By magnetic
 *             fluxes, plus discrete L2 div(B) monitoring and bit-exact IEEE-754 FNV-1a.
 * Parity:   Strict IEEE-754 bit-exact f64 parity with Pure-Zed (-ffp-contract=off, sqrt only).
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    GRID_N = 64,
    CELLS = GRID_N * GRID_N,
    NVARS = 6,
    BUF_LEN = NVARS * CELLS,
    BASE_STEPS = 20,
    O_RHO = 0,
    O_MX = CELLS,
    O_MY = 2 * CELLS,
    O_BX = 3 * CELLS,
    O_BY = 4 * CELLS,
    O_EN = 5 * CELLS
};

static const double PI = 3.14159265358979323846;
static const double TWO_PI = 6.28318530717958647692;
static const double HALF_PI = 1.57079632679489661923;
static const double GAMMA = 5.0 / 3.0;
static const double GM1 = 2.0 / 3.0;
static const double INV_GM1 = 1.5;
static const double DX = 1.0 / 64.0;
static const double CFL = 0.4;
static const double DT_MAX = 0.01;
static const double RHO_FLOOR = 1.0e-6;
static const double PRES_FLOOR = 1.0e-6;
static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

typedef struct {
    double f_rho;
    double f_mn;
    double f_mt;
    double f_bn;
    double f_bt;
    double f_en;
} Flux6;

typedef struct {
    double mass;
    double en;
    double ek;
    double eb;
    double eth;
    double flux_bx;
    double flux_by;
    double divb_l2;
    double max_cf;
    uint64_t hash;
} MhdSummary;

static double fabs_d(double x) {
    return (x < 0.0) ? (0.0 - x) : x;
}

static double fmax_d(double a, double b) {
    return (a > b) ? a : b;
}

static int64_t round_i64(double x) {
    return (int64_t)((x >= 0.0) ? (x + 0.5) : (x - 0.5));
}

static double minmod(double a, double b) {
    if (a * b <= 0.0) {
        return 0.0;
    }
    return (fabs_d(a) < fabs_d(b)) ? a : b;
}

/* Deterministic sin(x) using range reduction to [-pi/2, pi/2] and 13th-order Taylor polynomial. */
static double sin_rad(double x) {
    double y = x;
    while (y > PI) {
        y = y - TWO_PI;
    }
    while (y < 0.0 - PI) {
        y = y + TWO_PI;
    }
    if (y > HALF_PI) {
        y = PI - y;
    } else if (y < 0.0 - HALF_PI) {
        y = (0.0 - PI) - y;
    }
    double y2 = y * y;
    double p1 = (1.0 / 39916800.0) - y2 * (1.0 / 6227020800.0);
    double p2 = (0.0 - 1.0 / 5040.0) + y2 * ((1.0 / 362880.0) - y2 * p1);
    double p3 = (0.0 - 1.0 / 6.0) + y2 * ((1.0 / 120.0) + y2 * p2);
    return y * (1.0 + y2 * p3);
}

static double pressure_of(double rho, double mx, double my, double bx, double by, double en) {
    double r = fmax_d(rho, RHO_FLOOR);
    double ek = 0.5 * (mx * mx + my * my) / r;
    double eb = 0.5 * (bx * bx + by * by);
    return fmax_d(GM1 * (en - ek - eb), PRES_FLOOR);
}

static double fast_speed(double rho, double p, double bx, double by, double bn) {
    double r = fmax_d(rho, RHO_FLOOR);
    double a2 = GAMMA * p / r;
    double va2 = (bx * bx + by * by) / r;
    double van2 = (bn * bn) / r;
    double sum = a2 + va2;
    double disc = fmax_d(sum * sum - 4.0 * a2 * van2, 0.0);
    return sqrt(0.5 * (sum + sqrt(disc)));
}

static Flux6 rusanov_flux_1d(
    double rl, double mnl, double mtl, double bnl, double btl, double el,
    double rr, double mnr, double mtr, double bnr, double btr, double er
) {
    double rlc = fmax_d(rl, RHO_FLOOR);
    double rrc = fmax_d(rr, RHO_FLOOR);
    double vnl = mnl / rlc;
    double vtl = mtl / rlc;
    double vnr = mnr / rrc;
    double vtr = mtr / rrc;
    double pl = pressure_of(rlc, mnl, mtl, bnl, btl, el);
    double pr = pressure_of(rrc, mnr, mtr, bnr, btr, er);
    double ptl = pl + 0.5 * (bnl * bnl + btl * btl);
    double ptr = pr + 0.5 * (bnr * bnr + btr * btr);
    double sl = fabs_d(vnl) + fast_speed(rlc, pl, bnl, btl, bnl);
    double sr = fabs_d(vnr) + fast_speed(rrc, pr, bnr, btr, bnr);
    double smax = fmax_d(sl, sr);

    double fl_rho = mnl;
    double fl_mn = mnl * vnl + ptl - bnl * bnl;
    double fl_mt = mnl * vtl - bnl * btl;
    double fl_bt = vnl * btl - vtl * bnl;
    double fl_en = (el + ptl) * vnl - bnl * (vnl * bnl + vtl * btl);

    double fr_rho = mnr;
    double fr_mn = mnr * vnr + ptr - bnr * bnr;
    double fr_mt = mnr * vtr - bnr * btr;
    double fr_bt = vnr * btr - vtr * bnr;
    double fr_en = (er + ptr) * vnr - bnr * (vnr * bnr + vtr * btr);

    Flux6 out;
    out.f_rho = 0.5 * (fl_rho + fr_rho) - 0.5 * smax * (rr - rl);
    out.f_mn = 0.5 * (fl_mn + fr_mn) - 0.5 * smax * (mnr - mnl);
    out.f_mt = 0.5 * (fl_mt + fr_mt) - 0.5 * smax * (mtr - mtl);
    out.f_bn = 0.0 - 0.5 * smax * (bnr - bnl);
    out.f_bt = 0.5 * (fl_bt + fr_bt) - 0.5 * smax * (btr - btl);
    out.f_en = 0.5 * (fl_en + fr_en) - 0.5 * smax * (er - el);
    return out;
}

static void init_orszag_tang(double *u) {
    double rho0 = 25.0 / (36.0 * PI);
    double p0 = 5.0 / (12.0 * PI);
    double b0 = 1.0 / sqrt(4.0 * PI);
    for (int j = 0; j < GRID_N; j++) {
        double y = ((double)j + 0.5) * DX;
        double s2y = sin_rad(TWO_PI * y);
        for (int i = 0; i < GRID_N; i++) {
            double x = ((double)i + 0.5) * DX;
            double vx = 0.0 - s2y;
            double vy = sin_rad(TWO_PI * x);
            double bx = (0.0 - b0) * s2y;
            double by = b0 * sin_rad(2.0 * TWO_PI * x);
            double mx = rho0 * vx;
            double my = rho0 * vy;
            double en = p0 * INV_GM1 + 0.5 * rho0 * (vx * vx + vy * vy) + 0.5 * (bx * bx + by * by);
            int idx = j * GRID_N + i;
            u[O_RHO + idx] = rho0;
            u[O_MX + idx] = mx;
            u[O_MY + idx] = my;
            u[O_BX + idx] = bx;
            u[O_BY + idx] = by;
            u[O_EN + idx] = en;
        }
    }
}

static double max_wave_speed(const double *u) {
    double vmax = 1.0e-6;
    for (int idx = 0; idx < CELLS; idx++) {
        double r = fmax_d(u[O_RHO + idx], RHO_FLOOR);
        double mx = u[O_MX + idx];
        double my = u[O_MY + idx];
        double bx = u[O_BX + idx];
        double by = u[O_BY + idx];
        double en = u[O_EN + idx];
        double p = pressure_of(r, mx, my, bx, by, en);
        double sx = fabs_d(mx / r) + fast_speed(r, p, bx, by, bx);
        double sy = fabs_d(my / r) + fast_speed(r, p, bx, by, by);
        vmax = fmax_d(vmax, fmax_d(sx, sy));
    }
    return vmax;
}

static double recon_l(const double *u, int off, int im, int i0, int ip) {
    double v0 = u[off + i0];
    return v0 + 0.5 * minmod(v0 - u[off + im], u[off + ip] - v0);
}

static double recon_r(const double *u, int off, int i0, int ip, int ipp) {
    double vp = u[off + ip];
    return vp - 0.5 * minmod(vp - u[off + i0], u[off + ipp] - vp);
}

static void apply_x_fluxes(const double *u, double *un, double lam) {
    for (int j = 0; j < GRID_N; j++) {
        int row = j * GRID_N;
        for (int i = 0; i < GRID_N; i++) {
            int im = row + ((i + GRID_N - 1) & (GRID_N - 1));
            int i0 = row + i;
            int ip = row + ((i + 1) & (GRID_N - 1));
            int ipp = row + ((i + 2) & (GRID_N - 1));
            Flux6 f = rusanov_flux_1d(
                recon_l(u, O_RHO, im, i0, ip), recon_l(u, O_MX, im, i0, ip),
                recon_l(u, O_MY, im, i0, ip), recon_l(u, O_BX, im, i0, ip),
                recon_l(u, O_BY, im, i0, ip), recon_l(u, O_EN, im, i0, ip),
                recon_r(u, O_RHO, i0, ip, ipp), recon_r(u, O_MX, i0, ip, ipp),
                recon_r(u, O_MY, i0, ip, ipp), recon_r(u, O_BX, i0, ip, ipp),
                recon_r(u, O_BY, i0, ip, ipp), recon_r(u, O_EN, i0, ip, ipp)
            );
            un[O_RHO + i0] = un[O_RHO + i0] - lam * f.f_rho;
            un[O_MX + i0] = un[O_MX + i0] - lam * f.f_mn;
            un[O_MY + i0] = un[O_MY + i0] - lam * f.f_mt;
            un[O_BX + i0] = un[O_BX + i0] - lam * f.f_bn;
            un[O_BY + i0] = un[O_BY + i0] - lam * f.f_bt;
            un[O_EN + i0] = un[O_EN + i0] - lam * f.f_en;
            un[O_RHO + ip] = un[O_RHO + ip] + lam * f.f_rho;
            un[O_MX + ip] = un[O_MX + ip] + lam * f.f_mn;
            un[O_MY + ip] = un[O_MY + ip] + lam * f.f_mt;
            un[O_BX + ip] = un[O_BX + ip] + lam * f.f_bn;
            un[O_BY + ip] = un[O_BY + ip] + lam * f.f_bt;
            un[O_EN + ip] = un[O_EN + ip] + lam * f.f_en;
        }
    }
}

static void apply_y_fluxes(const double *u, double *un, double lam) {
    for (int j = 0; j < GRID_N; j++) {
        int jm = ((j + GRID_N - 1) & (GRID_N - 1)) * GRID_N;
        int j0 = j * GRID_N;
        int jp = ((j + 1) & (GRID_N - 1)) * GRID_N;
        int jpp = ((j + 2) & (GRID_N - 1)) * GRID_N;
        for (int i = 0; i < GRID_N; i++) {
            int im = jm + i;
            int i0 = j0 + i;
            int ip = jp + i;
            int ipp = jpp + i;
            Flux6 g = rusanov_flux_1d(
                recon_l(u, O_RHO, im, i0, ip), recon_l(u, O_MY, im, i0, ip),
                recon_l(u, O_MX, im, i0, ip), recon_l(u, O_BY, im, i0, ip),
                recon_l(u, O_BX, im, i0, ip), recon_l(u, O_EN, im, i0, ip),
                recon_r(u, O_RHO, i0, ip, ipp), recon_r(u, O_MY, i0, ip, ipp),
                recon_r(u, O_MX, i0, ip, ipp), recon_r(u, O_BY, i0, ip, ipp),
                recon_r(u, O_BX, i0, ip, ipp), recon_r(u, O_EN, i0, ip, ipp)
            );
            un[O_RHO + i0] = un[O_RHO + i0] - lam * g.f_rho;
            un[O_MX + i0] = un[O_MX + i0] - lam * g.f_mt;
            un[O_MY + i0] = un[O_MY + i0] - lam * g.f_mn;
            un[O_BX + i0] = un[O_BX + i0] - lam * g.f_bt;
            un[O_BY + i0] = un[O_BY + i0] - lam * g.f_bn;
            un[O_EN + i0] = un[O_EN + i0] - lam * g.f_en;
            un[O_RHO + ip] = un[O_RHO + ip] + lam * g.f_rho;
            un[O_MX + ip] = un[O_MX + ip] + lam * g.f_mt;
            un[O_MY + ip] = un[O_MY + ip] + lam * g.f_mn;
            un[O_BX + ip] = un[O_BX + ip] + lam * g.f_bt;
            un[O_BY + ip] = un[O_BY + ip] + lam * g.f_bn;
            un[O_EN + ip] = un[O_EN + ip] + lam * g.f_en;
        }
    }
}

static void step_rk2(double *u, double *u1, double *u2, double dt) {
    double lam = dt / DX;
    for (int k = 0; k < BUF_LEN; k++) {
        u1[k] = u[k];
    }
    apply_x_fluxes(u, u1, lam);
    apply_y_fluxes(u, u1, lam);
    for (int k = 0; k < BUF_LEN; k++) {
        u2[k] = u1[k];
    }
    apply_x_fluxes(u1, u2, lam);
    apply_y_fluxes(u1, u2, lam);
    for (int k = 0; k < BUF_LEN; k++) {
        u[k] = 0.5 * (u[k] + u2[k]);
    }
}

static uint64_t fnv64_range(uint64_t h, const double *a, int len) {
    for (int i = 0; i < len; i++) {
        uint64_t bits = 0;
        double x = a[i];
        if (x != 0.0) {
            memcpy(&bits, &x, sizeof(bits));
        }
        h = (h ^ bits) * FNV64_PRIME;
    }
    return h;
}

static MhdSummary summarize_state(const double *u) {
    double cell_area = DX * DX;
    double mass = 0.0;
    double en = 0.0;
    double ek = 0.0;
    double eb = 0.0;
    double eth = 0.0;
    double fbx = 0.0;
    double fby = 0.0;
    double divb_sq = 0.0;
    double max_cf = 0.0;
    for (int j = 0; j < GRID_N; j++) {
        int jm = ((j + GRID_N - 1) & (GRID_N - 1)) * GRID_N;
        int j0 = j * GRID_N;
        int jp = ((j + 1) & (GRID_N - 1)) * GRID_N;
        for (int i = 0; i < GRID_N; i++) {
            int im = (i + GRID_N - 1) & (GRID_N - 1);
            int ip = (i + 1) & (GRID_N - 1);
            int idx = j0 + i;
            double r = fmax_d(u[O_RHO + idx], RHO_FLOOR);
            double mx = u[O_MX + idx];
            double my = u[O_MY + idx];
            double bx = u[O_BX + idx];
            double by = u[O_BY + idx];
            double e = u[O_EN + idx];
            double k_c = 0.5 * (mx * mx + my * my) / r;
            double b_c = 0.5 * (bx * bx + by * by);
            double p = fmax_d(GM1 * (e - k_c - b_c), PRES_FLOOR);
            mass = mass + u[O_RHO + idx] * cell_area;
            en = en + e * cell_area;
            ek = ek + k_c * cell_area;
            eb = eb + b_c * cell_area;
            eth = eth + (p * INV_GM1) * cell_area;
            fbx = fbx + bx * cell_area;
            fby = fby + by * cell_area;
            double dbx = (u[O_BX + j0 + ip] - u[O_BX + j0 + im]) / (2.0 * DX);
            double dby = (u[O_BY + jp + i] - u[O_BY + jm + i]) / (2.0 * DX);
            double dv = dbx + dby;
            divb_sq = divb_sq + dv * dv * cell_area;
            double cfx = fast_speed(r, p, bx, by, bx);
            double cfy = fast_speed(r, p, bx, by, by);
            max_cf = fmax_d(max_cf, fmax_d(cfx, cfy));
        }
    }
    MhdSummary s;
    s.mass = mass;
    s.en = en;
    s.ek = ek;
    s.eb = eb;
    s.eth = eth;
    s.flux_bx = fbx;
    s.flux_by = fby;
    s.divb_l2 = sqrt(divb_sq);
    s.max_cf = max_cf;
    s.hash = fnv64_range(FNV64_OFFSET, u, BUF_LEN);
    return s;
}

static int parse_pos_int(const char *s, int def_val) {
    if (s == NULL || s[0] == '\0') {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9' || acc > 100000) {
            return def_val;
        }
        acc = acc * 10 + (s[i] - '0');
    }
    return (acc > 0 && acc <= 1000000) ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int steps = BASE_STEPS * scale;
    double *u = (double *)calloc((size_t)BUF_LEN, sizeof(double));
    double *u1 = (double *)calloc((size_t)BUF_LEN, sizeof(double));
    double *u2 = (double *)calloc((size_t)BUF_LEN, sizeof(double));
    if (u == NULL || u1 == NULL || u2 == NULL) {
        free(u);
        free(u1);
        free(u2);
        return 1;
    }
    init_orszag_tang(u);
    MhdSummary s0 = summarize_state(u);
    double sim_time = 0.0;
    for (int step = 0; step < steps; step++) {
        double vmax = max_wave_speed(u);
        double dt = CFL * DX / vmax;
        if (dt > DT_MAX) {
            dt = DT_MAX;
        }
        step_rk2(u, u1, u2, dt);
        sim_time = sim_time + dt;
    }
    MhdSummary sf = summarize_state(u);
    double merr = fabs_d(sf.mass - s0.mass);
    double eerr = fabs_d(sf.en - s0.en);
    double bxerr = fabs_d(sf.flux_bx - s0.flux_bx);
    double byerr = fabs_d(sf.flux_by - s0.flux_by);
    printf(
        "bench=sim_mhd_plasma_2d scale=%d n=%d steps=%d sim_time_e6=%lld\n"
        "invariants mass0_e6=%lld mass_e6=%lld mass_err_e12=%lld "
        "en0_e6=%lld en_e6=%lld en_err_e12=%lld "
        "flux_bx_err_e12=%lld flux_by_err_e12=%lld\n"
        "energy ek_e6=%lld eb_e6=%lld eth_e6=%lld divb_l2_e6=%lld max_cf_e6=%lld "
        "fnv64=%016llx\n",
        scale, GRID_N, steps, (long long)round_i64(sim_time * 1.0e6),
        (long long)round_i64(s0.mass * 1.0e6), (long long)round_i64(sf.mass * 1.0e6),
        (long long)round_i64(merr * 1.0e12),
        (long long)round_i64(s0.en * 1.0e6), (long long)round_i64(sf.en * 1.0e6),
        (long long)round_i64(eerr * 1.0e12),
        (long long)round_i64(bxerr * 1.0e12), (long long)round_i64(byerr * 1.0e12),
        (long long)round_i64(sf.ek * 1.0e6), (long long)round_i64(sf.eb * 1.0e6),
        (long long)round_i64(sf.eth * 1.0e6), (long long)round_i64(sf.divb_l2 * 1.0e6),
        (long long)round_i64(sf.max_cf * 1.0e6), (unsigned long long)sf.hash
    );
    free(u);
    free(u1);
    free(u2);
    return 0;
}
