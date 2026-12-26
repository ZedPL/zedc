/*
 * 2D Compressible Euler CFD Solver: Roe Approximate Riemann Flux + Minmod MUSCL (C99).
 *
 * Implements on an NxN domain ([0, 1]^2, N = 64, dx = dy = 1/64, gamma = 1.4):
 *   - 2D Sod / cylindrical blast-wave initial condition with asymmetric shear-step region
 *   - 2nd-order MUSCL piecewise-linear primitive reconstruction with minmod slope limiter
 *   - Roe approximate Riemann solver with Harten-Hyman acoustic entropy fix
 *   - Reflective slip-wall boundaries guaranteeing exact discrete mass & energy conservation
 *   - 2-stage SSP-RK2 (Heun) time integration with adaptive CFL stepping (CFL = 0.40)
 *   - Bit-exact 64-bit FNV-1a verification digest matching Pure-Zed implementation.
 */


#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define GRID_N 64
#define CELLS (GRID_N * GRID_N)
#define BASE_STEPS 40

static const double GAMMA = 1.4;
static const double GM1 = 0.4;
static const double INV_GM1 = 2.5;
static const double DX = 1.0 / 64.0;
static const double INV_DX = 64.0;
static const double CFL = 0.40;
static const double DT_MAX = 0.005;
static const double RHO_MIN = 1.0e-6;
static const double P_MIN = 1.0e-6;
static const double C2_MIN = 1.0e-12;
static const double ENTROPY_FRAC = 0.1;
static const double SCALE_E6 = 1.0e6;
static const double SCALE_E9 = 1.0e9;

static const uint64_t FNV64_OFF_HI = 3421674724ULL;
static const uint64_t FNV64_OFF_LO = 2216829733ULL;
static const uint64_t FNV64_PRIME_LO = 435ULL;
static const uint64_t FNV64_PRIME_HI_SHIFT = 256ULL;
static const uint64_t U32_MASK = 4294967295ULL;

typedef struct {
    uint64_t hi;
    uint64_t lo;
} Hash64;

typedef struct {
    double frho;
    double fmn;
    double fmt;
    double fen;
} RoeFlux;

typedef struct {
    double *rho;
    double *mx;
    double *my;
    double *en;
} Fields;

static double fmin2(double a, double b) { return a < b ? a : b; }
static double fmax2(double a, double b) { return a > b ? a : b; }
static double abs_f64(double x) { return x < 0.0 ? 0.0 - x : x; }

static int64_t round_i64(double x) {
    double adj = x >= 0.0 ? x + 0.5 : x - 0.5;
    return (int64_t)adj;
}

static Hash64 fnv64_step(Hash64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    uint64_t v_lo = uv & U32_MASK;
    uint64_t v_hi = (uv >> 32) & U32_MASK;
    uint64_t xlo = h.lo ^ v_lo;
    uint64_t xhi = h.hi ^ v_hi;
    uint64_t plo = xlo * FNV64_PRIME_LO;
    uint64_t nlo = plo & U32_MASK;
    uint64_t nhi = (xhi * FNV64_PRIME_LO + xlo * FNV64_PRIME_HI_SHIFT + (plo >> 32)) & U32_MASK;
    Hash64 out = {nhi, nlo};
    return out;
}

static double minmod(double a, double b) {
    if (a > 0.0 && b > 0.0) {
        return fmin2(a, b);
    } else if (a < 0.0 && b < 0.0) {
        return fmax2(a, b);
    } else {
        return 0.0;
    }
}

static int mirror_idx(int k) {
    if (k < 0) {
        return -1 - k;
    } else if (k >= GRID_N) {
        return 2 * GRID_N - 1 - k;
    } else {
        return k;
    }
}

static double mirror_sign(int k) {
    return (k < 0 || k >= GRID_N) ? -1.0 : 1.0;
}

static int axis_cell(int line, int pos, int is_y) {
    return is_y ? (pos * GRID_N + line) : (line * GRID_N + pos);
}

static double entropy_fix(double lam, double delta) {
    double a = abs_f64(lam);
    if (a >= delta) {
        return a;
    } else {
        return (lam * lam + delta * delta) / (2.0 * delta);
    }
}

static RoeFlux roe_face_flux(
    double rho_l,
    double un_l,
    double ut_l,
    double p_l,
    double rho_r,
    double un_r,
    double ut_r,
    double p_r
) {
    double rl = fmax2(rho_l, RHO_MIN);
    double pl = fmax2(p_l, P_MIN);
    double rr = fmax2(rho_r, RHO_MIN);
    double pr = fmax2(p_r, P_MIN);

    double el = pl * INV_GM1 + 0.5 * rl * (un_l * un_l + ut_l * ut_l);
    double er = pr * INV_GM1 + 0.5 * rr * (un_r * un_r + ut_r * ut_r);
    double hl = (el + pl) / rl;
    double hr = (er + pr) / rr;

    double srl = sqrt(rl);
    double srr = sqrt(rr);
    double inv_s = 1.0 / (srl + srr);

    double rho_t = srl * srr;
    double un_t = (srl * un_l + srr * un_r) * inv_s;
    double ut_t = (srl * ut_l + srr * ut_r) * inv_s;
    double h_t = (srl * hl + srr * hr) * inv_s;
    double q2_t = un_t * un_t + ut_t * ut_t;
    double c2_t = fmax2(GM1 * (h_t - 0.5 * q2_t), C2_MIN);
    double c_t = sqrt(c2_t);

    double drho = rr - rl;
    double dun = un_r - un_l;
    double dut = ut_r - ut_l;
    double dp = pr - pl;

    double inv_2c2 = 0.5 / c2_t;
    double a1 = (dp - rho_t * c_t * dun) * inv_2c2;
    double a2 = drho - dp / c2_t;
    double a3 = rho_t * dut;
    double a4 = (dp + rho_t * c_t * dun) * inv_2c2;

    double delta = ENTROPY_FRAC * c_t;
    double l1 = entropy_fix(un_t - c_t, delta);
    double l2 = abs_f64(un_t);
    double l3 = l2;
    double l4 = entropy_fix(un_t + c_t, delta);

    double w1 = l1 * a1;
    double w2 = l2 * a2;
    double w3 = l3 * a3;
    double w4 = l4 * a4;

    double d0 = w1 + w2 + w4;
    double d1 = w1 * (un_t - c_t) + w2 * un_t + w4 * (un_t + c_t);
    double d2 = (w1 + w2 + w4) * ut_t + w3;
    double d3 = w1 * (h_t - un_t * c_t) + w2 * (0.5 * q2_t) + w3 * ut_t + w4 * (h_t + un_t * c_t);

    double f0_l = rl * un_l;
    double f1_l = rl * un_l * un_l + pl;
    double f2_l = rl * un_l * ut_l;
    double f3_l = (el + pl) * un_l;

    double f0_r = rr * un_r;
    double f1_r = rr * un_r * un_r + pr;
    double f2_r = rr * un_r * ut_r;
    double f3_r = (er + pr) * un_r;

    RoeFlux out;
    out.frho = 0.5 * (f0_l + f0_r - d0);
    out.fmn = 0.5 * (f1_l + f1_r - d1);
    out.fmt = 0.5 * (f2_l + f2_r - d2);
    out.fen = 0.5 * (f3_l + f3_r - d3);
    return out;
}

static void init_fields(Fields u, double *mass0_out, double *energy0_out) {
    double mass0 = 0.0;
    double energy0 = 0.0;
    for (int iy = 0; iy < GRID_N; iy++) {
        double y = ((double)iy + 0.5) * DX;
        for (int ix = 0; ix < GRID_N; ix++) {
            double x = ((double)ix + 0.5) * DX;
            double dx_c = x - 0.5;
            double dy_c = y - 0.5;
            double r2 = dx_c * dx_c + dy_c * dy_c;
            double rho, vx, vy, p;
            if (r2 <= 0.04) {
                rho = 1.0;
                vx = 0.0;
                vy = 0.0;
                p = 1.0;
            } else if (x < 0.35) {
                rho = 0.5;
                vx = 0.15;
                vy = -0.05;
                p = 0.4;
            } else {
                rho = 0.125;
                vx = 0.0;
                vy = 0.0;
                p = 0.1;
            }
            int idx = iy * GRID_N + ix;
            double mx = rho * vx;
            double my = rho * vy;
            double en = p * INV_GM1 + 0.5 * rho * (vx * vx + vy * vy);
            u.rho[idx] = rho;
            u.mx[idx] = mx;
            u.my[idx] = my;
            u.en[idx] = en;
            mass0 += rho * DX * DX;
            energy0 += en * DX * DX;
        }
    }
    *mass0_out = mass0;
    *energy0_out = energy0;
}

static void cons_to_prim(Fields u, double *vx_out, double *vy_out, double *p_out) {
    for (int idx = 0; idx < CELLS; idx++) {
        double r = fmax2(u.rho[idx], RHO_MIN);
        double vx = u.mx[idx] / r;
        double vy = u.my[idx] / r;
        double ke = 0.5 * r * (vx * vx + vy * vy);
        double p = fmax2(GM1 * (u.en[idx] - ke), P_MIN);
        vx_out[idx] = vx;
        vy_out[idx] = vy;
        p_out[idx] = p;
    }
}

static double compute_dt(Fields u, const double *vx, const double *vy, const double *p) {
    double mw = 1.0e-6;
    for (int idx = 0; idx < CELLS; idx++) {
        double r = fmax2(u.rho[idx], RHO_MIN);
        double c = sqrt(GAMMA * p[idx] / r);
        double w = abs_f64(vx[idx]) + abs_f64(vy[idx]) + 2.0 * c;
        if (w > mw) {
            mw = w;
        }
    }
    return fmin2(DT_MAX, CFL * DX / mw);
}

static void zero_fields(Fields rhs) {
    for (int idx = 0; idx < CELLS; idx++) {
        rhs.rho[idx] = 0.0;
        rhs.mx[idx] = 0.0;
        rhs.my[idx] = 0.0;
        rhs.en[idx] = 0.0;
    }
}

static void sweep_axis_roe(
    const double *rho,
    const double *vx,
    const double *vy,
    const double *p,
    Fields rhs,
    int is_y
) {
    const double *vn_arr = is_y ? vy : vx;
    const double *vt_arr = is_y ? vx : vy;
    double *rmn = is_y ? rhs.my : rhs.mx;
    double *rmt = is_y ? rhs.mx : rhs.my;

    for (int line = 0; line < GRID_N; line++) {
        for (int f = 0; f <= GRID_N; f++) {
            int i0 = axis_cell(line, mirror_idx(f - 2), is_y);
            int i1 = axis_cell(line, mirror_idx(f - 1), is_y);
            int i2 = axis_cell(line, mirror_idx(f), is_y);
            int i3 = axis_cell(line, mirror_idx(f + 1), is_y);

            double s0 = mirror_sign(f - 2);
            double s1 = mirror_sign(f - 1);
            double s2 = mirror_sign(f);
            double s3 = mirror_sign(f + 1);

            double r0 = rho[i0], r1 = rho[i1], r2 = rho[i2], r3 = rho[i3];
            double dr_l = minmod(r1 - r0, r2 - r1);
            double dr_r = minmod(r2 - r1, r3 - r2);
            double rho_l = r1 + 0.5 * dr_l;
            double rho_r = r2 - 0.5 * dr_r;

            double un0 = s0 * vn_arr[i0], un1 = s1 * vn_arr[i1];
            double un2 = s2 * vn_arr[i2], un3 = s3 * vn_arr[i3];
            double dun_l = minmod(un1 - un0, un2 - un1);
            double dun_r = minmod(un2 - un1, un3 - un2);
            double un_l = un1 + 0.5 * dun_l;
            double un_r = un2 - 0.5 * dun_r;

            double ut0 = vt_arr[i0], ut1 = vt_arr[i1], ut2 = vt_arr[i2], ut3 = vt_arr[i3];
            double dut_l = minmod(ut1 - ut0, ut2 - ut1);
            double dut_r = minmod(ut2 - ut1, ut3 - ut2);
            double ut_l = ut1 + 0.5 * dut_l;
            double ut_r = ut2 - 0.5 * dut_r;

            double p0 = p[i0], p1 = p[i1], p2 = p[i2], p3 = p[i3];
            double dp_l = minmod(p1 - p0, p2 - p1);
            double dp_r = minmod(p2 - p1, p3 - p2);
            double p_l = p1 + 0.5 * dp_l;
            double p_r = p2 - 0.5 * dp_r;

            RoeFlux fl = roe_face_flux(rho_l, un_l, ut_l, p_l, rho_r, un_r, ut_r, p_r);

            if (f > 0) {
                int cl = axis_cell(line, f - 1, is_y);
                rhs.rho[cl] = rhs.rho[cl] - INV_DX * fl.frho;
                rmn[cl] = rmn[cl] - INV_DX * fl.fmn;
                rmt[cl] = rmt[cl] - INV_DX * fl.fmt;
                rhs.en[cl] = rhs.en[cl] - INV_DX * fl.fen;
            }
            if (f < GRID_N) {
                int cr = axis_cell(line, f, is_y);
                rhs.rho[cr] = rhs.rho[cr] + INV_DX * fl.frho;
                rmn[cr] = rmn[cr] + INV_DX * fl.fmn;
                rmt[cr] = rmt[cr] + INV_DX * fl.fmt;
                rhs.en[cr] = rhs.en[cr] + INV_DX * fl.fen;
            }
        }
    }
}

static void euler_stage1(Fields u, Fields rhs, double dt, Fields out) {
    for (int idx = 0; idx < CELLS; idx++) {
        double r = fmax2(u.rho[idx] + dt * rhs.rho[idx], RHO_MIN);
        double mx = u.mx[idx] + dt * rhs.mx[idx];
        double my = u.my[idx] + dt * rhs.my[idx];
        double ke = 0.5 * (mx * mx + my * my) / r;
        double en = fmax2(u.en[idx] + dt * rhs.en[idx], ke + P_MIN * INV_GM1);
        out.rho[idx] = r;
        out.mx[idx] = mx;
        out.my[idx] = my;
        out.en[idx] = en;
    }
}

static void euler_stage2(Fields u0, Fields u1, Fields rhs, double dt, Fields out) {
    for (int idx = 0; idx < CELLS; idx++) {
        double r = fmax2(0.5 * (u0.rho[idx] + u1.rho[idx] + dt * rhs.rho[idx]), RHO_MIN);
        double mx = 0.5 * (u0.mx[idx] + u1.mx[idx] + dt * rhs.mx[idx]);
        double my = 0.5 * (u0.my[idx] + u1.my[idx] + dt * rhs.my[idx]);
        double ke = 0.5 * (mx * mx + my * my) / r;
        double en = fmax2(0.5 * (u0.en[idx] + u1.en[idx] + dt * rhs.en[idx]), ke + P_MIN * INV_GM1);
        out.rho[idx] = r;
        out.mx[idx] = mx;
        out.my[idx] = my;
        out.en[idx] = en;
    }
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) {
        return def_val;
    }
    int acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] >= '0' && s[i] <= '9') {
            acc = acc * 10 + (s[i] - '0');
        } else {
            return def_val;
        }
    }
    return acc > 0 ? acc : def_val;
}

int main(int argc, char **argv) {
    int scale = argc > 1 ? parse_pos_int(argv[1], 1) : 1;
    if (scale > 8) {
        scale = 8;
    }
    int steps = BASE_STEPS * scale;

    double *buf = (double *)calloc((size_t)(15 * CELLS), sizeof(double));
    if (!buf) {
        return 1;
    }
    Fields u = {buf, buf + CELLS, buf + 2 * CELLS, buf + 3 * CELLS};
    Fields u1 = {buf + 4 * CELLS, buf + 5 * CELLS, buf + 6 * CELLS, buf + 7 * CELLS};
    Fields rhs = {buf + 8 * CELLS, buf + 9 * CELLS, buf + 10 * CELLS, buf + 11 * CELLS};
    double *vx = buf + 12 * CELLS;
    double *vy = buf + 13 * CELLS;
    double *p = buf + 14 * CELLS;

    double mass0 = 0.0;
    double energy0 = 0.0;
    init_fields(u, &mass0, &energy0);

    double sim_time = 0.0;
    for (int step = 0; step < steps; step++) {
        cons_to_prim(u, vx, vy, p);
        double dt = compute_dt(u, vx, vy, p);

        zero_fields(rhs);
        sweep_axis_roe(u.rho, vx, vy, p, rhs, 0);
        sweep_axis_roe(u.rho, vx, vy, p, rhs, 1);
        euler_stage1(u, rhs, dt, u1);

        cons_to_prim(u1, vx, vy, p);
        zero_fields(rhs);
        sweep_axis_roe(u1.rho, vx, vy, p, rhs, 0);
        sweep_axis_roe(u1.rho, vx, vy, p, rhs, 1);
        euler_stage2(u, u1, rhs, dt, u);

        sim_time += dt;
    }

    double mass = 0.0;
    double energy = 0.0;
    double max_p = 0.0;
    double max_mach = 0.0;
    Hash64 dig = {FNV64_OFF_HI, FNV64_OFF_LO};

    for (int idx = 0; idx < CELLS; idx++) {
        double r = u.rho[idx];
        double mx = u.mx[idx];
        double my = u.my[idx];
        double en = u.en[idx];
        double vxi = mx / r;
        double vyi = my / r;
        double ke = 0.5 * r * (vxi * vxi + vyi * vyi);
        double pi = fmax2(GM1 * (en - ke), P_MIN);
        double c = sqrt(GAMMA * pi / r);
        double mach = sqrt(vxi * vxi + vyi * vyi) / c;
        mass += r * DX * DX;
        energy += en * DX * DX;
        if (pi > max_p) {
            max_p = pi;
        }
        if (mach > max_mach) {
            max_mach = mach;
        }
        dig = fnv64_step(dig, round_i64(r * SCALE_E6));
        dig = fnv64_step(dig, round_i64(mx * SCALE_E6));
        dig = fnv64_step(dig, round_i64(my * SCALE_E6));
        dig = fnv64_step(dig, round_i64(en * SCALE_E6));
    }

    printf(
        "sim_euler_2d_roe_riemann scale=%d nx=%d ny=%d steps=%d sim_time_e6=%lld "
        "mass0_e6=%lld mass_e6=%lld mass_err_e9=%lld energy0_e6=%lld energy_e6=%lld "
        "energy_err_e9=%lld max_p_e6=%lld max_mach_e6=%lld fnv64=%08llx%08llx\n",
        scale,
        GRID_N,
        GRID_N,
        steps,
        (long long)round_i64(sim_time * SCALE_E6),
        (long long)round_i64(mass0 * SCALE_E6),
        (long long)round_i64(mass * SCALE_E6),
        (long long)round_i64(abs_f64(mass - mass0) * SCALE_E9),
        (long long)round_i64(energy0 * SCALE_E6),
        (long long)round_i64(energy * SCALE_E6),
        (long long)round_i64(abs_f64(energy - energy0) * SCALE_E9),
        (long long)round_i64(max_p * SCALE_E6),
        (long long)round_i64(max_mach * SCALE_E6),
        (unsigned long long)dig.hi,
        (unsigned long long)dig.lo
    );

    free(buf);
    return 0;
}
