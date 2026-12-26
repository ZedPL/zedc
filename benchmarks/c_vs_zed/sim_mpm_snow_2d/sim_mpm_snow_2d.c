/* 2D MLS-MPM (Moving Least Squares Material Point Method) Snow Continuum Simulation (C99).
 *
 * Simulates two colliding elastic-plastic snowballs under gravity on a 32x32 Cartesian grid
 * (1024 particles, 15 base timesteps):
 *   - Quadratic B-spline 3x3 Particle-to-Grid (P2G) APIC momentum & Fixed Corotated stress scatter
 *   - Exact 2D polar decomposition & closed-form 2D SVD snow plasticity (singular value clamping)
 *   - Smooth rational Padé exponential snow hardening law (zero libm exp dependency)
 *   - Grid momentum-to-velocity conversion, gravity, and separating wall boundary conditions
 *   - Quadratic B-spline 3x3 Grid-to-Particle (G2P) APIC velocity, affine C, and F update
 * Parity: Strict IEEE-754 bit-exact f64 parity with Pure-Zed (-ffp-contract=off).
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    GRID_N = 32,
    GRID_LEN = GRID_N * GRID_N,
    BOUND = 2,
    N_HALF = 512,
    N_PART = N_HALF * 2,
    BASE_STEPS = 15
};

static const double DX = 1.0 / 32.0;
static const double INV_DX = 32.0;
static const double DT = 0.0005;
static const double GRAV_Y = -9.8;
static const double RHO0 = 400.0;
static const double E0 = 140000.0;
static const double NU = 0.2;
static const double HARDENING = 10.0;
static const double CRIT_COMP = 0.975;
static const double CRIT_STRETCH = 1.0075;
static const double JP_MIN = 0.1;
static const double JP_MAX = 20.0;
static const double HARD_CLAMP = 4.0;
static const double EPS_NORM = 1.0e-12;

typedef struct {
    double p_mass, mu0, lam0, stress_scale, c_scale;
} SimCfg;

typedef struct {
    double f00, f01, f10, f11, jp;
} PlasticOut;

typedef struct {
    double x[N_PART], y[N_PART], vx[N_PART], vy[N_PART];
    double c00[N_PART], c01[N_PART], c10[N_PART], c11[N_PART];
    double f00[N_PART], f01[N_PART], f10[N_PART], f11[N_PART], jp[N_PART];
    double gm[GRID_LEN], gvx[GRID_LEN], gvy[GRID_LEN];
} MpmState;

static double clamp_f64(double v, double lo, double hi) {
    return (v < lo) ? lo : ((v > hi) ? hi : v);
}

static int clamp_int(int v, int lo, int hi) {
    return (v < lo) ? lo : ((v > hi) ? hi : v);
}

static int64_t round_i64(double v) {
    return (int64_t)((v >= 0.0) ? (v + 0.5) : (v - 0.5));
}

static double pade_exp(double x) {
    double xc = clamp_f64(x, -HARD_CLAMP, HARD_CLAMP);
    double y = xc * 0.25;
    double y2 = y * y;
    double y3 = y2 * y;
    double r = (1.0 + 0.5 * y + 0.1 * y2 + y3 / 120.0) /
               (1.0 - 0.5 * y + 0.1 * y2 - y3 / 120.0);
    double r2 = r * r;
    return r2 * r2;
}

static uint64_t fnv64_i64(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h = (h ^ ((u >> (k * 8)) & 255ULL)) * 1099511628211ULL;
    }
    return h;
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || s[0] == '\0') {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        unsigned char b = (unsigned char)s[i];
        if (b >= '0' && b <= '9' && acc * 10 + (int64_t)(b - '0') <= 1000000) {
            acc = acc * 10 + (int64_t)(b - '0');
        } else {
            return def_val;
        }
    }
    return (acc > 0) ? acc : def_val;
}

static double bspline_w(int k, double f) {
    if (k == 0) {
        return 0.5 * (1.5 - f) * (1.5 - f);
    }
    if (k == 1) {
        return 0.75 - (f - 1.0) * (f - 1.0);
    }
    return 0.5 * (f - 0.5) * (f - 0.5);
}

static void init_ball(MpmState *st, int offset, double cx, double cy,
                      double vx0, double vy0, uint64_t seed) {
    uint64_t s = seed;
    int placed = 0;
    while (placed < N_HALF) {
        s = (s * 1103515245ULL + 12345ULL) & 2147483647ULL;
        double ux = (double)s / 1073741824.0 - 1.0;
        s = (s * 1103515245ULL + 12345ULL) & 2147483647ULL;
        double uy = (double)s / 1073741824.0 - 1.0;
        if (ux * ux + uy * uy <= 1.0) {
            int idx = offset + placed;
            st->x[idx] = cx + ux * 0.12;
            st->y[idx] = cy + uy * 0.12;
            st->vx[idx] = vx0;
            st->vy[idx] = vy0;
            st->c00[idx] = 0.0;
            st->c01[idx] = 0.0;
            st->c10[idx] = 0.0;
            st->c11[idx] = 0.0;
            st->f00[idx] = 1.0;
            st->f01[idx] = 0.0;
            st->f10[idx] = 0.0;
            st->f11[idx] = 1.0;
            st->jp[idx] = 1.0;
            placed++;
        }
    }
}

static void init_state(MpmState *st) {
    init_ball(st, 0, 0.35, 0.60, 1.5, 0.1, 42ULL);
    init_ball(st, N_HALF, 0.65, 0.56, -1.5, -0.1, 1337ULL);
    for (int i = 0; i < GRID_LEN; i++) {
        st->gm[i] = 0.0;
        st->gvx[i] = 0.0;
        st->gvy[i] = 0.0;
    }
}

static void p2g_pass(MpmState *st, const SimCfg *cfg) {
    for (int i = 0; i < GRID_LEN; i++) {
        st->gm[i] = 0.0;
        st->gvx[i] = 0.0;
        st->gvy[i] = 0.0;
    }
    for (int p = 0; p < N_PART; p++) {
        double px = st->x[p], py = st->y[p];
        double f00 = st->f00[p], f01 = st->f01[p], f10 = st->f10[p], f11 = st->f11[p];
        double h = pade_exp(HARDENING * (1.0 - st->jp[p]));
        double mu = cfg->mu0 * h, lam = cfg->lam0 * h;
        double pe = f00 + f11, pf = f10 - f01;
        double pr = sqrt(pe * pe + pf * pf);
        double rc = (pr > EPS_NORM) ? (pe / pr) : 1.0;
        double rs = (pr > EPS_NORM) ? (pf / pr) : 0.0;
        double lj = lam * (f00 * f11 - f01 * f10 - 1.0);
        double p00 = 2.0 * mu * (f00 - rc) + lj * f11;
        double p01 = 2.0 * mu * (f01 + rs) - lj * f10;
        double p10 = 2.0 * mu * (f10 - rs) - lj * f01;
        double p11 = 2.0 * mu * (f11 - rc) + lj * f00;
        double a00 = cfg->stress_scale * (p00 * f00 + p01 * f01) + cfg->p_mass * st->c00[p];
        double a01 = cfg->stress_scale * (p00 * f10 + p01 * f11) + cfg->p_mass * st->c01[p];
        double a10 = cfg->stress_scale * (p10 * f00 + p11 * f01) + cfg->p_mass * st->c10[p];
        double a11 = cfg->stress_scale * (p10 * f10 + p11 * f11) + cfg->p_mass * st->c11[p];
        int bx = clamp_int((int)(px * INV_DX - 0.5), 1, GRID_N - 4);
        int by = clamp_int((int)(py * INV_DX - 0.5), 1, GRID_N - 4);
        double fx = px * INV_DX - (double)bx;
        double fy = py * INV_DX - (double)by;
        double mvx = cfg->p_mass * st->vx[p];
        double mvy = cfg->p_mass * st->vy[p];
        for (int gx = 0; gx < 3; gx++) {
            double wxi = bspline_w(gx, fx);
            double dpx = ((double)gx - fx) * DX;
            int row = (bx + gx) * GRID_N + by;
            for (int gy = 0; gy < 3; gy++) {
                double w = wxi * bspline_w(gy, fy);
                double dpy = ((double)gy - fy) * DX;
                int idx = row + gy;
                st->gm[idx] += w * cfg->p_mass;
                st->gvx[idx] += w * (mvx + a00 * dpx + a01 * dpy);
                st->gvy[idx] += w * (mvy + a10 * dpx + a11 * dpy);
            }
        }
    }
}

static void grid_update(MpmState *st) {
    for (int i = 0; i < GRID_N; i++) {
        int base = i * GRID_N;
        for (int j = 0; j < GRID_N; j++) {
            int idx = base + j;
            double m = st->gm[idx];
            if (m > 0.0) {
                double inv_m = 1.0 / m;
                double vx = st->gvx[idx] * inv_m;
                double vy = st->gvy[idx] * inv_m + DT * GRAV_Y;
                if (i < BOUND && vx < 0.0) {
                    vx = 0.0;
                }
                if (i > GRID_N - 1 - BOUND && vx > 0.0) {
                    vx = 0.0;
                }
                if (j < BOUND && vy < 0.0) {
                    vy = 0.0;
                }
                if (j > GRID_N - 1 - BOUND && vy > 0.0) {
                    vy = 0.0;
                }
                st->gvx[idx] = vx;
                st->gvy[idx] = vy;
            }
        }
    }
}

static PlasticOut svd_plasticity(double nf00, double nf01, double nf10, double nf11, double jp_old) {
    double pe = nf00 + nf11, pf = nf10 - nf01;
    double pr = sqrt(pe * pe + pf * pf);
    double rc = (pr > EPS_NORM) ? (pe / pr) : 1.0;
    double rs = (pr > EPS_NORM) ? (pf / pr) : 0.0;
    double sa = rc * nf00 + rs * nf10;
    double sb = rc * nf01 + rs * nf11;
    double sd = -rs * nf01 + rc * nf11;
    double tr_half = 0.5 * (sa + sd);
    double df_half = 0.5 * (sa - sd);
    double hyp = sqrt(df_half * df_half + sb * sb);
    double vc = 1.0, vs = 0.0;
    if (hyp > EPS_NORM) {
        if (df_half >= 0.0) {
            double ex = df_half + hyp;
            double en = sqrt(ex * ex + sb * sb);
            vc = ex / en;
            vs = sb / en;
        } else {
            double ey = hyp - df_half;
            double en = sqrt(sb * sb + ey * ey);
            vc = sb / en;
            vs = ey / en;
        }
    }
    double cs0 = clamp_f64(tr_half + hyp, CRIT_COMP, CRIT_STRETCH);
    double cs1 = clamp_f64(tr_half - hyp, CRIT_COMP, CRIT_STRETCH);
    double njp = clamp_f64(jp_old * ((nf00 * nf11 - nf01 * nf10) / (cs0 * cs1)), JP_MIN, JP_MAX);
    double uc = rc * vc - rs * vs;
    double us = rs * vc + rc * vs;
    PlasticOut out;
    out.f00 = uc * cs0 * vc + us * cs1 * vs;
    out.f01 = uc * cs0 * vs - us * cs1 * vc;
    out.f10 = us * cs0 * vc - uc * cs1 * vs;
    out.f11 = us * cs0 * vs + uc * cs1 * vc;
    out.jp = njp;
    return out;
}

static void g2p_pass(MpmState *st, const SimCfg *cfg) {
    double pos_min = (double)BOUND * DX;
    double pos_max = 1.0 - pos_min;
    for (int p = 0; p < N_PART; p++) {
        double px = st->x[p], py = st->y[p];
        int bx = clamp_int((int)(px * INV_DX - 0.5), 1, GRID_N - 4);
        int by = clamp_int((int)(py * INV_DX - 0.5), 1, GRID_N - 4);
        double fx = px * INV_DX - (double)bx;
        double fy = py * INV_DX - (double)by;
        double nvx = 0.0, nvy = 0.0, nc00 = 0.0, nc01 = 0.0, nc10 = 0.0, nc11 = 0.0;
        for (int gx = 0; gx < 3; gx++) {
            double wxi = bspline_w(gx, fx);
            double dpx = ((double)gx - fx) * DX;
            int row = (bx + gx) * GRID_N + by;
            for (int gy = 0; gy < 3; gy++) {
                double w = wxi * bspline_w(gy, fy);
                double dpy = ((double)gy - fy) * DX;
                int idx = row + gy;
                double vx_g = st->gvx[idx], vy_g = st->gvy[idx];
                double sc = cfg->c_scale * w;
                nvx += w * vx_g;
                nvy += w * vy_g;
                nc00 += sc * vx_g * dpx;
                nc01 += sc * vx_g * dpy;
                nc10 += sc * vy_g * dpx;
                nc11 += sc * vy_g * dpy;
            }
        }
        double m00 = 1.0 + DT * nc00, m01 = DT * nc01;
        double m10 = DT * nc10, m11 = 1.0 + DT * nc11;
        double of00 = st->f00[p], of01 = st->f01[p], of10 = st->f10[p], of11 = st->f11[p];
        PlasticOut pl = svd_plasticity(m00 * of00 + m01 * of10, m00 * of01 + m01 * of11,
                                       m10 * of00 + m11 * of10, m10 * of01 + m11 * of11,
                                       st->jp[p]);
        st->vx[p] = nvx;
        st->vy[p] = nvy;
        st->x[p] = clamp_f64(px + DT * nvx, pos_min, pos_max);
        st->y[p] = clamp_f64(py + DT * nvy, pos_min, pos_max);
        st->c00[p] = nc00;
        st->c01[p] = nc01;
        st->c10[p] = nc10;
        st->c11[p] = nc11;
        st->f00[p] = pl.f00;
        st->f01[p] = pl.f01;
        st->f10[p] = pl.f10;
        st->f11[p] = pl.f11;
        st->jp[p] = pl.jp;
    }
}

int main(int argc, char **argv) {
    int64_t scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int64_t steps = scale * BASE_STEPS;
    double p_vol = 0.25 * DX * DX;
    double c_scale = 4.0 * INV_DX * INV_DX;
    SimCfg cfg = {
        p_vol * RHO0,
        E0 / (2.0 * (1.0 + NU)),
        (E0 * NU) / ((1.0 + NU) * (1.0 - 2.0 * NU)),
        -DT * p_vol * c_scale,
        c_scale
    };
    MpmState *st = (MpmState *)malloc(sizeof(MpmState));
    if (!st) {
        return 1;
    }
    init_state(st);
    for (int64_t s = 0; s < steps; s++) {
        p2g_pass(st, &cfg);
        grid_update(st);
        g2p_pass(st, &cfg);
    }
    double ke = 0.0, sum_x = 0.0, sum_y = 0.0, sum_jp = 0.0;
    uint64_t h = 14695981039346656037ULL;
    for (int p = 0; p < N_PART; p++) {
        double vxi = st->vx[p], vyi = st->vy[p];
        ke += 0.5 * cfg.p_mass * (vxi * vxi + vyi * vyi);
        sum_x += st->x[p];
        sum_y += st->y[p];
        sum_jp += st->jp[p];
        h = fnv64_i64(h, round_i64(st->x[p] * 1.0e6));
        h = fnv64_i64(h, round_i64(st->y[p] * 1.0e6));
        h = fnv64_i64(h, round_i64(vxi * 1.0e6));
        h = fnv64_i64(h, round_i64(vyi * 1.0e6));
    }
    double inv_n = 1.0 / (double)N_PART;
    printf("sim_mpm_snow_2d scale=%lld grid=%dx%d particles=%d steps=%lld ke_e6=%lld cx_e6=%lld cy_e6=%lld jp_e6=%lld chk=%016llx\n",
           (long long)scale, GRID_N, GRID_N, N_PART, (long long)steps,
           (long long)round_i64(ke * 1.0e6), (long long)round_i64(sum_x * inv_n * 1.0e6),
           (long long)round_i64(sum_y * inv_n * 1.0e6), (long long)round_i64(sum_jp * inv_n * 1.0e6),
           (unsigned long long)h);
    free(st);
    return 0;
}
