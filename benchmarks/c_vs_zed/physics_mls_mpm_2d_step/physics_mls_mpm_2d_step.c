/* 2D Moving Least Squares Material Point Method (MLS-MPM) Elastic-Plastic Snow Step
 * (Stomakhin et al. 2013 Fixed Corotated Snow Plasticity + Hu et al. 2018 MLS-MPM).
 * Pure deterministic computation, bit-exact IEEE-754 parity with Pure-Zed counterpart.
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define GRID_N 64
#define GRID_CELLS (GRID_N * GRID_N)
#define N_PARTICLES 4096
#define BASE_STEPS 48
#define U32_MASK 4294967295ULL
#define LCG_SEED 539413246ULL

static const double DX = 0.015625;
static const double INV_DX = 64.0;
static const double DT = 1.0e-4;
static const double P_VOL = 0.00006103515625;
static const double P_MASS = 0.00006103515625;
static const double GRAVITY = -9.8;
static const double MU_0 = 5833.333333333333;
static const double LAMBDA_0 = 3888.8888888888887;
static const double HARDENING = 10.0;
static const double SIGMA_MIN = 0.975;
static const double SIGMA_MAX = 1.0075;
static const double LN2 = 0.6931471805599453;
static const double INV_LN2 = 1.4426950408889634;

typedef struct {
    double px[N_PARTICLES];
    double py[N_PARTICLES];
    double vx[N_PARTICLES];
    double vy[N_PARTICLES];
    double c00[N_PARTICLES];
    double c01[N_PARTICLES];
    double c10[N_PARTICLES];
    double c11[N_PARTICLES];
    double f00[N_PARTICLES];
    double f01[N_PARTICLES];
    double f10[N_PARTICLES];
    double f11[N_PARTICLES];
    double jp[N_PARTICLES];
    double gx[GRID_CELLS];
    double gy[GRID_CELLS];
    double gm[GRID_CELLS];
    int64_t plastic_clamps;
    int64_t active_nodes;
    int64_t boundary_clamps;
    double total_ke;
} MpmSim;

typedef struct {
    double u00, u01, u10, u11;
    double v00, v01, v10, v11;
    double r00, r01, r10, r11;
    double s0, s1;
} Svd2;

static inline uint64_t lcg_next(uint64_t s) {
    return (s * 1664525ULL + 1013904223ULL) & U32_MASK;
}

static inline double lcg_unit(uint64_t s) {
    return (double)s / 4294967296.0;
}

static inline double clamp_f(double v, double lo, double hi) {
    return v < lo ? lo : (v > hi ? hi : v);
}

static inline int clamp_i(int v, int lo, int hi) {
    return v < lo ? lo : (v > hi ? hi : v);
}

static inline int64_t round_i64(double v) {
    return (int64_t)(v >= 0.0 ? v + 0.5 : v - 0.5);
}

static inline double fast_exp(double x) {
    double xc = clamp_f(x, -2.302585092994046, 2.302585092994046);
    int64_t k = round_i64(xc * INV_LN2);
    double r = xc - (double)k * LN2;
    double p = 1.0 + r * (1.0 + r * (0.5 + r * (0.16666666666666666 +
        r * (0.041666666666666664 + r * (0.008333333333333333 + r * 0.001388888888888889)))));
    if (k > 0) {
        for (int64_t i = 0; i < k; i++) p *= 2.0;
    } else if (k < 0) {
        for (int64_t i = 0; i < -k; i++) p *= 0.5;
    }
    return p;
}

static inline Svd2 svd2_decompose(double f00, double f01, double f10, double f11) {
    Svd2 out;
    double px = f00 + f11;
    double py = f10 - f01;
    double ph = sqrt(px * px + py * py);
    double rc = ph > 1.0e-12 ? px / ph : 1.0;
    double rs = ph > 1.0e-12 ? py / ph : 0.0;
    out.r00 = rc;
    out.r01 = -rs;
    out.r10 = rs;
    out.r11 = rc;

    double sa = rc * f00 + rs * f10;
    double sb = 0.5 * ((rc * f01 + rs * f11) + (-rs * f00 + rc * f10));
    double sd = -rs * f01 + rc * f11;

    double m = 0.5 * (sa + sd);
    double p = 0.5 * (sa - sd);
    double q = sqrt(p * p + sb * sb);
    out.s0 = m + q;
    out.s1 = m - q;

    double vc = 1.0;
    double vs = 0.0;
    if (q > 1.0e-12) {
        double ux = p >= 0.0 ? p + q : sb;
        double uy = p >= 0.0 ? sb : q - p;
        double un = sqrt(ux * ux + uy * uy);
        if (un > 1.0e-12) {
            vc = ux / un;
            vs = uy / un;
        }
    }
    out.v00 = vc;
    out.v01 = -vs;
    out.v10 = vs;
    out.v11 = vc;

    out.u00 = rc * vc - rs * vs;
    out.u01 = -rc * vs - rs * vc;
    out.u10 = rs * vc + rc * vs;
    out.u11 = -rs * vs + rc * vc;
    return out;
}

static inline uint64_t fnv64_step(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h ^= (u >> (k * 8)) & 0xFFULL;
        h *= 1099511628211ULL;
    }
    return h;
}

static void init_scene(MpmSim *sim) {
    uint64_t s = LCG_SEED;
    for (int p = 0; p < N_PARTICLES; p++) {
        s = lcg_next(s);
        double u1 = lcg_unit(s);
        s = lcg_next(s);
        double u2 = lcg_unit(s);
        double x = 0.0;
        double y = 0.0;
        double vx = 0.0;
        double vy = 0.0;
        if (p < 1536) {
            double r = 0.11 * sqrt(u1);
            double ang_t = u2 * 2.0 - 1.0;
            double dy_u = sqrt(1.0 - ang_t * ang_t);
            double sign_y = (p & 1) == 0 ? 1.0 : -1.0;
            x = 0.39 + r * ang_t;
            y = 0.58 + r * dy_u * sign_y;
            vx = 8.0;
            vy = -1.2;
        } else if (p < 3072) {
            double r = 0.11 * sqrt(u1);
            double ang_t = u2 * 2.0 - 1.0;
            double dy_u = sqrt(1.0 - ang_t * ang_t);
            double sign_y = (p & 1) == 0 ? 1.0 : -1.0;
            x = 0.61 + r * ang_t;
            y = 0.55 + r * dy_u * sign_y;
            vx = -8.0;
            vy = -0.8;
        } else {
            x = 0.20 + 0.60 * u1;
            y = 0.045 + 0.12 * u2;
            vx = 0.0;
            vy = -1.5;
        }
        sim->px[p] = x;
        sim->py[p] = y;
        sim->vx[p] = vx;
        sim->vy[p] = vy;
        sim->c00[p] = 0.0;
        sim->c01[p] = 0.0;
        sim->c10[p] = 0.0;
        sim->c11[p] = 0.0;
        sim->f00[p] = 1.0;
        sim->f01[p] = 0.0;
        sim->f10[p] = 0.0;
        sim->f11[p] = 1.0;
        sim->jp[p] = 1.0;
    }
    sim->plastic_clamps = 0;
    sim->active_nodes = 0;
    sim->boundary_clamps = 0;
    sim->total_ke = 0.0;
}

static void step_p2g(MpmSim *sim) {
    for (int i = 0; i < GRID_CELLS; i++) {
        sim->gx[i] = 0.0;
        sim->gy[i] = 0.0;
        sim->gm[i] = 0.0;
    }

    double stress_scale = -DT * P_VOL * 4.0 * INV_DX * INV_DX;

    for (int p = 0; p < N_PARTICLES; p++) {
        Svd2 svd = svd2_decompose(sim->f00[p], sim->f01[p], sim->f10[p], sim->f11[p]);
        double s0 = clamp_f(svd.s0, SIGMA_MIN, SIGMA_MAX);
        double s1 = clamp_f(svd.s1, SIGMA_MIN, SIGMA_MAX);
        if (s0 != svd.s0) sim->plastic_clamps += 1;
        if (s1 != svd.s1) sim->plastic_clamps += 1;

        double old_j = svd.s0 * svd.s1;
        double new_j = s0 * s1;
        double jp_new = clamp_f(sim->jp[p] * (old_j / new_j), 0.1, 20.0);
        sim->jp[p] = jp_new;

        double us00 = svd.u00 * s0;
        double us01 = svd.u01 * s1;
        double us10 = svd.u10 * s0;
        double us11 = svd.u11 * s1;
        double fe00 = us00 * svd.v00 + us01 * svd.v01;
        double fe01 = us00 * svd.v10 + us01 * svd.v11;
        double fe10 = us10 * svd.v00 + us11 * svd.v01;
        double fe11 = us10 * svd.v10 + us11 * svd.v11;
        sim->f00[p] = fe00;
        sim->f01[p] = fe01;
        sim->f10[p] = fe10;
        sim->f11[p] = fe11;

        double h = clamp_f(fast_exp(HARDENING * (1.0 - jp_new)), 0.1, 10.0);
        double mu = MU_0 * h;
        double la = LAMBDA_0 * h;
        double lj = la * (new_j - 1.0);
        double p00 = 2.0 * mu * (fe00 - svd.r00) + lj * fe11;
        double p01 = 2.0 * mu * (fe01 - svd.r01) - lj * fe10;
        double p10 = 2.0 * mu * (fe10 - svd.r10) - lj * fe01;
        double p11 = 2.0 * mu * (fe11 - svd.r11) + lj * fe00;

        double a00 = stress_scale * (p00 * fe00 + p01 * fe01) + P_MASS * sim->c00[p];
        double a01 = stress_scale * (p00 * fe10 + p01 * fe11) + P_MASS * sim->c01[p];
        double a10 = stress_scale * (p10 * fe00 + p11 * fe01) + P_MASS * sim->c10[p];
        double a11 = stress_scale * (p10 * fe10 + p11 * fe11) + P_MASS * sim->c11[p];

        double x_g = sim->px[p] * INV_DX;
        double y_g = sim->py[p] * INV_DX;
        int bx = clamp_i((int)(x_g - 0.5), 1, GRID_N - 4);
        int by = clamp_i((int)(y_g - 0.5), 1, GRID_N - 4);
        double fx = x_g - (double)bx;
        double fy = y_g - (double)by;

        double wx[3] = {
            0.5 * (1.5 - fx) * (1.5 - fx),
            0.75 - (fx - 1.0) * (fx - 1.0),
            0.5 * (fx - 0.5) * (fx - 0.5)
        };
        double wy[3] = {
            0.5 * (1.5 - fy) * (1.5 - fy),
            0.75 - (fy - 1.0) * (fy - 1.0),
            0.5 * (fy - 0.5) * (fy - 0.5)
        };
        double mvx = P_MASS * sim->vx[p];
        double mvy = P_MASS * sim->vy[p];

        for (int i = 0; i < 3; i++) {
            double dpx = ((double)i - fx) * DX;
            int gx_i = bx + i;
            for (int j = 0; j < 3; j++) {
                double dpy = ((double)j - fy) * DX;
                double w = wx[i] * wy[j];
                int idx = gx_i * GRID_N + (by + j);
                sim->gm[idx] += w * P_MASS;
                sim->gx[idx] += w * (mvx + a00 * dpx + a01 * dpy);
                sim->gy[idx] += w * (mvy + a10 * dpx + a11 * dpy);
            }
        }
    }
}

static void step_grid(MpmSim *sim) {
    for (int i = 0; i < GRID_N; i++) {
        int row = i * GRID_N;
        for (int j = 0; j < GRID_N; j++) {
            int idx = row + j;
            double m = sim->gm[idx];
            if (m > 0.0) {
                sim->active_nodes += 1;
                double vx = sim->gx[idx] / m;
                double vy = sim->gy[idx] / m + DT * GRAVITY;
                int clamped = 0;
                if (i < 3 && vx < 0.0) {
                    vx = 0.0;
                    clamped = 1;
                }
                if (i > GRID_N - 4 && vx > 0.0) {
                    vx = 0.0;
                    clamped = 1;
                }
                if (j < 3 && vy < 0.0) {
                    vy = 0.0;
                    vx *= 0.9;
                    clamped = 1;
                }
                if (j > GRID_N - 4 && vy > 0.0) {
                    vy = 0.0;
                    clamped = 1;
                }
                if (clamped) sim->boundary_clamps += 1;
                sim->gx[idx] = vx;
                sim->gy[idx] = vy;
            }
        }
    }
}

static void step_g2p(MpmSim *sim) {
    double min_p = 3.0 * DX;
    double max_p = (double)(GRID_N - 3) * DX;
    double c_scale = 4.0 * INV_DX * INV_DX;

    for (int p = 0; p < N_PARTICLES; p++) {
        double x_g = sim->px[p] * INV_DX;
        double y_g = sim->py[p] * INV_DX;
        int bx = clamp_i((int)(x_g - 0.5), 1, GRID_N - 4);
        int by = clamp_i((int)(y_g - 0.5), 1, GRID_N - 4);
        double fx = x_g - (double)bx;
        double fy = y_g - (double)by;

        double wx[3] = {
            0.5 * (1.5 - fx) * (1.5 - fx),
            0.75 - (fx - 1.0) * (fx - 1.0),
            0.5 * (fx - 0.5) * (fx - 0.5)
        };
        double wy[3] = {
            0.5 * (1.5 - fy) * (1.5 - fy),
            0.75 - (fy - 1.0) * (fy - 1.0),
            0.5 * (fy - 0.5) * (fy - 0.5)
        };

        double nvx = 0.0;
        double nvy = 0.0;
        double nc00 = 0.0;
        double nc01 = 0.0;
        double nc10 = 0.0;
        double nc11 = 0.0;

        for (int i = 0; i < 3; i++) {
            double dpx = ((double)i - fx) * DX;
            int gx_i = bx + i;
            for (int j = 0; j < 3; j++) {
                double dpy = ((double)j - fy) * DX;
                double w = wx[i] * wy[j];
                int idx = gx_i * GRID_N + (by + j);
                double gvx = sim->gx[idx];
                double gvy = sim->gy[idx];
                nvx += w * gvx;
                nvy += w * gvy;
                double wc = c_scale * w;
                nc00 += wc * gvx * dpx;
                nc01 += wc * gvx * dpy;
                nc10 += wc * gvy * dpx;
                nc11 += wc * gvy * dpy;
            }
        }

        sim->vx[p] = nvx;
        sim->vy[p] = nvy;
        sim->c00[p] = nc00;
        sim->c01[p] = nc01;
        sim->c10[p] = nc10;
        sim->c11[p] = nc11;

        sim->px[p] = clamp_f(sim->px[p] + DT * nvx, min_p, max_p);
        sim->py[p] = clamp_f(sim->py[p] + DT * nvy, min_p, max_p);

        double m00 = 1.0 + DT * nc00;
        double m01 = DT * nc01;
        double m10 = DT * nc10;
        double m11 = 1.0 + DT * nc11;
        double f00 = sim->f00[p];
        double f01 = sim->f01[p];
        double f10 = sim->f10[p];
        double f11 = sim->f11[p];
        sim->f00[p] = m00 * f00 + m01 * f10;
        sim->f01[p] = m00 * f01 + m01 * f11;
        sim->f10[p] = m10 * f00 + m11 * f10;
        sim->f11[p] = m10 * f01 + m11 * f11;

        sim->total_ke += 0.5 * P_MASS * (nvx * nvx + nvy * nvy);
    }
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        long v = strtol(argv[1], NULL, 10);
        if (v > 0 && v <= 1000000) scale = (int)v;
    }
    int steps = BASE_STEPS * scale;

    MpmSim *sim = (MpmSim *)calloc(1, sizeof(MpmSim));
    if (!sim) return 1;
    init_scene(sim);

    for (int st = 0; st < steps; st++) {
        step_p2g(sim);
        step_grid(sim);
        step_g2p(sim);
    }

    uint64_t h = 14695981039346656037ULL;
    double sum_x = 0.0;
    double sum_y = 0.0;
    double sum_jp = 0.0;
    for (int p = 0; p < N_PARTICLES; p++) {
        sum_x += sim->px[p];
        sum_y += sim->py[p];
        sum_jp += sim->jp[p];
        h = fnv64_step(h, round_i64(sim->px[p] * 1.0e6));
        h = fnv64_step(h, round_i64(sim->py[p] * 1.0e6));
        h = fnv64_step(h, round_i64(sim->vx[p] * 1.0e4));
        h = fnv64_step(h, round_i64(sim->vy[p] * 1.0e4));
        h = fnv64_step(h, round_i64(sim->jp[p] * 1.0e5));
    }

    printf("physics_mls_mpm_2d_step scale=%d grid=%dx%d particles=%d steps=%d\n",
           scale, GRID_N, GRID_N, N_PARTICLES, steps);
    printf("stats active_nodes=%lld plastic_clamps=%lld boundary_clamps=%lld\n",
           (long long)sim->active_nodes,
           (long long)sim->plastic_clamps,
           (long long)sim->boundary_clamps);
    printf("result com_x_e6=%lld com_y_e6=%lld mean_jp_e6=%lld total_ke_e6=%lld fnv64=%016llx\n",
           (long long)round_i64((sum_x / (double)N_PARTICLES) * 1.0e6),
           (long long)round_i64((sum_y / (double)N_PARTICLES) * 1.0e6),
           (long long)round_i64((sum_jp / (double)N_PARTICLES) * 1.0e6),
           (long long)round_i64(sim->total_ke * 1.0e6),
           (unsigned long long)h);

    free(sim);
    return 0;
}
