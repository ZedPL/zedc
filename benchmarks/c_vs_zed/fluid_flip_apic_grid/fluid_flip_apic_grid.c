/*
 * 2D APIC/FLIP Particle-in-Cell Incompressible Fluid Simulation Benchmark (C99).
 *
 * 48x48 MAC staggered grid with interior solid baffle and 3072 fluid particles:
 *   - Deterministic LCG32 jittered dam-break + elevated droplet initialization
 *   - Cell classification (SOLID walls + baffle, AIR free surface, FLUID interior)
 *   - Bilinear APIC Particle-to-Grid (P2G) velocity + affine matrix C_p scatter
 *   - Grid normalization, pre-force snapshot, gravity, and solid no-penetration BCs
 *   - Cell-centered divergence and in-place Gauss-Seidel (SOR) pressure Poisson projection
 *   - Pressure gradient velocity correction + solid BCs
 *   - Bilinear APIC/FLIP Grid-to-Particle (G2P) 85% FLIP / 15% PIC blend, exact bilinear
 *     gradient affine update, advection, and wall/baffle collision handling
 *   - Deterministic fluid diagnostics and 64-bit FNV-1a digest.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    NX = 48,
    NY = 48,
    N_CELLS = NX * NY,
    NU = (NX + 1) * NY,
    NV = NX * (NY + 1),
    N_PART = 3072,
    BASE_STEPS = 24,
    GS_ITERS = 36,
    OBS_X0 = 22,
    OBS_X1 = 26,
    OBS_Y0 = 1,
    OBS_Y1 = 14
};

static const double H = 1.0 / 48.0;
static const double INV_H = 48.0;
static const double DT = 0.004;
static const double GRAV = -9.81;
static const double FLIP_RATIO = 0.85;
static const double GS_OMEGA = 1.5;
static const double C_CLAMP = 50.0;
static const uint64_t U32_MASK = 0xFFFFFFFFULL;

typedef struct {
    uint64_t hi;
    uint64_t lo;
} Hash64;

typedef struct {
    double px[N_PART];
    double py[N_PART];
    double vx[N_PART];
    double vy[N_PART];
    double cxx[N_PART];
    double cxy[N_PART];
    double cyx[N_PART];
    double cyy[N_PART];
} Particles;

typedef struct {
    double u[NU];
    double u_old[NU];
    double wu[NU];
    double v[NV];
    double v_old[NV];
    double wv[NV];
    double p[N_CELLS];
    double div[N_CELLS];
    int32_t ct[N_CELLS];
} Grid;

static inline double clamp_f64(double x, double lo, double hi) {
    if (x < lo) return lo;
    if (x > hi) return hi;
    return x;
}

static inline int clamp_int(int x, int lo, int hi) {
    if (x < lo) return lo;
    if (x > hi) return hi;
    return x;
}

static inline double abs_f64(double x) {
    return x < 0.0 ? 0.0 - x : x;
}

static inline int floor_int(double x) {
    int k = (int)x;
    return ((double)k > x) ? (k - 1) : k;
}

static inline int64_t round_i64(double x) {
    double adj = (x >= 0.0) ? (x + 0.5) : (x - 0.5);
    return (int64_t)adj;
}

static inline uint64_t lcg_next(uint64_t s) {
    return (s * 1664525ULL + 1013904223ULL) & U32_MASK;
}

static inline double lcg_u01(uint64_t s) {
    return (double)(s & 0xFFFFFFULL) * (1.0 / 16777216.0);
}

static inline Hash64 fnv64_step(Hash64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    uint64_t xlo = h.lo ^ (uv & U32_MASK);
    uint64_t xhi = h.hi ^ ((uv >> 32) & U32_MASK);
    uint64_t plo = xlo * 435ULL;
    uint64_t nlo = plo & U32_MASK;
    uint64_t nhi = (xhi * 435ULL + xlo * 256ULL + (plo >> 32)) & U32_MASK;
    Hash64 out = {nhi, nlo};
    return out;
}

static inline int is_solid_cell(int i, int j) {
    if (i == 0 || i == NX - 1 || j == 0 || j == NY - 1) return 1;
    if (i >= OBS_X0 && i <= OBS_X1 && j >= OBS_Y0 && j <= OBS_Y1) return 1;
    return 0;
}

static void init_particles(Particles *ps) {
    uint64_t rng = 1592595000ULL;
    for (int p = 0; p < N_PART; p++) {
        rng = lcg_next(rng);
        double jx = (lcg_u01(rng) - 0.5) * 0.36;
        rng = lcg_next(rng);
        double jy = (lcg_u01(rng) - 0.5) * 0.36;
        double x, y, vx, vy;
        if (p < 2400) {
            int iy = p / 40;
            int ix = p % 40;
            x = (1.5 + ((double)ix + 0.5) * (19.0 / 40.0) + jx) * H;
            y = (1.5 + ((double)iy + 0.5) * (34.0 / 60.0) + jy) * H;
            vx = 0.25 * (y - 0.35);
            vy = -0.25 * (x - 0.22);
        } else {
            int k = p - 2400;
            int iy = k / 24;
            int ix = k % 24;
            x = (29.0 + ((double)ix + 0.5) * (15.0 / 24.0) + jx) * H;
            y = (24.0 + ((double)iy + 0.5) * (17.0 / 28.0) + jy) * H;
            vx = -0.4;
            vy = -0.2;
        }
        ps->px[p] = x;
        ps->py[p] = y;
        ps->vx[p] = vx;
        ps->vy[p] = vy;
        ps->cxx[p] = 0.0;
        ps->cxy[p] = 0.0;
        ps->cyx[p] = 0.0;
        ps->cyy[p] = 0.0;
    }
}

static void clear_uv(Grid *g) {
    for (int i = 0; i < NU; i++) {
        g->u[i] = 0.0;
        g->wu[i] = 0.0;
    }
    for (int i = 0; i < NV; i++) {
        g->v[i] = 0.0;
        g->wv[i] = 0.0;
    }
}

static void classify_cells(Grid *g, const Particles *ps) {
    for (int idx = 0; idx < N_CELLS; idx++) {
        int j = idx / NX;
        int i = idx % NX;
        g->ct[idx] = is_solid_cell(i, j) ? 0 : 1;
    }
    for (int p = 0; p < N_PART; p++) {
        int ci = clamp_int(floor_int(ps->px[p] * INV_H), 1, NX - 2);
        int cj = clamp_int(floor_int(ps->py[p] * INV_H), 1, NY - 2);
        int idx = cj * NX + ci;
        if (g->ct[idx] != 0) {
            g->ct[idx] = 2;
        }
    }
    for (int idx = 0; idx < N_CELLS; idx++) {
        if (g->ct[idx] != 2) {
            g->p[idx] = 0.0;
        }
    }
}

static void p2g_apic(Grid *g, const Particles *ps) {
    int su = NX + 1;
    int sv = NX;
    for (int p = 0; p < N_PART; p++) {
        double px = ps->px[p];
        double py = ps->py[p];
        double vx = ps->vx[p];
        double vy = ps->vy[p];
        double cxx = ps->cxx[p];
        double cxy = ps->cxy[p];
        double cyx = ps->cyx[p];
        double cyy = ps->cyy[p];

        /* U-component staggered at (i*H, (j+0.5)*H) */
        double ugx = px * INV_H;
        double ugy = py * INV_H - 0.5;
        int ui = clamp_int(floor_int(ugx), 0, NX - 1);
        int uj = clamp_int(floor_int(ugy), 0, NY - 2);
        double ufx = clamp_f64(ugx - (double)ui, 0.0, 1.0);
        double ufy = clamp_f64(ugy - (double)uj, 0.0, 1.0);
        double uw00 = (1.0 - ufx) * (1.0 - ufy);
        double uw10 = ufx * (1.0 - ufy);
        double uw01 = (1.0 - ufx) * ufy;
        double uw11 = ufx * ufy;
        double udx0 = (0.0 - ufx) * H;
        double udx1 = (1.0 - ufx) * H;
        double udy0 = (0.0 - ufy) * H;
        double udy1 = (1.0 - ufy) * H;
        int ub0 = uj * su + ui;
        int ub1 = ub0 + su;
        g->u[ub0] += uw00 * (vx + cxx * udx0 + cxy * udy0);
        g->wu[ub0] += uw00;
        g->u[ub0 + 1] += uw10 * (vx + cxx * udx1 + cxy * udy0);
        g->wu[ub0 + 1] += uw10;
        g->u[ub1] += uw01 * (vx + cxx * udx0 + cxy * udy1);
        g->wu[ub1] += uw01;
        g->u[ub1 + 1] += uw11 * (vx + cxx * udx1 + cxy * udy1);
        g->wu[ub1 + 1] += uw11;

        /* V-component staggered at ((i+0.5)*H, j*H) */
        double vgx = px * INV_H - 0.5;
        double vgy = py * INV_H;
        int vi = clamp_int(floor_int(vgx), 0, NX - 2);
        int vj = clamp_int(floor_int(vgy), 0, NY - 1);
        double vfx = clamp_f64(vgx - (double)vi, 0.0, 1.0);
        double vfy = clamp_f64(vgy - (double)vj, 0.0, 1.0);
        double vw00 = (1.0 - vfx) * (1.0 - vfy);
        double vw10 = vfx * (1.0 - vfy);
        double vw01 = (1.0 - vfx) * vfy;
        double vw11 = vfx * vfy;
        double vdx0 = (0.0 - vfx) * H;
        double vdx1 = (1.0 - vfx) * H;
        double vdy0 = (0.0 - vfy) * H;
        double vdy1 = (1.0 - vfy) * H;
        int vb0 = vj * sv + vi;
        int vb1 = vb0 + sv;
        g->v[vb0] += vw00 * (vy + cyx * vdx0 + cyy * vdy0);
        g->wv[vb0] += vw00;
        g->v[vb0 + 1] += vw10 * (vy + cyx * vdx1 + cyy * vdy0);
        g->wv[vb0 + 1] += vw10;
        g->v[vb1] += vw01 * (vy + cyx * vdx0 + cyy * vdy1);
        g->wv[vb1] += vw01;
        g->v[vb1 + 1] += vw11 * (vy + cyx * vdx1 + cyy * vdy1);
        g->wv[vb1 + 1] += vw11;
    }
}

static void enforce_solid_bc(Grid *g) {
    int su = NX + 1;
    for (int idx = 0; idx < NU; idx++) {
        int j = idx / su;
        int i = idx % su;
        if (i == 0 || i == NX || g->ct[j * NX + (i - 1)] == 0 || g->ct[j * NX + i] == 0) {
            g->u[idx] = 0.0;
        }
    }
    for (int idx = 0; idx < NV; idx++) {
        int j = idx / NX;
        int i = idx % NX;
        if (j == 0 || j == NY || g->ct[(j - 1) * NX + i] == 0 || g->ct[j * NX + i] == 0) {
            g->v[idx] = 0.0;
        }
    }
}

static void normalize_and_force(Grid *g) {
    for (int i = 0; i < NU; i++) {
        double w = g->wu[i];
        double val = (w > 1.0e-12) ? (g->u[i] / w) : 0.0;
        g->u[i] = val;
        g->u_old[i] = val;
    }
    for (int i = 0; i < NV; i++) {
        double w = g->wv[i];
        double val = (w > 1.0e-12) ? (g->v[i] / w) : 0.0;
        g->v[i] = val;
        g->v_old[i] = val;
    }
    double dv = GRAV * DT;
    for (int idx = 0; idx < NV; idx++) {
        int j = idx / NX;
        int i = idx % NX;
        if (j > 0 && j < NY) {
            int c0 = g->ct[(j - 1) * NX + i];
            int c1 = g->ct[j * NX + i];
            if (c0 != 0 && c1 != 0 && (c0 == 2 || c1 == 2)) {
                g->v[idx] += dv;
            }
        }
    }
    enforce_solid_bc(g);
}

static void project_pressure_gs(Grid *g) {
    int su = NX + 1;
    for (int idx = 0; idx < N_CELLS; idx++) {
        if (g->ct[idx] == 2) {
            int j = idx / NX;
            int i = idx % NX;
            double ur = g->u[j * su + i + 1];
            double ul = g->u[j * su + i];
            double vt = g->v[(j + 1) * NX + i];
            double vb = g->v[j * NX + i];
            g->div[idx] = (ur - ul) + (vt - vb);
        } else {
            g->div[idx] = 0.0;
        }
    }
    for (int it = 0; it < GS_ITERS; it++) {
        for (int j = 1; j < NY - 1; j++) {
            int row = j * NX;
            for (int i = 1; i < NX - 1; i++) {
                int idx = row + i;
                if (g->ct[idx] == 2) {
                    int s = 0;
                    double psum = 0.0;
                    int cl = g->ct[idx - 1];
                    int cr = g->ct[idx + 1];
                    int cb = g->ct[idx - NX];
                    int ct = g->ct[idx + NX];
                    if (cl != 0) {
                        s += 1;
                        if (cl == 2) psum += g->p[idx - 1];
                    }
                    if (cr != 0) {
                        s += 1;
                        if (cr == 2) psum += g->p[idx + 1];
                    }
                    if (cb != 0) {
                        s += 1;
                        if (cb == 2) psum += g->p[idx - NX];
                    }
                    if (ct != 0) {
                        s += 1;
                        if (ct == 2) psum += g->p[idx + NX];
                    }
                    if (s > 0) {
                        double pgs = (psum - g->div[idx]) / (double)s;
                        double pold = g->p[idx];
                        g->p[idx] = pold + GS_OMEGA * (pgs - pold);
                    }
                }
            }
        }
    }
    for (int idx = 0; idx < NU; idx++) {
        int j = idx / su;
        int i = idx % su;
        if (i > 0 && i < NX) {
            int cl = g->ct[j * NX + (i - 1)];
            int cr = g->ct[j * NX + i];
            if (cl != 0 && cr != 0 && (cl == 2 || cr == 2)) {
                g->u[idx] -= (g->p[j * NX + i] - g->p[j * NX + (i - 1)]);
            }
        }
    }
    for (int idx = 0; idx < NV; idx++) {
        int j = idx / NX;
        int i = idx % NX;
        if (j > 0 && j < NY) {
            int cb = g->ct[(j - 1) * NX + i];
            int ct = g->ct[j * NX + i];
            if (cb != 0 && ct != 0 && (cb == 2 || ct == 2)) {
                g->v[idx] -= (g->p[j * NX + i] - g->p[(j - 1) * NX + i]);
            }
        }
    }
    enforce_solid_bc(g);
}

static void g2p_and_advect(const Grid *g, Particles *ps) {
    int su = NX + 1;
    int sv = NX;
    double b_lo = 1.02 * H;
    double b_hi_x = ((double)(NX - 1) - 0.02) * H;
    double b_hi_y = ((double)(NY - 1) - 0.02) * H;
    double ox0 = ((double)OBS_X0 - 0.02) * H;
    double ox1 = ((double)(OBS_X1 + 1) + 0.02) * H;
    double oy1 = ((double)(OBS_Y1 + 1) + 0.02) * H;

    for (int p = 0; p < N_PART; p++) {
        double px = ps->px[p];
        double py = ps->py[p];

        /* Gather U + bilinear gradient */
        double ugx = px * INV_H;
        double ugy = py * INV_H - 0.5;
        int ui = clamp_int(floor_int(ugx), 0, NX - 1);
        int uj = clamp_int(floor_int(ugy), 0, NY - 2);
        double ufx = clamp_f64(ugx - (double)ui, 0.0, 1.0);
        double ufy = clamp_f64(ugy - (double)uj, 0.0, 1.0);
        double uw00 = (1.0 - ufx) * (1.0 - ufy);
        double uw10 = ufx * (1.0 - ufy);
        double uw01 = (1.0 - ufx) * ufy;
        double uw11 = ufx * ufy;
        int ub0 = uj * su + ui;
        int ub1 = ub0 + su;
        double u00 = g->u[ub0];
        double u10 = g->u[ub0 + 1];
        double u01 = g->u[ub1];
        double u11 = g->u[ub1 + 1];
        double u_pic = uw00 * u00 + uw10 * u10 + uw01 * u01 + uw11 * u11;
        double du_flip = uw00 * (u00 - g->u_old[ub0]) + uw10 * (u10 - g->u_old[ub0 + 1])
            + uw01 * (u01 - g->u_old[ub1]) + uw11 * (u11 - g->u_old[ub1 + 1]);
        double gux = ((u10 - u00) * (1.0 - ufy) + (u11 - u01) * ufy) * INV_H;
        double guy = ((u01 - u00) * (1.0 - ufx) + (u11 - u10) * ufx) * INV_H;

        /* Gather V + bilinear gradient */
        double vgx = px * INV_H - 0.5;
        double vgy = py * INV_H;
        int vi = clamp_int(floor_int(vgx), 0, NX - 2);
        int vj = clamp_int(floor_int(vgy), 0, NY - 1);
        double vfx = clamp_f64(vgx - (double)vi, 0.0, 1.0);
        double vfy = clamp_f64(vgy - (double)vj, 0.0, 1.0);
        double vw00 = (1.0 - vfx) * (1.0 - vfy);
        double vw10 = vfx * (1.0 - vfy);
        double vw01 = (1.0 - vfx) * vfy;
        double vw11 = vfx * vfy;
        int vb0 = vj * sv + vi;
        int vb1 = vb0 + sv;
        double v00 = g->v[vb0];
        double v10 = g->v[vb0 + 1];
        double v01 = g->v[vb1];
        double v11 = g->v[vb1 + 1];
        double v_pic = vw00 * v00 + vw10 * v10 + vw01 * v01 + vw11 * v11;
        double dv_flip = vw00 * (v00 - g->v_old[vb0]) + vw10 * (v10 - g->v_old[vb0 + 1])
            + vw01 * (v01 - g->v_old[vb1]) + vw11 * (v11 - g->v_old[vb1 + 1]);
        double gvx = ((v10 - v00) * (1.0 - vfy) + (v11 - v01) * vfy) * INV_H;
        double gvy = ((v01 - v00) * (1.0 - vfx) + (v11 - v10) * vfx) * INV_H;

        double nvx = FLIP_RATIO * (ps->vx[p] + du_flip) + (1.0 - FLIP_RATIO) * u_pic;
        double nvy = FLIP_RATIO * (ps->vy[p] + dv_flip) + (1.0 - FLIP_RATIO) * v_pic;
        double npx = px + nvx * DT;
        double npy = py + nvy * DT;

        if (npx < b_lo) {
            npx = b_lo;
            if (nvx < 0.0) nvx = 0.0;
        } else if (npx > b_hi_x) {
            npx = b_hi_x;
            if (nvx > 0.0) nvx = 0.0;
        }
        if (npy < b_lo) {
            npy = b_lo;
            if (nvy < 0.0) nvy = 0.0;
        } else if (npy > b_hi_y) {
            npy = b_hi_y;
            if (nvy > 0.0) nvy = 0.0;
        }

        if (npx > ox0 && npx < ox1 && npy < oy1) {
            double dl = npx - ox0;
            double dr = ox1 - npx;
            double dt_obs = oy1 - npy;
            if (dt_obs <= dl && dt_obs <= dr) {
                npy = oy1;
                if (nvy < 0.0) nvy = 0.0;
            } else if (dl <= dr) {
                npx = ox0;
                if (nvx > 0.0) nvx = 0.0;
            } else {
                npx = ox1;
                if (nvx < 0.0) nvx = 0.0;
            }
        }

        ps->px[p] = npx;
        ps->py[p] = npy;
        ps->vx[p] = nvx;
        ps->vy[p] = nvy;
        ps->cxx[p] = clamp_f64(gux, -C_CLAMP, C_CLAMP);
        ps->cxy[p] = clamp_f64(guy, -C_CLAMP, C_CLAMP);
        ps->cyx[p] = clamp_f64(gvx, -C_CLAMP, C_CLAMP);
        ps->cyy[p] = clamp_f64(gvy, -C_CLAMP, C_CLAMP);
    }
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        long v = strtol(argv[1], NULL, 10);
        if (v > 0 && v <= 1000000) scale = (int)v;
    }
    int steps = BASE_STEPS * scale;

    Particles *ps = (Particles *)calloc(1, sizeof(Particles));
    Grid *g = (Grid *)calloc(1, sizeof(Grid));
    if (!ps || !g) {
        free(ps);
        free(g);
        return 1;
    }

    init_particles(ps);
    for (int s = 0; s < steps; s++) {
        clear_uv(g);
        classify_cells(g, ps);
        p2g_apic(g, ps);
        normalize_and_force(g);
        project_pressure_gs(g);
        g2p_and_advect(g, ps);
    }

    int fluid_cells = 0;
    double max_div = 0.0;
    int su = NX + 1;
    for (int idx = 0; idx < N_CELLS; idx++) {
        if (g->ct[idx] == 2) {
            fluid_cells += 1;
            int j = idx / NX;
            int i = idx % NX;
            double d = abs_f64((g->u[j * su + i + 1] - g->u[j * su + i])
                               + (g->v[(j + 1) * NX + i] - g->v[j * NX + i])) * INV_H;
            if (d > max_div) max_div = d;
        }
    }

    double ke_sum = 0.0;
    double ang_sum = 0.0;
    double cx_sum = 0.0;
    double cy_sum = 0.0;
    Hash64 h = {3421674724ULL, 2216829733ULL};
    for (int p = 0; p < N_PART; p++) {
        double px = ps->px[p];
        double py = ps->py[p];
        double vx = ps->vx[p];
        double vy = ps->vy[p];
        ke_sum += 0.5 * (vx * vx + vy * vy);
        ang_sum += (px - 0.5) * vy - (py - 0.5) * vx;
        cx_sum += px;
        cy_sum += py;
        h = fnv64_step(h, round_i64(px * 1.0e6));
        h = fnv64_step(h, round_i64(py * 1.0e6));
        h = fnv64_step(h, round_i64(vx * 1.0e6));
        h = fnv64_step(h, round_i64(vy * 1.0e6));
        h = fnv64_step(h, round_i64(ps->cxx[p] * 1.0e4));
        h = fnv64_step(h, round_i64(ps->cyy[p] * 1.0e4));
    }
    for (int idx = 0; idx < N_CELLS; idx++) {
        h = fnv64_step(h, round_i64(g->p[idx] * 1.0e6));
    }

    int64_t ke_e6 = round_i64((ke_sum / (double)N_PART) * 1.0e6);
    int64_t ang_e6 = round_i64((ang_sum / (double)N_PART) * 1.0e6);
    int64_t cx_e6 = round_i64((cx_sum / (double)N_PART) * 1.0e6);
    int64_t cy_e6 = round_i64((cy_sum / (double)N_PART) * 1.0e6);
    int64_t md_e6 = round_i64(max_div * 1.0e6);
    uint64_t h64 = (h.hi << 32) | h.lo;

    printf("bench=fluid_flip_apic_grid scale=%d nx=%d ny=%d particles=%d steps=%d gs_iters=%d\n",
           scale, NX, NY, N_PART, steps, GS_ITERS);
    printf("result fluid_cells=%d ke_e6=%lld ang_e6=%lld com_x_e6=%lld com_y_e6=%lld max_div_e6=%lld fnv64=%016llx\n",
           fluid_cells, (long long)ke_e6, (long long)ang_e6, (long long)cx_e6, (long long)cy_e6,
           (long long)md_e6, (unsigned long long)h64);

    free(ps);
    free(g);
    return 0;
}
