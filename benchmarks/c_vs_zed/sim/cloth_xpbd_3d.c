/*
 * Deterministic 3D Extended Position-Based Dynamics (XPBD) Cloth Simulator:
 *   - 24x24 cloth mesh (576 vertices, 1,058 triangles) suspended from top corners
 *   - 3,218 XPBD distance constraints: structural (1,104), shear (1,058), and 2-hop bending (1,056)
 *   - True XPBD Lagrange multiplier accumulation (lambda reset per substep, 4 Gauss-Seidel iters)
 *   - Gravity + spatially and temporally varying per-triangle aerodynamic wind drag/lift
 *   - Dual static sphere collider projection + floor plane projection with tangential friction
 *   - Sub-stepped symplectic prediction and velocity update (4 substeps/frame, dt_sub = 1/240 s)
 *   - Deterministic kinetic energy, max constraint error, quantized position sum, and FNV-1a hash
 *
 * Strict IEEE-754 double + hardware sqrt() only (zero libm trig/pow/exp) for
 * 100% bit-identical parity with benchmarks/c_vs_zed/sim/cloth_xpbd_3d.zed.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define GRID_W 24
#define GRID_H 24
#define N_VERTS (GRID_W * GRID_H)
#define N_TRIS ((GRID_W - 1) * (GRID_H - 1) * 2)
#define N_STRUCT (GRID_H * (GRID_W - 1) + (GRID_H - 1) * GRID_W)
#define N_SHEAR ((GRID_W - 1) * (GRID_H - 1) * 2)
#define N_BEND (GRID_H * (GRID_W - 2) + (GRID_H - 2) * GRID_W)
#define N_CONS (N_STRUCT + N_SHEAR + N_BEND)

#define SUBSTEPS 4
#define SOLVER_ITERS 4
#define FRAMES_PER_SCALE 15

#define SPACING 0.125
#define DT_SUB 0.004166666666666667
#define INV_DT_SUB 240.0
#define GRAVITY_Y (-9.81)
#define WIND_DRAG 0.28
#define VEL_KEEP 0.996

#define ALPHA_STRUCT 0.0576
#define ALPHA_SHEAR 2.88
#define ALPHA_BEND 86.4

#define SPHERE1_X 0.0
#define SPHERE1_Y 1.98
#define SPHERE1_Z 0.15
#define SPHERE1_R 0.58
#define SPHERE1_MU 0.35

#define SPHERE2_X (-0.42)
#define SPHERE2_Y 1.48
#define SPHERE2_Z 0.55
#define SPHERE2_R 0.36
#define SPHERE2_MU 0.40

#define FLOOR_Y 0.95
#define FLOOR_MU 0.50

#define HALF_PI_D 1.57079632679489661923
#define M32 0xffffffffULL

typedef struct {
    double c, s;
} SinCos;

typedef struct {
    double px[N_VERTS], py[N_VERTS], pz[N_VERTS];
    double ox[N_VERTS], oy[N_VERTS], oz[N_VERTS];
    double vx[N_VERTS], vy[N_VERTS], vz[N_VERTS];
    double fx[N_VERTS], fy[N_VERTS], fz[N_VERTS];
    double inv_m[N_VERTS];
    int64_t ca[N_CONS], cb[N_CONS];
    double crest[N_CONS], calpha[N_CONS], clambda[N_CONS];
    int64_t t0[N_TRIS], t1[N_TRIS], t2[N_TRIS];
    int64_t sphere_hits;
    int64_t floor_hits;
} ClothSim;

static double fabs_d(double x) { return x < 0.0 ? -x : x; }

static double wrap01(double u) {
    int64_t k = (int64_t)u;
    double r = u - (double)k;
    return r < 0.0 ? (r + 1.0) : r;
}

static SinCos sincos_unit(double u_in) {
    double u = wrap01(u_in);
    double q = u * 4.0;
    int64_t quad = (int64_t)q;
    double frac = q - (double)quad;
    double t = (frac - 0.5) * HALF_PI_D;
    double t2 = t * t;
    double st = t * (1.0 + t2 * (-1.0 / 6.0 + t2 * (1.0 / 120.0 +
                t2 * (-1.0 / 5040.0 + t2 * (1.0 / 362880.0)))));
    double ct = 1.0 + t2 * (-0.5 + t2 * (1.0 / 24.0 +
                t2 * (-1.0 / 720.0 + t2 * (1.0 / 40320.0))));
    double inv_s2 = 0.70710678118654752440;
    double c0 = (ct - st) * inv_s2;
    double s0 = (st + ct) * inv_s2;
    double c1 = c0;
    double s1 = s0;
    int64_t qm = quad & 3;
    SinCos sc;
    if (qm == 0) { sc.c = c1; sc.s = s1; }
    else if (qm == 1) { sc.c = -s1; sc.s = c1; }
    else if (qm == 2) { sc.c = -c1; sc.s = -s1; }
    else { sc.c = s1; sc.s = -c1; }
    return sc;
}

static double dist3(const ClothSim *sim, int64_t a, int64_t b) {
    double dx = sim->px[a] - sim->px[b];
    double dy = sim->py[a] - sim->py[b];
    double dz = sim->pz[a] - sim->pz[b];
    return sqrt(dx * dx + dy * dy + dz * dz);
}

static void init_vertices(ClothSim *sim) {
    double half_w = (double)(GRID_W - 1) * 0.5;
    double half_h = (double)(GRID_H - 1) * 0.5;
    for (int64_t r = 0; r < GRID_H; r++) {
        for (int64_t c = 0; c < GRID_W; c++) {
            int64_t idx = r * GRID_W + c;
            SinCos sc = sincos_unit((double)(c * 3 + r * 5) * 0.03125);
            sim->px[idx] = ((double)c - half_w) * SPACING;
            sim->py[idx] = 2.65 + 0.015 * sc.s;
            sim->pz[idx] = ((double)r - half_h) * SPACING;
            sim->ox[idx] = sim->px[idx];
            sim->oy[idx] = sim->py[idx];
            sim->oz[idx] = sim->pz[idx];
            sim->vx[idx] = 0.0;
            sim->vy[idx] = 0.0;
            sim->vz[idx] = 0.0;
            sim->fx[idx] = 0.0;
            sim->fy[idx] = 0.0;
            sim->fz[idx] = 0.0;
            int pinned = (r == 0 && (c == 0 || c == GRID_W - 1));
            sim->inv_m[idx] = pinned ? 0.0 : 1.0;
        }
    }
    sim->sphere_hits = 0;
    sim->floor_hits = 0;
}

static void add_constraint(ClothSim *sim, int64_t *k, int64_t a, int64_t b, double alpha) {
    int64_t idx = *k;
    sim->ca[idx] = a;
    sim->cb[idx] = b;
    sim->crest[idx] = dist3(sim, a, b);
    sim->calpha[idx] = alpha;
    sim->clambda[idx] = 0.0;
    *k = idx + 1;
}

static void init_constraints(ClothSim *sim) {
    int64_t k = 0;
    for (int64_t r = 0; r < GRID_H; r++) {
        for (int64_t c = 0; c < GRID_W - 1; c++) {
            int64_t a = r * GRID_W + c;
            add_constraint(sim, &k, a, a + 1, ALPHA_STRUCT);
        }
    }
    for (int64_t r = 0; r < GRID_H - 1; r++) {
        for (int64_t c = 0; c < GRID_W; c++) {
            int64_t a = r * GRID_W + c;
            add_constraint(sim, &k, a, a + GRID_W, ALPHA_STRUCT);
        }
    }
    for (int64_t r = 0; r < GRID_H - 1; r++) {
        for (int64_t c = 0; c < GRID_W - 1; c++) {
            int64_t a = r * GRID_W + c;
            add_constraint(sim, &k, a, a + GRID_W + 1, ALPHA_SHEAR);
            add_constraint(sim, &k, a + 1, a + GRID_W, ALPHA_SHEAR);
        }
    }
    for (int64_t r = 0; r < GRID_H; r++) {
        for (int64_t c = 0; c < GRID_W - 2; c++) {
            int64_t a = r * GRID_W + c;
            add_constraint(sim, &k, a, a + 2, ALPHA_BEND);
        }
    }
    for (int64_t r = 0; r < GRID_H - 2; r++) {
        for (int64_t c = 0; c < GRID_W; c++) {
            int64_t a = r * GRID_W + c;
            add_constraint(sim, &k, a, a + 2 * GRID_W, ALPHA_BEND);
        }
    }
}

static void init_triangles(ClothSim *sim) {
    int64_t k = 0;
    for (int64_t r = 0; r < GRID_H - 1; r++) {
        for (int64_t c = 0; c < GRID_W - 1; c++) {
            int64_t i00 = r * GRID_W + c;
            int64_t i10 = i00 + 1;
            int64_t i01 = i00 + GRID_W;
            int64_t i11 = i01 + 1;
            sim->t0[k] = i00; sim->t1[k] = i10; sim->t2[k] = i11;
            k++;
            sim->t0[k] = i00; sim->t1[k] = i11; sim->t2[k] = i01;
            k++;
        }
    }
}

static void accumulate_forces(ClothSim *sim, double sim_t) {
    for (int64_t i = 0; i < N_VERTS; i++) {
        sim->fx[i] = 0.0;
        sim->fy[i] = sim->inv_m[i] > 0.0 ? GRAVITY_Y : 0.0;
        sim->fz[i] = 0.0;
    }
    for (int64_t k = 0; k < N_TRIS; k++) {
        int64_t i0 = sim->t0[k];
        int64_t i1 = sim->t1[k];
        int64_t i2 = sim->t2[k];
        double cx = (sim->px[i0] + sim->px[i1] + sim->px[i2]) * (1.0 / 3.0);
        double cy = (sim->py[i0] + sim->py[i1] + sim->py[i2]) * (1.0 / 3.0);
        double cz = (sim->pz[i0] + sim->pz[i1] + sim->pz[i2]) * (1.0 / 3.0);
        double tvx = (sim->vx[i0] + sim->vx[i1] + sim->vx[i2]) * (1.0 / 3.0);
        double tvy = (sim->vy[i0] + sim->vy[i1] + sim->vy[i2]) * (1.0 / 3.0);
        double tvz = (sim->vz[i0] + sim->vz[i1] + sim->vz[i2]) * (1.0 / 3.0);
        SinCos sc1 = sincos_unit(sim_t * 0.45 + cx * 0.18 + cz * 0.12);
        SinCos sc2 = sincos_unit(sim_t * 0.72 + cy * 0.25 - cx * 0.15);
        double wx = 1.85 + 1.10 * sc1.s + 0.45 * sc2.c;
        double wy = 0.25 * sc2.s;
        double wz = 3.20 + 1.40 * sc1.c + 0.55 * sc2.s;
        double rvx = wx - tvx;
        double rvy = wy - tvy;
        double rvz = wz - tvz;
        double e1x = sim->px[i1] - sim->px[i0];
        double e1y = sim->py[i1] - sim->py[i0];
        double e1z = sim->pz[i1] - sim->pz[i0];
        double e2x = sim->px[i2] - sim->px[i0];
        double e2y = sim->py[i2] - sim->py[i0];
        double e2z = sim->pz[i2] - sim->pz[i0];
        double nx = e1y * e2z - e1z * e2y;
        double ny = e1z * e2x - e1x * e2z;
        double nz = e1x * e2y - e1y * e2x;
        double nlen = sqrt(nx * nx + ny * ny + nz * nz);
        if (nlen > 1.0e-12) {
            double dot_nv = nx * rvx + ny * rvy + nz * rvz;
            double coeff = (WIND_DRAG * dot_nv) / (nlen * 3.0);
            double afx = nx * coeff;
            double afy = ny * coeff;
            double afz = nz * coeff;
            sim->fx[i0] += afx; sim->fy[i0] += afy; sim->fz[i0] += afz;
            sim->fx[i1] += afx; sim->fy[i1] += afy; sim->fz[i1] += afz;
            sim->fx[i2] += afx; sim->fy[i2] += afy; sim->fz[i2] += afz;
        }
    }
}

static void predict_positions(ClothSim *sim) {
    for (int64_t i = 0; i < N_VERTS; i++) {
        sim->ox[i] = sim->px[i];
        sim->oy[i] = sim->py[i];
        sim->oz[i] = sim->pz[i];
        double w = sim->inv_m[i];
        if (w > 0.0) {
            double nvx = sim->vx[i] + DT_SUB * sim->fx[i] * w;
            double nvy = sim->vy[i] + DT_SUB * sim->fy[i] * w;
            double nvz = sim->vz[i] + DT_SUB * sim->fz[i] * w;
            sim->vx[i] = nvx;
            sim->vy[i] = nvy;
            sim->vz[i] = nvz;
            sim->px[i] = sim->px[i] + DT_SUB * nvx;
            sim->py[i] = sim->py[i] + DT_SUB * nvy;
            sim->pz[i] = sim->pz[i] + DT_SUB * nvz;
        }
    }
}

static void solve_xpbd_pass(ClothSim *sim) {
    for (int64_t c = 0; c < N_CONS; c++) {
        int64_t a = sim->ca[c];
        int64_t b = sim->cb[c];
        double wa = sim->inv_m[a];
        double wb = sim->inv_m[b];
        double wsum = wa + wb;
        if (wsum > 0.0) {
            double dx = sim->px[a] - sim->px[b];
            double dy = sim->py[a] - sim->py[b];
            double dz = sim->pz[a] - sim->pz[b];
            double dist = sqrt(dx * dx + dy * dy + dz * dz);
            if (dist > 1.0e-12) {
                double err = dist - sim->crest[c];
                double at = sim->calpha[c];
                double lam = sim->clambda[c];
                double dlam = (-err - at * lam) / (wsum + at);
                sim->clambda[c] = lam + dlam;
                double sc = dlam / dist;
                double cx = dx * sc;
                double cy = dy * sc;
                double cz = dz * sc;
                if (wa > 0.0) {
                    sim->px[a] += wa * cx;
                    sim->py[a] += wa * cy;
                    sim->pz[a] += wa * cz;
                }
                if (wb > 0.0) {
                    sim->px[b] -= wb * cx;
                    sim->py[b] -= wb * cy;
                    sim->pz[b] -= wb * cz;
                }
            }
        }
    }
}

static int64_t project_sphere_one(
    double *px, double *py, double *pz,
    double ox, double oy, double oz,
    double sx, double sy, double sz, double sr, double mu
) {
    double dx = *px - sx;
    double dy = *py - sy;
    double dz = *pz - sz;
    double d2 = dx * dx + dy * dy + dz * dz;
    if (d2 < sr * sr && d2 > 1.0e-16) {
        double dist = sqrt(d2);
        double inv_d = 1.0 / dist;
        double nx = dx * inv_d;
        double ny = dy * inv_d;
        double nz = dz * inv_d;
        double qx = sx + nx * sr;
        double qy = sy + ny * sr;
        double qz = sz + nz * sr;
        double tx = qx - ox;
        double ty = qy - oy;
        double tz = qz - oz;
        double tn = tx * nx + ty * ny + tz * nz;
        double sx_t = tx - tn * nx;
        double sy_t = ty - tn * ny;
        double sz_t = tz - tn * nz;
        *px = qx - mu * sx_t;
        *py = qy - mu * sy_t;
        *pz = qz - mu * sz_t;
        return 1;
    }
    return 0;
}

static void project_colliders(ClothSim *sim) {
    for (int64_t i = 0; i < N_VERTS; i++) {
        if (sim->inv_m[i] > 0.0) {
            double x = sim->px[i];
            double y = sim->py[i];
            double z = sim->pz[i];
            double ox = sim->ox[i];
            double oy = sim->oy[i];
            double oz = sim->oz[i];
            int64_t h1 = project_sphere_one(
                &x, &y, &z, ox, oy, oz,
                SPHERE1_X, SPHERE1_Y, SPHERE1_Z, SPHERE1_R, SPHERE1_MU
            );
            int64_t h2 = project_sphere_one(
                &x, &y, &z, ox, oy, oz,
                SPHERE2_X, SPHERE2_Y, SPHERE2_Z, SPHERE2_R, SPHERE2_MU
            );
            sim->sphere_hits += h1 + h2;
            if (y < FLOOR_Y) {
                y = FLOOR_Y;
                x = x - FLOOR_MU * (x - ox);
                z = z - FLOOR_MU * (z - oz);
                sim->floor_hits += 1;
            }
            sim->px[i] = x;
            sim->py[i] = y;
            sim->pz[i] = z;
        }
    }
}

static void update_velocities(ClothSim *sim) {
    for (int64_t i = 0; i < N_VERTS; i++) {
        if (sim->inv_m[i] > 0.0) {
            sim->vx[i] = (sim->px[i] - sim->ox[i]) * INV_DT_SUB * VEL_KEEP;
            sim->vy[i] = (sim->py[i] - sim->oy[i]) * INV_DT_SUB * VEL_KEEP;
            sim->vz[i] = (sim->pz[i] - sim->oz[i]) * INV_DT_SUB * VEL_KEEP;
        }
    }
}

static void run_substep(ClothSim *sim, double sim_t) {
    accumulate_forces(sim, sim_t);
    predict_positions(sim);
    for (int64_t c = 0; c < N_CONS; c++) {
        sim->clambda[c] = 0.0;
    }
    for (int64_t it = 0; it < SOLVER_ITERS; it++) {
        solve_xpbd_pass(sim);
    }
    project_colliders(sim);
    update_velocities(sim);
}

static void fnv_byte(int64_t *hi, int64_t *lo, int64_t b) {
    uint64_t xlo = (uint64_t)(*lo) ^ (uint64_t)(b & 255);
    uint64_t plo = xlo * 435ULL;
    uint64_t nhi = ((uint64_t)(*hi) * 435ULL + (plo >> 32) + ((xlo & 0xffffffULL) << 8)) & M32;
    *hi = (int64_t)nhi;
    *lo = (int64_t)(plo & M32);
}

static void fnv_i32(int64_t *hi, int64_t *lo, int64_t v) {
    uint64_t u = (uint64_t)v & M32;
    fnv_byte(hi, lo, (int64_t)(u & 255ULL));
    fnv_byte(hi, lo, (int64_t)((u >> 8) & 255ULL));
    fnv_byte(hi, lo, (int64_t)((u >> 16) & 255ULL));
    fnv_byte(hi, lo, (int64_t)((u >> 24) & 255ULL));
}

static int64_t round_q(double x, double scale_f) {
    return x >= 0.0 ? (int64_t)(x * scale_f + 0.5) : (int64_t)(x * scale_f - 0.5);
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    int64_t acc = 0;
    int ok = (s != NULL && s[0] != '\0');
    for (int64_t i = 0; ok && s[i] != '\0'; i++) {
        int c = (unsigned char)s[i];
        if (c >= 48 && c <= 57 && acc * 10 + (c - 48) <= 1000000) {
            acc = acc * 10 + (c - 48);
        } else {
            ok = 0;
        }
    }
    return (ok && acc > 0) ? acc : def_val;
}

int main(int argc, char **argv) {
    int64_t scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int64_t total_substeps = FRAMES_PER_SCALE * SUBSTEPS * scale;

    ClothSim sim;
    init_vertices(&sim);
    init_constraints(&sim);
    init_triangles(&sim);

    for (int64_t step = 0; step < total_substeps; step++) {
        run_substep(&sim, (double)step * DT_SUB);
    }

    double ke_sum = 0.0;
    int64_t pos_sum = 0;
    int64_t fhi = 3421674724LL;
    int64_t flo = 2216829733LL;
    for (int64_t i = 0; i < N_VERTS; i++) {
        if (sim.inv_m[i] > 0.0) {
            double v2 = sim.vx[i] * sim.vx[i] + sim.vy[i] * sim.vy[i] + sim.vz[i] * sim.vz[i];
            ke_sum += (0.5 * v2) / sim.inv_m[i];
        }
        int64_t qx = round_q(sim.px[i], 10000.0);
        int64_t qy = round_q(sim.py[i], 10000.0);
        int64_t qz = round_q(sim.pz[i], 10000.0);
        int64_t qvx = round_q(sim.vx[i], 10000.0);
        int64_t qvy = round_q(sim.vy[i], 10000.0);
        int64_t qvz = round_q(sim.vz[i], 10000.0);
        pos_sum += qx + qy + qz;
        fnv_i32(&fhi, &flo, qx);
        fnv_i32(&fhi, &flo, qy);
        fnv_i32(&fhi, &flo, qz);
        fnv_i32(&fhi, &flo, qvx);
        fnv_i32(&fhi, &flo, qvy);
        fnv_i32(&fhi, &flo, qvz);
    }

    double max_err = 0.0;
    for (int64_t c = 0; c < N_CONS; c++) {
        double err = fabs_d(dist3(&sim, sim.ca[c], sim.cb[c]) - sim.crest[c]);
        if (err > max_err) max_err = err;
    }

    int64_t ke_uj = round_q(ke_sum, 1000000.0);
    int64_t max_err_um = round_q(max_err, 1000000.0);
    printf(
        "cloth_xpbd_3d scale=%lld verts=%lld constraints=%lld substeps=%lld "
        "sphere_hits=%lld floor_hits=%lld ke_uj=%lld max_err_um=%lld "
        "pos_sum=%lld fnv64=%08x%08x\n",
        (long long)scale, (long long)N_VERTS, (long long)N_CONS, (long long)total_substeps,
        (long long)sim.sphere_hits, (long long)sim.floor_hits,
        (long long)ke_uj, (long long)max_err_um, (long long)pos_sum,
        (unsigned)fhi, (unsigned)flo
    );
    return 0;
}
