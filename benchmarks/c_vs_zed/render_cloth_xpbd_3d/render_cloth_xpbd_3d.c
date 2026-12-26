/*
 * Deterministic 24x24 3D XPBD Cloth Distance + Bending Constraint Physics Solver (C99 Reference).
 *
 * Simulates a 24x24 cloth mesh (576 vertices) in 3D under gravity and algebraic wind with
 * Macklin et al. XPBD structural (1,104), shear (1,058), and 2-hop bending (1,056) constraints
 * using per-constraint Lagrange multipliers, 4 substeps per frame x 10 frames (scaled by CLI arg),
 * 3 Gauss-Seidel solver iterations per substep, sphere + floor collision projection, and
 * bit-exact 64-bit FNV-1a position/velocity checksum verification.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define GRID_W 24
#define GRID_H 24
#define NUM_V (GRID_W * GRID_H)
#define BASE_FRAMES 10
#define SUBSTEPS 4
#define SOLVER_ITERS 3

#define NUM_STRUCT (GRID_H * (GRID_W - 1) + (GRID_H - 1) * GRID_W)
#define NUM_SHEAR (2 * (GRID_H - 1) * (GRID_W - 1))
#define NUM_BEND (GRID_H * (GRID_W - 2) + (GRID_H - 2) * GRID_W)

static const double DT = 1.0 / 240.0;
static const double SPACING = 1.0 / 23.0;
static const double GRAVITY_Y = -9.81;
static const double DAMPING = 0.9985;
static const double SPHERE_CX = 0.0;
static const double SPHERE_CY = 0.25;
static const double SPHERE_CZ = 0.08;
static const double SPHERE_R = 0.24;
static const double FLOOR_Y = -0.45;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

typedef struct {
    double inv_m[NUM_V];
    int s_a[NUM_STRUCT];
    int s_b[NUM_STRUCT];
    double s_rest[NUM_STRUCT];
    double s_alpha[NUM_STRUCT];
    int sh_a[NUM_SHEAR];
    int sh_b[NUM_SHEAR];
    double sh_rest[NUM_SHEAR];
    double sh_alpha[NUM_SHEAR];
    int b_a[NUM_BEND];
    int b_b[NUM_BEND];
    double b_rest[NUM_BEND];
    double b_alpha[NUM_BEND];
} ClothTopology;

typedef struct {
    double x[NUM_V];
    double y[NUM_V];
    double z[NUM_V];
    double px[NUM_V];
    double py[NUM_V];
    double pz[NUM_V];
    double vx[NUM_V];
    double vy[NUM_V];
    double vz[NUM_V];
    double lam_s[NUM_STRUCT];
    double lam_sh[NUM_SHEAR];
    double lam_b[NUM_BEND];
    int64_t sphere_hits;
    int64_t floor_hits;
} ClothState;

static int64_t trunc_i64(double v) {
    if (!isfinite(v)) {
        return 0;
    }
    return (int64_t)v;
}

static int64_t round_i64(double v) {
    return trunc_i64(v >= 0.0 ? (v + 0.5) : (v - 0.5));
}

static double abs_f64(double v) {
    return v < 0.0 ? (0.0 - v) : v;
}

static double smooth_wave(double u) {
    int64_t k = trunc_i64(u);
    double p0 = u - (double)k;
    double p = p0 < 0.0 ? (p0 + 1.0) : p0;
    return 20.0 * p * (1.0 - p) * (p - 0.5);
}

static Hash64 fnv64_init(void) {
    Hash64 h;
    h.hi = 3421674724u;
    h.lo = 2216829733u;
    return h;
}

static Hash64 fnv64_byte(Hash64 h, int64_t b) {
    uint64_t xlo = (uint64_t)(h.lo ^ (uint32_t)(b & 255));
    uint64_t plo = xlo * 435u;
    uint64_t nhi = ((uint64_t)h.hi * 435u + (xlo & 16777215u) * 256u + (plo >> 32)) & 4294967295u;
    Hash64 out;
    out.hi = (uint32_t)nhi;
    out.lo = (uint32_t)(plo & 4294967295u);
    return out;
}

static Hash64 fnv64_i64(Hash64 h, int64_t v) {
    for (int k = 0; k < 8; ++k) {
        int64_t b = (v >> (k * 8)) & 255;
        h = fnv64_byte(h, b);
    }
    return h;
}

static int parse_scale(int argc, char **argv) {
    if (argc < 2 || argv[1] == NULL || argv[1][0] == '\0') {
        return 1;
    }
    int64_t acc = 0;
    for (const char *p = argv[1]; *p != '\0'; ++p) {
        if (*p < '0' || *p > '9') {
            return 1;
        }
        acc = acc * 10 + (int64_t)(*p - '0');
    }
    if (acc < 1) {
        return 1;
    }
    if (acc > 64) {
        return 64;
    }
    return (int)acc;
}

static void init_cloth(ClothTopology *topo, ClothState *st) {
    double inv_dt2 = 1.0 / (DT * DT);
    double alpha_s = 1.0e-6 * inv_dt2;
    double alpha_sh = 5.0e-5 * inv_dt2;
    double alpha_b = 4.0e-3 * inv_dt2;
    double diag_rest = SPACING * sqrt(2.0);
    double bend_rest = 2.0 * SPACING;

    for (int iy = 0; iy < GRID_H; ++iy) {
        for (int ix = 0; ix < GRID_W; ++ix) {
            int i = iy * GRID_W + ix;
            double fx = (double)ix * SPACING - 0.5;
            double fz = (double)iy * SPACING - 0.5;
            double ripple = 0.012 * smooth_wave(fx * 1.5 + fz * 0.75 + 0.25);
            st->x[i] = fx;
            st->y[i] = 0.85 + ripple;
            st->z[i] = fz;
            st->px[i] = st->x[i];
            st->py[i] = st->y[i];
            st->pz[i] = st->z[i];
            st->vx[i] = 0.0;
            st->vy[i] = 0.0;
            st->vz[i] = 0.0;
            int pinned = (iy == 0) && (ix == 0 || ix == 11 || ix == 12 || ix == GRID_W - 1);
            topo->inv_m[i] = pinned ? 0.0 : 1.0;
        }
    }

    int si = 0;
    for (int iy = 0; iy < GRID_H; ++iy) {
        for (int ix = 0; ix < GRID_W - 1; ++ix) {
            topo->s_a[si] = iy * GRID_W + ix;
            topo->s_b[si] = iy * GRID_W + ix + 1;
            topo->s_rest[si] = SPACING;
            topo->s_alpha[si] = alpha_s;
            st->lam_s[si] = 0.0;
            ++si;
        }
    }
    for (int iy = 0; iy < GRID_H - 1; ++iy) {
        for (int ix = 0; ix < GRID_W; ++ix) {
            topo->s_a[si] = iy * GRID_W + ix;
            topo->s_b[si] = (iy + 1) * GRID_W + ix;
            topo->s_rest[si] = SPACING;
            topo->s_alpha[si] = alpha_s;
            st->lam_s[si] = 0.0;
            ++si;
        }
    }

    int shi = 0;
    for (int iy = 0; iy < GRID_H - 1; ++iy) {
        for (int ix = 0; ix < GRID_W - 1; ++ix) {
            topo->sh_a[shi] = iy * GRID_W + ix;
            topo->sh_b[shi] = (iy + 1) * GRID_W + ix + 1;
            topo->sh_rest[shi] = diag_rest;
            topo->sh_alpha[shi] = alpha_sh;
            st->lam_sh[shi] = 0.0;
            ++shi;

            topo->sh_a[shi] = iy * GRID_W + ix + 1;
            topo->sh_b[shi] = (iy + 1) * GRID_W + ix;
            topo->sh_rest[shi] = diag_rest;
            topo->sh_alpha[shi] = alpha_sh;
            st->lam_sh[shi] = 0.0;
            ++shi;
        }
    }

    int bi = 0;
    for (int iy = 0; iy < GRID_H; ++iy) {
        for (int ix = 0; ix < GRID_W - 2; ++ix) {
            topo->b_a[bi] = iy * GRID_W + ix;
            topo->b_b[bi] = iy * GRID_W + ix + 2;
            topo->b_rest[bi] = bend_rest;
            topo->b_alpha[bi] = alpha_b;
            st->lam_b[bi] = 0.0;
            ++bi;
        }
    }
    for (int iy = 0; iy < GRID_H - 2; ++iy) {
        for (int ix = 0; ix < GRID_W; ++ix) {
            topo->b_a[bi] = iy * GRID_W + ix;
            topo->b_b[bi] = (iy + 2) * GRID_W + ix;
            topo->b_rest[bi] = bend_rest;
            topo->b_alpha[bi] = alpha_b;
            st->lam_b[bi] = 0.0;
            ++bi;
        }
    }

    st->sphere_hits = 0;
    st->floor_hits = 0;
}

static void solve_group(
    const double *inv_m,
    const int *ca,
    const int *cb,
    const double *crest,
    const double *calpha,
    int n,
    double *px,
    double *py,
    double *pz,
    double *lam
) {
    for (int c = 0; c < n; ++c) {
        int a = ca[c];
        int b = cb[c];
        double wa = inv_m[a];
        double wb = inv_m[b];
        double wsum = wa + wb;
        double dx = px[a] - px[b];
        double dy = py[a] - py[b];
        double dz = pz[a] - pz[b];
        double dist = sqrt(dx * dx + dy * dy + dz * dz);
        if (wsum > 0.0 && dist > 1.0e-12) {
            double c_err = dist - crest[c];
            double at = calpha[c];
            double lc = lam[c];
            double dlam = (0.0 - c_err - at * lc) / (wsum + at);
            lam[c] = lc + dlam;
            double s = dlam / dist;
            if (wa > 0.0) {
                double sa = wa * s;
                px[a] = px[a] + sa * dx;
                py[a] = py[a] + sa * dy;
                pz[a] = pz[a] + sa * dz;
            }
            if (wb > 0.0) {
                double sb = wb * s;
                px[b] = px[b] - sb * dx;
                py[b] = py[b] - sb * dy;
                pz[b] = pz[b] - sb * dz;
            }
        }
    }
}

static void project_obstacles(const ClothTopology *topo, ClothState *st) {
    double r2 = SPHERE_R * SPHERE_R;
    for (int i = 0; i < NUM_V; ++i) {
        if (topo->inv_m[i] > 0.0) {
            double dx = st->px[i] - SPHERE_CX;
            double dy = st->py[i] - SPHERE_CY;
            double dz = st->pz[i] - SPHERE_CZ;
            double d2 = dx * dx + dy * dy + dz * dz;
            if (d2 < r2 && d2 > 1.0e-18) {
                double inv_d = SPHERE_R / sqrt(d2);
                st->px[i] = SPHERE_CX + dx * inv_d;
                st->py[i] = SPHERE_CY + dy * inv_d;
                st->pz[i] = SPHERE_CZ + dz * inv_d;
                st->sphere_hits += 1;
            }
            if (st->py[i] < FLOOR_Y) {
                st->py[i] = FLOOR_Y;
                st->floor_hits += 1;
            }
        }
    }
}

static void run_substep(const ClothTopology *topo, ClothState *st, int sub_idx) {
    double t = (double)sub_idx * DT;
    for (int i = 0; i < NUM_V; ++i) {
        if (topo->inv_m[i] > 0.0) {
            double wx = 0.85 * smooth_wave(t * 1.4 + st->z[i] * 0.65 + 0.10);
            double wz = 2.60 + 1.40 * smooth_wave(t * 2.1 + st->x[i] * 0.80 + st->y[i] * 0.40);
            double vxi = (st->vx[i] + wx * DT) * DAMPING;
            double vyi = (st->vy[i] + GRAVITY_Y * DT) * DAMPING;
            double vzi = (st->vz[i] + wz * DT) * DAMPING;
            st->vx[i] = vxi;
            st->vy[i] = vyi;
            st->vz[i] = vzi;
            st->px[i] = st->x[i] + vxi * DT;
            st->py[i] = st->y[i] + vyi * DT;
            st->pz[i] = st->z[i] + vzi * DT;
        } else {
            st->px[i] = st->x[i];
            st->py[i] = st->y[i];
            st->pz[i] = st->z[i];
        }
    }

    for (int c = 0; c < NUM_STRUCT; ++c) {
        st->lam_s[c] = 0.0;
    }
    for (int c = 0; c < NUM_SHEAR; ++c) {
        st->lam_sh[c] = 0.0;
    }
    for (int c = 0; c < NUM_BEND; ++c) {
        st->lam_b[c] = 0.0;
    }

    for (int iter = 0; iter < SOLVER_ITERS; ++iter) {
        solve_group(
            topo->inv_m,
            topo->s_a,
            topo->s_b,
            topo->s_rest,
            topo->s_alpha,
            NUM_STRUCT,
            st->px,
            st->py,
            st->pz,
            st->lam_s
        );
        solve_group(
            topo->inv_m,
            topo->sh_a,
            topo->sh_b,
            topo->sh_rest,
            topo->sh_alpha,
            NUM_SHEAR,
            st->px,
            st->py,
            st->pz,
            st->lam_sh
        );
        solve_group(
            topo->inv_m,
            topo->b_a,
            topo->b_b,
            topo->b_rest,
            topo->b_alpha,
            NUM_BEND,
            st->px,
            st->py,
            st->pz,
            st->lam_b
        );
        project_obstacles(topo, st);
    }

    double inv_dt = 1.0 / DT;
    for (int i = 0; i < NUM_V; ++i) {
        if (topo->inv_m[i] > 0.0) {
            st->vx[i] = (st->px[i] - st->x[i]) * inv_dt;
            st->vy[i] = (st->py[i] - st->y[i]) * inv_dt;
            st->vz[i] = (st->pz[i] - st->z[i]) * inv_dt;
            st->x[i] = st->px[i];
            st->y[i] = st->py[i];
            st->z[i] = st->pz[i];
        }
    }
}

static double mean_constr_err(
    const double *x,
    const double *y,
    const double *z,
    const int *ca,
    const int *cb,
    const double *crest,
    int n
) {
    double tot = 0.0;
    for (int c = 0; c < n; ++c) {
        int a = ca[c];
        int b = cb[c];
        double dx = x[a] - x[b];
        double dy = y[a] - y[b];
        double dz = z[a] - z[b];
        tot += abs_f64(sqrt(dx * dx + dy * dy + dz * dz) - crest[c]);
    }
    return n > 0 ? (tot / (double)n) : 0.0;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    int frames = BASE_FRAMES * scale;
    int total_subs = frames * SUBSTEPS;

    ClothTopology *topo = (ClothTopology *)malloc(sizeof(ClothTopology));
    ClothState *st = (ClothState *)malloc(sizeof(ClothState));
    if (topo == NULL || st == NULL) {
        free(topo);
        free(st);
        return 1;
    }

    init_cloth(topo, st);
    for (int s = 0; s < total_subs; ++s) {
        run_substep(topo, st, s);
    }

    double avg_s = mean_constr_err(st->x, st->y, st->z, topo->s_a, topo->s_b, topo->s_rest, NUM_STRUCT);
    double avg_sh = mean_constr_err(st->x, st->y, st->z, topo->sh_a, topo->sh_b, topo->sh_rest, NUM_SHEAR);
    double avg_b = mean_constr_err(st->x, st->y, st->z, topo->b_a, topo->b_b, topo->b_rest, NUM_BEND);

    double ke = 0.0;
    double pe = 0.0;
    double com_x = 0.0;
    double com_y = 0.0;
    double com_z = 0.0;
    Hash64 h = fnv64_init();

    for (int i = 0; i < NUM_V; ++i) {
        com_x += st->x[i];
        com_y += st->y[i];
        com_z += st->z[i];
        if (topo->inv_m[i] > 0.0) {
            double vxi = st->vx[i];
            double vyi = st->vy[i];
            double vzi = st->vz[i];
            ke += 0.5 * (vxi * vxi + vyi * vyi + vzi * vzi);
            pe += 9.81 * (st->y[i] + 1.0);
        }
        h = fnv64_i64(h, round_i64(st->x[i] * 1000000.0));
        h = fnv64_i64(h, round_i64(st->y[i] * 1000000.0));
        h = fnv64_i64(h, round_i64(st->z[i] * 1000000.0));
        h = fnv64_i64(h, round_i64(st->vx[i] * 10000.0));
        h = fnv64_i64(h, round_i64(st->vy[i] * 10000.0));
        h = fnv64_i64(h, round_i64(st->vz[i] * 10000.0));
    }

    double inv_n = 1.0 / (double)NUM_V;
    int64_t com_x_e5 = round_i64(com_x * inv_n * 100000.0);
    int64_t com_y_e5 = round_i64(com_y * inv_n * 100000.0);
    int64_t com_z_e5 = round_i64(com_z * inv_n * 100000.0);
    int64_t ke_e4 = round_i64(ke * 10000.0);
    int64_t pe_e4 = round_i64(pe * 10000.0);
    int64_t serr_e6 = round_i64(avg_s * 1000000.0);
    int64_t sherr_e6 = round_i64(avg_sh * 1000000.0);
    int64_t berr_e6 = round_i64(avg_b * 1000000.0);

    printf(
        "render_cloth_xpbd_3d scale=%d grid=%dx%d frames=%d substeps=%d struct_c=%d shear_c=%d bend_c=%d\n",
        scale,
        GRID_W,
        GRID_H,
        frames,
        total_subs,
        NUM_STRUCT,
        NUM_SHEAR,
        NUM_BEND
    );
    printf(
        "result sphere_hits=%lld floor_hits=%lld com_e5=(%lld,%lld,%lld) ke_e4=%lld pe_e4=%lld serr_e6=%lld sherr_e6=%lld berr_e6=%lld pos_fnv64=%08x%08x\n",
        (long long)st->sphere_hits,
        (long long)st->floor_hits,
        (long long)com_x_e5,
        (long long)com_y_e5,
        (long long)com_z_e5,
        (long long)ke_e4,
        (long long)pe_e4,
        (long long)serr_e6,
        (long long)sherr_e6,
        (long long)berr_e6,
        h.hi,
        h.lo
    );

    free(topo);
    free(st);
    return 0;
}
