/*
 * Extended Position-Based Dynamics (XPBD) 3D Cloth Grid Solver with Distance +
 * Dihedral Bending Constraints and Verlet Integration (C99 Reference).
 *
 * Bit-exact C99 counterpart to `sim_cloth_xpbd_constraints.zed`.
 * Compile:
 *   gcc -std=c99 -O3 -march=native -ffp-contract=off -Wall -Wextra -Werror \
 *       sim_cloth_xpbd_constraints.c -o sim_cloth_xpbd_constraints_c -lm
 */

#include <inttypes.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define GRID_W 24
#define GRID_H 24
#define NUM_V (GRID_W * GRID_H)
#define STEPS_PER_SCALE 25
#define SUBSTEPS 2
#define SOLVER_ITERS 4

#define MAX_DIST 2162
#define MAX_BEND 1541

static const double CELL = 0.10;
static const double CELL_DIAG = 0.14142135623730951;
static const double MASS = 0.02;
static const double INV_MASS = 50.0;
static const double GRAV = 9.81;
static const double DT = 0.008333333333333333;
static const double INV_DT = 120.0;
static const double DT2 = 0.00006944444444444444;
static const double INV_DT2 = 14400.0;
static const double VERLET_DAMP = 0.997;
static const double ALPHA_STRUCT = 1.0e-5;
static const double ALPHA_SHEAR = 2.5e-5;
static const double ALPHA_BEND = 4.0e-3;
static const double PI_VAL = 3.14159265358979323846;
static const double Y_FLOOR = 0.0;
static const double FLOOR_FRIC = 0.85;

static const int64_t LCG_MASK = 2147483647LL;
static const uint64_t U32_MASK = 4294967295ULL;
static const int64_t SEED_INIT = 918273645LL;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

typedef struct {
    double inv_m[NUM_V];
    int da[MAX_DIST];
    int db[MAX_DIST];
    double drest[MAX_DIST];
    double dalpha[MAX_DIST];
    int n_dist;
    int b0[MAX_BEND];
    int b1[MAX_BEND];
    int b2[MAX_BEND];
    int b3[MAX_BEND];
    int n_bend;
} Mesh;

typedef struct {
    double x[NUM_V];
    double y[NUM_V];
    double z[NUM_V];
    double ox[NUM_V];
    double oy[NUM_V];
    double oz[NUM_V];
    double px[NUM_V];
    double py[NUM_V];
    double pz[NUM_V];
    double vx[NUM_V];
    double vy[NUM_V];
    double vz[NUM_V];
    double lam_d[MAX_DIST];
    double lam_b[MAX_BEND];
    int64_t floor_hits;
} Cloth;

static double fabs_d(double x) {
    return x < 0.0 ? 0.0 - x : x;
}

static int64_t round_i64(double x) {
    if (!isfinite(x)) {
        return 0;
    }
    return (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5);
}

static int64_t lcg_next(int64_t s) {
    return ((s & LCG_MASK) * 1103515245LL + 12345LL) & LCG_MASK;
}

static double lcg_uniform(int64_t s, double amp) {
    return ((double)(s & LCG_MASK) / 2147483648.0 * 2.0 - 1.0) * amp;
}

static double wave(double phase) {
    double p = phase + 1024.0;
    int64_t k = isfinite(p) ? (int64_t)p : 0;
    double u = p - (double)k;
    if (u < 0.5) {
        double s = u * 2.0;
        return 4.0 * s * (1.0 - s);
    } else {
        double s = (u - 0.5) * 2.0;
        return -4.0 * s * (1.0 - s);
    }
}

static double acos_poly(double x_in) {
    double x = x_in;
    if (x > 1.0) {
        x = 1.0;
    } else if (x < -1.0) {
        x = -1.0;
    }
    double ax = fabs_d(x);
    double p1 = -0.0170881256 + ax * (0.0066700901 + ax * -0.0012624911);
    double p2 = -0.0501743046 + ax * (0.0308918810 + ax * p1);
    double p = 1.5707963050 + ax * (-0.2145988016 + ax * (0.0889789874 + ax * p2));
    double res = sqrt(1.0 - ax) * p;
    return x < 0.0 ? PI_VAL - res : res;
}

static Hash64 fnv64_mix(Hash64 h, uint32_t whi, uint32_t wlo) {
    uint64_t xlo = (uint64_t)(h.lo ^ wlo);
    uint64_t plo = xlo * 435ULL;
    uint64_t nhi = ((uint64_t)(h.hi ^ whi) * 435ULL + (xlo & 16777215ULL) * 256ULL + (plo >> 32))
                   & U32_MASK;
    Hash64 out;
    out.hi = (uint32_t)nhi;
    out.lo = (uint32_t)(plo & U32_MASK);
    return out;
}

static Hash64 fnv64_f64_bits(Hash64 h, double x) {
    double ax = fabs_d(x);
    int small = ax < 0.0009765625 && ax > 0.0;
    double m = small ? ax * 1024.0 : ax;
    int64_t e = small ? 1013 : 1023;
    while (m >= 2.0 && e < 2046) {
        m = m * 0.5;
        e = e + 1;
    }
    while (m > 0.0 && m < 1.0 && e > 0) {
        m = m * 2.0;
        e = e - 1;
    }
    double t = (e > 0 ? m - 1.0 : m * 0.5) * 1048576.0;
    uint32_t mhi = (uint32_t)((int64_t)t & 1048575LL);
    uint32_t whi = x == 0.0
                       ? 0U
                       : ((x < 0.0 ? 2147483648U : 0U) + (uint32_t)e * 1048576U + mhi);
    uint32_t wlo = x == 0.0
                       ? 0U
                       : (uint32_t)((int64_t)((t - (double)mhi) * 4294967296.0)
                                    & (int64_t)U32_MASK);
    return fnv64_mix(h, whi, wlo);
}

static Hash64 fnv64_i64(Hash64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    return fnv64_mix(h, (uint32_t)((uv >> 32) & U32_MASK), (uint32_t)(uv & U32_MASK));
}

static int64_t parse_pos_int(const char *s) {
    if (s == NULL || s[0] == '\0') {
        return 0;
    }
    int64_t a = 0;
    for (int i = 0; s[i] != '\0'; ++i) {
        int b = (int)(unsigned char)s[i] - 48;
        if (b < 0 || b > 9 || a > 1000000LL) {
            return 0;
        }
        a = a * 10LL + (int64_t)b;
    }
    return (a > 0 && a <= 1000000LL) ? a : 0;
}

static int64_t parse_scale(int argc, char **argv) {
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            int64_t v = parse_pos_int(argv[i + 1]);
            return v > 0 ? v : 1;
        }
    }
    if (argc > 1) {
        int64_t v = parse_pos_int(argv[1]);
        if (v > 0) {
            return v;
        }
    }
    return 1;
}

static void build_mesh(Mesh *mesh) {
    for (int r = 0; r < GRID_H; ++r) {
        for (int c = 0; c < GRID_W; ++c) {
            int idx = r * GRID_W + c;
            int pinned = (r == 0 && (c == 0 || c == GRID_W / 2 || c == GRID_W - 1));
            mesh->inv_m[idx] = pinned ? 0.0 : INV_MASS;
        }
    }

    int nd = 0;
    for (int r = 0; r < GRID_H; ++r) {
        for (int c = 0; c < GRID_W - 1; ++c) {
            mesh->da[nd] = r * GRID_W + c;
            mesh->db[nd] = r * GRID_W + c + 1;
            mesh->drest[nd] = CELL;
            mesh->dalpha[nd] = ALPHA_STRUCT;
            nd++;
        }
    }
    for (int r = 0; r < GRID_H - 1; ++r) {
        for (int c = 0; c < GRID_W; ++c) {
            mesh->da[nd] = r * GRID_W + c;
            mesh->db[nd] = (r + 1) * GRID_W + c;
            mesh->drest[nd] = CELL;
            mesh->dalpha[nd] = ALPHA_STRUCT;
            nd++;
        }
    }
    for (int r = 0; r < GRID_H - 1; ++r) {
        for (int c = 0; c < GRID_W - 1; ++c) {
            mesh->da[nd] = r * GRID_W + c;
            mesh->db[nd] = (r + 1) * GRID_W + c + 1;
            mesh->drest[nd] = CELL_DIAG;
            mesh->dalpha[nd] = ALPHA_SHEAR;
            nd++;
        }
    }
    for (int r = 0; r < GRID_H - 1; ++r) {
        for (int c = 0; c < GRID_W - 1; ++c) {
            mesh->da[nd] = r * GRID_W + c + 1;
            mesh->db[nd] = (r + 1) * GRID_W + c;
            mesh->drest[nd] = CELL_DIAG;
            mesh->dalpha[nd] = ALPHA_SHEAR;
            nd++;
        }
    }
    mesh->n_dist = nd;

    int nb = 0;
    for (int r = 0; r < GRID_H - 1; ++r) {
        for (int c = 0; c < GRID_W - 1; ++c) {
            mesh->b0[nb] = r * GRID_W + c;
            mesh->b1[nb] = (r + 1) * GRID_W + c + 1;
            mesh->b2[nb] = r * GRID_W + c + 1;
            mesh->b3[nb] = (r + 1) * GRID_W + c;
            nb++;
        }
    }
    for (int r = 1; r < GRID_H - 1; ++r) {
        for (int c = 0; c < GRID_W - 1; ++c) {
            mesh->b0[nb] = r * GRID_W + c;
            mesh->b1[nb] = r * GRID_W + c + 1;
            mesh->b2[nb] = (r - 1) * GRID_W + c;
            mesh->b3[nb] = (r + 1) * GRID_W + c + 1;
            nb++;
        }
    }
    for (int r = 0; r < GRID_H - 1; ++r) {
        for (int c = 1; c < GRID_W - 1; ++c) {
            mesh->b0[nb] = r * GRID_W + c;
            mesh->b1[nb] = (r + 1) * GRID_W + c;
            mesh->b2[nb] = r * GRID_W + c - 1;
            mesh->b3[nb] = (r + 1) * GRID_W + c + 1;
            nb++;
        }
    }
    mesh->n_bend = nb;
}

static void init_cloth(Cloth *st) {
    int64_t seed = SEED_INIT;
    for (int r = 0; r < GRID_H; ++r) {
        for (int c = 0; c < GRID_W; ++c) {
            int i = r * GRID_W + c;
            seed = lcg_next(seed);
            double jy = lcg_uniform(seed, 0.004);
            seed = lcg_next(seed);
            double jz = lcg_uniform(seed, 0.004);
            double x0 = ((double)c - (double)(GRID_W - 1) * 0.5) * CELL;
            double y0 = 1.65 - (double)r * CELL * 0.25 + (r == 0 ? 0.0 : jy);
            double z0 = (double)r * CELL * 0.9682458365518543 + (r == 0 ? 0.0 : jz);
            st->x[i] = x0;
            st->y[i] = y0;
            st->z[i] = z0;
            st->ox[i] = x0;
            st->oy[i] = y0;
            st->oz[i] = z0;
            st->px[i] = x0;
            st->py[i] = y0;
            st->pz[i] = z0;
            st->vx[i] = 0.0;
            st->vy[i] = 0.0;
            st->vz[i] = 0.0;
        }
    }
    for (int k = 0; k < MAX_DIST; ++k) {
        st->lam_d[k] = 0.0;
    }
    for (int k = 0; k < MAX_BEND; ++k) {
        st->lam_b[k] = 0.0;
    }
    st->floor_hits = 0;
}

static void verlet_predict(Cloth *st, const Mesh *mesh, double t) {
    double gust = 1.0 + 0.45 * wave(t * 1.35);
    for (int i = 0; i < NUM_V; ++i) {
        double w = mesh->inv_m[i];
        if (w > 0.0) {
            double xi = st->x[i];
            double yi = st->y[i];
            double zi = st->z[i];
            double wx = 0.08 * gust * wave(t * 2.1 + zi * 0.9 + yi * 0.4);
            double wy = 0.04 * gust * wave(t * 1.7 + xi * 1.1);
            double wz = 0.14 * gust * (0.6 + 0.4 * wave(t * 1.9 + xi * 0.8 + yi * 0.5));
            double ax = wx * w;
            double ay = wy * w - GRAV;
            double az = wz * w;
            st->px[i] = xi + VERLET_DAMP * (xi - st->ox[i]) + ax * DT2;
            st->py[i] = yi + VERLET_DAMP * (yi - st->oy[i]) + ay * DT2;
            st->pz[i] = zi + VERLET_DAMP * (zi - st->oz[i]) + az * DT2;
        } else {
            st->px[i] = st->x[i];
            st->py[i] = st->y[i];
            st->pz[i] = st->z[i];
        }
    }
}

static void solve_distance_xpbd(Cloth *st, const Mesh *mesh) {
    for (int k = 0; k < mesh->n_dist; ++k) {
        int i = mesh->da[k];
        int j = mesh->db[k];
        double wi = mesh->inv_m[i];
        double wj = mesh->inv_m[j];
        double wsum = wi + wj;
        if (wsum > 0.0) {
            double dx = st->px[i] - st->px[j];
            double dy = st->py[i] - st->py[j];
            double dz = st->pz[i] - st->pz[j];
            double d = sqrt(dx * dx + dy * dy + dz * dz);
            if (d > 1.0e-12) {
                double c_val = d - mesh->drest[k];
                double t_alpha = mesh->dalpha[k] * INV_DT2;
                double lam = st->lam_d[k];
                double dlam = (-c_val - t_alpha * lam) / (wsum + t_alpha);
                st->lam_d[k] = lam + dlam;
                double inv_d = dlam / d;
                if (wi > 0.0) {
                    st->px[i] = st->px[i] + wi * inv_d * dx;
                    st->py[i] = st->py[i] + wi * inv_d * dy;
                    st->pz[i] = st->pz[i] + wi * inv_d * dz;
                }
                if (wj > 0.0) {
                    st->px[j] = st->px[j] - wj * inv_d * dx;
                    st->py[j] = st->py[j] - wj * inv_d * dy;
                    st->pz[j] = st->pz[j] - wj * inv_d * dz;
                }
            }
        }
    }
}

static void solve_dihedral_xpbd(Cloth *st, const Mesh *mesh) {
    double t_alpha = ALPHA_BEND * INV_DT2;
    for (int k = 0; k < mesh->n_bend; ++k) {
        int i0 = mesh->b0[k];
        int i1 = mesh->b1[k];
        int i2 = mesh->b2[k];
        int i3 = mesh->b3[k];
        double w0 = mesh->inv_m[i0];
        double w1 = mesh->inv_m[i1];
        double w2 = mesh->inv_m[i2];
        double w3 = mesh->inv_m[i3];
        if (w0 + w1 + w2 + w3 > 0.0) {
            double p0x = st->px[i0];
            double p0y = st->py[i0];
            double p0z = st->pz[i0];
            double p1x = st->px[i1] - p0x;
            double p1y = st->py[i1] - p0y;
            double p1z = st->pz[i1] - p0z;
            double p2x = st->px[i2] - p0x;
            double p2y = st->py[i2] - p0y;
            double p2z = st->pz[i2] - p0z;
            double p3x = st->px[i3] - p0x;
            double p3y = st->py[i3] - p0y;
            double p3z = st->pz[i3] - p0z;

            double c1x = p1y * p2z - p1z * p2y;
            double c1y = p1z * p2x - p1x * p2z;
            double c1z = p1x * p2y - p1y * p2x;
            double c2x = p1y * p3z - p1z * p3y;
            double c2y = p1z * p3x - p1x * p3z;
            double c2z = p1x * p3y - p1y * p3x;

            double l1 = sqrt(c1x * c1x + c1y * c1y + c1z * c1z);
            double l2 = sqrt(c2x * c2x + c2y * c2y + c2z * c2z);
            if (l1 > 1.0e-12 && l2 > 1.0e-12) {
                double inv_l1 = 1.0 / l1;
                double inv_l2 = 1.0 / l2;
                double n1x = c1x * inv_l1;
                double n1y = c1y * inv_l1;
                double n1z = c1z * inv_l1;
                double n2x = c2x * inv_l2;
                double n2y = c2y * inv_l2;
                double n2z = c2z * inv_l2;

                double d = n1x * n2x + n1y * n2y + n1z * n2z;
                if (d > 1.0) {
                    d = 1.0;
                } else if (d < -1.0) {
                    d = -1.0;
                }
                double one_m_d2 = 1.0 - d * d;
                if (one_m_d2 > 1.0e-12) {
                    double q2x = ((p1y * n2z - p1z * n2y) + (n1y * p1z - n1z * p1y) * d) * inv_l1;
                    double q2y = ((p1z * n2x - p1x * n2z) + (n1z * p1x - n1x * p1z) * d) * inv_l1;
                    double q2z = ((p1x * n2y - p1y * n2x) + (n1x * p1y - n1y * p1x) * d) * inv_l1;

                    double q3x = ((p1y * n1z - p1z * n1y) + (n2y * p1z - n2z * p1y) * d) * inv_l2;
                    double q3y = ((p1z * n1x - p1x * n1z) + (n2z * p1x - n2x * p1z) * d) * inv_l2;
                    double q3z = ((p1x * n1y - p1y * n1x) + (n2x * p1y - n2y * p1x) * d) * inv_l2;

                    double t1x = ((p2y * n2z - p2z * n2y) + (n1y * p2z - n1z * p2y) * d) * inv_l1;
                    double t1y = ((p2z * n2x - p2x * n2z) + (n1z * p2x - n1x * p2z) * d) * inv_l1;
                    double t1z = ((p2x * n2y - p2y * n2x) + (n1x * p2y - n1y * p2x) * d) * inv_l1;

                    double t2x = ((p3y * n1z - p3z * n1y) + (n2y * p3z - n2z * p3y) * d) * inv_l2;
                    double t2y = ((p3z * n1x - p3x * n1z) + (n2z * p3x - n2x * p3z) * d) * inv_l2;
                    double t2z = ((p3x * n1y - p3y * n1x) + (n2x * p3y - n2y * p3x) * d) * inv_l2;

                    double q1x = 0.0 - t1x - t2x;
                    double q1y = 0.0 - t1y - t2y;
                    double q1z = 0.0 - t1z - t2z;

                    double q0x = 0.0 - q1x - q2x - q3x;
                    double q0y = 0.0 - q1y - q2y - q3y;
                    double q0z = 0.0 - q1z - q2z - q3z;

                    double s_sum = w0 * (q0x * q0x + q0y * q0y + q0z * q0z)
                                   + w1 * (q1x * q1x + q1y * q1y + q1z * q1z)
                                   + w2 * (q2x * q2x + q2y * q2y + q2z * q2z)
                                   + w3 * (q3x * q3x + q3y * q3y + q3z * q3z);
                    double denom = s_sum + t_alpha * one_m_d2;
                    if (denom > 1.0e-12) {
                        double c_val = acos_poly(d) - PI_VAL;
                        double lam = st->lam_b[k];
                        double rhs = c_val + t_alpha * lam;
                        double dlam = (0.0 - rhs * one_m_d2) / denom;
                        double factor = (0.0 - rhs * sqrt(one_m_d2)) / denom;
                        st->lam_b[k] = lam + dlam;
                        if (w0 > 0.0) {
                            st->px[i0] = st->px[i0] + w0 * factor * q0x;
                            st->py[i0] = st->py[i0] + w0 * factor * q0y;
                            st->pz[i0] = st->pz[i0] + w0 * factor * q0z;
                        }
                        if (w1 > 0.0) {
                            st->px[i1] = st->px[i1] + w1 * factor * q1x;
                            st->py[i1] = st->py[i1] + w1 * factor * q1y;
                            st->pz[i1] = st->pz[i1] + w1 * factor * q1z;
                        }
                        if (w2 > 0.0) {
                            st->px[i2] = st->px[i2] + w2 * factor * q2x;
                            st->py[i2] = st->py[i2] + w2 * factor * q2y;
                            st->pz[i2] = st->pz[i2] + w2 * factor * q2z;
                        }
                        if (w3 > 0.0) {
                            st->px[i3] = st->px[i3] + w3 * factor * q3x;
                            st->py[i3] = st->py[i3] + w3 * factor * q3y;
                            st->pz[i3] = st->pz[i3] + w3 * factor * q3z;
                        }
                    }
                }
            }
        }
    }
}

static void project_floor(Cloth *st, const Mesh *mesh) {
    for (int i = 0; i < NUM_V; ++i) {
        if (mesh->inv_m[i] > 0.0 && st->py[i] < Y_FLOOR) {
            st->py[i] = Y_FLOOR;
            st->px[i] = st->x[i] + (st->px[i] - st->x[i]) * FLOOR_FRIC;
            st->pz[i] = st->z[i] + (st->pz[i] - st->z[i]) * FLOOR_FRIC;
            st->floor_hits = st->floor_hits + 1;
        }
    }
}

static void verlet_commit(Cloth *st, const Mesh *mesh) {
    for (int i = 0; i < NUM_V; ++i) {
        if (mesh->inv_m[i] > 0.0) {
            double xi = st->x[i];
            double yi = st->y[i];
            double zi = st->z[i];
            double pxi = st->px[i];
            double pyi = st->py[i];
            double pzi = st->pz[i];
            st->ox[i] = xi;
            st->oy[i] = yi;
            st->oz[i] = zi;
            st->x[i] = pxi;
            st->y[i] = pyi;
            st->z[i] = pzi;
            st->vx[i] = (pxi - xi) * INV_DT;
            st->vy[i] = (pyi - yi) * INV_DT;
            st->vz[i] = (pzi - zi) * INV_DT;
        }
    }
}

int main(int argc, char **argv) {
    int64_t scale = parse_scale(argc, argv);
    int64_t total_steps = STEPS_PER_SCALE * scale;
    int64_t total_substeps = total_steps * SUBSTEPS;

    Mesh *mesh = (Mesh *)calloc(1, sizeof(Mesh));
    Cloth *st = (Cloth *)calloc(1, sizeof(Cloth));
    if (mesh == NULL || st == NULL) {
        free(mesh);
        free(st);
        return 1;
    }
    build_mesh(mesh);
    init_cloth(st);

    for (int64_t s = 0; s < total_substeps; ++s) {
        double t = (double)s * DT;
        verlet_predict(st, mesh, t);
        for (int k = 0; k < mesh->n_dist; ++k) {
            st->lam_d[k] = 0.0;
        }
        for (int k = 0; k < mesh->n_bend; ++k) {
            st->lam_b[k] = 0.0;
        }
        for (int it = 0; it < SOLVER_ITERS; ++it) {
            solve_distance_xpbd(st, mesh);
            solve_dihedral_xpbd(st, mesh);
            project_floor(st, mesh);
        }
        verlet_commit(st, mesh);
    }

    double ke = 0.0;
    double pe = 0.0;
    Hash64 h = {3421674724U, 2216829733U};
    for (int i = 0; i < NUM_V; ++i) {
        if (mesh->inv_m[i] > 0.0) {
            double vx = st->vx[i];
            double vy = st->vy[i];
            double vz = st->vz[i];
            ke = ke + 0.5 * MASS * (vx * vx + vy * vy + vz * vz);
            pe = pe + MASS * GRAV * st->y[i];
        }
        h = fnv64_f64_bits(h, st->x[i]);
        h = fnv64_f64_bits(h, st->y[i]);
        h = fnv64_f64_bits(h, st->z[i]);
        h = fnv64_f64_bits(h, st->vx[i]);
        h = fnv64_f64_bits(h, st->vy[i]);
        h = fnv64_f64_bits(h, st->vz[i]);
    }

    double dist_err = 0.0;
    for (int k = 0; k < mesh->n_dist; ++k) {
        int i = mesh->da[k];
        int j = mesh->db[k];
        double dx = st->x[i] - st->x[j];
        double dy = st->y[i] - st->y[j];
        double dz = st->z[i] - st->z[j];
        dist_err = dist_err + fabs_d(sqrt(dx * dx + dy * dy + dz * dz) - mesh->drest[k]);
    }

    double bend_err = 0.0;
    for (int k = 0; k < mesh->n_bend; ++k) {
        int i0 = mesh->b0[k];
        int i1 = mesh->b1[k];
        int i2 = mesh->b2[k];
        int i3 = mesh->b3[k];
        double p1x = st->x[i1] - st->x[i0];
        double p1y = st->y[i1] - st->y[i0];
        double p1z = st->z[i1] - st->z[i0];
        double p2x = st->x[i2] - st->x[i0];
        double p2y = st->y[i2] - st->y[i0];
        double p2z = st->z[i2] - st->z[i0];
        double p3x = st->x[i3] - st->x[i0];
        double p3y = st->y[i3] - st->y[i0];
        double p3z = st->z[i3] - st->z[i0];
        double c1x = p1y * p2z - p1z * p2y;
        double c1y = p1z * p2x - p1x * p2z;
        double c1z = p1x * p2y - p1y * p2x;
        double c2x = p1y * p3z - p1z * p3y;
        double c2y = p1z * p3x - p1x * p3z;
        double c2z = p1x * p3y - p1y * p3x;
        double l1 = sqrt(c1x * c1x + c1y * c1y + c1z * c1z);
        double l2 = sqrt(c2x * c2x + c2y * c2y + c2z * c2z);
        if (l1 > 1.0e-12 && l2 > 1.0e-12) {
            double d = (c1x * c2x + c1y * c2y + c1z * c2z) / (l1 * l2);
            bend_err = bend_err + fabs_d(acos_poly(d) - PI_VAL);
        }
    }

    h = fnv64_f64_bits(h, ke);
    h = fnv64_f64_bits(h, pe);
    h = fnv64_f64_bits(h, dist_err);
    h = fnv64_f64_bits(h, bend_err);
    h = fnv64_i64(h, st->floor_hits);

    int64_t ke_e6 = round_i64(ke * 1.0e6);
    int64_t pe_e6 = round_i64(pe * 1.0e6);
    int64_t derr_e6 = round_i64(dist_err * 1.0e6);
    int64_t berr_e6 = round_i64(bend_err * 1.0e6);
    int64_t ok = (ke > 0.0 && pe > 0.0 && dist_err >= 0.0 && dist_err < 50.0
                  && bend_err > 0.0 && bend_err < 5000.0)
                     ? 1
                     : 0;

    printf(
        "sim_cloth_xpbd_constraints scale=%" PRId64 " grid=%dx%d steps=%" PRId64
        " substeps=%" PRId64 " dist_c=%d bend_c=%d floor_hits=%" PRId64
        " ke_e6=%" PRId64 " pe_e6=%" PRId64 " dist_err_e6=%" PRId64
        " bend_err_e6=%" PRId64 " ok=%" PRId64 " checksum=%08" PRIx32 "%08" PRIx32 "\n",
        scale,
        GRID_W,
        GRID_H,
        total_steps,
        total_substeps,
        mesh->n_dist,
        mesh->n_bend,
        st->floor_hits,
        ke_e6,
        pe_e6,
        derr_e6,
        berr_e6,
        ok,
        h.hi,
        h.lo
    );

    free(mesh);
    free(st);
    return ok ? 0 : 1;
}
