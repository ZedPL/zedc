/*
 * 3D Position-Based Dynamics (PBD) Cloth Mesh Simulation with Aerodynamic Wind Drag
 * and Sphere Collision Projection (C99 Reference Implementation).
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define GRID_W 20
#define GRID_H 20
#define NUM_V (GRID_W * GRID_H)
#define MAX_DIST 1600
#define MAX_BEND 800
#define MAX_TRIS 800

static const double CELL = 0.12;
static const double MASS = 0.025;
static const double INV_MASS = 40.0;
static const double GRAV = 9.81;
static const double DT = 0.008333333333333333;
static const double INV_DT = 120.0;
static const double DAMP = 0.996;
static const double K_STRUCT = 0.85;
static const double K_SHEAR = 0.65;
static const double K_BEND = 0.30;
static const double C_DRAG_3 = 0.245;
static const double C_SKIN_3 = 0.02;
static const double SX = 0.0;
static const double SY = 1.15;
static const double SZ = 0.55;
static const double R_COL = 0.495;
static const double R_COL2 = 0.245025;
static const double FRIC_TAN = 0.85;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

typedef struct {
    double inv_m[NUM_V];
    int da[MAX_DIST];
    int db[MAX_DIST];
    double drest[MAX_DIST];
    double dk[MAX_DIST];
    int n_dist;
    int ba[MAX_BEND];
    int bb[MAX_BEND];
    double brest[MAX_BEND];
    int n_bend;
    int t0[MAX_TRIS];
    int t1[MAX_TRIS];
    int t2[MAX_TRIS];
    int n_tris;
} Mesh;

typedef struct {
    double x[NUM_V], y[NUM_V], z[NUM_V];
    double px[NUM_V], py[NUM_V], pz[NUM_V];
    double vx[NUM_V], vy[NUM_V], vz[NUM_V];
    int64_t hits;
    double aero_imp;
} Cloth;

static int64_t round_i64(double v) {
    if (!isfinite(v)) return 0;
    return (int64_t)(v >= 0.0 ? v + 0.5 : v - 0.5);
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
        return 0.0 - 4.0 * s * (1.0 - s);
    }
}

static Hash64 fnv64_byte(Hash64 h, uint8_t b) {
    uint64_t xlo = (uint64_t)(h.lo ^ (uint32_t)b);
    uint64_t plo = xlo * 435ULL;
    uint64_t nhi = ((uint64_t)h.hi * 435ULL + (xlo & 16777215ULL) * 256ULL + (plo >> 32)) & 0xFFFFFFFFULL;
    Hash64 out = {(uint32_t)nhi, (uint32_t)(plo & 0xFFFFFFFFULL)};
    return out;
}

static Hash64 fnv64_i64(Hash64 h, int64_t v) {
    for (int k = 0; k < 8; k++) {
        h = fnv64_byte(h, (uint8_t)(((uint64_t)v >> (k * 8)) & 255ULL));
    }
    return h;
}

static int parse_scale(const char *s) {
    int64_t acc = 0;
    int ok = (s != NULL && s[0] != '\0');
    for (size_t i = 0; ok && s[i] != '\0'; i++) {
        int b = (unsigned char)s[i] - 48;
        if (b >= 0 && b <= 9 && acc <= 1000000) {
            acc = acc * 10 + b;
        } else {
            ok = 0;
        }
    }
    return (ok && acc > 0 && acc <= 1000000) ? (int)acc : 1;
}

static void build_mesh(Mesh *mesh) {
    memset(mesh, 0, sizeof(*mesh));
    double diag = CELL * sqrt(2.0);
    for (int idx = 0; idx < NUM_V; idx++) {
        int row = idx / GRID_W;
        int col = idx % GRID_W;
        int pinned = (row == 0 && (col == 0 || col == 5 || col == 10 || col == 15 || col == 19));
        mesh->inv_m[idx] = pinned ? 0.0 : INV_MASS;

        if (col + 1 < GRID_W) {
            int n = mesh->n_dist++;
            mesh->da[n] = idx;
            mesh->db[n] = idx + 1;
            mesh->drest[n] = CELL;
            mesh->dk[n] = K_STRUCT;
        }
        if (row + 1 < GRID_H) {
            int n = mesh->n_dist++;
            mesh->da[n] = idx;
            mesh->db[n] = idx + GRID_W;
            mesh->drest[n] = CELL;
            mesh->dk[n] = K_STRUCT;
        }
        if (row + 1 < GRID_H && col + 1 < GRID_W) {
            int n1 = mesh->n_dist++;
            mesh->da[n1] = idx;
            mesh->db[n1] = idx + GRID_W + 1;
            mesh->drest[n1] = diag;
            mesh->dk[n1] = K_SHEAR;

            int n2 = mesh->n_dist++;
            mesh->da[n2] = idx + 1;
            mesh->db[n2] = idx + GRID_W;
            mesh->drest[n2] = diag;
            mesh->dk[n2] = K_SHEAR;
        }

        if (col + 2 < GRID_W) {
            int n = mesh->n_bend++;
            mesh->ba[n] = idx;
            mesh->bb[n] = idx + 2;
            mesh->brest[n] = 2.0 * CELL;
        }
        if (row + 2 < GRID_H) {
            int n = mesh->n_bend++;
            mesh->ba[n] = idx;
            mesh->bb[n] = idx + 2 * GRID_W;
            mesh->brest[n] = 2.0 * CELL;
        }
        if (row + 1 < GRID_H && col + 1 < GRID_W) {
            int v10 = idx + GRID_W;
            int v11 = idx + GRID_W + 1;
            int v01 = idx + 1;
            int t_a = mesh->n_tris++;
            mesh->t0[t_a] = idx;
            mesh->t1[t_a] = v10;
            mesh->t2[t_a] = v11;
            int t_b = mesh->n_tris++;
            mesh->t0[t_b] = idx;
            mesh->t1[t_b] = v11;
            mesh->t2[t_b] = v01;
        }
    }
}

static void init_cloth(Cloth *st) {
    memset(st, 0, sizeof(*st));
    for (int idx = 0; idx < NUM_V; idx++) {
        double x = (double)(idx % GRID_W) * CELL - 1.14;
        double y = 2.40 - (double)(idx / GRID_W) * CELL;
        st->x[idx] = x;
        st->y[idx] = y;
        st->z[idx] = 0.0;
        st->px[idx] = x;
        st->py[idx] = y;
        st->pz[idx] = 0.0;
    }
}

static double eval_wind_forces(
    const Cloth *st,
    const Mesh *mesh,
    double t,
    double *fx,
    double *fy,
    double *fz
) {
    memset(fx, 0, NUM_V * sizeof(double));
    memset(fy, 0, NUM_V * sizeof(double));
    memset(fz, 0, NUM_V * sizeof(double));
    double imp = 0.0;
    for (int ti = 0; ti < mesh->n_tris; ti++) {
        int i0 = mesh->t0[ti];
        int i1 = mesh->t1[ti];
        int i2 = mesh->t2[ti];
        double x0 = st->x[i0], y0 = st->y[i0], z0 = st->z[i0];
        double x1 = st->x[i1], y1 = st->y[i1], z1 = st->z[i1];
        double x2 = st->x[i2], y2 = st->y[i2], z2 = st->z[i2];
        double e1x = x1 - x0, e1y = y1 - y0, e1z = z1 - z0;
        double e2x = x2 - x0, e2y = y2 - y0, e2z = z2 - z0;
        double nx = e1y * e2z - e1z * e2y;
        double ny = e1z * e2x - e1x * e2z;
        double nz = e1x * e2y - e1y * e2x;
        double nlen = sqrt(nx * nx + ny * ny + nz * nz);
        if (nlen > 1.0e-12) {
            double cx = (x0 + x1 + x2) / 3.0;
            double cy = (y0 + y1 + y2) / 3.0;
            double gust = 1.0 + 0.35 * wave(t * 0.85 + cx * 0.25) + 0.20 * wave(t * 1.90 + cy * 0.30);
            double wx = 1.6 * wave(t * 0.60 + cy * 0.20);
            double wy = 0.5 * wave(t * 1.10 + cx * 0.35);
            double wz = 7.5 * gust;
            double vrx = wx - (st->vx[i0] + st->vx[i1] + st->vx[i2]) / 3.0;
            double vry = wy - (st->vy[i0] + st->vy[i1] + st->vy[i2]) / 3.0;
            double vrz = wz - (st->vz[i0] + st->vz[i1] + st->vz[i2]) / 3.0;
            double unx = nx / nlen, uny = ny / nlen, unz = nz / nlen;
            double vn = vrx * unx + vry * uny + vrz * unz;
            double vmag = sqrt(vrx * vrx + vry * vry + vrz * vrz);
            double area = 0.5 * nlen;
            double cn = C_DRAG_3 * area * vmag * vn;
            double ct = C_SKIN_3 * area * vmag;
            double dfx = cn * unx + ct * (vrx - vn * unx);
            double dfy = cn * uny + ct * (vry - vn * uny);
            double dfz = cn * unz + ct * (vrz - vn * unz);
            fx[i0] += dfx; fx[i1] += dfx; fx[i2] += dfx;
            fy[i0] += dfy; fy[i1] += dfy; fy[i2] += dfy;
            fz[i0] += dfz; fz[i1] += dfz; fz[i2] += dfz;
            imp += sqrt(dfx * dfx + dfy * dfy + dfz * dfz) * DT;
        }
    }
    return imp;
}

static void predict_pos(Cloth *st, const Mesh *mesh, const double *fx, const double *fy, const double *fz, double imp) {
    for (int i = 0; i < NUM_V; i++) {
        double w = mesh->inv_m[i];
        if (w > 0.0) {
            double nvx = (st->vx[i] + DT * (w * fx[i])) * DAMP;
            double nvy = (st->vy[i] + DT * (w * fy[i] - GRAV)) * DAMP;
            double nvz = (st->vz[i] + DT * (w * fz[i])) * DAMP;
            st->vx[i] = nvx;
            st->vy[i] = nvy;
            st->vz[i] = nvz;
            st->px[i] = st->x[i] + DT * nvx;
            st->py[i] = st->y[i] + DT * nvy;
            st->pz[i] = st->z[i] + DT * nvz;
        } else {
            st->px[i] = st->x[i];
            st->py[i] = st->y[i];
            st->pz[i] = st->z[i];
        }
    }
    st->aero_imp += imp;
}

static void solve_dist(Cloth *st, const Mesh *mesh) {
    for (int ci = 0; ci < mesh->n_dist; ci++) {
        int a = mesh->da[ci];
        int b = mesh->db[ci];
        double wa = mesh->inv_m[a];
        double wb = mesh->inv_m[b];
        double wsum = wa + wb;
        if (wsum > 0.0) {
            double dx = st->px[a] - st->px[b];
            double dy = st->py[a] - st->py[b];
            double dz = st->pz[a] - st->pz[b];
            double dlen = sqrt(dx * dx + dy * dy + dz * dz);
            if (dlen > 1.0e-12) {
                double corr = ((dlen - mesh->drest[ci]) / dlen) * (mesh->dk[ci] / wsum);
                st->px[a] -= wa * corr * dx;
                st->px[b] += wb * corr * dx;
                st->py[a] -= wa * corr * dy;
                st->py[b] += wb * corr * dy;
                st->pz[a] -= wa * corr * dz;
                st->pz[b] += wb * corr * dz;
            }
        }
    }
}

static void solve_bend(Cloth *st, const Mesh *mesh) {
    for (int ci = 0; ci < mesh->n_bend; ci++) {
        int a = mesh->ba[ci];
        int b = mesh->bb[ci];
        double wa = mesh->inv_m[a];
        double wb = mesh->inv_m[b];
        double wsum = wa + wb;
        if (wsum > 0.0) {
            double dx = st->px[a] - st->px[b];
            double dy = st->py[a] - st->py[b];
            double dz = st->pz[a] - st->pz[b];
            double dlen = sqrt(dx * dx + dy * dy + dz * dz);
            if (dlen > 1.0e-12) {
                double corr = ((dlen - mesh->brest[ci]) / dlen) * (K_BEND / wsum);
                st->px[a] -= wa * corr * dx;
                st->px[b] += wb * corr * dx;
                st->py[a] -= wa * corr * dy;
                st->py[b] += wb * corr * dy;
                st->pz[a] -= wa * corr * dz;
                st->pz[b] += wb * corr * dz;
            }
        }
    }
}

static void project_sphere(Cloth *st, const Mesh *mesh) {
    for (int i = 0; i < NUM_V; i++) {
        if (mesh->inv_m[i] > 0.0) {
            double dx = st->px[i] - SX;
            double dy = st->py[i] - SY;
            double dz = st->pz[i] - SZ;
            double d2 = dx * dx + dy * dy + dz * dz;
            if (d2 < R_COL2) {
                double d = sqrt(d2);
                double nx = (d > 1.0e-12) ? (dx / d) : 0.0;
                double ny = (d > 1.0e-12) ? (dy / d) : 0.0;
                double nz = (d > 1.0e-12) ? (dz / d) : -1.0;
                double sx = SX + nx * R_COL;
                double sy = SY + ny * R_COL;
                double sz = SZ + nz * R_COL;
                double mx = sx - st->x[i];
                double my = sy - st->y[i];
                double mz = sz - st->z[i];
                double mn = mx * nx + my * ny + mz * nz;
                double tx = mx - mn * nx;
                double ty = my - mn * ny;
                double tz = mz - mn * nz;
                st->px[i] = st->x[i] + mn * nx + FRIC_TAN * tx;
                st->py[i] = st->y[i] + mn * ny + FRIC_TAN * ty;
                st->pz[i] = st->z[i] + mn * nz + FRIC_TAN * tz;
                st->hits++;
            }
        }
    }
}

static void update_vel(Cloth *st, const Mesh *mesh) {
    for (int i = 0; i < NUM_V; i++) {
        if (mesh->inv_m[i] > 0.0) {
            double pxi = st->px[i], pyi = st->py[i], pzi = st->pz[i];
            st->vx[i] = (pxi - st->x[i]) * INV_DT;
            st->vy[i] = (pyi - st->y[i]) * INV_DT;
            st->vz[i] = (pzi - st->z[i]) * INV_DT;
            st->x[i] = pxi;
            st->y[i] = pyi;
            st->z[i] = pzi;
        }
    }
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_scale(argv[1]) : 1;
    int steps = 20 * scale;
    Mesh mesh;
    Cloth st;
    double fx[NUM_V], fy[NUM_V], fz[NUM_V];
    build_mesh(&mesh);
    init_cloth(&st);

    for (int s = 0; s < steps * 2; s++) {
        double t = (double)s * DT;
        double imp = eval_wind_forces(&st, &mesh, t, fx, fy, fz);
        predict_pos(&st, &mesh, fx, fy, fz, imp);
        solve_dist(&st, &mesh);
        solve_bend(&st, &mesh);
        solve_dist(&st, &mesh);
        solve_bend(&st, &mesh);
        project_sphere(&st, &mesh);
        update_vel(&st, &mesh);
    }

    double ke = 0.0, pe = 0.0;
    Hash64 h = {3421674724U, 2216829733U};
    for (int i = 0; i < NUM_V; i++) {
        if (mesh.inv_m[i] > 0.0) {
            double vx = st.vx[i], vy = st.vy[i], vz = st.vz[i];
            ke += 0.5 * MASS * (vx * vx + vy * vy + vz * vz);
            pe += MASS * GRAV * (st.y[i] + 1.0);
        }
        h = fnv64_i64(h, round_i64(st.x[i] * 100000.0));
        h = fnv64_i64(h, round_i64(st.y[i] * 100000.0));
        h = fnv64_i64(h, round_i64(st.z[i] * 100000.0));
    }

    int64_t ke_e6 = round_i64(ke * 1000000.0);
    int64_t pe_e6 = round_i64(pe * 1000000.0);
    int64_t aero_e4 = round_i64(st.aero_imp * 10000.0);
    printf(
        "sim_cloth_pbd_wind scale=%d grid=%dx%d steps=%d dist_c=%d bend_c=%d tris=%d\n",
        scale, GRID_W, GRID_H, steps, mesh.n_dist, mesh.n_bend, mesh.n_tris
    );
    printf(
        "result sphere_hits=%lld aero_imp_e4=%lld ke_e6=%lld pe_e6=%lld vtx_fnv64=%08x%08x\n",
        (long long)st.hits,
        (long long)aero_e4,
        (long long)ke_e6,
        (long long)pe_e6,
        h.hi,
        h.lo
    );
    return 0;
}
