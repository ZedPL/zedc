/*
 * 3D XPBD Cloth Particle-Mesh & Analytical Collision Solver (C99).
 *
 * Bit-identical C99 reference implementation of cloth_xpbd_collision.zed:
 * 24x24 cloth mesh (576 particles), 2,162 structural+shear distance constraints,
 * 1,056 2-hop bending constraints with XPBD Lagrange multipliers, analytical
 * sphere + tilted capsule + floor collisions with tangential friction,
 * flat-array spatial hash broadphase (1,024 buckets, 27-neighbor stencil) for
 * particle-particle self-collision, and split-32 64-bit FNV-1a vertex checksum.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    GRID_N = 24,
    NUM_P = 576,
    HASH_SIZE = 1024,
    HASH_MASK = 1023,
    SUBSTEPS = 4,
    MAX_DIST_C = 2500,
    MAX_BEND_C = 1200
};

static const double DT_SUB = 0.00390625;
static const double INV_DT_SUB = 256.0;
static const double GRAV_Y = -9.81;
static const double SELF_THICK = 0.085;
static const double SELF_THICK2 = 0.007225;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

typedef struct {
    double inv_m[NUM_P];
    int num_d;
    int d_a[MAX_DIST_C];
    int d_b[MAX_DIST_C];
    double d_rest[MAX_DIST_C];
    double d_alpha[MAX_DIST_C];
    int num_b;
    int b_a[MAX_BEND_C];
    int b_b[MAX_BEND_C];
    double b_rest[MAX_BEND_C];
    double b_alpha[MAX_BEND_C];
} ClothMesh;

typedef struct {
    double x[NUM_P], y[NUM_P], z[NUM_P];
    double px[NUM_P], py[NUM_P], pz[NUM_P];
    double vx[NUM_P], vy[NUM_P], vz[NUM_P];
    double lam_d[MAX_DIST_C];
    double lam_b[MAX_BEND_C];
    int head[HASH_SIZE];
    int next[NUM_P];
    int64_t sphere_hits;
    int64_t capsule_hits;
    int64_t self_hits;
    int64_t bp_pairs;
} ClothState;

static int64_t round_i64(double v) {
    if (!isfinite(v)) return 0;
    double adj = (v >= 0.0) ? (v + 0.5) : (v - 0.5);
    return (int64_t)adj;
}

static int hash_cell(int64_t cx, int64_t cy, int64_t cz) {
    uint64_t ux = (uint64_t)(cx + 4096LL);
    uint64_t uy = (uint64_t)(cy + 4096LL);
    uint64_t uz = (uint64_t)(cz + 4096LL);
    uint64_t h = (ux * 73856093ULL) ^ (uy * 19349663ULL) ^ (uz * 83492791ULL);
    return (int)(h & (uint64_t)HASH_MASK);
}

static Hash64 fnv64_byte(Hash64 h, uint32_t b) {
    uint64_t xlo = (uint64_t)(h.lo ^ (b & 255U));
    uint64_t plo = xlo * 435ULL;
    uint64_t nhi = ((uint64_t)h.hi * 435ULL + (xlo & 16777215ULL) * 256ULL + (plo >> 32)) & 0xFFFFFFFFULL;
    Hash64 out;
    out.hi = (uint32_t)nhi;
    out.lo = (uint32_t)(plo & 0xFFFFFFFFULL);
    return out;
}

static Hash64 fnv64_i64(Hash64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h = fnv64_byte(h, (uint32_t)((uv >> (k * 8)) & 255ULL));
    }
    return h;
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (const char *p = s; *p; p++) {
        if (*p < '0' || *p > '9') return def_val;
        int64_t next = acc * 10 + (*p - '0');
        if (next > 1000000) return def_val;
        acc = next;
    }
    return (acc > 0) ? acc : def_val;
}

static void push_dist(ClothMesh *m, const double *x, const double *y, const double *z,
                      int a, int b, double comp) {
    double dx = x[a] - x[b];
    double dy = y[a] - y[b];
    double dz = z[a] - z[b];
    int k = m->num_d++;
    m->d_a[k] = a;
    m->d_b[k] = b;
    m->d_rest[k] = sqrt(dx * dx + dy * dy + dz * dz);
    m->d_alpha[k] = comp * INV_DT_SUB * INV_DT_SUB;
}

static void push_bend(ClothMesh *m, const double *x, const double *y, const double *z,
                      int a, int b, double comp) {
    double dx = x[a] - x[b];
    double dy = y[a] - y[b];
    double dz = z[a] - z[b];
    int k = m->num_b++;
    m->b_a[k] = a;
    m->b_b[k] = b;
    m->b_rest[k] = sqrt(dx * dx + dy * dy + dz * dz);
    m->b_alpha[k] = comp * INV_DT_SUB * INV_DT_SUB;
}

static void init_cloth(ClothMesh *mesh, ClothState *st) {
    double ds = 0.14;
    double half = 11.5 * ds;
    mesh->num_d = 0;
    mesh->num_b = 0;
    for (int i = 0; i < NUM_P; i++) {
        int r = i / GRID_N;
        int c = i % GRID_N;
        double px = (double)c * ds - half;
        double pz = (double)r * ds - half;
        double wave = 0.05 * (((double)c - 11.5) / 11.5) * (((double)r - 11.5) / 11.5);
        double py = 1.85 + wave;
        int pinned = (r == 0 && (c == 0 || c == GRID_N - 1));
        st->x[i] = px;
        st->y[i] = py;
        st->z[i] = pz;
        st->px[i] = px;
        st->py[i] = py;
        st->pz[i] = pz;
        st->vx[i] = 0.0;
        st->vy[i] = 0.0;
        st->vz[i] = 0.0;
        mesh->inv_m[i] = pinned ? 0.0 : 1.0;
        st->next[i] = -1;
    }
    for (int r = 0; r < GRID_N; r++) {
        for (int c = 0; c < GRID_N; c++) {
            int idx = r * GRID_N + c;
            if (c + 1 < GRID_N) push_dist(mesh, st->x, st->y, st->z, idx, idx + 1, 1.0e-6);
            if (r + 1 < GRID_N) push_dist(mesh, st->x, st->y, st->z, idx, idx + GRID_N, 1.0e-6);
            if (r + 1 < GRID_N && c + 1 < GRID_N) {
                push_dist(mesh, st->x, st->y, st->z, idx, idx + GRID_N + 1, 2.5e-6);
            }
            if (r + 1 < GRID_N && c > 0) {
                push_dist(mesh, st->x, st->y, st->z, idx, idx + GRID_N - 1, 2.5e-6);
            }
        }
    }
    for (int r = 0; r < GRID_N; r++) {
        for (int c = 0; c < GRID_N; c++) {
            int idx = r * GRID_N + c;
            if (c + 2 < GRID_N) push_bend(mesh, st->x, st->y, st->z, idx, idx + 2, 2.0e-4);
            if (r + 2 < GRID_N) push_bend(mesh, st->x, st->y, st->z, idx, idx + 2 * GRID_N, 2.0e-4);
        }
    }
    for (int k = 0; k < mesh->num_d; k++) st->lam_d[k] = 0.0;
    for (int k = 0; k < mesh->num_b; k++) st->lam_b[k] = 0.0;
    for (int k = 0; k < HASH_SIZE; k++) st->head[k] = -1;
    st->sphere_hits = 0;
    st->capsule_hits = 0;
    st->self_hits = 0;
    st->bp_pairs = 0;
}

static void predict_positions(const ClothMesh *mesh, ClothState *st) {
    for (int i = 0; i < NUM_P; i++) {
        if (mesh->inv_m[i] > 0.0) {
            double nvx = st->vx[i] * 0.9995;
            double nvy = (st->vy[i] + GRAV_Y * DT_SUB) * 0.9995;
            double nvz = st->vz[i] * 0.9995;
            st->vx[i] = nvx;
            st->vy[i] = nvy;
            st->vz[i] = nvz;
            st->px[i] = st->x[i] + nvx * DT_SUB;
            st->py[i] = st->y[i] + nvy * DT_SUB;
            st->pz[i] = st->z[i] + nvz * DT_SUB;
        } else {
            st->px[i] = st->x[i];
            st->py[i] = st->y[i];
            st->pz[i] = st->z[i];
        }
    }
    for (int k = 0; k < mesh->num_d; k++) st->lam_d[k] = 0.0;
    for (int k = 0; k < mesh->num_b; k++) st->lam_b[k] = 0.0;
}

static void solve_xpbd_pass(double *px, double *py, double *pz, double *lam,
                            const double *inv_m, const int *ca, const int *cb,
                            const double *rest, const double *alpha, int n) {
    for (int k = 0; k < n; k++) {
        int ia = ca[k];
        int ib = cb[k];
        double wa = inv_m[ia];
        double wb = inv_m[ib];
        double wsum = wa + wb;
        if (wsum > 0.0) {
            double dx = px[ia] - px[ib];
            double dy = py[ia] - py[ib];
            double dz = pz[ia] - pz[ib];
            double d2 = dx * dx + dy * dy + dz * dz;
            if (d2 > 1.0e-12) {
                double dist = sqrt(d2);
                double c_err = dist - rest[k];
                double al = alpha[k];
                double lk = lam[k];
                double dlam = (-c_err - al * lk) / (wsum + al);
                lam[k] = lk + dlam;
                double scale = dlam / dist;
                double nx = dx * scale;
                double ny = dy * scale;
                double nz = dz * scale;
                px[ia] = px[ia] + nx * wa;
                px[ib] = px[ib] - nx * wb;
                py[ia] = py[ia] + ny * wa;
                py[ib] = py[ib] - ny * wb;
                pz[ia] = pz[ia] + nz * wa;
                pz[ib] = pz[ib] - nz * wb;
            }
        }
    }
}

static void collide_sphere(const ClothMesh *mesh, ClothState *st) {
    const double sx = -0.35;
    const double sy = 1.05;
    const double sz = 0.20;
    const double r_eff = 0.645;
    const double r2 = r_eff * r_eff;
    for (int i = 0; i < NUM_P; i++) {
        if (mesh->inv_m[i] > 0.0) {
            double dx = st->px[i] - sx;
            double dy = st->py[i] - sy;
            double dz = st->pz[i] - sz;
            double d2 = dx * dx + dy * dy + dz * dz;
            if (d2 < r2 && d2 > 1.0e-12) {
                double dist = sqrt(d2);
                double nx = dx / dist;
                double ny = dy / dist;
                double nz = dz / dist;
                double qx = sx + nx * r_eff;
                double qy = sy + ny * r_eff;
                double qz = sz + nz * r_eff;
                double mx = qx - st->x[i];
                double my = qy - st->y[i];
                double mz = qz - st->z[i];
                double vn = mx * nx + my * ny + mz * nz;
                st->px[i] = qx - 0.15 * (mx - vn * nx);
                st->py[i] = qy - 0.15 * (my - vn * ny);
                st->pz[i] = qz - 0.15 * (mz - vn * nz);
                st->sphere_hits++;
            }
        }
    }
}

static void collide_capsule_floor(const ClothMesh *mesh, ClothState *st) {
    const double ax = 0.25, ay = 1.15, az = -0.75;
    const double abx = 0.70, aby = 0.30, abz = 1.30;
    const double inv_ab2 = 1.0 / (abx * abx + aby * aby + abz * abz);
    const double r_eff = 0.325;
    const double r2 = r_eff * r_eff;
    for (int i = 0; i < NUM_P; i++) {
        if (mesh->inv_m[i] > 0.0) {
            double cx0 = st->px[i];
            double cy0 = st->py[i];
            double cz0 = st->pz[i];
            double t0 = ((cx0 - ax) * abx + (cy0 - ay) * aby + (cz0 - az) * abz) * inv_ab2;
            double t = (t0 < 0.0) ? 0.0 : ((t0 > 1.0) ? 1.0 : t0);
            double dx = cx0 - (ax + t * abx);
            double dy = cy0 - (ay + t * aby);
            double dz = cz0 - (az + t * abz);
            double d2 = dx * dx + dy * dy + dz * dz;
            if (d2 < r2 && d2 > 1.0e-12) {
                double dist = sqrt(d2);
                double nx = dx / dist;
                double ny = dy / dist;
                double nz = dz / dist;
                double qx = ax + t * abx + nx * r_eff;
                double qy = ay + t * aby + ny * r_eff;
                double qz = az + t * abz + nz * r_eff;
                double mx = qx - st->x[i];
                double my = qy - st->y[i];
                double mz = qz - st->z[i];
                double vn = mx * nx + my * ny + mz * nz;
                double fx = qx - 0.18 * (mx - vn * nx);
                double fy = qy - 0.18 * (my - vn * ny);
                double fz = qz - 0.18 * (mz - vn * nz);
                st->px[i] = fx;
                st->py[i] = (fy < -0.25) ? -0.25 : fy;
                st->pz[i] = fz;
                st->capsule_hits++;
            } else if (cy0 < -0.25) {
                st->px[i] = cx0 - 0.25 * (cx0 - st->x[i]);
                st->py[i] = -0.25;
                st->pz[i] = cz0 - 0.25 * (cz0 - st->z[i]);
            }
        }
    }
}

static void resolve_self_collisions(const ClothMesh *mesh, ClothState *st) {
    for (int k = 0; k < HASH_SIZE; k++) st->head[k] = -1;
    for (int i = 0; i < NUM_P; i++) {
        int64_t cx = (int64_t)floor(st->px[i] * 8.0);
        int64_t cy = (int64_t)floor(st->py[i] * 8.0);
        int64_t cz = (int64_t)floor(st->pz[i] * 8.0);
        int b = hash_cell(cx, cy, cz);
        st->next[i] = st->head[b];
        st->head[b] = i;
    }
    for (int i = 0; i < NUM_P; i++) {
        int ri = i / GRID_N;
        int ci = i % GRID_N;
        double wi = mesh->inv_m[i];
        int64_t cx = (int64_t)floor(st->px[i] * 8.0);
        int64_t cy = (int64_t)floor(st->py[i] * 8.0);
        int64_t cz = (int64_t)floor(st->pz[i] * 8.0);
        for (int k = 0; k < 27; k++) {
            int ox = (k / 9) - 1;
            int oy = ((k / 3) % 3) - 1;
            int oz = (k % 3) - 1;
            int j = st->head[hash_cell(cx + ox, cy + oy, cz + oz)];
            while (j >= 0) {
                if (j > i) {
                    int dr = (j / GRID_N) - ri;
                    int dc = (j % GRID_N) - ci;
                    if (dr < -1 || dr > 1 || dc < -1 || dc > 1) {
                        st->bp_pairs++;
                        double wj = mesh->inv_m[j];
                        double wsum = wi + wj;
                        if (wsum > 0.0) {
                            double dx = st->px[i] - st->px[j];
                            double dy = st->py[i] - st->py[j];
                            double dz = st->pz[i] - st->pz[j];
                            double d2 = dx * dx + dy * dy + dz * dz;
                            if (d2 < SELF_THICK2 && d2 > 1.0e-12) {
                                double dist = sqrt(d2);
                                double corr = 0.5 * (SELF_THICK - dist) / (dist * wsum);
                                double nx = dx * corr;
                                double ny = dy * corr;
                                double nz = dz * corr;
                                st->px[i] = st->px[i] + nx * wi;
                                st->px[j] = st->px[j] - nx * wj;
                                st->py[i] = st->py[i] + ny * wi;
                                st->py[j] = st->py[j] - ny * wj;
                                st->pz[i] = st->pz[i] + nz * wi;
                                st->pz[j] = st->pz[j] - nz * wj;
                                st->self_hits++;
                            }
                        }
                    }
                }
                j = st->next[j];
            }
        }
    }
}

static void update_velocities(const ClothMesh *mesh, ClothState *st) {
    for (int i = 0; i < NUM_P; i++) {
        double pxi = st->px[i];
        double pyi = st->py[i];
        double pzi = st->pz[i];
        if (mesh->inv_m[i] > 0.0) {
            st->vx[i] = (pxi - st->x[i]) * INV_DT_SUB * 0.9985;
            st->vy[i] = (pyi - st->y[i]) * INV_DT_SUB * 0.9985;
            st->vz[i] = (pzi - st->z[i]) * INV_DT_SUB * 0.9985;
            st->x[i] = pxi;
            st->y[i] = pyi;
            st->z[i] = pzi;
        }
    }
}

static void step_substep(const ClothMesh *mesh, ClothState *st) {
    predict_positions(mesh, st);
    solve_xpbd_pass(st->px, st->py, st->pz, st->lam_d, mesh->inv_m,
                    mesh->d_a, mesh->d_b, mesh->d_rest, mesh->d_alpha, mesh->num_d);
    solve_xpbd_pass(st->px, st->py, st->pz, st->lam_b, mesh->inv_m,
                    mesh->b_a, mesh->b_b, mesh->b_rest, mesh->b_alpha, mesh->num_b);
    collide_sphere(mesh, st);
    collide_capsule_floor(mesh, st);
    resolve_self_collisions(mesh, st);
    update_velocities(mesh, st);
}

int main(int argc, char **argv) {
    int64_t scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int64_t steps = 16 * scale;
    int64_t total_sub = steps * SUBSTEPS;
    static ClothMesh mesh;
    static ClothState st;
    init_cloth(&mesh, &st);
    for (int64_t s = 0; s < total_sub; s++) {
        step_substep(&mesh, &st);
    }
    double ke = 0.0;
    double pe = 0.0;
    Hash64 h = { 3421674724U, 2216829733U };
    for (int i = 0; i < NUM_P; i++) {
        double vx = st.vx[i], vy = st.vy[i], vz = st.vz[i];
        double xi = st.x[i], yi = st.y[i], zi = st.z[i];
        if (mesh.inv_m[i] > 0.0) {
            ke = ke + 0.5 * (vx * vx + vy * vy + vz * vz);
            pe = pe + 9.81 * (yi + 0.5);
        }
        h = fnv64_i64(h, round_i64(xi * 100000.0));
        h = fnv64_i64(h, round_i64(yi * 100000.0));
        h = fnv64_i64(h, round_i64(zi * 100000.0));
    }
    int64_t ke_e4 = round_i64(ke * 10000.0);
    int64_t pe_e4 = round_i64(pe * 10000.0);
    printf("cloth_xpbd_collision scale=%lld grid=%dx%d steps=%lld dist_c=%d bend_c=%d\n"
           "result sphere_hits=%lld capsule_hits=%lld self_hits=%lld bp_pairs=%lld"
           " ke_e4=%lld pe_e4=%lld vtx_fnv64=%08x%08x\n",
           (long long)scale, GRID_N, GRID_N, (long long)steps, mesh.num_d, mesh.num_b,
           (long long)st.sphere_hits, (long long)st.capsule_hits,
           (long long)st.self_hits, (long long)st.bp_pairs,
           (long long)ke_e4, (long long)pe_e4, h.hi, h.lo);
    return 0;
}
