/*
 * 3D Extended Position-Based Dynamics (XPBD) Cloth & Collision Physics Solver (C99 Reference)
 *
 * Simulates an N x N cloth mesh under gravity with:
 *   - Symplectic position prediction
 *   - Structural, shear, and bending XPBD distance constraints (iterative Gauss-Seidel)
 *   - 3D sphere collider projection
 *   - Velocity update with air damping
 *   - Deterministic kinetic/potential energy, constraint residual, contact count, and position checksum
 *
 * Build: gcc -std=c99 -O3 -march=native -ffp-contract=off -Wall -Wextra -Werror xpbd_cloth.c -lm -o xpbd_cloth_c
 * Run:   ./xpbd_cloth_c [scale]   (scale=1 default; scale=8 scales timesteps 8x)
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define GRID_N 24
#define SUBSTEPS 4
#define GS_ITERS 3
#define BASE_STEPS 25

#define CLOTH_SPACING 0.12
#define DT_SUB 0.00390625
#define INV_DT_SUB 256.0
#define GRAV_Y (-9.8125)
#define VEL_DAMP 0.9990234375

#define COMP_STRUCT 0.000001
#define COMP_SHEAR 0.00001
#define COMP_BEND 0.0005

#define SPHERE_X 0.05
#define SPHERE_Y 1.05
#define SPHERE_Z 0.08
#define SPHERE_R 0.73

typedef struct {
    int num_p;
    int num_c;
    double *inv_m;
    int *c_a;
    int *c_b;
    double *rest;
    double *alpha;
} ClothMesh;

typedef struct {
    double *x, *y, *z;
    double *px, *py, *pz;
    double *vx, *vy, *vz;
    double *lam;
} ClothState;

static int64_t quant_i64(double v, double sc) {
    return (int64_t)floor(v * sc + 0.5);
}

static void add_constraint(ClothMesh *mesh, const ClothState *st, int *idx,
                           int a, int b, double compliance) {
    int k = *idx;
    double dx = st->x[a] - st->x[b];
    double dy = st->y[a] - st->y[b];
    double dz = st->z[a] - st->z[b];
    mesh->c_a[k] = a;
    mesh->c_b[k] = b;
    mesh->rest[k] = sqrt(dx * dx + dy * dy + dz * dz);
    mesh->alpha[k] = compliance / (DT_SUB * DT_SUB);
    *idx = k + 1;
}

static void init_cloth(ClothMesh *mesh, ClothState *st) {
    int n = GRID_N;
    int num_p = n * n;
    int num_c = 2 * n * (n - 1) + 2 * (n - 1) * (n - 1) + 2 * n * (n - 2);

    mesh->num_p = num_p;
    mesh->num_c = num_c;
    mesh->inv_m = (double *)calloc((size_t)num_p, sizeof(double));
    mesh->c_a = (int *)calloc((size_t)num_c, sizeof(int));
    mesh->c_b = (int *)calloc((size_t)num_c, sizeof(int));
    mesh->rest = (double *)calloc((size_t)num_c, sizeof(double));
    mesh->alpha = (double *)calloc((size_t)num_c, sizeof(double));

    st->x = (double *)calloc((size_t)num_p, sizeof(double));
    st->y = (double *)calloc((size_t)num_p, sizeof(double));
    st->z = (double *)calloc((size_t)num_p, sizeof(double));
    st->px = (double *)calloc((size_t)num_p, sizeof(double));
    st->py = (double *)calloc((size_t)num_p, sizeof(double));
    st->pz = (double *)calloc((size_t)num_p, sizeof(double));
    st->vx = (double *)calloc((size_t)num_p, sizeof(double));
    st->vy = (double *)calloc((size_t)num_p, sizeof(double));
    st->vz = (double *)calloc((size_t)num_p, sizeof(double));
    st->lam = (double *)calloc((size_t)num_c, sizeof(double));

    double half_span = 0.5 * (double)(n - 1);
    for (int r = 0; r < n; r++) {
        for (int c = 0; c < n; c++) {
            int i = r * n + c;
            int rem = (r + c) % 3;
            st->x[i] = ((double)c - half_span) * CLOTH_SPACING;
            st->y[i] = 2.2 + 0.015 * (double)(rem - 1);
            st->z[i] = ((double)r - half_span) * CLOTH_SPACING;
            st->px[i] = st->x[i];
            st->py[i] = st->y[i];
            st->pz[i] = st->z[i];
            if (r == 0 && (c == 0 || c == n - 1)) {
                mesh->inv_m[i] = 0.0;
            } else {
                mesh->inv_m[i] = 1.0;
            }
        }
    }

    int k = 0;
    /* Structural horizontal & vertical */
    for (int r = 0; r < n; r++) {
        for (int c = 0; c < n - 1; c++) {
            add_constraint(mesh, st, &k, r * n + c, r * n + c + 1, COMP_STRUCT);
        }
    }
    for (int r = 0; r < n - 1; r++) {
        for (int c = 0; c < n; c++) {
            add_constraint(mesh, st, &k, r * n + c, (r + 1) * n + c, COMP_STRUCT);
        }
    }
    /* Shear diagonals */
    for (int r = 0; r < n - 1; r++) {
        for (int c = 0; c < n - 1; c++) {
            add_constraint(mesh, st, &k, r * n + c, (r + 1) * n + c + 1, COMP_SHEAR);
            add_constraint(mesh, st, &k, r * n + c + 1, (r + 1) * n + c, COMP_SHEAR);
        }
    }
    /* Bending 2-hop horizontal & vertical */
    for (int r = 0; r < n; r++) {
        for (int c = 0; c < n - 2; c++) {
            add_constraint(mesh, st, &k, r * n + c, r * n + c + 2, COMP_BEND);
        }
    }
    for (int r = 0; r < n - 2; r++) {
        for (int c = 0; c < n; c++) {
            add_constraint(mesh, st, &k, r * n + c, (r + 2) * n + c, COMP_BEND);
        }
    }
}

static void free_cloth(ClothMesh *mesh, ClothState *st) {
    free(mesh->inv_m); free(mesh->c_a); free(mesh->c_b);
    free(mesh->rest); free(mesh->alpha);
    free(st->x); free(st->y); free(st->z);
    free(st->px); free(st->py); free(st->pz);
    free(st->vx); free(st->vy); free(st->vz);
    free(st->lam);
}

static void predict_positions(const ClothMesh *mesh, ClothState *st) {
    int n = mesh->num_p;
    for (int i = 0; i < n; i++) {
        st->px[i] = st->x[i];
        st->py[i] = st->y[i];
        st->pz[i] = st->z[i];
        if (mesh->inv_m[i] > 0.0) {
            double nvy = st->vy[i] + DT_SUB * GRAV_Y;
            st->vy[i] = nvy;
            st->x[i] = st->x[i] + DT_SUB * st->vx[i];
            st->y[i] = st->y[i] + DT_SUB * nvy;
            st->z[i] = st->z[i] + DT_SUB * st->vz[i];
        }
    }
}

static void solve_constraints_iter(const ClothMesh *mesh, ClothState *st) {
    int m = mesh->num_c;
    for (int c = 0; c < m; c++) {
        int a = mesh->c_a[c];
        int b = mesh->c_b[c];
        double wa = mesh->inv_m[a];
        double wb = mesh->inv_m[b];
        double w_sum = wa + wb;
        if (w_sum > 0.0) {
            double dx = st->x[a] - st->x[b];
            double dy = st->y[a] - st->y[b];
            double dz = st->z[a] - st->z[b];
            double d2 = dx * dx + dy * dy + dz * dz;
            if (d2 > 1e-18) {
                double dist = sqrt(d2);
                double err = dist - mesh->rest[c];
                double alpha = mesh->alpha[c];
                double lam_c = st->lam[c];
                double dlam = (0.0 - err - alpha * lam_c) / (w_sum + alpha);
                st->lam[c] = lam_c + dlam;
                double s = dlam / dist;
                if (wa > 0.0) {
                    double sa = wa * s;
                    st->x[a] = st->x[a] + dx * sa;
                    st->y[a] = st->y[a] + dy * sa;
                    st->z[a] = st->z[a] + dz * sa;
                }
                if (wb > 0.0) {
                    double sb = wb * s;
                    st->x[b] = st->x[b] - dx * sb;
                    st->y[b] = st->y[b] - dy * sb;
                    st->z[b] = st->z[b] - dz * sb;
                }
            }
        }
    }
}

static void project_sphere(const ClothMesh *mesh, ClothState *st) {
    int n = mesh->num_p;
    double r2 = SPHERE_R * SPHERE_R;
    for (int i = 0; i < n; i++) {
        if (mesh->inv_m[i] > 0.0) {
            double dx = st->x[i] - SPHERE_X;
            double dy = st->y[i] - SPHERE_Y;
            double dz = st->z[i] - SPHERE_Z;
            double d2 = dx * dx + dy * dy + dz * dz;
            if (d2 < r2 && d2 > 1e-18) {
                double sc = SPHERE_R / sqrt(d2);
                st->x[i] = SPHERE_X + dx * sc;
                st->y[i] = SPHERE_Y + dy * sc;
                st->z[i] = SPHERE_Z + dz * sc;
            }
        }
    }
}

static void update_velocities(const ClothMesh *mesh, ClothState *st) {
    int n = mesh->num_p;
    for (int i = 0; i < n; i++) {
        if (mesh->inv_m[i] > 0.0) {
            st->vx[i] = (st->x[i] - st->px[i]) * INV_DT_SUB * VEL_DAMP;
            st->vy[i] = (st->y[i] - st->py[i]) * INV_DT_SUB * VEL_DAMP;
            st->vz[i] = (st->z[i] - st->pz[i]) * INV_DT_SUB * VEL_DAMP;
        }
    }
}

static void step_substep(const ClothMesh *mesh, ClothState *st) {
    predict_positions(mesh, st);
    for (int c = 0; c < mesh->num_c; c++) {
        st->lam[c] = 0.0;
    }
    for (int it = 0; it < GS_ITERS; it++) {
        solve_constraints_iter(mesh, st);
        project_sphere(mesh, st);
    }
    update_velocities(mesh, st);
}

static int64_t position_checksum(const ClothMesh *mesh, const ClothState *st) {
    int64_t h = 0;
    for (int i = 0; i < mesh->num_p; i++) {
        double sum = st->x[i] + st->y[i] + st->z[i];
        int64_t q = quant_i64(sum, 10000.0);
        int64_t term = ((q % 2147483647LL) + 2147483647LL) % 2147483647LL;
        h = (h * 131LL + term) % 2147483647LL;
    }
    return h;
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        int v = atoi(argv[1]);
        if (v > 0) scale = v;
    }
    int steps = BASE_STEPS * scale;

    ClothMesh mesh;
    ClothState st;
    init_cloth(&mesh, &st);

    for (int step = 0; step < steps; step++) {
        for (int sub = 0; sub < SUBSTEPS; sub++) {
            step_substep(&mesh, &st);
        }
    }

    double ke = 0.0;
    double pe = 0.0;
    int contacts = 0;
    double cr = SPHERE_R + 0.005;
    double cr2 = cr * cr;
    for (int i = 0; i < mesh.num_p; i++) {
        if (mesh.inv_m[i] > 0.0) {
            double v2 = st.vx[i] * st.vx[i] + st.vy[i] * st.vy[i] + st.vz[i] * st.vz[i];
            ke += 0.5 * v2;
            pe += (0.0 - GRAV_Y) * st.y[i];
            double dx = st.x[i] - SPHERE_X;
            double dy = st.y[i] - SPHERE_Y;
            double dz = st.z[i] - SPHERE_Z;
            if (dx * dx + dy * dy + dz * dz <= cr2) {
                contacts++;
            }
        }
    }

    double err2 = 0.0;
    for (int c = 0; c < mesh.num_c; c++) {
        int a = mesh.c_a[c];
        int b = mesh.c_b[c];
        double dx = st.x[a] - st.x[b];
        double dy = st.y[a] - st.y[b];
        double dz = st.z[a] - st.z[b];
        double err = sqrt(dx * dx + dy * dy + dz * dz) - mesh.rest[c];
        err2 += err * err;
    }

    int64_t chk = position_checksum(&mesh, &st);
    printf("xpbd_cloth scale=%d grid=%dx%d steps=%d constraints=%d contacts=%d ke=%lld pe=%lld err2=%lld pos_chk=%lld\n",
           scale, GRID_N, GRID_N, steps, mesh.num_c, contacts,
           (long long)quant_i64(ke, 10000.0),
           (long long)quant_i64(pe, 10000.0),
           (long long)quant_i64(err2, 1000000.0),
           (long long)chk);

    free_cloth(&mesh, &st);
    return 0;
}
