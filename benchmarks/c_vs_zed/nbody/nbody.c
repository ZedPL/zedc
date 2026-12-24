/*
 * Symplectic Velocity-Verlet Gravitational N-Body Benchmark (C99 Reference)
 *
 * Implements BOTH:
 *   1. Direct 3D O(N^2) pairwise gravitational Velocity-Verlet integrator.
 *   2. 2D Orbital-Plane Barnes-Hut Quadtree (theta = 0.5) Velocity-Verlet integrator.
 *
 * Deterministic orbital initial conditions (rational unit-circle parameterization),
 * Plummer softening (eps^2 = 0.04), exact total energy conservation check, and
 * deterministic energy + position checksums.
 *
 * Build: gcc -O3 -march=native -Wall -Wextra -std=c99 nbody.c -lm -o nbody_c
 * Run:   ./nbody_c [scale]   (scale=1 default; scale=8 gives ~8x workload)
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define GRAV_G 1.0
#define SOFT2 0.04
#define DT 0.005
#define BH_THETA2 0.25
#define BH_MAX_DEPTH 16

typedef struct {
    double *x, *y, *z;
    double *vx, *vy, *vz;
    double *ax, *ay, *az;
    double *m;
    int n;
} Bodies;

typedef struct {
    double *bx, *by, *half;
    double *mass, *cx, *cy;
    int *body;
    int *c0, *c1, *c2, *c3;
    int len;
    int cap;
} QuadTree;

static Bodies alloc_bodies(int n) {
    Bodies b;
    b.n = n;
    b.x = (double *)calloc((size_t)n, sizeof(double));
    b.y = (double *)calloc((size_t)n, sizeof(double));
    b.z = (double *)calloc((size_t)n, sizeof(double));
    b.vx = (double *)calloc((size_t)n, sizeof(double));
    b.vy = (double *)calloc((size_t)n, sizeof(double));
    b.vz = (double *)calloc((size_t)n, sizeof(double));
    b.ax = (double *)calloc((size_t)n, sizeof(double));
    b.ay = (double *)calloc((size_t)n, sizeof(double));
    b.az = (double *)calloc((size_t)n, sizeof(double));
    b.m = (double *)calloc((size_t)n, sizeof(double));
    return b;
}

static void free_bodies(Bodies *b) {
    free(b->x); free(b->y); free(b->z);
    free(b->vx); free(b->vy); free(b->vz);
    free(b->ax); free(b->ay); free(b->az);
    free(b->m);
}

static void init_orbital_system(Bodies *b, int is_3d) {
    b->x[0] = 0.0; b->y[0] = 0.0; b->z[0] = 0.0;
    b->vx[0] = 0.0; b->vy[0] = 0.0; b->vz[0] = 0.0;
    b->m[0] = 20.0;

    int64_t rng = 13371337LL;
    for (int i = 1; i < b->n; i++) {
        rng = (rng * 1103515245LL + 12345LL) % 2147483648LL;
        double u = (double)(rng % 10000LL) / 10000.0;
        double t = -3.0 + 6.0 * u;
        double denom = 1.0 + t * t;
        double cs = (1.0 - t * t) / denom;
        double sn = (2.0 * t) / denom;
        double r = 1.6 + 0.065 * (double)i;
        double v_circ = sqrt(GRAV_G * 20.0 / r);
        double ecc = 0.96 + 0.08 * (double)(i % 5) * 0.25;

        b->x[i] = r * cs;
        b->y[i] = r * sn;
        b->z[i] = is_3d ? (0.04 * (double)((i % 7) - 3)) : 0.0;
        b->vx[i] = -v_circ * ecc * sn;
        b->vy[i] = v_circ * ecc * cs;
        b->vz[i] = is_3d ? (0.02 * (double)((i % 5) - 2)) : 0.0;
        b->m[i] = 0.02 + 0.01 * (double)(i % 6);
    }
}

static void compute_accel_direct(Bodies *b) {
    int n = b->n;
    for (int i = 0; i < n; i++) {
        double xi = b->x[i], yi = b->y[i], zi = b->z[i];
        double fx = 0.0, fy = 0.0, fz = 0.0;
        for (int j = 0; j < n; j++) {
            if (j == i) continue;
            double dx = b->x[j] - xi;
            double dy = b->y[j] - yi;
            double dz = b->z[j] - zi;
            double d2 = dx * dx + dy * dy + dz * dz + SOFT2;
            double inv_d = 1.0 / sqrt(d2);
            double inv_d3 = inv_d * inv_d * inv_d;
            double s = GRAV_G * b->m[j] * inv_d3;
            fx += dx * s;
            fy += dy * s;
            fz += dz * s;
        }
        b->ax[i] = fx;
        b->ay[i] = fy;
        b->az[i] = fz;
    }
}

static double total_energy(const Bodies *b, int is_3d) {
    double ke = 0.0;
    double pe = 0.0;
    int n = b->n;
    for (int i = 0; i < n; i++) {
        double v2 = b->vx[i] * b->vx[i] + b->vy[i] * b->vy[i]
                    + (is_3d ? b->vz[i] * b->vz[i] : 0.0);
        ke += 0.5 * b->m[i] * v2;
        for (int j = i + 1; j < n; j++) {
            double dx = b->x[j] - b->x[i];
            double dy = b->y[j] - b->y[i];
            double dz = is_3d ? (b->z[j] - b->z[i]) : 0.0;
            double dist = sqrt(dx * dx + dy * dy + dz * dz + SOFT2);
            pe -= GRAV_G * b->m[i] * b->m[j] / dist;
        }
    }
    return ke + pe;
}

static int64_t quant_i64(double v, double scale) {
    return (int64_t)floor(v * scale + 0.5);
}

static int64_t position_checksum(const Bodies *b, int is_3d) {
    int64_t h = 0;
    for (int i = 0; i < b->n; i++) {
        double sum = b->x[i] + b->y[i] + (is_3d ? b->z[i] : 0.0);
        int64_t q = quant_i64(sum, 10000.0);
        int64_t term = ((q % 2147483647LL) + 2147483647LL) % 2147483647LL;
        h = (h * 131LL + term) % 2147483647LL;
    }
    return h;
}

static void run_direct(int scale, int n, int steps) {
    Bodies b = alloc_bodies(n);
    init_orbital_system(&b, 1);
    double e0 = total_energy(&b, 1);
    compute_accel_direct(&b);

    double half_dt = 0.5 * DT;
    for (int st = 0; st < steps; st++) {
        for (int i = 0; i < n; i++) {
            b.vx[i] += half_dt * b.ax[i];
            b.vy[i] += half_dt * b.ay[i];
            b.vz[i] += half_dt * b.az[i];
            b.x[i] += DT * b.vx[i];
            b.y[i] += DT * b.vy[i];
            b.z[i] += DT * b.vz[i];
        }
        compute_accel_direct(&b);
        for (int i = 0; i < n; i++) {
            b.vx[i] += half_dt * b.ax[i];
            b.vy[i] += half_dt * b.ay[i];
            b.vz[i] += half_dt * b.az[i];
        }
    }

    double e1 = total_energy(&b, 1);
    double drift = fabs(e1 - e0);
    int64_t chk = position_checksum(&b, 1);
    printf("nbody_direct scale=%d n=%d steps=%d e0=%lld e1=%lld drift=%lld pos_chk=%lld\n",
           scale, n, steps,
           (long long)quant_i64(e0, 100000.0),
           (long long)quant_i64(e1, 100000.0),
           (long long)quant_i64(drift, 100000.0),
           (long long)chk);
    free_bodies(&b);
}

/* --- Barnes-Hut 2D Quadtree --- */

static QuadTree qt_alloc(int cap) {
    QuadTree qt;
    qt.len = 0;
    qt.cap = cap;
    qt.bx = (double *)malloc((size_t)cap * sizeof(double));
    qt.by = (double *)malloc((size_t)cap * sizeof(double));
    qt.half = (double *)malloc((size_t)cap * sizeof(double));
    qt.mass = (double *)malloc((size_t)cap * sizeof(double));
    qt.cx = (double *)malloc((size_t)cap * sizeof(double));
    qt.cy = (double *)malloc((size_t)cap * sizeof(double));
    qt.body = (int *)malloc((size_t)cap * sizeof(int));
    qt.c0 = (int *)malloc((size_t)cap * sizeof(int));
    qt.c1 = (int *)malloc((size_t)cap * sizeof(int));
    qt.c2 = (int *)malloc((size_t)cap * sizeof(int));
    qt.c3 = (int *)malloc((size_t)cap * sizeof(int));
    return qt;
}

static void qt_free(QuadTree *qt) {
    free(qt->bx); free(qt->by); free(qt->half);
    free(qt->mass); free(qt->cx); free(qt->cy);
    free(qt->body);
    free(qt->c0); free(qt->c1); free(qt->c2); free(qt->c3);
}

static int qt_new_node(QuadTree *qt, double bx, double by, double half) {
    int id = qt->len++;
    qt->bx[id] = bx;
    qt->by[id] = by;
    qt->half[id] = half;
    qt->mass[id] = 0.0;
    qt->cx[id] = 0.0;
    qt->cy[id] = 0.0;
    qt->body[id] = -1;
    qt->c0[id] = -1;
    qt->c1[id] = -1;
    qt->c2[id] = -1;
    qt->c3[id] = -1;
    return id;
}

static int qt_quad(double bx, double by, double px, double py) {
    int qx = (px >= bx) ? 1 : 0;
    int qy = (py >= by) ? 2 : 0;
    return qx + qy;
}

static int qt_get_child(const QuadTree *qt, int node, int q) {
    if (q == 0) return qt->c0[node];
    if (q == 1) return qt->c1[node];
    if (q == 2) return qt->c2[node];
    return qt->c3[node];
}

static void qt_set_child(QuadTree *qt, int node, int q, int child) {
    if (q == 0) qt->c0[node] = child;
    else if (q == 1) qt->c1[node] = child;
    else if (q == 2) qt->c2[node] = child;
    else qt->c3[node] = child;
}

static int qt_ensure_child(QuadTree *qt, int node, int q) {
    int ch = qt_get_child(qt, node, q);
    if (ch >= 0) return ch;
    double nh = qt->half[node] * 0.5;
    double nx = qt->bx[node] + ((q == 1 || q == 3) ? nh : -nh);
    double ny = qt->by[node] + ((q == 2 || q == 3) ? nh : -nh);
    int nid = qt_new_node(qt, nx, ny, nh);
    qt_set_child(qt, node, q, nid);
    return nid;
}

static void qt_insert(QuadTree *qt, const Bodies *b, int node, int bi, int depth) {
    double px = b->x[bi], py = b->y[bi], pm = b->m[bi];
    double old_m = qt->mass[node];
    double new_m = old_m + pm;
    if (new_m > 0.0) {
        qt->cx[node] = (qt->cx[node] * old_m + px * pm) / new_m;
        qt->cy[node] = (qt->cy[node] * old_m + py * pm) / new_m;
    }
    qt->mass[node] = new_m;

    if (depth >= BH_MAX_DEPTH) {
        qt->body[node] = -2;
        return;
    }
    if (old_m == 0.0 && qt->body[node] == -1) {
        qt->body[node] = bi;
        return;
    }
    if (qt->body[node] >= 0) {
        int prev = qt->body[node];
        qt->body[node] = -2;
        int qp = qt_quad(qt->bx[node], qt->by[node], b->x[prev], b->y[prev]);
        int cp = qt_ensure_child(qt, node, qp);
        qt_insert(qt, b, cp, prev, depth + 1);
    }
    int q = qt_quad(qt->bx[node], qt->by[node], px, py);
    int ch = qt_ensure_child(qt, node, q);
    qt_insert(qt, b, ch, bi, depth + 1);
}

static void qt_force(const QuadTree *qt, int node, int bi, double px, double py,
                     double *fx, double *fy) {
    if (node < 0 || qt->mass[node] == 0.0) return;
    if (qt->body[node] == bi) return;

    double dx = qt->cx[node] - px;
    double dy = qt->cy[node] - py;
    double d2 = dx * dx + dy * dy + SOFT2;
    double size = 2.0 * qt->half[node];

    if (qt->body[node] >= 0 || (size * size < BH_THETA2 * d2)) {
        double inv_d = 1.0 / sqrt(d2);
        double s = GRAV_G * qt->mass[node] * inv_d * inv_d * inv_d;
        *fx += dx * s;
        *fy += dy * s;
        return;
    }
    qt_force(qt, qt->c0[node], bi, px, py, fx, fy);
    qt_force(qt, qt->c1[node], bi, px, py, fx, fy);
    qt_force(qt, qt->c2[node], bi, px, py, fx, fy);
    qt_force(qt, qt->c3[node], bi, px, py, fx, fy);
}

static void compute_accel_bh(Bodies *b, QuadTree *qt) {
    int n = b->n;
    double max_abs = 1.0;
    for (int i = 0; i < n; i++) {
        double ax = fabs(b->x[i]);
        double ay = fabs(b->y[i]);
        if (ax > max_abs) max_abs = ax;
        if (ay > max_abs) max_abs = ay;
    }
    qt->len = 0;
    int root = qt_new_node(qt, 0.0, 0.0, max_abs + 1.0);
    for (int i = 0; i < n; i++) {
        qt_insert(qt, b, root, i, 0);
    }
    for (int i = 0; i < n; i++) {
        double fx = 0.0, fy = 0.0;
        qt_force(qt, root, i, b->x[i], b->y[i], &fx, &fy);
        b->ax[i] = fx;
        b->ay[i] = fy;
    }
}

static void run_bh(int scale, int n, int steps) {
    Bodies b = alloc_bodies(n);
    QuadTree qt = qt_alloc(n * 32 + 64);
    init_orbital_system(&b, 0);
    double e0 = total_energy(&b, 0);
    compute_accel_bh(&b, &qt);

    double half_dt = 0.5 * DT;
    for (int st = 0; st < steps; st++) {
        for (int i = 0; i < n; i++) {
            b.vx[i] += half_dt * b.ax[i];
            b.vy[i] += half_dt * b.ay[i];
            b.x[i] += DT * b.vx[i];
            b.y[i] += DT * b.vy[i];
        }
        compute_accel_bh(&b, &qt);
        for (int i = 0; i < n; i++) {
            b.vx[i] += half_dt * b.ax[i];
            b.vy[i] += half_dt * b.ay[i];
        }
    }

    double e1 = total_energy(&b, 0);
    double drift = fabs(e1 - e0);
    int64_t chk = position_checksum(&b, 0);
    printf("nbody_bh scale=%d n=%d steps=%d e0=%lld e1=%lld drift=%lld pos_chk=%lld\n",
           scale, n, steps,
           (long long)quant_i64(e0, 100000.0),
           (long long)quant_i64(e1, 100000.0),
           (long long)quant_i64(drift, 100000.0),
           (long long)chk);
    qt_free(&qt);
    free_bodies(&b);
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        int v = atoi(argv[1]);
        if (v > 0) scale = v;
    }

    int direct_n = (scale == 8) ? 128 : (48 * scale);
    int direct_steps = (scale == 8) ? 45 : 40;
    int bh_n = (scale == 8) ? 256 : (64 * scale);
    int bh_steps = (scale == 8) ? 80 : 40;

    run_direct(scale, direct_n, direct_steps);
    run_bh(scale, bh_n, bh_steps);
    return 0;
}
