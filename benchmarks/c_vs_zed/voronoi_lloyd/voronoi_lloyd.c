/*
 * Centroidal Voronoi Tessellation & Lloyd Relaxation Benchmark (C99 Reference).
 *
 * Computes exact bounded Voronoi cells for 64 deterministic sites on [0, 1]^2 via
 * half-plane Sutherland-Hodgman convex polygon clipping, exact shoelace triangle-fan
 * area and centroid computation, and exact CVT quantization energy convergence over
 * N * 12 Lloyd iterations (1x: 12 iterations, 8x: 96 iterations — exact O(N) scaling).
 * Strict IEEE-754 arithmetic (-ffp-contract=off), zero libm calls, and 64-bit FNV-1a
 * verification over every iteration and final site configuration.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define NUM_SITES 64
#define BASE_ITERS 12
#define POLY_CAP 128
#define MAX_SCALE 1000000

static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

static inline uint64_t fnv64_byte(uint64_t h, uint32_t b) {
    return (h ^ (uint64_t)(b & 0xFFu)) * FNV64_PRIME;
}

static inline uint64_t fnv64_u32(uint64_t h, uint32_t u) {
    h = fnv64_byte(h, u & 0xFFu);
    h = fnv64_byte(h, (u >> 8) & 0xFFu);
    h = fnv64_byte(h, (u >> 16) & 0xFFu);
    h = fnv64_byte(h, (u >> 24) & 0xFFu);
    return h;
}

static inline uint64_t fnv64_i64(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    h = fnv64_u32(h, (uint32_t)(u & 0xFFFFFFFFULL));
    h = fnv64_u32(h, (uint32_t)((u >> 32) & 0xFFFFFFFFULL));
    return h;
}

static inline int64_t round_i64(double x) {
    double adj = (x >= 0.0) ? (x + 0.5) : (x - 0.5);
    return (int64_t)adj;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !*s) {
        return def_val;
    }
    int64_t acc = 0;
    for (const char *p = s; *p; p++) {
        if (*p < '0' || *p > '9') {
            return def_val;
        }
        acc = acc * 10 + (*p - '0');
        if (acc > MAX_SCALE) {
            return def_val;
        }
    }
    return (acc > 0) ? (int)acc : def_val;
}

static int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) % 2147483647LL;
}

static void init_sites(double *sx, double *sy) {
    int64_t seed = 123456789LL;
    for (int i = 0; i < NUM_SITES; i++) {
        int gx = i % 8;
        int gy = i / 8;
        int64_t s1 = lcg_next(seed);
        int64_t s2 = lcg_next(s1);
        seed = s2;
        double u = (double)s1 / 2147483647.0;
        double v = (double)s2 / 2147483647.0;
        double rx = ((double)gx + 0.15 + 0.70 * u) / 8.0;
        double ry = ((double)gy + 0.15 + 0.70 * v) / 8.0;
        sx[i] = 0.05 + 0.90 * (0.35 * rx + 0.65 * rx * rx);
        sy[i] = 0.05 + 0.90 * (0.35 * ry + 0.65 * ry * ry);
    }
}

static int clip_halfplane(
    const double *px,
    const double *py,
    int n,
    double mx,
    double my,
    double nx,
    double ny,
    double *qx,
    double *qy
) {
    int out_n = 0;
    for (int k = 0; k < n; k++) {
        int k_next = (k + 1 == n) ? 0 : (k + 1);
        double ax = px[k];
        double ay = py[k];
        double bx = px[k_next];
        double by = py[k_next];
        double da = (mx - ax) * nx + (my - ay) * ny;
        double db = (mx - bx) * nx + (my - by) * ny;
        int in_a = (da >= 0.0);
        int in_b = (db >= 0.0);
        if (in_a) {
            qx[out_n] = ax;
            qy[out_n] = ay;
            out_n++;
            if (!in_b) {
                double t = da / (da - db);
                qx[out_n] = ax + t * (bx - ax);
                qy[out_n] = ay + t * (by - ay);
                out_n++;
            }
        } else if (in_b) {
            double t = da / (da - db);
            qx[out_n] = ax + t * (bx - ax);
            qy[out_n] = ay + t * (by - ay);
            out_n++;
        }
    }
    return out_n;
}

typedef struct {
    double area;
    double cx;
    double cy;
    double energy;
    int n_verts;
} CellMetrics;

static CellMetrics compute_cell(
    int site_idx,
    const double *sx,
    const double *sy,
    double *px,
    double *py,
    double *qx,
    double *qy
) {
    double xi = sx[site_idx];
    double yi = sy[site_idx];
    px[0] = 0.0;
    py[0] = 0.0;
    px[1] = 1.0;
    py[1] = 0.0;
    px[2] = 1.0;
    py[2] = 1.0;
    px[3] = 0.0;
    py[3] = 1.0;
    int n = 4;
    double *cur_x = px;
    double *cur_y = py;
    double *nxt_x = qx;
    double *nxt_y = qy;

    for (int j = 0; j < NUM_SITES; j++) {
        if (j != site_idx && n >= 3) {
            double xj = sx[j];
            double yj = sy[j];
            double mx = 0.5 * (xi + xj);
            double my = 0.5 * (yi + yj);
            double nx = xj - xi;
            double ny = yj - yi;
            int out_n = clip_halfplane(cur_x, cur_y, n, mx, my, nx, ny, nxt_x, nxt_y);
            double *tx = cur_x;
            double *ty = cur_y;
            cur_x = nxt_x;
            cur_y = nxt_y;
            nxt_x = tx;
            nxt_y = ty;
            n = out_n;
        }
    }

    double sum_a2 = 0.0;
    double sum_cx = 0.0;
    double sum_cy = 0.0;
    double sum_e12 = 0.0;
    for (int k = 0; k < n; k++) {
        int k_next = (k + 1 == n) ? 0 : (k + 1);
        double ux = cur_x[k] - xi;
        double uy = cur_y[k] - yi;
        double vx = cur_x[k_next] - xi;
        double vy = cur_y[k_next] - yi;
        double a2 = ux * vy - uy * vx;
        double u2 = ux * ux + uy * uy;
        double uv = ux * vx + uy * vy;
        double v2 = vx * vx + vy * vy;
        sum_a2 = sum_a2 + a2;
        sum_cx = sum_cx + a2 * (ux + vx);
        sum_cy = sum_cy + a2 * (uy + vy);
        sum_e12 = sum_e12 + a2 * (u2 + uv + v2);
    }

    CellMetrics cm;
    cm.area = 0.5 * sum_a2;
    if (sum_a2 > 0.0) {
        double inv = 1.0 / (3.0 * sum_a2);
        cm.cx = xi + sum_cx * inv;
        cm.cy = yi + sum_cy * inv;
    } else {
        cm.cx = xi;
        cm.cy = yi;
    }
    cm.energy = sum_e12 / 12.0;
    cm.n_verts = n;
    return cm;
}

typedef struct {
    int64_t total_verts;
    double init_energy;
    double final_energy;
    double final_area;
    double final_max_disp2;
    uint64_t fnv64;
} BenchResult;

static BenchResult run_lloyd(int iters) {
    double sx_buf[NUM_SITES];
    double sy_buf[NUM_SITES];
    double nx_buf[NUM_SITES];
    double ny_buf[NUM_SITES];
    double px_buf[POLY_CAP];
    double py_buf[POLY_CAP];
    double qx_buf[POLY_CAP];
    double qy_buf[POLY_CAP];

    init_sites(sx_buf, sy_buf);

    double *sx = sx_buf;
    double *sy = sy_buf;
    double *nx = nx_buf;
    double *ny = ny_buf;

    int64_t total_verts = 0;
    double init_energy = 0.0;
    double final_energy = 0.0;
    double final_area = 0.0;
    double final_max_disp2 = 0.0;
    uint64_t hash = FNV64_OFFSET;

    for (int it = 0; it < iters; it++) {
        double iter_energy = 0.0;
        double iter_area = 0.0;
        double iter_max_disp2 = 0.0;
        int64_t iter_verts = 0;

        for (int i = 0; i < NUM_SITES; i++) {
            CellMetrics cm = compute_cell(i, sx, sy, px_buf, py_buf, qx_buf, qy_buf);
            double dx = cm.cx - sx[i];
            double dy = cm.cy - sy[i];
            double d2 = dx * dx + dy * dy;
            nx[i] = cm.cx;
            ny[i] = cm.cy;
            iter_energy = iter_energy + cm.energy;
            iter_area = iter_area + cm.area;
            iter_verts = iter_verts + (int64_t)cm.n_verts;
            if (d2 > iter_max_disp2) {
                iter_max_disp2 = d2;
            }
        }

        if (it == 0) {
            init_energy = iter_energy;
        }
        final_energy = iter_energy;
        final_area = iter_area;
        final_max_disp2 = iter_max_disp2;
        total_verts = total_verts + iter_verts;

        hash = fnv64_i64(hash, iter_verts);
        hash = fnv64_i64(hash, round_i64(iter_energy * 1.0e9));

        double *tx = sx;
        double *ty = sy;
        sx = nx;
        sy = ny;
        nx = tx;
        ny = ty;
    }

    for (int i = 0; i < NUM_SITES; i++) {
        hash = fnv64_i64(hash, round_i64(sx[i] * 1.0e9));
        hash = fnv64_i64(hash, round_i64(sy[i] * 1.0e9));
    }

    BenchResult res;
    res.total_verts = total_verts;
    res.init_energy = init_energy;
    res.final_energy = final_energy;
    res.final_area = final_area;
    res.final_max_disp2 = final_max_disp2;
    res.fnv64 = hash;
    return res;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int iters = BASE_ITERS * scale;

    BenchResult r = run_lloyd(iters);
    int64_t e0_e9 = round_i64(r.init_energy * 1.0e9);
    int64_t ef_e9 = round_i64(r.final_energy * 1.0e9);
    int64_t area_e6 = round_i64(r.final_area * 1.0e6);
    int64_t disp2_e9 = round_i64(r.final_max_disp2 * 1.0e9);

    printf("voronoi_lloyd scale=%d sites=%d iters=%d\n", scale, NUM_SITES, iters);
    printf("result verts=%lld e0_e9=%lld ef_e9=%lld area_e6=%lld disp2_e9=%lld fnv64=%016llx\n",
           (long long)r.total_verts,
           (long long)e0_e9,
           (long long)ef_e9,
           (long long)area_e6,
           (long long)disp2_e9,
           (unsigned long long)r.fnv64);
    return 0;
}
