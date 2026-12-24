/*
 * 3D Software Triangle Rasterizer Benchmark (C99 Reference).
 *
 * Rasterizes a procedural subdivided icosphere (320 tris) + heightfield terrain
 * mesh (288 tris) into a 96x96 RGB8 framebuffer + f64 Z-buffer across N * 2
 * rotating camera views using deterministic polynomial sin/cos, perspective-
 * correct barycentric interpolation (1/z), Gouraud per-vertex shading, and
 * 64-bit FNV-1a digesting of the PPM P6 frames.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static const int FB_W = 96;
static const int FB_H = 96;
static const int FB_PIXELS = 9216;
static const double Z_CLEAR = 1.0e9;
static const int BG_RGB = (18 << 16) | (26 << 8) | 38;

static const double PI_VAL = 3.14159265358979323846;
static const double TWO_PI = 6.28318530717958647692;
static const double HALF_PI = 1.57079632679489661923;

static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

static inline uint64_t fnv64_byte(uint64_t h, uint32_t b) {
    return (h ^ (uint64_t)(b & 0xFFu)) * FNV64_PRIME;
}

static inline double poly_sin(double x) {
    while (x > PI_VAL) {
        x -= TWO_PI;
    }
    while (x < -PI_VAL) {
        x += TWO_PI;
    }
    if (x > HALF_PI) {
        x = PI_VAL - x;
    } else if (x < -HALF_PI) {
        x = -PI_VAL - x;
    }
    double x2 = x * x;
    double p = -0.00000002505210838544172;
    p = 0.0000027557319223985893 + x2 * p;
    p = -0.0001984126984126984 + x2 * p;
    p = 0.008333333333333333 + x2 * p;
    p = -0.16666666666666666 + x2 * p;
    return x * (1.0 + x2 * p);
}

static inline double poly_cos(double x) {
    return poly_sin(x + HALF_PI);
}

static inline double clamp_f64(double v, double lo, double hi) {
    if (v < lo) {
        return lo;
    }
    if (v > hi) {
        return hi;
    }
    return v;
}

static inline int clamp_int(int v, int lo, int hi) {
    if (v < lo) {
        return lo;
    }
    if (v > hi) {
        return hi;
    }
    return v;
}

static inline double max_f64(double a, double b) {
    return a > b ? a : b;
}

static inline double min_f64(double a, double b) {
    return a < b ? a : b;
}

static inline double terrain_h(double x, double z) {
    return -0.65 + 0.24 * poly_sin(1.4 * x) * poly_cos(1.4 * z)
        + 0.11 * poly_cos(0.85 * (x + z));
}

typedef struct {
    int num_v;
    int num_t;
    double *vx;
    double *vy;
    double *vz;
    double *nx;
    double *ny;
    double *nz;
    double *cr;
    double *cg;
    double *cb;
    int *i0;
    int *i1;
    int *i2;
} Mesh;

static void mesh_push_v(Mesh *m, double x, double y, double z,
                        double nx, double ny, double nz,
                        double r, double g, double b) {
    int k = m->num_v++;
    m->vx[k] = x;
    m->vy[k] = y;
    m->vz[k] = z;
    m->nx[k] = nx;
    m->ny[k] = ny;
    m->nz[k] = nz;
    m->cr[k] = r;
    m->cg[k] = g;
    m->cb[k] = b;
}

static void mesh_push_t(Mesh *m, int a, int b, int c) {
    int k = m->num_t++;
    m->i0[k] = a;
    m->i1[k] = b;
    m->i2[k] = c;
}

static void build_icosphere(Mesh *m) {
    double phi = (1.0 + sqrt(5.0)) * 0.5;
    double inv = 1.0 / sqrt(1.0 + phi * phi);
    double a = inv;
    double b = phi * inv;

    double bx[12] = {-a, a, -a, a, 0.0, 0.0, 0.0, 0.0, b, b, -b, -b};
    double by[12] = {b, b, -b, -b, -a, a, -a, a, 0.0, 0.0, 0.0, 0.0};
    double bz[12] = {0.0, 0.0, 0.0, 0.0, b, b, -b, -b, -a, a, -a, a};

    int faces[20][3] = {
        {0, 11, 5}, {0, 5, 1}, {0, 1, 7}, {0, 7, 10}, {0, 10, 11},
        {1, 5, 9}, {5, 11, 4}, {11, 10, 2}, {10, 7, 6}, {7, 1, 8},
        {3, 9, 4}, {3, 4, 2}, {3, 2, 6}, {3, 6, 8}, {3, 8, 9},
        {4, 9, 5}, {2, 4, 11}, {6, 2, 10}, {8, 6, 7}, {9, 8, 1}
    };

    const int sub = 4;
    const double rad = 0.85;
    const double cy = 0.45;

    for (int f = 0; f < 20; f++) {
        int ia = faces[f][0];
        int ib = faces[f][1];
        int ic = faces[f][2];
        double ax = bx[ia], ay = by[ia], az = bz[ia];
        double px = bx[ib], py = by[ib], pz = bz[ib];
        double qx = bx[ic], qy = by[ic], qz = bz[ic];

        int grid[5][5];
        for (int u = 0; u <= sub; u++) {
            for (int v = 0; v <= sub - u; v++) {
                double w = (double)(sub - u - v);
                double fu = (double)u;
                double fv = (double)v;
                double dx = w * ax + fu * px + fv * qx;
                double dy = w * ay + fu * py + fv * qy;
                double dz = w * az + fu * pz + fv * qz;
                double inv_len = 1.0 / sqrt(dx * dx + dy * dy + dz * dz);
                dx *= inv_len;
                dy *= inv_len;
                dz *= inv_len;
                double r = clamp_f64(0.78 + 0.18 * dx, 0.1, 0.95);
                double g = clamp_f64(0.42 + 0.28 * dy, 0.1, 0.95);
                double bl = clamp_f64(0.30 + 0.32 * dz, 0.1, 0.95);
                grid[u][v] = m->num_v;
                mesh_push_v(m, rad * dx, cy + rad * dy, rad * dz, dx, dy, dz, r, g, bl);
            }
        }
        for (int u = 0; u < sub; u++) {
            for (int v = 0; v < sub - u; v++) {
                mesh_push_t(m, grid[u][v], grid[u + 1][v], grid[u][v + 1]);
                if (u + v + 2 <= sub) {
                    mesh_push_t(m, grid[u + 1][v], grid[u + 1][v + 1], grid[u][v + 1]);
                }
            }
        }
    }
}

static void build_terrain(Mesh *m) {
    const int g = 12;
    const int stride = g + 1;
    const int base = m->num_v;
    const double eps = 0.01;

    for (int gz = 0; gz <= g; gz++) {
        double z = -2.1 + 4.2 * ((double)gz / (double)g);
        for (int gx = 0; gx <= g; gx++) {
            double x = -2.1 + 4.2 * ((double)gx / (double)g);
            double y = terrain_h(x, z);
            double dhdx = (terrain_h(x + eps, z) - terrain_h(x - eps, z)) / (2.0 * eps);
            double dhdz = (terrain_h(x, z + eps) - terrain_h(x, z - eps)) / (2.0 * eps);
            double nx = -dhdx;
            double ny = 1.0;
            double nz = -dhdz;
            double inv_n = 1.0 / sqrt(nx * nx + ny * ny + nz * nz);
            nx *= inv_n;
            ny *= inv_n;
            nz *= inv_n;
            double t = clamp_f64((y + 0.95) / 0.7, 0.0, 1.0);
            double r = 0.18 + (0.76 - 0.18) * t;
            double gr = 0.42 + (0.68 - 0.42) * t;
            double bl = 0.48 + (0.44 - 0.48) * t;
            mesh_push_v(m, x, y, z, nx, ny, nz, r, gr, bl);
        }
    }

    for (int gz = 0; gz < g; gz++) {
        for (int gx = 0; gx < g; gx++) {
            int v00 = base + gz * stride + gx;
            int v10 = v00 + 1;
            int v01 = v00 + stride;
            int v11 = v01 + 1;
            mesh_push_t(m, v00, v01, v10);
            mesh_push_t(m, v10, v01, v11);
        }
    }
}

static Mesh build_scene(void) {
    int max_v = 20 * 15 + 13 * 13;
    int max_t = 320 + 288;
    Mesh m;
    m.num_v = 0;
    m.num_t = 0;
    m.vx = (double *)malloc((size_t)max_v * sizeof(double));
    m.vy = (double *)malloc((size_t)max_v * sizeof(double));
    m.vz = (double *)malloc((size_t)max_v * sizeof(double));
    m.nx = (double *)malloc((size_t)max_v * sizeof(double));
    m.ny = (double *)malloc((size_t)max_v * sizeof(double));
    m.nz = (double *)malloc((size_t)max_v * sizeof(double));
    m.cr = (double *)malloc((size_t)max_v * sizeof(double));
    m.cg = (double *)malloc((size_t)max_v * sizeof(double));
    m.cb = (double *)malloc((size_t)max_v * sizeof(double));
    m.i0 = (int *)malloc((size_t)max_t * sizeof(int));
    m.i1 = (int *)malloc((size_t)max_t * sizeof(int));
    m.i2 = (int *)malloc((size_t)max_t * sizeof(int));
    build_icosphere(&m);
    build_terrain(&m);
    return m;
}

static void free_mesh(Mesh *m) {
    free(m->vx);
    free(m->vy);
    free(m->vz);
    free(m->nx);
    free(m->ny);
    free(m->nz);
    free(m->cr);
    free(m->cg);
    free(m->cb);
    free(m->i0);
    free(m->i1);
    free(m->i2);
}

static inline double edge_fn(double ax, double ay, double bx, double by, double px, double py) {
    return (bx - ax) * (py - ay) - (by - ay) * (px - ax);
}

static inline int quant_u8(double v) {
    return clamp_int((int)floor(v * 255.0 + 0.5), 0, 255);
}

typedef struct {
    double cx, cy, cz;
    double rx, ry, rz;
    double ux, uy, uz;
    double fx, fy, fz;
} Camera;

static Camera make_camera(int view, int total_views) {
    double yaw = 0.35 + (double)view * (TWO_PI / (double)total_views);
    double pitch = 0.28 + 0.14 * poly_sin(yaw * 2.0);
    double cam_r = 4.2;
    double cp = poly_cos(pitch);
    double sp = poly_sin(pitch);
    double sy = poly_sin(yaw);
    double cy = poly_cos(yaw);

    Camera cam;
    cam.cx = cam_r * cp * sy;
    cam.cy = 0.4 + cam_r * sp;
    cam.cz = cam_r * cp * cy;

    double fx = -cam.cx;
    double fy = -cam.cy;
    double fz = -cam.cz;
    double inv_f = 1.0 / sqrt(fx * fx + fy * fy + fz * fz);
    cam.fx = fx * inv_f;
    cam.fy = fy * inv_f;
    cam.fz = fz * inv_f;

    double rx = -cam.fz;
    double ry = 0.0;
    double rz = cam.fx;
    double inv_r = 1.0 / sqrt(rx * rx + rz * rz);
    cam.rx = rx * inv_r;
    cam.ry = ry;
    cam.rz = rz * inv_r;

    cam.ux = cam.ry * cam.fz - cam.rz * cam.fy;
    cam.uy = cam.rz * cam.fx - cam.rx * cam.fz;
    cam.uz = cam.rx * cam.fy - cam.ry * cam.fx;
    return cam;
}

static uint64_t hash_ppm_frame(uint64_t h, const int *fb) {
    static const uint32_t hdr[13] = {80, 54, 10, 57, 54, 32, 57, 54, 10, 50, 53, 53, 10};
    for (int i = 0; i < 13; i++) {
        h = fnv64_byte(h, hdr[i]);
    }
    for (int i = 0; i < FB_PIXELS; i++) {
        int px = fb[i];
        h = fnv64_byte(h, (uint32_t)((px >> 16) & 255));
        h = fnv64_byte(h, (uint32_t)((px >> 8) & 255));
        h = fnv64_byte(h, (uint32_t)(px & 255));
    }
    return h;
}

static void shade_vertex(const Mesh *m, int vi, double *or_out, double *og_out, double *ob_out) {
    double nx = m->nx[vi];
    double ny = m->ny[vi];
    double nz = m->nz[vi];
    double d0 = max_f64(0.0, nx * 0.5345224838248488 + ny * 0.7126966450997984
                             + nz * 0.445435403187374);
    double d1 = max_f64(0.0, nx * -0.7221912945759384 + ny * 0.3095105548182593
                             + nz * -0.6190211096365186);
    *or_out = clamp_f64(m->cr[vi] * (0.14 + 0.82 * d0 + 0.16 * d1), 0.0, 1.0);
    *og_out = clamp_f64(m->cg[vi] * (0.14 + 0.78 * d0 + 0.22 * d1), 0.0, 1.0);
    *ob_out = clamp_f64(m->cb[vi] * (0.16 + 0.70 * d0 + 0.32 * d1), 0.0, 1.0);
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        char c = s[i];
        if (c < '0' || c > '9') {
            return def_val;
        }
        acc = acc * 10 + (int64_t)(c - '0');
        if (acc > 1000000) {
            return def_val;
        }
    }
    return acc > 0 ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int views = scale * 2;
    Mesh m = build_scene();

    int *fb = (int *)malloc((size_t)FB_PIXELS * sizeof(int));
    double *zbuf = (double *)malloc((size_t)FB_PIXELS * sizeof(double));
    int64_t pixels_shaded = 0;
    int64_t depth_pass = 0;
    uint64_t ppm_hash = FNV64_OFFSET;
    const double fov = 1.65;

    for (int v = 0; v < views; v++) {
        for (int i = 0; i < FB_PIXELS; i++) {
            fb[i] = BG_RGB;
            zbuf[i] = Z_CLEAR;
        }
        Camera cam = make_camera(v, views);

        for (int t = 0; t < m.num_t; t++) {
            int k0 = m.i0[t];
            int k1 = m.i1[t];
            int k2 = m.i2[t];

            double d0x = m.vx[k0] - cam.cx, d0y = m.vy[k0] - cam.cy, d0z = m.vz[k0] - cam.cz;
            double d1x = m.vx[k1] - cam.cx, d1y = m.vy[k1] - cam.cy, d1z = m.vz[k1] - cam.cz;
            double d2x = m.vx[k2] - cam.cx, d2y = m.vy[k2] - cam.cy, d2z = m.vz[k2] - cam.cz;

            double z0 = d0x * cam.fx + d0y * cam.fy + d0z * cam.fz;
            double z1 = d1x * cam.fx + d1y * cam.fy + d1z * cam.fz;
            double z2 = d2x * cam.fx + d2y * cam.fy + d2z * cam.fz;
            if (z0 <= 0.2 || z1 <= 0.2 || z2 <= 0.2 || z0 >= 20.0 || z1 >= 20.0 || z2 >= 20.0) {
                continue;
            }

            double x0 = d0x * cam.rx + d0y * cam.ry + d0z * cam.rz;
            double y0 = d0x * cam.ux + d0y * cam.uy + d0z * cam.uz;
            double x1 = d1x * cam.rx + d1y * cam.ry + d1z * cam.rz;
            double y1 = d1x * cam.ux + d1y * cam.uy + d1z * cam.uz;
            double x2 = d2x * cam.rx + d2y * cam.ry + d2z * cam.rz;
            double y2 = d2x * cam.ux + d2y * cam.uy + d2z * cam.uz;

            double iz0 = 1.0 / z0, iz1 = 1.0 / z1, iz2 = 1.0 / z2;
            double sx0 = (0.5 + 0.5 * (x0 * fov * iz0)) * (double)FB_W;
            double sy0 = (0.5 - 0.5 * (y0 * fov * iz0)) * (double)FB_H;
            double sx1 = (0.5 + 0.5 * (x1 * fov * iz1)) * (double)FB_W;
            double sy1 = (0.5 - 0.5 * (y1 * fov * iz1)) * (double)FB_H;
            double sx2 = (0.5 + 0.5 * (x2 * fov * iz2)) * (double)FB_W;
            double sy2 = (0.5 - 0.5 * (y2 * fov * iz2)) * (double)FB_H;

            double area = edge_fn(sx0, sy0, sx2, sy2, sx1, sy1);
            if (area <= 1.0e-9) {
                continue;
            }
            double inv_area = 1.0 / area;

            double r0, g0, b0, r1, g1, b1, r2, g2, b2;
            shade_vertex(&m, k0, &r0, &g0, &b0);
            shade_vertex(&m, k1, &r1, &g1, &b1);
            shade_vertex(&m, k2, &r2, &g2, &b2);

            double r0w = r0 * iz0, g0w = g0 * iz0, b0w = b0 * iz0;
            double r1w = r1 * iz1, g1w = g1 * iz1, b1w = b1 * iz1;
            double r2w = r2 * iz2, g2w = g2 * iz2, b2w = b2 * iz2;

            int min_x = clamp_int((int)floor(min_f64(sx0, min_f64(sx1, sx2))), 0, FB_W - 1);
            int max_x = clamp_int((int)floor(max_f64(sx0, max_f64(sx1, sx2))), 0, FB_W - 1);
            int min_y = clamp_int((int)floor(min_f64(sy0, min_f64(sy1, sy2))), 0, FB_H - 1);
            int max_y = clamp_int((int)floor(max_f64(sy0, max_f64(sy1, sy2))), 0, FB_H - 1);

            for (int py = min_y; py <= max_y; py++) {
                double pyf = (double)py + 0.5;
                int row_off = py * FB_W;
                for (int px = min_x; px <= max_x; px++) {
                    double pxf = (double)px + 0.5;
                    double w0 = edge_fn(sx2, sy2, sx1, sy1, pxf, pyf);
                    double w1 = edge_fn(sx0, sy0, sx2, sy2, pxf, pyf);
                    double w2 = edge_fn(sx1, sy1, sx0, sy0, pxf, pyf);
                    if (w0 >= 0.0 && w1 >= 0.0 && w2 >= 0.0) {
                        pixels_shaded++;
                        double l0 = w0 * inv_area;
                        double l1 = w1 * inv_area;
                        double l2 = w2 * inv_area;
                        double iz = l0 * iz0 + l1 * iz1 + l2 * iz2;
                        double z = 1.0 / iz;
                        int idx = row_off + px;
                        if (z < zbuf[idx]) {
                            depth_pass++;
                            zbuf[idx] = z;
                            int cr = quant_u8((l0 * r0w + l1 * r1w + l2 * r2w) * z);
                            int cg = quant_u8((l0 * g0w + l1 * g1w + l2 * g2w) * z);
                            int cb = quant_u8((l0 * b0w + l1 * b1w + l2 * b2w) * z);
                            fb[idx] = (cr << 16) | (cg << 8) | cb;
                        }
                    }
                }
            }
        }
        ppm_hash = hash_ppm_frame(ppm_hash, fb);
    }

    free(fb);
    free(zbuf);
    printf("soft_raster scale=%d width=%d height=%d views=%d tris=%d\n",
           scale, FB_W, FB_H, views, m.num_t);
    printf("result pixels_shaded=%lld depth_pass=%lld ppm_fnv64=%016llx\n",
           (long long)pixels_shaded,
           (long long)depth_pass,
           (unsigned long long)ppm_hash);
    free_mesh(&m);
    return 0;
}
