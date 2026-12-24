/*
 * Tile-Based Software 3D Triangle Rasterizer (VROOOM stepping stone) — ISO C99 Reference.
 *
 * Perspective-correct 3D pipeline: 4x4 MVP transform, back-face culling, 8x8 tile binning
 * with tile-corner half-space rejection, half-space edge functions, interpolated Z-buffer,
 * and Gouraud/Blinn-Phong shading over a multi-mesh icosahedron + 4-cube scene.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define FB_W 128
#define FB_H 128
#define FB_PIXELS (FB_W * FB_H)
#define TILE_SZ 8
#define TILES_X (FB_W / TILE_SZ)
#define TILES_Y (FB_H / TILE_SZ)
#define NUM_TILES (TILES_X * TILES_Y)
#define TILE_CAP 256
#define MAX_VIS_TRIS 512
#define TRI_STRIDE 22

#define PI_VAL 3.14159265358979323846
#define TWO_PI 6.28318530717958647692
#define HALF_PI 1.57079632679489661923

typedef struct {
    double x;
    double y;
    double z;
} Vec3;

typedef struct {
    double m[16];
} Mat4;

typedef struct {
    double *pos;
    double *nrm;
    double *col;
    int *idx;
    int n_verts;
    int cap_verts;
    int n_tris;
    int cap_tris;
} Mesh;

typedef struct {
    int fb[FB_PIXELS];
    double zb[FB_PIXELS];
    double tri_buf[MAX_VIS_TRIS * TRI_STRIDE];
    int tile_counts[NUM_TILES];
    int tile_bins[NUM_TILES * TILE_CAP];
    int vis_count;
    int64_t visible_tris;
    int64_t culled_tris;
    int64_t binned_entries;
    int64_t tiles_active;
    int64_t pixels_tested;
    int64_t depth_pass;
    uint64_t fb_hash;
    uint64_t depth_hash;
} RasterState;

static double clamp_f64(double v, double lo, double hi) {
    if (v < lo) return lo;
    if (v > hi) return hi;
    return v;
}

static int clamp_int(int v, int lo, int hi) {
    if (v < lo) return lo;
    if (v > hi) return hi;
    return v;
}

static double min_f64(double a, double b) { return (a < b) ? a : b; }
static double max_f64(double a, double b) { return (a > b) ? a : b; }

static int quant_u8(double v) {
    return clamp_int((int)floor(v * 255.0 + 0.5), 0, 255);
}

static uint64_t fnv_byte(uint64_t h, int b) {
    return (h ^ (uint64_t)(b & 255)) * 1099511628211ULL;
}

static double edge_fn(double ax, double ay, double bx, double by, double px, double py) {
    return (bx - ax) * (py - ay) - (by - ay) * (px - ax);
}

/* Deterministic degree-11 polynomial sine (zero libm transcendental drift). */
static double poly_sin(double x_in) {
    double x = x_in;
    while (x > PI_VAL) x = x - TWO_PI;
    while (x < 0.0 - PI_VAL) x = x + TWO_PI;
    double xf = x;
    if (x > HALF_PI) {
        xf = PI_VAL - x;
    } else if (x < 0.0 - HALF_PI) {
        xf = 0.0 - PI_VAL - x;
    }
    double sq = xf * xf;
    double p0 = 0.0 - 0.00000002505210838544172;
    double p1 = 0.0000027557319223985893 + sq * p0;
    double p2 = 0.0 - 0.0001984126984126984 + sq * p1;
    double p3 = 0.008333333333333333 + sq * p2;
    double p4 = 0.0 - 0.16666666666666666 + sq * p3;
    return xf * (1.0 + sq * p4);
}

static double poly_cos(double x) {
    return poly_sin(x + HALF_PI);
}

static Vec3 v3_sub(Vec3 a, Vec3 b) {
    Vec3 r = { a.x - b.x, a.y - b.y, a.z - b.z };
    return r;
}

static Vec3 v3_add(Vec3 a, Vec3 b) {
    Vec3 r = { a.x + b.x, a.y + b.y, a.z + b.z };
    return r;
}

static Vec3 v3_cross(Vec3 a, Vec3 b) {
    Vec3 r = {
        a.y * b.z - a.z * b.y,
        a.z * b.x - a.x * b.z,
        a.x * b.y - a.y * b.x
    };
    return r;
}

static double v3_dot(Vec3 a, Vec3 b) {
    return a.x * b.x + a.y * b.y + a.z * b.z;
}

static Vec3 v3_norm(Vec3 v) {
    double l2 = v.x * v.x + v.y * v.y + v.z * v.z;
    if (l2 <= 1.0e-18) {
        Vec3 z = { 0.0, 1.0, 0.0 };
        return z;
    }
    double inv = 1.0 / sqrt(l2);
    Vec3 r = { v.x * inv, v.y * inv, v.z * inv };
    return r;
}

static Mat4 mat4_mul(Mat4 a, Mat4 b) {
    Mat4 out;
    for (int r = 0; r < 4; r++) {
        for (int c = 0; c < 4; c++) {
            double s = a.m[r * 4 + 0] * b.m[0 * 4 + c]
                     + a.m[r * 4 + 1] * b.m[1 * 4 + c]
                     + a.m[r * 4 + 2] * b.m[2 * 4 + c]
                     + a.m[r * 4 + 3] * b.m[3 * 4 + c];
            out.m[r * 4 + c] = s;
        }
    }
    return out;
}

static Mat4 mat4_model(double tx, double ty, double tz,
                       double rx, double ry,
                       double sx, double sy, double sz) {
    double cx = poly_cos(rx);
    double snx = poly_sin(rx);
    double cy = poly_cos(ry);
    double sny = poly_sin(ry);
    Mat4 out;
    out.m[0] = cy * sx;
    out.m[1] = sny * snx * sy;
    out.m[2] = sny * cx * sz;
    out.m[3] = tx;
    out.m[4] = 0.0;
    out.m[5] = cx * sy;
    out.m[6] = (0.0 - snx) * sz;
    out.m[7] = ty;
    out.m[8] = (0.0 - sny) * sx;
    out.m[9] = cy * snx * sy;
    out.m[10] = cy * cx * sz;
    out.m[11] = tz;
    out.m[12] = 0.0;
    out.m[13] = 0.0;
    out.m[14] = 0.0;
    out.m[15] = 1.0;
    return out;
}

static Mat4 mat4_look_at(Vec3 eye, Vec3 target, Vec3 up) {
    Vec3 f = v3_norm(v3_sub(target, eye));
    Vec3 r = v3_norm(v3_cross(f, up));
    Vec3 u = v3_cross(r, f);
    Mat4 out;
    out.m[0] = r.x;
    out.m[1] = r.y;
    out.m[2] = r.z;
    out.m[3] = 0.0 - v3_dot(r, eye);
    out.m[4] = u.x;
    out.m[5] = u.y;
    out.m[6] = u.z;
    out.m[7] = 0.0 - v3_dot(u, eye);
    out.m[8] = 0.0 - f.x;
    out.m[9] = 0.0 - f.y;
    out.m[10] = 0.0 - f.z;
    out.m[11] = v3_dot(f, eye);
    out.m[12] = 0.0;
    out.m[13] = 0.0;
    out.m[14] = 0.0;
    out.m[15] = 1.0;
    return out;
}

/* Vulkan-style [0, 1] NDC depth perspective projection matrix. */
static Mat4 mat4_persp(double fov_tan, double aspect, double zn, double zf) {
    double f = 1.0 / fov_tan;
    Mat4 out;
    for (int i = 0; i < 16; i++) out.m[i] = 0.0;
    out.m[0] = f / aspect;
    out.m[5] = f;
    out.m[10] = (0.0 - zf) / (zf - zn);
    out.m[11] = (0.0 - (zf * zn)) / (zf - zn);
    out.m[14] = 0.0 - 1.0;
    return out;
}

static Vec3 mat4_mul_point(Mat4 m, Vec3 p) {
    Vec3 r = {
        m.m[0] * p.x + m.m[1] * p.y + m.m[2] * p.z + m.m[3],
        m.m[4] * p.x + m.m[5] * p.y + m.m[6] * p.z + m.m[7],
        m.m[8] * p.x + m.m[9] * p.y + m.m[10] * p.z + m.m[11]
    };
    return r;
}

static Vec3 rot_normal(Vec3 n, double rx, double ry, double sx, double sy, double sz) {
    double cx = poly_cos(rx);
    double snx = poly_sin(rx);
    double cy = poly_cos(ry);
    double sny = poly_sin(ry);
    double nx0 = n.x / sx;
    double ny0 = n.y / sy;
    double nz0 = n.z / sz;
    Vec3 r = {
        cy * nx0 + sny * snx * ny0 + sny * cx * nz0,
        cx * ny0 - snx * nz0,
        (0.0 - sny) * nx0 + cy * snx * ny0 + cy * cx * nz0
    };
    return v3_norm(r);
}

static void mesh_init(Mesh *m) {
    m->pos = NULL;
    m->nrm = NULL;
    m->col = NULL;
    m->idx = NULL;
    m->n_verts = 0;
    m->cap_verts = 0;
    m->n_tris = 0;
    m->cap_tris = 0;
}

static void mesh_free(Mesh *m) {
    free(m->pos);
    free(m->nrm);
    free(m->col);
    free(m->idx);
}

static void mesh_push_v(Mesh *m, Vec3 p, Vec3 n, Vec3 c) {
    if (m->n_verts >= m->cap_verts) {
        int nc = (m->cap_verts == 0) ? 64 : m->cap_verts * 2;
        m->pos = (double *)realloc(m->pos, (size_t)(nc * 3) * sizeof(double));
        m->nrm = (double *)realloc(m->nrm, (size_t)(nc * 3) * sizeof(double));
        m->col = (double *)realloc(m->col, (size_t)(nc * 3) * sizeof(double));
        m->cap_verts = nc;
    }
    int o = m->n_verts * 3;
    m->pos[o] = p.x;
    m->pos[o + 1] = p.y;
    m->pos[o + 2] = p.z;
    m->nrm[o] = n.x;
    m->nrm[o + 1] = n.y;
    m->nrm[o + 2] = n.z;
    m->col[o] = c.x;
    m->col[o + 1] = c.y;
    m->col[o + 2] = c.z;
    m->n_verts++;
}

static void mesh_push_t(Mesh *m, int a, int b, int c) {
    if (m->n_tris >= m->cap_tris) {
        int nc = (m->cap_tris == 0) ? 64 : m->cap_tris * 2;
        m->idx = (int *)realloc(m->idx, (size_t)(nc * 3) * sizeof(int));
        m->cap_tris = nc;
    }
    int o = m->n_tris * 3;
    m->idx[o] = a;
    m->idx[o + 1] = b;
    m->idx[o + 2] = c;
    m->n_tris++;
}

static void build_ico_face(Mesh *m, Vec3 a, Vec3 p, Vec3 q) {
    const int sub = 3;
    const int base = m->n_verts;
    const int row_off[4] = { 0, 4, 7, 9 };
    for (int u = 0; u <= sub; u++) {
        for (int v = 0; v <= sub - u; v++) {
            double w = (double)(sub - u - v);
            double fu = (double)u;
            double fv = (double)v;
            double dx0 = w * a.x + fu * p.x + fv * q.x;
            double dy0 = w * a.y + fu * p.y + fv * q.y;
            double dz0 = w * a.z + fu * p.z + fv * q.z;
            double inv = 1.0 / sqrt(dx0 * dx0 + dy0 * dy0 + dz0 * dz0);
            double dx = dx0 * inv;
            double dy = dy0 * inv;
            double dz = dz0 * inv;
            Vec3 pos = { dx, dy, dz };
            Vec3 nrm = { dx, dy, dz };
            Vec3 col = {
                clamp_f64(0.76 + 0.18 * dx, 0.15, 0.95),
                clamp_f64(0.42 + 0.26 * dy, 0.15, 0.95),
                clamp_f64(0.32 + 0.30 * dz, 0.15, 0.95)
            };
            mesh_push_v(m, pos, nrm, col);
        }
    }
    for (int u = 0; u < sub; u++) {
        int r0 = base + row_off[u];
        int r1 = base + row_off[u + 1];
        for (int v = 0; v < sub - u; v++) {
            mesh_push_t(m, r0 + v, r1 + v, r0 + v + 1);
            if (u + v + 2 <= sub) {
                mesh_push_t(m, r1 + v, r1 + v + 1, r0 + v + 1);
            }
        }
    }
}

static void build_icosahedron(Mesh *m) {
    double phi = (1.0 + sqrt(5.0)) * 0.5;
    double inv = 1.0 / sqrt(1.0 + phi * phi);
    double a = inv;
    double b = phi * inv;
    double na = 0.0 - a;
    double nb = 0.0 - b;
    double bx[12] = { na, a, na, a, 0.0, 0.0, 0.0, 0.0, b, b, nb, nb };
    double by[12] = { b, b, nb, nb, na, a, na, a, 0.0, 0.0, 0.0, 0.0 };
    double bz[12] = { 0.0, 0.0, 0.0, 0.0, b, b, nb, nb, na, a, na, a };
    int fa[20] = { 0, 0, 0, 0, 0, 1, 5, 11, 10, 7, 3, 3, 3, 3, 3, 4, 2, 6, 8, 9 };
    int fb[20] = { 11, 5, 1, 7, 10, 5, 11, 10, 7, 1, 9, 4, 2, 6, 8, 9, 4, 2, 6, 8 };
    int fc[20] = { 5, 1, 7, 10, 11, 9, 4, 2, 6, 8, 4, 2, 6, 8, 9, 5, 11, 10, 7, 1 };
    for (int f = 0; f < 20; f++) {
        Vec3 va = { bx[fa[f]], by[fa[f]], bz[fa[f]] };
        Vec3 vb = { bx[fb[f]], by[fb[f]], bz[fb[f]] };
        Vec3 vc = { bx[fc[f]], by[fc[f]], bz[fc[f]] };
        build_ico_face(m, va, vb, vc);
    }
}

static void push_quad(Mesh *m, Vec3 p0, Vec3 p1, Vec3 p2, Vec3 p3, Vec3 n, Vec3 c) {
    int base = m->n_verts;
    mesh_push_v(m, p0, n, c);
    mesh_push_v(m, p1, n, c);
    mesh_push_v(m, p2, n, c);
    mesh_push_v(m, p3, n, c);
    mesh_push_t(m, base, base + 1, base + 2);
    mesh_push_t(m, base, base + 2, base + 3);
}

static void build_cube(Mesh *m, Vec3 tint) {
    double h = 0.5;
    double nh = 0.0 - 0.5;
    Vec3 c0 = { clamp_f64(tint.x * 1.05, 0.1, 0.95), clamp_f64(tint.y * 0.95, 0.1, 0.95), tint.z };
    Vec3 c1 = { clamp_f64(tint.x * 0.90, 0.1, 0.95), clamp_f64(tint.y * 1.05, 0.1, 0.95), tint.z };
    Vec3 c2 = { tint.x, clamp_f64(tint.y * 0.90, 0.1, 0.95), clamp_f64(tint.z * 1.08, 0.1, 0.95) };
    push_quad(m, (Vec3){ nh, nh, h }, (Vec3){ h, nh, h }, (Vec3){ h, h, h }, (Vec3){ nh, h, h },
              (Vec3){ 0.0, 0.0, 1.0 }, c0);
    push_quad(m, (Vec3){ h, nh, nh }, (Vec3){ nh, nh, nh }, (Vec3){ nh, h, nh }, (Vec3){ h, h, nh },
              (Vec3){ 0.0, 0.0, -1.0 }, c0);
    push_quad(m, (Vec3){ h, nh, h }, (Vec3){ h, nh, nh }, (Vec3){ h, h, nh }, (Vec3){ h, h, h },
              (Vec3){ 1.0, 0.0, 0.0 }, c1);
    push_quad(m, (Vec3){ nh, nh, nh }, (Vec3){ nh, nh, h }, (Vec3){ nh, h, h }, (Vec3){ nh, h, nh },
              (Vec3){ -1.0, 0.0, 0.0 }, c1);
    push_quad(m, (Vec3){ nh, h, h }, (Vec3){ h, h, h }, (Vec3){ h, h, nh }, (Vec3){ nh, h, nh },
              (Vec3){ 0.0, 1.0, 0.0 }, c2);
    push_quad(m, (Vec3){ nh, nh, nh }, (Vec3){ h, nh, nh }, (Vec3){ h, nh, h }, (Vec3){ nh, nh, h },
              (Vec3){ 0.0, -1.0, 0.0 }, c2);
}

static Vec3 shade_blinn_gouraud(Vec3 pos_w, Vec3 nrm_w, Vec3 albedo, Vec3 cam_pos) {
    Vec3 ldir = v3_norm((Vec3){ 0.65, 0.85, 0.55 });
    Vec3 fpos = { 0.0 - 2.2, 1.4, 2.0 };
    Vec3 fdir = v3_norm(v3_sub(fpos, pos_w));
    Vec3 vdir = v3_norm(v3_sub(cam_pos, pos_w));
    Vec3 hdir = v3_norm(v3_add(ldir, vdir));
    double ndl = max_f64(0.0, v3_dot(nrm_w, ldir));
    double ndf = max_f64(0.0, v3_dot(nrm_w, fdir));
    double ndh = max_f64(0.0, v3_dot(nrm_w, hdir));
    double s2 = ndh * ndh;
    double s4 = s2 * s2;
    double s8 = s4 * s4;
    double spec = s8 * s8 * 0.42;
    double diff = 0.16 + 0.72 * ndl + 0.22 * ndf;
    Vec3 out = {
        clamp_f64(albedo.x * diff + spec * 1.0, 0.0, 1.0),
        clamp_f64(albedo.y * diff + spec * 0.96, 0.0, 1.0),
        clamp_f64(albedo.z * diff + spec * 0.90, 0.0, 1.0)
    };
    return out;
}

static int tile_edge_reject(double ax, double ay, double bx, double by,
                            double x0, double y0, double x1, double y1) {
    double e0 = edge_fn(ax, ay, bx, by, x0, y0);
    double e1 = edge_fn(ax, ay, bx, by, x1, y0);
    double e2 = edge_fn(ax, ay, bx, by, x0, y1);
    double e3 = edge_fn(ax, ay, bx, by, x1, y1);
    return (e0 < 0.0 && e1 < 0.0 && e2 < 0.0 && e3 < 0.0);
}

static void submit_mesh(RasterState *st, const Mesh *mesh,
                        Mat4 model, Mat4 mvp, Vec3 cam_pos,
                        double rx, double ry, double sx, double sy, double sz) {
    for (int t = 0; t < mesh->n_tris; t++) {
        int i0 = mesh->idx[t * 3];
        int i1 = mesh->idx[t * 3 + 1];
        int i2 = mesh->idx[t * 3 + 2];
        int o0 = i0 * 3;
        int o1 = i1 * 3;
        int o2 = i2 * 3;
        Vec3 p0 = { mesh->pos[o0], mesh->pos[o0 + 1], mesh->pos[o0 + 2] };
        Vec3 p1 = { mesh->pos[o1], mesh->pos[o1 + 1], mesh->pos[o1 + 2] };
        Vec3 p2 = { mesh->pos[o2], mesh->pos[o2 + 1], mesh->pos[o2 + 2] };

        double cw0 = mvp.m[12] * p0.x + mvp.m[13] * p0.y + mvp.m[14] * p0.z + mvp.m[15];
        double cw1 = mvp.m[12] * p1.x + mvp.m[13] * p1.y + mvp.m[14] * p1.z + mvp.m[15];
        double cw2 = mvp.m[12] * p2.x + mvp.m[13] * p2.y + mvp.m[14] * p2.z + mvp.m[15];
        if (cw0 <= 0.1 || cw1 <= 0.1 || cw2 <= 0.1) {
            st->culled_tris++;
            continue;
        }
        double iw0 = 1.0 / cw0;
        double iw1 = 1.0 / cw1;
        double iw2 = 1.0 / cw2;

        Vec3 cp0 = mat4_mul_point(mvp, p0);
        Vec3 cp1 = mat4_mul_point(mvp, p1);
        Vec3 cp2 = mat4_mul_point(mvp, p2);

        double sx0 = (cp0.x * iw0 * 0.5 + 0.5) * (double)FB_W;
        double sy0 = (0.5 - cp0.y * iw0 * 0.5) * (double)FB_H;
        double z0 = cp0.z * iw0;
        double sx1 = (cp1.x * iw1 * 0.5 + 0.5) * (double)FB_W;
        double sy1 = (0.5 - cp1.y * iw1 * 0.5) * (double)FB_H;
        double z1 = cp1.z * iw1;
        double sx2 = (cp2.x * iw2 * 0.5 + 0.5) * (double)FB_W;
        double sy2 = (0.5 - cp2.y * iw2 * 0.5) * (double)FB_H;
        double z2 = cp2.z * iw2;

        /* Screen-space Y-down: front-facing CCW 3D triangles have negative edge_fn,
           so swap v1/v2 orientation by testing area = edge_fn(v0, v2, v1) > 1e-9. */
        double area = edge_fn(sx0, sy0, sx2, sy2, sx1, sy1);
        if (area <= 1.0e-9) {
            st->culled_tris++;
            continue;
        }

        int min_x = clamp_int((int)floor(min_f64(sx0, min_f64(sx1, sx2))), 0, FB_W - 1);
        int max_x = clamp_int((int)floor(max_f64(sx0, max_f64(sx1, sx2))), 0, FB_W - 1);
        int min_y = clamp_int((int)floor(min_f64(sy0, min_f64(sy1, sy2))), 0, FB_H - 1);
        int max_y = clamp_int((int)floor(max_f64(sy0, max_f64(sy1, sy2))), 0, FB_H - 1);
        if (min_x > max_x || min_y > max_y || st->vis_count >= MAX_VIS_TRIS) {
            st->culled_tris++;
            continue;
        }

        Vec3 n0 = rot_normal((Vec3){ mesh->nrm[o0], mesh->nrm[o0 + 1], mesh->nrm[o0 + 2] }, rx, ry, sx, sy, sz);
        Vec3 n1 = rot_normal((Vec3){ mesh->nrm[o1], mesh->nrm[o1 + 1], mesh->nrm[o1 + 2] }, rx, ry, sx, sy, sz);
        Vec3 n2 = rot_normal((Vec3){ mesh->nrm[o2], mesh->nrm[o2 + 1], mesh->nrm[o2 + 2] }, rx, ry, sx, sy, sz);
        Vec3 c0 = shade_blinn_gouraud(mat4_mul_point(model, p0), n0,
                                      (Vec3){ mesh->col[o0], mesh->col[o0 + 1], mesh->col[o0 + 2] }, cam_pos);
        Vec3 c1 = shade_blinn_gouraud(mat4_mul_point(model, p1), n1,
                                      (Vec3){ mesh->col[o1], mesh->col[o1 + 1], mesh->col[o1 + 2] }, cam_pos);
        Vec3 c2 = shade_blinn_gouraud(mat4_mul_point(model, p2), n2,
                                      (Vec3){ mesh->col[o2], mesh->col[o2 + 1], mesh->col[o2 + 2] }, cam_pos);

        int ti = st->vis_count;
        int tb = ti * TRI_STRIDE;
        /* Store in (v0, v2, v1) order so positive edge functions hold directly. */
        st->tri_buf[tb + 0] = sx0;
        st->tri_buf[tb + 1] = sy0;
        st->tri_buf[tb + 2] = z0;
        st->tri_buf[tb + 3] = iw0;
        st->tri_buf[tb + 4] = c0.x * iw0;
        st->tri_buf[tb + 5] = c0.y * iw0;
        st->tri_buf[tb + 6] = c0.z * iw0;
        st->tri_buf[tb + 7] = sx2;
        st->tri_buf[tb + 8] = sy2;
        st->tri_buf[tb + 9] = z2;
        st->tri_buf[tb + 10] = iw2;
        st->tri_buf[tb + 11] = c2.x * iw2;
        st->tri_buf[tb + 12] = c2.y * iw2;
        st->tri_buf[tb + 13] = c2.z * iw2;
        st->tri_buf[tb + 14] = sx1;
        st->tri_buf[tb + 15] = sy1;
        st->tri_buf[tb + 16] = z1;
        st->tri_buf[tb + 17] = iw1;
        st->tri_buf[tb + 18] = c1.x * iw1;
        st->tri_buf[tb + 19] = c1.y * iw1;
        st->tri_buf[tb + 20] = c1.z * iw1;
        st->tri_buf[tb + 21] = 1.0 / area;

        st->vis_count++;
        st->visible_tris++;

        /* 8x8 tile binning with tile-corner half-space trivial reject. */
        int tx0 = min_x / TILE_SZ;
        int tx1 = max_x / TILE_SZ;
        int ty0 = min_y / TILE_SZ;
        int ty1 = max_y / TILE_SZ;
        for (int ty = ty0; ty <= ty1; ty++) {
            double fy0 = (double)(ty * TILE_SZ);
            double fy1 = fy0 + (double)TILE_SZ;
            for (int tx = tx0; tx <= tx1; tx++) {
                double fx0 = (double)(tx * TILE_SZ);
                double fx1 = fx0 + (double)TILE_SZ;
                if (tile_edge_reject(sx2, sy2, sx1, sy1, fx0, fy0, fx1, fy1)) continue;
                if (tile_edge_reject(sx1, sy1, sx0, sy0, fx0, fy0, fx1, fy1)) continue;
                if (tile_edge_reject(sx0, sy0, sx2, sy2, fx0, fy0, fx1, fy1)) continue;
                int tid = ty * TILES_X + tx;
                int cnt = st->tile_counts[tid];
                if (cnt < TILE_CAP) {
                    st->tile_bins[tid * TILE_CAP + cnt] = ti;
                    st->tile_counts[tid] = cnt + 1;
                    st->binned_entries++;
                }
            }
        }
    }
}

static void rasterize_tiles(RasterState *st) {
    for (int ty = 0; ty < TILES_Y; ty++) {
        int py0 = ty * TILE_SZ;
        for (int tx = 0; tx < TILES_X; tx++) {
            int tid = ty * TILES_X + tx;
            int cnt = st->tile_counts[tid];
            if (cnt == 0) continue;
            st->tiles_active++;
            int px0 = tx * TILE_SZ;
            int bin_base = tid * TILE_CAP;
            for (int k = 0; k < cnt; k++) {
                int ti = st->tile_bins[bin_base + k];
                int tb = ti * TRI_STRIDE;
                double x0 = st->tri_buf[tb + 0];
                double y0 = st->tri_buf[tb + 1];
                double z0 = st->tri_buf[tb + 2];
                double iw0 = st->tri_buf[tb + 3];
                double r0 = st->tri_buf[tb + 4];
                double g0 = st->tri_buf[tb + 5];
                double b0 = st->tri_buf[tb + 6];
                double x1 = st->tri_buf[tb + 7];
                double y1 = st->tri_buf[tb + 8];
                double z1 = st->tri_buf[tb + 9];
                double iw1 = st->tri_buf[tb + 10];
                double r1 = st->tri_buf[tb + 11];
                double g1 = st->tri_buf[tb + 12];
                double b1 = st->tri_buf[tb + 13];
                double x2 = st->tri_buf[tb + 14];
                double y2 = st->tri_buf[tb + 15];
                double z2 = st->tri_buf[tb + 16];
                double iw2 = st->tri_buf[tb + 17];
                double r2 = st->tri_buf[tb + 18];
                double g2 = st->tri_buf[tb + 19];
                double b2 = st->tri_buf[tb + 20];
                double inv_a = st->tri_buf[tb + 21];

                for (int dy = 0; dy < TILE_SZ; dy++) {
                    int py = py0 + dy;
                    double cy = (double)py + 0.5;
                    int row = py * FB_W;
                    for (int dx = 0; dx < TILE_SZ; dx++) {
                        int px = px0 + dx;
                        double cx = (double)px + 0.5;
                        st->pixels_tested++;
                        double e0 = edge_fn(x1, y1, x2, y2, cx, cy);
                        double e1 = edge_fn(x2, y2, x0, y0, cx, cy);
                        double e2 = edge_fn(x0, y0, x1, y1, cx, cy);
                        if (e0 >= 0.0 && e1 >= 0.0 && e2 >= 0.0) {
                            double w0 = e0 * inv_a;
                            double w1 = e1 * inv_a;
                            double w2 = e2 * inv_a;
                            double z = w0 * z0 + w1 * z1 + w2 * z2;
                            int pix = row + px;
                            if (z >= 0.0 && z <= 1.0 && z < st->zb[pix]) {
                                double inv_w = w0 * iw0 + w1 * iw1 + w2 * iw2;
                                double rc = clamp_f64((w0 * r0 + w1 * r1 + w2 * r2) / inv_w, 0.0, 1.0);
                                double gc = clamp_f64((w0 * g0 + w1 * g1 + w2 * g2) / inv_w, 0.0, 1.0);
                                double bc = clamp_f64((w0 * b0 + w1 * b1 + w2 * b2) / inv_w, 0.0, 1.0);
                                st->zb[pix] = z;
                                st->fb[pix] = quant_u8(rc) * 65536 + quant_u8(gc) * 256 + quant_u8(bc);
                                st->depth_pass++;
                            }
                        }
                    }
                }
            }
        }
    }
}

static void clear_frame(RasterState *st) {
    for (int y = 0; y < FB_H; y++) {
        int bg_r = 14 + (y * 18) / FB_H;
        int bg_g = 20 + (y * 24) / FB_H;
        int bg_b = 36 + (y * 40) / FB_H;
        int bg = bg_r * 65536 + bg_g * 256 + bg_b;
        int row = y * FB_W;
        for (int x = 0; x < FB_W; x++) {
            st->fb[row + x] = bg;
            st->zb[row + x] = 1.0;
        }
    }
    for (int i = 0; i < NUM_TILES; i++) {
        st->tile_counts[i] = 0;
    }
    st->vis_count = 0;
}

static void hash_frame(RasterState *st) {
    uint64_t fh = st->fb_hash;
    uint64_t dh = st->depth_hash;
    for (int i = 0; i < FB_PIXELS; i++) {
        int rgb = st->fb[i];
        fh = fnv_byte(fh, (rgb >> 16) & 255);
        fh = fnv_byte(fh, (rgb >> 8) & 255);
        fh = fnv_byte(fh, rgb & 255);
        int d24 = clamp_int((int)floor(st->zb[i] * 16777215.0 + 0.5), 0, 16777215);
        dh = fnv_byte(dh, (d24 >> 16) & 255);
        dh = fnv_byte(dh, (d24 >> 8) & 255);
        dh = fnv_byte(dh, d24 & 255);
    }
    st->fb_hash = fh;
    st->depth_hash = dh;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (int i = 0; s[i]; i++) {
        if (s[i] < '0' || s[i] > '9') return def_val;
        acc = acc * 10 + (int64_t)(s[i] - '0');
        if (acc > 1000000) return def_val;
    }
    return (acc > 0) ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int frames = scale * 2;

    Mesh ico;
    Mesh cube0;
    Mesh cube1;
    Mesh cube2;
    Mesh ped;
    mesh_init(&ico);
    mesh_init(&cube0);
    mesh_init(&cube1);
    mesh_init(&cube2);
    mesh_init(&ped);
    build_icosahedron(&ico);
    build_cube(&cube0, (Vec3){ 0.28, 0.72, 0.88 });
    build_cube(&cube1, (Vec3){ 0.86, 0.68, 0.24 });
    build_cube(&cube2, (Vec3){ 0.44, 0.82, 0.48 });
    build_cube(&ped, (Vec3){ 0.46, 0.50, 0.58 });

    int total_tris = ico.n_tris + cube0.n_tris + cube1.n_tris + cube2.n_tris + ped.n_tris;
    RasterState *st = (RasterState *)calloc(1, sizeof(RasterState));
    st->fb_hash = 14695981039346656037ULL;
    st->depth_hash = 14695981039346656037ULL;

    Mat4 proj = mat4_persp(0.62, 1.0, 0.25, 24.0);
    for (int f = 0; f < frames; f++) {
        clear_frame(st);
        double ang = TWO_PI * ((double)f / (double)frames);
        Vec3 cam_pos = { 3.6 * poly_cos(ang), 1.35 + 0.35 * poly_sin(ang * 2.0), 3.6 * poly_sin(ang) };
        Mat4 view = mat4_look_at(cam_pos, (Vec3){ 0.0, 0.15, 0.0 }, (Vec3){ 0.0, 1.0, 0.0 });
        Mat4 vp = mat4_mul(proj, view);

        /* Mesh 0: central subdivided icosahedron */
        double irx = 0.35 * poly_sin(ang);
        double iry = ang * 1.25;
        Mat4 m0 = mat4_model(0.0, 0.35, 0.0, irx, iry, 0.82, 0.82, 0.82);
        submit_mesh(st, &ico, m0, mat4_mul(vp, m0), cam_pos, irx, iry, 0.82, 0.82, 0.82);

        /* Meshes 1..3: three orbiting cubes */
        double a1 = ang + 0.4;
        Mat4 m1 = mat4_model(1.55 * poly_cos(a1), 0.30 + 0.25 * poly_sin(a1 * 2.0), 1.55 * poly_sin(a1),
                             a1 * 0.7, a1 * 1.4, 0.56, 0.56, 0.56);
        submit_mesh(st, &cube0, m1, mat4_mul(vp, m1), cam_pos, a1 * 0.7, a1 * 1.4, 0.56, 0.56, 0.56);

        double a2 = ang + 2.4943951023931953;
        Mat4 m2 = mat4_model(1.65 * poly_cos(a2), 0.18 + 0.20 * poly_cos(a2 * 2.0), 1.65 * poly_sin(a2),
                             a2 * 0.9, 0.0 - a2 * 1.1, 0.50, 0.50, 0.50);
        submit_mesh(st, &cube1, m2, mat4_mul(vp, m2), cam_pos, a2 * 0.9, 0.0 - a2 * 1.1, 0.50, 0.50, 0.50);

        double a3 = ang + 4.5887902047863905;
        Mat4 m3 = mat4_model(1.45 * poly_cos(a3), 0.48 - 0.18 * poly_sin(a3), 1.45 * poly_sin(a3),
                             0.0 - a3 * 0.6, a3 * 1.6, 0.46, 0.46, 0.46);
        submit_mesh(st, &cube2, m3, mat4_mul(vp, m3), cam_pos, 0.0 - a3 * 0.6, a3 * 1.6, 0.46, 0.46, 0.46);

        /* Mesh 4: pedestal cube slab */
        Mat4 m4 = mat4_model(0.0, 0.0 - 0.82, 0.0, 0.0, 0.25, 3.2, 0.32, 3.2);
        submit_mesh(st, &ped, m4, mat4_mul(vp, m4), cam_pos, 0.0, 0.25, 3.2, 0.32, 3.2);

        rasterize_tiles(st);
        hash_frame(st);
    }

    printf("vulkan_sw_rast scale=%d width=%d height=%d tile=%dx%d frames=%d tris=%d\n",
           scale, FB_W, FB_H, TILE_SZ, TILE_SZ, frames, total_tris);
    printf("stats visible_tris=%lld culled_tris=%lld binned_entries=%lld tiles_active=%lld"
           " pixels_tested=%lld depth_pass=%lld\n",
           (long long)st->visible_tris, (long long)st->culled_tris,
           (long long)st->binned_entries, (long long)st->tiles_active,
           (long long)st->pixels_tested, (long long)st->depth_pass);
    printf("checksum fb_fnv64=%016llx depth_fnv64=%016llx\n",
           (unsigned long long)st->fb_hash, (unsigned long long)st->depth_hash);

    free(st);
    mesh_free(&ico);
    mesh_free(&cube0);
    mesh_free(&cube1);
    mesh_free(&cube2);
    mesh_free(&ped);
    return 0;
}
