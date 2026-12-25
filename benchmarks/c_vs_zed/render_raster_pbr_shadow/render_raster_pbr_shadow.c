/*
 * Shadow-Mapped Tiled 3D PBR Rasterizer with Hi-Z Depth Buffer (C99 Reference).
 *
 * Two-pass 128x128 software pipeline: directional orthographic shadow map with 2x2 PCF filtering,
 * perspective 8x8 tile binning, conservative Hi-Z tile rejection, perspective-correct barycentric
 * interpolation, and Cook-Torrance GGX specular PBR + ACES tone mapping over a 6-mesh 3D scene.
 */

#include <inttypes.h>
#include <math.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define WIDTH 128
#define HEIGHT 128
#define PIXELS (WIDTH * HEIGHT)
#define TILE_SZ 8
#define TILES_X (WIDTH / TILE_SZ)
#define TILES_Y (HEIGHT / TILE_SZ)
#define NUM_TILES (TILES_X * TILES_Y)
#define MAX_TRIS 512
#define MAX_TILE_TRIS 256
#define TRI_STRIDE 38

typedef struct {
    double x, y, z;
} Vec3;

typedef struct {
    double *pos;
    double *nrm;
    int *idx;
    int num_verts;
    int num_indices;
    double mat[5];
} Mesh;

typedef struct {
    double lvp[16];
    Vec3 dir;
    Vec3 cam;
} Light;

typedef struct {
    uint32_t fb[PIXELS];
    double zb[PIXELS];
    double sb[PIXELS];
    double hiz[NUM_TILES];
    double tb[MAX_TRIS * TRI_STRIDE];
    int tile_counts[NUM_TILES];
    int tile_bins[NUM_TILES * MAX_TILE_TRIS];
    int tri_count;
    int64_t shadow_writes;
    int64_t visible_tris;
    int64_t culled_tris;
    int64_t binned_entries;
    int64_t hiz_culled;
    int64_t pixels_tested;
    int64_t depth_pass;
    int64_t shadowed_px;
    uint64_t fb_fnv;
    uint64_t z_fnv;
} RState;

static inline Vec3 v3(double x, double y, double z) {
    Vec3 r = {x, y, z};
    return r;
}

static inline Vec3 v3_at(const double *a, int vi) {
    return v3(a[vi * 3], a[vi * 3 + 1], a[vi * 3 + 2]);
}

static inline double vdot(Vec3 a, Vec3 b) {
    return a.x * b.x + a.y * b.y + a.z * b.z;
}

static inline Vec3 vc(Vec3 a, Vec3 b) {
    return v3(a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x);
}

static inline double clamp_f(double v, double lo, double hi) {
    return v < lo ? lo : (v > hi ? hi : v);
}

static inline int clamp_i(int v, int lo, int hi) {
    return v < lo ? lo : (v > hi ? hi : v);
}

static inline double min_f(double a, double b) {
    return a < b ? a : b;
}

static inline double max_f(double a, double b) {
    return a > b ? a : b;
}

static inline double edge_fn(double ax, double ay, double bx, double by, double px, double py) {
    return (bx - ax) * (py - ay) - (by - ay) * (px - ax);
}

static inline Vec3 vnorm(Vec3 v) {
    double l2 = vdot(v, v);
    if (l2 <= 1.0e-18) {
        return v3(0.0, 1.0, 0.0);
    }
    double inv = 1.0 / sqrt(l2);
    return v3(v.x * inv, v.y * inv, v.z * inv);
}

static inline uint64_t fnv_u24(uint64_t h, uint32_t v) {
    for (int k = 0; k < 3; k++) {
        h ^= (uint64_t)((v >> ((2 - k) * 8)) & 0xffu);
        h *= 0x100000001b3ULL;
    }
    return h;
}

static double poly_sin(double x) {
    const double pi = 3.14159265358979323846;
    const double hp = 1.57079632679489661923;
    while (x > pi || x < 0.0 - pi) {
        x = (x > pi) ? (x - 6.28318530717958647692) : (x + 6.28318530717958647692);
    }
    double xf = (x > hp) ? (pi - x) : ((x < 0.0 - hp) ? (0.0 - pi - x) : x);
    double sq = xf * xf;
    double p1 = 0.0000027557319223985893 + sq * (0.0 - 0.00000002505210838544172);
    double p3 = 0.008333333333333333 + sq * (0.0 - 0.0001984126984126984 + sq * p1);
    return xf * (1.0 + sq * (0.0 - 0.16666666666666666 + sq * p3));
}

static inline double pcos(double x) {
    return poly_sin(x + 1.57079632679489661923);
}

static void mat4_mul(double out[16], const double a[16], const double b[16]) {
    for (int idx = 0; idx < 16; idx++) {
        int r = (idx / 4) * 4;
        int c = idx % 4;
        out[idx] = a[r] * b[c] + a[r + 1] * b[4 + c] + a[r + 2] * b[8 + c] + a[r + 3] * b[12 + c];
    }
}

static inline Vec3 mat4_pt(const double m[16], Vec3 p) {
    return v3(
        m[0] * p.x + m[1] * p.y + m[2] * p.z + m[3],
        m[4] * p.x + m[5] * p.y + m[6] * p.z + m[7],
        m[8] * p.x + m[9] * p.y + m[10] * p.z + m[11]
    );
}

static void mat4_model(double out[16], const double xf[8]) {
    double cx = pcos(xf[3]);
    double snx = poly_sin(xf[3]);
    double cy = pcos(xf[4]);
    double sny = poly_sin(xf[4]);
    double sx = xf[5], sy = xf[6], sz = xf[7];
    out[0] = cy * sx;
    out[1] = sny * snx * sy;
    out[2] = sny * cx * sz;
    out[3] = xf[0];
    out[4] = 0.0;
    out[5] = cx * sy;
    out[6] = (0.0 - snx) * sz;
    out[7] = xf[1];
    out[8] = (0.0 - sny) * sx;
    out[9] = cy * snx * sy;
    out[10] = cy * cx * sz;
    out[11] = xf[2];
    out[12] = 0.0;
    out[13] = 0.0;
    out[14] = 0.0;
    out[15] = 1.0;
}

static Vec3 rot_nrm(Vec3 n, const double xf[8]) {
    double cx = pcos(xf[3]);
    double snx = poly_sin(xf[3]);
    double cy = pcos(xf[4]);
    double sny = poly_sin(xf[4]);
    double ny1 = n.y * cx - n.z * snx;
    double nz1 = n.y * snx + n.z * cx;
    return vnorm(v3(n.x * cy + nz1 * sny, ny1, nz1 * cy - n.x * sny));
}

static void mat4_look_at(double out[16], Vec3 eye, Vec3 tgt) {
    Vec3 f = vnorm(v3(tgt.x - eye.x, tgt.y - eye.y, tgt.z - eye.z));
    Vec3 r = vnorm(vc(f, v3(0.0, 1.0, 0.0)));
    Vec3 u = vc(r, f);
    out[0] = r.x;  out[1] = r.y;  out[2] = r.z;  out[3] = 0.0 - vdot(r, eye);
    out[4] = u.x;  out[5] = u.y;  out[6] = u.z;  out[7] = 0.0 - vdot(u, eye);
    out[8] = 0.0 - f.x; out[9] = 0.0 - f.y; out[10] = 0.0 - f.z; out[11] = vdot(f, eye);
    out[12] = 0.0; out[13] = 0.0; out[14] = 0.0; out[15] = 1.0;
}

static void push_v3(double *arr, int *n, Vec3 v) {
    arr[(*n)++] = v.x;
    arr[(*n)++] = v.y;
    arr[(*n)++] = v.z;
}

static Mesh build_ico(const double mat[5]) {
    double ph = (1.0 + sqrt(5.0)) * 0.5;
    const double bx[12] = {-1.0, 1.0, -1.0, 1.0, 0.0, 0.0, 0.0, 0.0, ph, ph, 0.0 - ph, 0.0 - ph};
    const double by[12] = {ph, ph, 0.0 - ph, 0.0 - ph, -1.0, 1.0, -1.0, 1.0, 0.0, 0.0, 0.0, 0.0};
    const double bz[12] = {0.0, 0.0, 0.0, 0.0, ph, ph, 0.0 - ph, 0.0 - ph, -1.0, 1.0, -1.0, 1.0};
    const int fa[20] = {0, 0, 0, 0, 0, 1, 5, 11, 10, 7, 3, 3, 3, 3, 3, 4, 2, 6, 8, 9};
    const int fb[20] = {11, 5, 1, 7, 10, 5, 11, 10, 7, 1, 9, 4, 2, 6, 8, 9, 4, 2, 6, 8};
    const int fc[20] = {5, 1, 7, 10, 11, 9, 4, 2, 6, 8, 4, 2, 6, 8, 9, 5, 11, 10, 7, 1};
    Mesh m;
    m.pos = (double *)malloc(20 * 6 * 3 * sizeof(double));
    m.nrm = (double *)malloc(20 * 6 * 3 * sizeof(double));
    m.idx = (int *)malloc(20 * 12 * sizeof(int));
    int pn = 0, in_ = 0;
    for (int f = 0; f < 20; f++) {
        int ia = fa[f], ib = fb[f], ic = fc[f], bv = f * 6;
        Vec3 a = vnorm(v3(bx[ia], by[ia], bz[ia]));
        Vec3 b = vnorm(v3(bx[ib], by[ib], bz[ib]));
        Vec3 c = vnorm(v3(bx[ic], by[ic], bz[ic]));
        Vec3 ab = vnorm(v3(a.x + b.x, a.y + b.y, a.z + b.z));
        Vec3 bc = vnorm(v3(b.x + c.x, b.y + c.y, b.z + c.z));
        Vec3 ca = vnorm(v3(c.x + a.x, c.y + a.y, c.z + a.z));
        push_v3(m.pos, &pn, a);
        push_v3(m.pos, &pn, b);
        push_v3(m.pos, &pn, c);
        push_v3(m.pos, &pn, ab);
        push_v3(m.pos, &pn, bc);
        push_v3(m.pos, &pn, ca);
        int t[12] = {bv, bv + 3, bv + 5, bv + 3, bv + 1, bv + 4, bv + 5, bv + 4, bv + 2, bv + 3, bv + 4, bv + 5};
        for (int k = 0; k < 12; k++) m.idx[in_++] = t[k];
    }
    for (int i = 0; i < pn; i++) m.nrm[i] = m.pos[i];
    m.num_verts = pn / 3;
    m.num_indices = in_;
    for (int i = 0; i < 5; i++) m.mat[i] = mat[i];
    return m;
}

static Mesh build_cube(const double mat[5]) {
    const double nf[18] = {0.0, 0.0, 1.0, 0.0, 0.0, -1.0, 1.0, 0.0, 0.0, -1.0, 0.0, 0.0, 0.0, 1.0, 0.0, 0.0, -1.0, 0.0};
    const double tf[24] = {
        1.0, 0.0, 1.0, 0.0, -1.0, 0.0, 1.0, 0.0, 0.0, -1.0, 1.0, 0.0,
        0.0, 1.0, 1.0, 0.0, 1.0, 0.0, 0.0, -1.0, 1.0, 0.0, 0.0, 1.0,
    };
    Mesh m;
    m.pos = (double *)malloc(6 * 4 * 3 * sizeof(double));
    m.nrm = (double *)malloc(6 * 4 * 3 * sizeof(double));
    m.idx = (int *)malloc(6 * 6 * sizeof(int));
    int pn = 0, nn = 0, in_ = 0;
    for (int f = 0; f < 6; f++) {
        Vec3 n = v3_at(nf, f);
        int bv = f * 4;
        double cx = n.x * 0.5, cy = n.y * 0.5, cz = n.z * 0.5;
        double hx = tf[bv] * 0.5, hz = tf[bv + 1] * 0.5;
        double ky = tf[bv + 2] * 0.5, kz = tf[bv + 3] * 0.5;
        Vec3 p0 = v3(cx - hx, cy - ky, cz - hz - kz);
        Vec3 p1 = v3(cx + hx, cy - ky, cz + hz - kz);
        Vec3 p2 = v3(cx + hx, cy + ky, cz + hz + kz);
        Vec3 p3 = v3(cx - hx, cy + ky, cz - hz + kz);
        push_v3(m.pos, &pn, p0);
        push_v3(m.pos, &pn, p1);
        push_v3(m.pos, &pn, p2);
        push_v3(m.pos, &pn, p3);
        for (int k = 0; k < 4; k++) push_v3(m.nrm, &nn, n);
        int t[6] = {bv, bv + 1, bv + 2, bv, bv + 2, bv + 3};
        for (int k = 0; k < 6; k++) m.idx[in_++] = t[k];
    }
    m.num_verts = pn / 3;
    m.num_indices = in_;
    for (int i = 0; i < 5; i++) m.mat[i] = mat[i];
    return m;
}

static void submit_shadow_mesh(RState *st, const Mesh *me, const double lvp[16], const double xf[8]) {
    double md[16], lmvp[16];
    mat4_model(md, xf);
    mat4_mul(lmvp, lvp, md);
    int ntris = me->num_indices / 3;
    for (int t = 0; t < ntris; t++) {
        Vec3 c0 = mat4_pt(lmvp, v3_at(me->pos, me->idx[t * 3]));
        Vec3 c1 = mat4_pt(lmvp, v3_at(me->pos, me->idx[t * 3 + 1]));
        Vec3 c2 = mat4_pt(lmvp, v3_at(me->pos, me->idx[t * 3 + 2]));
        double ax0 = (c0.x * 0.5 + 0.5) * 128.0, ay0 = (0.5 - c0.y * 0.5) * 128.0;
        double ax1 = (c1.x * 0.5 + 0.5) * 128.0, ay1 = (0.5 - c1.y * 0.5) * 128.0;
        double ax2 = (c2.x * 0.5 + 0.5) * 128.0, ay2 = (0.5 - c2.y * 0.5) * 128.0;
        double a_raw = edge_fn(ax0, ay0, ax2, ay2, ax1, ay1);
        if (a_raw > 1.0e-6 || a_raw < 0.0 - 1.0e-6) {
            bool flip = a_raw < 0.0;
            double bx1 = flip ? ax1 : ax2, by1 = flip ? ay1 : ay2, bz1 = flip ? c1.z : c2.z;
            double bx2 = flip ? ax2 : ax1, by2 = flip ? ay2 : ay1, bz2 = flip ? c2.z : c1.z;
            double inv_a = 1.0 / (flip ? (0.0 - a_raw) : a_raw);
            int x0 = clamp_i((int)floor(min_f(ax0, min_f(bx1, bx2))), 0, 127);
            int x1 = clamp_i((int)floor(max_f(ax0, max_f(bx1, bx2))), 0, 127);
            int y0 = clamp_i((int)floor(min_f(ay0, min_f(by1, by2))), 0, 127);
            int y1 = clamp_i((int)floor(max_f(ay0, max_f(by1, by2))), 0, 127);
            int bw = x1 - x0 + 1, bh = y1 - y0 + 1;
            if (bw > 0 && bh > 0) {
                for (int k = 0; k < bw * bh; k++) {
                    int px = x0 + k % bw, py = y0 + k / bw;
                    double cx = (double)px + 0.5, cy = (double)py + 0.5;
                    double e0 = edge_fn(bx1, by1, bx2, by2, cx, cy);
                    double e1 = edge_fn(bx2, by2, ax0, ay0, cx, cy);
                    double e2 = edge_fn(ax0, ay0, bx1, by1, cx, cy);
                    double z = (e0 * c0.z + e1 * bz1 + e2 * bz2) * inv_a;
                    int pi = py * 128 + px;
                    if (e0 >= 0.0 && e1 >= 0.0 && e2 >= 0.0 && z >= 0.0 && z <= 1.0 && z < st->sb[pi]) {
                        st->sb[pi] = z;
                        st->shadow_writes++;
                    }
                }
            }
        }
    }
}

static void write_vtx(double *tb, int o, double sx, double sy, double z, double iw, Vec3 wp, Vec3 wn) {
    tb[o] = sx;
    tb[o + 1] = sy;
    tb[o + 2] = z;
    tb[o + 3] = iw;
    tb[o + 4] = wp.x * iw;
    tb[o + 5] = wp.y * iw;
    tb[o + 6] = wp.z * iw;
    tb[o + 7] = wn.x * iw;
    tb[o + 8] = wn.y * iw;
    tb[o + 9] = wn.z * iw;
}

static inline bool tile_reject(double ax, double ay, double bx, double by, double tx0, double ty0) {
    double cx = (by - ay < 0.0) ? (tx0 + 8.0) : tx0;
    double cy = (bx - ax > 0.0) ? (ty0 + 8.0) : ty0;
    return edge_fn(ax, ay, bx, by, cx, cy) < 0.0;
}

static void bin_tri(RState *st, int ti, int tx0, int tx1, int ty0, int ty1) {
    int o = ti * TRI_STRIDE;
    const double *b = st->tb;
    double x0 = b[o], y0 = b[o + 1], x1 = b[o + 10], y1 = b[o + 11], x2 = b[o + 20], y2 = b[o + 21];
    int tw = tx1 - tx0 + 1, th = ty1 - ty0 + 1;
    for (int k = 0; k < tw * th; k++) {
        int tx = tx0 + k % tw, ty = ty0 + k / tw;
        double fx = (double)(tx * 8), fy = (double)(ty * 8);
        if (!tile_reject(x1, y1, x2, y2, fx, fy) && !tile_reject(x2, y2, x0, y0, fx, fy)
            && !tile_reject(x0, y0, x1, y1, fx, fy)) {
            int tid = ty * 16 + tx;
            int cnt = st->tile_counts[tid];
            if (cnt < MAX_TILE_TRIS) {
                st->tile_bins[tid * MAX_TILE_TRIS + cnt] = ti;
                st->tile_counts[tid] = cnt + 1;
                st->binned_entries++;
            }
        }
    }
}

static void submit_tri(RState *st, const Mesh *me, const double md[16], const double mvp[16],
                       const double xf[8], int t) {
    int i0 = me->idx[t * 3], i1 = me->idx[t * 3 + 1], i2 = me->idx[t * 3 + 2];
    Vec3 p0 = v3_at(me->pos, i0), p1 = v3_at(me->pos, i1), p2 = v3_at(me->pos, i2);
    double cw0 = mvp[12] * p0.x + mvp[13] * p0.y + mvp[14] * p0.z + mvp[15];
    double cw1 = mvp[12] * p1.x + mvp[13] * p1.y + mvp[14] * p1.z + mvp[15];
    double cw2 = mvp[12] * p2.x + mvp[13] * p2.y + mvp[14] * p2.z + mvp[15];
    if (cw0 <= 0.1 || cw1 <= 0.1 || cw2 <= 0.1) {
        st->culled_tris++;
        return;
    }
    double iw0 = 1.0 / cw0, iw1 = 1.0 / cw1, iw2 = 1.0 / cw2;
    Vec3 cp0 = mat4_pt(mvp, p0), cp1 = mat4_pt(mvp, p1), cp2 = mat4_pt(mvp, p2);
    double sx0 = (cp0.x * iw0 * 0.5 + 0.5) * 128.0, sy0 = (0.5 - cp0.y * iw0 * 0.5) * 128.0;
    double sx1 = (cp1.x * iw1 * 0.5 + 0.5) * 128.0, sy1 = (0.5 - cp1.y * iw1 * 0.5) * 128.0;
    double sx2 = (cp2.x * iw2 * 0.5 + 0.5) * 128.0, sy2 = (0.5 - cp2.y * iw2 * 0.5) * 128.0;
    double area = edge_fn(sx0, sy0, sx2, sy2, sx1, sy1);
    int min_x = clamp_i((int)floor(min_f(sx0, min_f(sx1, sx2))), 0, 127);
    int max_x = clamp_i((int)floor(max_f(sx0, max_f(sx1, sx2))), 0, 127);
    int min_y = clamp_i((int)floor(min_f(sy0, min_f(sy1, sy2))), 0, 127);
    int max_y = clamp_i((int)floor(max_f(sy0, max_f(sy1, sy2))), 0, 127);
    int ti = st->tri_count;
    if (area <= 1.0e-9 || min_x > max_x || min_y > max_y || ti >= MAX_TRIS) {
        st->culled_tris++;
        return;
    }
    double z0 = cp0.z * iw0, z1 = cp1.z * iw1, z2 = cp2.z * iw2;
    int o = ti * TRI_STRIDE;
    write_vtx(st->tb, o, sx0, sy0, z0, iw0, mat4_pt(md, p0), rot_nrm(v3_at(me->nrm, i0), xf));
    write_vtx(st->tb, o + 10, sx2, sy2, z2, iw2, mat4_pt(md, p2), rot_nrm(v3_at(me->nrm, i2), xf));
    write_vtx(st->tb, o + 20, sx1, sy1, z1, iw1, mat4_pt(md, p1), rot_nrm(v3_at(me->nrm, i1), xf));
    st->tb[o + 30] = 1.0 / area;
    st->tb[o + 31] = min_f(z0, min_f(z1, z2));
    st->tb[o + 32] = me->mat[0];
    st->tb[o + 33] = me->mat[1];
    st->tb[o + 34] = me->mat[2];
    st->tb[o + 35] = me->mat[3];
    st->tb[o + 36] = me->mat[4];
    st->tri_count = ti + 1;
    st->visible_tris++;
    bin_tri(st, ti, min_x / 8, max_x / 8, min_y / 8, max_y / 8);
}

static double pcf_shadow(const double *sb, const double lvp[16], Vec3 wp, double ndotl) {
    Vec3 ls = mat4_pt(lvp, wp);
    double sx = (ls.x * 0.5 + 0.5) * 128.0 - 0.5;
    double sy = (0.5 - ls.y * 0.5) * 128.0 - 0.5;
    if (sx < 0.0 || sx >= 127.0 || sy < 0.0 || sy >= 127.0 || ls.z <= 0.0 || ls.z >= 1.0) {
        return 1.0;
    }
    int ix = clamp_i((int)floor(sx), 0, 126);
    int iy = clamp_i((int)floor(sy), 0, 126);
    double zr = ls.z - max_f(0.004, 0.015 * (1.0 - ndotl));
    int r0 = iy * 128 + ix;
    double s0 = (zr <= sb[r0] ? 1.0 : 0.0) + (zr <= sb[r0 + 1] ? 1.0 : 0.0);
    double s1 = (zr <= sb[r0 + 128] ? 1.0 : 0.0) + (zr <= sb[r0 + 129] ? 1.0 : 0.0);
    return (s0 + s1) * 0.25;
}

static inline uint32_t aces_u8(double x) {
    double xc = max_f(x, 0.0);
    double t = clamp_f(xc * (2.51 * xc + 0.03) / (xc * (2.43 * xc + 0.59) + 0.14), 0.0, 1.0);
    return (uint32_t)clamp_i((int)floor(sqrt(t) * 255.0 + 0.5), 0, 255);
}

static uint32_t shade_pbr(const double *sb, const Light *lt, Vec3 wp, Vec3 wn,
                          const double *b, int o, int *sh_out) {
    double ar = b[o + 32], ag = b[o + 33], ab = b[o + 34], met = b[o + 35], rgh = b[o + 36];
    Vec3 n = vnorm(wn);
    Vec3 v = vnorm(v3(lt->cam.x - wp.x, lt->cam.y - wp.y, lt->cam.z - wp.z));
    Vec3 h = vnorm(v3(v.x + lt->dir.x, v.y + lt->dir.y, v.z + lt->dir.z));
    double ndotv = max_f(vdot(n, v), 1.0e-4);
    double ndotl = max_f(vdot(n, lt->dir), 0.0);
    double ndoth = max_f(vdot(n, h), 0.0);
    double hdotv = clamp_f(vdot(h, v), 0.0, 1.0);
    double a2 = rgh * rgh * (rgh * rgh);
    double k = (rgh + 1.0) * (rgh + 1.0) * 0.125;
    double om = 1.0 - hdotv;
    double dn = ndoth * ndoth * (a2 - 1.0) + 1.0;
    double f5 = om * om * (om * om) * om;
    double d_ggx = a2 / (3.14159265358979323846 * dn * dn + 1.0e-9);
    double g_sm = (ndotv / (ndotv * (1.0 - k) + k)) * (ndotl / (ndotl * (1.0 - k) + k));
    double f0x = 0.04 + (ar - 0.04) * met;
    double f0y = 0.04 + (ag - 0.04) * met;
    double f0z = 0.04 + (ab - 0.04) * met;
    double fx = f0x + (1.0 - f0x) * f5;
    double fy = f0y + (1.0 - f0y) * f5;
    double fz = f0z + (1.0 - f0z) * f5;
    double spec_s = (d_ggx * g_sm) / (4.0 * ndotv * ndotl + 1.0e-6);
    double vis = (ndotl > 0.0) ? pcf_shadow(sb, lt->lvp, wp, ndotl) : 0.0;
    double lit = ndotl * vis;
    double ip = 0.31830988618379067154 * (1.0 - met);
    double amb = 0.10 + 0.10 * clamp_f(n.y * 0.5 + 0.5, 0.0, 1.0);
    double fill = max_f(vdot(n, v3(-0.55, 0.45, -0.70)), 0.0) * 0.22;
    double cr = ((1.0 - fx) * ar * ip + fx * spec_s) * 2.85 * lit + ar * (amb + fill * 0.72);
    double cg = ((1.0 - fy) * ag * ip + fy * spec_s) * 2.75 * lit + ag * (amb + fill * 0.86);
    double cb = ((1.0 - fz) * ab * ip + fz * spec_s) * 2.55 * lit + ab * (amb + fill * 1.12);
    *sh_out = (ndotl > 0.0 && vis < 1.0) ? 1 : 0;
    return aces_u8(cr) * 65536u + aces_u8(cg) * 256u + aces_u8(cb);
}

static inline Vec3 interp3(const double *b, int o, double w0, double w1, double w2, double iw) {
    return v3(
        (w0 * b[o] + w1 * b[o + 10] + w2 * b[o + 20]) * iw,
        (w0 * b[o + 1] + w1 * b[o + 11] + w2 * b[o + 21]) * iw,
        (w0 * b[o + 2] + w1 * b[o + 12] + w2 * b[o + 22]) * iw
    );
}

static void rast_tile_tri(RState *st, const Light *lt, int ti, int tid, int px0, int py0) {
    int o = ti * TRI_STRIDE;
    const double *b = st->tb;
    if (b[o + 31] > st->hiz[tid]) {
        st->hiz_culled++;
        return;
    }
    double x0 = b[o], y0 = b[o + 1], x1 = b[o + 10], y1 = b[o + 11], x2 = b[o + 20], y2 = b[o + 21];
    double inv_a = b[o + 30];
    bool wrote = false;
    for (int p = 0; p < 64; p++) {
        int px = px0 + p % 8, py = py0 + p / 8;
        double cx = (double)px + 0.5, cy = (double)py + 0.5;
        st->pixels_tested++;
        double e0 = edge_fn(x1, y1, x2, y2, cx, cy);
        double e1 = edge_fn(x2, y2, x0, y0, cx, cy);
        double e2 = edge_fn(x0, y0, x1, y1, cx, cy);
        if (e0 >= 0.0 && e1 >= 0.0 && e2 >= 0.0) {
            double w0 = e0 * inv_a, w1 = e1 * inv_a, w2 = e2 * inv_a;
            double z = w0 * b[o + 2] + w1 * b[o + 12] + w2 * b[o + 22];
            int pix = py * 128 + px;
            if (z >= 0.0 && z <= 1.0 && z < st->zb[pix]) {
                double iw = 1.0 / (w0 * b[o + 3] + w1 * b[o + 13] + w2 * b[o + 23]);
                Vec3 wp = interp3(b, o + 4, w0, w1, w2, iw);
                Vec3 wn = interp3(b, o + 7, w0, w1, w2, iw);
                int sf = 0;
                uint32_t rgb = shade_pbr(st->sb, lt, wp, wn, b, o, &sf);
                st->zb[pix] = z;
                st->fb[pix] = rgb;
                st->depth_pass++;
                st->shadowed_px += sf;
                wrote = true;
            }
        }
    }
    if (wrote) {
        double m = 0.0;
        for (int p = 0; p < 64; p++) {
            m = max_f(m, st->zb[(py0 + p / 8) * 128 + px0 + p % 8]);
        }
        st->hiz[tid] = m;
    }
}

static void clear_frame(RState *st) {
    st->tri_count = 0;
    for (int i = 0; i < PIXELS; i++) {
        int y = i / 128;
        st->fb[i] = (uint32_t)((12 + y * 16 / 128) * 65536 + (18 + y * 22 / 128) * 256 + (32 + y * 36 / 128));
        st->zb[i] = 1.0;
        st->sb[i] = 1.0;
        if (i < NUM_TILES) {
            st->hiz[i] = 1.0;
            st->tile_counts[i] = 0;
        }
    }
}

static void hash_frame(RState *st) {
    for (int i = 0; i < PIXELS; i++) {
        st->fb_fnv = fnv_u24(st->fb_fnv, st->fb[i]);
        uint32_t dq = (uint32_t)clamp_i((int)floor(st->zb[i] * 16777215.0 + 0.5), 0, 16777215);
        st->z_fnv = fnv_u24(st->z_fnv, dq);
    }
}

static void run_frame(RState *st, const Mesh ms[6], const double proj[16], const double lvp[16],
                      Vec3 ldir, int f, int frames) {
    double ang = 6.28318530717958647692 * ((double)f / (double)frames);
    Vec3 cam = v3(3.75 * pcos(ang), 1.48 + 0.28 * poly_sin(ang * 2.0), 3.75 * poly_sin(ang));
    double view[16], vp[16];
    mat4_look_at(view, cam, v3(0.0, 0.15, 0.0));
    mat4_mul(vp, proj, view);
    double a1 = ang + 0.55;
    double a2 = ang + 2.6443951023931953;
    double a3 = ang + 4.7387902047863905;
    double y1 = 0.32 + 0.22 * poly_sin(a1 * 2.0);
    double y2 = 0.22 + 0.18 * pcos(a2 * 2.0);
    double y3 = 0.48 - 0.16 * poly_sin(a3);
    double xfs[6][8] = {
        {0.0, 0.42, 0.0, 0.30 * poly_sin(ang), ang * 1.25, 0.78, 0.78, 0.78},
        {1.48 * pcos(a1), y1, 1.48 * poly_sin(a1), a1 * 0.7, a1 * 1.3, 0.54, 0.54, 0.54},
        {1.56 * pcos(a2), y2, 1.56 * poly_sin(a2), a2 * 0.85, 0.0 - a2 * 1.1, 0.48, 0.48, 0.48},
        {1.38 * pcos(a3), y3, 1.38 * poly_sin(a3), 0.0 - a3 * 0.6, a3 * 1.5, 0.44, 0.44, 0.44},
        {0.0, 0.0 - 0.82, 0.0, 0.0, 0.25, 3.8, 0.24, 3.8},
        {0.0 - 2.15 * pcos(ang), 0.38, 0.0 - 2.15 * poly_sin(ang), 0.0, ang, 0.26, 2.2, 3.6},
    };
    clear_frame(st);
    for (int i = 0; i < 6; i++) {
        double md[16], mvp[16];
        mat4_model(md, xfs[i]);
        submit_shadow_mesh(st, &ms[i], lvp, xfs[i]);
        mat4_mul(mvp, vp, md);
        int ntris = ms[i].num_indices / 3;
        for (int t = 0; t < ntris; t++) {
            submit_tri(st, &ms[i], md, mvp, xfs[i], t);
        }
    }
    Light lt;
    for (int i = 0; i < 16; i++) lt.lvp[i] = lvp[i];
    lt.dir = ldir;
    lt.cam = cam;
    for (int tid = 0; tid < NUM_TILES; tid++) {
        int cnt = st->tile_counts[tid];
        int px0 = (tid % 16) * 8, py0 = (tid / 16) * 8;
        for (int k = 0; k < cnt; k++) {
            rast_tile_tri(st, &lt, st->tile_bins[tid * MAX_TILE_TRIS + k], tid, px0, py0);
        }
    }
    hash_frame(st);
}

static int parse_scale(int argc, char **argv) {
    if (argc <= 1 || argv[1][0] == '\0') return 1;
    int64_t acc = 0;
    for (const char *p = argv[1]; *p != '\0'; p++) {
        int d = *p - '0';
        if (d < 0 || d > 9 || acc > 1000000) return 1;
        acc = acc * 10 + d;
    }
    return (acc > 0 && acc <= 1000000) ? (int)acc : 1;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    int frames = scale * 2;
    const double mats[6][5] = {
        {0.95, 0.76, 0.34, 0.90, 0.22},
        {0.18, 0.44, 0.88, 0.05, 0.24},
        {0.88, 0.38, 0.24, 0.85, 0.34},
        {0.16, 0.72, 0.42, 0.12, 0.28},
        {0.62, 0.60, 0.56, 0.02, 0.78},
        {0.36, 0.40, 0.48, 0.25, 0.52},
    };
    Mesh ms[6];
    ms[0] = build_ico(mats[0]);
    for (int i = 1; i < 6; i++) ms[i] = build_cube(mats[i]);
    double pf = 1.0 / 0.62;
    double proj[16] = {
        pf, 0.0, 0.0, 0.0,
        0.0, pf, 0.0, 0.0,
        0.0, 0.0, (0.0 - 24.0) / 23.75, (0.0 - 6.0) / 23.75,
        0.0, 0.0, 0.0 - 1.0, 0.0,
    };
    Vec3 lpos = v3(3.2, 5.4, 2.8);
    Vec3 ldir = vnorm(lpos);
    double lortho[16] = {
        1.0 / 3.4, 0.0, 0.0, 0.0,
        0.0, 1.0 / 3.4, 0.0, 0.0,
        0.0, 0.0, (0.0 - 1.0) / 11.5, (0.0 - 0.5) / 11.5,
        0.0, 0.0, 0.0, 1.0,
    };
    double lview[16], lvp[16];
    mat4_look_at(lview, lpos, v3(0.0, 0.0, 0.0));
    mat4_mul(lvp, lortho, lview);
    RState *st = (RState *)calloc(1, sizeof(RState));
    st->fb_fnv = 0xcbf29ce484222325ULL;
    st->z_fnv = 0xcbf29ce484222325ULL;
    for (int f = 0; f < frames; f++) {
        run_frame(st, ms, proj, lvp, ldir, f, frames);
    }
    printf(
        "render_raster_pbr_shadow scale=%d width=128 height=128 shadow=128x128 tile=8x8 frames=%d tris=140\n"
        "stats shadow_writes=%" PRId64 " visible_tris=%" PRId64 " culled_tris=%" PRId64
        " binned_entries=%" PRId64 " hiz_culled=%" PRId64 " pixels_tested=%" PRId64
        " depth_pass=%" PRId64 " shadowed_px=%" PRId64 "\n"
        "checksum fb_fnv64=%016" PRIx64 " depth_fnv64=%016" PRIx64 "\n",
        scale, frames, st->shadow_writes, st->visible_tris, st->culled_tris,
        st->binned_entries, st->hiz_culled, st->pixels_tested, st->depth_pass,
        st->shadowed_px, st->fb_fnv, st->z_fnv
    );
    free(st);
    for (int i = 0; i < 6; i++) {
        free(ms[i].pos);
        free(ms[i].nrm);
        free(ms[i].idx);
    }
    return 0;
}
