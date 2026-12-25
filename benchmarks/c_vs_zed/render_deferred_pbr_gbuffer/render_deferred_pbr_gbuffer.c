/*
 * Tile-Based Deferred PBR Renderer with G-Buffer & SSAO (C99 Reference).
 *
 * 128x128 8x8-tiled deferred pipeline: perspective triangle binning, 12-channel G-Buffer
 * rasterization (albedo, metallic/roughness, world normal, world position, depth), per-tile
 * AABB point-light culling, 8-tap screen-space ambient occlusion, directional + 6-point
 * Cook-Torrance GGX PBR, ACES tone mapping, lit energy accumulation, and 64-bit FNV-1a hashes.
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define W 128
#define H 128
#define TILE 8
#define TILES_X 16
#define TILES_Y 16
#define NUM_TILES 256
#define MAX_BIN_TRIS 256
#define MAX_TRIS 512
#define GB_STRIDE 12
#define FNV_OFFSET 0xcbf29ce484222325ULL
#define FNV_PRIME 0x00000100000001b3ULL

typedef struct {
    double x, y, z;
} Vec3;

typedef struct {
    double *pos;
    double *nrm;
    int *idx;
    int n_idx;
    double mat[5];
} Mesh;

typedef struct {
    int fb[W * H];
    double gb[W * H * GB_STRIDE];
    double tb[MAX_TRIS * 38];
    int tile_cnt[NUM_TILES];
    int tile_bins[NUM_TILES * MAX_BIN_TRIS];
    int tri_count;
    int64_t visible_tris;
    int64_t culled_tris;
    int64_t binned_entries;
    int64_t gbuf_writes;
    int64_t active_tiles;
    int64_t light_tile_pairs;
    int64_t shaded_px;
    double energy;
    double ao_sum;
    uint64_t fb_hash;
    uint64_t gb_hash;
} DState;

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

static inline double min_f(double a, double b) { return a < b ? a : b; }
static inline double max_f(double a, double b) { return a > b ? a : b; }

static inline double edge_fn(double ax, double ay, double bx, double by, double x, double y) {
    return (bx - ax) * (y - ay) - (by - ay) * (x - ax);
}

static inline Vec3 vnorm(Vec3 v) {
    double l2 = vdot(v, v);
    if (l2 <= 1.0e-18) return v3(0.0, 1.0, 0.0);
    double inv = 1.0 / sqrt(l2);
    return v3(v.x * inv, v.y * inv, v.z * inv);
}

static uint64_t fnv_u24(uint64_t h, int v) {
    for (int k = 0; k < 3; k++) {
        uint64_t b = (uint64_t)((v >> ((2 - k) * 8)) & 255);
        h = (h ^ b) * FNV_PRIME;
    }
    return h;
}

static void fmt4(double v, char *buf, size_t n) {
    double x = v * 10000.0;
    int64_t q = (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5);
    const char *sg = q < 0 ? "-" : "";
    int64_t av = q < 0 ? -q : q;
    snprintf(buf, n, "%s%lld.%lld%lld%lld%lld", sg,
             (long long)(av / 10000),
             (long long)((av / 1000) % 10),
             (long long)((av / 100) % 10),
             (long long)((av / 10) % 10),
             (long long)(av % 10));
}

static double psin(double x_in) {
    const double pi = 3.14159265358979323846;
    const double hp = 1.57079632679489661923;
    double x = x_in;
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
    return psin(x + 1.57079632679489661923);
}

static void mat4_mul(const double *a, const double *b, double *out) {
    for (int i = 0; i < 16; i++) {
        int r = (i / 4) * 4;
        int c = i % 4;
        out[i] = a[r] * b[c] + a[r + 1] * b[4 + c] + a[r + 2] * b[8 + c] + a[r + 3] * b[12 + c];
    }
}

static inline Vec3 mat4_pt(const double *m, Vec3 p) {
    return v3(m[0] * p.x + m[1] * p.y + m[2] * p.z + m[3],
              m[4] * p.x + m[5] * p.y + m[6] * p.z + m[7],
              m[8] * p.x + m[9] * p.y + m[10] * p.z + m[11]);
}

static void mat4_model(const double *xf, double *out) {
    double cx = pcos(xf[3]), snx = psin(xf[3]);
    double cy = pcos(xf[4]), sny = psin(xf[4]);
    double sx = xf[5], sy = xf[6], sz = xf[7];
    out[0] = cy * sx;        out[1] = sny * snx * sy; out[2] = sny * cx * sz; out[3] = xf[0];
    out[4] = 0.0;            out[5] = cx * sy;        out[6] = (0.0 - snx) * sz; out[7] = xf[1];
    out[8] = (0.0 - sny) * sx; out[9] = cy * snx * sy; out[10] = cy * cx * sz; out[11] = xf[2];
    out[12] = 0.0;           out[13] = 0.0;           out[14] = 0.0;          out[15] = 1.0;
}

static Vec3 rot_nrm(Vec3 n, const double *xf) {
    double cx = pcos(xf[3]), snx = psin(xf[3]);
    double cy = pcos(xf[4]), sny = psin(xf[4]);
    double ny1 = n.y * cx - n.z * snx;
    double nz1 = n.y * snx + n.z * cx;
    return vnorm(v3(n.x * cy + nz1 * sny, ny1, nz1 * cy - n.x * sny));
}

static void mat4_look_at(Vec3 eye, Vec3 tgt, double *out) {
    Vec3 f = vnorm(v3(tgt.x - eye.x, tgt.y - eye.y, tgt.z - eye.z));
    Vec3 r = vnorm(vc(f, v3(0.0, 1.0, 0.0)));
    Vec3 u = vc(r, f);
    out[0] = r.x;       out[1] = r.y;       out[2] = r.z;       out[3] = 0.0 - vdot(r, eye);
    out[4] = u.x;       out[5] = u.y;       out[6] = u.z;       out[7] = 0.0 - vdot(u, eye);
    out[8] = 0.0 - f.x; out[9] = 0.0 - f.y; out[10] = 0.0 - f.z; out[11] = vdot(f, eye);
    out[12] = 0.0;      out[13] = 0.0;      out[14] = 0.0;      out[15] = 1.0;
}

static void pv3(double *arr, int *len, Vec3 v) {
    arr[(*len)++] = v.x;
    arr[(*len)++] = v.y;
    arr[(*len)++] = v.z;
}

static Mesh build_ico(const double mat[5]) {
    double ph = (1.0 + sqrt(5.0)) * 0.5;
    double bx[12] = {-1.0, 1.0, -1.0, 1.0, 0.0, 0.0, 0.0, 0.0, ph, ph, 0.0 - ph, 0.0 - ph};
    double by[12] = {ph, ph, 0.0 - ph, 0.0 - ph, -1.0, 1.0, -1.0, 1.0, 0.0, 0.0, 0.0, 0.0};
    double bz[12] = {0.0, 0.0, 0.0, 0.0, ph, ph, 0.0 - ph, 0.0 - ph, -1.0, 1.0, -1.0, 1.0};
    int fa[20] = {0, 0, 0, 0, 0, 1, 5, 11, 10, 7, 3, 3, 3, 3, 3, 4, 2, 6, 8, 9};
    int fb[20] = {11, 5, 1, 7, 10, 5, 11, 10, 7, 1, 9, 4, 2, 6, 8, 9, 4, 2, 6, 8};
    int fc[20] = {5, 1, 7, 10, 11, 9, 4, 2, 6, 8, 4, 2, 6, 8, 9, 5, 11, 10, 7, 1};
    Mesh m;
    m.pos = (double *)malloc(20 * 6 * 3 * sizeof(double));
    m.nrm = m.pos;
    m.idx = (int *)malloc(20 * 12 * sizeof(int));
    m.n_idx = 20 * 12;
    for (int i = 0; i < 5; i++) m.mat[i] = mat[i];
    int pl = 0, il = 0;
    for (int f = 0; f < 20; f++) {
        int ia = fa[f], ib = fb[f], ic = fc[f], bv = f * 6;
        Vec3 a = vnorm(v3(bx[ia], by[ia], bz[ia]));
        Vec3 b = vnorm(v3(bx[ib], by[ib], bz[ib]));
        Vec3 c = vnorm(v3(bx[ic], by[ic], bz[ic]));
        Vec3 ab = vnorm(v3(a.x + b.x, a.y + b.y, a.z + b.z));
        Vec3 bc = vnorm(v3(b.x + c.x, b.y + c.y, b.z + c.z));
        Vec3 ca = vnorm(v3(c.x + a.x, c.y + a.y, c.z + a.z));
        pv3(m.pos, &pl, a); pv3(m.pos, &pl, b); pv3(m.pos, &pl, c);
        pv3(m.pos, &pl, ab); pv3(m.pos, &pl, bc); pv3(m.pos, &pl, ca);
        int tris[12] = {bv, bv + 3, bv + 5, bv + 3, bv + 1, bv + 4,
                        bv + 5, bv + 4, bv + 2, bv + 3, bv + 4, bv + 5};
        for (int k = 0; k < 12; k++) m.idx[il++] = tris[k];
    }
    return m;
}

static Mesh build_cube(const double mat[5]) {
    double nf[18] = {0.0, 0.0, 1.0, 0.0, 0.0, -1.0, 1.0, 0.0, 0.0,
                     -1.0, 0.0, 0.0, 0.0, 1.0, 0.0, 0.0, -1.0, 0.0};
    double tf[24] = {1.0, 0.0, 1.0, 0.0, -1.0, 0.0, 1.0, 0.0, 0.0, -1.0, 1.0, 0.0,
                     0.0, 1.0, 1.0, 0.0, 1.0, 0.0, 0.0, -1.0, 1.0, 0.0, 0.0, 1.0};
    Mesh m;
    m.pos = (double *)malloc(6 * 4 * 3 * sizeof(double));
    m.nrm = (double *)malloc(6 * 4 * 3 * sizeof(double));
    m.idx = (int *)malloc(6 * 6 * sizeof(int));
    m.n_idx = 6 * 6;
    for (int i = 0; i < 5; i++) m.mat[i] = mat[i];
    int pl = 0, nl = 0, il = 0;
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
        pv3(m.pos, &pl, p0); pv3(m.pos, &pl, p1); pv3(m.pos, &pl, p2); pv3(m.pos, &pl, p3);
        pv3(m.nrm, &nl, n); pv3(m.nrm, &nl, n); pv3(m.nrm, &nl, n); pv3(m.nrm, &nl, n);
        int tris[6] = {bv, bv + 1, bv + 2, bv, bv + 2, bv + 3};
        for (int k = 0; k < 6; k++) m.idx[il++] = tris[k];
    }
    return m;
}

static void write_vtx(double *tb, int o, double sx, double sy, double z, double iw, Vec3 wp, Vec3 wn) {
    tb[o] = sx; tb[o + 1] = sy; tb[o + 2] = z; tb[o + 3] = iw;
    tb[o + 4] = wp.x * iw; tb[o + 5] = wp.y * iw; tb[o + 6] = wp.z * iw;
    tb[o + 7] = wn.x * iw; tb[o + 8] = wn.y * iw; tb[o + 9] = wn.z * iw;
}

static inline int trej(double ax, double ay, double bx, double by, double x0, double y0) {
    double cx = (by - ay < 0.0) ? (x0 + 8.0) : x0;
    double cy = (bx - ax > 0.0) ? (y0 + 8.0) : y0;
    return edge_fn(ax, ay, bx, by, cx, cy) < 0.0;
}

static void submit_tri(DState *st, const Mesh *me, const double *md, const double *mvp,
                       const double *xf, int t) {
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
    int ti = st->tri_count;
    int min_x = clamp_i((int)floor(min_f(sx0, min_f(sx1, sx2))), 0, 127);
    int max_x = clamp_i((int)floor(max_f(sx0, max_f(sx1, sx2))), 0, 127);
    int min_y = clamp_i((int)floor(min_f(sy0, min_f(sy1, sy2))), 0, 127);
    int max_y = clamp_i((int)floor(max_f(sy0, max_f(sy1, sy2))), 0, 127);
    if (area <= 1.0e-9 || min_x > max_x || min_y > max_y || ti >= MAX_TRIS) {
        st->culled_tris++;
        return;
    }
    double z0 = cp0.z * iw0, z1 = cp1.z * iw1, z2 = cp2.z * iw2;
    int o = ti * 38;
    write_vtx(st->tb, o, sx0, sy0, z0, iw0, mat4_pt(md, p0), rot_nrm(v3_at(me->nrm, i0), xf));
    write_vtx(st->tb, o + 10, sx2, sy2, z2, iw2, mat4_pt(md, p2), rot_nrm(v3_at(me->nrm, i2), xf));
    write_vtx(st->tb, o + 20, sx1, sy1, z1, iw1, mat4_pt(md, p1), rot_nrm(v3_at(me->nrm, i1), xf));
    st->tb[o + 30] = 1.0 / area;
    st->tb[o + 31] = me->mat[0]; st->tb[o + 32] = me->mat[1];
    st->tb[o + 33] = me->mat[2]; st->tb[o + 34] = me->mat[3]; st->tb[o + 35] = me->mat[4];
    st->tri_count = ti + 1;
    st->visible_tris++;
    int tx0 = min_x / 8, ty0 = min_y / 8;
    int tw = max_x / 8 - tx0 + 1, th = max_y / 8 - ty0 + 1;
    for (int k = 0; k < tw * th; k++) {
        int tx = tx0 + k % tw, ty = ty0 + k / tw;
        double fx = (double)(tx * 8), fy = (double)(ty * 8);
        if (!trej(sx2, sy2, sx1, sy1, fx, fy) && !trej(sx1, sy1, sx0, sy0, fx, fy) &&
            !trej(sx0, sy0, sx2, sy2, fx, fy)) {
            int tid = ty * 16 + tx;
            int cnt = st->tile_cnt[tid];
            if (cnt < MAX_BIN_TRIS) {
                st->tile_bins[tid * MAX_BIN_TRIS + cnt] = ti;
                st->tile_cnt[tid] = cnt + 1;
                st->binned_entries++;
            }
        }
    }
}

static inline Vec3 interp3(const double *b, int o, double w0, double w1, double w2, double iw) {
    return v3((w0 * b[o] + w1 * b[o + 10] + w2 * b[o + 20]) * iw,
              (w0 * b[o + 1] + w1 * b[o + 11] + w2 * b[o + 21]) * iw,
              (w0 * b[o + 2] + w1 * b[o + 12] + w2 * b[o + 22]) * iw);
}

static void rast_gbuf_tri(DState *st, int ti, int px0, int py0) {
    int o = ti * 38;
    const double *b = st->tb;
    double x0 = b[o], y0 = b[o + 1], x1 = b[o + 10], y1 = b[o + 11];
    double x2 = b[o + 20], y2 = b[o + 21], inv_a = b[o + 30];
    double ar = b[o + 31], ag = b[o + 32], ab = b[o + 33], met = b[o + 34], rgh = b[o + 35];
    for (int p = 0; p < 64; p++) {
        int px = px0 + p % 8, py = py0 + p / 8;
        double cx = (double)px + 0.5, cy = (double)py + 0.5;
        double e0 = edge_fn(x1, y1, x2, y2, cx, cy);
        double e1 = edge_fn(x2, y2, x0, y0, cx, cy);
        double e2 = edge_fn(x0, y0, x1, y1, cx, cy);
        if (e0 >= 0.0 && e1 >= 0.0 && e2 >= 0.0) {
            double w0 = e0 * inv_a, w1 = e1 * inv_a, w2 = e2 * inv_a;
            double z = w0 * b[o + 2] + w1 * b[o + 12] + w2 * b[o + 22];
            int go = (py * 128 + px) * 12;
            if (z >= 0.0 && z <= 1.0 && z < st->gb[go + 11]) {
                double iw = 1.0 / (w0 * b[o + 3] + w1 * b[o + 13] + w2 * b[o + 23]);
                Vec3 wp = interp3(b, o + 4, w0, w1, w2, iw);
                Vec3 wn = vnorm(interp3(b, o + 7, w0, w1, w2, iw));
                st->gb[go] = ar; st->gb[go + 1] = ag; st->gb[go + 2] = ab;
                st->gb[go + 3] = met; st->gb[go + 4] = rgh;
                st->gb[go + 5] = wn.x; st->gb[go + 6] = wn.y; st->gb[go + 7] = wn.z;
                st->gb[go + 8] = wp.x; st->gb[go + 9] = wp.y; st->gb[go + 10] = wp.z;
                st->gb[go + 11] = z;
                st->gbuf_writes++;
            }
        }
    }
}

static Vec3 eval_pbr(Vec3 n, Vec3 v, Vec3 l, Vec3 rad, Vec3 alb, double met, double rgh) {
    double ndotl = max_f(vdot(n, l), 0.0);
    if (ndotl <= 0.0) return v3(0.0, 0.0, 0.0);
    Vec3 h = vnorm(v3(v.x + l.x, v.y + l.y, v.z + l.z));
    double ndotv = max_f(vdot(n, v), 1.0e-4);
    double ndoth = max_f(vdot(n, h), 0.0);
    double a2 = rgh * rgh * (rgh * rgh);
    double k = (rgh + 1.0) * (rgh + 1.0) * 0.125;
    double dn = ndoth * ndoth * (a2 - 1.0) + 1.0;
    double om = 1.0 - clamp_f(vdot(h, v), 0.0, 1.0);
    double f5 = om * om * (om * om) * om;
    double d_ggx = a2 / (3.14159265358979323846 * dn * dn + 1.0e-9);
    double g_sm = ndotv / (ndotv * (1.0 - k) + k) * (ndotl / (ndotl * (1.0 - k) + k));
    double fx = 0.04 + (alb.x - 0.04) * met + (1.0 - (0.04 + (alb.x - 0.04) * met)) * f5;
    double fy = 0.04 + (alb.y - 0.04) * met + (1.0 - (0.04 + (alb.y - 0.04) * met)) * f5;
    double fz = 0.04 + (alb.z - 0.04) * met + (1.0 - (0.04 + (alb.z - 0.04) * met)) * f5;
    double sp = d_ggx * g_sm / (4.0 * ndotv * ndotl + 1.0e-6);
    double ip = 0.31830988618379067154 * (1.0 - met);
    return v3(((1.0 - fx) * alb.x * ip + fx * sp) * rad.x * ndotl,
              ((1.0 - fy) * alb.y * ip + fy * sp) * rad.y * ndotl,
              ((1.0 - fz) * alb.z * ip + fz * sp) * rad.z * ndotl);
}

static double compute_ssao(const double *gb, int px, int py, Vec3 wp, Vec3 n) {
    static const int odx[16] = {2, 0, -2, 0, 4, -4, -4, 4, 1, -2, -1, 2, 5, -2, -5, 2};
    static const int ody[16] = {0, 2, 0, -2, 4, 4, -4, -4, 2, 1, -2, -1, 2, 5, -2, -5};
    double acc = 0.0;
    for (int s = 0; s < 8; s++) {
        int k = ((px + py * 3) & 1) * 8 + s;
        int nx = clamp_i(px + odx[k], 0, 127);
        int ny = clamp_i(py + ody[k], 0, 127);
        int ngo = (ny * 128 + nx) * 12;
        if (gb[ngo + 11] < 1.0) {
            double dx = gb[ngo + 8] - wp.x;
            double dy = gb[ngo + 9] - wp.y;
            double dz = gb[ngo + 10] - wp.z;
            double d2 = dx * dx + dy * dy + dz * dz;
            if (d2 > 1.0e-6 && d2 < 2.25) {
                double d = sqrt(d2);
                double nd = (n.x * dx + n.y * dy + n.z * dz) / d;
                if (nd > 0.05) acc += (nd - 0.05) * (1.0 - d / 1.5);
            }
        }
    }
    return clamp_f(1.0 - acc * 0.45, 0.20, 1.0);
}

static inline int aces_u8(double x) {
    double xc = max_f(x, 0.0);
    double t = clamp_f(xc * (2.51 * xc + 0.03) / (xc * (2.43 * xc + 0.59) + 0.14), 0.0, 1.0);
    return clamp_i((int)floor(sqrt(t) * 255.0 + 0.5), 0, 255);
}

static void shade_tile(DState *st, Vec3 cam, Vec3 sdir, const double *pts, int px0, int py0) {
    int cnt = 0;
    Vec3 mn = v3(1.0e9, 1.0e9, 1.0e9), mx = v3(-1.0e9, -1.0e9, -1.0e9);
    for (int p = 0; p < 64; p++) {
        int go = ((py0 + p / 8) * 128 + (px0 + p % 8)) * 12;
        if (st->gb[go + 11] < 1.0) {
            double wx = st->gb[go + 8], wy = st->gb[go + 9], wz = st->gb[go + 10];
            cnt++;
            mn = v3(min_f(mn.x, wx), min_f(mn.y, wy), min_f(mn.z, wz));
            mx = v3(max_f(mx.x, wx), max_f(mx.y, wy), max_f(mx.z, wz));
        }
    }
    if (cnt == 0) return;
    int lmask = 0, lcnt = 0;
    for (int l = 0; l < 6; l++) {
        int lo = l * 7;
        double lx = pts[lo], ly = pts[lo + 1], lz = pts[lo + 2], lr = pts[lo + 6];
        double dx = clamp_f(lx, mn.x, mx.x) - lx;
        double dy = clamp_f(ly, mn.y, mx.y) - ly;
        double dz = clamp_f(lz, mn.z, mx.z) - lz;
        if (dx * dx + dy * dy + dz * dz <= lr * lr) {
            lmask += (1 << l);
            lcnt++;
        }
    }
    for (int p = 0; p < 64; p++) {
        int px = px0 + p % 8, py = py0 + p / 8;
        int pix = py * 128 + px, go = pix * 12;
        if (st->gb[go + 11] < 1.0) {
            Vec3 alb = v3(st->gb[go], st->gb[go + 1], st->gb[go + 2]);
            double met = st->gb[go + 3], rgh = st->gb[go + 4];
            Vec3 n = v3(st->gb[go + 5], st->gb[go + 6], st->gb[go + 7]);
            Vec3 wp = v3(st->gb[go + 8], st->gb[go + 9], st->gb[go + 10]);
            Vec3 v = vnorm(v3(cam.x - wp.x, cam.y - wp.y, cam.z - wp.z));
            double ao = compute_ssao(st->gb, px, py, wp, n);
            Vec3 sun = eval_pbr(n, v, sdir, v3(2.40, 2.28, 2.05), alb, met, rgh);
            double amb = (0.10 + 0.12 * clamp_f(n.y * 0.5 + 0.5, 0.0, 1.0)) * ao;
            Vec3 c = v3(sun.x + alb.x * amb, sun.y + alb.y * amb, sun.z + alb.z * amb);
            for (int l = 0; l < 6; l++) {
                if (((lmask >> l) & 1) != 0) {
                    int lo = l * 7;
                    double dx = pts[lo] - wp.x, dy = pts[lo + 1] - wp.y, dz = pts[lo + 2] - wp.z;
                    double lr = pts[lo + 6];
                    double d2 = dx * dx + dy * dy + dz * dz;
                    if (d2 > 1.0e-8 && d2 < lr * lr) {
                        double inv_d = 1.0 / sqrt(d2);
                        double wf = clamp_f(1.0 - d2 / (lr * lr), 0.0, 1.0);
                        double att = wf * wf / (d2 + 0.18);
                        Vec3 rad = v3(pts[lo + 3] * att, pts[lo + 4] * att, pts[lo + 5] * att);
                        Vec3 pl = eval_pbr(n, v, v3(dx * inv_d, dy * inv_d, dz * inv_d), rad, alb, met, rgh);
                        c = v3(c.x + pl.x, c.y + pl.y, c.z + pl.z);
                    }
                }
            }
            st->fb[pix] = aces_u8(c.x) * 65536 + aces_u8(c.y) * 256 + aces_u8(c.z);
            st->energy = ((st->energy + c.x) + c.y) + c.z;
            st->ao_sum += ao;
            st->shaded_px++;
        }
    }
    st->active_tiles++;
    st->light_tile_pairs += lcnt;
}

static void run_frame(DState *st, const Mesh ms[6], const double proj[16], Vec3 sdir, int f, int frames) {
    double ang = (double)f * 6.28318530717958647692 / (double)frames + 0.35;
    Vec3 cam = v3(3.45 * pcos(ang), 1.85 + 0.32 * psin(ang * 2.0), 3.45 * psin(ang));
    double view[16], vp[16];
    mat4_look_at(cam, v3(0.0, 0.20, 0.0), view);
    mat4_mul(proj, view, vp);
    double a1 = ang * 0.9 + 0.6, a2 = ang * 0.9 + 2.7, a3 = ang * 0.9 + 4.8;
    double y1 = 0.15 + 0.22 * psin(a1 * 2.0);
    double y2 = 0.22 + 0.20 * psin(a2 * 2.0);
    double y3 = 0.10 + 0.24 * psin(a3 * 2.0);
    double xfs[6][8] = {
        {0.0, 0.42, 0.0, 0.30 * psin(ang), ang * 1.25, 0.78, 0.78, 0.78},
        {1.48 * pcos(a1), y1, 1.48 * psin(a1), a1 * 0.7, a1 * 1.3, 0.54, 0.54, 0.54},
        {1.56 * pcos(a2), y2, 1.56 * psin(a2), a2 * 0.85, 0.0 - a2 * 1.1, 0.48, 0.48, 0.48},
        {1.38 * pcos(a3), y3, 1.38 * psin(a3), 0.0 - a3 * 0.6, a3 * 1.5, 0.44, 0.44, 0.44},
        {0.0, 0.0 - 0.82, 0.0, 0.0, 0.25, 3.8, 0.24, 3.8},
        {0.0 - 2.15 * pcos(ang), 0.38, 0.0 - 2.15 * psin(ang), 0.0, ang, 0.26, 2.2, 3.6},
    };
    st->tri_count = 0;
    for (int i = 0; i < W * H; i++) {
        int py = i / 128;
        st->fb[i] = (14 + py / 7) * 65536 + (18 + py / 5) * 256 + (28 + py / 3);
        st->gb[i * 12 + 11] = 1.0;
        if (i < NUM_TILES) st->tile_cnt[i] = 0;
    }
    for (int i = 0; i < 6; i++) {
        double md[16], mvp[16];
        mat4_model(xfs[i], md);
        mat4_mul(vp, md, mvp);
        for (int t = 0; t < ms[i].n_idx / 3; t++) {
            submit_tri(st, &ms[i], md, mvp, xfs[i], t);
        }
    }
    for (int tid = 0; tid < NUM_TILES; tid++) {
        int cnt = st->tile_cnt[tid];
        int px0 = (tid % 16) * 8, py0 = (tid / 16) * 8;
        for (int k = 0; k < cnt; k++) {
            rast_gbuf_tri(st, st->tile_bins[tid * MAX_BIN_TRIS + k], px0, py0);
        }
    }
    static const double lc[18] = {
        3.6, 1.3, 0.7, 0.8, 2.4, 3.8, 1.4, 3.5, 1.2,
        3.2, 0.9, 2.8, 3.4, 2.8, 0.9, 1.0, 3.1, 3.0,
    };
    double pts[42];
    for (int l = 0; l < 6; l++) {
        double a = (l < 3) ? (ang * 1.4 + (double)l * 2.0943951023931953)
                           : (0.0 - ang * 1.1 + 0.5 + (double)(l - 3) * 2.0943951023931953);
        double ro = (l < 3) ? 1.75 : 2.35;
        double lr = (l < 3) ? 2.6 : 2.4;
        double ly = (l < 3) ? (1.05 + 0.30 * psin(a * 2.0)) : (0.15 + 0.25 * psin(a));
        pts[l * 7] = ro * pcos(a);
        pts[l * 7 + 1] = ly;
        pts[l * 7 + 2] = ro * psin(a);
        pts[l * 7 + 3] = lc[l * 3];
        pts[l * 7 + 4] = lc[l * 3 + 1];
        pts[l * 7 + 5] = lc[l * 3 + 2];
        pts[l * 7 + 6] = lr;
    }
    for (int tid = 0; tid < NUM_TILES; tid++) {
        shade_tile(st, cam, sdir, pts, (tid % 16) * 8, (tid / 16) * 8);
    }
    for (int i = 0; i < W * H; i++) {
        st->fb_hash = fnv_u24(st->fb_hash, st->fb[i]);
        int dq = clamp_i((int)floor(st->gb[i * 12 + 11] * 16777215.0 + 0.5), 0, 16777215);
        st->gb_hash = fnv_u24(st->gb_hash, dq);
    }
}

static int parse_scale(int argc, char **argv) {
    if (argc <= 1) return 1;
    const char *s = argv[1];
    if (!s[0]) return 1;
    int64_t a = 0;
    for (int i = 0; s[i]; i++) {
        int d = (unsigned char)s[i] - 48;
        if (d < 0 || d > 9 || a > 1000000) return 1;
        a = a * 10 + d;
    }
    return (a > 0 && a <= 1000000) ? (int)a : 1;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    int frames = scale * 2;
    double pf = 1.0 / 0.62;
    Vec3 sdir = vnorm(v3(3.2, 5.4, 2.8));
    double mats[6][5] = {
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
    double proj[16] = {
        pf, 0.0, 0.0, 0.0, 0.0, pf, 0.0, 0.0,
        0.0, 0.0, (0.0 - 24.0) / 23.75, (0.0 - 6.0) / 23.75, 0.0, 0.0, 0.0 - 1.0, 0.0,
    };
    DState *st = (DState *)calloc(1, sizeof(DState));
    st->fb_hash = FNV_OFFSET;
    st->gb_hash = FNV_OFFSET;
    for (int f = 0; f < frames; f++) {
        run_frame(st, ms, proj, sdir, f, frames);
    }
    double avg_ao = st->shaded_px > 0 ? st->ao_sum / (double)st->shaded_px : 0.0;
    char ao_s[64], en_s[64];
    fmt4(avg_ao, ao_s, sizeof(ao_s));
    fmt4(st->energy, en_s, sizeof(en_s));
    printf("render_deferred_pbr_gbuffer scale=%d width=128 height=128 tile=8x8 frames=%d tris=140 point_lights=6\n",
           scale, frames);
    printf("stats visible_tris=%lld culled_tris=%lld binned_entries=%lld gbuf_writes=%lld"
           " active_tiles=%lld light_tile_pairs=%lld shaded_px=%lld avg_ao=%s\n",
           (long long)st->visible_tris, (long long)st->culled_tris, (long long)st->binned_entries,
           (long long)st->gbuf_writes, (long long)st->active_tiles, (long long)st->light_tile_pairs,
           (long long)st->shaded_px, ao_s);
    printf("energy lit_energy=%s checksum fb_fnv64=%016llx gbuf_fnv64=%016llx\n",
           en_s, (unsigned long long)st->fb_hash, (unsigned long long)st->gb_hash);
    free(ms[0].pos);
    free(ms[0].idx);
    for (int i = 1; i < 6; i++) {
        free(ms[i].pos);
        free(ms[i].nrm);
        free(ms[i].idx);
    }
    free(st);
    return 0;
}
