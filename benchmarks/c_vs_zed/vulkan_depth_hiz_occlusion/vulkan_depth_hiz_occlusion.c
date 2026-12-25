/*
 * Deterministic Vulkan-Style Hierarchical-Z (Hi-Z) Depth Buffer Pyramid Build
 * and Conservative Screen-Space AABB Occlusion Culling (C99 Reference).
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define RES 256
#define NUM_MIPS 9
#define PYR_LEN 87381
#define MAX_VTX 512
#define MAX_TRIS 512
#define N_BOXES 4096

static const double PI_V = 3.14159265358979323846;
static const double TWO_PI_V = 6.28318530717958647692;
static const double HALF_PI_V = 1.57079632679489661923;
static const double INV_TWO_PI_V = 0.15915494309189533577;
static const double NEAR_Z = 0.25;
static const double FAR_Z = 40.0;
static const double HIZ_EPS = 1.0e-5;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

typedef struct {
    double ex, ey, ez;
    double rx, ry, rz;
    double ux, uy, uz;
    double fx, fy, fz;
    double fscale;
    double z_a;
    double z_b;
} Cam;

typedef struct {
    double pos[MAX_VTX * 3];
    int idx[MAX_TRIS * 3];
    int n_vtx;
    int n_tris;
} Mesh;

typedef struct {
    int64_t fc;
    int64_t nv;
    int64_t hc;
    int64_t hrc;
    int64_t hv;
    int64_t hs;
    Hash64 vh;
} CullStats;

static double min2(double a, double b) { return a < b ? a : b; }
static double max2(double a, double b) { return a > b ? a : b; }

static double clamp_f(double v, double lo, double hi) {
    return v < lo ? lo : (v > hi ? hi : v);
}

static int clamp_i(int v, int lo, int hi) {
    return v < lo ? lo : (v > hi ? hi : v);
}

static int max_i(int a, int b) { return a > b ? a : b; }

static int64_t round_i64(double v) {
    if (!isfinite(v)) return 0;
    return (int64_t)(v >= 0.0 ? v + 0.5 : v - 0.5);
}

static int floor_i(double v) {
    if (!isfinite(v)) return 0;
    int64_t iv = (int64_t)v;
    return (v < (double)iv) ? (int)(iv - 1) : (int)iv;
}

static int ceil_log2(int n) {
    int lvl = 0;
    int p = 1;
    while (p < n && lvl < 8) {
        p = p * 2;
        lvl = lvl + 1;
    }
    return lvl;
}

static int mip_off(int lvl) {
    int off = 0;
    int dim = RES;
    for (int i = 0; i < lvl; i++) {
        off += dim * dim;
        dim >>= 1;
    }
    return off;
}

static double sin_a(double x) {
    double p = (x + PI_V) * INV_TWO_PI_V + 1024.0;
    int64_t k = isfinite(p) ? (int64_t)p : 1024;
    double r = x - (double)(k - 1024) * TWO_PI_V;
    if (r > HALF_PI_V) {
        r = PI_V - r;
    } else if (r < -HALF_PI_V) {
        r = -PI_V - r;
    }
    double r2 = r * r;
    double c = 0.008333333333333333 - r2 * 0.0001984126984126984;
    return r * (1.0 - r2 * (0.16666666666666666 - r2 * c));
}

static double cos_a(double x) { return sin_a(x + HALF_PI_V); }

static Hash64 fnv64_i64(Hash64 h, int64_t v) {
    uint32_t hi = h.hi;
    uint32_t lo = h.lo;
    for (int k = 0; k < 8; k++) {
        uint64_t x = (uint64_t)(lo ^ (uint32_t)(((uint64_t)v >> (k * 8)) & 255ULL));
        uint64_t p = x * 435ULL;
        uint64_t nhi = ((uint64_t)hi * 435ULL + (x & 16777215ULL) * 256ULL + (p >> 32)) & 0xFFFFFFFFULL;
        hi = (uint32_t)nhi;
        lo = (uint32_t)(p & 0xFFFFFFFFULL);
    }
    Hash64 out = {hi, lo};
    return out;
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

static void push_vtx(Mesh *m, double x, double y, double z) {
    int i = m->n_vtx * 3;
    m->pos[i + 0] = x;
    m->pos[i + 1] = y;
    m->pos[i + 2] = z;
    m->n_vtx++;
}

static void push_tri(Mesh *m, int a, int b, int c) {
    int i = m->n_tris * 3;
    m->idx[i + 0] = a;
    m->idx[i + 1] = b;
    m->idx[i + 2] = c;
    m->n_tris++;
}

static void add_box(Mesh *m, double x0, double y0, double z0, double x1, double y1, double z1) {
    int b = m->n_vtx;
    push_vtx(m, x0, y0, z0);
    push_vtx(m, x1, y0, z0);
    push_vtx(m, x1, y1, z0);
    push_vtx(m, x0, y1, z0);
    push_vtx(m, x0, y0, z1);
    push_vtx(m, x1, y0, z1);
    push_vtx(m, x1, y1, z1);
    push_vtx(m, x0, y1, z1);
    /* 6 faces (12 triangles, outward CCW) */
    push_tri(m, b + 0, b + 2, b + 1);
    push_tri(m, b + 0, b + 3, b + 2);
    push_tri(m, b + 4, b + 5, b + 6);
    push_tri(m, b + 4, b + 6, b + 7);
    push_tri(m, b + 0, b + 4, b + 7);
    push_tri(m, b + 0, b + 7, b + 3);
    push_tri(m, b + 1, b + 2, b + 6);
    push_tri(m, b + 1, b + 6, b + 5);
    push_tri(m, b + 3, b + 7, b + 6);
    push_tri(m, b + 3, b + 6, b + 2);
    push_tri(m, b + 0, b + 1, b + 5);
    push_tri(m, b + 0, b + 5, b + 4);
}

static void build_occluders(Mesh *m) {
    /* Ground slab + central citadel keep */
    add_box(m, -8.5, -0.4, -8.5, 8.5, 0.0, 8.5);
    add_box(m, -1.5, 0.0, -1.5, 1.5, 3.4, 1.5);
    /* Outer curtain walls with gates */
    add_box(m, -5.2, 0.0, -5.2, -1.0, 2.2, -4.6);
    add_box(m, 1.0, 0.0, -5.2, 5.2, 2.2, -4.6);
    add_box(m, -5.2, 0.0, 4.6, -1.0, 2.2, 5.2);
    add_box(m, 1.0, 0.0, 4.6, 5.2, 2.2, 5.2);
    add_box(m, -5.2, 0.0, -4.6, -4.6, 2.2, -0.9);
    add_box(m, -5.2, 0.0, 0.9, -4.6, 2.2, 4.6);
    add_box(m, 4.6, 0.0, -4.6, 5.2, 2.2, -0.9);
    add_box(m, 4.6, 0.0, 0.9, 5.2, 2.2, 4.6);
    /* 8 perimeter towers */
    for (int i = 0; i < 8; i++) {
        double a = (double)i * (TWO_PI_V * 0.125) + 0.39269908169872414;
        double rad = (i % 2 == 0) ? 5.1 : 3.3;
        double cx = rad * cos_a(a);
        double cz = rad * sin_a(a);
        double h = (i % 2 == 0) ? 3.1 : 2.5;
        double hw = (i % 2 == 0) ? 0.65 : 0.55;
        add_box(m, cx - hw, 0.0, cz - hw, cx + hw, h, cz + hw);
    }
    /* 6 interior baffle walls */
    for (int i = 0; i < 6; i++) {
        double a = (double)i * (TWO_PI_V / 6.0) + 0.18;
        double cx = 2.65 * cos_a(a);
        double cz = 2.65 * sin_a(a);
        double hx = (i % 2 == 0) ? 0.85 : 0.25;
        double hz = (i % 2 == 0) ? 0.25 : 0.85;
        add_box(m, cx - hx, 0.0, cz - hz, cx + hx, 1.85, cz + hz);
    }
}

static uint32_t lcg_next(uint32_t s) {
    return (uint32_t)((((uint64_t)s * 1664525ULL) + 1013904223ULL) & 0xFFFFFFFFULL);
}

static void build_boxes(double *boxes) {
    uint32_t s = 0x13579BDFU;
    for (int i = 0; i < N_BOXES; i++) {
        s = lcg_next(s);
        double u0 = (double)(s & 65535U) / 65535.0;
        s = lcg_next(s);
        double u1 = (double)(s & 65535U) / 65535.0;
        s = lcg_next(s);
        double u2 = (double)(s & 65535U) / 65535.0;
        s = lcg_next(s);
        double u3 = (double)(s & 65535U) / 65535.0;
        s = lcg_next(s);
        double u4 = (double)(s & 65535U) / 65535.0;
        double cx = (u0 - 0.5) * 14.5;
        double cz = (u1 - 0.5) * 14.5;
        double cy = 0.12 + u2 * 3.3;
        double hx = 0.08 + u3 * 0.34;
        double hy = 0.08 + u4 * 0.36;
        double hz = 0.08 + ((u3 + u4) * 0.5) * 0.34;
        int o = i * 6;
        boxes[o + 0] = cx - hx;
        boxes[o + 1] = cy - hy;
        boxes[o + 2] = cz - hz;
        boxes[o + 3] = cx + hx;
        boxes[o + 4] = cy + hy;
        boxes[o + 5] = cz + hz;
    }
}

static Cam make_cam(int frame) {
    double t = (double)frame * 0.27 + 0.35;
    double yaw = t * 0.65;
    double pitch = 0.26 + 0.08 * sin_a(t * 0.9);
    double dist = 8.4 + 1.1 * cos_a(t * 0.7);
    double cy = cos_a(yaw);
    double sy = sin_a(yaw);
    double cp = cos_a(pitch);
    double sp = sin_a(pitch);
    Cam c;
    c.fx = -sy * cp;
    c.fy = -sp;
    c.fz = -cy * cp;
    c.rx = cy;
    c.ry = 0.0;
    c.rz = -sy;
    c.ux = -sy * sp;
    c.uy = cp;
    c.uz = -cy * sp;
    c.ex = -c.fx * dist;
    c.ey = 1.15 - c.fy * dist;
    c.ez = -c.fz * dist;
    c.fscale = 1.45;
    c.z_a = FAR_Z / (FAR_Z - NEAR_Z);
    c.z_b = -(NEAR_Z * FAR_Z) / (FAR_Z - NEAR_Z);
    return c;
}

static void proj_pt(const Cam *c, double px, double py, double pz,
                    double *cx, double *cy, double *cz, double *cw) {
    double dx = px - c->ex;
    double dy = py - c->ey;
    double dz = pz - c->ez;
    double vx = dx * c->rx + dy * c->ry + dz * c->rz;
    double vy = dx * c->ux + dy * c->uy + dz * c->uz;
    double vz = dx * c->fx + dy * c->fy + dz * c->fz;
    *cx = vx * c->fscale;
    *cy = -vy * c->fscale;
    *cz = vz * c->z_a + c->z_b;
    *cw = vz;
}

static int64_t rast_tri_depth(double x0, double y0, double z0,
                              double x1, double y1, double z1,
                              double x2, double y2, double z2,
                              double *hiz) {
    double area = (x1 - x0) * (y2 - y0) - (y1 - y0) * (x2 - x0);
    if (area <= 1.0e-6 && area >= -1.0e-6) return 0;
    double ax = x0, ay = y0, az = z0;
    double bx = x1, by = y1, bz = z1;
    double cx = x2, cy = y2, cz = z2;
    if (area < 0.0) {
        bx = x2; by = y2; bz = z2;
        cx = x1; cy = y1; cz = z1;
        area = -area;
    }
    double inv_a = 1.0 / area;
    int rx0 = clamp_i(floor_i(min2(ax, min2(bx, cx))), 0, RES - 1);
    int ry0 = clamp_i(floor_i(min2(ay, min2(by, cy))), 0, RES - 1);
    int rx1 = clamp_i(floor_i(max2(ax, max2(bx, cx))), 0, RES - 1);
    int ry1 = clamp_i(floor_i(max2(ay, max2(by, cy))), 0, RES - 1);
    int64_t writes = 0;
    for (int py = ry0; py <= ry1; py++) {
        double pcy = (double)py + 0.5;
        int row = py * RES;
        for (int px = rx0; px <= rx1; px++) {
            double pcx = (double)px + 0.5;
            double e0 = (cx - bx) * (pcy - by) - (cy - by) * (pcx - bx);
            if (e0 < 0.0) continue;
            double e1 = (ax - cx) * (pcy - cy) - (ay - cy) * (pcx - cx);
            if (e1 < 0.0) continue;
            double e2 = (bx - ax) * (pcy - ay) - (by - ay) * (pcx - ax);
            if (e2 < 0.0) continue;
            double w0 = e0 * inv_a;
            double w1 = e1 * inv_a;
            double w2 = 1.0 - w0 - w1;
            double z = w0 * az + w1 * bz + w2 * cz;
            int idx = row + px;
            if (z >= 0.0 && z < hiz[idx]) {
                hiz[idx] = z;
                writes++;
            }
        }
    }
    return writes;
}

static int64_t rasterize_occluders(const Mesh *m, const Cam *c, double *hiz) {
    int64_t writes = 0;
    for (int t = 0; t < m->n_tris; t++) {
        int i0 = m->idx[t * 3 + 0] * 3;
        int i1 = m->idx[t * 3 + 1] * 3;
        int i2 = m->idx[t * 3 + 2] * 3;
        double cx0, cy0, cz0, cw0;
        double cx1, cy1, cz1, cw1;
        double cx2, cy2, cz2, cw2;
        proj_pt(c, m->pos[i0], m->pos[i0 + 1], m->pos[i0 + 2], &cx0, &cy0, &cz0, &cw0);
        proj_pt(c, m->pos[i1], m->pos[i1 + 1], m->pos[i1 + 2], &cx1, &cy1, &cz1, &cw1);
        proj_pt(c, m->pos[i2], m->pos[i2 + 1], m->pos[i2 + 2], &cx2, &cy2, &cz2, &cw2);
        if (cw0 <= NEAR_Z || cw1 <= NEAR_Z || cw2 <= NEAR_Z) continue;
        double iw0 = 1.0 / cw0;
        double iw1 = 1.0 / cw1;
        double iw2 = 1.0 / cw2;
        double sx0 = (cx0 * iw0 * 0.5 + 0.5) * (double)RES;
        double sy0 = (cy0 * iw0 * 0.5 + 0.5) * (double)RES;
        double sz0 = cz0 * iw0;
        double sx1 = (cx1 * iw1 * 0.5 + 0.5) * (double)RES;
        double sy1 = (cy1 * iw1 * 0.5 + 0.5) * (double)RES;
        double sz1 = cz1 * iw1;
        double sx2 = (cx2 * iw2 * 0.5 + 0.5) * (double)RES;
        double sy2 = (cy2 * iw2 * 0.5 + 0.5) * (double)RES;
        double sz2 = cz2 * iw2;
        writes += rast_tri_depth(sx0, sy0, sz0, sx1, sy1, sz1, sx2, sy2, sz2, hiz);
    }
    return writes;
}

static void build_hiz_pyramid(double *hiz) {
    for (int lvl = 1; lvl < NUM_MIPS; lvl++) {
        int sdim = RES >> (lvl - 1);
        int ddim = RES >> lvl;
        int soff = mip_off(lvl - 1);
        int doff = mip_off(lvl);
        for (int y = 0; y < ddim; y++) {
            int sy = y * 2;
            int r0 = soff + sy * sdim;
            int r1 = r0 + sdim;
            int dr = doff + y * ddim;
            for (int x = 0; x < ddim; x++) {
                int sx = x * 2;
                double m0 = max2(hiz[r0 + sx], hiz[r0 + sx + 1]);
                double m1 = max2(hiz[r1 + sx], hiz[r1 + sx + 1]);
                hiz[dr + x] = max2(m0, m1);
            }
        }
    }
}

static double sample_hiz_rect(const double *hiz, int lvl, int tx0, int ty0,
                              int tx1, int ty1, int64_t *samples) {
    int dim = RES >> lvl;
    int off = mip_off(lvl);
    double mz = 0.0;
    for (int ty = ty0; ty <= ty1; ty++) {
        int row = off + ty * dim;
        for (int tx = tx0; tx <= tx1; tx++) {
            double v = hiz[row + tx];
            if (v > mz) mz = v;
            (*samples)++;
        }
    }
    return mz;
}

static void cull_all_boxes(const double *boxes, const Cam *c, const double *hiz, CullStats *st) {
    for (int b = 0; b < N_BOXES; b++) {
        int o = b * 6;
        double bx0 = boxes[o + 0], by0 = boxes[o + 1], bz0 = boxes[o + 2];
        double bx1 = boxes[o + 3], by1 = boxes[o + 4], bz1 = boxes[o + 5];
        int all_out = 63;
        int any_near = 0;
        double min_sx = 1.0e9, max_sx = -1.0e9;
        double min_sy = 1.0e9, max_sy = -1.0e9;
        double min_sz = 1.0e9;
        for (int k = 0; k < 8; k++) {
            double px = (k & 1) ? bx1 : bx0;
            double py = (k & 2) ? by1 : by0;
            double pz = (k & 4) ? bz1 : bz0;
            double cx, cy, cz, cw;
            proj_pt(c, px, py, pz, &cx, &cy, &cz, &cw);
            int code = 0;
            if (cx < -cw) code |= 1;
            if (cx > cw) code |= 2;
            if (cy < -cw) code |= 4;
            if (cy > cw) code |= 8;
            if (cz < 0.0) code |= 16;
            if (cz > cw) code |= 32;
            all_out &= code;
            if (cw <= NEAR_Z) {
                any_near = 1;
            } else {
                double iw = 1.0 / cw;
                double sx = (cx * iw * 0.5 + 0.5) * (double)RES;
                double sy = (cy * iw * 0.5 + 0.5) * (double)RES;
                double sz = cz * iw;
                if (sx < min_sx) min_sx = sx;
                if (sx > max_sx) max_sx = sx;
                if (sy < min_sy) min_sy = sy;
                if (sy > max_sy) max_sy = sy;
                if (sz < min_sz) min_sz = sz;
            }
        }
        if (all_out != 0) {
            st->fc++;
            continue;
        }
        if (any_near) {
            st->nv++;
            st->vh = fnv64_i64(st->vh, (int64_t)b * 16 + 15);
            continue;
        }
        int x0 = clamp_i(floor_i(min_sx), 0, RES - 1);
        int x1 = clamp_i(floor_i(max_sx), 0, RES - 1);
        int y0 = clamp_i(floor_i(min_sy), 0, RES - 1);
        int y1 = clamp_i(floor_i(max_sy), 0, RES - 1);
        double box_z = clamp_f(min_sz, 0.0, 1.0);
        int span = max_i(x1 - x0 + 1, y1 - y0 + 1);
        int lvl = ceil_log2(span);
        double coarse_z = sample_hiz_rect(hiz, lvl, x0 >> lvl, y0 >> lvl,
                                          x1 >> lvl, y1 >> lvl, &st->hs);
        if (box_z > coarse_z + HIZ_EPS) {
            st->hc++;
        } else if (lvl > 0) {
            int flvl = lvl - 1;
            double fine_z = sample_hiz_rect(hiz, flvl, x0 >> flvl, y0 >> flvl,
                                            x1 >> flvl, y1 >> flvl, &st->hs);
            if (box_z > fine_z + HIZ_EPS) {
                st->hc++;
                st->hrc++;
            } else {
                st->hv++;
                st->vh = fnv64_i64(st->vh, (int64_t)b * 16 + flvl);
            }
        } else {
            st->hv++;
            st->vh = fnv64_i64(st->vh, (int64_t)b * 16);
        }
    }
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_scale(argv[1]) : 1;
    int frames = 6 * scale;
    Mesh mesh;
    memset(&mesh, 0, sizeof(mesh));
    build_occluders(&mesh);

    double *boxes = (double *)malloc((size_t)(N_BOXES * 6) * sizeof(double));
    double *hiz = (double *)malloc((size_t)PYR_LEN * sizeof(double));
    if (!boxes || !hiz) return 1;
    build_boxes(boxes);

    int64_t depth_writes = 0;
    CullStats st;
    memset(&st, 0, sizeof(st));
    st.vh.hi = 3421674724U;
    st.vh.lo = 2216829733U;

    for (int f = 0; f < frames; f++) {
        for (int i = 0; i < RES * RES; i++) {
            hiz[i] = 1.0;
        }
        Cam c = make_cam(f);
        depth_writes += rasterize_occluders(&mesh, &c, hiz);
        build_hiz_pyramid(hiz);
        cull_all_boxes(boxes, &c, hiz, &st);
    }

    Hash64 ph = {3421674724U, 2216829733U};
    for (int i = 0; i < PYR_LEN; i++) {
        ph = fnv64_i64(ph, round_i64(hiz[i] * 1000000.0));
    }

    printf("vulkan_depth_hiz_occlusion scale=%d res=%dx%d mips=%d frames=%d tris=%d boxes=%d\n",
           scale, RES, RES, NUM_MIPS, frames, mesh.n_tris, N_BOXES);
    printf("result depth_writes=%lld frustum_culled=%lld near_vis=%lld hiz_culled=%lld"
           " hiz_ref_culled=%lld hiz_vis=%lld hiz_samples=%lld pyr_fnv64=%08x%08x vis_fnv64=%08x%08x\n",
           (long long)depth_writes, (long long)st.fc, (long long)st.nv, (long long)st.hc,
           (long long)st.hrc, (long long)st.hv, (long long)st.hs,
           ph.hi, ph.lo, st.vh.hi, st.vh.lo);

    free(boxes);
    free(hiz);
    return 0;
}
