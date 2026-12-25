/* Deterministic Vrooom Vulkan 1.4 Software ICD Deferred Tiled PBR Benchmark.
 * 128x128 framebuffer, 8x8 tile-local G-buffer (VK_KHR_dynamic_rendering_local_read),
 * Early-Z depth test, per-tile AABB light culling (12 point lights + directional sun),
 * Cook-Torrance GGX specular + Lambertian diffuse, ACES Narkowicz tone map.
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define FB_W 128
#define FB_H 128
#define FB_PIX (FB_W * FB_H)
#define TILE_SZ 8
#define TILES_X (FB_W / TILE_SZ)
#define TILES_Y (FB_H / TILE_SZ)
#define NUM_TILES (TILES_X * TILES_Y)
#define MAX_BIN 64
#define NUM_LIGHTS 12
#define TRI_STRIDE 36
#define MAX_TRIS 256
#define PI_V 3.14159265358979323846
#define TWO_PI_V 6.28318530717958647692
#define HALF_PI_V 1.57079632679489661923

typedef struct { double x, y, z; } Vec3;
typedef struct { uint32_t hi, lo; } Hash64;

typedef struct {
    double pos[MAX_TRIS * 9];
    double nrm[MAX_TRIS * 9];
    double mat[MAX_TRIS * 6];
    int obj[MAX_TRIS];
    int n_tris;
} Mesh;

typedef struct {
    int64_t visible_tris;
    int64_t culled_tris;
    int64_t binned_refs;
    int64_t gbuf_writes;
    int64_t early_z_rej;
    int64_t active_tiles;
    int64_t light_tile_pairs;
    int64_t shaded_px;
    double hdr_energy;
    Hash64 fb_hash;
    Hash64 tile_hash;
} Stats;

static double min2(double a, double b) { return a < b ? a : b; }
static double max2(double a, double b) { return a > b ? a : b; }
static double clamp_f(double v, double lo, double hi) {
    return v < lo ? lo : (v > hi ? hi : v);
}
static int clamp_i(int v, int lo, int hi) { return v < lo ? lo : (v > hi ? hi : v); }
static int64_t round_i64(double v) { return (int64_t)(v >= 0.0 ? (v + 0.5) : (v - 0.5)); }

static double fast_sin(double x) {
    double k = (double)round_i64(x / TWO_PI_V);
    double r = x - k * TWO_PI_V;
    if (r > HALF_PI_V) { r = PI_V - r; }
    else if (r < -HALF_PI_V) { r = -PI_V - r; }
    double r2 = r * r;
    double p = 1.0 - r2 / 72.0;
    p = 1.0 - (r2 / 42.0) * p;
    p = 1.0 - (r2 / 20.0) * p;
    p = 1.0 - (r2 / 6.0) * p;
    return r * p;
}

static double fast_cos(double x) { return fast_sin(x + HALF_PI_V); }

static Vec3 v3(double x, double y, double z) {
    Vec3 r = {x, y, z};
    return r;
}
static Vec3 vsub(Vec3 a, Vec3 b) { return v3(a.x - b.x, a.y - b.y, a.z - b.z); }
static Vec3 vadd(Vec3 a, Vec3 b) { return v3(a.x + b.x, a.y + b.y, a.z + b.z); }
static double vdot(Vec3 a, Vec3 b) { return a.x * b.x + a.y * b.y + a.z * b.z; }
static Vec3 vcross(Vec3 a, Vec3 b) {
    return v3(a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x);
}
static Vec3 vnorm(Vec3 v) {
    double l2 = vdot(v, v);
    if (l2 <= 1.0e-18) return v3(0.0, 1.0, 0.0);
    double inv = 1.0 / sqrt(l2);
    return v3(v.x * inv, v.y * inv, v.z * inv);
}

static Hash64 fnv64_i64(Hash64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    uint32_t hi = h.hi, lo = h.lo;
    for (int k = 0; k < 8; k++) {
        uint64_t x = (uint64_t)(lo ^ (uint32_t)((uv >> (k * 8)) & 255U));
        uint64_t p = x * 435ULL;
        uint64_t nhi = ((uint64_t)hi * 435ULL + (x & 16777215ULL) * 256ULL + (p >> 32)) & 4294967295ULL;
        hi = (uint32_t)nhi;
        lo = (uint32_t)(p & 4294967295ULL);
    }
    Hash64 out = {hi, lo};
    return out;
}

static int q8(double v) {
    return clamp_i((int)round_i64(sqrt(clamp_f(v, 0.0, 1.0)) * 255.0), 0, 255);
}

static int pack_rgb(double r, double g, double b) {
    return (q8(r) << 16) | (q8(g) << 8) | q8(b);
}

static double aces_map(double x) {
    double v = max2(0.0, x);
    return clamp_f((v * (2.51 * v + 0.03)) / (v * (2.43 * v + 0.59) + 0.14), 0.0, 1.0);
}

static int parse_scale(const char *s) {
    int64_t acc = 0;
    int ok = (s[0] != '\0');
    for (int i = 0; s[i] != '\0' && ok; i++) {
        int d = (int)(unsigned char)s[i] - 48;
        if (d >= 0 && d <= 9 && acc <= 1000000) acc = acc * 10 + d;
        else ok = 0;
    }
    return (ok && acc > 0 && acc <= 1000000) ? (int)acc : 1;
}

static void push_tri(Mesh *m, Vec3 a, Vec3 b, Vec3 c, Vec3 na, Vec3 nb, Vec3 nc,
                     const double mat[6], int obj_id) {
    int t = m->n_tris;
    int pb = t * 9;
    m->pos[pb + 0] = a.x; m->pos[pb + 1] = a.y; m->pos[pb + 2] = a.z;
    m->pos[pb + 3] = b.x; m->pos[pb + 4] = b.y; m->pos[pb + 5] = b.z;
    m->pos[pb + 6] = c.x; m->pos[pb + 7] = c.y; m->pos[pb + 8] = c.z;
    m->nrm[pb + 0] = na.x; m->nrm[pb + 1] = na.y; m->nrm[pb + 2] = na.z;
    m->nrm[pb + 3] = nb.x; m->nrm[pb + 4] = nb.y; m->nrm[pb + 5] = nb.z;
    m->nrm[pb + 6] = nc.x; m->nrm[pb + 7] = nc.y; m->nrm[pb + 8] = nc.z;
    int mb = t * 6;
    for (int i = 0; i < 6; i++) m->mat[mb + i] = mat[i];
    m->obj[t] = obj_id;
    m->n_tris = t + 1;
}

static void add_quad(Mesh *m, Vec3 a, Vec3 b, Vec3 c, Vec3 d, Vec3 n,
                     const double mat[6], int obj_id) {
    push_tri(m, a, b, c, n, n, n, mat, obj_id);
    push_tri(m, a, c, d, n, n, n, mat, obj_id);
}

static void add_box(Mesh *m, double cx, double cy, double cz, double hx, double hy, double hz,
                    const double mat[6], int obj_id) {
    Vec3 p0 = v3(cx - hx, cy - hy, cz - hz);
    Vec3 p1 = v3(cx + hx, cy - hy, cz - hz);
    Vec3 p2 = v3(cx + hx, cy + hy, cz - hz);
    Vec3 p3 = v3(cx - hx, cy + hy, cz - hz);
    Vec3 p4 = v3(cx - hx, cy - hy, cz + hz);
    Vec3 p5 = v3(cx + hx, cy - hy, cz + hz);
    Vec3 p6 = v3(cx + hx, cy + hy, cz + hz);
    Vec3 p7 = v3(cx - hx, cy + hy, cz + hz);
    add_quad(m, p4, p5, p6, p7, v3(0.0, 0.0, 1.0), mat, obj_id);
    add_quad(m, p1, p0, p3, p2, v3(0.0, 0.0, -1.0), mat, obj_id);
    add_quad(m, p5, p1, p2, p6, v3(1.0, 0.0, 0.0), mat, obj_id);
    add_quad(m, p0, p4, p7, p3, v3(-1.0, 0.0, 0.0), mat, obj_id);
    add_quad(m, p7, p6, p2, p3, v3(0.0, 1.0, 0.0), mat, obj_id);
    add_quad(m, p0, p1, p5, p4, v3(0.0, -1.0, 0.0), mat, obj_id);
}

static void push_sphere_tri(Mesh *m, Vec3 a, Vec3 b, Vec3 c, double cy, double rad,
                            const double mat[6], int obj_id) {
    Vec3 na = vnorm(a), nb = vnorm(b), nc = vnorm(c);
    Vec3 pa = v3(na.x * rad, cy + na.y * rad, na.z * rad);
    Vec3 pb = v3(nb.x * rad, cy + nb.y * rad, nb.z * rad);
    Vec3 pc = v3(nc.x * rad, cy + nc.y * rad, nc.z * rad);
    push_tri(m, pa, pb, pc, na, nb, nc, mat, obj_id);
}

static void add_hero_sphere(Mesh *m, double cy, double rad, const double mat[6]) {
    Vec3 v[6] = {
        {1.0, 0.0, 0.0}, {-1.0, 0.0, 0.0}, {0.0, 1.0, 0.0},
        {0.0, -1.0, 0.0}, {0.0, 0.0, 1.0}, {0.0, 0.0, -1.0}
    };
    int f[24] = {
        2, 4, 0,  2, 0, 5,  2, 5, 1,  2, 1, 4,
        3, 0, 4,  3, 5, 0,  3, 1, 5,  3, 4, 1
    };
    for (int i = 0; i < 8; i++) {
        Vec3 a = v[f[i * 3 + 0]];
        Vec3 b = v[f[i * 3 + 1]];
        Vec3 c = v[f[i * 3 + 2]];
        Vec3 ab = vnorm(vadd(a, b));
        Vec3 bc = vnorm(vadd(b, c));
        Vec3 ca = vnorm(vadd(c, a));
        push_sphere_tri(m, a, ab, ca, cy, rad, mat, 1);
        push_sphere_tri(m, ab, b, bc, cy, rad, mat, 1);
        push_sphere_tri(m, ca, bc, c, cy, rad, mat, 1);
        push_sphere_tri(m, ab, bc, ca, cy, rad, mat, 1);
    }
}

static void build_scene(Mesh *m) {
    m->n_tris = 0;
    const double gold[6] = {0.96, 0.78, 0.36, 0.92, 0.22, 0.04};
    add_hero_sphere(m, 0.25, 1.05, gold);

    const double mats[4][6] = {
        {0.92, 0.48, 0.34, 0.88, 0.28, 0.02},
        {0.16, 0.42, 0.88, 0.06, 0.24, 0.03},
        {0.14, 0.74, 0.44, 0.10, 0.30, 0.05},
        {0.86, 0.20, 0.28, 0.75, 0.34, 0.04}
    };
    const double ox[4] = {2.15, 0.0, -2.15, 0.0};
    const double oz[4] = {0.0, 2.15, 0.0, -2.15};
    const double steel[6] = {0.52, 0.56, 0.62, 0.82, 0.38, 0.01};
    const double px[4] = {-2.8, 2.8, 2.8, -2.8};
    const double pz[4] = {-2.8, -2.8, 2.8, 2.8};
    for (int i = 0; i < 4; i++) {
        add_box(m, ox[i], 0.10 + 0.12 * (double)(i & 1), oz[i], 0.44, 0.44, 0.44, mats[i], 2);
        add_box(m, px[i], 0.15, pz[i], 0.34, 1.30, 0.34, steel, 0);
    }

    const double f_dark[6] = {0.26, 0.28, 0.33, 0.12, 0.68, 0.00};
    const double f_lite[6] = {0.58, 0.56, 0.52, 0.05, 0.42, 0.00};
    for (int gz = 0; gz < 4; gz++) {
        for (int gx = 0; gx < 4; gx++) {
            double x0 = -4.2 + (double)gx * 2.1;
            double z0 = -4.2 + (double)gz * 2.1;
            const double *fm = ((gx + gz) & 1) == 0 ? f_dark : f_lite;
            add_quad(m,
                     v3(x0, -1.15, z0), v3(x0, -1.15, z0 + 2.1),
                     v3(x0 + 2.1, -1.15, z0 + 2.1), v3(x0 + 2.1, -1.15, z0),
                     v3(0.0, 1.0, 0.0), fm, 0);
        }
    }
}

static Vec3 rot_y(Vec3 v, double ca, double sa) {
    return v3(v.x * ca + v.z * sa, v.y, -v.x * sa + v.z * ca);
}

static int setup_and_bin(const Mesh *m, int frame, Vec3 *out_cam,
                         double tbuf[MAX_TRIS * TRI_STRIDE],
                         int tcnt[NUM_TILES], int tbins[NUM_TILES * MAX_BIN],
                         Stats *st) {
    double t = (double)frame * 0.37;
    Vec3 cam = v3(3.85 * fast_cos(t * 0.55), 2.15 + 0.35 * fast_sin(t * 0.8),
                  3.85 * fast_sin(t * 0.55));
    *out_cam = cam;
    Vec3 fwd = vnorm(vsub(v3(0.0, 0.05, 0.0), cam));
    Vec3 right = vnorm(vcross(fwd, v3(0.0, 1.0, 0.0)));
    Vec3 up = vcross(right, fwd);
    double focal = 1.62;
    double zn = 0.25, zf = 24.0;
    double c1 = fast_cos(t), s1 = fast_sin(t);
    double c2 = fast_cos(-0.7 * t), s2 = fast_sin(-0.7 * t);

    for (int i = 0; i < NUM_TILES; i++) tcnt[i] = 0;
    int kept = 0;

    for (int ti = 0; ti < m->n_tris; ti++) {
        int oid = m->obj[ti];
        double ca = (oid == 1) ? c1 : ((oid == 2) ? c2 : 1.0);
        double sa = (oid == 1) ? s1 : ((oid == 2) ? s2 : 0.0);
        double sx[3], sy[3], sz[3], iw[3];
        Vec3 wp[3], wn[3];
        int ok = 1;
        for (int k = 0; k < 3; k++) {
            int pb = ti * 9 + k * 3;
            Vec3 lp = v3(m->pos[pb], m->pos[pb + 1], m->pos[pb + 2]);
            Vec3 ln = v3(m->nrm[pb], m->nrm[pb + 1], m->nrm[pb + 2]);
            wp[k] = (oid == 0) ? lp : rot_y(lp, ca, sa);
            wn[k] = (oid == 0) ? ln : rot_y(ln, ca, sa);
            Vec3 d = vsub(wp[k], cam);
            double vx = vdot(d, right);
            double vy = vdot(d, up);
            double vz = vdot(d, fwd);
            if (vz <= zn || vz >= zf) { ok = 0; break; }
            double inv_z = 1.0 / vz;
            sx[k] = (vx * focal * inv_z * 0.5 + 0.5) * (double)FB_W;
            sy[k] = (0.5 - vy * focal * inv_z * 0.5) * (double)FB_H;
            sz[k] = (vz - zn) / (zf - zn);
            iw[k] = inv_z;
        }
        double area = ok ? ((sx[1] - sx[0]) * (sy[2] - sy[0]) - (sy[1] - sy[0]) * (sx[2] - sx[0])) : 0.0;
        if (!ok || area <= 1.0e-9) {
            st->culled_tris += 1;
            continue;
        }
        double x0 = min2(sx[0], min2(sx[1], sx[2]));
        double x1 = max2(sx[0], max2(sx[1], sx[2]));
        double y0 = min2(sy[0], min2(sy[1], sy[2]));
        double y1 = max2(sy[0], max2(sy[1], sy[2]));
        if (x1 < 0.0 || x0 >= (double)FB_W || y1 < 0.0 || y0 >= (double)FB_H) {
            st->culled_tris += 1;
            continue;
        }
        int base = kept * TRI_STRIDE;
        for (int k = 0; k < 3; k++) {
            int o = base + k * 10;
            tbuf[o + 0] = sx[k]; tbuf[o + 1] = sy[k]; tbuf[o + 2] = sz[k]; tbuf[o + 3] = iw[k];
            tbuf[o + 4] = wp[k].x; tbuf[o + 5] = wp[k].y; tbuf[o + 6] = wp[k].z;
            tbuf[o + 7] = wn[k].x; tbuf[o + 8] = wn[k].y; tbuf[o + 9] = wn[k].z;
        }
        int mb = ti * 6;
        for (int k = 0; k < 6; k++) tbuf[base + 30 + k] = m->mat[mb + k];

        int tx0 = clamp_i((int)x0 / TILE_SZ, 0, TILES_X - 1);
        int tx1 = clamp_i((int)x1 / TILE_SZ, 0, TILES_X - 1);
        int ty0 = clamp_i((int)y0 / TILE_SZ, 0, TILES_Y - 1);
        int ty1 = clamp_i((int)y1 / TILE_SZ, 0, TILES_Y - 1);
        for (int ty = ty0; ty <= ty1; ty++) {
            for (int tx = tx0; tx <= tx1; tx++) {
                int tid = ty * TILES_X + tx;
                int c = tcnt[tid];
                if (c < MAX_BIN) {
                    tbins[tid * MAX_BIN + c] = kept;
                    tcnt[tid] = c + 1;
                    st->binned_refs += 1;
                }
            }
        }
        kept += 1;
        st->visible_tris += 1;
    }
    return kept;
}

static void build_lights(int frame, double lights[NUM_LIGHTS * 7]) {
    double t = (double)frame * 0.37;
    for (int i = 0; i < NUM_LIGHTS; i++) {
        double fi = (double)i;
        double ang = t * (0.45 + 0.07 * (double)(i % 3)) + fi * (TWO_PI_V / (double)NUM_LIGHTS);
        double rad = 1.65 + 1.15 * (double)(i % 3) * 0.5;
        double ly = 0.25 + 1.15 * (double)((i + 1) % 3) * 0.5 + 0.20 * fast_sin(t + fi);
        int b = i * 7;
        lights[b + 0] = rad * fast_cos(ang);
        lights[b + 1] = ly;
        lights[b + 2] = rad * fast_sin(ang);
        lights[b + 3] = 2.8 + 0.35 * (double)(i % 3);
        int cm = i % 4;
        lights[b + 4] = (cm == 0) ? 5.2 : ((cm == 1) ? 1.4 : ((cm == 2) ? 1.6 : 4.4));
        lights[b + 5] = (cm == 0) ? 2.4 : ((cm == 1) ? 3.8 : ((cm == 2) ? 4.8 : 4.2));
        lights[b + 6] = (cm == 0) ? 1.2 : ((cm == 1) ? 5.6 : ((cm == 2) ? 2.6 : 2.2));
    }
}

static Vec3 ggx_brdf(Vec3 n, Vec3 v, Vec3 l, Vec3 alb, double met, double rgh, Vec3 rad) {
    double ndl = vdot(n, l);
    if (ndl <= 0.0) return v3(0.0, 0.0, 0.0);
    double ndv = max2(vdot(n, v), 1.0e-4);
    Vec3 h = vnorm(vadd(v, l));
    double ndh = max2(vdot(n, h), 0.0);
    double hdv = max2(vdot(h, v), 0.0);
    double a = rgh * rgh;
    double a2 = a * a;
    double d_den = ndh * ndh * (a2 - 1.0) + 1.0;
    double ndf = a2 / (PI_V * d_den * d_den + 1.0e-12);
    double k = (rgh + 1.0) * (rgh + 1.0) * 0.125;
    double gv = ndv / (ndv * (1.0 - k) + k);
    double gl = ndl / (ndl * (1.0 - k) + k);
    double geom = gv * gl;
    double om = 1.0 - hdv;
    double om2 = om * om;
    double om5 = om2 * om2 * om;
    double f0r = 0.04 + (alb.x - 0.04) * met;
    double f0g = 0.04 + (alb.y - 0.04) * met;
    double f0b = 0.04 + (alb.z - 0.04) * met;
    double fr = f0r + (1.0 - f0r) * om5;
    double fg = f0g + (1.0 - f0g) * om5;
    double fb = f0b + (1.0 - f0b) * om5;
    double inv_d = 1.0 / (4.0 * ndv * ndl + 1.0e-4);
    double dg = ndf * geom * inv_d;
    double im = (1.0 - met) / PI_V;
    double rr = ((1.0 - fr) * im * alb.x + dg * fr) * rad.x * ndl;
    double rg = ((1.0 - fg) * im * alb.y + dg * fg) * rad.y * ndl;
    double rb = ((1.0 - fb) * im * alb.z + dg * fb) * rad.z * ndl;
    return v3(rr, rg, rb);
}

static void process_tile(int tid, const double tbuf[MAX_TRIS * TRI_STRIDE],
                         const int tcnt[NUM_TILES], const int tbins[NUM_TILES * MAX_BIN],
                         Vec3 cam, Vec3 sdir, const double lights[NUM_LIGHTS * 7],
                         int fb[FB_PIX], Stats *st) {
    double depth[64];
    int occ[64];
    double gb[64 * 12];
    for (int i = 0; i < 64; i++) {
        depth[i] = 1.0;
        occ[i] = 0;
    }
    int tx = tid % TILES_X;
    int ty = tid / TILES_X;
    int x_org = tx * TILE_SZ;
    int y_org = ty * TILE_SZ;
    int cnt = tcnt[tid];

    for (int bi = 0; bi < cnt; bi++) {
        int b = tbins[tid * MAX_BIN + bi] * TRI_STRIDE;
        double x0 = tbuf[b + 0], y0 = tbuf[b + 1], z0 = tbuf[b + 2], w0 = tbuf[b + 3];
        double x1 = tbuf[b + 10], y1 = tbuf[b + 11], z1 = tbuf[b + 12], w1 = tbuf[b + 13];
        double x2 = tbuf[b + 20], y2 = tbuf[b + 21], z2 = tbuf[b + 22], w2 = tbuf[b + 23];
        double inv_area = 1.0 / ((x1 - x0) * (y2 - y0) - (y1 - y0) * (x2 - x0));
        int lx0 = clamp_i((int)min2(x0, min2(x1, x2)) - x_org, 0, TILE_SZ - 1);
        int lx1 = clamp_i((int)max2(x0, max2(x1, x2)) - x_org, 0, TILE_SZ - 1);
        int ly0 = clamp_i((int)min2(y0, min2(y1, y2)) - y_org, 0, TILE_SZ - 1);
        int ly1 = clamp_i((int)max2(y0, max2(y1, y2)) - y_org, 0, TILE_SZ - 1);
        for (int ly = ly0; ly <= ly1; ly++) {
            double py = (double)(y_org + ly) + 0.5;
            for (int lx = lx0; lx <= lx1; lx++) {
                double px = (double)(x_org + lx) + 0.5;
                double e0 = (x2 - x1) * (py - y1) - (y2 - y1) * (px - x1);
                double e1 = (x0 - x2) * (py - y2) - (y0 - y2) * (px - x2);
                double e2 = (x1 - x0) * (py - y0) - (y1 - y0) * (px - x0);
                if (e0 >= 0.0 && e1 >= 0.0 && e2 >= 0.0) {
                    double b0 = e0 * inv_area;
                    double b1 = e1 * inv_area;
                    double b2 = 1.0 - b0 - b1;
                    double z = b0 * z0 + b1 * z1 + b2 * z2;
                    int lp = ly * TILE_SZ + lx;
                    if (z >= 0.0 && z < depth[lp]) {
                        double pw0 = b0 * w0, pw1 = b1 * w1, pw2 = b2 * w2;
                        double inv_pw = 1.0 / (pw0 + pw1 + pw2);
                        double q0 = pw0 * inv_pw, q1 = pw1 * inv_pw, q2 = pw2 * inv_pw;
                        double wx = q0 * tbuf[b + 4] + q1 * tbuf[b + 14] + q2 * tbuf[b + 24];
                        double wy = q0 * tbuf[b + 5] + q1 * tbuf[b + 15] + q2 * tbuf[b + 25];
                        double wz = q0 * tbuf[b + 6] + q1 * tbuf[b + 16] + q2 * tbuf[b + 26];
                        Vec3 wn = vnorm(v3(
                            q0 * tbuf[b + 7] + q1 * tbuf[b + 17] + q2 * tbuf[b + 27],
                            q0 * tbuf[b + 8] + q1 * tbuf[b + 18] + q2 * tbuf[b + 28],
                            q0 * tbuf[b + 9] + q1 * tbuf[b + 19] + q2 * tbuf[b + 29]));
                        double micro = 1.0 + 0.04 * ((wx * wz) / (1.0 + wx * wx + wz * wz));
                        int go = lp * 12;
                        gb[go + 0] = wx; gb[go + 1] = wy; gb[go + 2] = wz;
                        gb[go + 3] = wn.x; gb[go + 4] = wn.y; gb[go + 5] = wn.z;
                        gb[go + 6] = clamp_f(tbuf[b + 30] * micro, 0.0, 1.0);
                        gb[go + 7] = clamp_f(tbuf[b + 31] * micro, 0.0, 1.0);
                        gb[go + 8] = clamp_f(tbuf[b + 32] * micro, 0.0, 1.0);
                        gb[go + 9] = tbuf[b + 33];
                        gb[go + 10] = clamp_f(tbuf[b + 34] / micro, 0.08, 0.95);
                        gb[go + 11] = tbuf[b + 35];
                        depth[lp] = z;
                        occ[lp] = 1;
                        st->gbuf_writes += 1;
                    } else if (z >= 0.0) {
                        st->early_z_rej += 1;
                    }
                }
            }
        }
    }

    int cov = 0;
    double mnx = 1.0e9, mny = 1.0e9, mnz = 1.0e9;
    double mxx = -1.0e9, mxy = -1.0e9, mxz = -1.0e9;
    for (int lp = 0; lp < 64; lp++) {
        if (occ[lp] != 0) {
            int go = lp * 12;
            mnx = min2(mnx, gb[go + 0]); mny = min2(mny, gb[go + 1]); mnz = min2(mnz, gb[go + 2]);
            mxx = max2(mxx, gb[go + 0]); mxy = max2(mxy, gb[go + 1]); mxz = max2(mxz, gb[go + 2]);
            cov += 1;
        }
    }

    int alights[NUM_LIGHTS];
    int n_al = 0;
    if (cov > 0) {
        st->active_tiles += 1;
        for (int li = 0; li < NUM_LIGHTS; li++) {
            int lb = li * 7;
            double lx = lights[lb + 0], ly = lights[lb + 1], lz = lights[lb + 2], lr = lights[lb + 3];
            double cx = clamp_f(lx, mnx, mxx) - lx;
            double cy = clamp_f(ly, mny, mxy) - ly;
            double cz = clamp_f(lz, mnz, mxz) - lz;
            if (cx * cx + cy * cy + cz * cz <= lr * lr) {
                alights[n_al++] = li;
            }
        }
        st->light_tile_pairs += n_al;
    }

    double tile_energy = 0.0;
    for (int lp = 0; lp < 64; lp++) {
        int lx = lp % TILE_SZ;
        int ly = lp / TILE_SZ;
        int fbi = (y_org + ly) * FB_W + (x_org + lx);
        if (occ[lp] == 0) {
            double sky = (double)(y_org + ly) / (double)FB_H;
            fb[fbi] = pack_rgb(0.03 + 0.06 * sky, 0.05 + 0.10 * sky, 0.11 + 0.16 * sky);
            continue;
        }
        int go = lp * 12;
        Vec3 wp = v3(gb[go + 0], gb[go + 1], gb[go + 2]);
        Vec3 wn = v3(gb[go + 3], gb[go + 4], gb[go + 5]);
        Vec3 alb = v3(gb[go + 6], gb[go + 7], gb[go + 8]);
        double met = gb[go + 9], rgh = gb[go + 10], emi = gb[go + 11];
        Vec3 vdir = vnorm(vsub(cam, wp));
        double hemi = 0.5 * wn.y + 0.5;
        Vec3 col = v3(
            alb.x * (0.04 + 0.07 * hemi) + alb.x * emi,
            alb.y * (0.05 + 0.08 * hemi) + alb.y * emi,
            alb.z * (0.07 + 0.10 * hemi) + alb.z * emi);
        col = vadd(col, ggx_brdf(wn, vdir, sdir, alb, met, rgh, v3(2.4, 2.25, 2.05)));
        for (int ai = 0; ai < n_al; ai++) {
            int lb = alights[ai] * 7;
            Vec3 lv = vsub(v3(lights[lb + 0], lights[lb + 1], lights[lb + 2]), wp);
            double d2 = vdot(lv, lv);
            double rad = lights[lb + 3];
            if (d2 < rad * rad && d2 > 1.0e-8) {
                double dist = sqrt(d2);
                double w = max2(0.0, 1.0 - dist / rad);
                double att = (w * w) / (d2 + 0.22);
                Vec3 ldir = v3(lv.x / dist, lv.y / dist, lv.z / dist);
                Vec3 lrad = v3(lights[lb + 4] * att, lights[lb + 5] * att, lights[lb + 6] * att);
                col = vadd(col, ggx_brdf(wn, vdir, ldir, alb, met, rgh, lrad));
            }
        }
        tile_energy += 0.2126 * col.x + 0.7152 * col.y + 0.0722 * col.z;
        fb[fbi] = pack_rgb(aces_map(col.x), aces_map(col.y), aces_map(col.z));
        st->shaded_px += 1;
    }
    st->hdr_energy += tile_energy;
    st->tile_hash = fnv64_i64(fnv64_i64(st->tile_hash, (int64_t)cov),
                              round_i64(tile_energy * 1000.0));
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_scale(argv[1]) : 1;
    int frames = 8 * scale;
    Mesh mesh;
    build_scene(&mesh);
    Vec3 sdir = vnorm(v3(2.8, 5.2, 3.1));
    Stats st = {0, 0, 0, 0, 0, 0, 0, 0, 0.0, {3421674724U, 2216829733U}, {3421674724U, 2216829733U}};
    static double tbuf[MAX_TRIS * TRI_STRIDE];
    static int tcnt[NUM_TILES];
    static int tbins[NUM_TILES * MAX_BIN];
    static double lights[NUM_LIGHTS * 7];
    static int fb[FB_PIX];

    for (int f = 0; f < frames; f++) {
        Vec3 cam;
        (void)setup_and_bin(&mesh, f, &cam, tbuf, tcnt, tbins, &st);
        build_lights(f, lights);
        for (int tid = 0; tid < NUM_TILES; tid++) {
            process_tile(tid, tbuf, tcnt, tbins, cam, sdir, lights, fb, &st);
        }
        for (int p = 0; p < FB_PIX; p++) {
            st.fb_hash = fnv64_i64(st.fb_hash, (int64_t)fb[p]);
        }
    }

    printf("vulkan_pbr_deferred_tile_icd scale=%d res=%dx%d tile=%dx%d frames=%d tris=%d lights=%d\n",
           scale, FB_W, FB_H, TILE_SZ, TILE_SZ, frames, mesh.n_tris, NUM_LIGHTS);
    printf("stats visible_tris=%lld culled_tris=%lld binned_refs=%lld gbuf_writes=%lld early_z_rej=%lld active_tiles=%lld light_tile_pairs=%lld shaded_px=%lld\n",
           (long long)st.visible_tris, (long long)st.culled_tris, (long long)st.binned_refs,
           (long long)st.gbuf_writes, (long long)st.early_z_rej, (long long)st.active_tiles,
           (long long)st.light_tile_pairs, (long long)st.shaded_px);
    printf("result hdr_energy_e4=%lld fb_fnv64=%08x%08x tile_fnv64=%08x%08x\n",
           (long long)round_i64(st.hdr_energy * 10000.0),
           st.fb_hash.hi, st.fb_hash.lo, st.tile_hash.hi, st.tile_hash.lo);
    return 0;
}
