/*
 * Deterministic Tile-Binned Software Vulkan-Style Barycentric Triangle Rasterizer
 * with Early-Z Depth Buffer and Flat/Gouraud Shading (C99 Reference Implementation).
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define FB_W 192
#define FB_H 192
#define NUM_PIX (FB_W * FB_H)
#define TILE_SZ 8
#define TILES_X (FB_W / TILE_SZ)
#define TILES_Y (FB_H / TILE_SZ)
#define NUM_TILES (TILES_X * TILES_Y)
#define BIN_CAP 192
#define TSTRIDE 24
#define BG_COL 1118496
#define MAX_VTX 2048
#define MAX_TRIS 1024

static const double PI_V = 3.14159265358979323846;
static const double TWO_PI_V = 6.28318530717958647692;
static const double HALF_PI_V = 1.57079632679489661923;
static const double INV_TWO_PI_V = 0.15915494309189533577;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

typedef struct {
    double x;
    double y;
    double z;
} Vec3;

typedef struct {
    double pos[MAX_VTX * 3];
    double nrm[MAX_VTX * 3];
    double col[MAX_VTX * 3];
    int n_vtx;
    int idx[MAX_TRIS * 3];
    int mode[MAX_TRIS];
    int n_tris;
} Mesh;

static double clamp_f(double v, double lo, double hi) {
    return v < lo ? lo : (v > hi ? hi : v);
}

static int clamp_i(int v, int lo, int hi) {
    return v < lo ? lo : (v > hi ? hi : v);
}

static int min_i(int a, int b) { return a < b ? a : b; }
static int max_i(int a, int b) { return a > b ? a : b; }

static int64_t round_i64(double v) {
    if (!isfinite(v)) return 0;
    return (int64_t)(v >= 0.0 ? v + 0.5 : v - 0.5);
}

static int q8(double v) {
    return clamp_i((int)round_i64(clamp_f(v, 0.0, 1.0) * 255.0), 0, 255);
}

static int pack_rgb(double r, double g, double b) {
    return (q8(r) << 16) | (q8(g) << 8) | q8(b);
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

static Vec3 v3_norm(Vec3 v) {
    double d = sqrt(v.x * v.x + v.y * v.y + v.z * v.z);
    if (d > 1.0e-12) {
        double inv = 1.0 / d;
        Vec3 out = {v.x * inv, v.y * inv, v.z * inv};
        return out;
    }
    Vec3 z = {0.0, 1.0, 0.0};
    return z;
}

static Hash64 fnv64_byte(Hash64 h, uint8_t b) {
    uint64_t xlo = (uint64_t)(h.lo ^ (uint32_t)b);
    uint64_t plo = xlo * 435ULL;
    uint64_t nhi =
        ((uint64_t)h.hi * 435ULL + (xlo & 16777215ULL) * 256ULL + (plo >> 32)) & 0xFFFFFFFFULL;
    Hash64 out = {(uint32_t)nhi, (uint32_t)(plo & 0xFFFFFFFFULL)};
    return out;
}

static Hash64 fnv64_i64(Hash64 h, int64_t v) {
    for (int k = 0; k < 8; k++) {
        h = fnv64_byte(h, (uint8_t)(((uint64_t)v >> (k * 8)) & 255ULL));
    }
    return h;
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

static int push_vtx(Mesh *m, Vec3 p, Vec3 n, Vec3 c) {
    int id = m->n_vtx++;
    m->pos[id * 3] = p.x;
    m->pos[id * 3 + 1] = p.y;
    m->pos[id * 3 + 2] = p.z;
    m->nrm[id * 3] = n.x;
    m->nrm[id * 3 + 1] = n.y;
    m->nrm[id * 3 + 2] = n.z;
    m->col[id * 3] = c.x;
    m->col[id * 3 + 1] = c.y;
    m->col[id * 3 + 2] = c.z;
    return id;
}

static void push_tri(Mesh *m, int i0, int i1, int i2, int mode) {
    int t = m->n_tris++;
    m->idx[t * 3] = i0;
    m->idx[t * 3 + 1] = i1;
    m->idx[t * 3 + 2] = i2;
    m->mode[t] = mode;
}

static void add_pillars(Mesh *m) {
    for (int p = 0; p < 4; p++) {
        double ang = (double)p * HALF_PI_V + 0.45;
        double cx = 1.45 * cos_a(ang);
        double cz = 1.45 * sin_a(ang);
        double rad = 0.24;
        int base = m->n_vtx;
        for (int s = 0; s < 4; s++) {
            double a = (double)s * HALF_PI_V + 0.25;
            double nx = cos_a(a);
            double nz = sin_a(a);
            Vec3 n = {nx, 0.0, nz};
            Vec3 cb = {0.25 + 0.15 * (double)p, 0.55, 0.85 - 0.12 * (double)p};
            Vec3 ct = {0.90 - 0.10 * (double)p, 0.72, 0.35 + 0.10 * (double)p};
            Vec3 pb = {cx + rad * nx, -0.85, cz + rad * nz};
            Vec3 pt = {cx + rad * nx, 0.85, cz + rad * nz};
            push_vtx(m, pb, n, cb);
            push_vtx(m, pt, n, ct);
        }
        for (int s = 0; s < 4; s++) {
            int s2 = (s + 1) % 4;
            int b0 = base + s * 2;
            int t0 = b0 + 1;
            int b1 = base + s2 * 2;
            int t1 = b1 + 1;
            push_tri(m, b0, b1, t1, 1);
            push_tri(m, b0, t1, t0, 1);
        }
    }
}

static void add_torus(Mesh *m) {
    const int nu = 14;
    const int nv = 10;
    const double R = 0.88;
    const double r = 0.34;
    int base = m->n_vtx;
    for (int i = 0; i < nu; i++) {
        double u = (double)i * TWO_PI_V / (double)nu;
        double cu = cos_a(u);
        double su = sin_a(u);
        for (int j = 0; j < nv; j++) {
            double v = (double)j * TWO_PI_V / (double)nv;
            double cv = cos_a(v);
            double sv = sin_a(v);
            Vec3 p = {(R + r * cv) * cu, r * sv, (R + r * cv) * su};
            Vec3 n = {cv * cu, sv, cv * su};
            Vec3 c = {
                0.22 + 0.55 * (0.5 + 0.5 * cu),
                0.35 + 0.45 * (0.5 + 0.5 * sv),
                0.78 - 0.45 * (0.5 + 0.5 * su)
            };
            push_vtx(m, p, n, c);
        }
    }
    for (int i = 0; i < nu; i++) {
        int i2 = (i + 1) % nu;
        for (int j = 0; j < nv; j++) {
            int j2 = (j + 1) % nv;
            int v00 = base + i * nv + j;
            int v10 = base + i2 * nv + j;
            int v11 = base + i2 * nv + j2;
            int v01 = base + i * nv + j2;
            push_tri(m, v00, v10, v11, 1);
            push_tri(m, v00, v11, v01, 1);
        }
    }
}

static void add_octas(Mesh *m) {
    static const double ox[6] = {1.0, -1.0, 0.0, 0.0, 0.0, 0.0};
    static const double oy[6] = {0.0, 0.0, 1.0, -1.0, 0.0, 0.0};
    static const double oz[6] = {0.0, 0.0, 0.0, 0.0, 1.0, -1.0};
    static const int fi0[8] = {0, 4, 1, 5, 4, 1, 5, 0};
    static const int fi1[8] = {4, 1, 5, 0, 0, 4, 1, 5};
    static const int fi2[8] = {2, 2, 2, 2, 3, 3, 3, 3};
    for (int k = 0; k < 6; k++) {
        double a = (double)k * TWO_PI_V / 6.0;
        double cx = 1.65 * cos_a(a);
        double cy = 0.55 * sin_a(a * 2.0);
        double cz = 1.65 * sin_a(a);
        double rad = 0.28;
        int base = m->n_vtx;
        Vec3 c = {0.88 - 0.08 * (double)k, 0.42 + 0.07 * (double)k, 0.25 + 0.10 * (double)k};
        for (int v = 0; v < 6; v++) {
            Vec3 p = {cx + rad * ox[v], cy + rad * oy[v], cz + rad * oz[v]};
            Vec3 n = {ox[v], oy[v], oz[v]};
            push_vtx(m, p, n, c);
        }
        for (int f = 0; f < 8; f++) {
            push_tri(m, base + fi0[f], base + fi1[f], base + fi2[f], 0);
        }
    }
}

static void add_floor(Mesh *m) {
    const int n = 8;
    const double span = 4.4;
    const double step = span / (double)n;
    const double y0 = -1.15;
    Vec3 up = {0.0, 1.0, 0.0};
    for (int r = 0; r < n; r++) {
        for (int c = 0; c < n; c++) {
            double x0 = -2.2 + (double)c * step;
            double z0 = -2.2 + (double)r * step;
            int odd = (r + c) & 1;
            Vec3 col = odd ? (Vec3){0.24, 0.28, 0.36} : (Vec3){0.62, 0.58, 0.50};
            int v0 = push_vtx(m, (Vec3){x0, y0, z0}, up, col);
            int v1 = push_vtx(m, (Vec3){x0 + step, y0, z0}, up, col);
            int v2 = push_vtx(m, (Vec3){x0 + step, y0, z0 + step}, up, col);
            int v3 = push_vtx(m, (Vec3){x0, y0, z0 + step}, up, col);
            push_tri(m, v0, v2, v1, 0);
            push_tri(m, v0, v3, v2, 0);
        }
    }
}

static Vec3 rot_vec(Vec3 v, double cy, double sy, double cx, double sx) {
    double x1 = v.x * cy + v.z * sy;
    double z1 = -v.x * sy + v.z * cy;
    double y2 = v.y * cx - z1 * sx;
    double z2 = v.y * sx + z1 * cx;
    Vec3 out = {x1, y2, z2};
    return out;
}

static Vec3 shade_lit(Vec3 n, Vec3 c) {
    Vec3 nn = v3_norm(n);
    double ndl = nn.x * 0.48 + nn.y * 0.72 + nn.z * 0.50;
    double diff = ndl > 0.0 ? ndl : 0.0;
    double ndh = nn.x * 0.28 + nn.y * 0.42 + nn.z * 0.86;
    double spec0 = ndh > 0.0 ? ndh : 0.0;
    double spec2 = spec0 * spec0;
    double spec = spec2 * spec2 * spec2 * 0.35;
    double amb = 0.20 + 0.10 * (0.5 + 0.5 * nn.y);
    Vec3 out = {
        clamp_f(c.x * (amb + 0.80 * diff) + spec, 0.0, 1.0),
        clamp_f(c.y * (amb + 0.80 * diff) + spec, 0.0, 1.0),
        clamp_f(c.z * (amb + 0.80 * diff) + spec, 0.0, 1.0)
    };
    return out;
}

static int setup_tris(const Mesh *m, int frame, double *tbuf) {
    double yaw = 0.35 + (double)frame * 0.19;
    double pitch = 0.28 + 0.12 * sin_a((double)frame * 0.23);
    double cy = cos_a(yaw), sy = sin_a(yaw);
    double cx = cos_a(pitch), sx = sin_a(pitch);
    const double cam_z = 3.85;
    const double fov = 1.65;
    const double near_z = 0.40;
    const double far_z = 12.0;
    const double inv_zf = 1.0 / (far_z - near_z);
    int kept = 0;

    for (int t = 0; t < m->n_tris; t++) {
        int i0 = m->idx[t * 3];
        int i1 = m->idx[t * 3 + 1];
        int i2 = m->idx[t * 3 + 2];
        Vec3 p0 = rot_vec((Vec3){m->pos[i0 * 3], m->pos[i0 * 3 + 1], m->pos[i0 * 3 + 2]}, cy, sy, cx, sx);
        Vec3 p1 = rot_vec((Vec3){m->pos[i1 * 3], m->pos[i1 * 3 + 1], m->pos[i1 * 3 + 2]}, cy, sy, cx, sx);
        Vec3 p2 = rot_vec((Vec3){m->pos[i2 * 3], m->pos[i2 * 3 + 1], m->pos[i2 * 3 + 2]}, cy, sy, cx, sx);
        double vz0 = cam_z - p0.z;
        double vz1 = cam_z - p1.z;
        double vz2 = cam_z - p2.z;
        if (vz0 <= near_z || vz1 <= near_z || vz2 <= near_z) continue;
        if (vz0 >= far_z && vz1 >= far_z && vz2 >= far_z) continue;

        double sx0 = (0.5 + 0.5 * (p0.x * fov / vz0)) * (double)FB_W;
        double sy0 = (0.5 - 0.5 * (p0.y * fov / vz0)) * (double)FB_H;
        double sz0 = (vz0 - near_z) * inv_zf;
        double sx1 = (0.5 + 0.5 * (p1.x * fov / vz1)) * (double)FB_W;
        double sy1 = (0.5 - 0.5 * (p1.y * fov / vz1)) * (double)FB_H;
        double sz1 = (vz1 - near_z) * inv_zf;
        double sx2 = (0.5 + 0.5 * (p2.x * fov / vz2)) * (double)FB_W;
        double sy2 = (0.5 - 0.5 * (p2.y * fov / vz2)) * (double)FB_H;
        double sz2 = (vz2 - near_z) * inv_zf;

        double area2 = (sx1 - sx0) * (sy2 - sy0) - (sy1 - sy0) * (sx2 - sx0);
        if (area2 <= 1.0e-6) continue;

        double minx_f = sx0 < sx1 ? (sx0 < sx2 ? sx0 : sx2) : (sx1 < sx2 ? sx1 : sx2);
        double maxx_f = sx0 > sx1 ? (sx0 > sx2 ? sx0 : sx2) : (sx1 > sx2 ? sx1 : sx2);
        double miny_f = sy0 < sy1 ? (sy0 < sy2 ? sy0 : sy2) : (sy1 < sy2 ? sy1 : sy2);
        double maxy_f = sy0 > sy1 ? (sy0 > sy2 ? sy0 : sy2) : (sy1 > sy2 ? sy1 : sy2);
        int minx = clamp_i((int)round_i64(minx_f - 0.5), 0, FB_W - 1);
        int maxx = clamp_i((int)round_i64(maxx_f + 0.5), 0, FB_W - 1);
        int miny = clamp_i((int)round_i64(miny_f - 0.5), 0, FB_H - 1);
        int maxy = clamp_i((int)round_i64(maxy_f + 0.5), 0, FB_H - 1);
        if (maxx_f < 0.0 || minx_f >= (double)FB_W || maxy_f < 0.0 || miny_f >= (double)FB_H) continue;

        Vec3 c0, c1, c2;
        int mode = m->mode[t];
        if (mode == 0) {
            Vec3 e1 = {p1.x - p0.x, p1.y - p0.y, p1.z - p0.z};
            Vec3 e2 = {p2.x - p0.x, p2.y - p0.y, p2.z - p0.z};
            Vec3 fn = {e1.y * e2.z - e1.z * e2.y, e1.z * e2.x - e1.x * e2.z, e1.x * e2.y - e1.y * e2.x};
            Vec3 base_c = {m->col[i0 * 3], m->col[i0 * 3 + 1], m->col[i0 * 3 + 2]};
            c0 = shade_lit(fn, base_c);
            c1 = c0;
            c2 = c0;
        } else {
            Vec3 n0 = rot_vec((Vec3){m->nrm[i0 * 3], m->nrm[i0 * 3 + 1], m->nrm[i0 * 3 + 2]}, cy, sy, cx, sx);
            Vec3 n1 = rot_vec((Vec3){m->nrm[i1 * 3], m->nrm[i1 * 3 + 1], m->nrm[i1 * 3 + 2]}, cy, sy, cx, sx);
            Vec3 n2 = rot_vec((Vec3){m->nrm[i2 * 3], m->nrm[i2 * 3 + 1], m->nrm[i2 * 3 + 2]}, cy, sy, cx, sx);
            c0 = shade_lit(n0, (Vec3){m->col[i0 * 3], m->col[i0 * 3 + 1], m->col[i0 * 3 + 2]});
            c1 = shade_lit(n1, (Vec3){m->col[i1 * 3], m->col[i1 * 3 + 1], m->col[i1 * 3 + 2]});
            c2 = shade_lit(n2, (Vec3){m->col[i2 * 3], m->col[i2 * 3 + 1], m->col[i2 * 3 + 2]});
        }

        int b = kept * TSTRIDE;
        tbuf[b + 0] = sx0; tbuf[b + 1] = sy0; tbuf[b + 2] = sz0;
        tbuf[b + 3] = sx1; tbuf[b + 4] = sy1; tbuf[b + 5] = sz1;
        tbuf[b + 6] = sx2; tbuf[b + 7] = sy2; tbuf[b + 8] = sz2;
        tbuf[b + 9] = 1.0 / area2;
        tbuf[b + 10] = c0.x; tbuf[b + 11] = c0.y; tbuf[b + 12] = c0.z;
        tbuf[b + 13] = c1.x; tbuf[b + 14] = c1.y; tbuf[b + 15] = c1.z;
        tbuf[b + 16] = c2.x; tbuf[b + 17] = c2.y; tbuf[b + 18] = c2.z;
        tbuf[b + 19] = (double)minx; tbuf[b + 20] = (double)miny;
        tbuf[b + 21] = (double)maxx; tbuf[b + 22] = (double)maxy;
        tbuf[b + 23] = (double)mode;
        kept++;
    }
    return kept;
}

static int edge_tile_outside(
    double ax, double ay, double bx, double by,
    double tx0, double ty0, double tx1, double ty1
) {
    double dx = bx - ax;
    double dy = by - ay;
    double rx = dy < 0.0 ? tx1 : tx0;
    double ry = dx > 0.0 ? ty1 : ty0;
    return dx * (ry - ay) - dy * (rx - ax) < 0.0;
}

static int64_t bin_tris(const double *tbuf, int n_kept, int *tcnt, int *tbins) {
    for (int i = 0; i < NUM_TILES; i++) tcnt[i] = 0;
    int64_t binned = 0;
    for (int t = 0; t < n_kept; t++) {
        int b = t * TSTRIDE;
        double x0 = tbuf[b + 0], y0 = tbuf[b + 1];
        double x1 = tbuf[b + 3], y1 = tbuf[b + 4];
        double x2 = tbuf[b + 6], y2 = tbuf[b + 7];
        int tx0 = (int)tbuf[b + 19] / TILE_SZ;
        int ty0 = (int)tbuf[b + 20] / TILE_SZ;
        int tx1 = (int)tbuf[b + 21] / TILE_SZ;
        int ty1 = (int)tbuf[b + 22] / TILE_SZ;
        for (int ty = ty0; ty <= ty1; ty++) {
            double py0 = (double)(ty * TILE_SZ);
            double py1 = py0 + (double)TILE_SZ;
            for (int tx = tx0; tx <= tx1; tx++) {
                double px0 = (double)(tx * TILE_SZ);
                double px1 = px0 + (double)TILE_SZ;
                if (edge_tile_outside(x1, y1, x2, y2, px0, py0, px1, py1)) continue;
                if (edge_tile_outside(x2, y2, x0, y0, px0, py0, px1, py1)) continue;
                if (edge_tile_outside(x0, y0, x1, y1, px0, py0, px1, py1)) continue;
                int tid = ty * TILES_X + tx;
                int c = tcnt[tid];
                if (c < BIN_CAP) {
                    tbins[tid * BIN_CAP + c] = t;
                    tcnt[tid] = c + 1;
                    binned++;
                }
            }
        }
    }
    return binned;
}

static void rast_all_tiles(
    const double *tbuf,
    const int *tcnt,
    const int *tbins,
    int *fb,
    double *zb,
    int64_t *ez_rej,
    int64_t *shaded
) {
    for (int tid = 0; tid < NUM_TILES; tid++) {
        int cnt = tcnt[tid];
        if (cnt == 0) continue;
        int tx = (tid % TILES_X) * TILE_SZ;
        int ty = (tid / TILES_X) * TILE_SZ;
        int tile_x1 = tx + TILE_SZ - 1;
        int tile_y1 = ty + TILE_SZ - 1;
        int bin_off = tid * BIN_CAP;
        for (int k = 0; k < cnt; k++) {
            int b = tbins[bin_off + k] * TSTRIDE;
            double x0 = tbuf[b + 0], y0 = tbuf[b + 1], z0 = tbuf[b + 2];
            double x1 = tbuf[b + 3], y1 = tbuf[b + 4], z1 = tbuf[b + 5];
            double x2 = tbuf[b + 6], y2 = tbuf[b + 7], z2 = tbuf[b + 8];
            double inv_a = tbuf[b + 9];
            int rx0 = max_i(tx, (int)tbuf[b + 19]);
            int ry0 = max_i(ty, (int)tbuf[b + 20]);
            int rx1 = min_i(tile_x1, (int)tbuf[b + 21]);
            int ry1 = min_i(tile_y1, (int)tbuf[b + 22]);
            int flat = tbuf[b + 23] < 0.5;
            double r0 = tbuf[b + 10], g0 = tbuf[b + 11], b0 = tbuf[b + 12];
            double r1 = tbuf[b + 13], g1 = tbuf[b + 14], b1 = tbuf[b + 15];
            double r2 = tbuf[b + 16], g2 = tbuf[b + 17], b2 = tbuf[b + 18];
            int flat_col = flat ? pack_rgb(r0, g0, b0) : 0;

            for (int py = ry0; py <= ry1; py++) {
                double cy = (double)py + 0.5;
                int row_off = py * FB_W;
                for (int px = rx0; px <= rx1; px++) {
                    double cx = (double)px + 0.5;
                    double e0 = (x2 - x1) * (cy - y1) - (y2 - y1) * (cx - x1);
                    if (e0 < 0.0) continue;
                    double e1 = (x0 - x2) * (cy - y2) - (y0 - y2) * (cx - x2);
                    if (e1 < 0.0) continue;
                    double e2 = (x1 - x0) * (cy - y0) - (y1 - y0) * (cx - x0);
                    if (e2 < 0.0) continue;
                    double w0 = e0 * inv_a;
                    double w1 = e1 * inv_a;
                    double w2 = 1.0 - w0 - w1;
                    double z = w0 * z0 + w1 * z1 + w2 * z2;
                    int pidx = row_off + px;
                    if (z < zb[pidx]) {
                        zb[pidx] = z;
                        if (flat) {
                            fb[pidx] = flat_col;
                        } else {
                            fb[pidx] = pack_rgb(
                                w0 * r0 + w1 * r1 + w2 * r2,
                                w0 * g0 + w1 * g1 + w2 * g2,
                                w0 * b0 + w1 * b1 + w2 * b2
                            );
                        }
                        (*shaded)++;
                    } else {
                        (*ez_rej)++;
                    }
                }
            }
        }
    }
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_scale(argv[1]) : 1;
    int frames = 8 * scale;
    Mesh mesh;
    memset(&mesh, 0, sizeof(mesh));
    add_pillars(&mesh);
    add_torus(&mesh);
    add_octas(&mesh);
    add_floor(&mesh);

    int *fb = (int *)malloc((size_t)NUM_PIX * sizeof(int));
    double *zb = (double *)malloc((size_t)NUM_PIX * sizeof(double));
    double *tbuf = (double *)malloc((size_t)(MAX_TRIS * TSTRIDE) * sizeof(double));
    int *tcnt = (int *)malloc((size_t)NUM_TILES * sizeof(int));
    int *tbins = (int *)malloc((size_t)(NUM_TILES * BIN_CAP) * sizeof(int));
    if (!fb || !zb || !tbuf || !tcnt || !tbins) return 1;

    int64_t tot_binned = 0;
    int64_t tot_ez_rej = 0;
    int64_t tot_shaded = 0;
    int64_t tot_kept = 0;

    for (int f = 0; f < frames; f++) {
        for (int i = 0; i < NUM_PIX; i++) {
            fb[i] = BG_COL;
            zb[i] = 1.0;
        }
        int kept = setup_tris(&mesh, f, tbuf);
        tot_kept += kept;
        tot_binned += bin_tris(tbuf, kept, tcnt, tbins);
        rast_all_tiles(tbuf, tcnt, tbins, fb, zb, &tot_ez_rej, &tot_shaded);
    }

    int64_t non_bg = 0;
    Hash64 hfb = {3421674724U, 2216829733U};
    Hash64 hzb = {3421674724U, 2216829733U};
    for (int i = 0; i < NUM_PIX; i++) {
        if (fb[i] != BG_COL) non_bg++;
        hfb = fnv64_i64(hfb, (int64_t)fb[i]);
        hzb = fnv64_i64(hzb, round_i64(zb[i] * 1000000.0));
    }

    printf(
        "vulkan_tile_barycentric_rast scale=%d res=%dx%d tile=%dx%d frames=%d tris=%d\n",
        scale, FB_W, FB_H, TILE_SZ, TILE_SZ, frames, mesh.n_tris
    );
    printf(
        "result kept=%lld binned=%lld early_z_rej=%lld shaded=%lld non_bg=%lld"
        " fb_fnv64=%08x%08x zb_fnv64=%08x%08x\n",
        (long long)tot_kept,
        (long long)tot_binned,
        (long long)tot_ez_rej,
        (long long)tot_shaded,
        (long long)non_bg,
        hfb.hi, hfb.lo,
        hzb.hi, hzb.lo
    );

    free(fb);
    free(zb);
    free(tbuf);
    free(tcnt);
    free(tbins);
    return 0;
}
