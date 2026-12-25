/*
 * Deterministic Vulkan Mesh Shader Pipeline: Frustum Plane + Backface
 * Normal-Cone Culling of 64-Vertex Meshlets + MVP Vertex Transform and
 * Bounding-Box Checksum (C99 Reference).
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define N_TEMPLATES 16
#define VTX_PER_MESHLET 64
#define N_INSTANCES 2048
#define FRAMES_PER_SCALE 32

static const double PI_V = 3.14159265358979323846;
static const double TWO_PI_V = 6.28318530717958647692;
static const double HALF_PI_V = 1.57079632679489661923;
static const double INV_TWO_PI_V = 0.15915494309189533577;
static const double NEAR_Z = 0.25;
static const double FAR_Z = 60.0;
static const double FSCALE = 1.45;
static const double NEAR_EPS = 0.0001;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

typedef struct {
    double ex, ey, ez;
    double vp[16];
    double planes[24];
} FrameCam;

typedef struct {
    int64_t frustum_culled;
    int64_t cone_culled;
    int64_t visible_meshlets;
    int64_t xformed_verts;
    int64_t in_clip_verts;
    int64_t near_clipped;
    Hash64 bbox_h;
    Hash64 vis_h;
} PipeStats;

static double min2(double a, double b) { return a < b ? a : b; }
static double max2(double a, double b) { return a > b ? a : b; }

static double clamp_f(double v, double lo, double hi) {
    return v < lo ? lo : (v > hi ? hi : v);
}

static int64_t round_i64(double v) {
    if (!isfinite(v)) return 0;
    return (int64_t)(v >= 0.0 ? v + 0.5 : v - 0.5);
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

static uint32_t lcg_next(uint32_t s) {
    return (uint32_t)((((uint64_t)s * 1664525ULL) + 1013904223ULL) & 0xFFFFFFFFULL);
}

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

static void tri_unit_normal(const double *pos, int base, int i0, int i1, int i2,
                            double *nx, double *ny, double *nz) {
    int p0 = base + i0 * 3;
    int p1 = base + i1 * 3;
    int p2 = base + i2 * 3;
    double e1x = pos[p1 + 0] - pos[p0 + 0];
    double e1y = pos[p1 + 1] - pos[p0 + 1];
    double e1z = pos[p1 + 2] - pos[p0 + 2];
    double e2x = pos[p2 + 0] - pos[p0 + 0];
    double e2y = pos[p2 + 1] - pos[p0 + 1];
    double e2z = pos[p2 + 2] - pos[p0 + 2];
    double cx = e1y * e2z - e1z * e2y;
    double cy = e1z * e2x - e1x * e2z;
    double cz = e1x * e2y - e1y * e2x;
    double l2 = cx * cx + cy * cy + cz * cz;
    if (l2 > 1.0e-18) {
        double inv = 1.0 / sqrt(l2);
        *nx = cx * inv;
        *ny = cy * inv;
        *nz = cz * inv;
    } else {
        *nx = 0.0;
        *ny = 0.0;
        *nz = 1.0;
    }
}

static void build_templates(double *tpl_pos, double *tpl_bounds) {
    for (int t = 0; t < N_TEMPLATES; t++) {
        int base = t * VTX_PER_MESHLET * 3;
        int mode = t % 4;
        double amp = 0.14 + 0.06 * (double)(t / 4);
        double minx = 1.0e9, maxx = -1.0e9;
        double miny = 1.0e9, maxy = -1.0e9;
        double minz = 1.0e9, maxz = -1.0e9;

        for (int gy = 0; gy < 8; gy++) {
            double v = ((double)gy / 7.0) * 2.0 - 1.0;
            for (int gx = 0; gx < 8; gx++) {
                double u = ((double)gx / 7.0) * 2.0 - 1.0;
                double z = 0.0;
                if (mode == 0) {
                    z = amp * (1.0 - 0.5 * (u * u + v * v));
                } else if (mode == 1) {
                    z = amp * (1.0 - u * u) + 0.04 * v;
                } else if (mode == 2) {
                    z = amp * (0.65 * cos_a(u * 1.4) + 0.35 * cos_a(v * 1.2));
                } else {
                    z = amp * (0.9 - 0.35 * u * u - 0.45 * v * v) + 0.08 * u;
                }
                int idx = base + (gy * 8 + gx) * 3;
                tpl_pos[idx + 0] = u;
                tpl_pos[idx + 1] = v;
                tpl_pos[idx + 2] = z;
                minx = min2(minx, u);
                maxx = max2(maxx, u);
                miny = min2(miny, v);
                maxy = max2(maxy, v);
                minz = min2(minz, z);
                maxz = max2(maxz, z);
            }
        }

        double cx = 0.5 * (minx + maxx);
        double cy = 0.5 * (miny + maxy);
        double cz = 0.5 * (minz + maxz);
        double max_r2 = 0.0;
        for (int vi = 0; vi < VTX_PER_MESHLET; vi++) {
            int idx = base + vi * 3;
            double dx = tpl_pos[idx + 0] - cx;
            double dy = tpl_pos[idx + 1] - cy;
            double dz = tpl_pos[idx + 2] - cz;
            double r2 = dx * dx + dy * dy + dz * dz;
            if (r2 > max_r2) max_r2 = r2;
        }
        double rad = sqrt(max_r2);

        double sx = 0.0, sy = 0.0, sz = 0.0;
        for (int gy = 0; gy < 7; gy++) {
            for (int gx = 0; gx < 7; gx++) {
                int v00 = gy * 8 + gx;
                int v10 = v00 + 1;
                int v01 = v00 + 8;
                int v11 = v01 + 1;
                double nx, ny, nz;
                tri_unit_normal(tpl_pos, base, v00, v10, v11, &nx, &ny, &nz);
                sx += nx; sy += ny; sz += nz;
                tri_unit_normal(tpl_pos, base, v00, v11, v01, &nx, &ny, &nz);
                sx += nx; sy += ny; sz += nz;
            }
        }
        double al2 = sx * sx + sy * sy + sz * sz;
        double ainv = al2 > 1.0e-18 ? 1.0 / sqrt(al2) : 1.0;
        double ax = sx * ainv;
        double ay = sy * ainv;
        double az = sz * ainv;

        double min_dot = 1.0;
        for (int gy = 0; gy < 7; gy++) {
            for (int gx = 0; gx < 7; gx++) {
                int v00 = gy * 8 + gx;
                int v10 = v00 + 1;
                int v01 = v00 + 8;
                int v11 = v01 + 1;
                double nx, ny, nz;
                tri_unit_normal(tpl_pos, base, v00, v10, v11, &nx, &ny, &nz);
                double d0 = nx * ax + ny * ay + nz * az;
                if (d0 < min_dot) min_dot = d0;
                tri_unit_normal(tpl_pos, base, v00, v11, v01, &nx, &ny, &nz);
                double d1 = nx * ax + ny * ay + nz * az;
                if (d1 < min_dot) min_dot = d1;
            }
        }
        double cutoff = 1.0;
        if (min_dot > 0.05) {
            double s2 = 1.0 - min_dot * min_dot;
            cutoff = sqrt(s2 > 0.0 ? s2 : 0.0);
        }

        int bo = t * 8;
        tpl_bounds[bo + 0] = cx;
        tpl_bounds[bo + 1] = cy;
        tpl_bounds[bo + 2] = cz;
        tpl_bounds[bo + 3] = rad;
        tpl_bounds[bo + 4] = ax;
        tpl_bounds[bo + 5] = ay;
        tpl_bounds[bo + 6] = az;
        tpl_bounds[bo + 7] = cutoff;
    }
}

static void build_instances(const double *tpl_bounds, int *inst_tpl,
                            double *inst_m, double *inst_cull) {
    uint32_t s = 324508639U;
    for (int i = 0; i < N_INSTANCES; i++) {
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
        s = lcg_next(s);
        double u5 = (double)(s & 65535U) / 65535.0;

        int tid = i % N_TEMPLATES;
        inst_tpl[i] = tid;

        double tx = (u0 - 0.5) * 40.0;
        double ty = (u1 - 0.35) * 18.0;
        double tz = (u2 - 0.5) * 40.0;
        double yaw = u3 * TWO_PI_V;
        double pitch = (u4 - 0.5) * 2.4;
        double sc = 0.55 + u5 * 1.15;

        double cy = cos_a(yaw), sy = sin_a(yaw);
        double cp = cos_a(pitch), sp = sin_a(pitch);
        /* R = Ry(yaw) * Rx(pitch) */
        double r00 = cy,      r01 = sy * sp,  r02 = sy * cp;
        double r10 = 0.0,     r11 = cp,       r12 = -sp;
        double r20 = -sy,     r21 = cy * sp,  r22 = cy * cp;

        int mo = i * 12;
        inst_m[mo + 0] = r00 * sc;
        inst_m[mo + 1] = r01 * sc;
        inst_m[mo + 2] = r02 * sc;
        inst_m[mo + 3] = tx;
        inst_m[mo + 4] = r10 * sc;
        inst_m[mo + 5] = r11 * sc;
        inst_m[mo + 6] = r12 * sc;
        inst_m[mo + 7] = ty;
        inst_m[mo + 8] = r20 * sc;
        inst_m[mo + 9] = r21 * sc;
        inst_m[mo + 10] = r22 * sc;
        inst_m[mo + 11] = tz;

        int bo = tid * 8;
        double lcx = tpl_bounds[bo + 0];
        double lcy = tpl_bounds[bo + 1];
        double lcz = tpl_bounds[bo + 2];
        double lrad = tpl_bounds[bo + 3];
        double lax = tpl_bounds[bo + 4];
        double lay = tpl_bounds[bo + 5];
        double laz = tpl_bounds[bo + 6];
        double cutoff = tpl_bounds[bo + 7];

        int co = i * 8;
        inst_cull[co + 0] = inst_m[mo + 0] * lcx + inst_m[mo + 1] * lcy + inst_m[mo + 2] * lcz + tx;
        inst_cull[co + 1] = inst_m[mo + 4] * lcx + inst_m[mo + 5] * lcy + inst_m[mo + 6] * lcz + ty;
        inst_cull[co + 2] = inst_m[mo + 8] * lcx + inst_m[mo + 9] * lcy + inst_m[mo + 10] * lcz + tz;
        inst_cull[co + 3] = lrad * sc;
        inst_cull[co + 4] = r00 * lax + r01 * lay + r02 * laz;
        inst_cull[co + 5] = r10 * lax + r11 * lay + r12 * laz;
        inst_cull[co + 6] = r20 * lax + r21 * lay + r22 * laz;
        inst_cull[co + 7] = cutoff;
    }
}

static void store_norm_plane(double *planes, int idx, double a, double b, double c, double d) {
    double inv = 1.0 / sqrt(a * a + b * b + c * c);
    int o = idx * 4;
    planes[o + 0] = a * inv;
    planes[o + 1] = b * inv;
    planes[o + 2] = c * inv;
    planes[o + 3] = d * inv;
}

static FrameCam make_frame_cam(int frame) {
    double t = (double)frame * 0.19 + 0.42;
    double yaw = t * 0.71;
    double pitch = 0.22 + 0.14 * sin_a(t * 0.85);
    double dist = 14.5 + 3.2 * cos_a(t * 0.63);
    double cy = cos_a(yaw), sy = sin_a(yaw);
    double cp = cos_a(pitch), sp = sin_a(pitch);
    double fx = -sy * cp;
    double fy = -sp;
    double fz = -cy * cp;
    double rx = cy;
    double ry = 0.0;
    double rz = -sy;
    double ux = -sy * sp;
    double uy = cp;
    double uz = -cy * sp;
    double ex = -fx * dist;
    double ey = 2.5 - fy * dist;
    double ez = -fz * dist;
    double z_a = FAR_Z / (FAR_Z - NEAR_Z);
    double z_b = -(NEAR_Z * FAR_Z) / (FAR_Z - NEAR_Z);

    double er = ex * rx + ey * ry + ez * rz;
    double eu = ex * ux + ey * uy + ez * uz;
    double ef = ex * fx + ey * fy + ez * fz;

    FrameCam fc;
    fc.ex = ex; fc.ey = ey; fc.ez = ez;
    fc.vp[0] = FSCALE * rx;   fc.vp[1] = FSCALE * ry;   fc.vp[2] = FSCALE * rz;   fc.vp[3] = -FSCALE * er;
    fc.vp[4] = -FSCALE * ux;  fc.vp[5] = -FSCALE * uy;  fc.vp[6] = -FSCALE * uz;  fc.vp[7] = FSCALE * eu;
    fc.vp[8] = z_a * fx;      fc.vp[9] = z_a * fy;      fc.vp[10] = z_a * fz;     fc.vp[11] = z_b - z_a * ef;
    fc.vp[12] = fx;           fc.vp[13] = fy;           fc.vp[14] = fz;           fc.vp[15] = -ef;

    store_norm_plane(fc.planes, 0, fc.vp[12] + fc.vp[0], fc.vp[13] + fc.vp[1],
                     fc.vp[14] + fc.vp[2], fc.vp[15] + fc.vp[3]);
    store_norm_plane(fc.planes, 1, fc.vp[12] - fc.vp[0], fc.vp[13] - fc.vp[1],
                     fc.vp[14] - fc.vp[2], fc.vp[15] - fc.vp[3]);
    store_norm_plane(fc.planes, 2, fc.vp[12] + fc.vp[4], fc.vp[13] + fc.vp[5],
                     fc.vp[14] + fc.vp[6], fc.vp[15] + fc.vp[7]);
    store_norm_plane(fc.planes, 3, fc.vp[12] - fc.vp[4], fc.vp[13] - fc.vp[5],
                     fc.vp[14] - fc.vp[6], fc.vp[15] - fc.vp[7]);
    store_norm_plane(fc.planes, 4, fc.vp[8], fc.vp[9], fc.vp[10], fc.vp[11]);
    store_norm_plane(fc.planes, 5, fc.vp[12] - fc.vp[8], fc.vp[13] - fc.vp[9],
                     fc.vp[14] - fc.vp[10], fc.vp[15] - fc.vp[11]);
    return fc;
}

static int sphere_in_frustum(const double *planes, double cx, double cy, double cz, double r) {
    double neg_r = -r;
    for (int p = 0; p < 6; p++) {
        int o = p * 4;
        double d = planes[o + 0] * cx + planes[o + 1] * cy + planes[o + 2] * cz + planes[o + 3];
        if (d < neg_r) return 0;
    }
    return 1;
}

static void run_frame(const FrameCam *fc, const double *tpl_pos, const int *inst_tpl,
                      const double *inst_m, const double *inst_cull, PipeStats *st) {
    for (int i = 0; i < N_INSTANCES; i++) {
        int co = i * 8;
        double wcx = inst_cull[co + 0];
        double wcy = inst_cull[co + 1];
        double wcz = inst_cull[co + 2];
        double wr = inst_cull[co + 3];

        if (!sphere_in_frustum(fc->planes, wcx, wcy, wcz, wr)) {
            st->frustum_culled++;
            continue;
        }

        double wax = inst_cull[co + 4];
        double way = inst_cull[co + 5];
        double waz = inst_cull[co + 6];
        double cutoff = inst_cull[co + 7];
        double dx = wcx - fc->ex;
        double dy = wcy - fc->ey;
        double dz = wcz - fc->ez;
        double dist = sqrt(dx * dx + dy * dy + dz * dz);
        if (dx * wax + dy * way + dz * waz >= cutoff * dist + wr) {
            st->cone_culled++;
            continue;
        }

        st->visible_meshlets++;
        int mo = i * 12;
        double a00 = inst_m[mo + 0], a01 = inst_m[mo + 1], a02 = inst_m[mo + 2], a03 = inst_m[mo + 3];
        double a10 = inst_m[mo + 4], a11 = inst_m[mo + 5], a12 = inst_m[mo + 6], a13 = inst_m[mo + 7];
        double a20 = inst_m[mo + 8], a21 = inst_m[mo + 9], a22 = inst_m[mo + 10], a23 = inst_m[mo + 11];

        double mvp00 = fc->vp[0] * a00 + fc->vp[1] * a10 + fc->vp[2] * a20;
        double mvp01 = fc->vp[0] * a01 + fc->vp[1] * a11 + fc->vp[2] * a21;
        double mvp02 = fc->vp[0] * a02 + fc->vp[1] * a12 + fc->vp[2] * a22;
        double mvp03 = fc->vp[0] * a03 + fc->vp[1] * a13 + fc->vp[2] * a23 + fc->vp[3];

        double mvp10 = fc->vp[4] * a00 + fc->vp[5] * a10 + fc->vp[6] * a20;
        double mvp11 = fc->vp[4] * a01 + fc->vp[5] * a11 + fc->vp[6] * a21;
        double mvp12 = fc->vp[4] * a02 + fc->vp[5] * a12 + fc->vp[6] * a22;
        double mvp13 = fc->vp[4] * a03 + fc->vp[5] * a13 + fc->vp[6] * a23 + fc->vp[7];

        double mvp20 = fc->vp[8] * a00 + fc->vp[9] * a10 + fc->vp[10] * a20;
        double mvp21 = fc->vp[8] * a01 + fc->vp[9] * a11 + fc->vp[10] * a21;
        double mvp22 = fc->vp[8] * a02 + fc->vp[9] * a12 + fc->vp[10] * a22;
        double mvp23 = fc->vp[8] * a03 + fc->vp[9] * a13 + fc->vp[10] * a23 + fc->vp[11];

        double mvp30 = fc->vp[12] * a00 + fc->vp[13] * a10 + fc->vp[14] * a20;
        double mvp31 = fc->vp[12] * a01 + fc->vp[13] * a11 + fc->vp[14] * a21;
        double mvp32 = fc->vp[12] * a02 + fc->vp[13] * a12 + fc->vp[14] * a22;
        double mvp33 = fc->vp[12] * a03 + fc->vp[13] * a13 + fc->vp[14] * a23 + fc->vp[15];

        int vbase = inst_tpl[i] * VTX_PER_MESHLET * 3;
        double bmin_x = 2.0, bmax_x = -2.0;
        double bmin_y = 2.0, bmax_y = -2.0;
        double bmin_z = 1.0, bmax_z = 0.0;
        int64_t in_clip = 0;
        int64_t near_clip = 0;

        for (int v = 0; v < VTX_PER_MESHLET; v++) {
            int vo = vbase + v * 3;
            double px = tpl_pos[vo + 0];
            double py = tpl_pos[vo + 1];
            double pz = tpl_pos[vo + 2];
            double cx = mvp00 * px + mvp01 * py + mvp02 * pz + mvp03;
            double cy = mvp10 * px + mvp11 * py + mvp12 * pz + mvp13;
            double cz = mvp20 * px + mvp21 * py + mvp22 * pz + mvp23;
            double cw = mvp30 * px + mvp31 * py + mvp32 * pz + mvp33;
            if (cw <= NEAR_EPS) {
                near_clip++;
            } else {
                double inv_w = 1.0 / cw;
                double nx = clamp_f(cx * inv_w, -2.0, 2.0);
                double ny = clamp_f(cy * inv_w, -2.0, 2.0);
                double nz = clamp_f(cz * inv_w, 0.0, 1.0);
                if (nx < bmin_x) bmin_x = nx;
                if (nx > bmax_x) bmax_x = nx;
                if (ny < bmin_y) bmin_y = ny;
                if (ny > bmax_y) bmax_y = ny;
                if (nz < bmin_z) bmin_z = nz;
                if (nz > bmax_z) bmax_z = nz;
                if (nx >= -1.0 && nx <= 1.0 && ny >= -1.0 && ny <= 1.0 && nz >= 0.0 && nz <= 1.0) {
                    in_clip++;
                }
            }
        }

        st->xformed_verts += VTX_PER_MESHLET;
        st->in_clip_verts += in_clip;
        st->near_clipped += near_clip;

        Hash64 bh = st->bbox_h;
        bh = fnv64_i64(bh, round_i64(bmin_x * 10000.0));
        bh = fnv64_i64(bh, round_i64(bmin_y * 10000.0));
        bh = fnv64_i64(bh, round_i64(bmin_z * 10000.0));
        bh = fnv64_i64(bh, round_i64(bmax_x * 10000.0));
        bh = fnv64_i64(bh, round_i64(bmax_y * 10000.0));
        bh = fnv64_i64(bh, round_i64(bmax_z * 10000.0));
        st->bbox_h = bh;
        st->vis_h = fnv64_i64(st->vis_h, (int64_t)i * 128 + in_clip);
    }
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_scale(argv[1]) : 1;
    int frames = FRAMES_PER_SCALE * scale;

    double *tpl_pos = (double *)malloc((size_t)(N_TEMPLATES * VTX_PER_MESHLET * 3) * sizeof(double));
    double *tpl_bounds = (double *)malloc((size_t)(N_TEMPLATES * 8) * sizeof(double));
    int *inst_tpl = (int *)malloc((size_t)N_INSTANCES * sizeof(int));
    double *inst_m = (double *)malloc((size_t)(N_INSTANCES * 12) * sizeof(double));
    double *inst_cull = (double *)malloc((size_t)(N_INSTANCES * 8) * sizeof(double));
    if (!tpl_pos || !tpl_bounds || !inst_tpl || !inst_m || !inst_cull) return 1;

    build_templates(tpl_pos, tpl_bounds);
    build_instances(tpl_bounds, inst_tpl, inst_m, inst_cull);

    PipeStats st;
    memset(&st, 0, sizeof(st));
    st.bbox_h.hi = 3421674724U;
    st.bbox_h.lo = 2216829733U;
    st.vis_h.hi = 3421674724U;
    st.vis_h.lo = 2216829733U;

    for (int f = 0; f < frames; f++) {
        FrameCam fc = make_frame_cam(f);
        run_frame(&fc, tpl_pos, inst_tpl, inst_m, inst_cull, &st);
    }

    printf("vulkan_meshlet_cull_transform scale=%d templates=%d vtx_per_meshlet=%d instances=%d frames=%d\n",
           scale, N_TEMPLATES, VTX_PER_MESHLET, N_INSTANCES, frames);
    printf("result frustum_culled=%lld cone_culled=%lld visible_meshlets=%lld xformed_verts=%lld"
           " in_clip_verts=%lld near_clipped=%lld bbox_fnv64=%08x%08x vis_fnv64=%08x%08x\n",
           (long long)st.frustum_culled, (long long)st.cone_culled, (long long)st.visible_meshlets,
           (long long)st.xformed_verts, (long long)st.in_clip_verts, (long long)st.near_clipped,
           st.bbox_h.hi, st.bbox_h.lo, st.vis_h.hi, st.vis_h.lo);

    free(tpl_pos);
    free(tpl_bounds);
    free(inst_tpl);
    free(inst_m);
    free(inst_cull);
    return 0;
}
