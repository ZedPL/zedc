/* Deterministic 3D Marching Cubes Isosurface Polygonization with Analytical Gradient Normals
 * over a Composite CSG + Gyroid Signed-Distance Field (256-case watertight Montani-Scateni-Scopigno
 * lookup table, 2-slice Z streaming, analytical forward-mode SDF gradients, divergence-theorem
 * volume & area integration, FNV-1a 64-bit checksum).
 * C99 reference implementation matching render_sdf_marching_cubes.zed bit-for-bit.
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>

#define GRID_N 32
#define GRID_P 33
#define SLICE_LEN 1089
#define DOMAIN_MIN -2.0
#define VOXEL_H 0.125
#define PI_VAL 3.14159265358979323846
#define HALF_PI 1.57079632679489661923
#define TWO_PI 6.28318530717958647692
#define M32_MASK 4294967295ULL
#define FNV_INIT_HI 3421674724ULL
#define FNV_INIT_LO 2216829733ULL
#define QUANT_SCALE 16384.0
#define QUANT_BIAS 524288

typedef struct {
    double x, y, z;
} Vec3;

typedef struct {
    double d, gx, gy, gz;
} SdfGrad;

typedef struct {
    int64_t active_cells;
    int64_t tris;
    double area;
    double vol;
    double align;
    uint64_t fnv_hi;
    uint64_t fnv_lo;
} AccState;

static const int FACE_CORNERS[24] = {
    0, 3, 2, 1, 4, 5, 6, 7, 0, 1, 5, 4, 2, 3, 7, 6, 0, 4, 7, 3, 1, 2, 6, 5,
};

static const int FACE_EDGES[24] = {
    3, 2, 1, 0, 4, 5, 6, 7, 0, 9, 4, 8, 2, 11, 6, 10, 8, 7, 11, 3, 1, 10, 5, 9,
};

static const int EDGE_FACE_MASK[12] = {5, 33, 9, 17, 6, 34, 10, 18, 20, 36, 40, 24};

static const int EDGE_C0[12] = {0, 1, 2, 3, 4, 5, 6, 7, 0, 1, 2, 3};
static const int EDGE_C1[12] = {1, 2, 3, 0, 5, 6, 7, 4, 4, 5, 6, 7};

static inline double fabs_d(double x) { return x < 0.0 ? 0.0 - x : x; }
static inline double fmax2(double a, double b) { return a > b ? a : b; }
static inline double clamp_d(double x, double lo, double hi) {
    return x < lo ? lo : (x > hi ? hi : x);
}
static inline double sign_d(double x) { return x < 0.0 ? -1.0 : 1.0; }

static inline Vec3 v3(double x, double y, double z) {
    Vec3 r = {x, y, z};
    return r;
}
static inline Vec3 vadd(Vec3 a, Vec3 b) { return v3(a.x + b.x, a.y + b.y, a.z + b.z); }
static inline Vec3 vsub(Vec3 a, Vec3 b) { return v3(a.x - b.x, a.y - b.y, a.z - b.z); }
static inline double vdot(Vec3 a, Vec3 b) { return a.x * b.x + a.y * b.y + a.z * b.z; }
static inline Vec3 vcross(Vec3 a, Vec3 b) {
    return v3(a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x);
}
static inline Vec3 vnorm(Vec3 a) {
    double l = sqrt(vdot(a, a));
    if (l <= 1.0e-12) return v3(0.0, 1.0, 0.0);
    double inv = 1.0 / l;
    return v3(a.x * inv, a.y * inv, a.z * inv);
}

static double poly_sin(double x_in) {
    double x = x_in;
    while (x > PI_VAL || x < 0.0 - PI_VAL) {
        x = x > PI_VAL ? x - TWO_PI : x + TWO_PI;
    }
    double xf = x > HALF_PI ? PI_VAL - x : (x < 0.0 - HALF_PI ? 0.0 - PI_VAL - x : x);
    double sq = xf * xf;
    double p1 = 0.0000027557319223985893 + sq * (0.0 - 0.00000002505210838544172);
    double p3 = 0.008333333333333333 + sq * (0.0 - 0.0001984126984126984 + sq * p1);
    return xf * (1.0 + sq * (0.0 - 0.16666666666666666 + sq * p3));
}

static inline double poly_cos(double x) { return poly_sin(x + HALF_PI); }

static inline SdfGrad sg(double d, double gx, double gy, double gz) {
    SdfGrad r = {d, gx, gy, gz};
    return r;
}

static SdfGrad sdf_sphere(Vec3 p, Vec3 c, double r) {
    double qx = p.x - c.x, qy = p.y - c.y, qz = p.z - c.z;
    double l = sqrt(qx * qx + qy * qy + qz * qz);
    if (l <= 1.0e-12) return sg(0.0 - r, 0.0, 1.0, 0.0);
    double inv = 1.0 / l;
    return sg(l - r, qx * inv, qy * inv, qz * inv);
}

static SdfGrad sdf_round_box(Vec3 p, double bx, double by, double bz, double rad) {
    double qx = fabs_d(p.x) - bx;
    double qy = fabs_d(p.y) - by;
    double qz = fabs_d(p.z) - bz;
    double sx = sign_d(p.x), sy = sign_d(p.y), sz = sign_d(p.z);
    double m = fmax2(qx, fmax2(qy, qz));
    if (m > 0.0) {
        double ox = fmax2(qx, 0.0), oy = fmax2(qy, 0.0), oz = fmax2(qz, 0.0);
        double l = sqrt(ox * ox + oy * oy + oz * oz);
        double inv = l <= 1.0e-12 ? 0.0 : 1.0 / l;
        return sg(l - rad, ox * inv * sx, oy * inv * sy, oz * inv * sz);
    }
    if (qx >= qy && qx >= qz) return sg(qx - rad, sx, 0.0, 0.0);
    if (qy >= qz) return sg(qy - rad, 0.0, sy, 0.0);
    return sg(qz - rad, 0.0, 0.0, sz);
}

static SdfGrad sdf_torus(Vec3 p, Vec3 c, double big_r, double sm_r) {
    double qx = p.x - c.x, qy = p.y - c.y, qz = p.z - c.z;
    double rho = sqrt(qx * qx + qz * qz);
    double u = rho - big_r;
    double l = sqrt(u * u + qy * qy);
    double drx = rho <= 1.0e-12 ? 1.0 : qx / rho;
    double drz = rho <= 1.0e-12 ? 0.0 : qz / rho;
    if (l <= 1.0e-12) return sg(0.0 - sm_r, 0.0, 1.0, 0.0);
    double ul = u / l;
    return sg(l - sm_r, ul * drx, qy / l, ul * drz);
}

static SdfGrad sdf_cyl_y(Vec3 p, double rad, double half_h) {
    double rho = sqrt(p.x * p.x + p.z * p.z);
    double dx = rho - rad;
    double dy = fabs_d(p.y) - half_h;
    double sy = sign_d(p.y);
    double drx = rho <= 1.0e-12 ? 1.0 : p.x / rho;
    double drz = rho <= 1.0e-12 ? 0.0 : p.z / rho;
    if (dx > 0.0 || dy > 0.0) {
        double ox = fmax2(dx, 0.0), oy = fmax2(dy, 0.0);
        double l = sqrt(ox * ox + oy * oy);
        double inv = l <= 1.0e-12 ? 0.0 : 1.0 / l;
        double gr = ox * inv;
        return sg(l, gr * drx, oy * inv * sy, gr * drz);
    }
    if (dx >= dy) return sg(dx, drx, 0.0, drz);
    return sg(dy, 0.0, sy, 0.0);
}

static SdfGrad csg_smin(SdfGrad a, SdfGrad b, double k) {
    double h = clamp_d(0.5 + 0.5 * (b.d - a.d) / k, 0.0, 1.0);
    double d = b.d + (a.d - b.d) * h - k * h * (1.0 - h);
    double omh = 1.0 - h;
    return sg(d, a.gx * h + b.gx * omh, a.gy * h + b.gy * omh, a.gz * h + b.gz * omh);
}

static SdfGrad csg_smax(SdfGrad a, SdfGrad b, double k) {
    double h = clamp_d(0.5 - 0.5 * (b.d - a.d) / k, 0.0, 1.0);
    double d = b.d + (a.d - b.d) * h + k * h * (1.0 - h);
    double omh = 1.0 - h;
    return sg(d, a.gx * h + b.gx * omh, a.gy * h + b.gy * omh, a.gz * h + b.gz * omh);
}

static SdfGrad csg_ssub(SdfGrad a, SdfGrad b, double k) {
    double h = clamp_d(0.5 - 0.5 * (a.d + b.d) / k, 0.0, 1.0);
    double d = a.d + (0.0 - b.d - a.d) * h + k * h * (1.0 - h);
    double omh = 1.0 - h;
    return sg(d, a.gx * omh - b.gx * h, a.gy * omh - b.gy * h, a.gz * omh - b.gz * h);
}

static SdfGrad scene_sdf_grad(Vec3 p, double phase) {
    SdfGrad box = sdf_round_box(p, 0.92, 0.92, 0.92, 0.14);
    SdfGrad sph = sdf_sphere(p, v3(0.0, 0.0, 0.0), 1.30);
    SdfGrad body = csg_smax(box, sph, 0.12);
    SdfGrad tor = sdf_torus(p, v3(0.0, 0.06, 0.0), 1.06, 0.24);
    SdfGrad uni = csg_smin(body, tor, 0.16);
    SdfGrad cy = sdf_cyl_y(p, 0.44, 1.60);
    SdfGrad cx_r = sdf_cyl_y(v3(p.y, p.x, p.z), 0.40, 1.60);
    SdfGrad cx = sg(cx_r.d, cx_r.gy, cx_r.gx, cx_r.gz);
    SdfGrad cz_r = sdf_cyl_y(v3(p.x, p.z, p.y), 0.40, 1.60);
    SdfGrad cz = sg(cz_r.d, cz_r.gx, cz_r.gz, cz_r.gy);
    SdfGrad sub1 = csg_ssub(uni, cy, 0.10);
    SdfGrad sub2 = csg_ssub(sub1, cx, 0.10);
    SdfGrad base = csg_ssub(sub2, cz, 0.10);
    double w = 3.2;
    double wx = w * p.x + phase, wy = w * p.y, wz = w * p.z - phase * 0.5;
    double sx = poly_sin(wx), cx_v = poly_cos(wx);
    double sy = poly_sin(wy), cy_v = poly_cos(wy);
    double sz = poly_sin(wz), cz_v = poly_cos(wz);
    double amp = 0.042;
    double gd = sx * cy_v + sy * cz_v + sz * cx_v;
    double ggx = w * (cx_v * cy_v - sz * sx);
    double ggy = w * (cy_v * cz_v - sx * sy);
    double ggz = w * (cz_v * cx_v - sy * sz);
    return sg(base.d + amp * gd, base.gx + amp * ggx, base.gy + amp * ggy, base.gz + amp * ggz);
}

static void build_mc_table(int tri_table[4096]) {
    for (int i = 0; i < 4096; i++) tri_table[i] = -1;
    for (int mask = 0; mask < 256; mask++) {
        int nxt[12];
        for (int e = 0; e < 12; e++) nxt[e] = -1;
        for (int fi = 0; fi < 6; fi++) {
            int b[4], fe[4];
            for (int k = 0; k < 4; k++) {
                b[k] = (mask >> FACE_CORNERS[fi * 4 + k]) & 1;
                fe[k] = FACE_EDGES[fi * 4 + k];
            }
            int ent[2], ext[2], ne = 0, nx = 0;
            for (int k = 0; k < 4; k++) {
                int kn = (k + 1) & 3;
                if (b[k] == 0 && b[kn] == 1) ent[ne++] = k;
                if (b[k] == 1 && b[kn] == 0) ext[nx++] = k;
            }
            if (ne == 1) {
                nxt[fe[ent[0]]] = fe[ext[0]];
            } else if (ne == 2) {
                for (int k = 0; k < 4; k++) {
                    if (b[k] == 1) nxt[fe[(k + 3) & 3]] = fe[k];
                }
            }
        }
        int vis[12] = {0};
        int out_pos = mask * 16;
        for (int e0 = 0; e0 < 12; e0++) {
            if (nxt[e0] != -1 && !vis[e0]) {
                int cyc[12], len = 0, cur = e0;
                while (!vis[cur]) {
                    vis[cur] = 1;
                    cyc[len++] = cur;
                    cur = nxt[cur];
                }
                int piv = 0;
                if (len >= 4) {
                    for (int r = 0; r < len; r++) {
                        int ok = 1;
                        for (int k = 2; k < len - 1; k++) {
                            if ((EDGE_FACE_MASK[cyc[r]] & EDGE_FACE_MASK[cyc[(r + k) % len]]) != 0) {
                                ok = 0;
                                break;
                            }
                        }
                        if (ok) {
                            piv = r;
                            break;
                        }
                    }
                }
                for (int k = 1; k < len - 1; k++) {
                    tri_table[out_pos++] = cyc[piv];
                    tri_table[out_pos++] = cyc[(piv + k) % len];
                    tri_table[out_pos++] = cyc[(piv + k + 1) % len];
                }
            }
        }
    }
}

static void eval_slice(int gz, double phase, double slice[SLICE_LEN]) {
    double wz = DOMAIN_MIN + (double)gz * VOXEL_H;
    for (int gy = 0; gy < GRID_P; gy++) {
        double wy = DOMAIN_MIN + (double)gy * VOXEL_H;
        for (int gx = 0; gx < GRID_P; gx++) {
            double wx = DOMAIN_MIN + (double)gx * VOXEL_H;
            slice[gy * GRID_P + gx] = scene_sdf_grad(v3(wx, wy, wz), phase).d;
        }
    }
}

static inline double corner_val(int c, int cx, int cy, const double *s0, const double *s1) {
    int dx = (c == 1 || c == 2 || c == 5 || c == 6) ? 1 : 0;
    int dy = (c == 2 || c == 3 || c == 6 || c == 7) ? 1 : 0;
    int idx = (cy + dy) * GRID_P + (cx + dx);
    return c < 4 ? s0[idx] : s1[idx];
}

static inline Vec3 corner_pos(int c, int cx, int cy, int cz) {
    int dx = (c == 1 || c == 2 || c == 5 || c == 6) ? 1 : 0;
    int dy = (c == 2 || c == 3 || c == 6 || c == 7) ? 1 : 0;
    int dz = c >= 4 ? 1 : 0;
    return v3(
        DOMAIN_MIN + (double)(cx + dx) * VOXEL_H,
        DOMAIN_MIN + (double)(cy + dy) * VOXEL_H,
        DOMAIN_MIN + (double)(cz + dz) * VOXEL_H
    );
}

static Vec3 interp_edge(
    int e, int cx, int cy, int cz, const double *s0, const double *s1, double iso
) {
    int c0 = EDGE_C0[e], c1 = EDGE_C1[e];
    double v0 = corner_val(c0, cx, cy, s0, s1);
    double v1 = corner_val(c1, cx, cy, s0, s1);
    double dv = v1 - v0;
    double t = fabs_d(dv) < 1.0e-12 ? 0.5 : clamp_d((iso - v0) / dv, 0.0, 1.0);
    Vec3 p0 = corner_pos(c0, cx, cy, cz);
    Vec3 p1 = corner_pos(c1, cx, cy, cz);
    return v3(p0.x + (p1.x - p0.x) * t, p0.y + (p1.y - p0.y) * t, p0.z + (p1.z - p0.z) * t);
}

static inline void fnv_byte(AccState *st, uint64_t b) {
    uint64_t xlo = st->fnv_lo ^ (b & 255ULL);
    uint64_t nlo = xlo * 435ULL;
    st->fnv_hi = (st->fnv_hi * 435ULL + xlo * 256ULL + (nlo >> 32)) & M32_MASK;
    st->fnv_lo = nlo & M32_MASK;
}

static inline void fnv_q(AccState *st, double v) {
    double scaled = v * QUANT_SCALE;
    int64_t qi = (int64_t)(scaled >= 0.0 ? scaled + 0.5 : scaled - 0.5) + QUANT_BIAS;
    uint64_t u = (uint64_t)(qi < 0 ? 0 : qi);
    fnv_byte(st, u & 255ULL);
    fnv_byte(st, (u >> 8) & 255ULL);
    fnv_byte(st, (u >> 16) & 255ULL);
}

static void fnv_vec3(AccState *st, Vec3 v) {
    fnv_q(st, v.x);
    fnv_q(st, v.y);
    fnv_q(st, v.z);
}

static void march_pass(
    const int tri_table[4096], double iso, double phase, AccState *st
) {
    double buf_a[SLICE_LEN], buf_b[SLICE_LEN];
    double *s0 = buf_a, *s1 = buf_b;
    eval_slice(0, phase, s0);
    for (int cz = 0; cz < GRID_N; cz++) {
        eval_slice(cz + 1, phase, s1);
        for (int cy = 0; cy < GRID_N; cy++) {
            for (int cx = 0; cx < GRID_N; cx++) {
                int idx00 = cy * GRID_P + cx;
                int idx10 = idx00 + 1;
                int idx01 = idx00 + GRID_P;
                int idx11 = idx01 + 1;
                int mask = 0;
                if (s0[idx00] < iso) mask |= 1;
                if (s0[idx10] < iso) mask |= 2;
                if (s0[idx11] < iso) mask |= 4;
                if (s0[idx01] < iso) mask |= 8;
                if (s1[idx00] < iso) mask |= 16;
                if (s1[idx10] < iso) mask |= 32;
                if (s1[idx11] < iso) mask |= 64;
                if (s1[idx01] < iso) mask |= 128;
                if (mask == 0 || mask == 255) continue;
                st->active_cells += 1;
                int base = mask * 16;
                for (int k = 0; k < 15; k += 3) {
                    int e0 = tri_table[base + k];
                    if (e0 < 0) break;
                    int e1 = tri_table[base + k + 1];
                    int e2 = tri_table[base + k + 2];
                    Vec3 p0 = interp_edge(e0, cx, cy, cz, s0, s1, iso);
                    Vec3 p1 = interp_edge(e1, cx, cy, cz, s0, s1, iso);
                    Vec3 p2 = interp_edge(e2, cx, cy, cz, s0, s1, iso);
                    SdfGrad g0 = scene_sdf_grad(p0, phase);
                    SdfGrad g1 = scene_sdf_grad(p1, phase);
                    SdfGrad g2 = scene_sdf_grad(p2, phase);
                    Vec3 n0 = vnorm(v3(g0.gx, g0.gy, g0.gz));
                    Vec3 n1 = vnorm(v3(g1.gx, g1.gy, g1.gz));
                    Vec3 n2 = vnorm(v3(g2.gx, g2.gy, g2.gz));
                    Vec3 cr = vcross(vsub(p1, p0), vsub(p2, p0));
                    double cr_len = sqrt(vdot(cr, cr));
                    st->area += 0.5 * cr_len;
                    st->vol += vdot(p0, vcross(p1, p2)) / 6.0;
                    Vec3 ng = cr_len <= 1.0e-12 ? v3(0.0, 1.0, 0.0)
                                                : v3(cr.x / cr_len, cr.y / cr_len, cr.z / cr_len);
                    Vec3 na = vnorm(vadd(vadd(n0, n1), n2));
                    st->align += vdot(na, ng);
                    st->tris += 1;
                    fnv_vec3(st, p0);
                    fnv_vec3(st, p1);
                    fnv_vec3(st, p2);
                    fnv_vec3(st, n0);
                    fnv_vec3(st, n1);
                    fnv_vec3(st, n2);
                }
            }
        }
        double *tmp = s0;
        s0 = s1;
        s1 = tmp;
    }
}

static int parse_scale(const char *s) {
    if (!s || !s[0]) return 1;
    int64_t acc = 0;
    for (int i = 0; s[i]; i++) {
        int d = (int)s[i] - 48;
        if (d < 0 || d > 9 || acc * 10 + d > 1000000) return 1;
        acc = acc * 10 + d;
    }
    return acc > 0 ? (int)acc : 1;
}

int main(int argc, char **argv) {
    int scale = argc > 1 ? parse_scale(argv[1]) : 1;
    int tri_table[4096];
    build_mc_table(tri_table);
    AccState st = {0, 0, 0.0, 0.0, 0.0, FNV_INIT_HI, FNV_INIT_LO};
    for (int p = 0; p < scale; p++) {
        double iso = -0.075 + 0.025 * (double)p;
        double phase = 0.35 * (double)p;
        march_pass(tri_table, iso, phase, &st);
    }
    int64_t area_e4 = (int64_t)(st.area * 1.0e4 + 0.5);
    int64_t vol_e4 = (int64_t)(st.vol >= 0.0 ? st.vol * 1.0e4 + 0.5 : st.vol * 1.0e4 - 0.5);
    int64_t align_e6 =
        st.tris > 0 ? (int64_t)((st.align / (double)st.tris) * 1.0e6 + 0.5) : 0;
    printf("render_sdf_marching_cubes scale=%d grid=%dx%dx%d passes=%d\n",
           scale, GRID_N, GRID_N, GRID_N, scale);
    printf("result active_cells=%lld tris=%lld verts=%lld area_e4=%lld vol_e4=%lld "
           "align_e6=%lld fnv64=%08llx%08llx\n",
           (long long)st.active_cells,
           (long long)st.tris,
           (long long)(st.tris * 3),
           (long long)area_e4,
           (long long)vol_e4,
           (long long)align_e6,
           (unsigned long long)st.fnv_hi,
           (unsigned long long)st.fnv_lo);
    return 0;
}
