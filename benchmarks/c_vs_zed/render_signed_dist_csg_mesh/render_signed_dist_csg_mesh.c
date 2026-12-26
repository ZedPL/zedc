/*
 * 3D CSG Signed Distance Field (union / subtract / smoothMin on spheres, boxes,
 * and tori) raymarcher + tetrahedral surface normal + multi-tap Ambient Occlusion
 * on a 96x96 viewport (strict C99, IEEE-754 f64 + hardware sqrt only).
 *
 * Bit-exact counterpart of:
 *   benchmarks/c_vs_zed/render_signed_dist_csg_mesh/render_signed_dist_csg_mesh.zed
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct { double x; double y; double z; } Vec3;
typedef struct { double d; int64_t mat; } SdfRes;
typedef struct { int64_t hit; double t; int64_t mat; int64_t steps; } MarchRes;
typedef struct { uint32_t hi; uint32_t lo; } U64;
typedef struct { Vec3 col; int64_t hit; int64_t steps; int64_t ao_taps; } PixelRes;

static inline double fabs_d(double x) { return x < 0.0 ? -x : x; }
static inline double fmin_d(double a, double b) { return a < b ? a : b; }
static inline double fmax_d(double a, double b) { return a > b ? a : b; }
static inline double clamp_d(double x, double lo, double hi) {
    return x < lo ? lo : (x > hi ? hi : x);
}

static inline Vec3 v3(double x, double y, double z) {
    Vec3 r = {x, y, z};
    return r;
}
static inline Vec3 v3_add(Vec3 a, Vec3 b) { return v3(a.x + b.x, a.y + b.y, a.z + b.z); }
static inline Vec3 v3_sub(Vec3 a, Vec3 b) { return v3(a.x - b.x, a.y - b.y, a.z - b.z); }
static inline Vec3 v3_mul(Vec3 a, Vec3 b) { return v3(a.x * b.x, a.y * b.y, a.z * b.z); }
static inline Vec3 v3_scale(Vec3 a, double s) { return v3(a.x * s, a.y * s, a.z * s); }
static inline double v3_dot(Vec3 a, Vec3 b) { return a.x * b.x + a.y * b.y + a.z * b.z; }
static inline double v3_len(Vec3 a) { return sqrt(v3_dot(a, a)); }

static inline Vec3 v3_cross(Vec3 a, Vec3 b) {
    return v3(a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x);
}

static inline Vec3 v3_norm(Vec3 a) {
    double l2 = v3_dot(a, a);
    if (l2 <= 1.0e-18) return v3(0.0, 1.0, 0.0);
    double inv = 1.0 / sqrt(l2);
    return v3(a.x * inv, a.y * inv, a.z * inv);
}

static inline Vec3 v3_lerp(Vec3 a, Vec3 b, double t) {
    return v3(a.x + (b.x - a.x) * t, a.y + (b.y - a.y) * t, a.z + (b.z - a.z) * t);
}

static inline int64_t floor_i(double x) {
    int64_t t = (int64_t)x;
    return ((double)t > x) ? (t - 1) : t;
}

static inline double pow16(double x) {
    double x2 = x * x;
    double x4 = x2 * x2;
    double x8 = x4 * x4;
    return x8 * x8;
}

static inline double pow5(double x) {
    double x2 = x * x;
    return x2 * x2 * x;
}

/* --- IEEE-754 f64 bit-cast to (hi32, lo32) and 64-bit FNV-1a mixer --- */

static U64 f64_to_u64(double x) {
    U64 zero = {0U, 0U};
    if (x == 0.0) return zero;
    double ax = fabs_d(x);
    int small = (ax < 0.0009765625 && ax > 0.0);
    double m = small ? ax * 1024.0 : ax;
    int64_t e = small ? 1013 : 1023;
    while (m >= 2.0 && e < 2046) {
        m = m * 0.5;
        e += 1;
    }
    while (m > 0.0 && m < 1.0 && e > 0) {
        m = m * 2.0;
        e -= 1;
    }
    double t = (e > 0 ? m - 1.0 : m * 0.5) * 1048576.0;
    uint32_t mhi = (uint32_t)((int64_t)t) & 1048575U;
    uint32_t whi = (x < 0.0 ? 2147483648U : 0U) + (uint32_t)e * 1048576U + mhi;
    uint32_t wlo = (uint32_t)((int64_t)((t - (double)mhi) * 4294967296.0));
    U64 out = {whi, wlo};
    return out;
}

static U64 fnv64_mix_u64(U64 h, U64 w) {
    uint64_t xlo = (uint64_t)(h.lo ^ w.lo);
    uint64_t plo = xlo * 435ULL;
    uint64_t xhi = (uint64_t)(h.hi ^ w.hi);
    uint64_t nhi = (xhi * 435ULL + (xlo & 16777215ULL) * 256ULL + (plo >> 32)) & 0xffffffffULL;
    U64 out = {(uint32_t)nhi, (uint32_t)(plo & 0xffffffffULL)};
    return out;
}

static U64 fnv64_f64_bits(U64 h, double x) {
    return fnv64_mix_u64(h, f64_to_u64(x));
}

static U64 fnv64_i64(U64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    U64 w = {(uint32_t)((uv >> 32) & 0xffffffffULL), (uint32_t)(uv & 0xffffffffULL)};
    return fnv64_mix_u64(h, w);
}

/* --- 3D CSG Signed Distance Primitives & Boolean Operators --- */

static inline double sd_sphere(Vec3 p, double r) {
    return v3_len(p) - r;
}

static inline double sd_box(Vec3 p, double bx, double by, double bz) {
    double qx = fabs_d(p.x) - bx;
    double qy = fabs_d(p.y) - by;
    double qz = fabs_d(p.z) - bz;
    double ox = fmax_d(qx, 0.0);
    double oy = fmax_d(qy, 0.0);
    double oz = fmax_d(qz, 0.0);
    double out_d = sqrt(ox * ox + oy * oy + oz * oz);
    double in_d = fmin_d(fmax_d(qx, fmax_d(qy, qz)), 0.0);
    return out_d + in_d;
}

static inline double sd_torus_xz(Vec3 p, double major_r, double minor_r) {
    double qx = sqrt(p.x * p.x + p.z * p.z) - major_r;
    return sqrt(qx * qx + p.y * p.y) - minor_r;
}

static inline double sd_torus_xy(Vec3 p, double major_r, double minor_r) {
    double qx = sqrt(p.x * p.x + p.y * p.y) - major_r;
    return sqrt(qx * qx + p.z * p.z) - minor_r;
}

static inline SdfRes op_union(SdfRes a, SdfRes b) {
    return (a.d <= b.d) ? a : b;
}

static inline SdfRes op_subtract(SdfRes cutter, SdfRes base) {
    double neg_c = -cutter.d;
    if (neg_c > base.d) {
        SdfRes r = {neg_c, cutter.mat};
        return r;
    }
    return base;
}

static inline SdfRes op_smooth_min(SdfRes a, SdfRes b, double k) {
    double h = clamp_d(0.5 + 0.5 * (b.d - a.d) / k, 0.0, 1.0);
    double d = b.d + (a.d - b.d) * h - k * h * (1.0 - h);
    SdfRes r = {d, (h >= 0.5) ? a.mat : b.mat};
    return r;
}

static SdfRes map_scene(Vec3 p) {
    /* Central CSG mesh: rounded box smooth-blended with core sphere */
    SdfRes core_box = {sd_box(p, 0.62, 0.62, 0.62) - 0.06, 1};
    SdfRes core_sph = {sd_sphere(p, 0.78), 2};
    SdfRes body = op_smooth_min(core_box, core_sph, 0.14);

    /* Interlocking horizontal and vertical torus rings (union) */
    SdfRes ring_xz = {sd_torus_xz(p, 0.92, 0.14), 3};
    SdfRes ring_xy = {sd_torus_xy(v3_sub(p, v3(0.0, 0.05, 0.0)), 0.84, 0.11), 3};
    body = op_union(body, op_union(ring_xz, ring_xy));

    /* Subtract central spherical cavity and 3 orthogonal box tunnels */
    SdfRes cavity = {sd_sphere(p, 0.54), 4};
    SdfRes cut_x = {sd_box(p, 1.10, 0.24, 0.24), 4};
    SdfRes cut_y = {sd_box(p, 0.24, 1.10, 0.24), 4};
    SdfRes cut_z = {sd_box(p, 0.24, 0.24, 1.10), 4};
    SdfRes tunnels = op_union(cut_x, op_union(cut_y, cut_z));
    body = op_subtract(op_union(cavity, tunnels), body);

    /* Smooth-blended satellite spheres orbiting the CSG mesh */
    SdfRes sat1 = {sd_sphere(v3_sub(p, v3(0.88, 0.42, 0.35)), 0.24), 2};
    SdfRes sat2 = {sd_sphere(v3_sub(p, v3(-0.82, -0.22, 0.48)), 0.21), 2};
    body = op_smooth_min(body, sat1, 0.18);
    body = op_smooth_min(body, sat2, 0.16);

    /* Ground plane */
    SdfRes floor_p = {p.y + 1.12, 5};
    return op_union(body, floor_p);
}

static MarchRes raymarch(Vec3 ro, Vec3 rd) {
    double t = 0.0;
    for (int64_t step = 0; step < 96; step++) {
        Vec3 pos = v3_add(ro, v3_scale(rd, t));
        SdfRes s = map_scene(pos);
        if (s.d < 0.0005) {
            MarchRes r = {1, t, s.mat, step + 1};
            return r;
        }
        t += s.d;
        if (t > 18.0) {
            MarchRes r = {0, t, 0, step + 1};
            return r;
        }
    }
    MarchRes r = {0, t, 0, 96};
    return r;
}

static Vec3 calc_normal(Vec3 p) {
    double e = 0.0005;
    double d1 = map_scene(v3(p.x + e, p.y - e, p.z - e)).d;
    double d2 = map_scene(v3(p.x - e, p.y - e, p.z + e)).d;
    double d3 = map_scene(v3(p.x - e, p.y + e, p.z - e)).d;
    double d4 = map_scene(v3(p.x + e, p.y + e, p.z + e)).d;
    return v3_norm(v3(d1 - d2 - d3 + d4, -d1 - d2 + d3 + d4, -d1 + d2 - d3 + d4));
}

static double calc_ao(Vec3 p, Vec3 n) {
    double occ = 0.0;
    double sca = 1.0;
    for (int64_t i = 0; i < 5; i++) {
        double h = 0.04 + 0.14 * (double)i;
        double d = map_scene(v3_add(p, v3_scale(n, h))).d;
        occ += (h - d) * sca;
        sca *= 0.65;
    }
    return clamp_d(1.0 - 2.6 * occ, 0.0, 1.0);
}

static double calc_soft_shadow(Vec3 ro, Vec3 rd) {
    double res = 1.0;
    double t = 0.04;
    for (int64_t i = 0; i < 24; i++) {
        double h = map_scene(v3_add(ro, v3_scale(rd, t))).d;
        if (h < 0.0005) return 0.0;
        double pen = 8.0 * h / t;
        if (pen < res) res = pen;
        t += clamp_d(h, 0.02, 0.25);
        if (t > 8.0) break;
    }
    return clamp_d(res, 0.0, 1.0);
}

static Vec3 material_albedo(int64_t mat, Vec3 p) {
    if (mat == 1) return v3(0.76, 0.34, 0.22);
    if (mat == 2) return v3(0.24, 0.58, 0.82);
    if (mat == 3) return v3(0.84, 0.68, 0.26);
    if (mat == 4) return v3(0.32, 0.72, 0.48);
    int64_t cx = floor_i(p.x * 1.5);
    int64_t cz = floor_i(p.z * 1.5);
    int64_t chk = (cx + cz) & 1;
    return chk ? v3(0.22, 0.24, 0.28) : v3(0.66, 0.68, 0.72);
}

static PixelRes shade_pixel(Vec3 ro, Vec3 rd) {
    MarchRes mr = raymarch(ro, rd);
    Vec3 sky = v3_lerp(v3(0.74, 0.82, 0.94), v3(0.16, 0.28, 0.52), clamp_d(rd.y * 0.5 + 0.5, 0.0, 1.0));
    if (mr.hit == 0) {
        PixelRes out = {sky, 0, mr.steps, 0};
        return out;
    }
    Vec3 p = v3_add(ro, v3_scale(rd, mr.t));
    Vec3 n = calc_normal(p);
    double ao = calc_ao(p, n);
    Vec3 light_dir = v3_norm(v3(0.65, 0.82, 0.54));
    double sh = calc_soft_shadow(v3_add(p, v3_scale(n, 0.004)), light_dir);
    Vec3 alb = material_albedo(mr.mat, p);

    double ndl = fmax_d(v3_dot(n, light_dir), 0.0);
    Vec3 view_dir = v3_scale(rd, -1.0);
    Vec3 half_v = v3_norm(v3_add(light_dir, view_dir));
    double spec = pow16(fmax_d(v3_dot(n, half_v), 0.0)) * sh * (mr.mat == 5 ? 0.15 : 0.55);
    double fres = pow5(clamp_d(1.0 - fmax_d(v3_dot(n, view_dir), 0.0), 0.0, 1.0));

    Vec3 direct = v3_scale(v3_mul(alb, v3(1.18, 1.10, 0.98)), ndl * sh);
    Vec3 hemi = v3_scale(v3_mul(alb, v3(0.28, 0.36, 0.48)), (0.5 + 0.5 * n.y) * ao);
    Vec3 rim = v3_scale(v3(0.42, 0.54, 0.72), fres * ao * 0.35);
    Vec3 col = v3_add(v3_add(direct, hemi), v3_add(v3(spec, spec, spec), rim));

    double fog = 1.0 / (1.0 + 0.018 * mr.t * mr.t);
    col = v3_lerp(sky, col, fog);
    /* Reinhard tone map */
    col = v3(col.x / (1.0 + col.x), col.y / (1.0 + col.y), col.z / (1.0 + col.z));
    PixelRes out = {col, 1, mr.steps, 5};
    return out;
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (int i = 0; s[i]; i++) {
        if (s[i] < '0' || s[i] > '9') return def_val;
        int64_t next = acc * 10 + (int64_t)(s[i] - '0');
        if (next > 1000000) return def_val;
        acc = next;
    }
    return acc > 0 ? acc : def_val;
}

int main(int argc, char **argv) {
    int64_t scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int64_t width = 96;
    int64_t height = 96;
    int64_t total_pixels = width * height * scale;
    double inv_w = 1.0 / (double)width;
    double inv_h = 1.0 / (double)height;

    U64 checksum = {3421674724U, 2216829733U};
    int64_t hits = 0;
    int64_t march_steps = 0;
    int64_t ao_taps = 0;
    double sum_r = 0.0;
    double sum_g = 0.0;
    double sum_b = 0.0;

    for (int64_t f = 0; f < scale; f++) {
        double shift = (double)f * 0.12;
        Vec3 cam_pos = v3(0.55 + shift, 0.88, 3.25 - shift * 0.25);
        Vec3 cam_tgt = v3(0.0, -0.04, 0.0);
        Vec3 cw = v3_norm(v3_sub(cam_tgt, cam_pos));
        Vec3 cu = v3_norm(v3_cross(cw, v3(0.0, 1.0, 0.0)));
        Vec3 cv = v3_cross(cu, cw);

        for (int64_t py = 0; py < height; py++) {
            double v = 1.0 - 2.0 * (((double)py + 0.5) * inv_h);
            for (int64_t px = 0; px < width; px++) {
                double u = 2.0 * (((double)px + 0.5) * inv_w) - 1.0;
                Vec3 rd = v3_norm(v3_add(v3_add(v3_scale(cu, u), v3_scale(cv, v)), v3_scale(cw, 2.0)));
                PixelRes pr = shade_pixel(cam_pos, rd);
                hits += pr.hit;
                march_steps += pr.steps;
                ao_taps += pr.ao_taps;
                sum_r += pr.col.x;
                sum_g += pr.col.y;
                sum_b += pr.col.z;
                checksum = fnv64_f64_bits(checksum, pr.col.x);
                checksum = fnv64_f64_bits(checksum, pr.col.y);
                checksum = fnv64_f64_bits(checksum, pr.col.z);
                checksum = fnv64_i64(checksum, pr.hit * 1024 + pr.steps);
            }
        }
    }

    double total_lum = 0.2126 * sum_r + 0.7152 * sum_g + 0.0722 * sum_b;
    checksum = fnv64_f64_bits(checksum, total_lum);
    U64 lum_bits = f64_to_u64(total_lum);

    printf("render_signed_dist_csg_mesh scale=%lld viewport=%lldx%lld pixels=%lld "
           "hits=%lld march_steps=%lld ao_taps=%lld "
           "lum_bits=%08x%08x checksum_u64=%08x%08x\n",
           (long long)scale, (long long)width, (long long)height, (long long)total_pixels,
           (long long)hits, (long long)march_steps, (long long)ao_taps,
           lum_bits.hi, lum_bits.lo, checksum.hi, checksum.lo);
    return 0;
}
