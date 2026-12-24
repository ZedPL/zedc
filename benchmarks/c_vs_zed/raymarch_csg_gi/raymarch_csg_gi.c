/*
 * Constructive Solid Geometry (CSG) Signed-Distance-Field Sphere-Tracing Raymarcher
 * with Smooth Union/Subtraction, Tetrahedron Normals, Soft Shadows, and 2-Bounce
 * Deterministic Hemisphere Ambient Occlusion & Global Illumination.
 *
 * Strict IEEE-754 f64 + hardware sqrt only (zero libm trig/pow/exp) for 100%
 * bit-identical parity with benchmarks/c_vs_zed/raymarch_csg_gi/raymarch_csg_gi.zed.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct {
    double x;
    double y;
    double z;
} Vec3;

typedef struct {
    double d;
    int mat;
} Hit;

typedef struct {
    int hit;
    double t;
    int mat;
    int steps;
} MarchOut;

typedef struct {
    double sh;
    int steps;
} ShadowOut;

typedef struct {
    Vec3 gi;
    double ao;
    int b1_hits;
    int b2_hits;
    int gi_steps;
} GiOut;

typedef struct {
    Vec3 col;
    double ao;
    int hit;
    int p_steps;
    int sh_steps;
    int gi_steps;
    int b1_hits;
    int b2_hits;
} PixOut;

static inline double fabs_d(double x) {
    return x < 0.0 ? -x : x;
}

static inline double fmin2(double a, double b) {
    return a < b ? a : b;
}

static inline double fmax2(double a, double b) {
    return a > b ? a : b;
}

static inline double clamp_d(double x, double lo, double hi) {
    return x < lo ? lo : (x > hi ? hi : x);
}

static inline double clamp01(double x) {
    return clamp_d(x, 0.0, 1.0);
}

static inline double pow5(double x) {
    double x2 = x * x;
    return x2 * x2 * x;
}

static inline double pow24(double x) {
    double x2 = x * x;
    double x4 = x2 * x2;
    double x8 = x4 * x4;
    return x8 * x8 * x8;
}

static inline Vec3 v3(double x, double y, double z) {
    Vec3 r = {x, y, z};
    return r;
}

static inline Vec3 v3_add(Vec3 a, Vec3 b) {
    return v3(a.x + b.x, a.y + b.y, a.z + b.z);
}

static inline Vec3 v3_sub(Vec3 a, Vec3 b) {
    return v3(a.x - b.x, a.y - b.y, a.z - b.z);
}

static inline Vec3 v3_mul(Vec3 a, Vec3 b) {
    return v3(a.x * b.x, a.y * b.y, a.z * b.z);
}

static inline Vec3 v3_scale(Vec3 a, double s) {
    return v3(a.x * s, a.y * s, a.z * s);
}

static inline double v3_dot(Vec3 a, Vec3 b) {
    return a.x * b.x + a.y * b.y + a.z * b.z;
}

static inline double v3_len(Vec3 a) {
    return sqrt(v3_dot(a, a));
}

static inline Vec3 v3_cross(Vec3 a, Vec3 b) {
    return v3(
        a.y * b.z - a.z * b.y,
        a.z * b.x - a.x * b.z,
        a.x * b.y - a.y * b.x
    );
}

static inline Vec3 v3_norm(Vec3 a) {
    double len = v3_len(a);
    if (len <= 1.0e-12) {
        return v3(0.0, 0.0, 0.0);
    }
    return v3_scale(a, 1.0 / len);
}

/* Smooth polynomial CSG union, subtraction, and intersection. */
static inline double smin_poly(double a, double b, double k) {
    double h = clamp01(0.5 + 0.5 * (b - a) / k);
    return b * (1.0 - h) + a * h - k * h * (1.0 - h);
}

static inline double smax_sub(double base, double cut, double k) {
    double h = clamp01(0.5 - 0.5 * (base + cut) / k);
    return base * (1.0 - h) + (-cut) * h + k * h * (1.0 - h);
}

static inline double smax_inter(double a, double b, double k) {
    double h = clamp01(0.5 - 0.5 * (b - a) / k);
    return b * (1.0 - h) + a * h + k * h * (1.0 - h);
}

/* Signed distance primitives. */
static inline double sd_sphere(Vec3 p, Vec3 c, double r) {
    return v3_len(v3_sub(p, c)) - r;
}

static inline double sd_round_box(Vec3 p, Vec3 c, Vec3 b, double rad) {
    double qx = fabs_d(p.x - c.x) - b.x;
    double qy = fabs_d(p.y - c.y) - b.y;
    double qz = fabs_d(p.z - c.z) - b.z;
    double ox = fmax2(qx, 0.0);
    double oy = fmax2(qy, 0.0);
    double oz = fmax2(qz, 0.0);
    double out_d = sqrt(ox * ox + oy * oy + oz * oz);
    double in_d = fmin2(fmax2(qx, fmax2(qy, qz)), 0.0);
    return out_d + in_d - rad;
}

static inline double sd_torus_tilted(Vec3 p, Vec3 c, double t_maj, double t_min) {
    double dx = p.x - c.x;
    double dy = p.y - c.y;
    double dz = p.z - c.z;
    double y1 = 0.8 * dy - 0.6 * dz;
    double z1 = 0.6 * dy + 0.8 * dz;
    double x2 = 0.8 * dx - 0.6 * y1;
    double y2 = 0.6 * dx + 0.8 * y1;
    double qx = sqrt(x2 * x2 + z1 * z1) - t_maj;
    return sqrt(qx * qx + y2 * y2) - t_min;
}

static inline double sd_capsule(Vec3 p, Vec3 a, Vec3 b, double r) {
    Vec3 pa = v3_sub(p, a);
    Vec3 ba = v3_sub(b, a);
    double h = clamp01(v3_dot(pa, ba) / v3_dot(ba, ba));
    return v3_len(v3_sub(pa, v3_scale(ba, h))) - r;
}

static inline double sd_octahedron(Vec3 p, Vec3 c, double s) {
    double ax = fabs_d(p.x - c.x);
    double ay = fabs_d(p.y - c.y);
    double az = fabs_d(p.z - c.z);
    return (ax + ay + az - s) * 0.5773502691896257;
}

static inline Hit op_u(Hit a, double d, int mat) {
    if (d < a.d) {
        Hit r = {d, mat};
        return r;
    }
    return a;
}

static Hit map_scene(Vec3 p) {
    double d_floor = p.y + 1.20;
    double d_wall = p.z + 3.80;

    double d_box = sd_round_box(p, v3(0.0, -0.15, 0.0), v3(0.76, 0.68, 0.76), 0.10);
    double d_ped = sd_sphere(p, v3(0.0, -0.78, 0.0), 0.66);
    double d_crown = sd_sphere(p, v3(0.0, 0.70, 0.0), 0.40);
    double d_body = smin_poly(smin_poly(d_box, d_ped, 0.24), d_crown, 0.18);
    double d_tor = sd_torus_tilted(p, v3(0.0, 0.02, 0.0), 0.86, 0.24);
    double d_cav = sd_sphere(p, v3(0.0, 0.0, 0.22), 0.60);
    double d_center = smax_sub(smax_sub(d_body, d_tor, 0.14), d_cav, 0.10);

    double d_oct = sd_octahedron(p, v3(0.0, 0.02, 0.05), 0.36);
    double d_oct_s = sd_sphere(p, v3(0.0, 0.02, 0.05), 0.28);
    double d_core = smax_inter(d_oct, d_oct_s, 0.05);

    double d_c1 = sd_capsule(p, v3(-1.65, -1.20, -0.55), v3(-1.35, 0.65, -0.35), 0.20);
    double d_c2 = sd_capsule(p, v3(-1.35, 0.65, -0.35), v3(-0.75, 0.95, -0.95), 0.19);
    double d_arch = smin_poly(d_c1, d_c2, 0.18);

    double d_r0 = sd_sphere(p, v3(1.55, -0.35, -0.30), 0.64);
    double d_r1 = sd_sphere(p, v3(1.22, -0.05, 0.24), 0.44);
    double d_bowl = smax_sub(d_r0, d_r1, 0.10);

    double d_orb = sd_sphere(p, v3(-0.95, 1.42, 0.82), 0.24);

    Hit h = {d_floor, 1};
    h = op_u(h, d_wall, 2);
    h = op_u(h, d_center, 3);
    h = op_u(h, d_core, 4);
    h = op_u(h, d_arch, 5);
    h = op_u(h, d_bowl, 6);
    h = op_u(h, d_orb, 7);
    return h;
}

static inline double map_dist(Vec3 p) {
    return map_scene(p).d;
}

/* 4-tap tetrahedron finite-difference normal. */
static Vec3 calc_normal_tet(Vec3 p) {
    double e = 0.0005;
    double d0 = map_dist(v3(p.x + e, p.y - e, p.z - e));
    double d1 = map_dist(v3(p.x - e, p.y - e, p.z + e));
    double d2 = map_dist(v3(p.x - e, p.y + e, p.z - e));
    double d3 = map_dist(v3(p.x + e, p.y + e, p.z + e));
    return v3_norm(v3(
        d0 - d1 - d2 + d3,
        -d0 - d1 + d2 + d3,
        -d0 + d1 - d2 + d3
    ));
}

static MarchOut sphere_trace(Vec3 ro, Vec3 rd, double t_max, int max_steps, double eps) {
    double t = 0.0;
    int hit = 0;
    int mat = 0;
    int steps = 0;
    while (steps < max_steps && t < t_max && !hit) {
        Vec3 p = v3_add(ro, v3_scale(rd, t));
        Hit h = map_scene(p);
        steps += 1;
        if (h.d < eps) {
            hit = 1;
            mat = h.mat;
        } else {
            t += h.d;
        }
    }
    MarchOut out = {hit, t, mat, steps};
    return out;
}

/* Improved penumbra soft shadow march. */
static ShadowOut soft_shadow(Vec3 ro, Vec3 rd, double t_min, double t_max, double k, int max_steps) {
    double res = 1.0;
    double ph = 1.0e10;
    double t = t_min;
    int steps = 0;
    int blocked = 0;
    while (steps < max_steps && t < t_max && !blocked) {
        double h = map_dist(v3_add(ro, v3_scale(rd, t)));
        steps += 1;
        if (h < 0.0005) {
            res = 0.0;
            blocked = 1;
        } else {
            double y = (h * h) / (2.0 * ph);
            double d = sqrt(fmax2(0.0, h * h - y * y));
            double cand = (k * d) / fmax2(0.0001, t - y);
            res = fmin2(res, cand);
            ph = h;
            t += clamp_d(h, 0.015, 0.45);
        }
    }
    ShadowOut out = {clamp01(res), steps};
    return out;
}

static Vec3 sky_color(Vec3 rd) {
    double s = clamp01(0.5 * (rd.y + 1.0));
    return v3(0.42 - 0.24 * s, 0.56 - 0.20 * s, 0.78 - 0.12 * s);
}

static int floor_int(double x) {
    int i = (int)x;
    return (double)i > x ? i - 1 : i;
}

static Vec3 albedo_at(Vec3 p, int mat) {
    if (mat == 1) {
        int cx = floor_int(p.x * 1.25);
        int cz = floor_int(p.z * 1.25);
        int chk = (cx + cz) & 1;
        return chk != 0 ? v3(0.76, 0.73, 0.68) : v3(0.28, 0.30, 0.34);
    }
    if (mat == 2) {
        return v3(0.72, 0.66, 0.58);
    }
    if (mat == 3) {
        return v3(0.84, 0.80, 0.72);
    }
    if (mat == 4) {
        return v3(0.95, 0.66, 0.22);
    }
    if (mat == 5) {
        return v3(0.82, 0.34, 0.24);
    }
    if (mat == 6) {
        return v3(0.20, 0.68, 0.72);
    }
    return v3(0.98, 0.94, 0.84);
}

static Vec3 emissive_at(int mat) {
    if (mat == 4) {
        return v3(0.55, 0.32, 0.08);
    }
    if (mat == 7) {
        return v3(2.40, 2.15, 1.75);
    }
    return v3(0.0, 0.0, 0.0);
}

static uint32_t hash32(uint32_t x) {
    uint32_t a = x ^ (x >> 16);
    uint32_t b = a * 2246822519u;
    uint32_t c = b ^ (b >> 13);
    uint32_t d = c * 3266489917u;
    return d ^ (d >> 16);
}

/* Deterministic cosine-weighted hemisphere direction using exact Pythagorean rotations. */
static Vec3 hemi_dir(Vec3 n, uint32_t seed, int idx, int count) {
    Vec3 up = fabs_d(n.y) < 0.99 ? v3(0.0, 1.0, 0.0) : v3(1.0, 0.0, 0.0);
    Vec3 tu = v3_norm(v3_cross(up, n));
    Vec3 tv = v3_cross(n, tu);

    uint32_t h = hash32(seed ^ (uint32_t)(idx * 747796405u + 2891336453u));
    int a = (int)(h & 7u) + 2;
    int b = (int)((h >> 3) & 3u) + 1;
    double r2 = (double)(a * a + b * b);
    double c0 = (double)(a * a - b * b) / r2;
    double s0 = (double)(2 * a * b) / r2;
    double c1 = ((h >> 5) & 1u) != 0u ? -c0 : c0;
    double s1 = ((h >> 6) & 1u) != 0u ? -s0 : s0;
    double c = ((h >> 7) & 1u) != 0u ? s1 : c1;
    double s = ((h >> 7) & 1u) != 0u ? c1 : s1;

    double j = (double)((h >> 8) & 255u) / 256.0;
    double u = ((double)idx + 0.25 + 0.5 * j) / (double)count;
    double cos_t = sqrt(clamp01(u));
    double sin_t = sqrt(fmax2(0.0, 1.0 - cos_t * cos_t));

    return v3_norm(v3_add(
        v3_add(v3_scale(tu, c * sin_t), v3_scale(tv, s * sin_t)),
        v3_scale(n, cos_t)
    ));
}

/* 2-bounce deterministic hemisphere ambient occlusion & global illumination. */
static GiOut hemi_gi_2bounce(Vec3 p1, Vec3 n1, Vec3 sun_dir, Vec3 sun_col, uint32_t seed) {
    Vec3 gi_acc = v3(0.0, 0.0, 0.0);
    double ao_acc = 0.0;
    int b1_hits = 0;
    int b2_hits = 0;
    int gi_steps = 0;
    Vec3 orig1 = v3_add(p1, v3_scale(n1, 0.004));

    for (int i = 0; i < 4; ++i) {
        Vec3 dir1 = hemi_dir(n1, seed, i, 4);
        MarchOut m1 = sphere_trace(orig1, dir1, 10.0, 36, 0.0012);
        gi_steps += m1.steps;
        if (!m1.hit) {
            ao_acc += 1.0;
            gi_acc = v3_add(gi_acc, v3_scale(sky_color(dir1), 0.55));
        } else {
            b1_hits += 1;
            Vec3 p2 = v3_add(orig1, v3_scale(dir1, m1.t));
            Vec3 n2 = calc_normal_tet(p2);
            double ao1 = m1.t / (m1.t + 1.4);
            double ndl2 = fmax2(v3_dot(n2, sun_dir), 0.0);
            ShadowOut sh2 = soft_shadow(v3_add(p2, v3_scale(n2, 0.004)), sun_dir, 0.02, 8.0, 8.0, 16);
            gi_steps += sh2.steps;
            Vec3 direct2 = v3_scale(sun_col, ndl2 * sh2.sh);

            Vec3 gi2_acc = v3(0.0, 0.0, 0.0);
            double ao2_acc = 0.0;
            Vec3 orig2 = v3_add(p2, v3_scale(n2, 0.004));
            uint32_t seed2 = hash32(seed ^ (uint32_t)(i * 2654435761u + 17u));
            for (int j = 0; j < 2; ++j) {
                Vec3 dir2 = hemi_dir(n2, seed2, j, 2);
                MarchOut m2 = sphere_trace(orig2, dir2, 6.0, 20, 0.0020);
                gi_steps += m2.steps;
                if (!m2.hit) {
                    ao2_acc += 1.0;
                    gi2_acc = v3_add(gi2_acc, v3_scale(sky_color(dir2), 0.45));
                } else {
                    b2_hits += 1;
                    Vec3 p3 = v3_add(orig2, v3_scale(dir2, m2.t));
                    Vec3 n3 = calc_normal_tet(p3);
                    ao2_acc += m2.t / (m2.t + 1.2);
                    double ndl3 = fmax2(v3_dot(n3, sun_dir), 0.0);
                    Vec3 rad3 = v3_add(
                        emissive_at(m2.mat),
                        v3_mul(albedo_at(p3, m2.mat), v3_scale(sun_col, ndl3 * 0.65))
                    );
                    gi2_acc = v3_add(gi2_acc, rad3);
                }
            }
            double ao2 = ao2_acc * 0.5;
            Vec3 gi2 = v3_scale(gi2_acc, 0.5);
            Vec3 rad2 = v3_add(
                emissive_at(m1.mat),
                v3_mul(albedo_at(p2, m1.mat), v3_add(direct2, v3_scale(gi2, 0.70)))
            );
            ao_acc += ao1 * (0.35 + 0.65 * ao2);
            gi_acc = v3_add(gi_acc, rad2);
        }
    }

    GiOut out = {v3_scale(gi_acc, 0.25), ao_acc * 0.25, b1_hits, b2_hits, gi_steps};
    return out;
}

static PixOut shade_pixel(Vec3 ro, Vec3 rd, uint32_t seed) {
    Vec3 bg = sky_color(rd);
    MarchOut m = sphere_trace(ro, rd, 24.0, 96, 0.0006);
    if (!m.hit) {
        PixOut out = {bg, 1.0, 0, m.steps, 0, 0, 0, 0};
        return out;
    }

    Vec3 p = v3_add(ro, v3_scale(rd, m.t));
    Vec3 n = calc_normal_tet(p);
    Vec3 v = v3_scale(rd, -1.0);
    Vec3 sun_dir = v3_norm(v3(0.62, 0.78, 0.48));
    Vec3 sun_col = v3(1.32, 1.18, 0.96);

    ShadowOut sh = soft_shadow(v3_add(p, v3_scale(n, 0.003)), sun_dir, 0.025, 12.0, 12.0, 36);
    GiOut gi = hemi_gi_2bounce(p, n, sun_dir, sun_col, seed);

    Vec3 base = albedo_at(p, m.mat);
    Vec3 em = emissive_at(m.mat);
    double ndl = fmax2(v3_dot(n, sun_dir), 0.0);
    Vec3 hv = v3_norm(v3_add(sun_dir, v));
    double ndh = fmax2(v3_dot(n, hv), 0.0);
    double ndv = fmax2(v3_dot(n, v), 0.0);
    double fres = 0.04 + 0.96 * pow5(1.0 - ndv);
    double spec_str = m.mat == 4 ? 0.65 : (m.mat == 3 ? 0.35 : 0.20);

    Vec3 direct = v3_scale(sun_col, ndl * sh.sh);
    Vec3 sky_fill = v3_scale(v3(0.18, 0.24, 0.36), clamp01(0.5 + 0.5 * n.y) * gi.ao * 0.40);
    Vec3 diffuse = v3_mul(base, v3_add(v3_add(direct, v3_scale(gi.gi, 0.85)), sky_fill));
    Vec3 spec = v3_scale(sun_col, pow24(ndh) * sh.sh * spec_str * (0.35 + 0.65 * fres));
    Vec3 col = v3_add(v3_add(em, diffuse), spec);

    double fog = 1.0 / (1.0 + 0.006 * m.t * m.t);
    Vec3 final_c = v3_add(v3_scale(col, fog), v3_scale(bg, 1.0 - fog));
    PixOut out = {final_c, gi.ao, 1, m.steps, sh.steps, gi.gi_steps, gi.b1_hits, gi.b2_hits};
    return out;
}

static inline int to_u8(double c) {
    double tm = c / (1.0 + fmax2(c, 0.0));
    int q = (int)(sqrt(clamp01(tm)) * 255.0 + 0.5);
    return q < 0 ? 0 : (q > 255 ? 255 : q);
}

static inline uint64_t fnv_byte(uint64_t h, int b) {
    h ^= (uint64_t)(b & 255);
    return h * 1099511628211ULL;
}

static Vec3 camera_pos(int frame) {
    /* Rational Pythagorean orbit angles (zero trig). */
    static const int as[8] = {5, 4, 3, 2, 3, 4, 5, 6};
    static const int bs[8] = {1, 1, 1, 1, 2, 3, 2, 1};
    int k = frame & 7;
    double a = (double)as[k];
    double b = (double)bs[k];
    double r2 = a * a + b * b;
    double ca = (a * a - b * b) / r2;
    double sa = (2.0 * a * b) / r2;
    double sx = (frame & 2) != 0 ? -sa : sa;
    double cz = (frame & 4) != 0 ? (0.65 + 0.35 * ca) : ca;
    return v3(sx * 3.1, 0.72 + 0.14 * (double)(frame & 3), 2.55 + cz * 1.45);
}

static int parse_pos_int(const char *s, int def_val) {
    int acc = 0;
    int i = 0;
    if (s == NULL || s[0] == '\0') {
        return def_val;
    }
    while (s[i] != '\0') {
        int b = (unsigned char)s[i];
        if (b >= 48 && b <= 57 && acc * 10 + (b - 48) <= 1000000) {
            acc = acc * 10 + (b - 48);
        } else {
            return def_val;
        }
        i += 1;
    }
    return acc > 0 ? acc : def_val;
}

int main(int argc, char **argv) {
    int scale = argc > 1 ? parse_pos_int(argv[1], 1) : 1;
    int w = 32;
    int h = 32;
    int total_pixels = scale * w * h;
    double inv_w = 1.0 / (double)w;
    double inv_h = 1.0 / (double)h;
    Vec3 target = v3(0.0, -0.10, -0.25);

    int primary_hits = 0;
    int b1_hits = 0;
    int b2_hits = 0;
    int primary_steps = 0;
    int shadow_steps = 0;
    int gi_steps = 0;
    double ao_sum = 0.0;
    double lum_sum = 0.0;
    uint64_t fnv = 14695981039346656037ULL;

    for (int f = 0; f < scale; ++f) {
        Vec3 ro = camera_pos(f);
        Vec3 cw = v3_norm(v3_sub(target, ro));
        Vec3 cu = v3_norm(v3_cross(cw, v3(0.0, 1.0, 0.0)));
        Vec3 cv = v3_cross(cu, cw);
        for (int py = 0; py < h; ++py) {
            double vy = 1.0 - 2.0 * (((double)py + 0.5) * inv_h);
            for (int px = 0; px < w; ++px) {
                double ux = 2.0 * (((double)px + 0.5) * inv_w) - 1.0;
                Vec3 rd = v3_norm(v3_add(
                    v3_add(v3_scale(cu, ux), v3_scale(cv, vy)),
                    v3_scale(cw, 1.85)
                ));
                uint32_t seed = hash32((uint32_t)((f * 1024 + py * w + px) * 1664525u + 1013904223u));
                PixOut po = shade_pixel(ro, rd, seed);
                int r8 = to_u8(po.col.x);
                int g8 = to_u8(po.col.y);
                int b8 = to_u8(po.col.z);
                fnv = fnv_byte(fnv_byte(fnv_byte(fnv, r8), g8), b8);
                primary_hits += po.hit;
                b1_hits += po.b1_hits;
                b2_hits += po.b2_hits;
                primary_steps += po.p_steps;
                shadow_steps += po.sh_steps;
                gi_steps += po.gi_steps;
                ao_sum += po.ao;
                lum_sum += (0.2126 * (double)r8 + 0.7152 * (double)g8 + 0.0722 * (double)b8) / 255.0;
            }
        }
    }

    int mean_ao_e6 = (int)(ao_sum / (double)total_pixels * 1.0e6 + 0.5);
    int mean_lum_e6 = (int)(lum_sum / (double)total_pixels * 1.0e6 + 0.5);
    printf(
        "raymarch_csg_gi scale=%d frames=%d width=%d height=%d pixels=%d b1_rays=4 b2_rays=2\n",
        scale, scale, w, h, total_pixels
    );
    printf(
        "result primary_hits=%d b1_hits=%d b2_hits=%d primary_steps=%d shadow_steps=%d "
        "gi_steps=%d mean_ao_e6=%d mean_lum_e6=%d fnv64=%016llx\n",
        primary_hits, b1_hits, b2_hits, primary_steps, shadow_steps,
        gi_steps, mean_ao_e6, mean_lum_e6, (unsigned long long)fnv
    );
    return 0;
}
