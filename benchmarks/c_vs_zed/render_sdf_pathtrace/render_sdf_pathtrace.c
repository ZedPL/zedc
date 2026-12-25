/*
 * 3D CSG SDF Sphere-Tracing Renderer:
 *   - Smooth-min metaballs, tilted torus, CSG-carved rounded box, mirror sphere, checkered floor
 *   - 4-tap tetrahedron finite-difference normals
 *   - Improved soft-shadow penumbra marching (2 lights)
 *   - 5-tap SDF ambient occlusion + hemisphere GI
 *   - 2-bounce Schlick-Fresnel specular reflections
 *
 * Strict IEEE-754 double + hardware sqrt() only (zero libm trig/pow/exp) for
 * 100% bit-identical parity with render_sdf_pathtrace.zed.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct {
    double x, y, z;
} Vec3;

typedef struct {
    double d;
    int64_t mat;
} Hit;

typedef struct {
    int64_t hit;
    double t;
    int64_t mat;
    int64_t steps;
} MarchOut;

typedef struct {
    double sh;
    int64_t steps;
} ShadowOut;

typedef struct {
    Vec3 alb;
    double met;
    double rgh;
    double f0;
} Mat;

typedef struct {
    Vec3 col;
    int64_t p_hit;
    int64_t r_hits;
    int64_t steps;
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
    if (x < lo) {
        return lo;
    }
    if (x > hi) {
        return hi;
    }
    return x;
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

static inline Vec3 v3_cross(Vec3 a, Vec3 b) {
    return v3(a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x);
}

static inline double v3_len(Vec3 a) {
    return sqrt(v3_dot(a, a));
}

static inline Vec3 v3_norm(Vec3 a) {
    double l = v3_len(a);
    if (l > 1.0e-12) {
        double inv = 1.0 / l;
        return v3_scale(a, inv);
    }
    return v3(0.0, 1.0, 0.0);
}

static inline Vec3 v3_reflect(Vec3 d, Vec3 n) {
    return v3_sub(d, v3_scale(n, 2.0 * v3_dot(d, n)));
}

static inline Vec3 v3_lerp(Vec3 a, Vec3 b, double t) {
    return v3(a.x + (b.x - a.x) * t, a.y + (b.y - a.y) * t, a.z + (b.z - a.z) * t);
}

static inline double smin_poly(double a, double b, double k) {
    double h = fmax2(k - fabs_d(a - b), 0.0) / k;
    return fmin2(a, b) - h * h * k * 0.25;
}

static inline double sd_sphere(Vec3 p, Vec3 c, double r) {
    return v3_len(v3_sub(p, c)) - r;
}

static inline double sd_round_box(Vec3 p, Vec3 b, double rad) {
    double qx = fabs_d(p.x) - b.x;
    double qy = fabs_d(p.y) - b.y;
    double qz = fabs_d(p.z) - b.z;
    double ox = fmax2(qx, 0.0);
    double oy = fmax2(qy, 0.0);
    double oz = fmax2(qz, 0.0);
    return sqrt(ox * ox + oy * oy + oz * oz) + fmin2(fmax2(qx, fmax2(qy, qz)), 0.0) - rad;
}

static inline double sd_torus_tilted(Vec3 p, Vec3 c, double t_maj, double t_min) {
    double dx = p.x - c.x;
    double dy = p.y - c.y;
    double dz = p.z - c.z;
    /* Exact rational rotation: X by (3/5, 4/5), then Z by (5/13, 12/13). */
    double y1 = 0.6 * dy - 0.8 * dz;
    double z1 = 0.8 * dy + 0.6 * dz;
    double x2 = (5.0 / 13.0) * dx - (12.0 / 13.0) * y1;
    double y2 = (12.0 / 13.0) * dx + (5.0 / 13.0) * y1;
    double qx = sqrt(x2 * x2 + z1 * z1) - t_maj;
    return sqrt(qx * qx + y2 * y2) - t_min;
}

static inline double sd_csg_box(Vec3 p) {
    double dx = p.x - 0.18;
    double dy = p.y + 0.48;
    double dz = p.z - 0.68;
    /* Rotate around Y by (4/5, 3/5). */
    double rx = 0.8 * dx + 0.6 * dz;
    double rz = -0.6 * dx + 0.8 * dz;
    double d_box = sd_round_box(v3(rx, dy, rz), v3(0.36, 0.36, 0.36), 0.06);
    double d_cut1 = sd_sphere(v3(rx, dy, rz), v3(0.0, 0.0, 0.0), 0.44);
    double d_cut2 = sd_sphere(v3(rx, dy, rz), v3(0.26, 0.24, 0.24), 0.22);
    double d_carved = fmax2(d_box, -d_cut1);
    return fmax2(d_carved, -d_cut2);
}

static Hit map_scene(Vec3 p) {
    double d_best = p.y + 1.0;
    int64_t m_best = 1;

    /* Smooth-min metaball cluster (3 organic spheres). */
    double s1 = sd_sphere(p, v3(-0.92, -0.18, -0.28), 0.56);
    double s2 = sd_sphere(p, v3(-0.24, 0.30, -0.52), 0.46);
    double s3 = sd_sphere(p, v3(-0.68, 0.56, 0.14), 0.36);
    double d_meta = smin_poly(smin_poly(s1, s2, 0.45), s3, 0.40);
    if (d_meta < d_best) {
        d_best = d_meta;
        m_best = 2;
    }

    /* Tilted torus. */
    double d_tor = sd_torus_tilted(p, v3(0.96, 0.08, -0.32), 0.54, 0.18);
    if (d_tor < d_best) {
        d_best = d_tor;
        m_best = 3;
    }

    /* CSG hollowed rounded box. */
    double d_box = sd_csg_box(p);
    if (d_box < d_best) {
        d_best = d_box;
        m_best = 4;
    }

    /* Floating polished chrome sphere inside torus ring. */
    double d_orb = sd_sphere(p, v3(0.96, 0.08, -0.32), 0.22);
    if (d_orb < d_best) {
        d_best = d_orb;
        m_best = 5;
    }

    Hit r = {d_best, m_best};
    return r;
}

static inline double map_dist(Vec3 p) {
    return map_scene(p).d;
}

static Vec3 calc_normal(Vec3 p) {
    double h = 5.0e-4;
    double d0 = map_dist(v3(p.x + h, p.y - h, p.z - h));
    double d1 = map_dist(v3(p.x - h, p.y - h, p.z + h));
    double d2 = map_dist(v3(p.x - h, p.y + h, p.z - h));
    double d3 = map_dist(v3(p.x + h, p.y + h, p.z + h));
    return v3_norm(v3(d0 - d1 - d2 + d3, -d0 - d1 + d2 + d3, -d0 + d1 - d2 + d3));
}

static MarchOut raymarch(Vec3 ro, Vec3 rd, double t_min, double t_max, int64_t max_steps) {
    double t = t_min;
    int64_t steps = 0;
    while (steps < max_steps && t < t_max) {
        Hit h = map_scene(v3_add(ro, v3_scale(rd, t)));
        steps = steps + 1;
        if (h.d < 1.0e-4) {
            MarchOut out = {1, t, h.mat, steps};
            return out;
        }
        t = t + h.d;
    }
    MarchOut miss = {0, t, 0, steps};
    return miss;
}

static ShadowOut soft_shadow(Vec3 ro, Vec3 rd, double t_min, double t_max, double k, int64_t max_steps) {
    double res = 1.0;
    double ph = 1.0e10;
    double t = t_min;
    int64_t steps = 0;
    while (steps < max_steps && t < t_max) {
        double h = map_dist(v3_add(ro, v3_scale(rd, t)));
        steps = steps + 1;
        if (h < 1.0e-4) {
            ShadowOut out = {0.0, steps};
            return out;
        }
        double y = h * h / (2.0 * ph);
        double d = sqrt(fmax2(0.0, h * h - y * y));
        double denom = fmax2(1.0e-5, t - y);
        res = fmin2(res, k * d / denom);
        ph = h;
        t = t + clamp_d(h, 0.02, 0.35);
    }
    ShadowOut out = {clamp01(res), steps};
    return out;
}

static double calc_ao(Vec3 p, Vec3 n) {
    double occ = 0.0;
    double sca = 1.0;
    for (int64_t i = 0; i < 5; i++) {
        double h = 0.03 + 0.13 * (double)i;
        double d = map_dist(v3_add(p, v3_scale(n, h)));
        occ = occ + (h - d) * sca;
        sca = sca * 0.65;
    }
    return clamp01(1.0 - 2.4 * occ);
}

static inline int64_t floor_int(double x) {
    int64_t i = (int64_t)x;
    return (double)i > x ? i - 1 : i;
}

static Mat get_material(Vec3 p, int64_t mat) {
    if (mat == 1) {
        int64_t cx = floor_int(p.x * 1.25);
        int64_t cz = floor_int(p.z * 1.25);
        Vec3 alb = ((cx + cz) & 1) != 0 ? v3(0.76, 0.74, 0.70) : v3(0.24, 0.27, 0.32);
        Mat m = {alb, 0.10, 0.55, 0.08};
        return m;
    }
    if (mat == 2) {
        Mat m = {v3(0.84, 0.28, 0.22), 0.35, 0.25, 0.18};
        return m;
    }
    if (mat == 3) {
        Mat m = {v3(0.92, 0.72, 0.28), 0.75, 0.18, 0.52};
        return m;
    }
    if (mat == 4) {
        Mat m = {v3(0.22, 0.66, 0.74), 0.25, 0.32, 0.16};
        return m;
    }
    Mat m = {v3(0.90, 0.92, 0.96), 0.92, 0.08, 0.78};
    return m;
}

static Vec3 sky_color(Vec3 rd) {
    double t = clamp01(0.5 * (rd.y + 1.0));
    Vec3 base = v3_lerp(v3(0.72, 0.78, 0.88), v3(0.16, 0.34, 0.68), t);
    Vec3 sun_dir = v3_norm(v3(0.65, 0.82, 0.45));
    double s = fmax2(0.0, v3_dot(rd, sun_dir));
    double glow = pow24(s);
    return v3_add(base, v3_scale(v3(1.4, 1.2, 0.95), glow));
}

static PixOut trace_pixel(Vec3 ro0, Vec3 rd0) {
    Vec3 l1_dir = v3_norm(v3(0.65, 0.82, 0.45));
    Vec3 l1_col = v3(1.55, 1.42, 1.20);
    Vec3 l2_dir = v3_norm(v3(-0.75, 0.50, -0.42));
    Vec3 l2_col = v3(0.45, 0.62, 0.95);

    Vec3 ro = ro0;
    Vec3 rd = rd0;
    Vec3 thru = v3(1.0, 1.0, 1.0);
    Vec3 col = v3(0.0, 0.0, 0.0);
    int64_t p_hit = 0;
    int64_t r_hits = 0;
    int64_t total_steps = 0;

    for (int64_t bounce = 0; bounce < 3; bounce++) {
        int64_t m_steps = bounce == 0 ? 96 : 64;
        double t_max = bounce == 0 ? 28.0 : 20.0;
        MarchOut m = raymarch(ro, rd, 0.002, t_max, m_steps);
        total_steps = total_steps + m.steps;

        if (m.hit == 0) {
            col = v3_add(col, v3_mul(thru, sky_color(rd)));
            break;
        }
        if (bounce == 0) {
            p_hit = 1;
        } else {
            r_hits = r_hits + 1;
        }

        Vec3 p = v3_add(ro, v3_scale(rd, m.t));
        Vec3 n = calc_normal(p);
        Mat mat = get_material(p, m.mat);
        double ao = calc_ao(p, n);

        int64_t sh1_steps = bounce == 0 ? 32 : 20;
        int64_t sh2_steps = bounce == 0 ? 24 : 14;
        Vec3 p_off = v3_add(p, v3_scale(n, 0.003));
        ShadowOut sh1 = soft_shadow(p_off, l1_dir, 0.02, 12.0, 10.0, sh1_steps);
        ShadowOut sh2 = soft_shadow(p_off, l2_dir, 0.02, 10.0, 8.0, sh2_steps);
        total_steps = total_steps + sh1.steps + sh2.steps;

        Vec3 view_dir = v3_scale(rd, -1.0);
        double ndotv = clamp01(v3_dot(n, view_dir));

        /* Key light diffuse + Blinn-Phong specular. */
        double ndotl1 = fmax2(0.0, v3_dot(n, l1_dir));
        Vec3 h1 = v3_norm(v3_add(l1_dir, view_dir));
        double spec1 = pow24(fmax2(0.0, v3_dot(n, h1))) * (1.0 - 0.65 * mat.rgh);
        Vec3 direct1 = v3_mul(l1_col, v3_add(v3_scale(mat.alb, ndotl1 * (1.0 - 0.5 * mat.met)),
                                             v3_scale(v3(1.0, 1.0, 1.0), spec1 * mat.f0)));
        direct1 = v3_scale(direct1, sh1.sh);

        /* Fill/rim light diffuse + specular. */
        double ndotl2 = fmax2(0.0, v3_dot(n, l2_dir));
        Vec3 h2 = v3_norm(v3_add(l2_dir, view_dir));
        double spec2 = pow24(fmax2(0.0, v3_dot(n, h2))) * (1.0 - 0.65 * mat.rgh);
        Vec3 direct2 = v3_mul(l2_col, v3_add(v3_scale(mat.alb, ndotl2 * (1.0 - 0.5 * mat.met)),
                                             v3_scale(v3(1.0, 1.0, 1.0), spec2 * mat.f0)));
        direct2 = v3_scale(direct2, sh2.sh);

        /* Hemisphere sky + ground bounce GI modulated by AO. */
        double sky_w = 0.5 + 0.5 * n.y;
        double gnd_w = 0.5 - 0.5 * n.y;
        Vec3 amb_gi = v3_mul(mat.alb,
                             v3_add(v3_scale(v3(0.24, 0.34, 0.52), sky_w * ao),
                                    v3_scale(v3(0.22, 0.18, 0.14), gnd_w * ao)));

        /* Schlick Fresnel reflection weight for 2-bounce specular transport. */
        double fres = mat.f0 + (1.0 - mat.f0) * pow5(1.0 - ndotv);
        double refl_w = clamp_d(fres * (1.0 - 0.55 * mat.rgh), 0.0, 0.92);
        Vec3 local_rad = v3_add(v3_add(direct1, direct2), amb_gi);
        col = v3_add(col, v3_mul(thru, v3_scale(local_rad, 1.0 - 0.65 * refl_w)));

        /* Prepare next reflection bounce. */
        Vec3 tint = v3_lerp(v3(1.0, 1.0, 1.0), mat.alb, mat.met);
        thru = v3_mul(thru, v3_scale(tint, refl_w));
        double max_t = fmax2(thru.x, fmax2(thru.y, thru.z));
        if (max_t < 0.015) {
            break;
        }
        ro = v3_add(p, v3_scale(n, 0.002));
        rd = v3_norm(v3_reflect(rd, n));
    }

    /* Rational tone-map + sqrt gamma. */
    double tr = sqrt(clamp01(col.x / (col.x + 0.85)));
    double tg = sqrt(clamp01(col.y / (col.y + 0.85)));
    double tb = sqrt(clamp01(col.z / (col.z + 0.85)));
    PixOut out = {v3(tr, tg, tb), p_hit, r_hits, total_steps};
    return out;
}

static inline void fnv_byte(uint32_t *hi, uint32_t *lo, int64_t b) {
    uint64_t xlo = (uint64_t)(*lo) ^ (uint64_t)(b & 255);
    uint64_t plo = xlo * 435ULL;
    uint64_t nhi = ((uint64_t)(*hi) * 435ULL + (plo >> 32) + ((xlo & 0xFFFFFFULL) << 8)) & 0xFFFFFFFFULL;
    *hi = (uint32_t)nhi;
    *lo = (uint32_t)(plo & 0xFFFFFFFFULL);
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (s == NULL || s[0] == '\0') {
        return def_val;
    }
    int64_t acc = 0;
    for (int64_t i = 0; s[i] != '\0'; i++) {
        int c = (unsigned char)s[i];
        if (c < 48 || c > 57) {
            return def_val;
        }
        int64_t next = acc * 10 + (c - 48);
        if (next > 1000000) {
            return def_val;
        }
        acc = next;
    }
    return acc > 0 ? acc : def_val;
}

int main(int argc, char **argv) {
    int64_t scale = argc > 1 ? parse_pos_int(argv[1], 1) : 1;
    int64_t width = 128;
    int64_t height = 96 * scale;
    int64_t rays = width * height;
    double inv_w = 1.0 / (double)width;
    double inv_h = 1.0 / (double)height;
    double aspect = 4.0 / 3.0;

    Vec3 cam_pos = v3(0.35, 1.15, 3.65);
    Vec3 cam_tgt = v3(0.05, -0.08, -0.10);
    Vec3 cw = v3_norm(v3_sub(cam_tgt, cam_pos));
    Vec3 cu = v3_norm(v3_cross(cw, v3(0.0, 1.0, 0.0)));
    Vec3 cv = v3_cross(cu, cw);

    int64_t hits = 0;
    int64_t refl_hits = 0;
    int64_t steps = 0;
    int64_t r_sum = 0;
    int64_t g_sum = 0;
    int64_t b_sum = 0;
    uint32_t fhi = 3421674724U;
    uint32_t flo = 2216829733U;

    for (int64_t py = 0; py < height; py++) {
        double v = 1.0 - 2.0 * (((double)py + 0.5) * inv_h);
        for (int64_t px = 0; px < width; px++) {
            double u = (2.0 * (((double)px + 0.5) * inv_w) - 1.0) * aspect;
            Vec3 rd = v3_norm(v3_add(v3_add(v3_scale(cu, u), v3_scale(cv, v)), v3_scale(cw, 2.05)));
            PixOut po = trace_pixel(cam_pos, rd);

            int64_t rq = (int64_t)(po.col.x * 10000.0 + 0.5);
            int64_t gq = (int64_t)(po.col.y * 10000.0 + 0.5);
            int64_t bq = (int64_t)(po.col.z * 10000.0 + 0.5);
            int64_t r8 = (int64_t)(po.col.x * 255.0 + 0.5);
            int64_t g8 = (int64_t)(po.col.y * 255.0 + 0.5);
            int64_t b8 = (int64_t)(po.col.z * 255.0 + 0.5);

            hits = hits + po.p_hit;
            refl_hits = refl_hits + po.r_hits;
            steps = steps + po.steps;
            r_sum = r_sum + rq;
            g_sum = g_sum + gq;
            b_sum = b_sum + bq;

            fnv_byte(&fhi, &flo, r8);
            fnv_byte(&fhi, &flo, g8);
            fnv_byte(&fhi, &flo, b8);
            fnv_byte(&fhi, &flo, po.p_hit + po.r_hits * 2);
        }
    }

    printf("render_sdf_pathtrace scale=%ld width=%ld height=%ld rays=%ld hits=%ld refl_hits=%ld "
           "steps=%ld r_sum=%ld g_sum=%ld b_sum=%ld fnv64=%08x%08x\n",
           (long)scale, (long)width, (long)height, (long)rays, (long)hits, (long)refl_hits,
           (long)steps, (long)r_sum, (long)g_sum, (long)b_sum, fhi, flo);
    return 0;
}
