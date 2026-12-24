/*
 * 3D Whitted Software Raytracer Benchmark (C99 Reference)
 *
 * Multi-sphere + checkered ground plane + 2-cluster BVH AABB culling,
 * hard shadows, Blinn-Phong specular highlights, recursive reflections,
 * dielectric glass refraction (Snell + Schlick Fresnel), and deterministic
 * LCG-jittered anti-aliasing.
 *
 * Build: gcc -O3 -march=native -Wall -Wextra -std=c99 raytracer.c -lm -o raytracer_c
 * Run:   ./raytracer_c [scale]   (default scale=1: 64x48 @ 2 spp; scale=8: 128x96 @ 4 spp)
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define MAX_DEPTH 4
#define NUM_SPHERES 6
#define HIT_NONE (-1)
#define HIT_PLANE (-2)
#define INF_DIST 1.0e20

typedef struct {
    double x;
    double y;
    double z;
} Vec3;

typedef struct {
    double cx, cy, cz, rad;
    double cr, cg, cb;
    int mat; /* 0 = diffuse, 1 = mirror, 2 = glass, 3 = glossy */
    double refl;
} Sphere;

typedef struct {
    double min_x, min_y, min_z;
    double max_x, max_y, max_z;
    int start;
    int count;
} BvhNode;

typedef struct {
    int hit_id;
    double t;
} HitRec;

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

static inline Vec3 v3_scale(Vec3 a, double s) {
    return v3(a.x * s, a.y * s, a.z * s);
}

static inline Vec3 v3_mul(Vec3 a, Vec3 b) {
    return v3(a.x * b.x, a.y * b.y, a.z * b.z);
}

static inline double v3_dot(Vec3 a, Vec3 b) {
    return a.x * b.x + a.y * b.y + a.z * b.z;
}

static inline Vec3 v3_norm(Vec3 a) {
    double len = sqrt(v3_dot(a, a));
    if (len <= 1.0e-12) {
        return v3(0.0, 0.0, 0.0);
    }
    return v3_scale(a, 1.0 / len);
}

static inline double clamp01(double x) {
    if (x < 0.0) return 0.0;
    if (x > 1.0) return 1.0;
    return x;
}

static inline double pow16(double x) {
    double x2 = x * x;
    double x4 = x2 * x2;
    double x8 = x4 * x4;
    return x8 * x8;
}

static inline int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) % 2147483648LL;
}

static inline double lcg_unit(int64_t s) {
    return (double)(s % 65536LL) / 65536.0;
}

static void init_scene(Sphere spheres[NUM_SPHERES], BvhNode bvh[2]) {
    /* Left cluster (3 spheres) */
    spheres[0] = (Sphere){-1.6, 0.0, -5.2, 1.0, 0.88, 0.22, 0.18, 3, 0.25};
    spheres[1] = (Sphere){-0.4, -0.5, -3.6, 0.5, 0.92, 0.92, 0.95, 2, 0.10};
    spheres[2] = (Sphere){-2.4, -0.45, -3.9, 0.55, 0.20, 0.78, 0.38, 0, 0.05};
    /* Right cluster (3 spheres) */
    spheres[3] = (Sphere){1.25, 0.15, -5.0, 1.15, 0.92, 0.94, 0.98, 1, 0.85};
    spheres[4] = (Sphere){0.55, -0.55, -3.3, 0.45, 0.25, 0.48, 0.95, 3, 0.35};
    spheres[5] = (Sphere){2.35, -0.35, -4.1, 0.65, 0.94, 0.72, 0.18, 0, 0.08};

    for (int c = 0; c < 2; c++) {
        int base = c * 3;
        double mnx = INF_DIST, mny = INF_DIST, mnz = INF_DIST;
        double mxx = -INF_DIST, mxy = -INF_DIST, mxz = -INF_DIST;
        for (int i = 0; i < 3; i++) {
            Sphere sp = spheres[base + i];
            if (sp.cx - sp.rad < mnx) mnx = sp.cx - sp.rad;
            if (sp.cy - sp.rad < mny) mny = sp.cy - sp.rad;
            if (sp.cz - sp.rad < mnz) mnz = sp.cz - sp.rad;
            if (sp.cx + sp.rad > mxx) mxx = sp.cx + sp.rad;
            if (sp.cy + sp.rad > mxy) mxy = sp.cy + sp.rad;
            if (sp.cz + sp.rad > mxz) mxz = sp.cz + sp.rad;
        }
        bvh[c] = (BvhNode){mnx, mny, mnz, mxx, mxy, mxz, base, 3};
    }
}

static int hit_aabb(BvhNode b, Vec3 ro, Vec3 rd, double t_max) {
    double tmin = 0.001;
    double tmax = t_max;

    double inv_x = (fabs(rd.x) > 1.0e-12) ? (1.0 / rd.x) : 1.0e12;
    double tx0 = (b.min_x - ro.x) * inv_x;
    double tx1 = (b.max_x - ro.x) * inv_x;
    if (tx0 > tx1) { double tmp = tx0; tx0 = tx1; tx1 = tmp; }
    if (tx0 > tmin) tmin = tx0;
    if (tx1 < tmax) tmax = tx1;
    if (tmax < tmin) return 0;

    double inv_y = (fabs(rd.y) > 1.0e-12) ? (1.0 / rd.y) : 1.0e12;
    double ty0 = (b.min_y - ro.y) * inv_y;
    double ty1 = (b.max_y - ro.y) * inv_y;
    if (ty0 > ty1) { double tmp = ty0; ty0 = ty1; ty1 = tmp; }
    if (ty0 > tmin) tmin = ty0;
    if (ty1 < tmax) tmax = ty1;
    if (tmax < tmin) return 0;

    double inv_z = (fabs(rd.z) > 1.0e-12) ? (1.0 / rd.z) : 1.0e12;
    double tz0 = (b.min_z - ro.z) * inv_z;
    double tz1 = (b.max_z - ro.z) * inv_z;
    if (tz0 > tz1) { double tmp = tz0; tz0 = tz1; tz1 = tmp; }
    if (tz0 > tmin) tmin = tz0;
    if (tz1 < tmax) tmax = tz1;
    return tmax >= tmin;
}

static double hit_sphere(Sphere sp, Vec3 ro, Vec3 rd, double t_max) {
    Vec3 oc = v3(ro.x - sp.cx, ro.y - sp.cy, ro.z - sp.cz);
    double b = v3_dot(oc, rd);
    double c = v3_dot(oc, oc) - sp.rad * sp.rad;
    double disc = b * b - c;
    if (disc < 0.0) return -1.0;
    double sq = sqrt(disc);
    double t1 = -b - sq;
    if (t1 > 0.001 && t1 < t_max) return t1;
    double t2 = -b + sq;
    if (t2 > 0.001 && t2 < t_max) return t2;
    return -1.0;
}

static HitRec intersect_scene(const Sphere spheres[NUM_SPHERES], const BvhNode bvh[2],
                              Vec3 ro, Vec3 rd, int include_plane) {
    HitRec best = {HIT_NONE, INF_DIST};
    for (int c = 0; c < 2; c++) {
        if (hit_aabb(bvh[c], ro, rd, best.t)) {
            int end = bvh[c].start + bvh[c].count;
            for (int i = bvh[c].start; i < end; i++) {
                double th = hit_sphere(spheres[i], ro, rd, best.t);
                if (th > 0.0 && th < best.t) {
                    best.t = th;
                    best.hit_id = i;
                }
            }
        }
    }
    if (include_plane && rd.y < -1.0e-6) {
        double tp = (-1.0 - ro.y) / rd.y;
        if (tp > 0.001 && tp < best.t) {
            best.t = tp;
            best.hit_id = HIT_PLANE;
        }
    }
    return best;
}

static Vec3 sky_color(Vec3 rd) {
    double t = clamp01(0.5 * (rd.y + 1.0));
    return v3(0.85 * (1.0 - t) + 0.35 * t,
              0.90 * (1.0 - t) + 0.58 * t,
              0.98 * (1.0 - t) + 0.92 * t);
}

static Vec3 trace_ray(const Sphere spheres[NUM_SPHERES], const BvhNode bvh[2],
                      Vec3 ro, Vec3 rd, int depth, int64_t *ray_count) {
    (*ray_count)++;
    HitRec hit = intersect_scene(spheres, bvh, ro, rd, 1);
    if (hit.hit_id == HIT_NONE) {
        return sky_color(rd);
    }

    Vec3 p = v3_add(ro, v3_scale(rd, hit.t));
    Vec3 ldir = v3_norm(v3(0.65, 1.15, 0.55));
    Vec3 n;
    Vec3 albedo;
    int mat;
    double refl;

    if (hit.hit_id == HIT_PLANE) {
        n = v3(0.0, 1.0, 0.0);
        int64_t ix = (int64_t)floor(p.x * 1.25);
        int64_t iz = (int64_t)floor(p.z * 1.25);
        int64_t parity = ((ix + iz) % 2 + 2) % 2;
        albedo = (parity == 0) ? v3(0.84, 0.84, 0.80) : v3(0.18, 0.22, 0.28);
        mat = 0;
        refl = 0.18;
    } else {
        Sphere sp = spheres[hit.hit_id];
        n = v3_norm(v3(p.x - sp.cx, p.y - sp.cy, p.z - sp.cz));
        albedo = v3(sp.cr, sp.cg, sp.cb);
        mat = sp.mat;
        refl = sp.refl;
    }

    /* Shadow test */
    Vec3 sh_ro = v3_add(p, v3_scale(n, 0.002));
    HitRec sh = intersect_scene(spheres, bvh, sh_ro, ldir, 0);
    double vis = (sh.hit_id == HIT_NONE) ? 1.0 : 0.18;

    double ndl = v3_dot(n, ldir);
    if (ndl < 0.0) ndl = 0.0;
    Vec3 half_v = v3_norm(v3_sub(ldir, rd));
    double ndh = v3_dot(n, half_v);
    if (ndh < 0.0) ndh = 0.0;
    double spec = (mat == 0) ? (0.12 * pow16(ndh)) : (0.65 * pow16(ndh));

    Vec3 local_c = v3(
        albedo.x * (0.16 + 0.84 * vis * ndl) + vis * spec,
        albedo.y * (0.16 + 0.84 * vis * ndl) + vis * spec,
        albedo.z * (0.16 + 0.84 * vis * ndl) + vis * spec
    );

    if (depth <= 0) {
        return local_c;
    }

    /* Dielectric glass refraction + Schlick Fresnel */
    if (mat == 2) {
        double cosi = v3_dot(rd, n);
        Vec3 out_n = n;
        double eta = 1.0 / 1.5;
        if (cosi > 0.0) {
            out_n = v3_scale(n, -1.0);
            eta = 1.5;
        } else {
            cosi = -cosi;
        }
        double k = 1.0 - eta * eta * (1.0 - cosi * cosi);
        Vec3 rdir = v3_norm(v3_sub(rd, v3_scale(out_n, 2.0 * v3_dot(rd, out_n))));
        Vec3 r_ro = v3_add(p, v3_scale(out_n, 0.002));
        if (k < 0.0) {
            return trace_ray(spheres, bvh, r_ro, rdir, depth - 1, ray_count);
        }
        Vec3 tdir = v3_norm(v3_add(v3_scale(rd, eta),
                                   v3_scale(out_n, eta * cosi - sqrt(k))));
        Vec3 t_ro = v3_sub(p, v3_scale(out_n, 0.002));
        double f0 = 0.04;
        double omc = 1.0 - cosi;
        double fres = f0 + (1.0 - f0) * omc * omc * omc * omc * omc;
        Vec3 cr = trace_ray(spheres, bvh, r_ro, rdir, depth - 1, ray_count);
        Vec3 ct = trace_ray(spheres, bvh, t_ro, tdir, depth - 1, ray_count);
        Vec3 mix_c = v3_add(v3_scale(cr, fres), v3_scale(ct, 1.0 - fres));
        return v3_mul(mix_c, albedo);
    }

    /* Reflective surface (mirror, glossy, or checkered plane) */
    if (refl > 0.01) {
        Vec3 rdir = v3_norm(v3_sub(rd, v3_scale(n, 2.0 * v3_dot(rd, n))));
        Vec3 r_ro = v3_add(p, v3_scale(n, 0.002));
        Vec3 rc = trace_ray(spheres, bvh, r_ro, rdir, depth - 1, ray_count);
        return v3_add(v3_scale(local_c, 1.0 - refl), v3_scale(rc, refl));
    }

    return local_c;
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        int v = atoi(argv[1]);
        if (v > 0) scale = v;
    }

    int width = (scale == 8) ? 128 : (64 * scale);
    int height = (scale == 8) ? 96 : (48 * scale);
    int spp = (scale == 8) ? 4 : 2;
    if (scale != 1 && scale != 8) {
        width = 64 * scale;
        height = 48 * scale;
        spp = 2;
    }

    Sphere spheres[NUM_SPHERES];
    BvhNode bvh[2];
    init_scene(spheres, bvh);

    Vec3 cam_o = v3(0.0, 0.35, 1.6);
    double aspect = (double)width / (double)height;
    double inv_w = 1.0 / (double)width;
    double inv_h = 1.0 / (double)height;
    double inv_spp = 1.0 / (double)spp;

    int64_t rng = 424242LL;
    int64_t checksum = 0;
    int64_t ray_count = 0;

    for (int py = 0; py < height; py++) {
        for (int px = 0; px < width; px++) {
            double ar = 0.0, ag = 0.0, ab = 0.0;
            for (int s = 0; s < spp; s++) {
                rng = lcg_next(rng);
                double jx = lcg_unit(rng);
                rng = lcg_next(rng);
                double jy = lcg_unit(rng);

                double u = (2.0 * (((double)px + jx) * inv_w) - 1.0) * aspect;
                double v = 1.0 - 2.0 * (((double)py + jy) * inv_h);
                Vec3 rd = v3_norm(v3(u, v - 0.12, -1.65));
                Vec3 c = trace_ray(spheres, bvh, cam_o, rd, MAX_DEPTH, &ray_count);
                ar += c.x;
                ag += c.y;
                ab += c.z;
            }
            int64_t r8 = (int64_t)floor(sqrt(clamp01(ar * inv_spp)) * 255.0 + 0.5);
            int64_t g8 = (int64_t)floor(sqrt(clamp01(ag * inv_spp)) * 255.0 + 0.5);
            int64_t b8 = (int64_t)floor(sqrt(clamp01(ab * inv_spp)) * 255.0 + 0.5);
            if (r8 < 0) r8 = 0; else if (r8 > 255) r8 = 255;
            if (g8 < 0) g8 = 0; else if (g8 > 255) g8 = 255;
            if (b8 < 0) b8 = 0; else if (b8 > 255) b8 = 255;
            int64_t packed = r8 * 65536LL + g8 * 256LL + b8;
            checksum = (checksum * 131LL + packed) % 2147483647LL;
        }
    }

    printf("raytracer scale=%d width=%d height=%d spp=%d rays=%lld checksum=%lld\n",
           scale, width, height, spp, (long long)ray_count, (long long)checksum);
    return 0;
}
