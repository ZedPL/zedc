/* 3D Signed-Distance-Field (SDF) Raymarching Rendering Engine.
 *
 * - Multi-primitive 3D SDF scene: central sphere, tilted torus, satellite sphere combined via
 *   quadratic smooth-min CSG union, chamfered rounded box, glossy sphere, and infinite plane
 * - Sphere tracing up to 64 steps per pixel across N deterministic orbital camera views (64x64)
 * - 4-tap tetrahedron finite-difference surface normals, 16-step soft shadow penumbra march,
 *   5-tap ambient occlusion, Phong specular + Schlick Fresnel shading, and atmospheric fog
 * - Deterministic RGB8 framebuffer, rolling RGB checksum, and 64-bit FNV-1a binary PPM (P6) digest
 *
 * Scales: 1x -> 1 frame (64x64 = 4,096 pixels, CLI arg 1 / default),
 *         8x -> 8 orbital frames (8 x 64x64 = 32,768 pixels, CLI arg 8).
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    IMG_W = 64,
    IMG_H = 64,
    MAX_STEPS = 64,
    SHADOW_STEPS = 16,
    AO_TAPS = 5
};

static const double PI = 3.14159265358979323846;
static const double TWO_PI = 6.28318530717958647692;
static const double HALF_PI = 1.57079632679489661923;
static const double QUARTER_PI = 0.78539816339744830962;

static const double T_MIN = 0.001;
static const double T_MAX = 36.0;
static const double HIT_EPS = 0.0005;
static const double NORM_EPS = 0.0005;

static const double TORUS_COS = 0.86602540378443864676;
static const double TORUS_SIN = 0.5;

static const uint64_t FNV64_OFFSET = UINT64_C(0xcbf29ce484222325);
static const uint64_t FNV64_PRIME = UINT64_C(0x100000001b3);

static inline double fmin_d(double a, double b) {
    return (a < b) ? a : b;
}

static inline double fmax_d(double a, double b) {
    return (a > b) ? a : b;
}

static inline double fabs_d(double x) {
    return (x < 0.0) ? (0.0 - x) : x;
}

static inline double clamp01(double x) {
    if (x < 0.0) return 0.0;
    if (x > 1.0) return 1.0;
    return x;
}

static inline double pow5(double x) {
    double x2 = x * x;
    return x2 * x2 * x;
}

static inline double pow32(double x) {
    double x2 = x * x;
    double x4 = x2 * x2;
    double x8 = x4 * x4;
    double x16 = x8 * x8;
    return x16 * x16;
}

static inline int64_t floor_i(double x) {
    int64_t t = (int64_t)x;
    return ((double)t > x) ? (t - 1) : t;
}

static double sin_det(double x) {
    double r = x;
    while (r > PI) r = r - TWO_PI;
    while (r < (0.0 - PI)) r = r + TWO_PI;
    if (r > HALF_PI) {
        r = PI - r;
    } else if (r < (0.0 - HALF_PI)) {
        r = (0.0 - PI) - r;
    }
    double x2 = r * r;
    double p1 = 1.0 - x2 / 156.0;
    double p2 = 1.0 - (x2 / 110.0) * p1;
    double p3 = 1.0 - (x2 / 72.0) * p2;
    double p4 = 1.0 - (x2 / 42.0) * p3;
    double p5 = 1.0 - (x2 / 20.0) * p4;
    double p6 = 1.0 - (x2 / 6.0) * p5;
    return r * p6;
}

static double cos_det(double x) {
    return sin_det(x + HALF_PI);
}

static inline double sd_sphere(double px, double py, double pz, double r) {
    return sqrt(px * px + py * py + pz * pz) - r;
}

static inline double sd_torus(double px, double py, double pz, double t_maj, double t_min) {
    double qx = sqrt(px * px + pz * pz) - t_maj;
    return sqrt(qx * qx + py * py) - t_min;
}

static inline double sd_round_box(
    double px, double py, double pz,
    double bx, double by, double bz, double r
) {
    double qx = fabs_d(px) - bx;
    double qy = fabs_d(py) - by;
    double qz = fabs_d(pz) - bz;
    double mx = fmax_d(qx, 0.0);
    double my = fmax_d(qy, 0.0);
    double mz = fmax_d(qz, 0.0);
    double outside = sqrt(mx * mx + my * my + mz * mz);
    double inside = fmin_d(fmax_d(qx, fmax_d(qy, qz)), 0.0);
    return outside + inside - r;
}

static inline double smin_quad(double a, double b, double k) {
    double h = fmax_d(k - fabs_d(a - b), 0.0) / k;
    return fmin_d(a, b) - h * h * k * 0.25;
}

static double scene_sdf(double px, double py, double pz) {
    double d_plane = py + 1.0;
    double cy = py - 0.12;
    double d_s1 = sd_sphere(px, cy, pz, 0.78);
    double ty = cy * TORUS_COS - pz * TORUS_SIN;
    double tz = cy * TORUS_SIN + pz * TORUS_COS;
    double d_tor = sd_torus(px, ty, tz, 1.02, 0.23);
    double d_s2 = sd_sphere(px - 0.68, py - 0.72, pz - 0.35, 0.40);
    double d_csg = smin_quad(smin_quad(d_s1, d_tor, 0.26), d_s2, 0.22);
    double d_box = sd_round_box(px + 1.55, py + 0.38, pz - 0.25, 0.52, 0.52, 0.52, 0.10);
    double d_s3 = sd_sphere(px - 1.50, py + 0.42, pz + 0.15, 0.58);
    return fmin_d(fmin_d(d_plane, d_csg), fmin_d(d_box, d_s3));
}

static int scene_mat(double px, double py, double pz) {
    double d_plane = py + 1.0;
    double cy = py - 0.12;
    double d_s1 = sd_sphere(px, cy, pz, 0.78);
    double ty = cy * TORUS_COS - pz * TORUS_SIN;
    double tz = cy * TORUS_SIN + pz * TORUS_COS;
    double d_tor = sd_torus(px, ty, tz, 1.02, 0.23);
    double d_s2 = sd_sphere(px - 0.68, py - 0.72, pz - 0.35, 0.40);
    double d_csg = smin_quad(smin_quad(d_s1, d_tor, 0.26), d_s2, 0.22);
    double d_box = sd_round_box(px + 1.55, py + 0.38, pz - 0.25, 0.52, 0.52, 0.52, 0.10);
    double d_s3 = sd_sphere(px - 1.50, py + 0.42, pz + 0.15, 0.58);

    double best = d_plane;
    int grp = 1;
    if (d_csg < best) { best = d_csg; grp = 2; }
    if (d_box < best) { best = d_box; grp = 5; }
    if (d_s3 < best) { grp = 6; }

    if (grp != 2) return grp;
    if (d_s1 <= d_tor && d_s1 <= d_s2) return 2;
    if (d_tor <= d_s2) return 3;
    return 4;
}

static double soft_shadow(
    double ox, double oy, double oz,
    double lx, double ly, double lz
) {
    double st = 0.04;
    double res = 1.0;
    for (int i = 0; i < SHADOW_STEPS && res > 0.001 && st < 16.0; i++) {
        double d = scene_sdf(ox + lx * st, oy + ly * st, oz + lz * st);
        if (d < 0.0005) {
            res = 0.0;
        } else {
            double pen = 10.0 * d / st;
            res = fmin_d(res, pen);
            double sl = (d < 0.03) ? 0.03 : ((d > 0.65) ? 0.65 : d);
            st = st + sl;
        }
    }
    return clamp01(res);
}

static double calc_ao(
    double px, double py, double pz,
    double nx, double ny, double nz
) {
    double occ = 0.0;
    double sca = 1.0;
    for (int i = 0; i < AO_TAPS; i++) {
        double hr = 0.02 + 0.14 * (double)i;
        double d = scene_sdf(px + nx * hr, py + ny * hr, pz + nz * hr);
        occ = occ + (hr - d) * sca;
        sca = sca * 0.72;
    }
    return clamp01(1.0 - 2.1 * occ);
}

static inline double sky_r(double rdy) {
    double t = clamp01(0.5 * (rdy + 1.0));
    return 0.86 * (1.0 - t) + 0.24 * t;
}

static inline double sky_g(double rdy) {
    double t = clamp01(0.5 * (rdy + 1.0));
    return 0.90 * (1.0 - t) + 0.48 * t;
}

static inline double sky_b(double rdy) {
    double t = clamp01(0.5 * (rdy + 1.0));
    return 0.96 * (1.0 - t) + 0.88 * t;
}

static inline int checker_bit(double px, double pz) {
    int64_t ix = floor_i(px * 0.85);
    int64_t iz = floor_i(pz * 0.85);
    return (int)((ix + iz + 1048576LL) & 1LL);
}

static inline double mat_r(int mat, int chk) {
    switch (mat) {
        case 1: return (chk == 0) ? 0.76 : 0.20;
        case 2: return 0.88;
        case 3: return 0.94;
        case 4: return 0.18;
        case 5: return 0.24;
        default: return 0.22;
    }
}

static inline double mat_g(int mat, int chk) {
    switch (mat) {
        case 1: return (chk == 0) ? 0.74 : 0.24;
        case 2: return 0.30;
        case 3: return 0.72;
        case 4: return 0.76;
        case 5: return 0.42;
        default: return 0.80;
    }
}

static inline double mat_b(int mat, int chk) {
    switch (mat) {
        case 1: return (chk == 0) ? 0.68 : 0.30;
        case 2: return 0.24;
        case 3: return 0.22;
        case 4: return 0.74;
        case 5: return 0.86;
        default: return 0.44;
    }
}

static inline double mat_spec(int mat) {
    switch (mat) {
        case 1: return 0.25;
        case 2: return 0.55;
        case 3: return 0.85;
        case 4: return 0.65;
        case 5: return 0.60;
        default: return 0.90;
    }
}

static inline double mat_f0(int mat) {
    switch (mat) {
        case 1: return 0.04;
        case 2: return 0.06;
        case 3: return 0.28;
        case 4: return 0.08;
        case 5: return 0.10;
        default: return 0.18;
    }
}

static inline int to_u8(double v) {
    double g = sqrt(clamp01(v)) * 255.0 + 0.5;
    int q = (int)g;
    if (q < 0) return 0;
    if (q > 255) return 255;
    return q;
}

static inline int pack_rgb(double r, double g, double b) {
    return to_u8(r) * 65536 + to_u8(g) * 256 + to_u8(b);
}

static int shade_hit(
    double px, double py, double pz,
    double rdx, double rdy, double rdz,
    double t, double lx, double ly, double lz
) {
    double h = NORM_EPS;
    double d1 = scene_sdf(px + h, py - h, pz - h);
    double d2 = scene_sdf(px - h, py - h, pz + h);
    double d3 = scene_sdf(px - h, py + h, pz - h);
    double d4 = scene_sdf(px + h, py + h, pz + h);
    double gnx = d1 - d2 - d3 + d4;
    double gny = 0.0 - d1 - d2 + d3 + d4;
    double gnz = 0.0 - d1 + d2 - d3 + d4;
    double inv_n = 1.0 / sqrt(gnx * gnx + gny * gny + gnz * gnz + 1.0e-24);
    double nx = gnx * inv_n;
    double ny = gny * inv_n;
    double nz = gnz * inv_n;

    int mat = scene_mat(px, py, pz);
    int chk = (mat == 1) ? checker_bit(px, pz) : 0;
    double ar = mat_r(mat, chk);
    double ag = mat_g(mat, chk);
    double ab = mat_b(mat, chk);
    double ks = mat_spec(mat);
    double f0 = mat_f0(mat);

    double sh = soft_shadow(px + nx * 0.004, py + ny * 0.004, pz + nz * 0.004, lx, ly, lz);
    double ao = calc_ao(px, py, pz, nx, ny, nz);

    double ndl = fmax_d(nx * lx + ny * ly + nz * lz, 0.0);
    double diff = ndl * sh;
    double refx = 2.0 * ndl * nx - lx;
    double refy = 2.0 * ndl * ny - ly;
    double refz = 2.0 * ndl * nz - lz;
    double rdv = fmax_d(0.0 - (refx * rdx + refy * rdy + refz * rdz), 0.0);
    double spec = pow32(rdv) * sh * ks;
    double ndv = clamp01(0.0 - (nx * rdx + ny * rdy + nz * rdz));
    double fres = f0 + (1.0 - f0) * pow5(1.0 - ndv);
    double sp_f = spec * (1.0 + 0.8 * fres);
    double rim = fres * ao * 0.36;
    double sky_amb = (0.5 + 0.5 * ny) * ao;
    double bounce = fmax_d(0.0 - ny, 0.0) * ao;

    double lr = ar * (1.05 * diff + 0.16 * sky_amb + 0.10 * bounce) + sp_f * 1.05 + rim * 0.52;
    double lg = ag * (0.98 * diff + 0.22 * sky_amb + 0.08 * bounce) + sp_f * 0.98 + rim * 0.68;
    double lb = ab * (0.88 * diff + 0.32 * sky_amb + 0.06 * bounce) + sp_f * 0.88 + rim * 0.92;

    double t2 = t * t;
    double fog = 1.0 / (1.0 + 0.0045 * t2 + 0.00008 * t2 * t2);
    double omf = 1.0 - fog;
    return pack_rgb(
        lr * fog + sky_r(rdy) * omf,
        lg * fog + sky_g(rdy) * omf,
        lb * fog + sky_b(rdy) * omf
    );
}

static inline uint64_t fnv64_byte(uint64_t h, int b) {
    return (h ^ (uint64_t)(b & 255)) * FNV64_PRIME;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (int i = 0; s[i]; i++) {
        if (s[i] < '0' || s[i] > '9') return def_val;
        acc = acc * 10 + (s[i] - '0');
        if (acc > 1024) return def_val;
    }
    return (acc > 0) ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int n_frames = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int total_pix = IMG_W * IMG_H;
    int *fb = (int *)malloc((size_t)total_pix * sizeof(int));
    if (!fb) return 1;

    double inv_l = 1.0 / sqrt(0.62 * 0.62 + 0.78 * 0.78 + 0.42 * 0.42);
    double lx = 0.62 * inv_l;
    double ly = 0.78 * inv_l;
    double lz = 0.42 * inv_l;

    int64_t total_hits = 0;
    int64_t total_steps = 0;
    int64_t r_sum = 0;
    int64_t g_sum = 0;
    int64_t b_sum = 0;
    int64_t rgb_chk = 0;
    uint64_t ppm_h = FNV64_OFFSET;

    static const int ppm_hdr[13] = {80, 54, 10, 54, 52, 32, 54, 52, 10, 50, 53, 53, 10};
    double inv_w = 1.0 / (double)IMG_W;
    double inv_h = 1.0 / (double)IMG_H;

    for (int frame = 0; frame < n_frames; frame++) {
        double theta = 1.25 + (double)frame * QUARTER_PI;
        double ox = 4.35 * cos_det(theta);
        double oy = 1.45 + 0.25 * sin_det(2.0 * theta);
        double oz = 4.35 * sin_det(theta);

        double fdx = 0.0 - ox;
        double fdy = (0.0 - 0.15) - oy;
        double fdz = 0.0 - oz;
        double inv_f = 1.0 / sqrt(fdx * fdx + fdy * fdy + fdz * fdz);
        double fx = fdx * inv_f;
        double fy = fdy * inv_f;
        double fz = fdz * inv_f;

        double rrx = 0.0 - fz;
        double rrz = fx;
        double inv_r = 1.0 / sqrt(rrx * rrx + rrz * rrz);
        double rx = rrx * inv_r;
        double rz = rrz * inv_r;

        double ux = 0.0 - rz * fy;
        double uy = rz * fx - rx * fz;
        double uz = rx * fy;

        for (int pix = 0; pix < total_pix; pix++) {
            int py = pix / IMG_W;
            int px = pix % IMG_W;
            double u = 2.0 * (((double)px + 0.5) * inv_w) - 1.0;
            double v = 1.0 - 2.0 * (((double)py + 0.5) * inv_h);
            double dx = rx * u + ux * v + fx * 1.65;
            double dy = uy * v + fy * 1.65;
            double dz = rz * u + uz * v + fz * 1.65;
            double inv_d = 1.0 / sqrt(dx * dx + dy * dy + dz * dz);
            double rdx = dx * inv_d;
            double rdy = dy * inv_d;
            double rdz = dz * inv_d;

            double t = T_MIN;
            int hit = 0;
            int steps = 0;
            for (int s = 0; s < MAX_STEPS && !hit && t < T_MAX; s++) {
                double d = scene_sdf(ox + rdx * t, oy + rdy * t, oz + rdz * t);
                steps += 1;
                if (d < HIT_EPS) {
                    hit = 1;
                } else {
                    t = t + d;
                }
            }
            total_steps += steps;

            int packed;
            if (hit) {
                total_hits += 1;
                packed = shade_hit(
                    ox + rdx * t, oy + rdy * t, oz + rdz * t,
                    rdx, rdy, rdz, t, lx, ly, lz
                );
            } else {
                packed = pack_rgb(sky_r(rdy), sky_g(rdy), sky_b(rdy));
            }
            fb[pix] = packed;
        }

        for (int k = 0; k < 13; k++) {
            ppm_h = fnv64_byte(ppm_h, ppm_hdr[k]);
        }
        for (int pix = 0; pix < total_pix; pix++) {
            int p = fb[pix];
            int r8 = (p >> 16) & 255;
            int g8 = (p >> 8) & 255;
            int b8 = p & 255;
            r_sum += r8;
            g_sum += g8;
            b_sum += b8;
            rgb_chk = (rgb_chk * 131 + p) % 2147483647LL;
            ppm_h = fnv64_byte(ppm_h, r8);
            ppm_h = fnv64_byte(ppm_h, g8);
            ppm_h = fnv64_byte(ppm_h, b8);
        }
    }

    int64_t pixels = (int64_t)n_frames * (int64_t)total_pix;
    printf("bench=sdf_raymarch frames=%d res=%dx%d pixels=%lld hits=%lld steps=%lld\n",
           n_frames, IMG_W, IMG_H, (long long)pixels,
           (long long)total_hits, (long long)total_steps);
    printf("result rgb_sum=%lld,%lld,%lld rgb_chk=%lld ppm_fnv64=%016llx\n",
           (long long)r_sum, (long long)g_sum, (long long)b_sum,
           (long long)rgb_chk, (unsigned long long)ppm_h);

    free(fb);
    return 0;
}
