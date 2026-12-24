/*
 * 3D Signed-Distance-Field Raymarcher + Soft Shadows + 5-Tap AO + Blinn-Phong & Fresnel Shading
 * (C99 Reference).
 *
 * Sphere-traces a 3D CSG scene (smooth-min union, smooth subtraction, rounded box, tilted torus,
 * spheres, and checkerboard ground plane) into an RGB pixel grid (32x32 at scale 1, 96x96 at
 * scale 8) using strict IEEE-754 f64 arithmetic (-ffp-contract=off) and hardware sqrt only
 * (zero libm trig/pow/exp calls). Produces 100% bit-identical stdout, hit/step counts, mean
 * luminance e6, and 64-bit FNV-1a pixel digest against Pure-Zed.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define MAX_STEPS 96
#define MAX_SHADOW_STEPS 48
#define T_MIN 0.002
#define T_MAX 24.0
#define HIT_EPS 0.0005
#define NORM_EPS 0.0005

static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

typedef struct { double x, y, z; } Vec3;
typedef struct { int hit; double t; int steps; } MarchOut;
typedef struct { double sh; int steps; } ShadowOut;
typedef struct { Vec3 col; int hit; int steps; int sh_steps; } PixelOut;

static inline double fabs_d(double x) { return x < 0.0 ? -x : x; }
static inline double fmin2(double a, double b) { return a < b ? a : b; }
static inline double fmax2(double a, double b) { return a > b ? a : b; }
static inline double clamp_d(double x, double lo, double hi) {
    return x < lo ? lo : (x > hi ? hi : x);
}
static inline double clamp01(double x) { return clamp_d(x, 0.0, 1.0); }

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

static inline Vec3 v3(double x, double y, double z) {
    Vec3 r = {x, y, z};
    return r;
}

static inline Vec3 v3_add(Vec3 a, Vec3 b) { return v3(a.x + b.x, a.y + b.y, a.z + b.z); }
static inline Vec3 v3_sub(Vec3 a, Vec3 b) { return v3(a.x - b.x, a.y - b.y, a.z - b.z); }
static inline Vec3 v3_mul(Vec3 a, Vec3 b) { return v3(a.x * b.x, a.y * b.y, a.z * b.z); }
static inline Vec3 v3_scale(Vec3 a, double s) { return v3(a.x * s, a.y * s, a.z * s); }
static inline double v3_dot3(Vec3 a, Vec3 b) { return a.x * b.x + a.y * b.y + a.z * b.z; }
static inline double v3_len(Vec3 a) { return sqrt(v3_dot3(a, a)); }

static inline Vec3 v3_cross(Vec3 a, Vec3 b) {
    return v3(a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x);
}

static inline Vec3 v3_norm(Vec3 a) {
    double len = v3_len(a);
    return (len <= 1.0e-12) ? v3(0.0, 0.0, 0.0) : v3_scale(a, 1.0 / len);
}

static inline double smin_poly(double a, double b, double k) {
    double h = clamp01(0.5 + 0.5 * (b - a) / k);
    return b * (1.0 - h) + a * h - k * h * (1.0 - h);
}

static inline double smax_poly(double a, double b, double k) {
    return -smin_poly(-a, -b, k);
}

static inline double sd_plane(Vec3 p, double y0) { return p.y - y0; }

static inline double sd_sphere(Vec3 p, Vec3 c, double r) {
    return v3_len(v3_sub(p, c)) - r;
}

static inline double sd_box(Vec3 p, Vec3 c, Vec3 b, double rad) {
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
    /* Exact Pythagorean rotation (cos=0.8, sin=0.6) around X, then (0.8, 0.6) around Z. */
    double y1 = 0.8 * dy - 0.6 * dz;
    double z1 = 0.6 * dy + 0.8 * dz;
    double x2 = 0.8 * dx - 0.6 * y1;
    double y2 = 0.6 * dx + 0.8 * y1;
    double qx = sqrt(x2 * x2 + z1 * z1) - t_maj;
    return sqrt(qx * qx + y2 * y2) - t_min;
}

static double map_dist(Vec3 p) {
    double d_plane = sd_plane(p, 0.0);
    double d_sph = sd_sphere(p, v3(0.0, 1.05, 0.0), 0.68);
    double d_tor = sd_torus_tilted(p, v3(0.0, 1.05, 0.0), 1.02, 0.17);
    double d_box = sd_box(p, v3(-1.05, 0.62, -0.35), v3(0.46, 0.56, 0.46), 0.06);
    double d_acc = sd_sphere(p, v3(1.12, 0.52, 0.58), 0.44);
    double d_cut = sd_sphere(p, v3(0.0, 1.08, 0.58), 0.36);

    double d_blob = smin_poly(d_sph, d_tor, 0.24);
    double d_carved = smax_poly(d_blob, -d_cut, 0.10);
    double d_sculp = smin_poly(smin_poly(d_carved, d_box, 0.22), d_acc, 0.20);
    return fmin2(d_plane, d_sculp);
}

static int map_mat(Vec3 p) {
    double d_plane = sd_plane(p, 0.0);
    double d_sph = sd_sphere(p, v3(0.0, 1.05, 0.0), 0.68);
    double d_tor = sd_torus_tilted(p, v3(0.0, 1.05, 0.0), 1.02, 0.17);
    double d_box = sd_box(p, v3(-1.05, 0.62, -0.35), v3(0.46, 0.56, 0.46), 0.06);
    double d_acc = sd_sphere(p, v3(1.12, 0.52, 0.58), 0.44);
    double d_cut = sd_sphere(p, v3(0.0, 1.08, 0.58), 0.36);
    double d_blob = smin_poly(d_sph, d_tor, 0.24);
    double d_carved = smax_poly(d_blob, -d_cut, 0.10);
    double d_sculp = smin_poly(smin_poly(d_carved, d_box, 0.22), d_acc, 0.20);

    if (d_plane <= d_sculp + 0.001) return 1;
    double best = d_sph;
    int mat = 2;
    if (d_tor < best) { best = d_tor; mat = 3; }
    if (d_box < best) { best = d_box; mat = 4; }
    if (d_acc < best) { mat = 5; }
    return mat;
}

static MarchOut raymarch(Vec3 ro, Vec3 rd) {
    double t = T_MIN;
    int steps = 0;
    int hit = 0;
    for (int i = 0; i < MAX_STEPS; ++i) {
        Vec3 p = v3_add(ro, v3_scale(rd, t));
        double d = map_dist(p);
        steps = i + 1;
        if (d < HIT_EPS) {
            hit = 1;
            break;
        }
        t = t + d;
        if (t > T_MAX) {
            break;
        }
    }
    MarchOut out = {hit, t, steps};
    return out;
}

static Vec3 calc_normal(Vec3 p) {
    double nx = map_dist(v3(p.x + NORM_EPS, p.y, p.z)) - map_dist(v3(p.x - NORM_EPS, p.y, p.z));
    double ny = map_dist(v3(p.x, p.y + NORM_EPS, p.z)) - map_dist(v3(p.x, p.y - NORM_EPS, p.z));
    double nz = map_dist(v3(p.x, p.y, p.z + NORM_EPS)) - map_dist(v3(p.x, p.y, p.z - NORM_EPS));
    return v3_norm(v3(nx, ny, nz));
}

static ShadowOut soft_shadow(Vec3 ro, Vec3 rd, double tmin, double tmax, double k) {
    double res = 1.0;
    double t = tmin;
    int steps = 0;
    for (int i = 0; i < MAX_SHADOW_STEPS; ++i) {
        if (t >= tmax || res <= 0.001) break;
        double h = map_dist(v3_add(ro, v3_scale(rd, t)));
        steps = i + 1;
        if (h < 0.0004) {
            res = 0.0;
            break;
        }
        double pen = k * h / t;
        res = fmin2(res, pen);
        t = t + clamp_d(h, 0.02, 0.35);
    }
    ShadowOut out = {clamp01(res), steps};
    return out;
}

static double calc_ao(Vec3 p, Vec3 n) {
    double occ = 0.0;
    double sca = 1.0;
    for (int i = 0; i < 5; ++i) {
        double h = 0.015 + 0.13 * (double)i;
        double d = map_dist(v3_add(p, v3_scale(n, h)));
        occ = occ + (h - d) * sca;
        sca = sca * 0.85;
    }
    return clamp01(1.0 - 2.4 * occ);
}

static inline int floor_div_int(double x) {
    int64_t xi = (int64_t)x;
    if ((double)xi > x) xi = xi - 1;
    return (int)xi;
}

static Vec3 sky_color(Vec3 rd) {
    double s = clamp01(0.5 * (rd.y + 1.0));
    return v3(0.42 + 0.20 * (1.0 - s), 0.56 + 0.16 * (1.0 - s), 0.78 + 0.10 * s);
}

static PixelOut shade_pixel(Vec3 ro, Vec3 rd) {
    MarchOut m = raymarch(ro, rd);
    Vec3 bg = sky_color(rd);
    if (!m.hit) {
        PixelOut out = {bg, 0, m.steps, 0};
        return out;
    }
    Vec3 p = v3_add(ro, v3_scale(rd, m.t));
    Vec3 n = calc_normal(p);
    Vec3 v = v3_scale(rd, -1.0);
    int mat = map_mat(p);

    Vec3 base = v3(0.75, 0.34, 0.24);
    double f0 = 0.04;
    double spec_str = 0.45;
    if (mat == 1) {
        int cx = floor_div_int(p.x * 1.25);
        int cz = floor_div_int(p.z * 1.25);
        int odd = ((cx + cz) & 1);
        base = odd ? v3(0.24, 0.27, 0.31) : v3(0.68, 0.66, 0.62);
        f0 = 0.03;
        spec_str = 0.22;
    } else if (mat == 3) {
        base = v3(0.84, 0.66, 0.26);
        f0 = 0.65;
        spec_str = 0.90;
    } else if (mat == 4) {
        base = v3(0.24, 0.52, 0.68);
        f0 = 0.08;
        spec_str = 0.40;
    } else if (mat == 5) {
        base = v3(0.32, 0.72, 0.46);
        f0 = 0.12;
        spec_str = 0.60;
    }

    Vec3 l1 = v3_norm(v3(0.62, 0.78, 0.55));
    Vec3 l2 = v3_norm(v3(-0.55, 0.28, -0.72));
    ShadowOut sh = soft_shadow(v3_add(p, v3_scale(n, 0.003)), l1, 0.02, 14.0, 12.0);
    double ao = calc_ao(p, n);

    double ndotl = fmax2(v3_dot3(n, l1), 0.0);
    Vec3 hvec = v3_norm(v3_add(l1, v));
    double ndoth = fmax2(v3_dot3(n, hvec), 0.0);
    double spec = pow32(ndoth);
    double ndotv = fmax2(v3_dot3(n, v), 0.0);
    double fres = f0 + (1.0 - f0) * pow5(1.0 - ndotv);

    double sky_amb = clamp01(0.5 + 0.5 * n.y) * ao;
    double bac = clamp01(v3_dot3(n, l2)) * ao;

    Vec3 sun_col = v3(1.30, 1.16, 0.98);
    Vec3 sky_col = v3(0.24, 0.34, 0.50);
    Vec3 bac_col = v3(0.28, 0.22, 0.18);

    Vec3 lit = v3_add(
        v3_add(v3_scale(sun_col, ndotl * sh.sh), v3_scale(sky_col, sky_amb * 0.55)),
        v3_scale(bac_col, bac * 0.35));
    Vec3 diff = v3_mul(base, lit);
    Vec3 spec_c = v3_scale(sun_col, spec * sh.sh * spec_str * (0.35 + 0.65 * fres));
    Vec3 rim_c = v3_scale(sky_col, fres * ao * 0.38);
    Vec3 col = v3_add(v3_add(diff, spec_c), rim_c);

    double fog = 1.0 / (1.0 + 0.008 * m.t * m.t);
    Vec3 final_c = v3_add(v3_scale(col, fog), v3_scale(bg, 1.0 - fog));
    PixelOut out = {final_c, 1, m.steps, sh.steps};
    return out;
}

static inline int to_u8(double c) {
    double tm = c / (1.0 + fmax2(c, 0.0));
    int q = (int)(sqrt(clamp01(tm)) * 255.0 + 0.5);
    return q < 0 ? 0 : (q > 255 ? 255 : q);
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !*s) return def_val;
    int64_t acc = 0;
    for (const unsigned char *p = (const unsigned char *)s; *p; ++p) {
        if (*p < '0' || *p > '9') return def_val;
        acc = acc * 10 + (int64_t)(*p - '0');
        if (acc > 1000000) return def_val;
    }
    return acc > 0 ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int dim = (scale <= 1) ? 32 : ((scale >= 8) ? 96 : (32 + (scale - 1) * 9));
    int w = dim;
    int h = dim;
    int pixels = w * h;

    unsigned char *grid = (unsigned char *)malloc((size_t)pixels * 3u);
    if (!grid) return 1;

    Vec3 ro = v3(0.25, 1.95, 4.35);
    Vec3 ta = v3(0.0, 0.78, 0.0);
    Vec3 cw = v3_norm(v3_sub(ta, ro));
    Vec3 cu = v3_norm(v3_cross(cw, v3(0.0, 1.0, 0.0)));
    Vec3 cv = v3_cross(cu, cw);
    double fl = 1.95;

    int64_t hits = 0;
    int64_t misses = 0;
    int64_t total_steps = 0;
    int64_t shadow_steps = 0;
    double lum_sum = 0.0;

    double inv_w = 1.0 / (double)w;
    double inv_h = 1.0 / (double)h;

    for (int py = 0; py < h; ++py) {
        double v = 1.0 - 2.0 * (((double)py + 0.5) * inv_h);
        for (int px = 0; px < w; ++px) {
            double u = 2.0 * (((double)px + 0.5) * inv_w) - 1.0;
            Vec3 rd = v3_norm(v3_add(v3_add(v3_scale(cu, u), v3_scale(cv, v)), v3_scale(cw, fl)));
            PixelOut po = shade_pixel(ro, rd);
            int r8 = to_u8(po.col.x);
            int g8 = to_u8(po.col.y);
            int b8 = to_u8(po.col.z);
            int idx = (py * w + px) * 3;
            grid[idx] = (unsigned char)r8;
            grid[idx + 1] = (unsigned char)g8;
            grid[idx + 2] = (unsigned char)b8;
            if (po.hit) hits++; else misses++;
            total_steps += po.steps;
            shadow_steps += po.sh_steps;
            lum_sum += (0.2126 * (double)r8 + 0.7152 * (double)g8 + 0.0722 * (double)b8) / 255.0;
        }
    }

    uint64_t fnv = FNV64_OFFSET;
    for (int i = 0; i < pixels * 3; ++i) {
        fnv ^= (uint64_t)grid[i];
        fnv *= FNV64_PRIME;
    }
    free(grid);

    int64_t mean_lum_e6 = (int64_t)((lum_sum / (double)pixels) * 1.0e6 + 0.5);
    printf("sdf_raymarcher scale=%d width=%d height=%d pixels=%d max_steps=%d ao_taps=5\n",
           scale, w, h, pixels, MAX_STEPS);
    printf("result hits=%lld misses=%lld total_steps=%lld shadow_steps=%lld "
           "mean_lum_e6=%lld fnv64=%016llx\n",
           (long long)hits, (long long)misses, (long long)total_steps, (long long)shadow_steps,
           (long long)mean_lum_e6, (unsigned long long)fnv);
    return 0;
}
