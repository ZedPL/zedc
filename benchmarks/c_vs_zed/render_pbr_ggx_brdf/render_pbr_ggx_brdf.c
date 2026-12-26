/*
 * GGX Cook-Torrance Microfacet PBR BRDF Tile Shader (Exact f64 Fresnel/NDF/Geometry)
 *
 * Standalone C99 reference benchmark (compiles with `gcc -O3 -ffp-contract=off -lm`).
 * Uses strict IEEE-754 f64 arithmetic + hardware sqrt only (zero libm transcendentals)
 * for 100% bit-exact parity with `render_pbr_ggx_brdf.zed`.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>

#define WIDTH 256
#define HEIGHT 256
#define TILE_SIZE 16
#define TILES_X (WIDTH / TILE_SIZE)
#define TILES_Y (HEIGHT / TILE_SIZE)
#define NUM_TILES (TILES_X * TILES_Y)
#define TILE_PIXELS (TILE_SIZE * TILE_SIZE)
#define NUM_SPHERES 8
#define NUM_DIR_LIGHTS 2
#define NUM_POINT_LIGHTS 16

static const double PI_D = 3.14159265358979323846;
static const double INV_PI_D = 0.31830988618379067154;
static const int64_t M32 = 4294967295LL;

typedef struct {
    double x;
    double y;
    double z;
} Vec3;

typedef struct {
    Vec3 center;
    double radius;
    Vec3 albedo;
    double rough;
    double metal;
    double coat;
} Sphere;

typedef struct {
    Vec3 pos;
    Vec3 color;
    double radius;
} PointLight;

typedef struct {
    Vec3 dir;
    Vec3 color;
} DirLight;

typedef struct {
    int64_t hit;
    double t;
    Vec3 pos;
    Vec3 nrm;
    Vec3 alb;
    double rough;
    double metal;
    double coat;
    double ao;
} HitInfo;

typedef struct {
    int64_t hi;
    int64_t lo;
} Hash64;

static inline double fabs_d(double x) { return x < 0.0 ? -x : x; }
static inline double fmax2(double a, double b) { return a > b ? a : b; }
static inline double fmin2(double a, double b) { return a < b ? a : b; }

static inline double clamp_d(double x, double lo, double hi) {
    if (x < lo) return lo;
    if (x > hi) return hi;
    return x;
}

static inline double clamp01(double x) { return clamp_d(x, 0.0, 1.0); }

static inline Vec3 v3(double x, double y, double z) {
    Vec3 r = {x, y, z};
    return r;
}

static inline Vec3 v3_add(Vec3 a, Vec3 b) { return v3(a.x + b.x, a.y + b.y, a.z + b.z); }
static inline Vec3 v3_sub(Vec3 a, Vec3 b) { return v3(a.x - b.x, a.y - b.y, a.z - b.z); }
static inline Vec3 v3_mul(Vec3 a, Vec3 b) { return v3(a.x * b.x, a.y * b.y, a.z * b.z); }
static inline Vec3 v3_scale(Vec3 a, double s) { return v3(a.x * s, a.y * s, a.z * s); }
static inline double v3_dot(Vec3 a, Vec3 b) { return a.x * b.x + a.y * b.y + a.z * b.z; }

static inline Vec3 v3_cross(Vec3 a, Vec3 b) {
    return v3(a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x);
}

static inline Vec3 v3_norm(Vec3 a) {
    double l2 = v3_dot(a, a);
    if (l2 <= 1.0e-18) return v3(0.0, 1.0, 0.0);
    return v3_scale(a, 1.0 / sqrt(l2));
}

static inline Vec3 v3_lerp(Vec3 a, Vec3 b, double t) {
    return v3(a.x + (b.x - a.x) * t, a.y + (b.y - a.y) * t, a.z + (b.z - a.z) * t);
}

static inline int64_t rng_next(int64_t s) {
    int64_t s1 = (s ^ (s << 13)) & M32;
    int64_t s2 = s1 ^ (s1 >> 17);
    return (s2 ^ (s2 << 5)) & M32;
}

static inline double rng_f64(int64_t s) { return (double)s * 2.3283064365386963e-10; }

static inline Hash64 fnv_byte(Hash64 h, int64_t b) {
    int64_t xlo = h.lo ^ (b & 255LL);
    int64_t plo = xlo * 435LL;
    int64_t nhi = (h.hi * 435LL + (plo >> 32) + ((xlo & 16777215LL) << 8)) & M32;
    Hash64 out = {nhi, plo & M32};
    return out;
}

static inline int64_t to_q(double x, double scale) {
    double v = clamp01(x) * scale + 0.5;
    return (int64_t)v;
}

static inline int64_t floor_i(double x) {
    int64_t t = (int64_t)x;
    return ((double)t > x) ? (t - 1LL) : t;
}

/* Exact Trowbridge-Reitz GGX Normal Distribution Function (NDF). */
static inline double d_ggx(double ndoth, double alpha) {
    double a2 = alpha * alpha;
    double nh2 = ndoth * ndoth;
    double denom = nh2 * (a2 - 1.0) + 1.0;
    return a2 / (PI_D * denom * denom);
}

/* Exact Smith Height-Correlated GGX Visibility: G2 / (4 * ndotv * ndotl). */
static inline double v_smith_ggx_correlated(double ndotv, double ndotl, double alpha) {
    double a2 = alpha * alpha;
    double gv = ndotl * sqrt(ndotv * ndotv * (1.0 - a2) + a2);
    double gl = ndotv * sqrt(ndotl * ndotl * (1.0 - a2) + a2);
    double denom = gv + gl;
    if (denom <= 1.0e-12) return 0.0;
    return 0.5 / denom;
}

/* Exact Schlick Fresnel reflectance for conductor/dielectric base layer. */
static inline Vec3 fresnel_schlick(double vdoth, Vec3 f0) {
    double om = clamp01(1.0 - vdoth);
    double om2 = om * om;
    double om5 = om2 * om2 * om;
    return v3(
        f0.x + (1.0 - f0.x) * om5,
        f0.y + (1.0 - f0.y) * om5,
        f0.z + (1.0 - f0.z) * om5
    );
}

/* Exact unpolarized dielectric Snell Fresnel reflectance (s- and p-polarized). */
static inline double fresnel_dielectric_exact(double cos_i, double ior) {
    double ci = clamp01(cos_i);
    double inv_eta = 1.0 / ior;
    double sin2_t = inv_eta * inv_eta * (1.0 - ci * ci);
    if (sin2_t >= 1.0) return 1.0;
    double ct = sqrt(1.0 - sin2_t);
    double rs = (ci - ior * ct) / (ci + ior * ct);
    double rp = (ior * ci - ct) / (ior * ci + ct);
    return 0.5 * (rs * rs + rp * rp);
}

/* Exact Cook-Torrance GGX BRDF evaluation (diffuse + specular + clearcoat). */
static Vec3 eval_ggx_brdf(
    Vec3 n,
    Vec3 v,
    Vec3 l,
    Vec3 albedo,
    double rough,
    double metal,
    double coat
) {
    double ndotv = fmax2(v3_dot(n, v), 1.0e-4);
    double ndotl = v3_dot(n, l);
    if (ndotl <= 0.0) return v3(0.0, 0.0, 0.0);

    Vec3 h = v3_norm(v3_add(v, l));
    double ndoth = clamp01(v3_dot(n, h));
    double vdoth = clamp01(v3_dot(v, h));

    double alpha = fmax2(rough * rough, 0.0016);
    Vec3 f0 = v3_lerp(v3(0.04, 0.04, 0.04), albedo, metal);
    double d = d_ggx(ndoth, alpha);
    double vis = v_smith_ggx_correlated(ndotv, ndotl, alpha);
    Vec3 f = fresnel_schlick(vdoth, f0);

    Vec3 spec = v3_scale(f, d * vis);
    Vec3 kd = v3_scale(v3(1.0 - f.x, 1.0 - f.y, 1.0 - f.z), (1.0 - metal) * INV_PI_D);
    Vec3 diff = v3_mul(kd, albedo);
    Vec3 base = v3_add(diff, spec);

    if (coat > 0.0) {
        double fc = fresnel_dielectric_exact(vdoth, 1.5);
        double dc = d_ggx(ndoth, 0.04);
        double vc = 0.25 / fmax2(vdoth * vdoth, 1.0e-4);
        double coat_s = coat * dc * vc * fc;
        double atten = 1.0 - coat * fc;
        return v3(
            base.x * atten + coat_s,
            base.y * atten + coat_s,
            base.z * atten + coat_s
        );
    }
    return base;
}

static void build_spheres(Sphere spheres[NUM_SPHERES]) {
    spheres[0] = (Sphere){v3(-2.10, -0.35, 0.35), 0.65, v3(0.86, 0.22, 0.16), 0.14, 0.00, 0.85};
    spheres[1] = (Sphere){v3(-0.70, -0.35, 0.35), 0.65, v3(0.95, 0.78, 0.36), 0.22, 1.00, 0.00};
    spheres[2] = (Sphere){v3(0.70, -0.35, 0.35), 0.65, v3(0.20, 0.68, 0.88), 0.38, 0.25, 0.60};
    spheres[3] = (Sphere){v3(2.10, -0.35, 0.35), 0.65, v3(0.84, 0.86, 0.90), 0.10, 1.00, 0.20};
    spheres[4] = (Sphere){v3(-1.80, 0.55, -1.20), 0.72, v3(0.24, 0.76, 0.34), 0.55, 0.00, 0.40};
    spheres[5] = (Sphere){v3(-0.35, 0.62, -1.35), 0.78, v3(0.92, 0.54, 0.32), 0.30, 0.90, 0.00};
    spheres[6] = (Sphere){v3(1.10, 0.58, -1.25), 0.74, v3(0.68, 0.34, 0.86), 0.46, 0.15, 0.75};
    spheres[7] = (Sphere){v3(2.45, 0.50, -1.05), 0.68, v3(0.74, 0.78, 0.82), 0.72, 0.65, 0.10};
}

static void build_dir_lights(DirLight lights[NUM_DIR_LIGHTS]) {
    lights[0] = (DirLight){v3_norm(v3(0.62, 0.78, 0.45)), v3(3.40, 3.10, 2.70)};
    lights[1] = (DirLight){v3_norm(v3(-0.75, 0.42, -0.50)), v3(1.15, 1.45, 2.10)};
}

static void build_point_lights(PointLight lights[NUM_POINT_LIGHTS]) {
    int64_t rng = 2654435769LL;
    for (int i = 0; i < NUM_POINT_LIGHTS; i++) {
        rng = rng_next(rng);
        double px = (rng_f64(rng) * 2.0 - 1.0) * 4.2;
        rng = rng_next(rng);
        double py = 0.25 + rng_f64(rng) * 3.1;
        rng = rng_next(rng);
        double pz = (rng_f64(rng) * 2.0 - 1.0) * 3.2;
        rng = rng_next(rng);
        double cr = 1.6 + rng_f64(rng) * 4.8;
        rng = rng_next(rng);
        double cg = 1.6 + rng_f64(rng) * 4.8;
        rng = rng_next(rng);
        double cb = 1.6 + rng_f64(rng) * 4.8;
        rng = rng_next(rng);
        double rad = 2.4 + rng_f64(rng) * 2.1;
        lights[i] = (PointLight){v3(px, py, pz), v3(cr, cg, cb), rad};
    }
}

static HitInfo intersect_scene(Vec3 ro, Vec3 rd, const Sphere spheres[NUM_SPHERES]) {
    HitInfo best;
    best.hit = 0;
    best.t = 1.0e9;
    best.pos = v3(0.0, 0.0, 0.0);
    best.nrm = v3(0.0, 1.0, 0.0);
    best.alb = v3(0.0, 0.0, 0.0);
    best.rough = 0.5;
    best.metal = 0.0;
    best.coat = 0.0;
    best.ao = 1.0;

    for (int i = 0; i < NUM_SPHERES; i++) {
        Vec3 oc = v3_sub(ro, spheres[i].center);
        double b = v3_dot(oc, rd);
        double c = v3_dot(oc, oc) - spheres[i].radius * spheres[i].radius;
        double disc = b * b - c;
        if (disc > 0.0) {
            double t = -b - sqrt(disc);
            if (t > 1.0e-4 && t < best.t) {
                Vec3 p = v3_add(ro, v3_scale(rd, t));
                Vec3 n = v3_norm(v3_sub(p, spheres[i].center));
                best.hit = 1;
                best.t = t;
                best.pos = p;
                best.nrm = n;
                best.alb = spheres[i].albedo;
                best.rough = spheres[i].rough;
                best.metal = spheres[i].metal;
                best.coat = spheres[i].coat;
                best.ao = clamp_d(0.55 + 0.45 * (n.y * 0.5 + 0.5), 0.35, 1.0);
            }
        }
    }

    if (fabs_d(rd.y) > 1.0e-6) {
        double tg = (-1.0 - ro.y) / rd.y;
        if (tg > 1.0e-4 && tg < best.t && tg < 28.0) {
            Vec3 p = v3_add(ro, v3_scale(rd, tg));
            int64_t cx = floor_i(p.x * 1.25);
            int64_t cz = floor_i(p.z * 1.25);
            int64_t chk = (cx + cz) & 1LL;
            double fx = p.x * 1.25 - (double)cx - 0.5;
            double fz = p.z * 1.25 - (double)cz - 0.5;
            Vec3 n = v3_norm(v3(fx * 0.06, 1.0, fz * 0.06));
            best.hit = 1;
            best.t = tg;
            best.pos = p;
            best.nrm = n;
            best.alb = chk ? v3(0.76, 0.74, 0.70) : v3(0.18, 0.20, 0.24);
            best.rough = chk ? 0.28 : 0.62;
            best.metal = chk ? 0.10 : 0.00;
            best.coat = chk ? 0.30 : 0.05;
            best.ao = clamp_d(1.0 - 0.025 * (p.x * p.x + p.z * p.z), 0.30, 1.0);
        }
    }
    return best;
}

static inline double aabb_dist_sq(Vec3 bmin, Vec3 bmax, Vec3 p) {
    double dx = p.x < bmin.x ? (bmin.x - p.x) : (p.x > bmax.x ? (p.x - bmax.x) : 0.0);
    double dy = p.y < bmin.y ? (bmin.y - p.y) : (p.y > bmax.y ? (p.y - bmax.y) : 0.0);
    double dz = p.z < bmin.z ? (bmin.z - p.z) : (p.z > bmax.z ? (p.z - bmax.z) : 0.0);
    return dx * dx + dy * dy + dz * dz;
}

static Vec3 eval_sky(Vec3 rd) {
    double t = clamp01(rd.y * 0.5 + 0.5);
    Vec3 horiz = v3(0.62, 0.72, 0.86);
    Vec3 zenith = v3(0.10, 0.22, 0.48);
    return v3_lerp(horiz, zenith, t);
}

static Vec3 aces_gamma(Vec3 c) {
    double rx = clamp01((c.x * (2.51 * c.x + 0.03)) / (c.x * (2.43 * c.x + 0.59) + 0.14));
    double ry = clamp01((c.y * (2.51 * c.y + 0.03)) / (c.y * (2.43 * c.y + 0.59) + 0.14));
    double rz = clamp01((c.z * (2.51 * c.z + 0.03)) / (c.z * (2.43 * c.z + 0.59) + 0.14));
    return v3(sqrt(rx), sqrt(ry), sqrt(rz));
}

/* Verify Helmholtz reciprocity, Fresnel limits, and BRDF non-negativity. */
static int64_t verify_brdf_invariants(void) {
    Vec3 n = v3(0.0, 1.0, 0.0);
    Vec3 alb = v3(0.72, 0.45, 0.28);
    int64_t ok = 1;

    double f_norm = fresnel_dielectric_exact(1.0, 1.5);
    if (fabs_d(f_norm - 0.04) > 1.0e-12) ok = 0;
    double f_graz = fresnel_dielectric_exact(1.0e-6, 1.5);
    if (f_graz < 0.999 || f_graz > 1.0) ok = 0;

    for (int i = 0; i < 4; i++) {
        double rough = 0.12 + 0.22 * (double)i;
        double metal = (i % 2 == 0) ? 0.0 : 0.85;
        double coat = (i % 2 == 0) ? 0.6 : 0.0;
        Vec3 v = v3_norm(v3(0.35 + 0.12 * (double)i, 0.75, 0.25));
        Vec3 l = v3_norm(v3(-0.28, 0.68, 0.42 + 0.08 * (double)i));
        Vec3 f_vl = eval_ggx_brdf(n, v, l, alb, rough, metal, coat);
        Vec3 f_lv = eval_ggx_brdf(n, l, v, alb, rough, metal, coat);
        if (f_vl.x < 0.0 || f_vl.y < 0.0 || f_vl.z < 0.0) ok = 0;
        if (fabs_d(f_vl.x - f_lv.x) > 1.0e-12) ok = 0;
        if (fabs_d(f_vl.y - f_lv.y) > 1.0e-12) ok = 0;
        if (fabs_d(f_vl.z - f_lv.z) > 1.0e-12) ok = 0;
    }
    return ok;
}

static Vec3 shade_pixel(
    HitInfo hi,
    Vec3 rd,
    const DirLight dir_lights[NUM_DIR_LIGHTS],
    const PointLight point_lights[NUM_POINT_LIGHTS],
    const int active_idx[NUM_POINT_LIGHTS],
    int active_count
) {
    Vec3 v = v3_scale(rd, -1.0);
    Vec3 acc = v3(0.0, 0.0, 0.0);

    for (int i = 0; i < NUM_DIR_LIGHTS; i++) {
        double ndotl = v3_dot(hi.nrm, dir_lights[i].dir);
        if (ndotl > 0.0) {
            Vec3 brdf = eval_ggx_brdf(
                hi.nrm, v, dir_lights[i].dir, hi.alb, hi.rough, hi.metal, hi.coat
            );
            acc = v3_add(acc, v3_scale(v3_mul(brdf, dir_lights[i].color), ndotl));
        }
    }

    for (int k = 0; k < active_count; k++) {
        PointLight pl = point_lights[active_idx[k]];
        Vec3 to_l = v3_sub(pl.pos, hi.pos);
        double d2 = v3_dot(to_l, to_l);
        double r2 = pl.radius * pl.radius;
        if (d2 < r2 && d2 > 1.0e-8) {
            double inv_d = 1.0 / sqrt(d2);
            Vec3 l = v3_scale(to_l, inv_d);
            double ndotl = v3_dot(hi.nrm, l);
            if (ndotl > 0.0) {
                double ratio2 = d2 / r2;
                double win = fmax2(0.0, 1.0 - ratio2 * ratio2);
                double atten = (win * win) / (d2 + 0.15);
                Vec3 brdf = eval_ggx_brdf(
                    hi.nrm, v, l, hi.alb, hi.rough, hi.metal, hi.coat
                );
                acc = v3_add(acc, v3_scale(v3_mul(brdf, pl.color), ndotl * atten));
            }
        }
    }

    double ndotv = clamp01(v3_dot(hi.nrm, v));
    Vec3 f0 = v3_lerp(v3(0.04, 0.04, 0.04), hi.alb, hi.metal);
    Vec3 f_env = fresnel_schlick(ndotv, f0);
    double hemi = 0.5 * hi.nrm.y + 0.5;
    Vec3 amb_col = v3_lerp(v3(0.07, 0.06, 0.05), v3(0.16, 0.21, 0.30), hemi);
    Vec3 diff_amb = v3_mul(v3_mul(hi.alb, amb_col), v3_scale(v3(1.0 - f_env.x, 1.0 - f_env.y, 1.0 - f_env.z), 1.0 - hi.metal));
    Vec3 spec_amb = v3_scale(v3_mul(f_env, amb_col), 1.0 - hi.rough * 0.65);
    return v3_add(acc, v3_scale(v3_add(diff_amb, spec_amb), hi.ao));
}

int main(void) {
    Sphere spheres[NUM_SPHERES];
    DirLight dir_lights[NUM_DIR_LIGHTS];
    PointLight point_lights[NUM_POINT_LIGHTS];
    build_spheres(spheres);
    build_dir_lights(dir_lights);
    build_point_lights(point_lights);

    int64_t energy_ok = verify_brdf_invariants();

    Vec3 cam_pos = v3(0.0, 1.35, 5.40);
    Vec3 cw = v3_norm(v3_sub(v3(0.0, 0.15, 0.0), cam_pos));
    Vec3 cu = v3_norm(v3_cross(cw, v3(0.0, 1.0, 0.0)));
    Vec3 cv = v3_cross(cu, cw);
    double inv_w = 1.0 / (double)WIDTH;
    double inv_h = 1.0 / (double)HEIGHT;

    int64_t rng = 1234567891LL;
    int64_t total_hits = 0;
    int64_t culled_evals = 0;
    int64_t r_sum = 0;
    int64_t g_sum = 0;
    int64_t b_sum = 0;
    double lum_acc = 0.0;
    Hash64 hh = {3421674724LL, 2216829733LL};

    HitInfo gbuf[TILE_PIXELS];
    Vec3 rays[TILE_PIXELS];
    int active_idx[NUM_POINT_LIGHTS];

    for (int ty = 0; ty < TILES_Y; ty++) {
        for (int tx = 0; tx < TILES_X; tx++) {
            Vec3 bmin = v3(1.0e9, 1.0e9, 1.0e9);
            Vec3 bmax = v3(-1.0e9, -1.0e9, -1.0e9);
            int tile_hits = 0;

            for (int ly = 0; ly < TILE_SIZE; ly++) {
                int py = ty * TILE_SIZE + ly;
                for (int lx = 0; lx < TILE_SIZE; lx++) {
                    int px = tx * TILE_SIZE + lx;
                    int lid = ly * TILE_SIZE + lx;
                    rng = rng_next(rng);
                    double jx = (rng_f64(rng) - 0.5) * 0.5;
                    rng = rng_next(rng);
                    double jy = (rng_f64(rng) - 0.5) * 0.5;
                    double u_ndc = 2.0 * (((double)px + 0.5 + jx) * inv_w) - 1.0;
                    double v_ndc = 1.0 - 2.0 * (((double)py + 0.5 + jy) * inv_h);
                    Vec3 rd = v3_norm(v3_add(v3_add(v3_scale(cu, u_ndc), v3_scale(cv, v_ndc)), v3_scale(cw, 1.80)));
                    rays[lid] = rd;
                    HitInfo hi = intersect_scene(cam_pos, rd, spheres);
                    gbuf[lid] = hi;
                    if (hi.hit != 0) {
                        tile_hits++;
                        bmin = v3(fmin2(bmin.x, hi.pos.x), fmin2(bmin.y, hi.pos.y), fmin2(bmin.z, hi.pos.z));
                        bmax = v3(fmax2(bmax.x, hi.pos.x), fmax2(bmax.y, hi.pos.y), fmax2(bmax.z, hi.pos.z));
                    }
                }
            }

            int active_count = 0;
            if (tile_hits > 0) {
                for (int li = 0; li < NUM_POINT_LIGHTS; li++) {
                    double dsq = aabb_dist_sq(bmin, bmax, point_lights[li].pos);
                    if (dsq <= point_lights[li].radius * point_lights[li].radius) {
                        active_idx[active_count++] = li;
                    }
                }
            }
            culled_evals += (int64_t)tile_hits * (int64_t)active_count;
            total_hits += (int64_t)tile_hits;

            for (int lid = 0; lid < TILE_PIXELS; lid++) {
                HitInfo hi = gbuf[lid];
                Vec3 lin = hi.hit != 0
                    ? shade_pixel(hi, rays[lid], dir_lights, point_lights, active_idx, active_count)
                    : eval_sky(rays[lid]);
                Vec3 col = aces_gamma(lin);
                lum_acc += 0.2126 * col.x + 0.7152 * col.y + 0.0722 * col.z;
                r_sum += to_q(col.x, 10000.0);
                g_sum += to_q(col.y, 10000.0);
                b_sum += to_q(col.z, 10000.0);
                hh = fnv_byte(hh, to_q(col.x, 255.0));
                hh = fnv_byte(hh, to_q(col.y, 255.0));
                hh = fnv_byte(hh, to_q(col.z, 255.0));
                hh = fnv_byte(hh, hi.hit);
            }
        }
    }

    int64_t lum_e6 = (int64_t)(lum_acc * 1.0e6 + 0.5);
    printf(
        "render_pbr_ggx_brdf width=%d height=%d tile=%d tiles=%d pixels=%d "
        "dir_lights=%d point_lights=%d culled_evals=%lld hits=%lld energy_ok=%lld "
        "r_sum=%lld g_sum=%lld b_sum=%lld lum_e6=%lld fnv64=%08x%08x\n",
        WIDTH,
        HEIGHT,
        TILE_SIZE,
        NUM_TILES,
        WIDTH * HEIGHT,
        NUM_DIR_LIGHTS,
        NUM_POINT_LIGHTS,
        (long long)culled_evals,
        (long long)total_hits,
        (long long)energy_ok,
        (long long)r_sum,
        (long long)g_sum,
        (long long)b_sum,
        (long long)lum_e6,
        (unsigned int)hh.hi,
        (unsigned int)hh.lo
    );
    return 0;
}
