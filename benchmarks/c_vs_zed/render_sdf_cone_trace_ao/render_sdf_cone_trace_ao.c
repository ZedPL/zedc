/* 3D Signed Distance Field Sphere-Traced Raymarcher with Penumbra Soft Shadows,
 * Cone-Traced Ambient Occlusion, and 1-Bounce Indirect GI (C99 Reference).
 * Pure deterministic computation, bit-exact IEEE-754 parity with Pure-Zed counterpart.
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define RES_W 48
#define RES_H 32
#define N_PIX (RES_W * RES_H)
#define TILE_SZ 8
#define NTX (RES_W / TILE_SZ)
#define NTY (RES_H / TILE_SZ)
#define N_ORBS 6
#define MAX_PRIMARY_STEPS 64
#define MAX_SHADOW_STEPS 24
#define AO_STEPS 5
#define GI_STEPS 4

static const double PI_V = 3.14159265358979323846;

typedef struct {
    double x, y, z;
} Vec3;

typedef struct {
    double dist;
    int mat;
} SdfHit;

typedef struct {
    double orb_x[N_ORBS];
    double orb_y[N_ORBS];
    double orb_z[N_ORBS];
    double orb_r[N_ORBS];
    double orb_cr[N_ORBS];
    double orb_cg[N_ORBS];
    double orb_cb[N_ORBS];
    double anim_t;
} Scene;

typedef struct {
    int fb[N_PIX];
    int64_t primary_hits;
    int64_t primary_misses;
    int64_t primary_steps;
    int64_t shadow_rays;
    int64_t shadow_steps;
    int64_t ao_taps;
    int64_t gi_taps;
    double hdr_energy;
    uint64_t fb_fnv64;
    uint64_t tile_fnv64;
} State;

static inline double fabs2(double x) { return x < 0.0 ? -x : x; }
static inline double fmin2(double a, double b) { return a < b ? a : b; }
static inline double fmax2(double a, double b) { return a > b ? a : b; }
static inline double cf(double v, double lo, double hi) {
    return v < lo ? lo : (v > hi ? hi : v);
}
static inline int ci(int v, int lo, int hi) { return v < lo ? lo : (v > hi ? hi : v); }
static inline int ti(double v) { return (int)v; }
static inline int64_t ri64(double v) { return (int64_t)(v >= 0.0 ? v + 0.5 : v - 0.5); }

static inline double ffloor(double x) {
    int t = ti(x);
    return (double)t > x ? (double)(t - 1) : (double)t;
}

static inline double fsin(double x) {
    double tp = 2.0 * PI_V;
    double hp = 0.5 * PI_V;
    double r0 = x - (double)ri64(x / tp) * tp;
    double r = r0 > hp ? PI_V - r0 : (r0 < -hp ? -PI_V - r0 : r0);
    double r2 = r * r;
    return r * (1.0 - r2 / 6.0 * (1.0 - r2 / 20.0 * (1.0 - r2 / 42.0 * (1.0 - r2 / 72.0))));
}

static inline double fcos(double x) { return fsin(x + 0.5 * PI_V); }

static inline Vec3 v3(double x, double y, double z) {
    Vec3 r = {x, y, z};
    return r;
}

static inline Vec3 vadd(Vec3 a, Vec3 b) { return v3(a.x + b.x, a.y + b.y, a.z + b.z); }
static inline Vec3 vsub(Vec3 a, Vec3 b) { return v3(a.x - b.x, a.y - b.y, a.z - b.z); }
static inline Vec3 vmul(Vec3 a, double s) { return v3(a.x * s, a.y * s, a.z * s); }
static inline Vec3 vhad(Vec3 a, Vec3 b) { return v3(a.x * b.x, a.y * b.y, a.z * b.z); }
static inline double vdot(Vec3 a, Vec3 b) { return a.x * b.x + a.y * b.y + a.z * b.z; }

static inline Vec3 vcross(Vec3 a, Vec3 b) {
    return v3(a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x);
}

static inline Vec3 vnorm(Vec3 v) {
    double l2 = vdot(v, v);
    if (l2 <= 1.0e-18) return v3(0.0, 1.0, 0.0);
    double inv = 1.0 / sqrt(l2);
    return v3(v.x * inv, v.y * inv, v.z * inv);
}

static inline Vec3 vmix(Vec3 a, Vec3 b, double t) {
    double u = 1.0 - t;
    return v3(a.x * u + b.x * t, a.y * u + b.y * t, a.z * u + b.z * t);
}

static inline uint32_t rng_next(uint32_t s) {
    uint32_t x = s;
    x ^= (x << 13);
    x ^= (x >> 17);
    x ^= (x << 5);
    return x;
}

static inline double rng_f01(uint32_t s) {
    return (double)(s & 0x00FFFFFFU) / 16777216.0;
}

static inline uint64_t fnv64_step(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h ^= (u >> (k * 8)) & 0xFFULL;
        h *= 1099511628211ULL;
    }
    return h;
}

static inline double aces_ch(double x) {
    double v = fmax2(x, 0.0);
    double num = v * (2.51 * v + 0.03);
    double den = v * (2.43 * v + 0.59) + 0.14;
    return cf(num / den, 0.0, 1.0);
}

static inline int q8(double v) {
    return ci((int)ri64(sqrt(cf(v, 0.0, 1.0)) * 255.0), 0, 255);
}

/* Signed Distance Field primitives and smooth CSG operators */
static inline double sd_sphere(Vec3 p, Vec3 c, double r) {
    Vec3 d = vsub(p, c);
    return sqrt(vdot(d, d)) - r;
}

static inline double sd_round_box(Vec3 p, Vec3 c, Vec3 b, double r) {
    double qx = fabs2(p.x - c.x) - b.x;
    double qy = fabs2(p.y - c.y) - b.y;
    double qz = fabs2(p.z - c.z) - b.z;
    double ox = fmax2(qx, 0.0);
    double oy = fmax2(qy, 0.0);
    double oz = fmax2(qz, 0.0);
    double outside = sqrt(ox * ox + oy * oy + oz * oz);
    double inside = fmin2(fmax2(qx, fmax2(qy, qz)), 0.0);
    return outside + inside - r;
}

static inline double sd_torus(Vec3 p, Vec3 c, double major_r, double minor_r) {
    double dx = p.x - c.x;
    double dy = p.y - c.y;
    double dz = p.z - c.z;
    double qx = sqrt(dx * dx + dz * dz) - major_r;
    return sqrt(qx * qx + dy * dy) - minor_r;
}

static inline double sd_cylinder_y(Vec3 p, double cx, double cz, double half_h, double r) {
    double dx = p.x - cx;
    double dz = p.z - cz;
    double dr = sqrt(dx * dx + dz * dz) - r;
    double dy = fabs2(p.y) - half_h;
    double ox = fmax2(dr, 0.0);
    double oy = fmax2(dy, 0.0);
    return fmin2(fmax2(dr, dy), 0.0) + sqrt(ox * ox + oy * oy);
}

static inline double smin_poly(double a, double b, double k) {
    double h = cf(0.5 + 0.5 * (b - a) / k, 0.0, 1.0);
    return b * (1.0 - h) + a * h - k * h * (1.0 - h);
}

static inline double smax_poly(double a, double b, double k) {
    return -smin_poly(-a, -b, k);
}

static void init_scene(Scene *sc) {
    uint32_t s = 0x9E3779B9U;
    sc->anim_t = 0.0;
    for (int i = 0; i < N_ORBS; i++) {
        double ang = (double)i * (2.0 * PI_V / (double)N_ORBS) + 0.35;
        s = rng_next(s);
        double rad_ring = 2.55 + 0.65 * rng_f01(s);
        s = rng_next(s);
        double oy = -0.68 + 0.58 * rng_f01(s);
        s = rng_next(s);
        double r = 0.24 + 0.16 * rng_f01(s);
        s = rng_next(s);
        double c0 = 0.25 + 0.68 * rng_f01(s);
        s = rng_next(s);
        double c1 = 0.25 + 0.68 * rng_f01(s);
        s = rng_next(s);
        double c2 = 0.25 + 0.68 * rng_f01(s);
        sc->orb_x[i] = fcos(ang) * rad_ring;
        sc->orb_y[i] = oy;
        sc->orb_z[i] = fsin(ang) * rad_ring;
        sc->orb_r[i] = r;
        sc->orb_cr[i] = c0;
        sc->orb_cg[i] = c1;
        sc->orb_cb[i] = c2;
    }
}

/* Full scene SDF returning distance and material ID */
static SdfHit map_scene(const Scene *sc, Vec3 p) {
    /* 1. Ground plane with subtle radial ripple */
    double r_xz = sqrt(p.x * p.x + p.z * p.z);
    double d_floor = p.y + 1.15 + 0.025 * fsin(r_xz * 2.2 - sc->anim_t);
    double best_d = d_floor;
    int best_m = 0;

    /* 2. Hero CSG sculpture: chamfered box + smooth-unioned orbiting spheres - hollow core */
    double t = sc->anim_t;
    double d_box = sd_round_box(p, v3(0.0, -0.15, 0.0), v3(0.68, 0.68, 0.68), 0.14);
    double d_hollow = sd_sphere(p, v3(0.0, -0.15, 0.0), 0.86);
    double d_core = smax_poly(d_box, -d_hollow, 0.12);
    double s1x = 0.72 * fcos(t * 1.1);
    double s1z = 0.72 * fsin(t * 1.1);
    double d_meta1 = sd_sphere(p, v3(s1x, 0.35 + 0.22 * fsin(t * 1.7), s1z), 0.38);
    double d_meta2 = sd_sphere(p, v3(-s1x * 0.85, -0.32 + 0.20 * fcos(t * 1.3), -s1z * 0.85), 0.34);
    double d_torus = sd_torus(p, v3(0.0, 0.05, 0.0), 1.32, 0.14);
    double d_hero = smin_poly(smin_poly(d_core, d_meta1, 0.28), d_meta2, 0.25);
    d_hero = smin_poly(d_hero, d_torus, 0.18);
    if (d_hero < best_d) {
        best_d = d_hero;
        best_m = 1;
    }

    /* 3. Courtyard pillars (4 symmetric columns + top/bottom caps) */
    Vec3 q = v3(fabs2(p.x), p.y, fabs2(p.z));
    double d_col = sd_cylinder_y(q, 2.85, 2.85, 1.35, 0.28);
    double d_cap = sd_round_box(q, v3(2.85, 1.42, 2.85), v3(0.36, 0.10, 0.36), 0.04);
    double d_base = sd_round_box(q, v3(2.85, -1.04, 2.85), v3(0.38, 0.10, 0.38), 0.04);
    double d_arch = fmin2(d_col, fmin2(d_cap, d_base));
    if (d_arch < best_d) {
        best_d = d_arch;
        best_m = 2;
    }

    /* 4. Procedural PRNG orbs (stressing flat-array memory access in inner SDF) */
    for (int i = 0; i < N_ORBS; i++) {
        double dx = p.x - sc->orb_x[i];
        double dy = p.y - sc->orb_y[i];
        double dz = p.z - sc->orb_z[i];
        double d_orb = sqrt(dx * dx + dy * dy + dz * dz) - sc->orb_r[i];
        if (d_orb < best_d) {
            best_d = d_orb;
            best_m = 10 + i;
        }
    }

    SdfHit res = {best_d, best_m};
    return res;
}

static inline double map_dist(const Scene *sc, Vec3 p) {
    return map_scene(sc, p).dist;
}

/* Tetrahedron technique normal estimation (4 SDF evaluations) */
static Vec3 calc_normal(const Scene *sc, Vec3 p) {
    double h = 0.0006;
    double d1 = map_dist(sc, v3(p.x + h, p.y - h, p.z - h));
    double d2 = map_dist(sc, v3(p.x - h, p.y - h, p.z + h));
    double d3 = map_dist(sc, v3(p.x - h, p.y + h, p.z - h));
    double d4 = map_dist(sc, v3(p.x + h, p.y + h, p.z + h));
    return vnorm(v3(d1 - d2 - d3 + d4, -d1 - d2 + d3 + d4, -d1 + d2 - d3 + d4));
}

/* Material albedo lookup */
static Vec3 get_albedo(const Scene *sc, Vec3 p, int mat) {
    if (mat == 0) {
        int ix = ti(ffloor(p.x * 1.25));
        int iz = ti(ffloor(p.z * 1.25));
        int chk = (ix + iz) & 1;
        return chk != 0 ? v3(0.76, 0.74, 0.69) : v3(0.24, 0.27, 0.31);
    }
    if (mat == 1) {
        return v3(0.84, 0.42, 0.24);
    }
    if (mat == 2) {
        return v3(0.78, 0.79, 0.82);
    }
    int idx = mat - 10;
    if (idx >= 0 && idx < N_ORBS) {
        return v3(sc->orb_cr[idx], sc->orb_cg[idx], sc->orb_cb[idx]);
    }
    return v3(0.5, 0.5, 0.5);
}

/* Improved penumbra soft shadow raymarch (Aaltonen / IQ) */
static double trace_soft_shadow(const Scene *sc, Vec3 ro, Vec3 rd, double tmin, double tmax,
                                double k, int64_t *steps_out) {
    double res = 1.0;
    double ph = 1.0e20;
    double t = tmin;
    int64_t steps = 0;
    for (int i = 0; i < MAX_SHADOW_STEPS; i++) {
        if (t >= tmax) break;
        steps++;
        double h = map_dist(sc, vadd(ro, vmul(rd, t)));
        if (h < 0.0005) {
            *steps_out += steps;
            return 0.0;
        }
        double y = (h * h) / (2.0 * ph);
        double d_sq = fmax2(h * h - y * y, 0.0);
        double d = sqrt(d_sq);
        double denom = fmax2(0.0, t - y);
        if (denom > 1.0e-6) {
            res = fmin2(res, k * d / denom);
        }
        ph = h;
        t += cf(h, 0.02, 0.45);
        if (res < 0.002) break;
    }
    *steps_out += steps;
    return cf(res, 0.0, 1.0);
}

/* Cone-traced SDF Ambient Occlusion along surface normal */
static double calc_cone_ao(const Scene *sc, Vec3 pos, Vec3 nor, int64_t *taps_out) {
    double occ = 0.0;
    double sca = 1.0;
    for (int i = 0; i < AO_STEPS; i++) {
        double h = 0.025 + 0.14 * (double)i * (double)i * 0.45;
        double d = map_dist(sc, vadd(pos, vmul(nor, h)));
        occ += (h - d) * sca;
        sca *= 0.72;
    }
    *taps_out += AO_STEPS;
    return cf(1.0 - 2.35 * occ, 0.0, 1.0);
}

/* 1-bounce cone-traced indirect GI / color-bleed approximation */
static Vec3 calc_cone_gi(const Scene *sc, Vec3 pos, Vec3 dir, int64_t *taps_out) {
    Vec3 gi = v3(0.0, 0.0, 0.0);
    double w = 0.55;
    double t = 0.12;
    for (int i = 0; i < GI_STEPS; i++) {
        Vec3 sp = vadd(pos, vmul(dir, t));
        SdfHit hit = map_scene(sc, sp);
        double cone_r = t * 0.38;
        double cover = cf((cone_r - hit.dist) / fmax2(cone_r, 1.0e-4), 0.0, 1.0);
        if (cover > 0.0) {
            Vec3 alb = get_albedo(sc, sp, hit.mat);
            gi = vadd(gi, vmul(alb, cover * w));
        }
        t += fmax2(hit.dist, 0.18 + 0.12 * (double)i);
        w *= 0.62;
    }
    *taps_out += GI_STEPS;
    return gi;
}

static Vec3 sky_color(Vec3 rd, Vec3 sun_dir) {
    double t = cf(0.5 * (rd.y + 1.0), 0.0, 1.0);
    Vec3 base = vmix(v3(0.16, 0.22, 0.30), v3(0.58, 0.76, 0.96), t);
    double sd = fmax2(vdot(rd, sun_dir), 0.0);
    double sd2 = sd * sd;
    double sd4 = sd2 * sd2;
    double sd8 = sd4 * sd4;
    double sd16 = sd8 * sd8;
    return vadd(base, vmul(v3(1.15, 0.92, 0.64), sd16));
}

static void render_frame(Scene *sc, int frame_idx, State *st) {
    double ang = 0.55 + (double)frame_idx * 0.42;
    sc->anim_t = (double)frame_idx * 0.65;

    Vec3 cam_p = v3(5.4 * fcos(ang), 2.15 + 0.28 * fsin(ang * 1.5), 5.4 * fsin(ang));
    Vec3 target = v3(0.0, -0.15, 0.0);
    Vec3 fwd = vnorm(vsub(target, cam_p));
    Vec3 rt = vnorm(vcross(fwd, v3(0.0, 1.0, 0.0)));
    Vec3 up = vcross(rt, fwd);

    Vec3 sun_dir = vnorm(v3(0.62, 0.74, 0.48));
    Vec3 rim_dir = vnorm(v3(-0.72, 0.45, -0.52));

    double inv_w = 1.0 / (double)RES_W;
    double inv_h = 1.0 / (double)RES_H;
    double aspect = (double)RES_W / (double)RES_H;

    for (int ty = 0; ty < NTY; ty++) {
        for (int tx = 0; tx < NTX; tx++) {
            int64_t tile_acc = 0;
            for (int ly = 0; ly < TILE_SZ; ly++) {
                int py = ty * TILE_SZ + ly;
                double v = 1.0 - 2.0 * (((double)py + 0.5) * inv_h);
                for (int lx = 0; lx < TILE_SZ; lx++) {
                    int px = tx * TILE_SZ + lx;
                    double u = (2.0 * (((double)px + 0.5) * inv_w) - 1.0) * aspect;
                    Vec3 rd = vnorm(vadd(vadd(vmul(rt, u * 0.62), vmul(up, v * 0.62)), fwd));

                    /* Primary sphere-traced raymarch */
                    double t = 0.01;
                    int hit_mat = -1;
                    int64_t steps = 0;
                    for (int s = 0; s < MAX_PRIMARY_STEPS; s++) {
                        steps++;
                        Vec3 p = vadd(cam_p, vmul(rd, t));
                        SdfHit h = map_scene(sc, p);
                        if (h.dist < 0.0008) {
                            hit_mat = h.mat;
                            break;
                        }
                        t += h.dist;
                        if (t > 28.0) break;
                    }
                    st->primary_steps += steps;

                    Vec3 col;
                    if (hit_mat >= 0) {
                        st->primary_hits++;
                        Vec3 pos = vadd(cam_p, vmul(rd, t));
                        Vec3 nor = calc_normal(sc, pos);
                        Vec3 alb = get_albedo(sc, pos, hit_mat);
                        Vec3 so = vadd(pos, vmul(nor, 0.0035));

                        /* Key light + penumbra soft shadow */
                        double ndl = fmax2(vdot(nor, sun_dir), 0.0);
                        double sh_sun = 0.0;
                        if (ndl > 0.0) {
                            st->shadow_rays++;
                            sh_sun = trace_soft_shadow(sc, so, sun_dir, 0.02, 16.0, 14.0,
                                                       &st->shadow_steps);
                        }

                        /* Rim light + soft shadow */
                        double ndr = fmax2(vdot(nor, rim_dir), 0.0);
                        double sh_rim = 0.0;
                        if (ndr > 0.0) {
                            st->shadow_rays++;
                            sh_rim = trace_soft_shadow(sc, so, rim_dir, 0.02, 14.0, 10.0,
                                                       &st->shadow_steps);
                        }

                        /* Cone-traced ambient occlusion */
                        double ao = calc_cone_ao(sc, pos, nor, &st->ao_taps);

                        /* Reflected direction for 1-bounce cone-traced GI & specular */
                        double rdn = vdot(rd, nor);
                        Vec3 refl = vnorm(vsub(rd, vmul(nor, 2.0 * rdn)));
                        Vec3 gi_dir = vnorm(vadd(vmul(nor, 0.65), vmul(refl, 0.35)));
                        Vec3 gi_col = calc_cone_gi(sc, so, gi_dir, &st->gi_taps);

                        /* Specular Blinn-Phong + Schlick Fresnel */
                        Vec3 view_dir = vmul(rd, -1.0);
                        Vec3 half_v = vnorm(vadd(sun_dir, view_dir));
                        double ndh = fmax2(vdot(nor, half_v), 0.0);
                        double sp2 = ndh * ndh;
                        double sp4 = sp2 * sp2;
                        double sp8 = sp4 * sp4;
                        double sp16 = sp8 * sp8;
                        double sp32 = sp16 * sp16;

                        double f0 = hit_mat == 1 ? 0.18 : (hit_mat >= 10 ? 0.12 : 0.04);
                        double om = cf(1.0 - fmax2(vdot(nor, view_dir), 0.0), 0.0, 1.0);
                        double om2 = om * om;
                        double om5 = om2 * om2 * om;
                        double fres = f0 + (1.0 - f0) * om5;

                        /* Combine direct, ambient occlusion, indirect GI, and specular */
                        Vec3 direct_sun = vmul(vhad(alb, v3(2.35, 2.10, 1.75)), ndl * sh_sun);
                        Vec3 direct_rim = vmul(vhad(alb, v3(0.42, 0.64, 0.95)), ndr * sh_rim);
                        Vec3 sky_amb = vmul(vhad(alb, v3(0.24, 0.32, 0.44)),
                                            (0.5 + 0.5 * nor.y) * ao);
                        Vec3 gi_bounce = vmul(vhad(alb, gi_col), 0.58 * ao);
                        Vec3 spec = vmul(v3(2.40, 2.15, 1.85), sp32 * sh_sun * (0.35 + fres));
                        Vec3 refl_sky = vmul(sky_color(refl, sun_dir), fres * ao * 0.42);

                        col = vadd(vadd(direct_sun, direct_rim),
                                   vadd(vadd(sky_amb, gi_bounce), vadd(spec, refl_sky)));

                        /* Rational distance fog (bit-exact, no exp()) */
                        double fog = 1.0 / (1.0 + t * t * 0.0042);
                        col = vmix(sky_color(rd, sun_dir), col, fog);
                    } else {
                        st->primary_misses++;
                        col = sky_color(rd, sun_dir);
                    }

                    st->hdr_energy += col.x + col.y + col.z;
                    int rgb = (q8(aces_ch(col.x)) << 16) | (q8(aces_ch(col.y)) << 8) |
                              q8(aces_ch(col.z));
                    st->fb[py * RES_W + px] = rgb;
                    tile_acc += (int64_t)rgb;
                }
            }
            st->tile_fnv64 = fnv64_step(st->tile_fnv64, tile_acc);
        }
    }

    for (int p = 0; p < N_PIX; p++) {
        st->fb_fnv64 = fnv64_step(st->fb_fnv64, (int64_t)st->fb[p]);
    }
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        long v = strtol(argv[1], NULL, 10);
        if (v > 0 && v <= 1000000) scale = (int)v;
    }
    int frames = 1 * scale;

    Scene *sc = (Scene *)calloc(1, sizeof(Scene));
    State *st = (State *)calloc(1, sizeof(State));
    if (!sc || !st) {
        free(sc);
        free(st);
        return 1;
    }
    init_scene(sc);
    st->fb_fnv64 = 14695981039346656037ULL;
    st->tile_fnv64 = 14695981039346656037ULL;

    for (int f = 0; f < frames; f++) {
        render_frame(sc, f, st);
    }

    printf("render_sdf_cone_trace_ao scale=%d res=%dx%d tile=%dx%d frames=%d orbs=%d max_steps=%d\n",
           scale, RES_W, RES_H, TILE_SZ, TILE_SZ, frames, N_ORBS, MAX_PRIMARY_STEPS);
    printf("stats primary_hits=%lld primary_misses=%lld primary_steps=%lld shadow_rays=%lld shadow_steps=%lld ao_taps=%lld gi_taps=%lld\n",
           (long long)st->primary_hits, (long long)st->primary_misses,
           (long long)st->primary_steps, (long long)st->shadow_rays,
           (long long)st->shadow_steps, (long long)st->ao_taps, (long long)st->gi_taps);
    printf("result hdr_energy_e4=%lld fb_fnv64=%016llx tile_fnv64=%016llx\n",
           (long long)ri64(st->hdr_energy * 10000.0),
           (unsigned long long)st->fb_fnv64,
           (unsigned long long)st->tile_fnv64);

    free(sc);
    free(st);
    return 0;
}
