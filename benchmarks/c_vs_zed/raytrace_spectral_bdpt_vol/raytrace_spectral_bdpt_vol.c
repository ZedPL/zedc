/* Spectral Bidirectional Path Tracer (BDPT) with Henyey-Greenstein Participating Media
 * Scattering and Veach Balance-Heuristic Multiple Importance Sampling (C99 Reference).
 * Pure deterministic computation, bit-exact IEEE-754 parity with Pure-Zed counterpart.
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define RES_W 64
#define RES_H 48
#define N_PIX (RES_W * RES_H)
#define BASE_SPP 4
#define MAX_LIGHT_V 4
#define MAX_CAM_V 4
#define N_SPHERES 10
#define LIGHT_SPHERE 0
#define N_MATS 16

/* Vertex types */
#define VT_LIGHT 0
#define VT_SURF 1
#define VT_MED 2

/* Vertex flat stride: 18 doubles + 2 ints stored in separate flat arrays */
#define V_STRIDE 16
#define VI_STRIDE 2

static const double PI_D = 3.14159265358979323846;
static const double TWO_PI_D = 6.28318530717958647692;
static const double HALF_PI_D = 1.57079632679489661923;
static const double INV_PI_D = 0.31830988618379067154;
static const double INV_FOUR_PI_D = 0.07957747154594766788;
static const double LN2_D = 0.69314718055994530942;
static const double INV_LN2_D = 1.44269504088896340736;
static const double INF_D = 1.0e30;
static const double EPS_D = 1.0e-4;

/* Participating medium box: [-2.2, 2.2] x [0.0, 3.2] x [-2.2, 2.2] */
static const double MED_MIN_X = -2.2;
static const double MED_MAX_X = 2.2;
static const double MED_MIN_Y = 0.0;
static const double MED_MAX_Y = 3.2;
static const double MED_MIN_Z = -2.2;
static const double MED_MAX_Z = 2.2;

/* Spectral participating medium (450nm, 520nm, 590nm, 660nm): Rayleigh+Mie haze */
static const double SIGMA_S0 = 0.24;
static const double SIGMA_S1 = 0.19;
static const double SIGMA_S2 = 0.15;
static const double SIGMA_S3 = 0.12;

/* Extinction = scattering + absorption (sigma_a = 0.04, 0.03, 0.035, 0.05) */
static const double SIGMA_T0 = 0.28;
static const double SIGMA_T1 = 0.22;
static const double SIGMA_T2 = 0.185;
static const double SIGMA_T3 = 0.17;
static const double SIGMA_T_MEAN = 0.21375;

static const double HG_G = 0.62;

/* Studio box bounds: [-2.8, 2.8] x [0.0, 4.0] x [-2.8, 2.8] */
static const double ROOM_MIN_X = -2.8;
static const double ROOM_MAX_X = 2.8;
static const double ROOM_MIN_Y = 0.0;
static const double ROOM_MAX_Y = 4.0;
static const double ROOM_MIN_Z = -2.8;
static const double ROOM_MAX_Z = 2.8;

typedef struct {
    double x, y, z;
} Vec3;

typedef struct {
    double s0, s1, s2, s3;
} Spec4;

typedef struct {
    double cx[N_SPHERES];
    double cy[N_SPHERES];
    double cz[N_SPHERES];
    double rad[N_SPHERES];
    int mat_id[N_SPHERES];
    /* Material arrays (16 materials): 4-band albedo, 4-band emission, gloss_w, gloss_exp */
    double alb0[N_MATS], alb1[N_MATS], alb2[N_MATS], alb3[N_MATS];
    double em0[N_MATS], em1[N_MATS], em2[N_MATS], em3[N_MATS];
    double gloss_w[N_MATS];
    double gloss_exp[N_MATS];
} Scene;

typedef struct {
    int hit;
    double t;
    Vec3 p;
    Vec3 n;
    int mat_id;
    int is_light;
} Hit;

typedef struct {
    double lv[MAX_LIGHT_V * V_STRIDE];
    int lvi[MAX_LIGHT_V * VI_STRIDE];
    double cv[MAX_CAM_V * V_STRIDE];
    int cvi[MAX_CAM_V * VI_STRIDE];
    int fb[N_PIX];
    int64_t stats[8];
    double total_spec;
    uint64_t fb_hash;
    uint64_t spec_hash;
} State;

static inline double fmin2(double a, double b) { return a < b ? a : b; }
static inline double fmax2(double a, double b) { return a > b ? a : b; }
static inline double fclamp(double v, double lo, double hi) {
    return v < lo ? lo : (v > hi ? hi : v);
}
static inline double fabs_d(double x) { return x < 0.0 ? -x : x; }
static inline int64_t ri64(double v) { return (int64_t)(v >= 0.0 ? v + 0.5 : v - 0.5); }
static inline int ci(int v, int lo, int hi) { return v < lo ? lo : (v > hi ? hi : v); }

static inline Vec3 v3(double x, double y, double z) {
    Vec3 r = {x, y, z};
    return r;
}
static inline Vec3 vadd(Vec3 a, Vec3 b) { return v3(a.x + b.x, a.y + b.y, a.z + b.z); }
static inline Vec3 vsub(Vec3 a, Vec3 b) { return v3(a.x - b.x, a.y - b.y, a.z - b.z); }
static inline Vec3 vscale(Vec3 a, double s) { return v3(a.x * s, a.y * s, a.z * s); }
static inline double vdot(Vec3 a, Vec3 b) { return a.x * b.x + a.y * b.y + a.z * b.z; }
static inline Vec3 vcross(Vec3 a, Vec3 b) {
    return v3(a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x);
}
static inline Vec3 vnorm(Vec3 v) {
    double l2 = vdot(v, v);
    if (l2 <= 1.0e-24) return v3(0.0, 1.0, 0.0);
    double inv = 1.0 / sqrt(l2);
    return v3(v.x * inv, v.y * inv, v.z * inv);
}

static inline Spec4 sp4(double s0, double s1, double s2, double s3) {
    Spec4 r = {s0, s1, s2, s3};
    return r;
}
static inline Spec4 sp_add(Spec4 a, Spec4 b) {
    return sp4(a.s0 + b.s0, a.s1 + b.s1, a.s2 + b.s2, a.s3 + b.s3);
}
static inline Spec4 sp_mul(Spec4 a, Spec4 b) {
    return sp4(a.s0 * b.s0, a.s1 * b.s1, a.s2 * b.s2, a.s3 * b.s3);
}
static inline Spec4 sp_scale(Spec4 a, double s) {
    return sp4(a.s0 * s, a.s1 * s, a.s2 * s, a.s3 * s);
}
static inline double sp_max(Spec4 a) {
    return fmax2(fmax2(a.s0, a.s1), fmax2(a.s2, a.s3));
}
static inline double sp_sum(Spec4 a) { return a.s0 + a.s1 + a.s2 + a.s3; }

/* Deterministic pure-arithmetic transcendentals (bit-exact with Zed) */
static double fsin(double x) {
    double r0 = x - (double)ri64(x / TWO_PI_D) * TWO_PI_D;
    double r = r0 > HALF_PI_D ? (PI_D - r0) : (r0 < -HALF_PI_D ? (-PI_D - r0) : r0);
    double r2 = r * r;
    return r * (1.0 - r2 / 6.0 * (1.0 - r2 / 20.0 * (1.0 - r2 / 42.0 * (1.0 - r2 / 72.0 * (1.0 - r2 / 110.0)))));
}

static double fcos(double x) { return fsin(x + HALF_PI_D); }

static double fast_exp(double x) {
    if (x < -300.0) return 0.0;
    if (x > 300.0) return 1.0e130;
    int64_t k = ri64(x * INV_LN2_D);
    double r = x - (double)k * LN2_D;
    double p1 = 1.0 / 362880.0 + r * (1.0 / 3628800.0 + r * (1.0 / 39916800.0 + r * (1.0 / 479001600.0)));
    double p2 = 1.0 / 120.0 + r * (1.0 / 720.0 + r * (1.0 / 5040.0 + r * (1.0 / 40320.0 + r * p1)));
    double p = 1.0 + r * (1.0 + r * (0.5 + r * (1.0 / 6.0 + r * (1.0 / 24.0 + r * p2))));
    int64_t ak = k < 0 ? -k : k;
    double pw = 1.0;
    double base = 2.0;
    while (ak > 0) {
        if ((ak & 1) != 0) pw = pw * base;
        base = base * base;
        ak = ak >> 1;
    }
    return k >= 0 ? (p * pw) : (p / pw);
}

static double fast_log(double x) {
    if (x <= 1.0e-30) return -69.07755278982137;
    double m = x;
    int64_t e = 0;
    while (m >= 1.4142135623730951) {
        m = m * 0.5;
        e = e + 1;
    }
    while (m < 0.7071067811865475) {
        m = m * 2.0;
        e = e - 1;
    }
    double t = (m - 1.0) / (m + 1.0);
    double t2 = t * t;
    double s = 1.0 + t2 * (1.0 / 3.0 + t2 * (1.0 / 5.0 + t2 * (1.0 / 7.0 + t2 * (1.0 / 9.0 + t2 * (1.0 / 11.0 + t2 * (1.0 / 13.0))))));
    return (double)e * LN2_D + 2.0 * t * s;
}

static double fast_pow_pos(double b, double e) {
    if (b <= 1.0e-12) return 0.0;
    return fast_exp(e * fast_log(b));
}

static inline int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static inline double lcg_u01(int64_t s) {
    return (double)(s & 2147483647LL) / 2147483648.0;
}

static uint64_t fnv64_step(uint64_t h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h ^= (uv >> (k * 8)) & 0xffULL;
        h *= 1099511628211ULL;
    }
    return h;
}

static void build_scene(Scene *sc) {
    /* Materials 0..5: Studio walls (0=left red, 1=right green, 2=back neutral, 3=floor, 4=ceiling, 5=front) */
    /* 0: Warm Crimson Left Wall */
    sc->alb0[0] = 0.14; sc->alb1[0] = 0.16; sc->alb2[0] = 0.62; sc->alb3[0] = 0.78;
    sc->gloss_w[0] = 0.0; sc->gloss_exp[0] = 1.0;
    /* 1: Emerald Green Right Wall */
    sc->alb0[1] = 0.22; sc->alb1[1] = 0.72; sc->alb2[1] = 0.34; sc->alb3[1] = 0.12;
    sc->gloss_w[1] = 0.0; sc->gloss_exp[1] = 1.0;
    /* 2: Back Warm Gray Wall */
    sc->alb0[2] = 0.64; sc->alb1[2] = 0.66; sc->alb2[2] = 0.68; sc->alb3[2] = 0.66;
    sc->gloss_w[2] = 0.0; sc->gloss_exp[2] = 1.0;
    /* 3: Matte Floor */
    sc->alb0[3] = 0.56; sc->alb1[3] = 0.58; sc->alb2[3] = 0.60; sc->alb3[3] = 0.58;
    sc->gloss_w[3] = 0.12; sc->gloss_exp[3] = 16.0;
    /* 4: Ceiling */
    sc->alb0[4] = 0.68; sc->alb1[4] = 0.70; sc->alb2[4] = 0.70; sc->alb3[4] = 0.68;
    sc->gloss_w[4] = 0.0; sc->gloss_exp[4] = 1.0;
    /* 5: Front Wall */
    sc->alb0[5] = 0.48; sc->alb1[5] = 0.50; sc->alb2[5] = 0.52; sc->alb3[5] = 0.50;
    sc->gloss_w[5] = 0.0; sc->gloss_exp[5] = 1.0;

    /* 6: Overhead Warm Blackbody Area-Light Sphere */
    sc->alb0[6] = 0.90; sc->alb1[6] = 0.90; sc->alb2[6] = 0.90; sc->alb3[6] = 0.90;
    sc->em0[6] = 14.0; sc->em1[6] = 18.5; sc->em2[6] = 22.0; sc->em3[6] = 19.5;
    sc->gloss_w[6] = 0.0; sc->gloss_exp[6] = 1.0;

    /* 7: Brushed Gold */
    sc->alb0[7] = 0.20; sc->alb1[7] = 0.64; sc->alb2[7] = 0.88; sc->alb3[7] = 0.92;
    sc->gloss_w[7] = 0.72; sc->gloss_exp[7] = 36.0;
    /* 8: Glossy Cobalt */
    sc->alb0[8] = 0.86; sc->alb1[8] = 0.54; sc->alb2[8] = 0.18; sc->alb3[8] = 0.12;
    sc->gloss_w[8] = 0.65; sc->gloss_exp[8] = 48.0;
    /* 9: Satin Copper */
    sc->alb0[9] = 0.18; sc->alb1[9] = 0.42; sc->alb2[9] = 0.78; sc->alb3[9] = 0.86;
    sc->gloss_w[9] = 0.58; sc->gloss_exp[9] = 24.0;
    /* 10: Jade Ceramic */
    sc->alb0[10] = 0.34; sc->alb1[10] = 0.78; sc->alb2[10] = 0.48; sc->alb3[10] = 0.22;
    sc->gloss_w[10] = 0.45; sc->gloss_exp[10] = 28.0;
    /* 11: Matte Ivory */
    sc->alb0[11] = 0.76; sc->alb1[11] = 0.78; sc->alb2[11] = 0.80; sc->alb3[11] = 0.78;
    sc->gloss_w[11] = 0.15; sc->gloss_exp[11] = 12.0;
    /* 12: Violet Chrome */
    sc->alb0[12] = 0.78; sc->alb1[12] = 0.30; sc->alb2[12] = 0.52; sc->alb3[12] = 0.72;
    sc->gloss_w[12] = 0.70; sc->gloss_exp[12] = 40.0;
    /* 13: Teal Enamel */
    sc->alb0[13] = 0.68; sc->alb1[13] = 0.76; sc->alb2[13] = 0.32; sc->alb3[13] = 0.16;
    sc->gloss_w[13] = 0.50; sc->gloss_exp[13] = 32.0;
    /* 14: Amber Glass-like Glossy */
    sc->alb0[14] = 0.16; sc->alb1[14] = 0.56; sc->alb2[14] = 0.86; sc->alb3[14] = 0.74;
    sc->gloss_w[14] = 0.62; sc->gloss_exp[14] = 44.0;
    /* 15: Dark Slate */
    sc->alb0[15] = 0.24; sc->alb1[15] = 0.26; sc->alb2[15] = 0.28; sc->alb3[15] = 0.26;
    sc->gloss_w[15] = 0.35; sc->gloss_exp[15] = 20.0;

    /* 10 Spheres: sphere 0 is the overhead area light */
    sc->cx[0] = 0.0;  sc->cy[0] = 3.55; sc->cz[0] = -0.15; sc->rad[0] = 0.38; sc->mat_id[0] = 6;
    sc->cx[1] = -0.95; sc->cy[1] = 0.72; sc->cz[1] = -0.55; sc->rad[1] = 0.72; sc->mat_id[1] = 7;
    sc->cx[2] = 0.92;  sc->cy[2] = 0.62; sc->cz[2] = -0.25; sc->rad[2] = 0.62; sc->mat_id[2] = 8;
    sc->cx[3] = 0.05;  sc->cy[3] = 0.45; sc->cz[3] = 0.65;  sc->rad[3] = 0.45; sc->mat_id[3] = 9;
    sc->cx[4] = -0.18; sc->cy[4] = 1.45; sc->cz[4] = -1.25; sc->rad[4] = 0.52; sc->mat_id[4] = 10;
    sc->cx[5] = -1.55; sc->cy[5] = 0.42; sc->cz[5] = 0.85;  sc->rad[5] = 0.42; sc->mat_id[5] = 11;
    sc->cx[6] = 1.55;  sc->cy[6] = 0.48; sc->cz[6] = 0.72;  sc->rad[6] = 0.48; sc->mat_id[6] = 12;
    sc->cx[7] = 1.35;  sc->cy[7] = 1.65; sc->cz[7] = -1.10; sc->rad[7] = 0.44; sc->mat_id[7] = 13;
    sc->cx[8] = -1.45; sc->cy[8] = 1.72; sc->cz[8] = -0.95; sc->rad[8] = 0.40; sc->mat_id[8] = 14;
    sc->cx[9] = 0.15;  sc->cy[9] = 2.15; sc->cz[9] = 0.35;  sc->rad[9] = 0.34; sc->mat_id[9] = 15;
}

static inline Spec4 mat_albedo(const Scene *sc, int m) {
    return sp4(sc->alb0[m], sc->alb1[m], sc->alb2[m], sc->alb3[m]);
}

static inline Spec4 mat_emission(const Scene *sc, int m) {
    return sp4(sc->em0[m], sc->em1[m], sc->em2[m], sc->em3[m]);
}

static void make_onb(Vec3 n, Vec3 *t, Vec3 *b) {
    Vec3 up = fabs_d(n.y) < 0.9 ? v3(0.0, 1.0, 0.0) : v3(1.0, 0.0, 0.0);
    *t = vnorm(vcross(up, n));
    *b = vcross(n, *t);
}

static Hit intersect_scene(const Scene *sc, Vec3 ro, Vec3 rd, double t_max) {
    Hit best;
    best.hit = 0;
    best.t = t_max;
    best.p = v3(0.0, 0.0, 0.0);
    best.n = v3(0.0, 1.0, 0.0);
    best.mat_id = 0;
    best.is_light = 0;

    /* 6 studio walls */
    if (fabs_d(rd.x) > 1.0e-12) {
        double t0 = (ROOM_MIN_X - ro.x) / rd.x;
        if (t0 > EPS_D && t0 < best.t) {
            best.hit = 1; best.t = t0; best.n = v3(1.0, 0.0, 0.0); best.mat_id = 0; best.is_light = 0;
        }
        double t1 = (ROOM_MAX_X - ro.x) / rd.x;
        if (t1 > EPS_D && t1 < best.t) {
            best.hit = 1; best.t = t1; best.n = v3(-1.0, 0.0, 0.0); best.mat_id = 1; best.is_light = 0;
        }
    }
    if (fabs_d(rd.y) > 1.0e-12) {
        double t0 = (ROOM_MIN_Y - ro.y) / rd.y;
        if (t0 > EPS_D && t0 < best.t) {
            best.hit = 1; best.t = t0; best.n = v3(0.0, 1.0, 0.0); best.mat_id = 3; best.is_light = 0;
        }
        double t1 = (ROOM_MAX_Y - ro.y) / rd.y;
        if (t1 > EPS_D && t1 < best.t) {
            best.hit = 1; best.t = t1; best.n = v3(0.0, -1.0, 0.0); best.mat_id = 4; best.is_light = 0;
        }
    }
    if (fabs_d(rd.z) > 1.0e-12) {
        double t0 = (ROOM_MIN_Z - ro.z) / rd.z;
        if (t0 > EPS_D && t0 < best.t) {
            best.hit = 1; best.t = t0; best.n = v3(0.0, 0.0, 1.0); best.mat_id = 2; best.is_light = 0;
        }
        double t1 = (ROOM_MAX_Z - ro.z) / rd.z;
        if (t1 > EPS_D && t1 < best.t) {
            best.hit = 1; best.t = t1; best.n = v3(0.0, 0.0, -1.0); best.mat_id = 5; best.is_light = 0;
        }
    }

    /* 10 spheres */
    for (int i = 0; i < N_SPHERES; i++) {
        Vec3 oc = v3(ro.x - sc->cx[i], ro.y - sc->cy[i], ro.z - sc->cz[i]);
        double b = vdot(oc, rd);
        double c = vdot(oc, oc) - sc->rad[i] * sc->rad[i];
        double disc = b * b - c;
        if (disc > 0.0) {
            double sd = sqrt(disc);
            double t = -b - sd;
            if (t <= EPS_D) t = -b + sd;
            if (t > EPS_D && t < best.t) {
                best.hit = 1;
                best.t = t;
                Vec3 hp = vadd(ro, vscale(rd, t));
                best.n = vnorm(v3(hp.x - sc->cx[i], hp.y - sc->cy[i], hp.z - sc->cz[i]));
                best.mat_id = sc->mat_id[i];
                best.is_light = (i == LIGHT_SPHERE) ? 1 : 0;
            }
        }
    }
    if (best.hit) {
        best.p = vadd(ro, vscale(rd, best.t));
        if (vdot(best.n, rd) > 0.0) {
            best.n = vscale(best.n, -1.0);
        }
    }
    return best;
}

/* Compute ray interval [t_enter, t_exit] overlapping the participating medium box */
static int medium_interval(Vec3 ro, Vec3 rd, double t_limit, double *t_ent, double *t_ex) {
    double tmin = 0.0;
    double tmax = t_limit;

    if (fabs_d(rd.x) < 1.0e-12) {
        if (ro.x < MED_MIN_X || ro.x > MED_MAX_X) return 0;
    } else {
        double inv = 1.0 / rd.x;
        double a = (MED_MIN_X - ro.x) * inv;
        double b = (MED_MAX_X - ro.x) * inv;
        tmin = fmax2(tmin, fmin2(a, b));
        tmax = fmin2(tmax, fmax2(a, b));
    }
    if (fabs_d(rd.y) < 1.0e-12) {
        if (ro.y < MED_MIN_Y || ro.y > MED_MAX_Y) return 0;
    } else {
        double inv = 1.0 / rd.y;
        double a = (MED_MIN_Y - ro.y) * inv;
        double b = (MED_MAX_Y - ro.y) * inv;
        tmin = fmax2(tmin, fmin2(a, b));
        tmax = fmin2(tmax, fmax2(a, b));
    }
    if (fabs_d(rd.z) < 1.0e-12) {
        if (ro.z < MED_MIN_Z || ro.z > MED_MAX_Z) return 0;
    } else {
        double inv = 1.0 / rd.z;
        double a = (MED_MIN_Z - ro.z) * inv;
        double b = (MED_MAX_Z - ro.z) * inv;
        tmin = fmax2(tmin, fmin2(a, b));
        tmax = fmin2(tmax, fmax2(a, b));
    }
    if (tmax <= tmin + 1.0e-6) return 0;
    *t_ent = tmin;
    *t_ex = tmax;
    return 1;
}

static Spec4 medium_tr(double dist) {
    return sp4(
        fast_exp(-SIGMA_T0 * dist),
        fast_exp(-SIGMA_T1 * dist),
        fast_exp(-SIGMA_T2 * dist),
        fast_exp(-SIGMA_T3 * dist)
    );
}

static Spec4 segment_tr(Vec3 a, Vec3 b) {
    Vec3 d = vsub(b, a);
    double len = sqrt(vdot(d, d));
    if (len <= 1.0e-9) return sp4(1.0, 1.0, 1.0, 1.0);
    Vec3 dir = vscale(d, 1.0 / len);
    double te = 0.0, tx = 0.0;
    if (!medium_interval(a, dir, len, &te, &tx)) {
        return sp4(1.0, 1.0, 1.0, 1.0);
    }
    return medium_tr(tx - te);
}

static int segment_occluded(const Scene *sc, Vec3 a, Vec3 b, double dist, int skip_light) {
    if (dist <= 2.0 * EPS_D) return 0;
    Vec3 rd = vscale(vsub(b, a), 1.0 / dist);
    double tmax = dist - 2.0 * EPS_D;
    for (int i = 0; i < N_SPHERES; i++) {
        if (skip_light && i == LIGHT_SPHERE) continue;
        Vec3 oc = v3(a.x - sc->cx[i], a.y - sc->cy[i], a.z - sc->cz[i]);
        double bb = vdot(oc, rd);
        double cc = vdot(oc, oc) - sc->rad[i] * sc->rad[i];
        double disc = bb * bb - cc;
        if (disc > 0.0) {
            double sd = sqrt(disc);
            double t = -bb - sd;
            if (t <= EPS_D) t = -bb + sd;
            if (t > EPS_D && t < tmax) return 1;
        }
    }
    return 0;
}

/* Henyey-Greenstein phase function p_HG(cos_theta; g) */
static double hg_phase(double cos_t) {
    double g2 = HG_G * HG_G;
    double denom = 1.0 + g2 - 2.0 * HG_G * cos_t;
    if (denom < 1.0e-9) denom = 1.0e-9;
    return INV_FOUR_PI_D * (1.0 - g2) / (denom * sqrt(denom));
}

static Vec3 sample_hg(Vec3 wi, double u1, double u2, double *out_pdf) {
    double g2 = HG_G * HG_G;
    double sq = (1.0 - g2) / (1.0 - HG_G + 2.0 * HG_G * u1);
    double cos_t = fclamp((1.0 + g2 - sq * sq) / (2.0 * HG_G), -1.0, 1.0);
    double sin_t = sqrt(fmax2(0.0, 1.0 - cos_t * cos_t));
    double phi = TWO_PI_D * u2;
    Vec3 t, b;
    make_onb(wi, &t, &b);
    Vec3 dir = vnorm(vadd(vadd(vscale(t, sin_t * fcos(phi)), vscale(b, sin_t * fsin(phi))), vscale(wi, cos_t)));
    *out_pdf = hg_phase(cos_t);
    return dir;
}

/* Diffuse + Blinn-Phong glossy mixture BSDF evaluation & PDF */
static Spec4 eval_bsdf(const Scene *sc, int mat_id, Vec3 n, Vec3 wi, Vec3 wo, double *out_pdf) {
    double cos_o = vdot(n, wo);
    double cos_i = vdot(n, wi);
    if (cos_o <= 1.0e-7 || cos_i <= 1.0e-7) {
        *out_pdf = 0.0;
        return sp4(0.0, 0.0, 0.0, 0.0);
    }
    double gw = sc->gloss_w[mat_id];
    double ge = sc->gloss_exp[mat_id];
    double dw = 1.0 - gw;
    Spec4 alb = mat_albedo(sc, mat_id);

    double diff_pdf = cos_o * INV_PI_D;
    Vec3 refl = vsub(vscale(n, 2.0 * cos_i), wi);
    double r_dot_o = fmax2(0.0, vdot(refl, wo));
    double gloss_f = gw > 0.0 ? ((ge + 2.0) * (0.5 * INV_PI_D) * fast_pow_pos(r_dot_o, ge)) : 0.0;
    double gloss_pdf = gw > 0.0 ? ((ge + 1.0) * (0.5 * INV_PI_D) * fast_pow_pos(r_dot_o, ge)) : 0.0;

    *out_pdf = dw * diff_pdf + gw * gloss_pdf;
    double scale = dw * INV_PI_D + gw * gloss_f;
    return sp_scale(alb, scale);
}

static Vec3 sample_bsdf(const Scene *sc, int mat_id, Vec3 n, Vec3 wi, double u0, double u1, double u2,
                        Spec4 *out_f, double *out_pdf) {
    double gw = sc->gloss_w[mat_id];
    double ge = sc->gloss_exp[mat_id];
    Vec3 wo;
    if (u0 < gw && gw > 0.0) {
        double cos_i = fmax2(0.0, vdot(n, wi));
        Vec3 refl = vnorm(vsub(vscale(n, 2.0 * cos_i), wi));
        double cos_a = fast_pow_pos(fmax2(1.0e-9, u1), 1.0 / (ge + 1.0));
        double sin_a = sqrt(fmax2(0.0, 1.0 - cos_a * cos_a));
        double phi = TWO_PI_D * u2;
        Vec3 t, b;
        make_onb(refl, &t, &b);
        wo = vnorm(vadd(vadd(vscale(t, sin_a * fcos(phi)), vscale(b, sin_a * fsin(phi))), vscale(refl, cos_a)));
    } else {
        double r = sqrt(fmax2(0.0, u1));
        double phi = TWO_PI_D * u2;
        double x = r * fcos(phi);
        double y = r * fsin(phi);
        double z = sqrt(fmax2(0.0, 1.0 - u1));
        Vec3 t, b;
        make_onb(n, &t, &b);
        wo = vnorm(vadd(vadd(vscale(t, x), vscale(b, y)), vscale(n, z)));
    }
    *out_f = eval_bsdf(sc, mat_id, n, wi, wo, out_pdf);
    return wo;
}

/* Vertex array helpers (16 doubles + 2 ints per vertex) */
static void store_vert(double *va, int *via, int idx, Vec3 p, Vec3 n, Vec3 wi,
                       Spec4 beta, double pdf_fwd, double pdf_rev, int vtype, int mat_id) {
    int o = idx * V_STRIDE;
    va[o + 0] = p.x; va[o + 1] = p.y; va[o + 2] = p.z;
    va[o + 3] = n.x; va[o + 4] = n.y; va[o + 5] = n.z;
    va[o + 6] = wi.x; va[o + 7] = wi.y; va[o + 8] = wi.z;
    va[o + 9] = beta.s0; va[o + 10] = beta.s1; va[o + 11] = beta.s2; va[o + 12] = beta.s3;
    va[o + 13] = pdf_fwd;
    va[o + 14] = pdf_rev;
    va[o + 15] = 0.0;
    int io = idx * VI_STRIDE;
    via[io + 0] = vtype;
    via[io + 1] = mat_id;
}

static inline Vec3 v_pos(const double *va, int idx) {
    int o = idx * V_STRIDE;
    return v3(va[o + 0], va[o + 1], va[o + 2]);
}
static inline Vec3 v_nrm(const double *va, int idx) {
    int o = idx * V_STRIDE;
    return v3(va[o + 3], va[o + 4], va[o + 5]);
}
static inline Vec3 v_wi(const double *va, int idx) {
    int o = idx * V_STRIDE;
    return v3(va[o + 6], va[o + 7], va[o + 8]);
}
static inline Spec4 v_beta(const double *va, int idx) {
    int o = idx * V_STRIDE;
    return sp4(va[o + 9], va[o + 10], va[o + 11], va[o + 12]);
}
static inline double v_pf(const double *va, int idx) { return va[idx * V_STRIDE + 13]; }
static inline double v_pr(const double *va, int idx) { return va[idx * V_STRIDE + 14]; }
static inline int v_type(const int *via, int idx) { return via[idx * VI_STRIDE + 0]; }
static inline int v_mat(const int *via, int idx) { return via[idx * VI_STRIDE + 1]; }

/* Convert solid-angle PDF at vertex `from` to area-measure PDF at `to` */
static double pdf_sa_to_area(double pdf_sa, Vec3 from_p, Vec3 to_p, Vec3 to_n, int to_type) {
    Vec3 d = vsub(to_p, from_p);
    double d2 = vdot(d, d);
    if (d2 <= 1.0e-12) return 0.0;
    double pdf_a = pdf_sa / d2;
    if (to_type != VT_MED) {
        double cos_t = fabs_d(vdot(to_n, vscale(d, 1.0 / sqrt(d2))));
        pdf_a = pdf_a * cos_t;
    }
    return pdf_a;
}

/* Trace a subpath (light or camera) through surfaces and participating medium */
static int trace_subpath(const Scene *sc, double *va, int *via, int max_v,
                         Vec3 ro, Vec3 rd, Spec4 beta, double pdf_dir,
                         int64_t *rng, State *st) {
    int nv = 1;
    double pdf_fwd_sa = pdf_dir;
    for (int bounce = 1; bounce < max_v; bounce++) {
        Hit h = intersect_scene(sc, ro, rd, INF_D);
        if (!h.hit) break;

        /* Check participating medium interaction along [0, h.t] */
        double te = 0.0, tx = 0.0;
        int in_med = medium_interval(ro, rd, h.t, &te, &tx);
        int scattered_med = 0;
        double seg_len = in_med ? (tx - te) : 0.0;

        if (in_med && seg_len > 1.0e-5) {
            *rng = lcg_next(*rng);
            double u_t = fmax2(1.0e-7, 1.0 - lcg_u01(*rng));
            double t_sample = -fast_log(u_t) / SIGMA_T_MEAN;
            if (t_sample < seg_len) {
                /* Volumetric scatter event inside medium */
                double t_med = te + t_sample;
                Vec3 mp = vadd(ro, vscale(rd, t_med));
                Spec4 tr = medium_tr(t_sample);
                double pdf_dist = SIGMA_T_MEAN * fast_exp(-SIGMA_T_MEAN * t_sample);
                Spec4 sig_s = sp4(SIGMA_S0, SIGMA_S1, SIGMA_S2, SIGMA_S3);
                beta = sp_scale(sp_mul(beta, sp_mul(tr, sig_s)), 1.0 / fmax2(1.0e-9, pdf_dist));

                double pf_area = pdf_sa_to_area(pdf_fwd_sa, v_pos(va, nv - 1), mp, v3(0.0, 1.0, 0.0), VT_MED);
                store_vert(va, via, nv, mp, v3(0.0, 1.0, 0.0), vscale(rd, -1.0), beta, pf_area, 0.0, VT_MED, -1);
                st->stats[2] += 1; /* vol_scatters */

                /* Sample outgoing direction via Henyey-Greenstein */
                *rng = lcg_next(*rng);
                double u1 = lcg_u01(*rng);
                *rng = lcg_next(*rng);
                double u2 = lcg_u01(*rng);
                double hg_pdf = 0.0;
                Vec3 next_d = sample_hg(rd, u1, u2, &hg_pdf);

                /* Update reverse PDF of previous vertex */
                if (nv >= 1) {
                    double prev_pr = pdf_sa_to_area(hg_pdf, mp, v_pos(va, nv - 1), v_nrm(va, nv - 1), v_type(via, nv - 1));
                    va[(nv - 1) * V_STRIDE + 14] = prev_pr;
                }
                pdf_fwd_sa = hg_pdf;
                ro = mp;
                rd = next_d;
                nv += 1;
                scattered_med = 1;
            } else {
                /* Transmitted cleanly through medium segment to surface */
                Spec4 tr = medium_tr(seg_len);
                double p_surv = fast_exp(-SIGMA_T_MEAN * seg_len);
                beta = sp_scale(sp_mul(beta, tr), 1.0 / fmax2(1.0e-9, p_surv));
            }
        }

        if (!scattered_med) {
            /* Surface interaction */
            double pf_area = pdf_sa_to_area(pdf_fwd_sa, v_pos(va, nv - 1), h.p, h.n, VT_SURF);
            int vt = h.is_light ? VT_LIGHT : VT_SURF;
            store_vert(va, via, nv, h.p, h.n, vscale(rd, -1.0), beta, pf_area, 0.0, vt, h.mat_id);
            st->stats[3] += 1; /* surf_hits */
            nv += 1;
            if (h.is_light || bounce + 1 >= max_v) break;

            *rng = lcg_next(*rng);
            double u0 = lcg_u01(*rng);
            *rng = lcg_next(*rng);
            double u1 = lcg_u01(*rng);
            *rng = lcg_next(*rng);
            double u2 = lcg_u01(*rng);

            Vec3 wi = vscale(rd, -1.0);
            Spec4 f;
            double bpdf = 0.0;
            Vec3 wo = sample_bsdf(sc, h.mat_id, h.n, wi, u0, u1, u2, &f, &bpdf);
            double cos_o = vdot(h.n, wo);
            if (bpdf <= 1.0e-9 || cos_o <= 1.0e-7) break;

            beta = sp_scale(sp_mul(beta, f), cos_o / bpdf);
            if (sp_max(beta) <= 1.0e-7) break;

            /* Reverse PDF at previous vertex (using sampled wo -> wi) */
            double rev_sa = 0.0;
            (void)eval_bsdf(sc, h.mat_id, h.n, wo, wi, &rev_sa);
            va[(nv - 2) * V_STRIDE + 14] = pdf_sa_to_area(rev_sa, h.p, v_pos(va, nv - 2), v_nrm(va, nv - 2), v_type(via, nv - 2));

            pdf_fwd_sa = bpdf;
            ro = vadd(h.p, vscale(h.n, EPS_D));
            rd = wo;
        }
    }
    return nv;
}

/* Balance-heuristic MIS weight for strategy (s, t) */
static double mis_weight(const Scene *sc, const State *st, int s, int t) {
    if (s + t == 2) return 1.0;

    /* Compute boundary reverse PDFs induced by connecting lv[s-1] <-> cv[t-1] */
    double qs_rev = 0.0;
    double qt_rev = 0.0;
    double qsm1_rev = 0.0;
    double qtm1_rev = 0.0;

    double light_area_pdf = 1.0 / (4.0 * PI_D * sc->rad[LIGHT_SPHERE] * sc->rad[LIGHT_SPHERE]);

    if (s == 0) {
        /* Camera vertex cv[t-1] hit light directly */
        Vec3 lp = v_pos(st->cv, t - 1);
        Vec3 ln = v_nrm(st->cv, t - 1);
        Vec3 prev_p = v_pos(st->cv, t - 2);
        Vec3 prev_n = v_nrm(st->cv, t - 2);
        int prev_t = v_type(st->cvi, t - 2);
        Vec3 d_to_prev = vnorm(vsub(prev_p, lp));
        double cos_l = fmax2(0.0, vdot(ln, d_to_prev));
        qt_rev = light_area_pdf;
        qtm1_rev = pdf_sa_to_area(cos_l * INV_PI_D, lp, prev_p, prev_n, prev_t);
    } else {
        Vec3 lp = v_pos(st->lv, s - 1);
        Vec3 ln = v_nrm(st->lv, s - 1);
        int lt = v_type(st->lvi, s - 1);
        Vec3 cp = v_pos(st->cv, t - 1);
        Vec3 cn = v_nrm(st->cv, t - 1);
        int ct = v_type(st->cvi, t - 1);

        Vec3 l2c = vnorm(vsub(cp, lp));
        Vec3 c2l = vscale(l2c, -1.0);

        /* Reverse PDF at cv[t-1] from lv[s-1] */
        double pdf_l2c_sa = 0.0;
        if (lt == VT_LIGHT) {
            pdf_l2c_sa = fmax2(0.0, vdot(ln, l2c)) * INV_PI_D;
        } else if (lt == VT_MED) {
            pdf_l2c_sa = hg_phase(vdot(vscale(v_wi(st->lv, s - 1), -1.0), l2c));
        } else {
            (void)eval_bsdf(sc, v_mat(st->lvi, s - 1), ln, v_wi(st->lv, s - 1), l2c, &pdf_l2c_sa);
        }
        qt_rev = pdf_sa_to_area(pdf_l2c_sa, lp, cp, cn, ct);

        /* Reverse PDF at lv[s-1] from cv[t-1] */
        double pdf_c2l_sa = 0.0;
        if (ct == VT_MED) {
            pdf_c2l_sa = hg_phase(vdot(vscale(v_wi(st->cv, t - 1), -1.0), c2l));
        } else {
            (void)eval_bsdf(sc, v_mat(st->cvi, t - 1), cn, v_wi(st->cv, t - 1), c2l, &pdf_c2l_sa);
        }
        qs_rev = pdf_sa_to_area(pdf_c2l_sa, cp, lp, ln, lt);

        /* Reverse PDF at cv[t-2] induced by connection direction c2l */
        if (t >= 3) {
            Vec3 cprev_p = v_pos(st->cv, t - 2);
            Vec3 cprev_n = v_nrm(st->cv, t - 2);
            int cprev_t = v_type(st->cvi, t - 2);
            Vec3 dir_prev = vnorm(vsub(cprev_p, cp));
            double p_sa = 0.0;
            if (ct == VT_MED) {
                p_sa = hg_phase(vdot(l2c, dir_prev));
            } else {
                (void)eval_bsdf(sc, v_mat(st->cvi, t - 1), cn, c2l, dir_prev, &p_sa);
            }
            qtm1_rev = pdf_sa_to_area(p_sa, cp, cprev_p, cprev_n, cprev_t);
        }

        /* Reverse PDF at lv[s-2] induced by connection direction l2c */
        if (s >= 2) {
            Vec3 lprev_p = v_pos(st->lv, s - 2);
            Vec3 lprev_n = v_nrm(st->lv, s - 2);
            int lprev_t = v_type(st->lvi, s - 2);
            Vec3 dir_prev = vnorm(vsub(lprev_p, lp));
            double p_sa = 0.0;
            if (lt == VT_MED) {
                p_sa = hg_phase(vdot(c2l, dir_prev));
            } else {
                (void)eval_bsdf(sc, v_mat(st->lvi, s - 1), ln, l2c, dir_prev, &p_sa);
            }
            qsm1_rev = pdf_sa_to_area(p_sa, lp, lprev_p, lprev_n, lprev_t);
        }
    }

    double sum_ri = 0.0;

    /* Walk backward along camera subpath */
    double ri = 1.0;
    for (int i = t - 1; i >= 1; i--) {
        double pr = (i == t - 1) ? qt_rev : ((i == t - 2) ? qtm1_rev : v_pr(st->cv, i));
        double pf = v_pf(st->cv, i);
        double num = pr > 1.0e-12 ? pr : 1.0e-12;
        double den = pf > 1.0e-12 ? pf : 1.0e-12;
        ri = ri * (num / den);
        if (i >= 1) {
            sum_ri = sum_ri + ri;
        }
    }

    /* Walk backward along light subpath */
    ri = 1.0;
    for (int i = s - 1; i >= 0; i--) {
        double pr = (i == s - 1) ? qs_rev : ((i == s - 2) ? qsm1_rev : v_pr(st->lv, i));
        double pf = v_pf(st->lv, i);
        double num = pr > 1.0e-12 ? pr : 1.0e-12;
        double den = pf > 1.0e-12 ? pf : 1.0e-12;
        ri = ri * (num / den);
        sum_ri = sum_ri + ri;
    }

    return 1.0 / (1.0 + sum_ri);
}

/* Connect light vertex lv[s-1] and camera vertex cv[t-1] */
static Spec4 connect_bdpt(const Scene *sc, State *st, int s, int t) {
    st->stats[4] += 1; /* bdpt_conns */
    if (s == 0) {
        if (v_type(st->cvi, t - 1) != VT_LIGHT) return sp4(0.0, 0.0, 0.0, 0.0);
        Spec4 le = mat_emission(sc, v_mat(st->cvi, t - 1));
        double w = mis_weight(sc, st, 0, t);
        st->stats[7] += 1;
        return sp_scale(sp_mul(v_beta(st->cv, t - 1), le), w);
    }

    Vec3 lp = v_pos(st->lv, s - 1);
    Vec3 ln = v_nrm(st->lv, s - 1);
    int lt = v_type(st->lvi, s - 1);
    Vec3 cp = v_pos(st->cv, t - 1);
    Vec3 cn = v_nrm(st->cv, t - 1);
    int ct = v_type(st->cvi, t - 1);

    if (ct == VT_LIGHT) return sp4(0.0, 0.0, 0.0, 0.0);

    Vec3 diff = vsub(lp, cp);
    double d2 = vdot(diff, diff);
    if (d2 <= 1.0e-6) return sp4(0.0, 0.0, 0.0, 0.0);
    double dist = sqrt(d2);
    Vec3 c2l = vscale(diff, 1.0 / dist);
    Vec3 l2c = vscale(c2l, -1.0);

    /* Evaluate scattering at camera vertex */
    Spec4 fc;
    double dummy_pdf = 0.0;
    if (ct == VT_MED) {
        double p = hg_phase(vdot(vscale(v_wi(st->cv, t - 1), -1.0), c2l));
        fc = sp4(p, p, p, p);
    } else {
        fc = eval_bsdf(sc, v_mat(st->cvi, t - 1), cn, v_wi(st->cv, t - 1), c2l, &dummy_pdf);
    }
    if (sp_max(fc) <= 1.0e-12) return sp4(0.0, 0.0, 0.0, 0.0);

    /* Evaluate emission or scattering at light vertex */
    Spec4 fl;
    if (lt == VT_LIGHT) {
        double cos_l = vdot(ln, l2c);
        if (cos_l <= 1.0e-7) return sp4(0.0, 0.0, 0.0, 0.0);
        fl = sp4(INV_PI_D, INV_PI_D, INV_PI_D, INV_PI_D);
    } else if (lt == VT_MED) {
        double p = hg_phase(vdot(vscale(v_wi(st->lv, s - 1), -1.0), l2c));
        fl = sp4(p, p, p, p);
    } else {
        fl = eval_bsdf(sc, v_mat(st->lvi, s - 1), ln, v_wi(st->lv, s - 1), l2c, &dummy_pdf);
    }
    if (sp_max(fl) <= 1.0e-12) return sp4(0.0, 0.0, 0.0, 0.0);

    /* Geometric term G(cp <-> lp) */
    double g = 1.0 / d2;
    if (ct != VT_MED) {
        double cos_c = vdot(cn, c2l);
        if (cos_c <= 1.0e-7) return sp4(0.0, 0.0, 0.0, 0.0);
        g = g * cos_c;
    }
    if (lt != VT_MED) {
        double cos_l = vdot(ln, l2c);
        if (cos_l <= 1.0e-7) return sp4(0.0, 0.0, 0.0, 0.0);
        g = g * cos_l;
    }

    /* Visibility ray + participating medium Beer-Lambert transmittance */
    st->stats[5] += 1; /* vis_rays */
    Vec3 vis_a = ct == VT_MED ? cp : vadd(cp, vscale(cn, EPS_D));
    Vec3 vis_b = lt == VT_MED ? lp : vadd(lp, vscale(ln, EPS_D));
    double vdist = sqrt(vdot(vsub(vis_b, vis_a), vsub(vis_b, vis_a)));
    if (segment_occluded(sc, vis_a, vis_b, vdist, lt == VT_LIGHT ? 1 : 0)) {
        st->stats[6] += 1; /* vis_hits (occluded) */
        return sp4(0.0, 0.0, 0.0, 0.0);
    }

    Spec4 tr = segment_tr(cp, lp);
    double w = mis_weight(sc, st, s, t);
    st->stats[7] += 1; /* mis_evals */

    Spec4 contrib = sp_mul(sp_mul(v_beta(st->cv, t - 1), fc), sp_mul(v_beta(st->lv, s - 1), fl));
    contrib = sp_mul(contrib, tr);
    return sp_scale(contrib, g * w);
}

static double aces_ch(double x) {
    double v = fmax2(0.0, x);
    return fclamp((v * (2.51 * v + 0.03)) / (v * (2.43 * v + 0.59) + 0.14), 0.0, 1.0);
}

static int q8(double v) {
    return ci((int)ri64(sqrt(fclamp(v, 0.0, 1.0)) * 255.0), 0, 255);
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        long v = strtol(argv[1], NULL, 10);
        if (v > 0 && v <= 1000000) scale = (int)v;
    }
    int spp = BASE_SPP * scale;

    Scene *sc = (Scene *)calloc(1, sizeof(Scene));
    State *st = (State *)calloc(1, sizeof(State));
    build_scene(sc);

    st->fb_hash = 14695981039346656037ULL;
    st->spec_hash = 14695981039346656037ULL;

    /* Camera setup looking into the studio */
    Vec3 cam_p = v3(0.0, 1.65, 2.55);
    Vec3 cam_fwd = vnorm(vsub(v3(0.0, 1.25, -0.45), cam_p));
    Vec3 cam_rt = vnorm(vcross(cam_fwd, v3(0.0, 1.0, 0.0)));
    Vec3 cam_up = vcross(cam_rt, cam_fwd);
    double aspect = (double)RES_W / (double)RES_H;
    double tan_half = 0.52;
    double light_area = 4.0 * PI_D * sc->rad[LIGHT_SPHERE] * sc->rad[LIGHT_SPHERE];
    double light_area_pdf = 1.0 / light_area;
    Spec4 light_em = mat_emission(sc, sc->mat_id[LIGHT_SPHERE]);

    for (int py = 0; py < RES_H; py++) {
        for (int px = 0; px < RES_W; px++) {
            Spec4 acc = sp4(0.0, 0.0, 0.0, 0.0);
            for (int sp = 0; sp < spp; sp++) {
                int64_t rng = ((int64_t)(py * RES_W + px) * 73856093LL + (int64_t)(sp + 1) * 19349663LL + 987654321LL) & 2147483647LL;

                /* 1. Generate Light Subpath */
                rng = lcg_next(rng); double lu1 = lcg_u01(rng);
                rng = lcg_next(rng); double lu2 = lcg_u01(rng);
                double lz = 1.0 - 2.0 * lu1;
                double lr = sqrt(fmax2(0.0, 1.0 - lz * lz));
                double lphi = TWO_PI_D * lu2;
                Vec3 ln = v3(lr * fcos(lphi), lz, lr * fsin(lphi));
                Vec3 lp = v3(
                    sc->cx[LIGHT_SPHERE] + sc->rad[LIGHT_SPHERE] * ln.x,
                    sc->cy[LIGHT_SPHERE] + sc->rad[LIGHT_SPHERE] * ln.y,
                    sc->cz[LIGHT_SPHERE] + sc->rad[LIGHT_SPHERE] * ln.z
                );
                Spec4 l_beta0 = sp_scale(light_em, light_area);
                store_vert(st->lv, st->lvi, 0, lp, ln, ln, l_beta0, light_area_pdf, 0.0, VT_LIGHT, sc->mat_id[LIGHT_SPHERE]);

                rng = lcg_next(rng); double du1 = lcg_u01(rng);
                rng = lcg_next(rng); double du2 = lcg_u01(rng);
                double dr = sqrt(fmax2(0.0, du1));
                double dphi = TWO_PI_D * du2;
                Vec3 lt, lb;
                make_onb(ln, &lt, &lb);
                Vec3 ldir = vnorm(vadd(vadd(vscale(lt, dr * fcos(dphi)), vscale(lb, dr * fsin(dphi))),
                                       vscale(ln, sqrt(fmax2(0.0, 1.0 - du1)))));
                double l_cos = fmax2(1.0e-6, vdot(ln, ldir));
                double l_dir_pdf = l_cos * INV_PI_D;
                Spec4 l_beta1 = sp_scale(light_em, light_area * PI_D);
                int nl = trace_subpath(sc, st->lv, st->lvi, MAX_LIGHT_V,
                                       vadd(lp, vscale(ln, EPS_D)), ldir, l_beta1, l_dir_pdf, &rng, st);
                st->stats[0] += (int64_t)nl;

                /* 2. Generate Camera Subpath */
                rng = lcg_next(rng); double jx = lcg_u01(rng);
                rng = lcg_next(rng); double jy = lcg_u01(rng);
                double ndc_x = (((double)px + jx) / (double)RES_W * 2.0 - 1.0) * aspect * tan_half;
                double ndc_y = (1.0 - ((double)py + jy) / (double)RES_H * 2.0) * tan_half;
                Vec3 cdir = vnorm(vadd(vadd(cam_fwd, vscale(cam_rt, ndc_x)), vscale(cam_up, ndc_y)));
                double cam_pdf = 1.0 / (vdot(cdir, cam_fwd) * vdot(cdir, cam_fwd) * vdot(cdir, cam_fwd) + 1.0e-9);
                store_vert(st->cv, st->cvi, 0, cam_p, cam_fwd, cam_fwd, sp4(1.0, 1.0, 1.0, 1.0), 1.0, 0.0, VT_SURF, -1);
                int nc = trace_subpath(sc, st->cv, st->cvi, MAX_CAM_V,
                                       cam_p, cdir, sp4(1.0, 1.0, 1.0, 1.0), cam_pdf, &rng, st);
                st->stats[1] += (int64_t)nc;

                /* 3. Connect all valid (s, t) pairs with Balance-Heuristic MIS */
                for (int t = 2; t <= nc; t++) {
                    for (int s = 0; s <= nl; s++) {
                        Spec4 c = connect_bdpt(sc, st, s, t);
                        acc = sp_add(acc, c);
                    }
                }
            }
            Spec4 avg = sp_scale(acc, 1.0 / (double)spp);
            st->total_spec += sp_sum(avg);

            /* 4-band spectral (450, 520, 590, 660 nm) -> linear sRGB */
            double lin_r = 0.04 * avg.s0 + 0.14 * avg.s1 + 0.56 * avg.s2 + 0.42 * avg.s3;
            double lin_g = 0.12 * avg.s0 + 0.72 * avg.s1 + 0.28 * avg.s2 + 0.02 * avg.s3;
            double lin_b = 0.88 * avg.s0 + 0.18 * avg.s1 + 0.02 * avg.s2 + 0.01 * avg.s3;

            int rgb = (q8(aces_ch(lin_r * 0.45)) << 16)
                    | (q8(aces_ch(lin_g * 0.45)) << 8)
                    |  q8(aces_ch(lin_b * 0.45));
            st->fb[py * RES_W + px] = rgb;
            st->fb_hash = fnv64_step(st->fb_hash, (int64_t)rgb);
            st->spec_hash = fnv64_step(st->spec_hash, ri64(sp_sum(avg) * 10000.0));
        }
    }

    printf("raytrace_spectral_bdpt_vol scale=%d res=%dx%d spp=%d max_lv=%d max_cv=%d spheres=%d bands=4\n",
           scale, RES_W, RES_H, spp, MAX_LIGHT_V, MAX_CAM_V, N_SPHERES);
    printf("stats light_verts=%lld cam_verts=%lld vol_scatters=%lld surf_hits=%lld bdpt_conns=%lld vis_rays=%lld vis_occ=%lld mis_evals=%lld\n",
           (long long)st->stats[0], (long long)st->stats[1], (long long)st->stats[2], (long long)st->stats[3],
           (long long)st->stats[4], (long long)st->stats[5], (long long)st->stats[6], (long long)st->stats[7]);
    printf("result spec_energy_e4=%lld fb_fnv64=%016llx spec_fnv64=%016llx\n",
           (long long)ri64(st->total_spec * 10000.0),
           (unsigned long long)st->fb_hash,
           (unsigned long long)st->spec_hash);

    free(sc);
    free(st);
    return 0;
}
