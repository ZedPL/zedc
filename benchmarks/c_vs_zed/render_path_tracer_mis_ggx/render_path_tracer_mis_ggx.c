/*
 * BVH-Accelerated Monte Carlo Path Tracer with GGX Microfacet BRDF &
 * Multiple Importance Sampling (MIS) in deterministic IEEE-754 f64.
 *
 * Bit-exact C99 reference for `render_path_tracer_mis_ggx.zed`.
 * Uses strict IEEE-754 f64 arithmetic and hardware sqrt only (zero libm
 * transcendentals) so C (-ffp-contract=off) and Pure-Zed produce identical
 * stdout byte-for-byte.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define PI_D 3.14159265358979323846
#define INV_PI_D 0.31830988618379067154
#define NUM_SPHERES 50
#define NUM_LIGHTS 2
#define LIGHT_START 48
#define MAX_NODES 128
#define MAX_DEPTH 4
#define BASE_W 64
#define BASE_H 48
#define BASE_SPP 8
#define INF_T 1.0e30

typedef struct {
    double x, y, z;
} Vec3;

typedef struct {
    Vec3 a, b;
} Vec3Pair;

typedef struct {
    double c, s;
    uint32_t rng;
} CircleSample;

typedef struct {
    double cx[NUM_SPHERES], cy[NUM_SPHERES], cz[NUM_SPHERES], rad[NUM_SPHERES];
    double ar[NUM_SPHERES], ag[NUM_SPHERES], ab[NUM_SPHERES];
    double er[NUM_SPHERES], eg[NUM_SPHERES], eb[NUM_SPHERES];
    double rough[NUM_SPHERES], metal[NUM_SPHERES];
    int prim_idx[NUM_SPHERES];
    double bmin_x[MAX_NODES], bmin_y[MAX_NODES], bmin_z[MAX_NODES];
    double bmax_x[MAX_NODES], bmax_y[MAX_NODES], bmax_z[MAX_NODES];
    int left[MAX_NODES], right[MAX_NODES];
    int pstart[MAX_NODES], pcount[MAX_NODES];
    int n_nodes;
} Scene;

typedef struct {
    int hit;
    int prim;
    double t;
    int bvh_tests;
} HitInfo;

typedef struct {
    Vec3 col;
    int primary_hit;
    int bvh_tests;
    int shadow_rays;
    int mis_evals;
    uint32_t rng;
} PathOut;

static inline double fabs_d(double x) { return x < 0.0 ? -x : x; }
static inline double fmin2(double a, double b) { return a < b ? a : b; }
static inline double fmax2(double a, double b) { return a > b ? a : b; }
static inline double clamp_d(double x, double lo, double hi) {
    return x < lo ? lo : (x > hi ? hi : x);
}
static inline double clamp01(double x) { return clamp_d(x, 0.0, 1.0); }

static inline int floor_i(double x) {
    int64_t t = (int64_t)x;
    return (double)t > x ? (int)(t - 1) : (int)t;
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

static inline uint32_t xorshift32(uint32_t s) {
    uint32_t x = s == 0u ? 2463534242u : s;
    x ^= (x << 13);
    x ^= (x >> 17);
    x ^= (x << 5);
    return x;
}

static inline double rng_f64(uint32_t s) {
    return (double)(s & 0x00FFFFFFu) * (1.0 / 16777216.0);
}

/* Rejection-sampled uniform unit circle (exact phi in [0, 2*pi), zero sin/cos). */
static CircleSample sample_unit_circle(uint32_t rng0) {
    uint32_t s = rng0;
    for (int k = 0; k < 16; k++) {
        uint32_t s1 = xorshift32(s);
        uint32_t s2 = xorshift32(s1);
        double ux = 2.0 * rng_f64(s1) - 1.0;
        double uy = 2.0 * rng_f64(s2) - 1.0;
        double r2 = ux * ux + uy * uy;
        s = s2;
        if (r2 > 1.0e-12 && r2 <= 1.0) {
            double inv_r = 1.0 / sqrt(r2);
            CircleSample out = {ux * inv_r, uy * inv_r, s};
            return out;
        }
    }
    CircleSample fb = {1.0, 0.0, s};
    return fb;
}

static Vec3Pair build_onb(Vec3 n) {
    Vec3 up = fabs_d(n.y) < 0.9 ? v3(0.0, 1.0, 0.0) : v3(1.0, 0.0, 0.0);
    Vec3 t = v3_norm(v3_cross(up, n));
    Vec3 b = v3_cross(n, t);
    Vec3Pair out = {t, b};
    return out;
}

static void init_scene(Scene *sc) {
    uint32_t rng = 0x51A7F321u;
    /* 48 GGX dielectric/metallic spheres arranged in 3 spatial tiers */
    for (int i = 0; i < LIGHT_START; i++) {
        int tier = i / 16;
        int k = i - tier * 16;
        int gx = k & 3;
        int gz = k >> 2;
        rng = xorshift32(rng);
        double jx = (rng_f64(rng) - 0.5) * 0.42;
        rng = xorshift32(rng);
        double jy = (rng_f64(rng) - 0.5) * 0.24;
        rng = xorshift32(rng);
        double jz = (rng_f64(rng) - 0.5) * 0.42;
        rng = xorshift32(rng);
        double rad = 0.24 + rng_f64(rng) * 0.24;
        double cx = ((double)gx - 1.5) * 1.45 + jx;
        double cz = ((double)gz - 1.5) * 1.45 + jz;
        double cy = rad + (double)tier * 0.92 + (tier == 0 ? 0.0 : jy);
        if (cy < rad + 0.02) cy = rad + 0.02;

        rng = xorshift32(rng);
        double cr = 0.16 + 0.78 * rng_f64(rng);
        rng = xorshift32(rng);
        double cg = 0.16 + 0.78 * rng_f64(rng);
        rng = xorshift32(rng);
        double cb = 0.16 + 0.78 * rng_f64(rng);
        rng = xorshift32(rng);
        double ro = 0.08 + 0.80 * rng_f64(rng);
        rng = xorshift32(rng);
        double me = rng_f64(rng) > 0.52 ? 0.88 : 0.05;

        sc->cx[i] = cx;
        sc->cy[i] = cy;
        sc->cz[i] = cz;
        sc->rad[i] = rad;
        sc->ar[i] = cr;
        sc->ag[i] = cg;
        sc->ab[i] = cb;
        sc->er[i] = 0.0;
        sc->eg[i] = 0.0;
        sc->eb[i] = 0.0;
        sc->rough[i] = ro;
        sc->metal[i] = me;
        sc->prim_idx[i] = i;
    }

    /* 2 emissive spherical area lights */
    sc->cx[48] = -1.75;
    sc->cy[48] = 4.35;
    sc->cz[48] = 1.35;
    sc->rad[48] = 0.65;
    sc->ar[48] = 1.0;
    sc->ag[48] = 1.0;
    sc->ab[48] = 1.0;
    sc->er[48] = 16.0;
    sc->eg[48] = 13.5;
    sc->eb[48] = 10.2;
    sc->rough[48] = 0.5;
    sc->metal[48] = 0.0;
    sc->prim_idx[48] = 48;

    sc->cx[49] = 2.35;
    sc->cy[49] = 3.80;
    sc->cz[49] = -1.10;
    sc->rad[49] = 0.55;
    sc->ar[49] = 1.0;
    sc->ag[49] = 1.0;
    sc->ab[49] = 1.0;
    sc->er[49] = 8.4;
    sc->eg[49] = 11.2;
    sc->eb[49] = 15.6;
    sc->rough[49] = 0.5;
    sc->metal[49] = 0.0;
    sc->prim_idx[49] = 49;

    /* Build binary BVH iteratively with 4-bin SAH split */
    sc->n_nodes = 1;
    sc->left[0] = -1;
    sc->right[0] = -1;
    sc->pstart[0] = 0;
    sc->pcount[0] = NUM_SPHERES;

    int build_stk[MAX_NODES];
    int bsp = 0;
    build_stk[bsp++] = 0;

    while (bsp > 0) {
        int ni = build_stk[--bsp];
        int st = sc->pstart[ni];
        int cnt = sc->pcount[ni];

        double bnx = INF_T, bny = INF_T, bnz = INF_T;
        double bxx = -INF_T, bxy = -INF_T, bxz = -INF_T;
        double cnx = INF_T, cny = INF_T, cnz = INF_T;
        double cxx = -INF_T, cxy = -INF_T, cxz = -INF_T;
        for (int i = 0; i < cnt; i++) {
            int p = sc->prim_idx[st + i];
            double x = sc->cx[p], y = sc->cy[p], z = sc->cz[p], r = sc->rad[p];
            bnx = fmin2(bnx, x - r);
            bny = fmin2(bny, y - r);
            bnz = fmin2(bnz, z - r);
            bxx = fmax2(bxx, x + r);
            bxy = fmax2(bxy, y + r);
            bxz = fmax2(bxz, z + r);
            cnx = fmin2(cnx, x);
            cny = fmin2(cny, y);
            cnz = fmin2(cnz, z);
            cxx = fmax2(cxx, x);
            cxy = fmax2(cxy, y);
            cxz = fmax2(cxz, z);
        }
        sc->bmin_x[ni] = bnx;
        sc->bmin_y[ni] = bny;
        sc->bmin_z[ni] = bnz;
        sc->bmax_x[ni] = bxx;
        sc->bmax_y[ni] = bxy;
        sc->bmax_z[ni] = bxz;

        if (cnt <= 2 || sc->n_nodes + 2 > MAX_NODES) {
            continue;
        }

        double ex = cxx - cnx;
        double ey = cxy - cny;
        double ez = cxz - cnz;
        int axis = 0;
        double cmin = cnx, cext = ex;
        if (ey > cext) {
            axis = 1;
            cmin = cny;
            cext = ey;
        }
        if (ez > cext) {
            axis = 2;
            cmin = cnz;
            cext = ez;
        }
        if (cext <= 1.0e-9) {
            continue;
        }

        /* Evaluate 3 interior split planes (4 bins) by Surface Area Heuristic */
        double best_cost = INF_T;
        double best_pos = cmin + 0.5 * cext;
        for (int b = 1; b <= 3; b++) {
            double sp = cmin + cext * ((double)b * 0.25);
            int lc = 0, rc = 0;
            double lnx = INF_T, lny = INF_T, lnz = INF_T;
            double lxx = -INF_T, lxy = -INF_T, lxz = -INF_T;
            double rnx = INF_T, rny = INF_T, rnz = INF_T;
            double rxx = -INF_T, rxy = -INF_T, rxz = -INF_T;
            for (int i = 0; i < cnt; i++) {
                int p = sc->prim_idx[st + i];
                double x = sc->cx[p], y = sc->cy[p], z = sc->cz[p], r = sc->rad[p];
                double cv = axis == 0 ? x : (axis == 1 ? y : z);
                if (cv < sp) {
                    lc++;
                    lnx = fmin2(lnx, x - r);
                    lny = fmin2(lny, y - r);
                    lnz = fmin2(lnz, z - r);
                    lxx = fmax2(lxx, x + r);
                    lxy = fmax2(lxy, y + r);
                    lxz = fmax2(lxz, z + r);
                } else {
                    rc++;
                    rnx = fmin2(rnx, x - r);
                    rny = fmin2(rny, y - r);
                    rnz = fmin2(rnz, z - r);
                    rxx = fmax2(rxx, x + r);
                    rxy = fmax2(rxy, y + r);
                    rxz = fmax2(rxz, z + r);
                }
            }
            if (lc > 0 && rc > 0) {
                double ldx = lxx - lnx, ldy = lxy - lny, ldz = lxz - lnz;
                double rdx = rxx - rnx, rdy = rxy - rny, rdz = rxz - rnz;
                double lsa = ldx * ldy + ldy * ldz + ldz * ldx;
                double rsa = rdx * rdy + rdy * rdz + rdz * rdx;
                double cost = (double)lc * lsa + (double)rc * rsa;
                if (cost < best_cost) {
                    best_cost = cost;
                    best_pos = sp;
                }
            }
        }

        /* Partition prim_idx[st..st+cnt] around best_pos */
        int mid = st;
        for (int i = st; i < st + cnt; i++) {
            int p = sc->prim_idx[i];
            double cv = axis == 0 ? sc->cx[p] : (axis == 1 ? sc->cy[p] : sc->cz[p]);
            if (cv < best_pos) {
                int tmp = sc->prim_idx[mid];
                sc->prim_idx[mid] = p;
                sc->prim_idx[i] = tmp;
                mid++;
            }
        }
        int lcnt = mid - st;
        if (lcnt == 0 || lcnt == cnt) {
            lcnt = cnt / 2;
        }

        int li = sc->n_nodes;
        int ri = sc->n_nodes + 1;
        sc->n_nodes += 2;
        sc->left[ni] = li;
        sc->right[ni] = ri;
        sc->pcount[ni] = 0;

        sc->left[li] = -1;
        sc->right[li] = -1;
        sc->pstart[li] = st;
        sc->pcount[li] = lcnt;

        sc->left[ri] = -1;
        sc->right[ri] = -1;
        sc->pstart[ri] = st + lcnt;
        sc->pcount[ri] = cnt - lcnt;

        build_stk[bsp++] = ri;
        build_stk[bsp++] = li;
    }
}

static inline double safe_inv(double d) {
    if (fabs_d(d) < 1.0e-12) return d < 0.0 ? -1.0e12 : 1.0e12;
    return 1.0 / d;
}

static inline double aabb_slab(
    const Scene *sc, int ni, Vec3 ro, Vec3 invd, double t_max
) {
    double tx0 = (sc->bmin_x[ni] - ro.x) * invd.x;
    double tx1 = (sc->bmax_x[ni] - ro.x) * invd.x;
    double tmin = fmax2(1.0e-4, fmin2(tx0, tx1));
    double tmax = fmin2(t_max, fmax2(tx0, tx1));

    double ty0 = (sc->bmin_y[ni] - ro.y) * invd.y;
    double ty1 = (sc->bmax_y[ni] - ro.y) * invd.y;
    tmin = fmax2(tmin, fmin2(ty0, ty1));
    tmax = fmin2(tmax, fmax2(ty0, ty1));

    double tz0 = (sc->bmin_z[ni] - ro.z) * invd.z;
    double tz1 = (sc->bmax_z[ni] - ro.z) * invd.z;
    tmin = fmax2(tmin, fmin2(tz0, tz1));
    tmax = fmin2(tmax, fmax2(tz0, tz1));

    return tmax >= tmin ? tmin : INF_T;
}

static HitInfo trace_bvh(const Scene *sc, Vec3 ro, Vec3 rd, double t_limit) {
    Vec3 invd = v3(safe_inv(rd.x), safe_inv(rd.y), safe_inv(rd.z));
    double best_t = t_limit;
    int best_prim = -1;
    int tests = 0;

    /* Analytical ground plane y = 0 (prim = -2) */
    if (rd.y < -1.0e-9 || rd.y > 1.0e-9) {
        double tg = -ro.y / rd.y;
        if (tg > 1.0e-4 && tg < best_t) {
            double gx = ro.x + rd.x * tg;
            double gz = ro.z + rd.z * tg;
            if (fabs_d(gx) <= 12.0 && fabs_d(gz) <= 12.0) {
                best_t = tg;
                best_prim = -2;
            }
        }
    }

    tests++;
    if (aabb_slab(sc, 0, ro, invd, best_t) < INF_T) {
        int stk[32];
        int sp = 0;
        stk[sp++] = 0;
        while (sp > 0) {
            int ni = stk[--sp];
            int cnt = sc->pcount[ni];
            if (cnt > 0) {
                int st = sc->pstart[ni];
                for (int i = 0; i < cnt; i++) {
                    int p = sc->prim_idx[st + i];
                    double ocx = ro.x - sc->cx[p];
                    double ocy = ro.y - sc->cy[p];
                    double ocz = ro.z - sc->cz[p];
                    double b = ocx * rd.x + ocy * rd.y + ocz * rd.z;
                    double r = sc->rad[p];
                    double c = ocx * ocx + ocy * ocy + ocz * ocz - r * r;
                    double disc = b * b - c;
                    if (disc > 0.0) {
                        double sq = sqrt(disc);
                        double t0 = -b - sq;
                        double th = t0 > 1.0e-4 ? t0 : (-b + sq);
                        if (th > 1.0e-4 && th < best_t) {
                            best_t = th;
                            best_prim = p;
                        }
                    }
                }
            } else {
                int li = sc->left[ni];
                int ri = sc->right[ni];
                tests += 2;
                double tl = aabb_slab(sc, li, ro, invd, best_t);
                double tr = aabb_slab(sc, ri, ro, invd, best_t);
                if (tl < INF_T && tr < INF_T) {
                    if (tl < tr) {
                        stk[sp++] = ri;
                        stk[sp++] = li;
                    } else {
                        stk[sp++] = li;
                        stk[sp++] = ri;
                    }
                } else if (tl < INF_T) {
                    stk[sp++] = li;
                } else if (tr < INF_T) {
                    stk[sp++] = ri;
                }
            }
        }
    }

    HitInfo out = {best_prim != -1 ? 1 : 0, best_prim, best_t, tests};
    return out;
}

static inline double ggx_d(double ndoth, double a2) {
    double d = ndoth * ndoth * (a2 - 1.0) + 1.0;
    return a2 / (PI_D * d * d + 1.0e-30);
}

static inline double smith_g1(double c, double a2) {
    return (2.0 * c) / (c + sqrt(a2 + (1.0 - a2) * c * c) + 1.0e-30);
}

static inline Vec3 fresnel_schlick(double vdoth, Vec3 f0) {
    double m = clamp01(1.0 - vdoth);
    double m2 = m * m;
    double m5 = m2 * m2 * m;
    return v3(
        f0.x + (1.0 - f0.x) * m5,
        f0.y + (1.0 - f0.y) * m5,
        f0.z + (1.0 - f0.z) * m5
    );
}

static inline double spec_prob(double metal, double rough) {
    return clamp_d(0.25 + 0.65 * metal + 0.10 * (1.0 - rough), 0.15, 0.90);
}

static inline double mis_power2(double pa, double pb) {
    double a2 = pa * pa;
    double b2 = pb * pb;
    double s = a2 + b2;
    return s <= 1.0e-30 ? 0.0 : a2 / s;
}

static inline double bsdf_pdf(
    Vec3 n, Vec3 v, Vec3 l, double rough, double metal
) {
    double ndotl = v3_dot(n, l);
    double ndotv = v3_dot(n, v);
    if (ndotl <= 1.0e-6 || ndotv <= 1.0e-6) return 0.0;
    Vec3 h = v3_norm(v3_add(v, l));
    double ndoth = clamp01(v3_dot(n, h));
    double vdoth = clamp01(v3_dot(v, h));
    double a = rough * rough;
    double a2 = a * a;
    double ps = spec_prob(metal, rough);
    double p_ggx = (ggx_d(ndoth, a2) * ndoth) / (4.0 * vdoth + 1.0e-30);
    double p_diff = ndotl * INV_PI_D;
    return ps * p_ggx + (1.0 - ps) * p_diff;
}

static inline Vec3 bsdf_eval(
    Vec3 n, Vec3 v, Vec3 l, Vec3 alb, double rough, double metal
) {
    double ndotl = v3_dot(n, l);
    double ndotv = v3_dot(n, v);
    if (ndotl <= 1.0e-6 || ndotv <= 1.0e-6) return v3(0.0, 0.0, 0.0);
    Vec3 h = v3_norm(v3_add(v, l));
    double ndoth = clamp01(v3_dot(n, h));
    double vdoth = clamp01(v3_dot(v, h));
    double a = rough * rough;
    double a2 = a * a;
    Vec3 f0 = v3_lerp(v3(0.04, 0.04, 0.04), alb, metal);
    Vec3 f = fresnel_schlick(vdoth, f0);
    double d = ggx_d(ndoth, a2);
    double g = smith_g1(ndotv, a2) * smith_g1(ndotl, a2);
    double spec_s = (d * g) / (4.0 * ndotv * ndotl + 1.0e-30);
    double k_diff = (1.0 - metal) * INV_PI_D;
    return v3(
        alb.x * (1.0 - f.x) * k_diff + f.x * spec_s,
        alb.y * (1.0 - f.y) * k_diff + f.y * spec_s,
        alb.z * (1.0 - f.z) * k_diff + f.z * spec_s
    );
}

static inline double light_solid_angle_pdf(const Scene *sc, int li, Vec3 p) {
    Vec3 dc = v3(sc->cx[li] - p.x, sc->cy[li] - p.y, sc->cz[li] - p.z);
    double d2 = v3_dot(dc, dc);
    double r2 = sc->rad[li] * sc->rad[li];
    if (d2 <= r2 + 1.0e-9) return 0.0;
    double cos_max = sqrt(fmax2(0.0, 1.0 - r2 / d2));
    double omega = 2.0 * PI_D * (1.0 - cos_max);
    return omega <= 1.0e-12 ? 0.0 : (0.5 / omega);
}

static PathOut trace_path(const Scene *sc, Vec3 ro0, Vec3 rd0, uint32_t rng0) {
    Vec3 ro = ro0;
    Vec3 rd = rd0;
    Vec3 rad = v3(0.0, 0.0, 0.0);
    Vec3 thr = v3(1.0, 1.0, 1.0);
    Vec3 prev_p = ro0;
    double prev_pdf = 0.0;
    uint32_t rng = rng0;
    int primary_hit = 0;
    int bvh_tests = 0;
    int shadow_rays = 0;
    int mis_evals = 0;

    for (int bounce = 0; bounce < MAX_DEPTH; bounce++) {
        HitInfo hi = trace_bvh(sc, ro, rd, INF_T);
        bvh_tests += hi.bvh_tests;
        if (hi.hit == 0) {
            double t_sky = clamp01(0.5 * (rd.y + 1.0));
            Vec3 sky = v3_lerp(v3(0.07, 0.08, 0.11), v3(0.24, 0.34, 0.52), t_sky);
            rad = v3_add(rad, v3_mul(thr, sky));
            break;
        }
        if (bounce == 0) primary_hit = 1;

        Vec3 hp = v3_add(ro, v3_scale(rd, hi.t));
        Vec3 n, alb, emi;
        double rough, metal;
        if (hi.prim == -2) {
            n = v3(0.0, 1.0, 0.0);
            int chk = (floor_i(hp.x * 0.85) + floor_i(hp.z * 0.85)) & 1;
            alb = chk == 0 ? v3(0.68, 0.66, 0.62) : v3(0.22, 0.24, 0.28);
            emi = v3(0.0, 0.0, 0.0);
            rough = chk == 0 ? 0.36 : 0.62;
            metal = 0.08;
        } else {
            int p = hi.prim;
            n = v3_norm(v3(hp.x - sc->cx[p], hp.y - sc->cy[p], hp.z - sc->cz[p]));
            alb = v3(sc->ar[p], sc->ag[p], sc->ab[p]);
            emi = v3(sc->er[p], sc->eg[p], sc->eb[p]);
            rough = sc->rough[p];
            metal = sc->metal[p];
        }

        Vec3 v = v3_scale(rd, -1.0);
        if (v3_dot(n, v) < 0.0) n = v3_scale(n, -1.0);

        /* Emissive hit with MIS weight on indirect bounces */
        if (emi.x > 0.0 || emi.y > 0.0 || emi.z > 0.0) {
            double w = 1.0;
            if (bounce > 0 && hi.prim >= LIGHT_START) {
                double pl = light_solid_angle_pdf(sc, hi.prim, prev_p);
                w = mis_power2(prev_pdf, pl);
                mis_evals++;
            }
            rad = v3_add(rad, v3_scale(v3_mul(thr, emi), w));
            break;
        }

        Vec3 p_off = v3_add(hp, v3_scale(n, 1.0e-4));

        /* 1. Next Event Estimation (direct light solid-angle sampling + MIS) */
        rng = xorshift32(rng);
        int li = LIGHT_START + (int)(rng & 1u);
        Vec3 dc = v3(sc->cx[li] - p_off.x, sc->cy[li] - p_off.y, sc->cz[li] - p_off.z);
        double d2 = v3_dot(dc, dc);
        double r2 = sc->rad[li] * sc->rad[li];
        if (d2 > r2 + 1.0e-6) {
            double cos_max = sqrt(fmax2(0.0, 1.0 - r2 / d2));
            double omega = 2.0 * PI_D * (1.0 - cos_max);
            if (omega > 1.0e-12) {
                rng = xorshift32(rng);
                double u1 = rng_f64(rng);
                CircleSample cs = sample_unit_circle(rng);
                rng = cs.rng;
                double cos_t = 1.0 - u1 * (1.0 - cos_max);
                double sin_t = sqrt(fmax2(0.0, 1.0 - cos_t * cos_t));
                Vec3 w_dir = v3_scale(dc, 1.0 / sqrt(d2));
                Vec3Pair lonb = build_onb(w_dir);
                Vec3 ldir = v3_norm(v3_add(
                    v3_add(v3_scale(lonb.a, sin_t * cs.c), v3_scale(lonb.b, sin_t * cs.s)),
                    v3_scale(w_dir, cos_t)
                ));
                double ndotl = v3_dot(n, ldir);
                if (ndotl > 1.0e-6) {
                    shadow_rays++;
                    HitInfo sh = trace_bvh(sc, p_off, ldir, INF_T);
                    bvh_tests += sh.bvh_tests;
                    if (sh.hit == 1 && sh.prim == li) {
                        double p_light = 0.5 / omega;
                        double p_bsdf = bsdf_pdf(n, v, ldir, rough, metal);
                        if (p_bsdf > 1.0e-12) {
                            double w_nee = mis_power2(p_light, p_bsdf);
                            mis_evals++;
                            Vec3 fval = bsdf_eval(n, v, ldir, alb, rough, metal);
                            Vec3 le = v3(sc->er[li], sc->eg[li], sc->eb[li]);
                            double fac = ndotl * (w_nee / p_light);
                            rad = v3_add(rad, v3_scale(v3_mul(thr, v3_mul(le, fval)), fac));
                        }
                    }
                }
            }
        }

        /* 2. BSDF Importance Sampling (GGX specular / cosine diffuse mixture) */
        Vec3Pair onb = build_onb(n);
        double ps = spec_prob(metal, rough);
        rng = xorshift32(rng);
        double u_lobe = rng_f64(rng);
        rng = xorshift32(rng);
        double u1 = clamp_d(rng_f64(rng), 1.0e-7, 1.0 - 1.0e-7);
        CircleSample cs = sample_unit_circle(rng);
        rng = cs.rng;

        Vec3 ldir;
        if (u_lobe < ps) {
            double a = rough * rough;
            double a2 = a * a;
            double cos2_h = (1.0 - u1) / (1.0 + (a2 - 1.0) * u1);
            double cos_h = sqrt(fmax2(0.0, cos2_h));
            double sin_h = sqrt(fmax2(0.0, 1.0 - cos2_h));
            Vec3 h = v3_norm(v3_add(
                v3_add(v3_scale(onb.a, sin_h * cs.c), v3_scale(onb.b, sin_h * cs.s)),
                v3_scale(n, cos_h)
            ));
            double vdh = v3_dot(v, h);
            ldir = v3_sub(v3_scale(h, 2.0 * vdh), v);
        } else {
            double r_d = sqrt(u1);
            double z_d = sqrt(fmax2(0.0, 1.0 - u1));
            ldir = v3_norm(v3_add(
                v3_add(v3_scale(onb.a, r_d * cs.c), v3_scale(onb.b, r_d * cs.s)),
                v3_scale(n, z_d)
            ));
        }

        double ndotl = v3_dot(n, ldir);
        if (ndotl <= 1.0e-6) break;
        double pdf = bsdf_pdf(n, v, ldir, rough, metal);
        if (pdf <= 1.0e-12) break;
        Vec3 fval = bsdf_eval(n, v, ldir, alb, rough, metal);
        thr = v3_scale(v3_mul(thr, fval), ndotl / pdf);

        /* Russian Roulette after bounce 1 */
        if (bounce >= 1) {
            double max_c = fmax2(thr.x, fmax2(thr.y, thr.z));
            double q = clamp_d(max_c, 0.15, 0.95);
            rng = xorshift32(rng);
            if (rng_f64(rng) > q) break;
            thr = v3_scale(thr, 1.0 / q);
        }

        prev_p = p_off;
        prev_pdf = pdf;
        ro = p_off;
        rd = ldir;
    }

    PathOut out = {rad, primary_hit, bvh_tests, shadow_rays, mis_evals, rng};
    return out;
}

static inline Vec3 tonemap_gamma(Vec3 c) {
    double rx = c.x > 0.0 ? c.x / (1.0 + c.x) : 0.0;
    double ry = c.y > 0.0 ? c.y / (1.0 + c.y) : 0.0;
    double rz = c.z > 0.0 ? c.z / (1.0 + c.z) : 0.0;
    return v3(sqrt(clamp01(rx)), sqrt(clamp01(ry)), sqrt(clamp01(rz)));
}

static inline uint64_t fnv_byte(uint64_t h, uint64_t b) {
    return (h ^ (b & 0xFFu)) * 1099511628211ULL;
}

static int parse_pos_int(const char *s) {
    if (!s || !s[0]) return 0;
    int64_t a = 0;
    for (int i = 0; s[i]; i++) {
        int d = (int)(unsigned char)s[i] - 48;
        if (d < 0 || d > 9 || a > 1000000) return 0;
        a = a * 10 + d;
    }
    return (a > 0 && a <= 1000000) ? (int)a : 0;
}

static int parse_scale(int argc, char **argv) {
    for (int i = 1; i + 1 < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0) {
            int v = parse_pos_int(argv[i + 1]);
            return v > 0 ? v : 1;
        }
    }
    if (argc > 1) {
        int v = parse_pos_int(argv[1]);
        if (v > 0) return v;
    }
    return 1;
}

static inline int64_t to_q(double x, double s) {
    return (int64_t)(x * s + 0.5);
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    int width = BASE_W;
    int height = BASE_H * scale;
    int spp = BASE_SPP;
    int pixels = width * height;
    double inv_w = 1.0 / (double)width;
    double inv_h = 1.0 / (double)height;
    double inv_spp = 1.0 / (double)spp;
    double aspect = (double)width / (double)height;

    Scene sc;
    init_scene(&sc);

    Vec3 cam_pos = v3(0.35, 3.15, 6.25);
    Vec3 cam_tgt = v3(0.0, 1.15, 0.0);
    Vec3 cw = v3_norm(v3_sub(cam_tgt, cam_pos));
    Vec3 cu = v3_norm(v3_cross(cw, v3(0.0, 1.0, 0.0)));
    Vec3 cv = v3_cross(cu, cw);

    int64_t primary_hits = 0;
    int64_t bvh_tests = 0;
    int64_t shadow_rays = 0;
    int64_t mis_evals = 0;
    int64_t r_sum = 0, g_sum = 0, b_sum = 0;
    uint64_t fnv = 14695981039346656037ULL;

    for (int idx = 0; idx < pixels; idx++) {
        int py = idx / width;
        int px = idx - py * width;
        uint32_t rng = (uint32_t)((idx + 1) * 747796405u + 2891336453u);
        Vec3 acc = v3(0.0, 0.0, 0.0);
        for (int s = 0; s < spp; s++) {
            rng = xorshift32(rng);
            double jx = rng_f64(rng);
            rng = xorshift32(rng);
            double jy = rng_f64(rng);
            double u = (2.0 * (((double)px + jx) * inv_w) - 1.0) * aspect;
            double v = 1.0 - 2.0 * (((double)py + jy) * inv_h);
            Vec3 rd = v3_norm(v3_add(v3_add(v3_scale(cu, u), v3_scale(cv, v)), v3_scale(cw, 1.85)));
            PathOut po = trace_path(&sc, cam_pos, rd, rng);
            acc = v3_add(acc, po.col);
            primary_hits += po.primary_hit;
            bvh_tests += po.bvh_tests;
            shadow_rays += po.shadow_rays;
            mis_evals += po.mis_evals;
            rng = po.rng;
        }
        Vec3 col = tonemap_gamma(v3_scale(acc, inv_spp));
        int64_t qr = to_q(col.x, 255.0);
        int64_t qg = to_q(col.y, 255.0);
        int64_t qb = to_q(col.z, 255.0);
        fnv = fnv_byte(fnv, (uint64_t)qr);
        fnv = fnv_byte(fnv, (uint64_t)qg);
        fnv = fnv_byte(fnv, (uint64_t)qb);
        r_sum += to_q(col.x, 10000.0);
        g_sum += to_q(col.y, 10000.0);
        b_sum += to_q(col.z, 10000.0);
    }

    int ok = (sc.n_nodes > 1 && primary_hits > 0 && bvh_tests > primary_hits &&
              shadow_rays > 0 && mis_evals > 0 && r_sum > 0 && g_sum > 0 && b_sum > 0)
                 ? 1
                 : 0;
    printf(
        "render_path_tracer_mis_ggx scale=%d width=%d height=%d spp=%d pixels=%d "
        "bvh_nodes=%d primary_hits=%lld bvh_tests=%lld shadow_rays=%lld mis_evals=%lld "
        "r_sum=%lld g_sum=%lld b_sum=%lld ok=%d checksum=%016llx\n",
        scale, width, height, spp, pixels, sc.n_nodes, (long long)primary_hits,
        (long long)bvh_tests, (long long)shadow_rays, (long long)mis_evals, (long long)r_sum,
        (long long)g_sum, (long long)b_sum, ok, (unsigned long long)fnv
    );
    return ok == 1 ? 0 : 1;
}
