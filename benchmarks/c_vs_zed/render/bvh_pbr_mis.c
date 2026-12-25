/*
 * BVH-Accelerated PBR Path Tracer with GGX Fresnel & Multiple Importance Sampling (MIS):
 *   - Procedural 60-primitive scene (2 emissive spherical area lights, 6 architectural AABBs,
 *     4 hero PBR spheres, 48 procedural orbital spheres & micro-AABBs)
 *   - 8-bin Surface Area Heuristic (SAH) flat BVH builder with median-split fallback
 *   - Iterative stack-based slab-AABB BVH traversal with near-child-first ordering
 *   - Exact 64-bit xorshift64* PRNG (split 32-bit limb arithmetic for overflow-free parity)
 *   - Cook-Torrance GGX microfacet specular + energy-conserving Lambertian diffuse BRDF
 *     with Schlick Fresnel and 1-sample lobe selection
 *   - Next-Event Estimation (NEE) toward spherical area lights with balance-heuristic MIS
 *     combined with BSDF indirect bounces (up to 4 bounces)
 *
 * Strict IEEE-754 double + hardware sqrt() only (zero libm trig/pow/exp) for
 * 100% bit-identical parity with benchmarks/c_vs_zed/render/bvh_pbr_mis.zed.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define N_PRIMS 60
#define N_LIGHTS 2
#define PRIM_STRIDE 16
#define MAX_NODES 128
#define SAH_BINS 8
#define MAX_BOUNCES 4
#define M32 0xffffffffULL
#define PI_D 3.14159265358979323846
#define INV_PI_D 0.31830988618379067154
#define TWO_PI_D 6.28318530717958647692
#define HALF_PI_D 1.57079632679489661923

typedef struct {
    double x, y, z;
} Vec3;

typedef struct {
    Vec3 mn, mx;
} Aabb;

typedef struct {
    int64_t hi, lo;
} Rng64;

typedef struct {
    int64_t axis, bin;
    double cost, cmin, inv_ext;
} SahBest;

typedef struct {
    double bb[MAX_NODES * 6];
    int64_t tr[MAX_NODES * 4];
    int64_t prim[N_PRIMS];
    int64_t node_count;
} Bvh;

typedef struct {
    Vec3 o, d, inv;
} Ray;

typedef struct {
    int64_t hit_prim;
    double hit_t;
    Vec3 n;
    int64_t nodes;
    int64_t tests;
} HitRec;

typedef struct {
    Vec3 c, s;
} Onb;

typedef struct {
    double c, s;
} SinCos;

typedef struct {
    Vec3 col;
    int64_t hits;
    int64_t nodes;
    int64_t shadow_rays;
} PathOut;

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
static inline double v3_len(Vec3 a) { return sqrt(v3_dot(a, a)); }
static inline Vec3 v3_norm(Vec3 a) {
    double l = v3_len(a);
    return l > 1.0e-12 ? v3_scale(a, 1.0 / l) : v3(0.0, 1.0, 0.0);
}
static inline Vec3 v3_min(Vec3 a, Vec3 b) {
    return v3(fmin2(a.x, b.x), fmin2(a.y, b.y), fmin2(a.z, b.z));
}
static inline Vec3 v3_max(Vec3 a, Vec3 b) {
    return v3(fmax2(a.x, b.x), fmax2(a.y, b.y), fmax2(a.z, b.z));
}

static inline Aabb aabb_empty(void) {
    Aabb b = {v3(1.0e30, 1.0e30, 1.0e30), v3(-1.0e30, -1.0e30, -1.0e30)};
    return b;
}
static inline Aabb aabb_union(Aabb a, Aabb b) {
    Aabb r = {v3_min(a.mn, b.mn), v3_max(a.mx, b.mx)};
    return r;
}
static inline double aabb_area(Aabb b) {
    double dx = fmax2(0.0, b.mx.x - b.mn.x);
    double dy = fmax2(0.0, b.mx.y - b.mn.y);
    double dz = fmax2(0.0, b.mx.z - b.mn.z);
    return 2.0 * (dx * dy + dy * dz + dz * dx);
}

/* Deterministic range-reduced Taylor sincos for angle = 2*pi*u, u in [0, 1). */
static SinCos sincos_unit(double u) {
    double q = u * 4.0;
    int64_t quad = (int64_t)q;
    double frac = q - (double)quad;
    double t = (frac - 0.5) * HALF_PI_D;
    double t2 = t * t;
    double st = t * (1.0 + t2 * (-1.0 / 6.0 + t2 * (1.0 / 120.0 + t2 * (-1.0 / 5040.0 + t2 * (1.0 / 362880.0)))));
    double ct = 1.0 + t2 * (-0.5 + t2 * (1.0 / 24.0 + t2 * (-1.0 / 720.0 + t2 * (1.0 / 40320.0))));
    /* Rotate by +pi/4 to map t in [-pi/4, pi/4] to frac*pi/2 in [0, pi/2]. */
    double inv_s2 = 0.70710678118654752440;
    double c0 = (ct - st) * inv_s2;
    double s0 = (st + ct) * inv_s2;
    double inv_l = 1.0 / sqrt(c0 * c0 + s0 * s0);
    double c1 = c0 * inv_l;
    double s1 = s0 * inv_l;
    int64_t qm = quad & 3;
    SinCos out;
    if (qm == 0) {
        out.c = c1;
        out.s = s1;
    } else if (qm == 1) {
        out.c = -s1;
        out.s = c1;
    } else if (qm == 2) {
        out.c = -c1;
        out.s = -s1;
    } else {
        out.c = s1;
        out.s = -c1;
    }
    return out;
}

/* Exact 64-bit xorshift64* using 32-bit unsigned limbs (zero signed overflow). */
static inline Rng64 rng_shr(Rng64 r, int64_t k) {
    int64_t nhi = (int64_t)(((uint64_t)r.hi) >> k);
    int64_t nlo = (int64_t)((((uint64_t)r.lo) >> k) | ((((uint64_t)r.hi) << (32 - k)) & M32));
    Rng64 out = {nhi, nlo};
    return out;
}

static inline Rng64 rng_shl(Rng64 r, int64_t k) {
    int64_t nhi = (int64_t)(((((uint64_t)r.hi) << k) & M32) | (((uint64_t)r.lo) >> (32 - k)));
    int64_t nlo = (int64_t)((((uint64_t)r.lo) << k) & M32);
    Rng64 out = {nhi, nlo};
    return out;
}

static inline Rng64 rng_next(Rng64 r) {
    Rng64 s1 = rng_shr(r, 12);
    Rng64 x1 = {r.hi ^ s1.hi, r.lo ^ s1.lo};
    Rng64 s2 = rng_shl(x1, 25);
    Rng64 x2 = {x1.hi ^ s2.hi, x1.lo ^ s2.lo};
    Rng64 s3 = rng_shr(x2, 27);
    Rng64 x3 = {x2.hi ^ s3.hi, x2.lo ^ s3.lo};
    return x3;
}

static inline double rng_unit(Rng64 r) {
    /* Multiply by xorshift64* constant 0x2545F4914F6CDD1D using 16-bit limbs. */
    int64_t xlo_lo = r.lo & 65535;
    int64_t xlo_hi = r.lo >> 16;
    int64_t xhi_lo = r.hi & 65535;
    int64_t xhi_hi = r.hi >> 16;
    int64_t klo_lo = 56605;
    int64_t klo_hi = 20332;
    int64_t khi_lo = 62609;
    int64_t khi_hi = 9541;
    int64_t p0 = xlo_lo * klo_lo;
    int64_t p1 = xlo_lo * klo_hi + xlo_hi * klo_lo + (p0 >> 16);
    int64_t p2 = xlo_hi * klo_hi + (p1 >> 16);
    int64_t out_lo = (p0 & 65535) | ((p1 & 65535) << 16);
    int64_t c1 = xhi_lo * klo_lo + (((xhi_lo * klo_hi + xhi_hi * klo_lo) & 65535) << 16);
    int64_t c2 = xlo_lo * khi_lo + (((xlo_lo * khi_hi + xlo_hi * khi_lo) & 65535) << 16);
    int64_t out_hi = (p2 + c1 + c2) & (int64_t)M32;
    int64_t top21 = out_lo >> 11;
    return ((double)out_hi * 2097152.0 + (double)top21) * (1.0 / 9007199254740992.0);
}

static void set_prim(
    double *prims, int64_t idx, double kind,
    double px, double py, double pz, double rx, double ry, double rz,
    double ar, double ag, double ab, double met, double rgh,
    double er, double eg, double eb, double is_light
) {
    int64_t o = idx * PRIM_STRIDE;
    prims[o + 0] = kind;
    prims[o + 1] = px;
    prims[o + 2] = py;
    prims[o + 3] = pz;
    prims[o + 4] = rx;
    prims[o + 5] = ry;
    prims[o + 6] = rz;
    prims[o + 7] = ar;
    prims[o + 8] = ag;
    prims[o + 9] = ab;
    prims[o + 10] = met;
    prims[o + 11] = rgh;
    prims[o + 12] = er;
    prims[o + 13] = eg;
    prims[o + 14] = eb;
    prims[o + 15] = is_light;
}

static void build_scene(double *prims) {
    /* 2 emissive spherical area lights */
    set_prim(prims, 0, 0.0, -1.6, 4.2, 1.2, 0.85, 0.85, 0.85, 0.0, 0.0, 0.0, 0.0, 1.0, 18.0, 15.5, 11.5, 1.0);
    set_prim(prims, 1, 0.0, 2.8, 3.1, 2.0, 0.65, 0.65, 0.65, 0.0, 0.0, 0.0, 0.0, 1.0, 9.0, 13.0, 19.0, 1.0);
    /* 6 AABB studio room & display primitives */
    set_prim(prims, 2, 1.0, 0.0, -0.20, 0.0, 7.0, 0.20, 7.0, 0.68, 0.65, 0.60, 0.05, 0.72, 0.0, 0.0, 0.0, 0.0);
    set_prim(prims, 3, 1.0, 0.0, 3.25, -5.0, 7.0, 3.25, 0.20, 0.56, 0.60, 0.66, 0.0, 0.85, 0.0, 0.0, 0.0, 0.0);
    set_prim(prims, 4, 1.0, -5.0, 3.25, 0.0, 0.20, 3.25, 5.0, 0.74, 0.24, 0.18, 0.0, 0.78, 0.0, 0.0, 0.0, 0.0);
    set_prim(prims, 5, 1.0, 5.0, 3.25, 0.0, 0.20, 3.25, 5.0, 0.16, 0.56, 0.52, 0.0, 0.78, 0.0, 0.0, 0.0, 0.0);
    set_prim(prims, 6, 1.0, 0.0, 0.275, -0.2, 1.1, 0.275, 1.1, 0.24, 0.26, 0.30, 0.35, 0.32, 0.0, 0.0, 0.0, 0.0);
    set_prim(prims, 7, 1.0, 2.25, 0.925, -1.9, 0.50, 0.925, 0.50, 0.88, 0.70, 0.32, 0.92, 0.22, 0.0, 0.0, 0.0, 0.0);
    /* 4 hero PBR spheres */
    set_prim(prims, 8, 0.0, 0.0, 1.25, -0.2, 0.70, 0.70, 0.70, 0.94, 0.95, 0.97, 0.98, 0.08, 0.0, 0.0, 0.0, 0.0);
    set_prim(prims, 9, 0.0, -1.65, 0.62, 0.45, 0.62, 0.62, 0.62, 0.92, 0.52, 0.36, 0.88, 0.26, 0.0, 0.0, 0.0, 0.0);
    set_prim(prims, 10, 0.0, 1.55, 0.55, 0.55, 0.55, 0.55, 0.55, 0.18, 0.34, 0.84, 0.10, 0.16, 0.0, 0.0, 0.0, 0.0);
    set_prim(prims, 11, 0.0, -0.95, 0.48, -2.15, 0.48, 0.48, 0.48, 0.18, 0.72, 0.36, 0.25, 0.38, 0.0, 0.0, 0.0, 0.0);
    /* 48 procedural orbital spheres & micro-AABBs */
    for (int64_t k = 0; k < 48; k++) {
        int64_t tier = k / 16;
        int64_t slot = k - tier * 16;
        double u = ((double)slot + 0.35 * (double)tier) / 16.0;
        SinCos sc = sincos_unit(u);
        double ring_r = 2.05 + 0.85 * (double)tier;
        double px = sc.c * ring_r;
        double pz = -0.35 + sc.s * ring_r;
        double rad = 0.18 + 0.04 * (double)(k % 4);
        double py = rad + 0.55 * (double)tier;
        double kind = (k % 3 == 2) ? 1.0 : 0.0;
        double ar = 0.22 + 0.70 * ((double)((k * 7 + 3) % 11) / 10.0);
        double ag = 0.22 + 0.70 * ((double)((k * 5 + 1) % 11) / 10.0);
        double ab = 0.22 + 0.70 * ((double)((k * 3 + 5) % 11) / 10.0);
        double met = (k % 2 == 0) ? 0.85 : 0.08;
        double rgh = 0.12 + 0.68 * ((double)((k * 13 + 2) % 17) / 16.0);
        double hy = (kind > 0.5) ? rad * 1.15 : rad;
        set_prim(prims, 12 + k, kind, px, py, pz, rad, hy, rad, ar, ag, ab, met, rgh, 0.0, 0.0, 0.0, 0.0);
    }
}

static inline Aabb prim_aabb(const double *prims, int64_t p) {
    int64_t o = p * PRIM_STRIDE;
    double px = prims[o + 1], py = prims[o + 2], pz = prims[o + 3];
    double rx = prims[o + 4], ry = prims[o + 5], rz = prims[o + 6];
    Aabb b = {v3(px - rx, py - ry, pz - rz), v3(px + rx, py + ry, pz + rz)};
    return b;
}

static inline double prim_centroid(const double *prims, int64_t p, int64_t axis) {
    return prims[p * PRIM_STRIDE + 1 + axis];
}

static inline int64_t bin_idx(double c, double cmin, double inv_ext) {
    int64_t b = (int64_t)((c - cmin) * inv_ext * (double)SAH_BINS);
    if (b < 0) return 0;
    if (b >= SAH_BINS) return SAH_BINS - 1;
    return b;
}

static SahBest eval_sah_axis(
    const double *prims, const int64_t *prim, int64_t st_i, int64_t cnt,
    int64_t axis, double cmin, double cmax, SahBest best
) {
    double ext = cmax - cmin;
    if (ext < 1.0e-7) return best;
    double inv_ext = 1.0 / ext;
    int64_t bcnt[SAH_BINS];
    Aabb bnds[SAH_BINS];
    for (int64_t i = 0; i < SAH_BINS; i++) {
        bcnt[i] = 0;
        bnds[i] = aabb_empty();
    }
    for (int64_t k = 0; k < cnt; k++) {
        int64_t p = prim[st_i + k];
        int64_t bi = bin_idx(prim_centroid(prims, p, axis), cmin, inv_ext);
        bcnt[bi] += 1;
        bnds[bi] = aabb_union(bnds[bi], prim_aabb(prims, p));
    }
    double larea[SAH_BINS];
    int64_t lsum[SAH_BINS];
    Aabb cur = aabb_empty();
    int64_t acc = 0;
    for (int64_t i = 0; i < SAH_BINS - 1; i++) {
        cur = aabb_union(cur, bnds[i]);
        acc += bcnt[i];
        larea[i] = aabb_area(cur);
        lsum[i] = acc;
    }
    cur = aabb_empty();
    acc = 0;
    for (int64_t i = SAH_BINS - 1; i >= 1; i--) {
        cur = aabb_union(cur, bnds[i]);
        acc += bcnt[i];
        int64_t lc = lsum[i - 1];
        if (lc > 0 && acc > 0) {
            double cost = larea[i - 1] * (double)lc + aabb_area(cur) * (double)acc;
            if (cost < best.cost) {
                best.axis = axis;
                best.bin = i - 1;
                best.cost = cost;
                best.cmin = cmin;
                best.inv_ext = inv_ext;
            }
        }
    }
    return best;
}

static int64_t partition_prims(
    const double *prims, int64_t *prim, int64_t st_i, int64_t cnt, SahBest s
) {
    if (s.axis < 0) return cnt / 2;
    int64_t i = st_i;
    int64_t j = st_i + cnt - 1;
    while (i <= j) {
        int64_t p = prim[i];
        if (bin_idx(prim_centroid(prims, p, s.axis), s.cmin, s.inv_ext) <= s.bin) {
            i++;
        } else {
            prim[i] = prim[j];
            prim[j] = p;
            j--;
        }
    }
    int64_t lcnt = i - st_i;
    return (lcnt <= 0 || lcnt >= cnt) ? (cnt / 2) : lcnt;
}

static void build_bvh(const double *prims, Bvh *bvh) {
    for (int64_t i = 0; i < N_PRIMS; i++) bvh->prim[i] = i;
    int64_t sn[64], ss[64], sc[64];
    sn[0] = 0;
    ss[0] = 0;
    sc[0] = N_PRIMS;
    int64_t sp = 1;
    int64_t ncnt = 1;
    while (sp > 0) {
        sp--;
        int64_t nid = sn[sp];
        int64_t st_i = ss[sp];
        int64_t cnt = sc[sp];
        Aabb nb = aabb_empty();
        Aabb cb = aabb_empty();
        for (int64_t k = 0; k < cnt; k++) {
            int64_t p = bvh->prim[st_i + k];
            int64_t po = p * PRIM_STRIDE;
            Vec3 c = v3(prims[po + 1], prims[po + 2], prims[po + 3]);
            nb = aabb_union(nb, prim_aabb(prims, p));
            cb.mn = v3_min(cb.mn, c);
            cb.mx = v3_max(cb.mx, c);
        }
        int64_t bo = nid * 6;
        int64_t to = nid * 4;
        bvh->bb[bo + 0] = nb.mn.x;
        bvh->bb[bo + 1] = nb.mn.y;
        bvh->bb[bo + 2] = nb.mn.z;
        bvh->bb[bo + 3] = nb.mx.x;
        bvh->bb[bo + 4] = nb.mx.y;
        bvh->bb[bo + 5] = nb.mx.z;
        if (cnt <= 2 || ncnt + 2 > MAX_NODES) {
            bvh->tr[to + 0] = -1;
            bvh->tr[to + 1] = -1;
            bvh->tr[to + 2] = st_i;
            bvh->tr[to + 3] = cnt;
        } else {
            SahBest s = {-1, 0, 1.0e30, 0.0, 0.0};
            s = eval_sah_axis(prims, bvh->prim, st_i, cnt, 0, cb.mn.x, cb.mx.x, s);
            s = eval_sah_axis(prims, bvh->prim, st_i, cnt, 1, cb.mn.y, cb.mx.y, s);
            s = eval_sah_axis(prims, bvh->prim, st_i, cnt, 2, cb.mn.z, cb.mx.z, s);
            int64_t lcnt = partition_prims(prims, bvh->prim, st_i, cnt, s);
            int64_t lid = ncnt;
            int64_t rid = ncnt + 1;
            ncnt += 2;
            bvh->tr[to + 0] = lid;
            bvh->tr[to + 1] = rid;
            bvh->tr[to + 2] = st_i;
            bvh->tr[to + 3] = 0;
            sn[sp] = rid;
            ss[sp] = st_i + lcnt;
            sc[sp] = cnt - lcnt;
            sn[sp + 1] = lid;
            ss[sp + 1] = st_i;
            sc[sp + 1] = lcnt;
            sp += 2;
        }
    }
    bvh->node_count = ncnt;
}

static inline double safe_inv(double d) {
    if (fabs_d(d) < 1.0e-12) return d < 0.0 ? -1.0e12 : 1.0e12;
    return 1.0 / d;
}

static inline Ray make_ray(Vec3 o, Vec3 d) {
    Ray r = {o, d, v3(safe_inv(d.x), safe_inv(d.y), safe_inv(d.z))};
    return r;
}

static inline double slab_t(const double *bb, int64_t nid, Ray ray, double tmax) {
    int64_t bo = nid * 6;
    double tx1 = (bb[bo + 0] - ray.o.x) * ray.inv.x;
    double tx2 = (bb[bo + 3] - ray.o.x) * ray.inv.x;
    double tmin = fmin2(tx1, tx2);
    double tmax2 = fmax2(tx1, tx2);
    double ty1 = (bb[bo + 1] - ray.o.y) * ray.inv.y;
    double ty2 = (bb[bo + 4] - ray.o.y) * ray.inv.y;
    tmin = fmax2(tmin, fmin2(ty1, ty2));
    tmax2 = fmin2(tmax2, fmax2(ty1, ty2));
    double tz1 = (bb[bo + 2] - ray.o.z) * ray.inv.z;
    double tz2 = (bb[bo + 5] - ray.o.z) * ray.inv.z;
    tmin = fmax2(tmin, fmin2(tz1, tz2));
    tmax2 = fmin2(tmax2, fmax2(tz1, tz2));
    if (tmax2 >= fmax2(tmin, 0.0) && tmin < tmax) return fmax2(tmin, 0.0);
    return 1.0e30;
}

static HitRec intersect_prim(const double *prims, int64_t p, Ray ray, HitRec best) {
    int64_t o = p * PRIM_STRIDE;
    double kind = prims[o + 0];
    double px = prims[o + 1], py = prims[o + 2], pz = prims[o + 3];
    double rx = prims[o + 4], ry = prims[o + 5], rz = prims[o + 6];
    if (kind < 0.5) {
        Vec3 oc = v3(ray.o.x - px, ray.o.y - py, ray.o.z - pz);
        double b = v3_dot(oc, ray.d);
        double c = v3_dot(oc, oc) - rx * rx;
        double disc = b * b - c;
        if (disc > 0.0) {
            double sd = sqrt(disc);
            double t = -b - sd;
            if (t <= 1.0e-4) t = -b + sd;
            if (t > 1.0e-4 && t < best.hit_t) {
                Vec3 hp = v3_add(ray.o, v3_scale(ray.d, t));
                Vec3 n = v3_scale(v3(hp.x - px, hp.y - py, hp.z - pz), 1.0 / rx);
                if (v3_dot(n, ray.d) > 0.0) n = v3_scale(n, -1.0);
                best.hit_prim = p;
                best.hit_t = t;
                best.n = n;
            }
        }
    } else {
        double tx1 = (px - rx - ray.o.x) * ray.inv.x;
        double tx2 = (px + rx - ray.o.x) * ray.inv.x;
        double tmin = fmin2(tx1, tx2);
        double tmax = fmax2(tx1, tx2);
        double ty1 = (py - ry - ray.o.y) * ray.inv.y;
        double ty2 = (py + ry - ray.o.y) * ray.inv.y;
        tmin = fmax2(tmin, fmin2(ty1, ty2));
        tmax = fmin2(tmax, fmax2(ty1, ty2));
        double tz1 = (pz - rz - ray.o.z) * ray.inv.z;
        double tz2 = (pz + rz - ray.o.z) * ray.inv.z;
        tmin = fmax2(tmin, fmin2(tz1, tz2));
        tmax = fmin2(tmax, fmax2(tz1, tz2));
        if (tmax >= tmin) {
            double t = tmin > 1.0e-4 ? tmin : tmax;
            if (t > 1.0e-4 && t < best.hit_t) {
                Vec3 hp = v3_add(ray.o, v3_scale(ray.d, t));
                double dx = fabs_d(hp.x - px) / rx;
                double dy = fabs_d(hp.y - py) / ry;
                double dz = fabs_d(hp.z - pz) / rz;
                Vec3 n;
                if (dx >= dy && dx >= dz) {
                    n = v3(hp.x > px ? 1.0 : -1.0, 0.0, 0.0);
                } else if (dy >= dz) {
                    n = v3(0.0, hp.y > py ? 1.0 : -1.0, 0.0);
                } else {
                    n = v3(0.0, 0.0, hp.z > pz ? 1.0 : -1.0);
                }
                if (v3_dot(n, ray.d) > 0.0) n = v3_scale(n, -1.0);
                best.hit_prim = p;
                best.hit_t = t;
                best.n = n;
            }
        }
    }
    return best;
}

static HitRec trace_bvh(const double *prims, const Bvh *bvh, Ray ray, double max_t) {
    HitRec best = {-1, max_t, v3(0.0, 1.0, 0.0), 0, 0};
    if (slab_t(bvh->bb, 0, ray, max_t) >= max_t) return best;
    int64_t stk[64];
    stk[0] = 0;
    int64_t sp = 1;
    while (sp > 0) {
        sp--;
        int64_t nid = stk[sp];
        best.nodes += 1;
        int64_t to = nid * 4;
        int64_t cnt = bvh->tr[to + 3];
        if (cnt > 0) {
            int64_t st_i = bvh->tr[to + 2];
            for (int64_t k = 0; k < cnt; k++) {
                best.tests += 1;
                best = intersect_prim(prims, bvh->prim[st_i + k], ray, best);
            }
        } else {
            int64_t lid = bvh->tr[to + 0];
            int64_t rid = bvh->tr[to + 1];
            double tl = slab_t(bvh->bb, lid, ray, best.hit_t);
            double tr = slab_t(bvh->bb, rid, ray, best.hit_t);
            if (tl < best.hit_t && tr < best.hit_t) {
                if (tl < tr) {
                    stk[sp] = rid;
                    stk[sp + 1] = lid;
                } else {
                    stk[sp] = lid;
                    stk[sp + 1] = rid;
                }
                sp += 2;
            } else if (tl < best.hit_t) {
                stk[sp] = lid;
                sp += 1;
            } else if (tr < best.hit_t) {
                stk[sp] = rid;
                sp += 1;
            }
        }
    }
    return best;
}

static inline Onb make_onb(Vec3 n) {
    Vec3 up = fabs_d(n.y) < 0.99 ? v3(0.0, 1.0, 0.0) : v3(1.0, 0.0, 0.0);
    Vec3 t = v3_norm(v3_cross(up, n));
    Vec3 b = v3_cross(n, t);
    Onb o = {t, b};
    return o;
}

static inline Vec3 to_world(Onb onb, Vec3 n, double lx, double ly, double lz) {
    return v3_add(v3_add(v3_scale(onb.c, lx), v3_scale(onb.s, ly)), v3_scale(n, lz));
}

/* GGX NDF, Smith G1/G, Schlick Fresnel, combined BSDF + PDF */
static inline double ggx_d(double ndh, double a2) {
    double d = ndh * ndh * (a2 - 1.0) + 1.0;
    return a2 / (PI_D * d * d + 1.0e-12);
}

static inline double ggx_g1(double ndx, double a2) {
    return (2.0 * ndx) / (ndx + sqrt(a2 + (1.0 - a2) * ndx * ndx) + 1.0e-12);
}

static inline Vec3 fresnel_schlick(double vdh, Vec3 f0) {
    double t = pow5(clamp01(1.0 - vdh));
    return v3(f0.x + (1.0 - f0.x) * t, f0.y + (1.0 - f0.y) * t, f0.z + (1.0 - f0.z) * t);
}

static inline double spec_prob(double met, double rgh) {
    return clamp_d(0.15 + 0.70 * met + 0.15 * (1.0 - rgh), 0.15, 0.90);
}

static Vec3 eval_bsdf(Vec3 n, Vec3 v, Vec3 l, Vec3 alb, double met, double rgh) {
    double ndv = v3_dot(n, v);
    double ndl = v3_dot(n, l);
    if (ndv <= 1.0e-5 || ndl <= 1.0e-5) return v3(0.0, 0.0, 0.0);
    Vec3 h = v3_norm(v3_add(v, l));
    double ndh = fmax2(0.0, v3_dot(n, h));
    double vdh = fmax2(0.0, v3_dot(v, h));
    double a = fmax2(0.04, rgh * rgh);
    double a2 = a * a;
    Vec3 f0 = v3(0.04 + (alb.x - 0.04) * met, 0.04 + (alb.y - 0.04) * met, 0.04 + (alb.z - 0.04) * met);
    Vec3 f = fresnel_schlick(vdh, f0);
    double d = ggx_d(ndh, a2);
    double g = ggx_g1(ndv, a2) * ggx_g1(ndl, a2);
    double denom = 4.0 * ndv * ndl + 1.0e-12;
    Vec3 spec = v3_scale(f, (d * g) / denom);
    Vec3 kd = v3((1.0 - f.x) * (1.0 - met), (1.0 - f.y) * (1.0 - met), (1.0 - f.z) * (1.0 - met));
    Vec3 diff = v3_scale(v3_mul(kd, alb), INV_PI_D);
    return v3_add(diff, spec);
}

static double eval_bsdf_pdf(Vec3 n, Vec3 v, Vec3 l, double met, double rgh) {
    double ndv = v3_dot(n, v);
    double ndl = v3_dot(n, l);
    if (ndv <= 1.0e-5 || ndl <= 1.0e-5) return 0.0;
    Vec3 h = v3_norm(v3_add(v, l));
    double ndh = fmax2(0.0, v3_dot(n, h));
    double vdh = fmax2(1.0e-6, v3_dot(v, h));
    double a = fmax2(0.04, rgh * rgh);
    double a2 = a * a;
    double ps = spec_prob(met, rgh);
    double pdf_spec = (ggx_d(ndh, a2) * ndh) / (4.0 * vdh);
    double pdf_diff = ndl * INV_PI_D;
    return ps * pdf_spec + (1.0 - ps) * pdf_diff;
}

static inline double light_solid_angle_pdf(const double *prims, int64_t lidx, Vec3 p) {
    int64_t o = lidx * PRIM_STRIDE;
    Vec3 lc = v3(prims[o + 1], prims[o + 2], prims[o + 3]);
    double lr = prims[o + 4];
    Vec3 to_l = v3_sub(lc, p);
    double d2 = v3_dot(to_l, to_l);
    double sin2 = (lr * lr) / fmax2(d2, lr * lr + 1.0e-6);
    double cos_max = sqrt(fmax2(0.0, 1.0 - sin2));
    double omega = TWO_PI_D * fmax2(1.0e-7, 1.0 - cos_max);
    return (1.0 / (double)N_LIGHTS) / omega;
}

static PathOut trace_path(const double *prims, const Bvh *bvh, Vec3 ro, Vec3 rd, Rng64 rng) {
    Vec3 rad = v3(0.0, 0.0, 0.0);
    Vec3 thr = v3(1.0, 1.0, 1.0);
    double prev_pdf = 0.0;
    int64_t hits = 0;
    int64_t nodes = 0;
    int64_t shadow_rays = 0;
    for (int64_t bounce = 0; bounce < MAX_BOUNCES; bounce++) {
        HitRec h = trace_bvh(prims, bvh, make_ray(ro, rd), 1.0e30);
        nodes += h.nodes;
        if (h.hit_prim < 0) {
            double sky_t = clamp01(0.5 * (rd.y + 1.0));
            Vec3 sky = v3(0.04 + 0.06 * sky_t, 0.05 + 0.09 * sky_t, 0.08 + 0.14 * sky_t);
            rad = v3_add(rad, v3_mul(thr, sky));
            break;
        }
        hits += 1;
        int64_t po = h.hit_prim * PRIM_STRIDE;
        Vec3 hp = v3_add(ro, v3_scale(rd, h.hit_t));
        Vec3 n = h.n;
        Vec3 v = v3_scale(rd, -1.0);
        double is_light = prims[po + 15];
        if (is_light > 0.5) {
            Vec3 le = v3(prims[po + 12], prims[po + 13], prims[po + 14]);
            double w = 1.0;
            if (bounce > 0 && prev_pdf > 0.0) {
                double pdf_l = light_solid_angle_pdf(prims, h.hit_prim, ro);
                w = prev_pdf / (prev_pdf + pdf_l);
            }
            rad = v3_add(rad, v3_scale(v3_mul(thr, le), w));
            break;
        }
        Vec3 alb = v3(prims[po + 7], prims[po + 8], prims[po + 9]);
        double met = prims[po + 10];
        double rgh = prims[po + 11];
        Vec3 orig = v3_add(hp, v3_scale(n, 2.0e-4));
        /* Next-Event Estimation (NEE) with balance-heuristic MIS */
        rng = rng_next(rng);
        double u_sel = rng_unit(rng);
        int64_t lidx = u_sel < 0.5 ? 0 : 1;
        rng = rng_next(rng);
        double u1 = rng_unit(rng);
        rng = rng_next(rng);
        double u2 = rng_unit(rng);
        int64_t lo = lidx * PRIM_STRIDE;
        Vec3 lc = v3(prims[lo + 1], prims[lo + 2], prims[lo + 3]);
        double lr = prims[lo + 4];
        Vec3 to_l = v3_sub(lc, orig);
        double d2 = v3_dot(to_l, to_l);
        double dist = sqrt(d2);
        Vec3 l_axis = v3_scale(to_l, 1.0 / fmax2(dist, 1.0e-9));
        double sin2 = (lr * lr) / fmax2(d2, lr * lr + 1.0e-6);
        double cos_max = sqrt(fmax2(0.0, 1.0 - sin2));
        double cos_t = 1.0 - u1 * (1.0 - cos_max);
        double sin_t = sqrt(fmax2(0.0, 1.0 - cos_t * cos_t));
        SinCos sc_l = sincos_unit(u2);
        Onb lonb = make_onb(l_axis);
        Vec3 ldir = v3_norm(to_world(lonb, l_axis, sc_l.c * sin_t, sc_l.s * sin_t, cos_t));
        double ndl = v3_dot(n, ldir);
        if (ndl > 1.0e-5) {
            shadow_rays += 1;
            HitRec sh = trace_bvh(prims, bvh, make_ray(orig, ldir), dist + lr);
            nodes += sh.nodes;
            if (sh.hit_prim == lidx) {
                double pdf_l = (1.0 / (double)N_LIGHTS) / (TWO_PI_D * fmax2(1.0e-7, 1.0 - cos_max));
                double pdf_b = eval_bsdf_pdf(n, v, ldir, met, rgh);
                double w_nee = pdf_l / (pdf_l + pdf_b + 1.0e-12);
                Vec3 f = eval_bsdf(n, v, ldir, alb, met, rgh);
                Vec3 le = v3(prims[lo + 12], prims[lo + 13], prims[lo + 14]);
                rad = v3_add(rad, v3_scale(v3_mul(thr, v3_mul(le, f)), (ndl * w_nee) / pdf_l));
            }
        }
        /* BSDF importance sampling for indirect bounce */
        rng = rng_next(rng);
        double u_lobe = rng_unit(rng);
        rng = rng_next(rng);
        double bu1 = rng_unit(rng);
        rng = rng_next(rng);
        double bu2 = rng_unit(rng);
        double ps = spec_prob(met, rgh);
        Onb sonb = make_onb(n);
        SinCos sc_b = sincos_unit(bu2);
        Vec3 new_dir;
        if (u_lobe < ps) {
            double a = fmax2(0.04, rgh * rgh);
            double a2 = a * a;
            double ct = sqrt((1.0 - bu1) / (1.0 + (a2 - 1.0) * bu1));
            double st = sqrt(fmax2(0.0, 1.0 - ct * ct));
            Vec3 hvec = v3_norm(to_world(sonb, n, sc_b.c * st, sc_b.s * st, ct));
            double vdh = v3_dot(v, hvec);
            new_dir = v3_norm(v3_sub(v3_scale(hvec, 2.0 * vdh), v));
        } else {
            double ct = sqrt(bu1);
            double st = sqrt(fmax2(0.0, 1.0 - bu1));
            new_dir = v3_norm(to_world(sonb, n, sc_b.c * st, sc_b.s * st, ct));
        }
        double b_ndl = v3_dot(n, new_dir);
        if (b_ndl <= 1.0e-5) break;
        double pdf_b = eval_bsdf_pdf(n, v, new_dir, met, rgh);
        if (pdf_b <= 1.0e-6) break;
        Vec3 f = eval_bsdf(n, v, new_dir, alb, met, rgh);
        thr = v3_scale(v3_mul(thr, f), b_ndl / pdf_b);
        double max_c = fmax2(thr.x, fmax2(thr.y, thr.z));
        if (max_c < 1.0e-4) break;
        if (max_c > 8.0) thr = v3_scale(thr, 8.0 / max_c);
        prev_pdf = pdf_b;
        ro = orig;
        rd = new_dir;
    }
    PathOut out = {rad, hits, nodes, shadow_rays};
    return out;
}

static inline void fnv_byte(int64_t *hi, int64_t *lo, int64_t b) {
    int64_t xlo = (*lo) ^ (b & 255);
    int64_t plo = xlo * 435;
    int64_t nhi = ((*hi) * 435 + (plo >> 32) + ((xlo & 16777215) << 8)) & (int64_t)M32;
    *hi = nhi;
    *lo = plo & (int64_t)M32;
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (int64_t i = 0; s[i]; i++) {
        if (s[i] < '0' || s[i] > '9') return def_val;
        acc = acc * 10 + (int64_t)(s[i] - '0');
        if (acc > 1000000) return def_val;
    }
    return acc > 0 ? acc : def_val;
}

static inline int64_t to_q(double x, double scale_f) {
    return (int64_t)(x * scale_f + 0.5);
}

int main(int argc, char **argv) {
    int64_t scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    double prims[N_PRIMS * PRIM_STRIDE];
    Bvh bvh;
    build_scene(prims);
    build_bvh(prims, &bvh);

    int64_t width = 64;
    int64_t height = 48;
    int64_t spp = 4 * scale;
    int64_t pixels = width * height;
    double inv_w = 1.0 / (double)width;
    double inv_h = 1.0 / (double)height;
    double inv_spp = 1.0 / (double)spp;
    double aspect = 4.0 / 3.0;
    Vec3 cam_pos = v3(0.25, 1.85, 4.35);
    Vec3 cam_tgt = v3(0.0, 0.85, -0.35);
    Vec3 cw = v3_norm(v3_sub(cam_tgt, cam_pos));
    Vec3 cu = v3_norm(v3_cross(cw, v3(0.0, 1.0, 0.0)));
    Vec3 cv = v3_cross(cu, cw);

    int64_t total_hits = 0;
    int64_t total_nodes = 0;
    int64_t total_shadow = 0;
    int64_t r_sum = 0, g_sum = 0, b_sum = 0;
    int64_t fhi = 3421674724LL;
    int64_t flo = 2216829733LL;

    for (int64_t idx = 0; idx < pixels; idx++) {
        int64_t py = idx / width;
        int64_t px = idx - py * width;
        Rng64 rng;
        rng.hi = (int64_t)(((uint64_t)(idx * 2654435761LL + 1013904223LL)) & M32);
        rng.lo = (int64_t)(((uint64_t)(idx * 1664525LL + 374761393LL)) & M32);
        if (rng.hi == 0 && rng.lo == 0) rng.lo = 1;
        Vec3 acc = v3(0.0, 0.0, 0.0);
        for (int64_t s = 0; s < spp; s++) {
            rng = rng_next(rng);
            double jx = rng_unit(rng);
            rng = rng_next(rng);
            double jy = rng_unit(rng);
            double v = 1.0 - 2.0 * (((double)py + jy) * inv_h);
            double u = (2.0 * (((double)px + jx) * inv_w) - 1.0) * aspect;
            Vec3 rd = v3_norm(v3_add(v3_add(v3_scale(cu, u), v3_scale(cv, v)), v3_scale(cw, 2.0)));
            rng = rng_next(rng);
            PathOut po = trace_path(prims, &bvh, cam_pos, rd, rng);
            acc = v3_add(acc, po.col);
            total_hits += po.hits;
            total_nodes += po.nodes;
            total_shadow += po.shadow_rays;
        }
        Vec3 avg = v3_scale(acc, inv_spp);
        double tr = sqrt(clamp01(avg.x / (avg.x + 1.0)));
        double tg = sqrt(clamp01(avg.y / (avg.y + 1.0)));
        double tb = sqrt(clamp01(avg.z / (avg.z + 1.0)));
        r_sum += to_q(tr, 10000.0);
        g_sum += to_q(tg, 10000.0);
        b_sum += to_q(tb, 10000.0);
        fnv_byte(&fhi, &flo, to_q(tr, 255.0));
        fnv_byte(&fhi, &flo, to_q(tg, 255.0));
        fnv_byte(&fhi, &flo, to_q(tb, 255.0));
    }

    printf(
        "bvh_pbr_mis scale=%lld bvh_nodes=%lld pixels=%lld spp=%lld hits=%lld "
        "shadow_rays=%lld bvh_visits=%lld r_sum=%lld g_sum=%lld b_sum=%lld fnv64=%08x%08x\n",
        (long long)scale, (long long)bvh.node_count, (long long)pixels, (long long)spp,
        (long long)total_hits, (long long)total_shadow, (long long)total_nodes,
        (long long)r_sum, (long long)g_sum, (long long)b_sum,
        (unsigned)fhi, (unsigned)flo
    );
    return 0;
}
