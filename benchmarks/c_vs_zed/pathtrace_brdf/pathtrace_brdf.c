/*
 * Monte Carlo Path Tracer with Flat-Array DFS Skip-Pointer BVH, Fresnel Glass/Mirror/Glossy/Diffuse
 * BRDFs, Malley Cosine-Weighted Importance Sampling, PCG32 RNG, and Extended Reinhard Tonemapping
 * (C99 Reference).
 *
 * Renders a 48x48 Cornell-box scene with 16 spheres at spp = scale * 4 (1x: 4 spp, 8x: 32 spp,
 * exact O(N) scaling) using strict IEEE-754 arithmetic (-ffp-contract=off) and hardware sqrt
 * only (zero libm trig/pow calls). Produces bit-identical rays, bounces, mean luminance e6,
 * tonemapped checksum, and 64-bit FNV-1a digest against Pure-Zed.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define IMG_W 48
#define IMG_H 48
#define NUM_SPHERES 16
#define MAX_BOUNCES 8
#define BVH_MAX_NODES 32

static const uint64_t PCG_MULT = 6364136223846793005ULL;
static const double INV_2P32 = 1.0 / 4294967296.0;
static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

typedef struct { double x, y, z; } Vec3;

typedef struct {
    double geo[NUM_SPHERES * 4];
    double mat_f[NUM_SPHERES * 7];
    int mat_t[NUM_SPHERES];
} Scene;

typedef struct {
    double bb[BVH_MAX_NODES * 6];
    int tr[BVH_MAX_NODES * 3]; /* [miss_next, prim_start, prim_count] */
    int prim[NUM_SPHERES];
    int node_count;
} Bvh;

typedef struct { int id; double t; } HitRec;
typedef struct { uint64_t state; uint64_t inc; } Pcg32;
typedef struct { double sx, sy, r2; } DiskSample;
typedef struct { Vec3 ro, rd, kr; } ScatterOut;
typedef struct { Vec3 rad; int64_t rays; int64_t bounces; } PathOut;
typedef struct { int64_t rays, bounces, lum_e6, tm_chk; uint64_t fnv64; } RenderStats;

static inline double fmin2(double a, double b) { return a < b ? a : b; }
static inline double fmax2(double a, double b) { return a > b ? a : b; }
static inline double clamp01(double x) { return x < 0.0 ? 0.0 : (x > 1.0 ? 1.0 : x); }

static inline double safe_inv(double d) {
    if (d >= 0.0 && d < 1.0e-12) return 1.0e12;
    if (d < 0.0 && d > -1.0e-12) return -1.0e12;
    return 1.0 / d;
}

static inline Vec3 v3(double x, double y, double z) { Vec3 r = {x, y, z}; return r; }
static inline Vec3 v3_add(Vec3 a, Vec3 b) { return v3(a.x + b.x, a.y + b.y, a.z + b.z); }
static inline Vec3 v3_scale(Vec3 a, double s) { return v3(a.x * s, a.y * s, a.z * s); }
static inline double v3_dot(Vec3 a, Vec3 b) { return a.x * b.x + a.y * b.y + a.z * b.z; }

static inline Vec3 v3_cross(Vec3 a, Vec3 b) {
    return v3(a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x);
}

static inline Vec3 v3_norm(Vec3 a) {
    double len = sqrt(v3_dot(a, a));
    return (len <= 1.0e-12) ? v3(0.0, 0.0, 0.0) : v3_scale(a, 1.0 / len);
}

static inline Vec3 onb_dir(Vec3 n, double sx, double sy, double sz) {
    double ax = n.x < 0.0 ? -n.x : n.x;
    Vec3 h = ax > 0.1 ? v3(0.0, 1.0, 0.0) : v3(1.0, 0.0, 0.0);
    Vec3 u = v3_norm(v3_cross(h, n));
    Vec3 v = v3_cross(n, u);
    return v3(u.x * sx + v.x * sy + n.x * sz,
              u.y * sx + v.y * sy + n.y * sz,
              u.z * sx + v.z * sy + n.z * sz);
}

static inline int to_u8(double x) {
    int q = (int)(sqrt(clamp01(x)) * 255.0 + 0.5);
    return q < 0 ? 0 : (q > 255 ? 255 : q);
}

static inline uint32_t pcg_next(Pcg32 *rng) {
    uint64_t old = rng->state;
    rng->state = old * PCG_MULT + rng->inc;
    uint32_t xs = (uint32_t)(((old >> 18u) ^ old) >> 27u);
    uint32_t rot = (uint32_t)(old >> 59u);
    return (xs >> rot) | (xs << ((-rot) & 31u));
}

static inline double pcg_unit(Pcg32 *rng) { return (double)pcg_next(rng) * INV_2P32; }

static inline Pcg32 pcg_seed(int pix) {
    Pcg32 rng;
    uint64_t inc = (uint64_t)(pix * 2 + 3);
    uint64_t init_lo = ((uint64_t)pix * 747796405ULL + 2891336453ULL) & 0xFFFFFFFFULL;
    rng.state = 0ULL;
    rng.inc = inc;
    (void)pcg_next(&rng);
    rng.state += init_lo;
    (void)pcg_next(&rng);
    return rng;
}

static inline uint64_t fnv64_byte(uint64_t h, int b) {
    return (h ^ (uint64_t)(b & 255)) * FNV64_PRIME;
}

static void init_scene(Scene *sc) {
    static const double GEO[NUM_SPHERES * 4] = {
        -1002.6,    0.0,   -4.5, 1000.0,  /* 0: left red wall */
         1002.6,    0.0,   -4.5, 1000.0,  /* 1: right green wall */
            0.0,    0.0, -1007.4, 1000.0, /* 2: back white wall */
            0.0,    0.0,  1002.8, 1000.0, /* 3: front dark wall */
            0.0, -1002.0,  -4.5, 1000.0,  /* 4: floor */
            0.0,  1002.2,  -4.5, 1000.0,  /* 5: ceiling */
            0.0,    2.85,  -4.6,    0.95, /* 6: emissive ceiling light */
          -1.35,   -1.15,  -5.35,   0.85, /* 7: pure mirror sphere */
           1.25,   -1.20,  -4.35,   0.80, /* 8: crown glass dielectric */
           0.05,   -1.35,  -6.10,   0.65, /* 9: glossy brushed gold */
           1.55,   -1.45,  -5.85,   0.55, /* 10: glossy copper metal */
          -0.95,   -1.52,  -3.45,   0.48, /* 11: flint glass dielectric */
          -0.10,   -1.55,  -4.25,   0.45, /* 12: lambertian terracotta */
          -1.85,   -1.58,  -4.10,   0.42, /* 13: lambertian cobalt */
          -0.10,   -0.77,  -4.25,   0.32, /* 14: lambertian cream top */
           1.75,   -1.62,  -3.15,   0.38  /* 15: glossy chrome accent */
    };
    static const double MAT_F[NUM_SPHERES * 7] = {
         0.0,  0.0,  0.0, 0.76, 0.18, 0.16, 0.0,
         0.0,  0.0,  0.0, 0.18, 0.68, 0.22, 0.0,
         0.0,  0.0,  0.0, 0.74, 0.73, 0.70, 0.0,
         0.0,  0.0,  0.0, 0.14, 0.14, 0.16, 0.0,
         0.0,  0.0,  0.0, 0.75, 0.74, 0.71, 0.0,
         0.0,  0.0,  0.0, 0.75, 0.74, 0.71, 0.0,
        14.0, 12.8, 10.8, 0.00, 0.00, 0.00, 0.0,
         0.0,  0.0,  0.0, 0.95, 0.96, 0.98, 0.0,
         0.0,  0.0,  0.0, 0.97, 0.99, 0.98, 1.50,
         0.0,  0.0,  0.0, 0.94, 0.76, 0.34, 0.14,
         0.0,  0.0,  0.0, 0.88, 0.52, 0.36, 0.24,
         0.0,  0.0,  0.0, 0.92, 0.97, 1.00, 1.65,
         0.0,  0.0,  0.0, 0.82, 0.42, 0.24, 0.0,
         0.0,  0.0,  0.0, 0.22, 0.44, 0.84, 0.0,
         0.0,  0.0,  0.0, 0.86, 0.82, 0.68, 0.0,
         0.0,  0.0,  0.0, 0.90, 0.92, 0.96, 0.06
    };
    static const int MAT_T[NUM_SPHERES] = {
        0, 0, 0, 0, 0, 0, 0, 1, 3, 2, 2, 3, 0, 0, 0, 2
    };
    for (int i = 0; i < NUM_SPHERES * 4; i++) sc->geo[i] = GEO[i];
    for (int i = 0; i < NUM_SPHERES * 7; i++) sc->mat_f[i] = MAT_F[i];
    for (int i = 0; i < NUM_SPHERES; i++) sc->mat_t[i] = MAT_T[i];
}

static int partition_spheres(const double *geo, int *prim, int st_i, int cnt, int ax, double mid) {
    int i = st_i, j = st_i + cnt - 1;
    while (i <= j) {
        int p = prim[i];
        if (geo[p * 4 + ax] < mid) {
            i++;
        } else {
            prim[i] = prim[j];
            prim[j] = p;
            j--;
        }
    }
    int lcnt = i - st_i;
    return (lcnt <= 0 || lcnt >= cnt) ? (cnt / 2) : lcnt;
}

static void build_node(const double *geo, Bvh *bvh, int st_i, int cnt) {
    int nid = bvh->node_count++;
    double mnx = 1.0e30, mny = 1.0e30, mnz = 1.0e30;
    double mxx = -1.0e30, mxy = -1.0e30, mxz = -1.0e30;
    double cmnx = 1.0e30, cmny = 1.0e30, cmnz = 1.0e30;
    double cmxx = -1.0e30, cmxy = -1.0e30, cmxz = -1.0e30;
    for (int k = 0; k < cnt; k++) {
        int p = bvh->prim[st_i + k];
        double cx = geo[p * 4], cy = geo[p * 4 + 1], cz = geo[p * 4 + 2], r = geo[p * 4 + 3];
        mnx = fmin2(mnx, cx - r); mny = fmin2(mny, cy - r); mnz = fmin2(mnz, cz - r);
        mxx = fmax2(mxx, cx + r); mxy = fmax2(mxy, cy + r); mxz = fmax2(mxz, cz + r);
        cmnx = fmin2(cmnx, cx); cmny = fmin2(cmny, cy); cmnz = fmin2(cmnz, cz);
        cmxx = fmax2(cmxx, cx); cmxy = fmax2(cmxy, cy); cmxz = fmax2(cmxz, cz);
    }
    int bo = nid * 6, to = nid * 3;
    bvh->bb[bo] = mnx; bvh->bb[bo + 1] = mny; bvh->bb[bo + 2] = mnz;
    bvh->bb[bo + 3] = mxx; bvh->bb[bo + 4] = mxy; bvh->bb[bo + 5] = mxz;
    if (cnt <= 2 || nid >= BVH_MAX_NODES - 2) {
        bvh->tr[to] = nid + 1;
        bvh->tr[to + 1] = st_i;
        bvh->tr[to + 2] = cnt;
        return;
    }
    double ex = cmxx - cmnx, ey = cmxy - cmny, ez = cmxz - cmnz;
    int ax = (ex >= ey && ex >= ez) ? 0 : ((ey >= ez) ? 1 : 2);
    double mid = (ax == 0) ? (0.5 * (cmnx + cmxx))
                           : ((ax == 1) ? (0.5 * (cmny + cmxy)) : (0.5 * (cmnz + cmxz)));
    int lcnt = partition_spheres(geo, bvh->prim, st_i, cnt, ax, mid);
    build_node(geo, bvh, st_i, lcnt);
    build_node(geo, bvh, st_i + lcnt, cnt - lcnt);
    bvh->tr[to] = bvh->node_count;
    bvh->tr[to + 1] = st_i;
    bvh->tr[to + 2] = 0;
}

static void build_bvh(const Scene *sc, Bvh *bvh) {
    for (int i = 0; i < NUM_SPHERES; i++) bvh->prim[i] = i;
    bvh->node_count = 0;
    build_node(sc->geo, bvh, 0, NUM_SPHERES);
}

static inline int slab_hit(const double *bb, int nid,
                           double ox, double oy, double oz,
                           double ix, double iy, double iz, double bt) {
    int o = nid * 6;
    double tx1 = (bb[o] - ox) * ix, tx2 = (bb[o + 3] - ox) * ix;
    double ty1 = (bb[o + 1] - oy) * iy, ty2 = (bb[o + 4] - oy) * iy;
    double tz1 = (bb[o + 2] - oz) * iz, tz2 = (bb[o + 5] - oz) * iz;
    double tmin = fmax2(fmax2(fmin2(tx1, tx2), fmin2(ty1, ty2)), fmin2(tz1, tz2));
    double tmax = fmin2(fmin2(fmax2(tx1, tx2), fmax2(ty1, ty2)), fmax2(tz1, tz2));
    return tmax >= 1.0e-4 && tmin <= tmax && tmin < bt;
}

static HitRec intersect_bvh(const Scene *sc, const Bvh *bvh,
                            double ox, double oy, double oz,
                            double dx, double dy, double dz) {
    double ix = safe_inv(dx), iy = safe_inv(dy), iz = safe_inv(dz);
    int nid = 0, ncnt = bvh->node_count;
    int best_id = -1;
    double best_t = 1.0e20;
    while (nid < ncnt) {
        int o = nid * 3;
        if (!slab_hit(bvh->bb, nid, ox, oy, oz, ix, iy, iz, best_t)) {
            nid = bvh->tr[o];
        } else {
            int cnt = bvh->tr[o + 2];
            if (cnt > 0) {
                int s0 = bvh->tr[o + 1];
                for (int k = 0; k < cnt; k++) {
                    int p = bvh->prim[s0 + k];
                    double ocx = sc->geo[p * 4] - ox;
                    double ocy = sc->geo[p * 4 + 1] - oy;
                    double ocz = sc->geo[p * 4 + 2] - oz;
                    double b = ocx * dx + ocy * dy + ocz * dz;
                    double rr = sc->geo[p * 4 + 3];
                    double det = b * b - (ocx * ocx + ocy * ocy + ocz * ocz) + rr * rr;
                    if (det >= 0.0) {
                        double sq = sqrt(det);
                        double t1 = b - sq, t2 = b + sq;
                        double th = (t1 > 1.0e-4) ? t1 : ((t2 > 1.0e-4) ? t2 : -1.0);
                        if (th > 0.0 && th < best_t) {
                            best_t = th;
                            best_id = p;
                        }
                    }
                }
            }
            nid = nid + 1;
        }
    }
    HitRec res = {best_id, best_t};
    return res;
}

static DiskSample sample_disk(Pcg32 *rng) {
    DiskSample ds = {0.0, 0.0, 0.0};
    for (int k = 0; k < 8; k++) {
        double sx = 2.0 * pcg_unit(rng) - 1.0;
        double sy = 2.0 * pcg_unit(rng) - 1.0;
        double r2 = sx * sx + sy * sy;
        if (r2 < 1.0) {
            ds.sx = sx; ds.sy = sy; ds.r2 = r2;
            return ds;
        }
    }
    return ds;
}

static ScatterOut scatter_diffuse(Vec3 p, Vec3 nl, Vec3 alb, Pcg32 *rng) {
    DiskSample ds = sample_disk(rng);
    Vec3 nd = v3_norm(onb_dir(nl, ds.sx, ds.sy, sqrt(1.0 - ds.r2)));
    ScatterOut out = {v3_add(p, v3_scale(nl, 1.0e-4)), nd, alb};
    return out;
}

static ScatterOut scatter_metal(Vec3 p, Vec3 rd, Vec3 nl, Vec3 alb, double rough, Pcg32 *rng) {
    double cos_i = clamp01(-v3_dot(rd, nl));
    Vec3 rf = v3_norm(v3_add(rd, v3_scale(nl, 2.0 * cos_i)));
    Vec3 ro = v3_add(p, v3_scale(nl, 1.0e-4));
    if (rough <= 0.0) {
        ScatterOut out = {ro, rf, alb};
        return out;
    }
    double omc = 1.0 - cos_i;
    double omc2 = omc * omc;
    double f5 = omc2 * omc2 * omc;
    Vec3 kr = v3(alb.x + (1.0 - alb.x) * f5,
                 alb.y + (1.0 - alb.y) * f5,
                 alb.z + (1.0 - alb.z) * f5);
    DiskSample ds = sample_disk(rng);
    Vec3 g0 = onb_dir(rf, rough * ds.sx, rough * ds.sy, 1.0);
    double gn = v3_dot(g0, nl);
    Vec3 g1 = (gn < 0.0) ? v3_add(g0, v3_scale(nl, -2.0 * gn)) : ((gn == 0.0) ? rf : g0);
    ScatterOut out = {ro, v3_norm(g1), kr};
    return out;
}

static ScatterOut scatter_glass(Vec3 p, Vec3 rd, Vec3 nl, int entering, Vec3 alb, double ior,
                                Pcg32 *rng) {
    double cos_i = clamp01(-v3_dot(rd, nl));
    Vec3 rf = v3_norm(v3_add(rd, v3_scale(nl, 2.0 * cos_i)));
    Vec3 ro_out = v3_add(p, v3_scale(nl, 1.0e-4));
    double eta = entering ? (1.0 / ior) : ior;
    double cos2_t = 1.0 - eta * eta * (1.0 - cos_i * cos_i);
    if (cos2_t < 0.0) {
        ScatterOut out = {ro_out, rf, alb};
        return out;
    }
    double cos_t = sqrt(cos2_t);
    Vec3 td = v3_norm(v3_add(v3_scale(rd, eta), v3_scale(nl, eta * cos_i - cos_t)));
    double r0n = (1.0 - ior) / (1.0 + ior);
    double r0 = r0n * r0n;
    double c = 1.0 - (entering ? cos_i : cos_t);
    double c2 = c * c;
    double re = r0 + (1.0 - r0) * (c2 * c2 * c);
    if (pcg_unit(rng) < re) {
        ScatterOut out = {ro_out, rf, alb};
        return out;
    }
    ScatterOut out = {v3_add(p, v3_scale(nl, -1.0e-4)), td, alb};
    return out;
}

static PathOut trace_path(const Scene *sc, const Bvh *bvh, Vec3 ro0, Vec3 rd0, Pcg32 *rng) {
    double ox = ro0.x, oy = ro0.y, oz = ro0.z;
    double dx = rd0.x, dy = rd0.y, dz = rd0.z;
    double rr = 0.0, rg = 0.0, rb = 0.0;
    double tr = 1.0, tg = 1.0, tb = 1.0;
    int64_t rays = 0, bounces = 0;
    for (int bounce = 0; bounce < MAX_BOUNCES; bounce++) {
        rays++;
        HitRec hit = intersect_bvh(sc, bvh, ox, oy, oz, dx, dy, dz);
        if (hit.id < 0) break;
        int mo = hit.id * 7;
        rr += tr * sc->mat_f[mo];
        rg += tg * sc->mat_f[mo + 1];
        rb += tb * sc->mat_f[mo + 2];
        double cr = sc->mat_f[mo + 3], cg = sc->mat_f[mo + 4], cb = sc->mat_f[mo + 5];
        if (bounce + 1 >= MAX_BOUNCES || fmax2(fmax2(cr, cg), cb) <= 1.0e-6) break;
        double rr_sc = 1.0;
        if (bounce >= 3) {
            double tpm = fmax2(fmax2(tr, tg), tb);
            double surv = tpm < 0.10 ? 0.10 : (tpm > 0.95 ? 0.95 : tpm);
            if (pcg_unit(rng) >= surv) break;
            rr_sc = 1.0 / surv;
        }
        int go = hit.id * 4;
        Vec3 p = v3(ox + dx * hit.t, oy + dy * hit.t, oz + dz * hit.t);
        Vec3 n = v3_norm(v3(p.x - sc->geo[go], p.y - sc->geo[go + 1], p.z - sc->geo[go + 2]));
        Vec3 rd = v3(dx, dy, dz);
        int entering = v3_dot(n, rd) < 0.0;
        Vec3 nl = entering ? n : v3(-n.x, -n.y, -n.z);
        Vec3 alb = v3(cr, cg, cb);
        int mt = sc->mat_t[hit.id];
        double prm = sc->mat_f[mo + 6];
        ScatterOut so = (mt == 0) ? scatter_diffuse(p, nl, alb, rng)
                                  : ((mt == 1 || mt == 2) ? scatter_metal(p, rd, nl, alb, prm, rng)
                                                          : scatter_glass(p, rd, nl, entering, alb, prm, rng));
        tr *= so.kr.x * rr_sc; tg *= so.kr.y * rr_sc; tb *= so.kr.z * rr_sc;
        ox = so.ro.x; oy = so.ro.y; oz = so.ro.z;
        dx = so.rd.x; dy = so.rd.y; dz = so.rd.z;
        bounces++;
    }
    PathOut out = {v3(rr, rg, rb), rays, bounces};
    return out;
}

static RenderStats render_frame(const Scene *sc, const Bvh *bvh, int spp) {
    double inv_w = 1.0 / (double)IMG_W, inv_h = 1.0 / (double)IMG_H;
    double inv_spp = 1.0 / (double)spp;
    int total = IMG_W * IMG_H;
    int64_t tot_rays = 0, tot_bounces = 0, tm_chk = 0;
    double lum_sum = 0.0;
    uint64_t h = FNV64_OFFSET;
    Vec3 cam_o = v3(0.0, 0.05, 1.50);
    for (int pix = 0; pix < total; pix++) {
        double pxf = (double)(pix % IMG_W), pyf = (double)(pix / IMG_W);
        Pcg32 rng = pcg_seed(pix);
        double ar = 0.0, ag = 0.0, ab = 0.0;
        for (int s = 0; s < spp; s++) {
            double jx = pcg_unit(&rng), jy = pcg_unit(&rng);
            double u = 2.0 * ((pxf + jx) * inv_w) - 1.0;
            double v = 1.0 - 2.0 * ((pyf + jy) * inv_h);
            Vec3 rd = v3_norm(v3(u, v - 0.08, -1.65));
            PathOut po = trace_path(sc, bvh, cam_o, rd, &rng);
            ar += po.rad.x; ag += po.rad.y; ab += po.rad.z;
            tot_rays += po.rays; tot_bounces += po.bounces;
        }
        double lr = ar * inv_spp, lg = ag * inv_spp, lb = ab * inv_spp;
        double lum = 0.2126 * lr + 0.7152 * lg + 0.0722 * lb;
        lum_sum += lum;
        double tm = (1.0 + lum * 0.0625) / (1.0 + lum);
        int r8 = to_u8(lr * tm), g8 = to_u8(lg * tm), b8 = to_u8(lb * tm);
        int64_t packed = (int64_t)r8 * 65536 + (int64_t)g8 * 256 + (int64_t)b8;
        tm_chk = (tm_chk * 131 + packed) % 2147483647;
        h = fnv64_byte(fnv64_byte(fnv64_byte(h, r8), g8), b8);
    }
    int64_t lum_e6 = (int64_t)((lum_sum / (double)total) * 1.0e6 + 0.5);
    RenderStats st = {tot_rays, tot_bounces, lum_e6, tm_chk, h};
    return st;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9') return def_val;
        acc = acc * 10 + (int64_t)(s[i] - '0');
        if (acc > 1000000) return def_val;
    }
    return acc > 0 ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int spp = scale * 4;
    Scene sc;
    Bvh bvh;
    init_scene(&sc);
    build_bvh(&sc, &bvh);
    RenderStats st = render_frame(&sc, &bvh, spp);
    printf("pathtrace_brdf scale=%d width=%d height=%d spp=%d spheres=%d bvh_nodes=%d\n",
           scale, IMG_W, IMG_H, spp, NUM_SPHERES, bvh.node_count);
    printf("result total_rays=%lld bounces=%lld mean_lum_e6=%lld tonemap_chk=%lld fnv64=%016llx\n",
           (long long)st.rays, (long long)st.bounces,
           (long long)st.lum_e6, (long long)st.tm_chk,
           (unsigned long long)st.fnv64);
    return 0;
}
