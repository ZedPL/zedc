/*
 * Monte-Carlo BVH Path Tracer with Multiple Importance Sampling (C99 baseline).
 *
 * 48-primitive Cornell Box scene (2 rectangular ceiling area lights, 6 Cornell
 * room walls, 8 hero primitives including dielectric glass & specular mirror
 * spheres + classic tall/short boxes, and 32 procedural spheres/boxes), 8-bin
 * SAH flat BVH builder with median-split fallback, iterative near-child-first
 * slab-AABB traversal, exact 64-bit xorshift64* PRNG, Lambertian diffuse +
 * mirror specular + dielectric glass (Snell + Schlick Fresnel + TIR) BSDFs,
 * Next-Event Estimation (NEE) + power-heuristic MIS, Russian roulette, and
 * bit-exact HDR radiance FNV-1a 64-bit checksum.
 *
 * Strict IEEE-754 double + hardware sqrt only for 100% bit-identical parity
 * with benchmarks/c_vs_zed/render/pathtracer_bvh_mis.zed.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>

#define N_PRIMS 48
#define N_LIGHTS 2
#define PRIM_STRIDE 16
#define MAX_NODES 128
#define SAH_BINS 8
#define MAX_BOUNCES 6

#define MAT_DIFFUSE 0
#define MAT_SPECULAR 1
#define MAT_GLASS 2
#define MAT_LIGHT 3

#define INV_PI_D 0.31830988618379067154
#define HALF_PI_D 1.57079632679489661923

typedef struct {
    double x, y, z;
} Vec3;

typedef struct {
    Vec3 mn, mx;
} Aabb;

typedef struct {
    uint32_t hi, lo;
} Rng64;

typedef struct {
    double c, s;
} SinCos;

typedef struct {
    Vec3 c, s;
} Onb;

typedef struct {
    Vec3 o, d, inv;
} Ray;

typedef struct {
    int hit_prim;
    double hit_t;
    Vec3 n;
    int64_t nodes;
} HitRec;

typedef struct {
    double bb[MAX_NODES * 6];
    int tr[MAX_NODES * 4];
    int prim[N_PRIMS];
    int node_count;
} Bvh;

typedef struct {
    Vec3 col;
    int64_t hits;
    int64_t nodes;
    int64_t shadow_rays;
    int64_t spec_bounces;
    int64_t glass_refr;
} PathOut;

typedef struct {
    int axis;
    int bin;
    double cost;
    double cmin;
    double inv_ext;
} SahBest;

static double fabs_d(double x) { return x < 0.0 ? -x : x; }
static double fmin2(double a, double b) { return a < b ? a : b; }
static double fmax2(double a, double b) { return a > b ? a : b; }
static double clamp_d(double x, double lo, double hi) {
    return x < lo ? lo : (x > hi ? hi : x);
}
static double clamp01(double x) { return clamp_d(x, 0.0, 1.0); }

static double pow5(double x) {
    double x2 = x * x;
    return x2 * x2 * x;
}

static Vec3 v3(double x, double y, double z) {
    Vec3 r = {x, y, z};
    return r;
}

static Vec3 v3_add(Vec3 a, Vec3 b) { return v3(a.x + b.x, a.y + b.y, a.z + b.z); }
static Vec3 v3_sub(Vec3 a, Vec3 b) { return v3(a.x - b.x, a.y - b.y, a.z - b.z); }
static Vec3 v3_mul(Vec3 a, Vec3 b) { return v3(a.x * b.x, a.y * b.y, a.z * b.z); }
static Vec3 v3_scale(Vec3 a, double s) { return v3(a.x * s, a.y * s, a.z * s); }
static double v3_dot(Vec3 a, Vec3 b) { return a.x * b.x + a.y * b.y + a.z * b.z; }

static Vec3 v3_cross(Vec3 a, Vec3 b) {
    return v3(
        a.y * b.z - a.z * b.y,
        a.z * b.x - a.x * b.z,
        a.x * b.y - a.y * b.x
    );
}

static double v3_len(Vec3 a) { return sqrt(v3_dot(a, a)); }

static Vec3 v3_norm(Vec3 a) {
    double l = v3_len(a);
    return l > 1.0e-12 ? v3_scale(a, 1.0 / l) : v3(0.0, 1.0, 0.0);
}

static Vec3 v3_min(Vec3 a, Vec3 b) {
    return v3(fmin2(a.x, b.x), fmin2(a.y, b.y), fmin2(a.z, b.z));
}

static Vec3 v3_max(Vec3 a, Vec3 b) {
    return v3(fmax2(a.x, b.x), fmax2(a.y, b.y), fmax2(a.z, b.z));
}

static Aabb aabb_empty(void) {
    Aabb b = {v3(1.0e30, 1.0e30, 1.0e30), v3(-1.0e30, -1.0e30, -1.0e30)};
    return b;
}

static Aabb aabb_union(Aabb a, Aabb b) {
    Aabb r = {v3_min(a.mn, b.mn), v3_max(a.mx, b.mx)};
    return r;
}

static double aabb_area(Aabb b) {
    double dx = fmax2(0.0, b.mx.x - b.mn.x);
    double dy = fmax2(0.0, b.mx.y - b.mn.y);
    double dz = fmax2(0.0, b.mx.z - b.mn.z);
    return 2.0 * (dx * dy + dy * dz + dz * dx);
}

static SinCos sincos_unit(double u) {
    double q = u * 4.0;
    int quad = (int)q;
    double frac = q - (double)quad;
    double t = (frac - 0.5) * HALF_PI_D;
    double t2 = t * t;
    double st = t * (1.0 + t2 * (-1.0 / 6.0 + t2 * (1.0 / 120.0
        + t2 * (-1.0 / 5040.0 + t2 * (1.0 / 362880.0)))));
    double ct = 1.0 + t2 * (-0.5 + t2 * (1.0 / 24.0
        + t2 * (-1.0 / 720.0 + t2 * (1.0 / 40320.0))));
    double inv_s2 = 0.70710678118654752440;
    double c0 = (ct - st) * inv_s2;
    double s0 = (st + ct) * inv_s2;
    double inv_l = 1.0 / sqrt(c0 * c0 + s0 * s0);
    double c1 = c0 * inv_l;
    double s1 = s0 * inv_l;
    int qm = quad & 3;
    SinCos out;
    if (qm == 0) {
        out.c = c1; out.s = s1;
    } else if (qm == 1) {
        out.c = -s1; out.s = c1;
    } else if (qm == 2) {
        out.c = -c1; out.s = -s1;
    } else {
        out.c = s1; out.s = -c1;
    }
    return out;
}

static Rng64 rng_shr(Rng64 r, int k) {
    Rng64 out;
    out.hi = r.hi >> k;
    out.lo = (r.lo >> k) | (r.hi << (32 - k));
    return out;
}

static Rng64 rng_shl(Rng64 r, int k) {
    Rng64 out;
    out.hi = (r.hi << k) | (r.lo >> (32 - k));
    out.lo = r.lo << k;
    return out;
}

static Rng64 rng_next(Rng64 r) {
    Rng64 s1 = rng_shr(r, 12);
    Rng64 x1 = {r.hi ^ s1.hi, r.lo ^ s1.lo};
    Rng64 s2 = rng_shl(x1, 25);
    Rng64 x2 = {x1.hi ^ s2.hi, x1.lo ^ s2.lo};
    Rng64 s3 = rng_shr(x2, 27);
    Rng64 x3 = {x2.hi ^ s3.hi, x2.lo ^ s3.lo};
    return x3;
}

static double rng_unit(Rng64 r) {
    uint64_t xlo_lo = r.lo & 65535U;
    uint64_t xlo_hi = r.lo >> 16;
    uint64_t xhi_lo = r.hi & 65535U;
    uint64_t xhi_hi = r.hi >> 16;
    uint64_t klo_lo = 56605ULL;
    uint64_t klo_hi = 20332ULL;
    uint64_t khi_lo = 62609ULL;
    uint64_t khi_hi = 9541ULL;
    uint64_t p0 = xlo_lo * klo_lo;
    uint64_t p1 = xlo_lo * klo_hi + xlo_hi * klo_lo + (p0 >> 16);
    uint64_t p2 = xlo_hi * klo_hi + (p1 >> 16);
    uint32_t out_lo = (uint32_t)((p0 & 65535ULL) | ((p1 & 65535ULL) << 16));
    uint64_t c1 = xhi_lo * klo_lo + (((xhi_lo * klo_hi + xhi_hi * klo_lo) & 65535ULL) << 16);
    uint64_t c2 = xlo_lo * khi_lo + (((xlo_lo * khi_hi + xlo_hi * khi_lo) & 65535ULL) << 16);
    uint32_t out_hi = (uint32_t)((p2 + c1 + c2) & 0xFFFFFFFFULL);
    uint32_t top21 = out_lo >> 11;
    return ((double)out_hi * 2097152.0 + (double)top21) * (1.0 / 9007199254740992.0);
}

static void set_prim(
    double *prims,
    int idx,
    double kind,
    Vec3 pos,
    Vec3 rad,
    Vec3 alb,
    int mat_type,
    double ior,
    Vec3 emi,
    double light_area
) {
    int o = idx * PRIM_STRIDE;
    prims[o + 0] = kind;
    prims[o + 1] = pos.x;
    prims[o + 2] = pos.y;
    prims[o + 3] = pos.z;
    prims[o + 4] = rad.x;
    prims[o + 5] = rad.y;
    prims[o + 6] = rad.z;
    prims[o + 7] = alb.x;
    prims[o + 8] = alb.y;
    prims[o + 9] = alb.z;
    prims[o + 10] = (double)mat_type;
    prims[o + 11] = ior;
    prims[o + 12] = emi.x;
    prims[o + 13] = emi.y;
    prims[o + 14] = emi.z;
    prims[o + 15] = light_area;
}

static void build_scene(double *prims) {
    /* 0..1: Two rectangular ceiling area lights */
    set_prim(prims, 0, 1.0, v3(0.0, 3.96, -0.20), v3(0.65, 0.02, 0.65),
        v3(1.0, 1.0, 1.0), MAT_LIGHT, 1.0, v3(14.0, 12.5, 10.5), 4.0 * 0.65 * 0.65);
    set_prim(prims, 1, 1.0, v3(-1.15, 3.96, -1.25), v3(0.32, 0.02, 0.32),
        v3(1.0, 1.0, 1.0), MAT_LIGHT, 1.0, v3(8.0, 9.5, 13.0), 4.0 * 0.32 * 0.32);

    /* 2..7: Cornell Box walls (floor, ceiling, back, left red, right green, front) */
    set_prim(prims, 2, 1.0, v3(0.0, -0.05, 0.0), v3(2.10, 0.05, 2.60),
        v3(0.73, 0.73, 0.71), MAT_DIFFUSE, 1.0, v3(0.0, 0.0, 0.0), 0.0);
    set_prim(prims, 3, 1.0, v3(0.0, 4.05, 0.0), v3(2.10, 0.05, 2.60),
        v3(0.73, 0.73, 0.71), MAT_DIFFUSE, 1.0, v3(0.0, 0.0, 0.0), 0.0);
    set_prim(prims, 4, 1.0, v3(0.0, 2.0, -2.55), v3(2.10, 2.05, 0.05),
        v3(0.72, 0.72, 0.74), MAT_DIFFUSE, 1.0, v3(0.0, 0.0, 0.0), 0.0);
    set_prim(prims, 5, 1.0, v3(-2.05, 2.0, 0.0), v3(0.05, 2.05, 2.60),
        v3(0.65, 0.06, 0.05), MAT_DIFFUSE, 1.0, v3(0.0, 0.0, 0.0), 0.0);
    set_prim(prims, 6, 1.0, v3(2.05, 2.0, 0.0), v3(0.05, 2.05, 2.60),
        v3(0.12, 0.46, 0.15), MAT_DIFFUSE, 1.0, v3(0.0, 0.0, 0.0), 0.0);
    set_prim(prims, 7, 1.0, v3(0.0, 2.0, 2.65), v3(2.10, 2.05, 0.05),
        v3(0.18, 0.18, 0.20), MAT_DIFFUSE, 1.0, v3(0.0, 0.0, 0.0), 0.0);

    /* 8..15: Hero Cornell boxes, glass spheres, mirror spheres, pedestals */
    set_prim(prims, 8, 1.0, v3(-0.78, 0.90, -0.95), v3(0.46, 0.90, 0.46),
        v3(0.76, 0.74, 0.68), MAT_DIFFUSE, 1.0, v3(0.0, 0.0, 0.0), 0.0);
    set_prim(prims, 9, 1.0, v3(0.76, 0.45, -0.15), v3(0.48, 0.45, 0.48),
        v3(0.72, 0.74, 0.76), MAT_DIFFUSE, 1.0, v3(0.0, 0.0, 0.0), 0.0);
    set_prim(prims, 10, 0.0, v3(0.76, 1.38, -0.15), v3(0.48, 0.48, 0.48),
        v3(0.98, 0.995, 0.99), MAT_GLASS, 1.50, v3(0.0, 0.0, 0.0), 0.0);
    set_prim(prims, 11, 0.0, v3(-0.78, 2.24, -0.95), v3(0.44, 0.44, 0.44),
        v3(0.95, 0.80, 0.42), MAT_SPECULAR, 1.0, v3(0.0, 0.0, 0.0), 0.0);
    set_prim(prims, 12, 0.0, v3(-0.82, 0.52, 0.45), v3(0.52, 0.52, 0.52),
        v3(0.93, 0.94, 0.96), MAT_SPECULAR, 1.0, v3(0.0, 0.0, 0.0), 0.0);
    set_prim(prims, 13, 0.0, v3(0.02, 0.42, 0.72), v3(0.42, 0.42, 0.42),
        v3(0.96, 0.84, 0.88), MAT_GLASS, 1.62, v3(0.0, 0.0, 0.0), 0.0);
    set_prim(prims, 14, 1.0, v3(0.05, 0.18, -1.65), v3(0.55, 0.18, 0.35),
        v3(0.30, 0.48, 0.74), MAT_DIFFUSE, 1.0, v3(0.0, 0.0, 0.0), 0.0);
    set_prim(prims, 15, 0.0, v3(0.05, 0.68, -1.65), v3(0.32, 0.32, 0.32),
        v3(0.90, 0.96, 0.98), MAT_GLASS, 1.45, v3(0.0, 0.0, 0.0), 0.0);

    /* 16..47: 32 procedural Cornell gallery spheres & micro-boxes */
    Rng64 rng = {0x9E3779B9U, 0x243F6A88U};
    for (int i = 0; i < 32; i++) {
        rng = rng_next(rng);
        double u0 = rng_unit(rng);
        rng = rng_next(rng);
        double u1 = rng_unit(rng);
        rng = rng_next(rng);
        double u2 = rng_unit(rng);
        rng = rng_next(rng);
        double u3 = rng_unit(rng);
        int row = i / 8;
        int col = i - row * 8;
        double px = -1.55 + ((double)col + 0.5) * (3.10 / 8.0) + (u0 - 0.5) * 0.12;
        double pz = -2.10 + (double)row * 1.15 + (u1 - 0.5) * 0.20;
        double rad_s = 0.11 + 0.08 * u2;
        double py = (row == 1 || row == 2) ? (2.55 + 0.85 * u3) : rad_s;
        double kind = (i % 3 == 0) ? 1.0 : 0.0;
        int mat_t = (i % 5 == 0) ? MAT_GLASS : ((i % 5 == 1) ? MAT_SPECULAR : MAT_DIFFUSE);
        double ior = (mat_t == MAT_GLASS) ? (1.42 + 0.24 * u0) : 1.0;
        Vec3 alb;
        if (mat_t == MAT_GLASS) {
            alb = v3(0.92 + 0.07 * u1, 0.94 + 0.05 * u2, 0.95 + 0.04 * u3);
        } else if (mat_t == MAT_SPECULAR) {
            alb = v3(0.75 + 0.22 * u1, 0.72 + 0.22 * u2, 0.70 + 0.25 * u3);
        } else {
            alb = v3(0.22 + 0.62 * u1, 0.22 + 0.62 * u2, 0.22 + 0.62 * u3);
        }
        Vec3 rad = (kind > 0.5) ? v3(rad_s * 0.95, rad_s * 1.15, rad_s * 0.95)
                                : v3(rad_s, rad_s, rad_s);
        set_prim(prims, 16 + i, kind, v3(px, py, pz), rad, alb, mat_t, ior,
            v3(0.0, 0.0, 0.0), 0.0);
    }
}

static Aabb prim_aabb(const double *prims, int p) {
    int o = p * PRIM_STRIDE;
    Vec3 c = v3(prims[o + 1], prims[o + 2], prims[o + 3]);
    Vec3 r = v3(prims[o + 4], prims[o + 5], prims[o + 6]);
    Aabb b = {v3_sub(c, r), v3_add(c, r)};
    return b;
}

static double prim_centroid(const double *prims, int p, int axis) {
    return prims[p * PRIM_STRIDE + 1 + axis];
}

static void store_node(Bvh *bvh, int nid, Aabb box, int left, int right, int start, int count) {
    int bo = nid * 6;
    bvh->bb[bo + 0] = box.mn.x;
    bvh->bb[bo + 1] = box.mn.y;
    bvh->bb[bo + 2] = box.mn.z;
    bvh->bb[bo + 3] = box.mx.x;
    bvh->bb[bo + 4] = box.mx.y;
    bvh->bb[bo + 5] = box.mx.z;
    int to = nid * 4;
    bvh->tr[to + 0] = left;
    bvh->tr[to + 1] = right;
    bvh->tr[to + 2] = start;
    bvh->tr[to + 3] = count;
}

static int sah_bin_idx(double c, double cmin, double inv_ext) {
    int b = (int)((c - cmin) * inv_ext * (double)SAH_BINS);
    if (b < 0) return 0;
    if (b >= SAH_BINS) return SAH_BINS - 1;
    return b;
}

static SahBest eval_sah_axis(
    const double *prims,
    const int *perm,
    int start,
    int count,
    int axis,
    double parent_area,
    SahBest best
) {
    double cmin = 1.0e30;
    double cmax = -1.0e30;
    for (int i = 0; i < count; i++) {
        double c = prim_centroid(prims, perm[start + i], axis);
        cmin = fmin2(cmin, c);
        cmax = fmax2(cmax, c);
    }
    double ext = cmax - cmin;
    if (ext <= 1.0e-7) return best;

    double inv_ext = 1.0 / ext;
    int cnt[SAH_BINS];
    Aabb bbx[SAH_BINS];
    for (int b = 0; b < SAH_BINS; b++) {
        cnt[b] = 0;
        bbx[b] = aabb_empty();
    }
    for (int i = 0; i < count; i++) {
        int p = perm[start + i];
        int b = sah_bin_idx(prim_centroid(prims, p, axis), cmin, inv_ext);
        cnt[b] += 1;
        bbx[b] = aabb_union(bbx[b], prim_aabb(prims, p));
    }

    Aabb r_box[SAH_BINS];
    int r_cnt[SAH_BINS];
    Aabb acc_b = aabb_empty();
    int acc_c = 0;
    for (int b = SAH_BINS - 1; b >= 0; b--) {
        if (cnt[b] > 0) acc_b = aabb_union(acc_b, bbx[b]);
        acc_c += cnt[b];
        r_box[b] = acc_b;
        r_cnt[b] = acc_c;
    }

    Aabb l_box = aabb_empty();
    int l_cnt = 0;
    for (int s = 0; s < SAH_BINS - 1; s++) {
        if (cnt[s] > 0) l_box = aabb_union(l_box, bbx[s]);
        l_cnt += cnt[s];
        int rc = r_cnt[s + 1];
        if (l_cnt > 0 && rc > 0) {
            double cost = 1.0 + (aabb_area(l_box) * (double)l_cnt
                + aabb_area(r_box[s + 1]) * (double)rc) / parent_area;
            if (cost < best.cost) {
                best.axis = axis;
                best.bin = s;
                best.cost = cost;
                best.cmin = cmin;
                best.inv_ext = inv_ext;
            }
        }
    }
    return best;
}

static int partition_prims(
    const double *prims,
    int *perm,
    int start,
    int count,
    SahBest best
) {
    int i = start;
    int j = start + count - 1;
    while (i <= j) {
        int p = perm[i];
        int b = sah_bin_idx(prim_centroid(prims, p, best.axis), best.cmin, best.inv_ext);
        if (b <= best.bin) {
            i++;
        } else {
            int tmp = perm[i];
            perm[i] = perm[j];
            perm[j] = tmp;
            j--;
        }
    }
    return i - start;
}

static int build_bvh_rec(const double *prims, Bvh *bvh, int start, int count) {
    int nid = bvh->node_count;
    bvh->node_count++;
    Aabb box = aabb_empty();
    for (int i = 0; i < count; i++) {
        box = aabb_union(box, prim_aabb(prims, bvh->prim[start + i]));
    }
    if (count <= 2 || bvh->node_count + 2 >= MAX_NODES) {
        store_node(bvh, nid, box, -1, -1, start, count);
        return nid;
    }
    double parent_area = fmax2(1.0e-9, aabb_area(box));
    SahBest best = {-1, 0, (double)count, 0.0, 0.0};
    best = eval_sah_axis(prims, bvh->prim, start, count, 0, parent_area, best);
    best = eval_sah_axis(prims, bvh->prim, start, count, 1, parent_area, best);
    best = eval_sah_axis(prims, bvh->prim, start, count, 2, parent_area, best);

    int left_cnt = 0;
    if (best.axis >= 0) {
        left_cnt = partition_prims(prims, bvh->prim, start, count, best);
    }
    if (left_cnt <= 0 || left_cnt >= count) {
        left_cnt = count / 2;
    }
    int left_id = build_bvh_rec(prims, bvh, start, left_cnt);
    int right_id = build_bvh_rec(prims, bvh, start + left_cnt, count - left_cnt);
    store_node(bvh, nid, box, left_id, right_id, 0, 0);
    return nid;
}

static void build_bvh(const double *prims, Bvh *bvh) {
    bvh->node_count = 0;
    for (int i = 0; i < N_PRIMS; i++) bvh->prim[i] = i;
    build_bvh_rec(prims, bvh, 0, N_PRIMS);
}

static double safe_inv(double d) {
    if (fabs_d(d) > 1.0e-12) return 1.0 / d;
    return d >= 0.0 ? 1.0e12 : -1.0e12;
}

static Ray make_ray(Vec3 o, Vec3 d) {
    Ray r = {o, d, v3(safe_inv(d.x), safe_inv(d.y), safe_inv(d.z))};
    return r;
}

static double slab_hit(const double *bb, int nid, Ray ray, double t_max) {
    int bo = nid * 6;
    double t1x = (bb[bo + 0] - ray.o.x) * ray.inv.x;
    double t2x = (bb[bo + 3] - ray.o.x) * ray.inv.x;
    double tmin = fmax2(1.0e-5, fmin2(t1x, t2x));
    double tmax = fmin2(t_max, fmax2(t1x, t2x));

    double t1y = (bb[bo + 1] - ray.o.y) * ray.inv.y;
    double t2y = (bb[bo + 4] - ray.o.y) * ray.inv.y;
    tmin = fmax2(tmin, fmin2(t1y, t2y));
    tmax = fmin2(tmax, fmax2(t1y, t2y));

    double t1z = (bb[bo + 2] - ray.o.z) * ray.inv.z;
    double t2z = (bb[bo + 5] - ray.o.z) * ray.inv.z;
    tmin = fmax2(tmin, fmin2(t1z, t2z));
    tmax = fmin2(tmax, fmax2(t1z, t2z));

    return tmax >= tmin ? tmin : 1.0e30;
}

static HitRec intersect_prim(const double *prims, int p, Ray ray, HitRec cur) {
    int o = p * PRIM_STRIDE;
    double kind = prims[o + 0];
    Vec3 c = v3(prims[o + 1], prims[o + 2], prims[o + 3]);
    Vec3 r = v3(prims[o + 4], prims[o + 5], prims[o + 6]);
    if (kind < 0.5) {
        Vec3 oc = v3_sub(ray.o, c);
        double b = v3_dot(oc, ray.d);
        double c_val = v3_dot(oc, oc) - r.x * r.x;
        double disc = b * b - c_val;
        if (disc > 0.0) {
            double sd = sqrt(disc);
            double t = -b - sd;
            if (t <= 1.0e-5) t = -b + sd;
            if (t > 1.0e-5 && t < cur.hit_t) {
                Vec3 hp = v3_add(ray.o, v3_scale(ray.d, t));
                cur.hit_prim = p;
                cur.hit_t = t;
                cur.n = v3_scale(v3_sub(hp, c), 1.0 / r.x);
            }
        }
        return cur;
    }
    double t1x = (c.x - r.x - ray.o.x) * ray.inv.x;
    double t2x = (c.x + r.x - ray.o.x) * ray.inv.x;
    double tmin_x = fmin2(t1x, t2x);
    double tmax_x = fmax2(t1x, t2x);

    double t1y = (c.y - r.y - ray.o.y) * ray.inv.y;
    double t2y = (c.y + r.y - ray.o.y) * ray.inv.y;
    double tmin_y = fmin2(t1y, t2y);
    double tmax_y = fmax2(t1y, t2y);

    double t1z = (c.z - r.z - ray.o.z) * ray.inv.z;
    double t2z = (c.z + r.z - ray.o.z) * ray.inv.z;
    double tmin_z = fmin2(t1z, t2z);
    double tmax_z = fmax2(t1z, t2z);

    double tmin = fmax2(tmin_x, fmax2(tmin_y, tmin_z));
    double tmax = fmin2(tmax_x, fmin2(tmax_y, tmax_z));
    if (tmax >= fmax2(1.0e-5, tmin)) {
        double t = tmin > 1.0e-5 ? tmin : tmax;
        if (t > 1.0e-5 && t < cur.hit_t) {
            Vec3 hp = v3_add(ray.o, v3_scale(ray.d, t));
            Vec3 d = v3_sub(hp, c);
            double ex = fabs_d(fabs_d(d.x) - r.x);
            double ey = fabs_d(fabs_d(d.y) - r.y);
            double ez = fabs_d(fabs_d(d.z) - r.z);
            Vec3 n;
            if (ex <= ey && ex <= ez) {
                n = v3(d.x >= 0.0 ? 1.0 : -1.0, 0.0, 0.0);
            } else if (ey <= ez) {
                n = v3(0.0, d.y >= 0.0 ? 1.0 : -1.0, 0.0);
            } else {
                n = v3(0.0, 0.0, d.z >= 0.0 ? 1.0 : -1.0);
            }
            cur.hit_prim = p;
            cur.hit_t = t;
            cur.n = n;
        }
    }
    return cur;
}

static HitRec trace_bvh(const double *prims, const Bvh *bvh, Ray ray, double t_max, int *stk) {
    HitRec cur = {-1, t_max, v3(0.0, 1.0, 0.0), 0};
    if (slab_hit(bvh->bb, 0, ray, t_max) >= 1.0e29) return cur;
    stk[0] = 0;
    int sp = 1;
    while (sp > 0) {
        sp--;
        int nid = stk[sp];
        cur.nodes++;
        int to = nid * 4;
        int cnt = bvh->tr[to + 3];
        if (cnt > 0) {
            int st = bvh->tr[to + 2];
            for (int i = 0; i < cnt; i++) {
                cur = intersect_prim(prims, bvh->prim[st + i], ray, cur);
            }
        } else {
            int l = bvh->tr[to + 0];
            int r = bvh->tr[to + 1];
            double dl = slab_hit(bvh->bb, l, ray, cur.hit_t);
            double dr = slab_hit(bvh->bb, r, ray, cur.hit_t);
            if (dl < 1.0e29 && dr < 1.0e29) {
                if (dl <= dr) {
                    stk[sp++] = r;
                    stk[sp++] = l;
                } else {
                    stk[sp++] = l;
                    stk[sp++] = r;
                }
            } else if (dl < 1.0e29) {
                stk[sp++] = l;
            } else if (dr < 1.0e29) {
                stk[sp++] = r;
            }
        }
    }
    return cur;
}

static Onb make_onb(Vec3 n) {
    Vec3 up = fabs_d(n.y) < 0.99 ? v3(0.0, 1.0, 0.0) : v3(1.0, 0.0, 0.0);
    Vec3 c = v3_norm(v3_cross(up, n));
    Vec3 s = v3_cross(n, c);
    Onb o = {c, s};
    return o;
}

static double mis_power2(double pa, double pb) {
    double a2 = pa * pa;
    double b2 = pb * pb;
    double d = a2 + b2;
    return d > 1.0e-24 ? a2 / d : 0.0;
}

static double rect_light_pdf(const double *prims, int lidx, double dist, double cos_l) {
    double area = prims[lidx * PRIM_STRIDE + 15];
    if (area <= 1.0e-12 || cos_l <= 1.0e-6) return 0.0;
    return (dist * dist) / (area * cos_l) * (1.0 / (double)N_LIGHTS);
}

static Vec3 reflect_v(Vec3 d, Vec3 n) {
    return v3_sub(d, v3_scale(n, 2.0 * v3_dot(d, n)));
}

static PathOut trace_path(
    const double *prims,
    const Bvh *bvh,
    Vec3 ro,
    Vec3 rd,
    Rng64 *rng_io,
    int *stk
) {
    Rng64 rng = *rng_io;
    Vec3 rad = v3(0.0, 0.0, 0.0);
    Vec3 thr = v3(1.0, 1.0, 1.0);
    double prev_pdf = 0.0;
    int prev_delta = 1;
    int64_t hits = 0;
    int64_t nodes = 0;
    int64_t shadow_rays = 0;
    int64_t spec_bounces = 0;
    int64_t glass_refr = 0;

    for (int bounce = 0; bounce < MAX_BOUNCES; bounce++) {
        HitRec h = trace_bvh(prims, bvh, make_ray(ro, rd), 1.0e30, stk);
        nodes += h.nodes;
        if (h.hit_prim < 0) {
            break;
        }
        hits++;
        int po = h.hit_prim * PRIM_STRIDE;
        Vec3 hp = v3_add(ro, v3_scale(rd, h.hit_t));
        Vec3 geom_n = h.n;
        int front_face = v3_dot(rd, geom_n) < 0.0;
        Vec3 n = front_face ? geom_n : v3_scale(geom_n, -1.0);
        int mat_t = (int)(prims[po + 10] + 0.5);

        if (mat_t == MAT_LIGHT) {
            double cos_l = -rd.y;
            if (cos_l > 1.0e-6) {
                Vec3 le = v3(prims[po + 12], prims[po + 13], prims[po + 14]);
                double w = 1.0;
                if (bounce > 0 && !prev_delta && prev_pdf > 0.0) {
                    double pdf_l = rect_light_pdf(prims, h.hit_prim, h.hit_t, cos_l);
                    w = mis_power2(prev_pdf, pdf_l);
                }
                rad = v3_add(rad, v3_scale(v3_mul(thr, le), w));
            }
            break;
        }

        Vec3 alb = v3(prims[po + 7], prims[po + 8], prims[po + 9]);

        if (mat_t == MAT_DIFFUSE) {
            Vec3 orig = v3_add(hp, v3_scale(n, 2.0e-4));

            /* Next-Event Estimation (NEE) with Power-Heuristic MIS */
            rng = rng_next(rng);
            int lidx = rng_unit(rng) < 0.5 ? 0 : 1;
            rng = rng_next(rng);
            double lu = rng_unit(rng);
            rng = rng_next(rng);
            double lv = rng_unit(rng);
            int lo = lidx * PRIM_STRIDE;
            Vec3 lp = v3(
                prims[lo + 1] + (lu * 2.0 - 1.0) * prims[lo + 4],
                prims[lo + 2] - prims[lo + 5] - 1.0e-4,
                prims[lo + 3] + (lv * 2.0 - 1.0) * prims[lo + 6]
            );
            Vec3 to_l = v3_sub(lp, orig);
            double dist2 = v3_dot(to_l, to_l);
            double dist = sqrt(dist2);
            if (dist > 1.0e-4) {
                Vec3 wi = v3_scale(to_l, 1.0 / dist);
                double cos_s = v3_dot(n, wi);
                double cos_l = -wi.y;
                if (cos_s > 1.0e-6 && cos_l > 1.0e-6) {
                    shadow_rays++;
                    HitRec sh = trace_bvh(prims, bvh, make_ray(orig, wi), dist - 5.0e-4, stk);
                    nodes += sh.nodes;
                    if (sh.hit_prim < 0 || sh.hit_prim == lidx) {
                        double pdf_l = rect_light_pdf(prims, lidx, dist, cos_l);
                        if (pdf_l > 1.0e-12) {
                            double pdf_b = cos_s * INV_PI_D;
                            double w_nee = mis_power2(pdf_l, pdf_b);
                            Vec3 le = v3(prims[lo + 12], prims[lo + 13], prims[lo + 14]);
                            double fac = cos_s * INV_PI_D * w_nee / pdf_l;
                            rad = v3_add(rad, v3_scale(v3_mul(v3_mul(thr, alb), le), fac));
                        }
                    }
                }
            }

            /* Cosine-weighted hemisphere bounce */
            rng = rng_next(rng);
            double u1 = rng_unit(rng);
            rng = rng_next(rng);
            double u2 = rng_unit(rng);
            double rr = sqrt(u1);
            SinCos sc = sincos_unit(u2);
            double lz = sqrt(fmax2(0.0, 1.0 - u1));
            Onb onb = make_onb(n);
            Vec3 nd = v3_norm(v3_add(
                v3_add(v3_scale(onb.c, rr * sc.c), v3_scale(onb.s, rr * sc.s)),
                v3_scale(n, lz)
            ));
            thr = v3_mul(thr, alb);
            prev_pdf = fmax2(1.0e-6, lz) * INV_PI_D;
            prev_delta = 0;
            ro = orig;
            rd = nd;
        } else if (mat_t == MAT_SPECULAR) {
            Vec3 orig = v3_add(hp, v3_scale(n, 2.0e-4));
            rd = v3_norm(reflect_v(rd, n));
            ro = orig;
            thr = v3_mul(thr, alb);
            prev_pdf = 0.0;
            prev_delta = 1;
            spec_bounces++;
        } else {
            /* Dielectric glass: Snell refraction + Schlick Fresnel + TIR */
            double ior = prims[po + 11];
            double eta = front_face ? (1.0 / ior) : ior;
            double cos_i = clamp01(-v3_dot(rd, n));
            double sin2_t = eta * eta * (1.0 - cos_i * cos_i);
            double r0_r = (1.0 - ior) / (1.0 + ior);
            double r0 = r0_r * r0_r;
            double fresnel = r0 + (1.0 - r0) * pow5(1.0 - cos_i);
            rng = rng_next(rng);
            double u_g = rng_unit(rng);
            if (sin2_t >= 1.0 || u_g < fresnel) {
                ro = v3_add(hp, v3_scale(n, 2.0e-4));
                rd = v3_norm(reflect_v(rd, n));
                spec_bounces++;
            } else {
                double cos_t = sqrt(fmax2(0.0, 1.0 - sin2_t));
                ro = v3_sub(hp, v3_scale(n, 2.0e-4));
                rd = v3_norm(v3_add(v3_scale(rd, eta), v3_scale(n, eta * cos_i - cos_t)));
                glass_refr++;
            }
            thr = v3_mul(thr, alb);
            prev_pdf = 0.0;
            prev_delta = 1;
        }

        if (bounce >= 2) {
            double p_surv = clamp_d(fmax2(thr.x, fmax2(thr.y, thr.z)), 0.05, 0.95);
            rng = rng_next(rng);
            if (rng_unit(rng) > p_surv) break;
            thr = v3_scale(thr, 1.0 / p_surv);
        }
    }

    *rng_io = rng;
    PathOut out = {rad, hits, nodes, shadow_rays, spec_bounces, glass_refr};
    return out;
}

static PathOut render_pixel(
    const double *prims,
    const Bvh *bvh,
    int px,
    int py,
    int idx,
    int spp,
    double inv_w,
    double inv_h,
    Vec3 cam_pos,
    Vec3 cu,
    Vec3 cv,
    Vec3 cw,
    int *stk
) {
    double aspect = 4.0 / 3.0;
    uint32_t rhi0 = (uint32_t)((uint64_t)idx * 2654435761ULL + 1013904223ULL);
    uint32_t rlo0 = (uint32_t)((uint64_t)idx * 1664525ULL + 374761393ULL);
    Rng64 rng = {rhi0, (rhi0 == 0U && rlo0 == 0U) ? 1U : rlo0};

    Vec3 acc = v3(0.0, 0.0, 0.0);
    int64_t shits = 0;
    int64_t snodes = 0;
    int64_t sshadow = 0;
    int64_t sspec = 0;
    int64_t srefr = 0;

    for (int s = 0; s < spp; s++) {
        rng = rng_next(rng);
        double jx = rng_unit(rng);
        rng = rng_next(rng);
        double jy = rng_unit(rng);
        double u = (((double)px + jx) * inv_w * 2.0 - 1.0) * aspect * 0.56;
        double v = (1.0 - ((double)py + jy) * inv_h * 2.0) * 0.56;
        Vec3 rd = v3_norm(v3_add(v3_add(v3_scale(cu, u), v3_scale(cv, v)), cw));
        PathOut po = trace_path(prims, bvh, cam_pos, rd, &rng, stk);
        acc = v3_add(acc, po.col);
        shits += po.hits;
        snodes += po.nodes;
        sshadow += po.shadow_rays;
        sspec += po.spec_bounces;
        srefr += po.glass_refr;
    }

    double inv_s = 1.0 / (double)spp;
    Vec3 col = v3(
        clamp_d(acc.x * inv_s, 0.0, 100.0),
        clamp_d(acc.y * inv_s, 0.0, 100.0),
        clamp_d(acc.z * inv_s, 0.0, 100.0)
    );
    PathOut out = {col, shits, snodes, sshadow, sspec, srefr};
    return out;
}

static void fnv_byte(uint32_t *hi, uint32_t *lo, int b) {
    uint64_t h = ((uint64_t)(*hi) << 32) | (uint64_t)(*lo);
    h ^= (uint64_t)(b & 255);
    h *= 1099511628211ULL;
    *hi = (uint32_t)(h >> 32);
    *lo = (uint32_t)(h & 0xFFFFFFFFULL);
}

static void fnv_u24(uint32_t *hi, uint32_t *lo, int v) {
    fnv_byte(hi, lo, v & 255);
    fnv_byte(hi, lo, (v >> 8) & 255);
    fnv_byte(hi, lo, (v >> 16) & 255);
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        char c = s[i];
        if (c < '0' || c > '9') return def_val;
        acc = acc * 10 + (int64_t)(c - '0');
        if (acc > 1000000) return def_val;
    }
    return acc > 0 ? (int)acc : def_val;
}

static int to_hdr_q(double x) {
    return (int)(x * 10000.0 + 0.5);
}

int main(int argc, char **argv) {
    int scale = argc > 1 ? parse_pos_int(argv[1], 1) : 1;
    double prims[N_PRIMS * PRIM_STRIDE];
    Bvh bvh;
    build_scene(prims);
    build_bvh(prims, &bvh);

    int width = 96;
    int height = 72;
    int spp = 16 * scale;
    int pixels = width * height;
    double inv_w = 1.0 / (double)width;
    double inv_h = 1.0 / (double)height;

    Vec3 cam_pos = v3(0.0, 1.85, 2.45);
    Vec3 cam_tgt = v3(0.0, 1.35, -0.60);
    Vec3 cw = v3_norm(v3_sub(cam_tgt, cam_pos));
    Vec3 cu = v3_norm(v3_cross(cw, v3(0.0, 1.0, 0.0)));
    Vec3 cv = v3_cross(cu, cw);

    int stk[64];
    int64_t total_hits = 0;
    int64_t total_nodes = 0;
    int64_t total_shadow = 0;
    int64_t total_spec = 0;
    int64_t total_refr = 0;
    int64_t hdr_r = 0;
    int64_t hdr_g = 0;
    int64_t hdr_b = 0;
    uint32_t fhi = 3421674724U;
    uint32_t flo = 2216829733U;

    for (int idx = 0; idx < pixels; idx++) {
        int py = idx / width;
        int px = idx - py * width;
        PathOut po = render_pixel(
            prims, &bvh, px, py, idx, spp, inv_w, inv_h, cam_pos, cu, cv, cw, stk
        );
        int qr = to_hdr_q(po.col.x);
        int qg = to_hdr_q(po.col.y);
        int qb = to_hdr_q(po.col.z);
        fnv_u24(&fhi, &flo, qr);
        fnv_u24(&fhi, &flo, qg);
        fnv_u24(&fhi, &flo, qb);
        total_hits += po.hits;
        total_nodes += po.nodes;
        total_shadow += po.shadow_rays;
        total_spec += po.spec_bounces;
        total_refr += po.glass_refr;
        hdr_r += (int64_t)qr;
        hdr_g += (int64_t)qg;
        hdr_b += (int64_t)qb;
    }

    printf(
        "pathtracer_bvh_mis scale=%d bvh_nodes=%d pixels=%d spp=%d hits=%lld "
        "shadow_rays=%lld bvh_visits=%lld spec=%lld refr=%lld "
        "hdr_r=%lld hdr_g=%lld hdr_b=%lld fnv64=%08x%08x\n",
        scale, bvh.node_count, pixels, spp, (long long)total_hits,
        (long long)total_shadow, (long long)total_nodes, (long long)total_spec,
        (long long)total_refr, (long long)hdr_r, (long long)hdr_g,
        (long long)hdr_b, fhi, flo
    );
    return 0;
}
