/*
 * Physically-Based + Volumetric Scattering BVH Path Tracer (C99 Reference).
 *
 * Deterministic workload (fixed Halton + LCG seeds, zero external inputs, scale=1..8):
 *   - 64-sphere participating-medium studio scene: 5 room proxy spheres, overhead emissive
 *     key-light sphere, 4 hero PBR spheres (brushed gold, glossy cobalt, rough copper,
 *     satin jade), and 54 procedural metallic/dielectric/accent-emissive gallery spheres.
 *   - 8-bin Surface Area Heuristic (SAH) BVH builder (iterative stack, leaf <= 4).
 *   - Iterative near-child-first slab-AABB BVH traversal with analytic ray-sphere intersection
 *     and early-exit shadow rays for Next-Event Estimation (NEE).
 *   - Homogeneous participating volumetric fog box with Beer-Lambert transmittance,
 *     exponential free-flight distance sampling, volumetric NEE, and Henyey-Greenstein
 *     anisotropic phase function sampling (g = 0.55).
 *   - GGX microfacet PBR BRDF (Trowbridge-Reitz NDF, Smith-GGX masking-shadowing,
 *     Fresnel-Schlick) with Cranley-Patterson rotated Halton + LCG sampling, Russian
 *     roulette, ACES filmic tone mapping, and 64-bit FNV-1a checksum.
 *
 * Bit-exact parity with Pure Zed (`render_pbr_volumetric_bvh_path.zed`).
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    IMG_W = 96,
    IMG_H = 64,
    BASE_SPP = 4,
    MAX_DEPTH = 4,
    N_SPHERES = 64,
    LIGHT_IDX = 5,
    MAX_NODES = 256,
    MAX_LEAF = 4,
    N_BINS = 8,
    STACK_CAP = 64
};

static const int64_t LCG_MASK = 2147483647LL;
static const int64_t U32_MASK = 4294967295LL;
static const int64_t FNV_HI = 3421674724LL;
static const int64_t FNV_LO = 2216829733LL;

static const double INF_D = 1.0e30;
static const double T_MIN = 1.0e-4;
static const double C_TRAV = 1.0;
static const double C_ISECT = 1.5;

static const double PI_D = 3.14159265358979323846;
static const double TWO_PI_D = 6.28318530717958647692;
static const double HALF_PI_D = 1.57079632679489661923;
static const double QUARTER_PI_D = 0.78539816339744830962;
static const double INV_PI_D = 0.31830988618379067154;
static const double INV_FOUR_PI_D = 0.07957747154594766788;

static const double SIGMA_S = 0.22;
static const double SIGMA_T = 0.26;
static const double HG_G = 0.55;

typedef struct {
    double x;
    double y;
    double z;
} Vec3;

typedef struct {
    Vec3 mn;
    Vec3 mx;
} Aabb;

typedef struct {
    Vec3 o;
    Vec3 d;
    Vec3 inv;
} Ray;

typedef struct {
    Vec3 albedo;
    Vec3 emission;
    double metallic;
    double roughness;
} Material;

typedef struct {
    double cx[N_SPHERES];
    double cy[N_SPHERES];
    double cz[N_SPHERES];
    double rad[N_SPHERES];
    Material mat[N_SPHERES];
} Scene;

typedef struct {
    double bb[MAX_NODES * 6];
    int64_t tr[MAX_NODES * 4];
    int64_t prim[N_SPHERES];
    int64_t node_count;
    int64_t leaf_prims;
} Bvh;

typedef struct {
    int64_t hi;
    int64_t lo;
} Hash64;

typedef struct {
    int hit;
    int64_t prim_idx;
    double t;
    int64_t nodes_visited;
    int64_t sphere_tests;
} HitRes;

typedef struct {
    int occluded;
    int64_t nodes_visited;
    int64_t sphere_tests;
} ShadowRes;

typedef struct {
    Vec3 col;
    int64_t lcg;
    int64_t surface_hits;
    int64_t vol_scatters;
    int64_t shadow_rays;
    int64_t nodes_visited;
    int64_t sphere_tests;
} PathRes;

static Vec3 v3(double x, double y, double z) {
    Vec3 r;
    r.x = x;
    r.y = y;
    r.z = z;
    return r;
}

static double fmin2(double a, double b) { return a < b ? a : b; }
static double fmax2(double a, double b) { return a > b ? a : b; }
static double fclamp(double x, double lo, double hi) {
    return x < lo ? lo : (x > hi ? hi : x);
}
static double fabs_d(double x) { return x < 0.0 ? -x : x; }

static int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5);
}

static Vec3 vadd(Vec3 a, Vec3 b) { return v3(a.x + b.x, a.y + b.y, a.z + b.z); }
static Vec3 vsub(Vec3 a, Vec3 b) { return v3(a.x - b.x, a.y - b.y, a.z - b.z); }
static Vec3 vmul(Vec3 a, Vec3 b) { return v3(a.x * b.x, a.y * b.y, a.z * b.z); }
static Vec3 vscale(Vec3 a, double s) { return v3(a.x * s, a.y * s, a.z * s); }
static double vdot(Vec3 a, Vec3 b) { return a.x * b.x + a.y * b.y + a.z * b.z; }

static Vec3 vcross(Vec3 a, Vec3 b) {
    return v3(a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x);
}

static Vec3 vnorm(Vec3 a) {
    double l2 = vdot(a, a);
    if (l2 <= 1.0e-24) {
        return v3(0.0, 1.0, 0.0);
    }
    return vscale(a, 1.0 / sqrt(l2));
}

static Vec3 vlerp(Vec3 a, Vec3 b, double t) {
    return v3(a.x + (b.x - a.x) * t, a.y + (b.y - a.y) * t, a.z + (b.z - a.z) * t);
}

static double safe_inv(double d) {
    if (fabs_d(d) < 1.0e-12) {
        return d < 0.0 ? -1.0e12 : 1.0e12;
    }
    return 1.0 / d;
}

static Ray make_ray(Vec3 o, Vec3 d) {
    Ray r;
    r.o = o;
    r.d = d;
    r.inv = v3(safe_inv(d.x), safe_inv(d.y), safe_inv(d.z));
    return r;
}

static int64_t lcg_next(int64_t s) {
    return (((s & LCG_MASK) * 1103515245LL) + 12345LL) & LCG_MASK;
}

static double lcg_u01(int64_t s) {
    return (double)(s & LCG_MASK) / 2147483648.0;
}

static double halton(int64_t index, int64_t base) {
    double f = 1.0;
    double r = 0.0;
    int64_t i = index;
    double inv_b = 1.0 / (double)base;
    while (i > 0) {
        f = f * inv_b;
        r = r + f * (double)(i % base);
        i = i / base;
    }
    return r;
}

static double halton_cp(int64_t index, int64_t base, double shift) {
    double v = halton(index, base) + shift;
    return v >= 1.0 ? v - 1.0 : v;
}

static double fast_exp(double x) {
    if (x < -300.0) {
        return 0.0;
    }
    if (x > 300.0) {
        return 1.0e130;
    }
    int64_t k = round_i64(x * 1.4426950408889634);
    double r = x - (double)k * (2977044471.0 / 4294967296.0)
               - (double)k * 1.9082149292705877e-10;
    double p1 = 1.0 / 362880.0
                + r * (1.0 / 3628800.0 + r * (1.0 / 39916800.0 + r * (1.0 / 479001600.0)));
    double p2 = 1.0 / 120.0
                + r * (1.0 / 720.0 + r * (1.0 / 5040.0 + r * (1.0 / 40320.0 + r * p1)));
    double p = 1.0 + r * (1.0 + r * (0.5 + r * (1.0 / 6.0 + r * (1.0 / 24.0 + r * p2))));
    int64_t e = k >= 0 ? k : -k;
    double base = k >= 0 ? 2.0 : 0.5;
    double acc = 1.0;
    while (e > 0) {
        if ((e & 1LL) != 0) {
            acc = acc * base;
        }
        int64_t ne = e >> 1;
        e = ne;
        if (ne > 0) {
            base = base * base;
        }
    }
    return p * acc;
}

static double fast_log(double x) {
    if (x <= 1.0e-300) {
        return -690.7755278982137;
    }
    double m = x;
    int64_t e = 0;
    while (m >= 2.0) {
        m = m * 0.5;
        e = e + 1;
    }
    while (m < 1.0) {
        m = m * 2.0;
        e = e - 1;
    }
    double t = (m - 1.0) / (m + 1.0);
    double t2 = t * t;
    double p1 = 1.0 / 9.0 + t2 * (1.0 / 11.0 + t2 / 13.0);
    double poly = 1.0 + t2 * (1.0 / 3.0 + t2 * (1.0 / 5.0 + t2 * (1.0 / 7.0 + t2 * p1)));
    return 2.0 * t * poly + (double)e * 0.6931471805599453;
}

static void sincos_turns(double u, double *out_c, double *out_s) {
    double x;
    double csign;
    double ssign;
    if (u < 0.25) {
        x = u * TWO_PI_D;
        csign = 1.0;
        ssign = 1.0;
    } else if (u < 0.5) {
        x = (0.5 - u) * TWO_PI_D;
        csign = -1.0;
        ssign = 1.0;
    } else if (u < 0.75) {
        x = (u - 0.5) * TWO_PI_D;
        csign = -1.0;
        ssign = -1.0;
    } else {
        x = (1.0 - u) * TWO_PI_D;
        csign = 1.0;
        ssign = -1.0;
    }
    int swap = x > QUARTER_PI_D;
    double y = swap ? (HALF_PI_D - x) : x;
    double y2 = y * y;
    double pc = 1.0
                + y2 * (-0.5
                        + y2 * (0.041666666666666664
                                + y2 * (-0.001388888888888889
                                        + y2 * (2.48015873015873e-5
                                                + y2 * (-2.7557319223985893e-7
                                                        + y2 * 2.08767569878681e-9)))));
    double ps = y * (1.0
                     + y2 * (-0.16666666666666666
                             + y2 * (0.008333333333333333
                                     + y2 * (-0.0001984126984126984
                                             + y2 * (2.755731922398589e-6
                                                     + y2 * (-2.505210838544172e-8
                                                             + y2 * 1.6059043836821613e-10))))));
    double c0 = swap ? ps : pc;
    double s0 = swap ? pc : ps;
    *out_c = csign * c0;
    *out_s = ssign * s0;
}

static Hash64 fnv_byte(Hash64 h, int64_t b) {
    int64_t xlo = h.lo ^ (b & 255LL);
    int64_t xhi = h.hi;
    int64_t plo = xlo * 435LL;
    int64_t nhi = (xhi * 435LL + xlo * 256LL + (plo >> 32)) & U32_MASK;
    Hash64 r;
    r.hi = nhi;
    r.lo = plo & U32_MASK;
    return r;
}

static Hash64 fnv_i64(Hash64 h, int64_t v) {
    Hash64 acc = h;
    for (int k = 0; k < 8; ++k) {
        acc = fnv_byte(acc, (v >> (k * 8)) & 255LL);
    }
    return acc;
}

static Material make_mat(Vec3 albedo, Vec3 emission, double metallic, double roughness) {
    Material m;
    m.albedo = albedo;
    m.emission = emission;
    m.metallic = metallic;
    m.roughness = roughness;
    return m;
}

static void set_sphere(Scene *sc, int64_t i, Vec3 c, double r, Material m) {
    sc->cx[i] = c.x;
    sc->cy[i] = c.y;
    sc->cz[i] = c.z;
    sc->rad[i] = r;
    sc->mat[i] = m;
}

static void build_scene(Scene *sc) {
    Vec3 z = v3(0.0, 0.0, 0.0);
    set_sphere(sc, 0, v3(0.0, -100.0, 0.0), 100.0,
               make_mat(v3(0.76, 0.74, 0.70), z, 0.0, 0.85));
    set_sphere(sc, 1, v3(-103.2, 1.5, 0.0), 100.0,
               make_mat(v3(0.74, 0.16, 0.14), z, 0.0, 0.82));
    set_sphere(sc, 2, v3(103.2, 1.5, 0.0), 100.0,
               make_mat(v3(0.15, 0.68, 0.24), z, 0.0, 0.82));
    set_sphere(sc, 3, v3(0.0, 1.5, -103.8), 100.0,
               make_mat(v3(0.62, 0.66, 0.72), z, 0.0, 0.85));
    set_sphere(sc, 4, v3(0.0, 103.6, 0.0), 100.0,
               make_mat(v3(0.72, 0.71, 0.68), z, 0.0, 0.88));
    set_sphere(sc, 5, v3(0.0, 2.95, -0.45), 0.55,
               make_mat(v3(1.0, 0.96, 0.88), v3(18.0, 16.2, 13.0), 0.0, 0.50));
    set_sphere(sc, 6, v3(-0.95, 0.58, -0.85), 0.58,
               make_mat(v3(0.95, 0.74, 0.28), z, 0.94, 0.18));
    set_sphere(sc, 7, v3(0.92, 0.52, -0.65), 0.52,
               make_mat(v3(0.14, 0.34, 0.88), z, 0.08, 0.10));
    set_sphere(sc, 8, v3(0.05, 0.44, -1.65), 0.44,
               make_mat(v3(0.86, 0.45, 0.26), z, 0.88, 0.40));
    set_sphere(sc, 9, v3(-0.10, 0.34, 0.18), 0.34,
               make_mat(v3(0.22, 0.74, 0.56), z, 0.14, 0.26));

    int64_t rng = 987654321LL;
    for (int64_t i = 10; i < N_SPHERES; ++i) {
        int64_t k = i - 10;
        rng = lcg_next(rng);
        double u_ang = halton(k + 1, 2);
        double u_rad = halton(k + 1, 3);
        double u_y = halton(k + 1, 5);
        double ca = 0.0;
        double sa = 0.0;
        sincos_turns(u_ang, &ca, &sa);
        double ring_r = 0.95 + 1.55 * u_rad;
        double px = ca * ring_r;
        double pz = -0.85 + sa * ring_r * 0.85;
        double sr = 0.13 + 0.14 * lcg_u01(rng);
        double py = sr + u_y * 1.85;
        rng = lcg_next(rng);
        double cr = 0.18 + 0.78 * lcg_u01(rng);
        rng = lcg_next(rng);
        double cg = 0.18 + 0.78 * lcg_u01(rng);
        rng = lcg_next(rng);
        double cb = 0.18 + 0.78 * lcg_u01(rng);
        rng = lcg_next(rng);
        double met = lcg_u01(rng) > 0.55 ? (0.75 + 0.20 * lcg_u01(rng)) : 0.05;
        rng = lcg_next(rng);
        double rgh = 0.08 + 0.62 * lcg_u01(rng);
        Vec3 em = (k % 18 == 7) ? v3(4.5, 3.2, 1.6) : z;
        set_sphere(sc, i, v3(px, py, pz), sr, make_mat(v3(cr, cg, cb), em, met, rgh));
    }
}

static Aabb aabb_empty(void) {
    Aabb b;
    b.mn = v3(INF_D, INF_D, INF_D);
    b.mx = v3(-INF_D, -INF_D, -INF_D);
    return b;
}

static Aabb aabb_grow_pt(Aabb b, Vec3 p) {
    Aabb r;
    r.mn = v3(fmin2(b.mn.x, p.x), fmin2(b.mn.y, p.y), fmin2(b.mn.z, p.z));
    r.mx = v3(fmax2(b.mx.x, p.x), fmax2(b.mx.y, p.y), fmax2(b.mx.z, p.z));
    return r;
}

static Aabb aabb_union(Aabb a, Aabb b) {
    Aabb r;
    r.mn = v3(fmin2(a.mn.x, b.mn.x), fmin2(a.mn.y, b.mn.y), fmin2(a.mn.z, b.mn.z));
    r.mx = v3(fmax2(a.mx.x, b.mx.x), fmax2(a.mx.y, b.mx.y), fmax2(a.mx.z, b.mx.z));
    return r;
}

static double aabb_area(Aabb b) {
    double dx = b.mx.x - b.mn.x;
    double dy = b.mx.y - b.mn.y;
    double dz = b.mx.z - b.mn.z;
    if (dx <= 0.0 || dy <= 0.0 || dz <= 0.0) {
        return 0.0;
    }
    return 2.0 * (dx * dy + dy * dz + dz * dx);
}

static Aabb sphere_bounds(const Scene *sc, int64_t idx) {
    double r = sc->rad[idx];
    Aabb b;
    b.mn = v3(sc->cx[idx] - r, sc->cy[idx] - r, sc->cz[idx] - r);
    b.mx = v3(sc->cx[idx] + r, sc->cy[idx] + r, sc->cz[idx] + r);
    return b;
}

static Vec3 sphere_centroid(const Scene *sc, int64_t idx) {
    return v3(sc->cx[idx], sc->cy[idx], sc->cz[idx]);
}

static double axis_val(Vec3 v, int64_t ax) {
    if (ax == 0) {
        return v.x;
    }
    return ax == 1 ? v.y : v.z;
}

static int64_t bin_of(double cv, double cmin, double inv_ext) {
    int64_t b = (int64_t)((cv - cmin) * inv_ext * (double)N_BINS);
    return b < 0 ? 0 : (b >= N_BINS ? N_BINS - 1 : b);
}

static void sah_split(const Scene *sc, const int64_t *prim, int64_t start, int64_t count,
                      Aabb node_bb, Aabb cent_bb, double *out_cost, int64_t *out_axis,
                      double *out_pos) {
    double parent_area = aabb_area(node_bb);
    double inv_parent = parent_area > 1.0e-12 ? (1.0 / parent_area) : 0.0;
    double best_cost = INF_D;
    int64_t best_axis = -1;
    double best_pos = 0.0;

    for (int64_t ax = 0; ax < 3; ++ax) {
        double cmin = axis_val(cent_bb.mn, ax);
        double cmax = axis_val(cent_bb.mx, ax);
        double ext = cmax - cmin;
        if (ext <= 1.0e-7) {
            continue;
        }
        double inv_ext = 1.0 / ext;
        int64_t bcnt[N_BINS];
        Aabb bbb[N_BINS];
        for (int64_t b = 0; b < N_BINS; ++b) {
            bcnt[b] = 0;
            bbb[b] = aabb_empty();
        }
        for (int64_t k = 0; k < count; ++k) {
            int64_t pid = prim[start + k];
            int64_t bi = bin_of(axis_val(sphere_centroid(sc, pid), ax), cmin, inv_ext);
            bcnt[bi] += 1;
            bbb[bi] = aabb_union(bbb[bi], sphere_bounds(sc, pid));
        }
        double r_area[N_BINS];
        int64_t r_cnt[N_BINS];
        Aabb r_box = aabb_empty();
        int64_t r_sum = 0;
        for (int64_t b = N_BINS - 1; b >= 0; --b) {
            if (bcnt[b] > 0) {
                r_box = aabb_union(r_box, bbb[b]);
                r_sum += bcnt[b];
            }
            r_area[b] = aabb_area(r_box);
            r_cnt[b] = r_sum;
        }
        Aabb l_box = aabb_empty();
        int64_t l_sum = 0;
        for (int64_t s = 0; s < N_BINS - 1; ++s) {
            if (bcnt[s] > 0) {
                l_box = aabb_union(l_box, bbb[s]);
                l_sum += bcnt[s];
            }
            int64_t rc = r_cnt[s + 1];
            if (l_sum > 0 && rc > 0) {
                double cost = C_TRAV
                              + C_ISECT * (aabb_area(l_box) * (double)l_sum
                                           + r_area[s + 1] * (double)rc)
                                    * inv_parent;
                if (cost < best_cost) {
                    best_cost = cost;
                    best_axis = ax;
                    best_pos = cmin + ext * (double)(s + 1) / (double)N_BINS;
                }
            }
        }
    }
    *out_cost = best_cost;
    *out_axis = best_axis;
    *out_pos = best_pos;
}

static void build_bvh(const Scene *sc, Bvh *bvh) {
    for (int64_t i = 0; i < N_SPHERES; ++i) {
        bvh->prim[i] = i;
    }
    bvh->node_count = 1;
    bvh->leaf_prims = 0;

    int64_t stk_node[STACK_CAP];
    int64_t stk_start[STACK_CAP];
    int64_t stk_count[STACK_CAP];
    int64_t sp = 1;
    stk_node[0] = 0;
    stk_start[0] = 0;
    stk_count[0] = N_SPHERES;

    while (sp > 0) {
        sp -= 1;
        int64_t ni = stk_node[sp];
        int64_t start = stk_start[sp];
        int64_t count = stk_count[sp];

        Aabb nbb = aabb_empty();
        Aabb cbb = aabb_empty();
        for (int64_t k = 0; k < count; ++k) {
            int64_t pid = bvh->prim[start + k];
            nbb = aabb_union(nbb, sphere_bounds(sc, pid));
            cbb = aabb_grow_pt(cbb, sphere_centroid(sc, pid));
        }
        int64_t b6 = ni * 6;
        bvh->bb[b6 + 0] = nbb.mn.x;
        bvh->bb[b6 + 1] = nbb.mn.y;
        bvh->bb[b6 + 2] = nbb.mn.z;
        bvh->bb[b6 + 3] = nbb.mx.x;
        bvh->bb[b6 + 4] = nbb.mx.y;
        bvh->bb[b6 + 5] = nbb.mx.z;

        double leaf_cost = C_ISECT * (double)count;
        int make_leaf = (count <= MAX_LEAF || bvh->node_count + 2 > MAX_NODES);
        double best_cost = INF_D;
        int64_t best_axis = -1;
        double best_pos = 0.0;
        if (!make_leaf) {
            sah_split(sc, bvh->prim, start, count, nbb, cbb, &best_cost, &best_axis, &best_pos);
            if (best_axis < 0 || best_cost >= leaf_cost) {
                make_leaf = 1;
            }
        }

        if (make_leaf) {
            int64_t t4 = ni * 4;
            bvh->tr[t4 + 0] = -1;
            bvh->tr[t4 + 1] = -1;
            bvh->tr[t4 + 2] = start;
            bvh->tr[t4 + 3] = count;
            bvh->leaf_prims += count;
        } else {
            int64_t i = start;
            int64_t j = start + count - 1;
            while (i <= j) {
                double cv = axis_val(sphere_centroid(sc, bvh->prim[i]), best_axis);
                if (cv < best_pos) {
                    i += 1;
                } else {
                    int64_t tmp = bvh->prim[i];
                    bvh->prim[i] = bvh->prim[j];
                    bvh->prim[j] = tmp;
                    j -= 1;
                }
            }
            int64_t mid = i;
            if (mid <= start || mid >= start + count) {
                mid = start + (count >> 1);
            }
            int64_t left_idx = bvh->node_count;
            int64_t right_idx = bvh->node_count + 1;
            bvh->node_count += 2;

            int64_t t4 = ni * 4;
            bvh->tr[t4 + 0] = left_idx;
            bvh->tr[t4 + 1] = right_idx;
            bvh->tr[t4 + 2] = 0;
            bvh->tr[t4 + 3] = 0;

            stk_node[sp] = right_idx;
            stk_start[sp] = mid;
            stk_count[sp] = start + count - mid;
            sp += 1;
            stk_node[sp] = left_idx;
            stk_start[sp] = start;
            stk_count[sp] = mid - start;
            sp += 1;
        }
    }
}

static double slab_hit(const Bvh *bvh, int64_t ni, Ray r, double t_max) {
    int64_t b6 = ni * 6;
    double tx0 = (bvh->bb[b6 + 0] - r.o.x) * r.inv.x;
    double tx1 = (bvh->bb[b6 + 3] - r.o.x) * r.inv.x;
    double tmin = fmax2(T_MIN, fmin2(tx0, tx1));
    double tmax = fmin2(t_max, fmax2(tx0, tx1));

    double ty0 = (bvh->bb[b6 + 1] - r.o.y) * r.inv.y;
    double ty1 = (bvh->bb[b6 + 4] - r.o.y) * r.inv.y;
    tmin = fmax2(tmin, fmin2(ty0, ty1));
    tmax = fmin2(tmax, fmax2(ty0, ty1));

    double tz0 = (bvh->bb[b6 + 2] - r.o.z) * r.inv.z;
    double tz1 = (bvh->bb[b6 + 5] - r.o.z) * r.inv.z;
    tmin = fmax2(tmin, fmin2(tz0, tz1));
    tmax = fmin2(tmax, fmax2(tz0, tz1));

    return tmax >= tmin ? tmin : INF_D;
}

static int ray_vol_box(Ray r, double t_limit, double *out_enter, double *out_exit) {
    double tx0 = (-2.6 - r.o.x) * r.inv.x;
    double tx1 = (2.6 - r.o.x) * r.inv.x;
    double tmin = fmax2(T_MIN, fmin2(tx0, tx1));
    double tmax = fmin2(t_limit, fmax2(tx0, tx1));

    double ty0 = (0.0 - r.o.y) * r.inv.y;
    double ty1 = (2.9 - r.o.y) * r.inv.y;
    tmin = fmax2(tmin, fmin2(ty0, ty1));
    tmax = fmin2(tmax, fmax2(ty0, ty1));

    double tz0 = (-2.6 - r.o.z) * r.inv.z;
    double tz1 = (2.6 - r.o.z) * r.inv.z;
    tmin = fmax2(tmin, fmin2(tz0, tz1));
    tmax = fmin2(tmax, fmax2(tz0, tz1));

    if (tmax > tmin + 1.0e-6) {
        *out_enter = tmin;
        *out_exit = tmax;
        return 1;
    }
    *out_enter = 0.0;
    *out_exit = 0.0;
    return 0;
}

static double intersect_sphere(const Scene *sc, int64_t idx, Ray r, double t_max) {
    double ocx = r.o.x - sc->cx[idx];
    double ocy = r.o.y - sc->cy[idx];
    double ocz = r.o.z - sc->cz[idx];
    double b = ocx * r.d.x + ocy * r.d.y + ocz * r.d.z;
    double rad = sc->rad[idx];
    double c = ocx * ocx + ocy * ocy + ocz * ocz - rad * rad;
    double disc = b * b - c;
    if (disc < 0.0) {
        return INF_D;
    }
    double sd = sqrt(disc);
    double t0 = -b - sd;
    if (t0 > T_MIN && t0 < t_max) {
        return t0;
    }
    double t1 = -b + sd;
    if (t1 > T_MIN && t1 < t_max) {
        return t1;
    }
    return INF_D;
}

static HitRes bvh_intersect(const Scene *sc, const Bvh *bvh, Ray r) {
    HitRes res;
    res.hit = 0;
    res.prim_idx = -1;
    res.t = INF_D;
    res.nodes_visited = 0;
    res.sphere_tests = 0;

    if (slab_hit(bvh, 0, r, INF_D) >= INF_D) {
        return res;
    }
    int64_t stk[STACK_CAP];
    int64_t sp = 1;
    stk[0] = 0;

    while (sp > 0) {
        sp -= 1;
        int64_t ni = stk[sp];
        res.nodes_visited += 1;
        int64_t t4 = ni * 4;
        int64_t cnt = bvh->tr[t4 + 3];
        if (cnt > 0) {
            int64_t start = bvh->tr[t4 + 2];
            for (int64_t k = 0; k < cnt; ++k) {
                int64_t pid = bvh->prim[start + k];
                res.sphere_tests += 1;
                double th = intersect_sphere(sc, pid, r, res.t);
                if (th < res.t) {
                    res.hit = 1;
                    res.prim_idx = pid;
                    res.t = th;
                }
            }
        } else {
            int64_t lc = bvh->tr[t4 + 0];
            int64_t rc = bvh->tr[t4 + 1];
            double dl = slab_hit(bvh, lc, r, res.t);
            double dr = slab_hit(bvh, rc, r, res.t);
            int hl = dl < res.t;
            int hr = dr < res.t;
            if (hl && hr) {
                if (dl < dr) {
                    stk[sp++] = rc;
                    stk[sp++] = lc;
                } else {
                    stk[sp++] = lc;
                    stk[sp++] = rc;
                }
            } else if (hl) {
                stk[sp++] = lc;
            } else if (hr) {
                stk[sp++] = rc;
            }
        }
    }
    return res;
}

static ShadowRes bvh_occluded(const Scene *sc, const Bvh *bvh, Ray r, double t_max,
                              int64_t ignore_id) {
    ShadowRes res;
    res.occluded = 0;
    res.nodes_visited = 0;
    res.sphere_tests = 0;

    if (slab_hit(bvh, 0, r, t_max) >= t_max) {
        return res;
    }
    int64_t stk[STACK_CAP];
    int64_t sp = 1;
    stk[0] = 0;

    while (sp > 0 && !res.occluded) {
        sp -= 1;
        int64_t ni = stk[sp];
        res.nodes_visited += 1;
        int64_t t4 = ni * 4;
        int64_t cnt = bvh->tr[t4 + 3];
        if (cnt > 0) {
            int64_t start = bvh->tr[t4 + 2];
            for (int64_t k = 0; k < cnt && !res.occluded; ++k) {
                int64_t pid = bvh->prim[start + k];
                if (pid == ignore_id) {
                    continue;
                }
                res.sphere_tests += 1;
                double th = intersect_sphere(sc, pid, r, t_max);
                if (th < t_max) {
                    res.occluded = 1;
                }
            }
        } else {
            int64_t lc = bvh->tr[t4 + 0];
            int64_t rc = bvh->tr[t4 + 1];
            double dl = slab_hit(bvh, lc, r, t_max);
            double dr = slab_hit(bvh, rc, r, t_max);
            if (dl < t_max) {
                stk[sp++] = lc;
            }
            if (dr < t_max) {
                stk[sp++] = rc;
            }
        }
    }
    return res;
}

static void make_onb(Vec3 n, Vec3 *out_t, Vec3 *out_b) {
    Vec3 up = fabs_d(n.y) < 0.9 ? v3(0.0, 1.0, 0.0) : v3(1.0, 0.0, 0.0);
    Vec3 t = vnorm(vcross(up, n));
    Vec3 b = vcross(n, t);
    *out_t = t;
    *out_b = b;
}

static Vec3 fresnel_schlick(Vec3 f0, double cos_t) {
    double m = fclamp(1.0 - cos_t, 0.0, 1.0);
    double m2 = m * m;
    double m5 = m2 * m2 * m;
    return v3(f0.x + (1.0 - f0.x) * m5, f0.y + (1.0 - f0.y) * m5, f0.z + (1.0 - f0.z) * m5);
}

static double ggx_d(double ndoth, double a2) {
    double d = ndoth * ndoth * (a2 - 1.0) + 1.0;
    return a2 / (PI_D * d * d + 1.0e-12);
}

static double ggx_g1(double ndotx, double k) {
    return ndotx / (ndotx * (1.0 - k) + k + 1.0e-12);
}

static Vec3 eval_ggx_brdf(Material mat, Vec3 n, Vec3 v, Vec3 l) {
    double ndotl = vdot(n, l);
    double ndotv = vdot(n, v);
    if (ndotl <= 1.0e-6 || ndotv <= 1.0e-6) {
        return v3(0.0, 0.0, 0.0);
    }
    Vec3 h = vnorm(vadd(v, l));
    double ndoth = fmax2(0.0, vdot(n, h));
    double vdoth = fmax2(0.0, vdot(v, h));
    double r = fclamp(mat.roughness, 0.05, 1.0);
    double a = r * r;
    double a2 = a * a;
    double k = (r + 1.0) * (r + 1.0) * 0.125;

    Vec3 f0 = vlerp(v3(0.04, 0.04, 0.04), mat.albedo, mat.metallic);
    Vec3 f = fresnel_schlick(f0, vdoth);
    double d = ggx_d(ndoth, a2);
    double g = ggx_g1(ndotv, k) * ggx_g1(ndotl, k);
    double spec_scale = (d * g) / (4.0 * ndotv * ndotl + 1.0e-6);
    Vec3 spec = vscale(f, spec_scale);

    double kd_s = (1.0 - mat.metallic) * INV_PI_D;
    Vec3 kd = v3((1.0 - f.x) * kd_s, (1.0 - f.y) * kd_s, (1.0 - f.z) * kd_s);
    Vec3 diff = vmul(kd, mat.albedo);
    return vadd(diff, spec);
}

static double hg_phase(double cos_t, double g) {
    double g2 = g * g;
    double denom = 1.0 + g2 - 2.0 * g * cos_t;
    return INV_FOUR_PI_D * (1.0 - g2) / (denom * sqrt(fmax2(denom, 1.0e-12)));
}

static Vec3 sample_hg(Vec3 dir, double g, double u1, double u2) {
    double cos_t;
    if (fabs_d(g) < 1.0e-4) {
        cos_t = 1.0 - 2.0 * u1;
    } else {
        double sq = (1.0 - g * g) / (1.0 - g + 2.0 * g * u1);
        cos_t = (1.0 + g * g - sq * sq) / (2.0 * g);
    }
    cos_t = fclamp(cos_t, -1.0, 1.0);
    double sin_t = sqrt(fmax2(0.0, 1.0 - cos_t * cos_t));
    double cphi = 0.0;
    double sphi = 0.0;
    sincos_turns(u2, &cphi, &sphi);
    Vec3 t;
    Vec3 b;
    make_onb(dir, &t, &b);
    return vnorm(vadd(vadd(vscale(t, sin_t * cphi), vscale(b, sin_t * sphi)),
                      vscale(dir, cos_t)));
}

static Vec3 sample_cosine(Vec3 n, double u1, double u2) {
    double r = sqrt(fclamp(u1, 0.0, 1.0));
    double cphi = 0.0;
    double sphi = 0.0;
    sincos_turns(u2, &cphi, &sphi);
    double z = sqrt(fmax2(0.0, 1.0 - u1));
    Vec3 t;
    Vec3 b;
    make_onb(n, &t, &b);
    return vnorm(vadd(vadd(vscale(t, r * cphi), vscale(b, r * sphi)), vscale(n, z)));
}

static Vec3 sample_ggx_half(Vec3 n, double roughness, double u1, double u2) {
    double r = fclamp(roughness, 0.05, 1.0);
    double a = r * r;
    double a2 = a * a;
    double cos2 = (1.0 - u1) / (1.0 + (a2 - 1.0) * u1 + 1.0e-12);
    double cos_t = sqrt(fclamp(cos2, 0.0, 1.0));
    double sin_t = sqrt(fmax2(0.0, 1.0 - cos2));
    double cphi = 0.0;
    double sphi = 0.0;
    sincos_turns(u2, &cphi, &sphi);
    Vec3 t;
    Vec3 b;
    make_onb(n, &t, &b);
    return vnorm(vadd(vadd(vscale(t, sin_t * cphi), vscale(b, sin_t * sphi)), vscale(n, cos_t)));
}

static double vol_transmittance(Ray r, double t_dist) {
    double te = 0.0;
    double tx = 0.0;
    if (!ray_vol_box(r, t_dist, &te, &tx)) {
        return 1.0;
    }
    return fast_exp(-SIGMA_T * (tx - te));
}

static Vec3 sample_light_point(const Scene *sc, double u1, double u2, Vec3 *out_ln) {
    Vec3 lc = v3(sc->cx[LIGHT_IDX], sc->cy[LIGHT_IDX], sc->cz[LIGHT_IDX]);
    double lr = sc->rad[LIGHT_IDX];
    double cos_t = -fclamp(u1, 0.05, 1.0);
    double sin_t = sqrt(fmax2(0.0, 1.0 - cos_t * cos_t));
    double cphi = 0.0;
    double sphi = 0.0;
    sincos_turns(u2, &cphi, &sphi);
    Vec3 ln = v3(sin_t * cphi, cos_t, sin_t * sphi);
    *out_ln = ln;
    return vadd(lc, vscale(ln, lr));
}

static PathRes trace_path(const Scene *sc, const Bvh *bvh, Ray ray0, int64_t lcg0,
                          int64_t h_idx, double cp1, double cp2) {
    PathRes res;
    res.col = v3(0.0, 0.0, 0.0);
    res.lcg = lcg0;
    res.surface_hits = 0;
    res.vol_scatters = 0;
    res.shadow_rays = 0;
    res.nodes_visited = 0;
    res.sphere_tests = 0;

    Ray ray = ray0;
    Vec3 thru = v3(1.0, 1.0, 1.0);
    double light_area = TWO_PI_D * sc->rad[LIGHT_IDX] * sc->rad[LIGHT_IDX];
    Vec3 light_em = sc->mat[LIGHT_IDX].emission;
    double vol_albedo = SIGMA_S / SIGMA_T;

    for (int64_t depth = 0; depth < MAX_DEPTH; ++depth) {
        HitRes hit = bvh_intersect(sc, bvh, ray);
        res.nodes_visited += hit.nodes_visited;
        res.sphere_tests += hit.sphere_tests;

        double t_lim = hit.hit ? hit.t : 25.0;
        double te = 0.0;
        double tx = 0.0;
        int in_vol = ray_vol_box(ray, t_lim, &te, &tx);

        int scattered_vol = 0;
        if (in_vol) {
            res.lcg = lcg_next(res.lcg);
            double uv = depth == 0 ? halton_cp(h_idx, 5, cp1) : lcg_u01(res.lcg);
            double t_med = -fast_log(fmax2(1.0 - uv, 1.0e-6)) / SIGMA_T;
            if (te + t_med < tx) {
                scattered_vol = 1;
                res.vol_scatters += 1;
                Vec3 vp = vadd(ray.o, vscale(ray.d, te + t_med));
                thru = vscale(thru, vol_albedo);

                /* Volumetric NEE to overhead key light */
                res.lcg = lcg_next(res.lcg);
                double lu1 = lcg_u01(res.lcg);
                res.lcg = lcg_next(res.lcg);
                double lu2 = lcg_u01(res.lcg);
                Vec3 ln;
                Vec3 lp = sample_light_point(sc, lu1, lu2, &ln);
                Vec3 to_l = vsub(lp, vp);
                double dist2 = vdot(to_l, to_l);
                double dist = sqrt(fmax2(dist2, 1.0e-12));
                Vec3 ldir = vscale(to_l, 1.0 / dist);
                double cos_l = vdot(ln, vscale(ldir, -1.0));
                if (cos_l > 1.0e-4) {
                    Ray sray = make_ray(vp, ldir);
                    ShadowRes sh = bvh_occluded(sc, bvh, sray, dist - 2.0e-3, LIGHT_IDX);
                    res.shadow_rays += 1;
                    res.nodes_visited += sh.nodes_visited;
                    res.sphere_tests += sh.sphere_tests;
                    if (!sh.occluded) {
                        double tr = vol_transmittance(sray, dist);
                        double ph = hg_phase(vdot(ray.d, ldir), HG_G);
                        double gterm = (cos_l * light_area) / (dist2 + 1.0e-6);
                        Vec3 contrib = vmul(thru, vscale(light_em, ph * tr * gterm));
                        res.col = vadd(res.col, contrib);
                    }
                }

                /* Henyey-Greenstein phase scatter bounce */
                res.lcg = lcg_next(res.lcg);
                double pu1 = depth == 0 ? halton_cp(h_idx, 7, cp2) : lcg_u01(res.lcg);
                res.lcg = lcg_next(res.lcg);
                double pu2 = lcg_u01(res.lcg);
                Vec3 ndir = sample_hg(ray.d, HG_G, pu1, pu2);
                ray = make_ray(vp, ndir);
            } else {
                double tr = fast_exp(-SIGMA_T * (tx - te));
                thru = vscale(thru, tr);
            }
        }

        if (!scattered_vol) {
            if (!hit.hit) {
                double sky_t = 0.5 * (ray.d.y + 1.0);
                Vec3 sky = vlerp(v3(0.05, 0.06, 0.09), v3(0.14, 0.19, 0.28), sky_t);
                res.col = vadd(res.col, vmul(thru, sky));
                break;
            }
            res.surface_hits += 1;
            int64_t pid = hit.prim_idx;
            Material mat = sc->mat[pid];
            Vec3 hp = vadd(ray.o, vscale(ray.d, hit.t));
            Vec3 cen = v3(sc->cx[pid], sc->cy[pid], sc->cz[pid]);
            Vec3 n = vnorm(vsub(hp, cen));
            if (vdot(n, ray.d) > 0.0) {
                n = vscale(n, -1.0);
            }
            Vec3 wo = vscale(ray.d, -1.0);

            if (mat.emission.x + mat.emission.y + mat.emission.z > 0.0) {
                if (depth == 0) {
                    res.col = vadd(res.col, vmul(thru, mat.emission));
                } else {
                    res.col = vadd(res.col, vmul(thru, vscale(mat.emission, 0.35)));
                }
                break;
            }

            /* Surface NEE to key light */
            res.lcg = lcg_next(res.lcg);
            double lu1 = depth == 0 ? halton_cp(h_idx, 11, cp1) : lcg_u01(res.lcg);
            res.lcg = lcg_next(res.lcg);
            double lu2 = depth == 0 ? halton_cp(h_idx, 13, cp2) : lcg_u01(res.lcg);
            Vec3 ln;
            Vec3 lp = sample_light_point(sc, lu1, lu2, &ln);
            Vec3 to_l = vsub(lp, hp);
            double dist2 = vdot(to_l, to_l);
            double dist = sqrt(fmax2(dist2, 1.0e-12));
            Vec3 ldir = vscale(to_l, 1.0 / dist);
            double ndotl = vdot(n, ldir);
            double cos_l = vdot(ln, vscale(ldir, -1.0));
            if (ndotl > 1.0e-4 && cos_l > 1.0e-4) {
                Ray sray = make_ray(vadd(hp, vscale(n, 2.0e-4)), ldir);
                ShadowRes sh = bvh_occluded(sc, bvh, sray, dist - 2.0e-3, LIGHT_IDX);
                res.shadow_rays += 1;
                res.nodes_visited += sh.nodes_visited;
                res.sphere_tests += sh.sphere_tests;
                if (!sh.occluded) {
                    double tr = vol_transmittance(sray, dist);
                    Vec3 brdf = eval_ggx_brdf(mat, n, wo, ldir);
                    double gterm = (ndotl * cos_l * light_area) / (dist2 + 1.0e-6);
                    res.col = vadd(res.col, vmul(thru, vmul(brdf, vscale(light_em, tr * gterm))));
                }
            }

            /* BSDF importance sampling: GGX specular vs cosine diffuse */
            double spec_p = fclamp(0.15 + 0.75 * mat.metallic + 0.25 * (1.0 - mat.roughness),
                                   0.10, 0.90);
            res.lcg = lcg_next(res.lcg);
            double uc = lcg_u01(res.lcg);
            res.lcg = lcg_next(res.lcg);
            double bu1 = lcg_u01(res.lcg);
            res.lcg = lcg_next(res.lcg);
            double bu2 = lcg_u01(res.lcg);

            Vec3 wi;
            Vec3 weight;
            if (uc < spec_p) {
                Vec3 h = sample_ggx_half(n, mat.roughness, bu1, bu2);
                wi = vnorm(vsub(vscale(h, 2.0 * vdot(wo, h)), wo));
                double ndotl_b = vdot(n, wi);
                if (ndotl_b <= 1.0e-4) {
                    break;
                }
                Vec3 f0 = vlerp(v3(0.04, 0.04, 0.04), mat.albedo, mat.metallic);
                Vec3 f = fresnel_schlick(f0, fmax2(0.0, vdot(wo, h)));
                double r = fclamp(mat.roughness, 0.05, 1.0);
                double k = (r + 1.0) * (r + 1.0) * 0.125;
                double ndotv = fmax2(1.0e-4, vdot(n, wo));
                double ndoth = fmax2(1.0e-4, vdot(n, h));
                double vdoth = fmax2(1.0e-4, vdot(wo, h));
                double g = ggx_g1(ndotv, k) * ggx_g1(ndotl_b, k);
                double w_s = fclamp((g * vdoth) / (ndotv * ndoth * spec_p + 1.0e-6), 0.0, 4.0);
                weight = vscale(f, w_s);
            } else {
                wi = sample_cosine(n, bu1, bu2);
                double kd_s = (1.0 - mat.metallic) / (1.0 - spec_p + 1.0e-6);
                weight = vscale(mat.albedo, fclamp(kd_s, 0.0, 4.0));
            }
            thru = vmul(thru, weight);
            ray = make_ray(vadd(hp, vscale(n, 2.0e-4)), wi);
        }

        if (depth >= 2) {
            double max_c = fmax2(thru.x, fmax2(thru.y, thru.z));
            double p_rr = fclamp(max_c, 0.15, 0.92);
            res.lcg = lcg_next(res.lcg);
            if (lcg_u01(res.lcg) > p_rr) {
                break;
            }
            thru = vscale(thru, 1.0 / p_rr);
        }
    }
    return res;
}

static int64_t quantize_chan(double c) {
    double x = fmax2(0.0, c);
    double tm = x * (2.51 * x + 0.03) / (x * (2.43 * x + 0.59) + 0.14);
    double g = sqrt(fclamp(tm, 0.0, 1.0));
    int64_t iv = (int64_t)(g * 255.0 + 0.5);
    return iv < 0 ? 0 : (iv > 255 ? 255 : iv);
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || !s[0]) {
        return def_val;
    }
    int64_t acc = 0;
    for (size_t i = 0; s[i] != '\0'; ++i) {
        unsigned char c = (unsigned char)s[i];
        if (c < '0' || c > '9') {
            return def_val;
        }
        acc = acc * 10 + (int64_t)(c - '0');
        if (acc > 1000000LL) {
            return def_val;
        }
    }
    return acc >= 1 ? acc : def_val;
}

static int64_t parse_cli_scale(int argc, char **argv) {
    int64_t i = 1;
    while (i < argc) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            return parse_pos_int(argv[i + 1], 1);
        }
        if (argv[i][0] != '-') {
            return parse_pos_int(argv[i], 1);
        }
        i += 1;
    }
    return 1;
}

int main(int argc, char **argv) {
    int64_t scale = parse_cli_scale(argc, argv);
    int64_t spp = BASE_SPP * scale;

    Scene sc;
    build_scene(&sc);
    Bvh bvh;
    build_bvh(&sc, &bvh);

    Vec3 cam_o = v3(0.0, 1.18, 2.55);
    double inv_w = 1.0 / (double)IMG_W;
    double inv_h = 1.0 / (double)IMG_H;
    double inv_spp = 1.0 / (double)spp;

    int64_t primary_rays = 0;
    int64_t surface_hits = 0;
    int64_t vol_scatters = 0;
    int64_t shadow_rays = 0;
    int64_t nodes_visited = 0;
    int64_t sphere_tests = 0;
    int64_t rgb_sum = 0;
    int finite_ok = 1;
    Hash64 hh = {FNV_HI, FNV_LO};

    for (int64_t pix = 0; pix < IMG_W * IMG_H; ++pix) {
        int64_t py = pix / IMG_W;
        int64_t px = pix % IMG_W;
        int64_t lcg = lcg_next((pix * 2654435761LL + 1013904223LL) & LCG_MASK);
        double cp1 = lcg_u01(lcg);
        lcg = lcg_next(lcg);
        double cp2 = lcg_u01(lcg);

        Vec3 acc = v3(0.0, 0.0, 0.0);
        for (int64_t s = 0; s < spp; ++s) {
            int64_t h_idx = pix * spp + s + 1;
            double jx = halton_cp(h_idx, 2, cp1);
            double jy = halton_cp(h_idx, 3, cp2);
            double u = 2.0 * ((double)px + jx) * inv_w - 1.0;
            double v = 1.0 - 2.0 * ((double)py + jy) * inv_h;
            Vec3 rd = vnorm(v3(u * 1.15, v * 0.78 - 0.10, -1.65));
            PathRes p = trace_path(&sc, &bvh, make_ray(cam_o, rd), lcg, h_idx, cp1, cp2);
            acc = vadd(acc, p.col);
            lcg = p.lcg;
            primary_rays += 1;
            surface_hits += p.surface_hits;
            vol_scatters += p.vol_scatters;
            shadow_rays += p.shadow_rays;
            nodes_visited += p.nodes_visited;
            sphere_tests += p.sphere_tests;
        }
        Vec3 pcol = vscale(acc, inv_spp);
        if (!(pcol.x == pcol.x && pcol.y == pcol.y && pcol.z == pcol.z
              && pcol.x < 1.0e12 && pcol.y < 1.0e12 && pcol.z < 1.0e12)) {
            finite_ok = 0;
        }
        int64_t ri = quantize_chan(pcol.x);
        int64_t gi = quantize_chan(pcol.y);
        int64_t bi = quantize_chan(pcol.z);
        rgb_sum += ri + gi + bi;
        hh = fnv_byte(fnv_byte(fnv_byte(hh, ri), gi), bi);
    }

    hh = fnv_i64(hh, bvh.node_count);
    hh = fnv_i64(hh, surface_hits);
    hh = fnv_i64(hh, vol_scatters);
    hh = fnv_i64(hh, shadow_rays);
    hh = fnv_i64(hh, rgb_sum);

    int ok = (bvh.node_count > 0 && bvh.leaf_prims == N_SPHERES && surface_hits > 0
              && vol_scatters > 0 && shadow_rays > 0 && rgb_sum > 0 && finite_ok);

    printf("render_pbr_volumetric_bvh_path scale=%lld width=%d height=%d spp=%lld "
           "spheres=%d bvh_nodes=%lld primary_rays=%lld surface_hits=%lld "
           "vol_scatters=%lld shadow_rays=%lld nodes_visited=%lld sphere_tests=%lld "
           "rgb_sum=%lld ok=%d checksum=%08llx%08llx\n",
           (long long)scale, IMG_W, IMG_H, (long long)spp, N_SPHERES,
           (long long)bvh.node_count, (long long)primary_rays, (long long)surface_hits,
           (long long)vol_scatters, (long long)shadow_rays, (long long)nodes_visited,
           (long long)sphere_tests, (long long)rgb_sum, ok,
           (unsigned long long)(hh.hi & U32_MASK), (unsigned long long)(hh.lo & U32_MASK));
    return ok ? 0 : 1;
}
