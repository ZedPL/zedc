/*
 * Surface-Area-Heuristic (SAH) BVH Construction + Moller-Trumbore Ray-Triangle
 * Intersection Benchmark (Strict C99).
 *
 * Deterministic workload (fixed LCG seed, zero external inputs):
 *   - N_TRIS = 1024 triangles per frame, N_RAYS = 4096 rays per frame,
 *     N_FRAMES = 16 frames
 *   - Per-frame top-down binned SAH BVH construction (N_BINS = 8 across X/Y/Z
 *     axes, LEAF_MAX = 4, iterative explicit build stack, in-place partition)
 *   - Per-ray near-child-first iterative BVH traversal with slab AABB culling
 *     and exact Moller-Trumbore ray-triangle intersection
 *   - Strict IEEE-754 non-contracting f64 arithmetic (-ffp-contract=off)
 *   - Exact IEEE-754 bit-cast uint64 FNV-1a checksum over BVH and hit results
 *
 * Bit-exact parity with Pure Zed (`render_bvh_sah_ray_tri.zed`).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    N_TRIS = 1024,
    N_RAYS = 4096,
    GRID_W = 64,
    N_FRAMES = 16,
    MAX_NODES = 2048,
    N_BINS = 8,
    LEAF_MAX = 4,
    BUILD_STK_CAP = 256,
    TRAV_STK_CAP = 128
};

static const double INF_T = 1.0e30;
static const double NEG_INF = -1.0e30;
static const double EPS_DET = 1.0e-9;
static const double EPS_T = 1.0e-6;
static const double TRAV_COST = 0.5;
static const uint64_t FNV64_OFFSET = 0xcbf29ce484222325ULL;
static const uint64_t FNV64_PRIME = 0x00000100000001b3ULL;
static const int64_t INIT_SEED = 75019LL;

typedef struct {
    double *tv0x, *tv0y, *tv0z;
    double *te1x, *te1y, *te1z;
    double *te2x, *te2y, *te2z;
    double *tbminx, *tbminy, *tbminz;
    double *tbmaxx, *tbmaxy, *tbmaxz;
    double *tcx, *tcy, *tcz;
    int *prim_idx;
    double *bminx, *bminy, *bminz;
    double *bmaxx, *bmaxy, *bmaxz;
    int *nleft, *nright, *ncount;
    int *stk_node, *stk_start, *stk_count;
    int *trav_stk;
    int *bin_cnt;
    double *bin_minx, *bin_miny, *bin_minz;
    double *bin_maxx, *bin_maxy, *bin_maxz;
    int *pref_cnt;
    double *pref_area;
} Scene;

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static double dmin(double a, double b) {
    return a < b ? a : b;
}

static double dmax(double a, double b) {
    return a > b ? a : b;
}

static double fabs_d(double x) {
    return x < 0.0 ? -x : x;
}

static double half_area(double dx, double dy, double dz) {
    return dx * dy + dy * dz + dz * dx;
}

static double safe_inv(double d) {
    if (d >= 0.0) {
        return 1.0 / (d < 1.0e-12 ? 1.0e-12 : d);
    }
    return 1.0 / (d > -1.0e-12 ? -1.0e-12 : d);
}

static uint64_t f64_to_u64_bits(double x) {
    if (x == 0.0) {
        return 0ULL;
    }
    uint64_t bits = 0ULL;
    memcpy(&bits, &x, sizeof(bits));
    return bits;
}

static uint64_t fnv64_mix_u64(uint64_t h, uint64_t w) {
    return (h ^ w) * FNV64_PRIME;
}

static int64_t generate_scene(Scene *sc, int64_t seed, int frame) {
    int64_t s = seed;
    double fshift = (double)frame * 0.35;
    for (int i = 0; i < N_TRIS; i++) {
        int cluster = i & 7;
        double cx0 = (double)((cluster & 1) * 2 - 1) * 7.5;
        double cy0 = (double)(((cluster >> 1) & 1) * 2 - 1) * 7.5;
        double cz0 = (double)(((cluster >> 2) & 1) * 2 - 1) * 7.5;

        s = lcg_next(s);
        double ox = cx0 + ((double)(s & 65535LL) * (1.0 / 32768.0) - 1.0) * 6.0 + fshift;
        s = lcg_next(s);
        double oy = cy0 + ((double)(s & 65535LL) * (1.0 / 32768.0) - 1.0) * 6.0;
        s = lcg_next(s);
        double oz = cz0 + ((double)(s & 65535LL) * (1.0 / 32768.0) - 1.0) * 6.0;

        s = lcg_next(s);
        double e1x = ((double)(s & 65535LL) * (1.0 / 32768.0) - 1.0) * 2.2;
        s = lcg_next(s);
        double e1y = ((double)(s & 65535LL) * (1.0 / 32768.0) - 1.0) * 2.2;
        s = lcg_next(s);
        double e1z = ((double)(s & 65535LL) * (1.0 / 32768.0) - 1.0) * 2.2;

        s = lcg_next(s);
        double e2x = ((double)(s & 65535LL) * (1.0 / 32768.0) - 1.0) * 2.2;
        s = lcg_next(s);
        double e2y = ((double)(s & 65535LL) * (1.0 / 32768.0) - 1.0) * 2.2;
        s = lcg_next(s);
        double e2z = ((double)(s & 65535LL) * (1.0 / 32768.0) - 1.0) * 2.2;

        double v1x = ox + e1x;
        double v1y = oy + e1y;
        double v1z = oz + e1z;
        double v2x = ox + e2x;
        double v2y = oy + e2y;
        double v2z = oz + e2z;

        sc->tv0x[i] = ox;
        sc->tv0y[i] = oy;
        sc->tv0z[i] = oz;
        sc->te1x[i] = e1x;
        sc->te1y[i] = e1y;
        sc->te1z[i] = e1z;
        sc->te2x[i] = e2x;
        sc->te2y[i] = e2y;
        sc->te2z[i] = e2z;

        double mnx = dmin(ox, dmin(v1x, v2x));
        double mny = dmin(oy, dmin(v1y, v2y));
        double mnz = dmin(oz, dmin(v1z, v2z));
        double mxx = dmax(ox, dmax(v1x, v2x));
        double mxy = dmax(oy, dmax(v1y, v2y));
        double mxz = dmax(oz, dmax(v1z, v2z));

        sc->tbminx[i] = mnx;
        sc->tbminy[i] = mny;
        sc->tbminz[i] = mnz;
        sc->tbmaxx[i] = mxx;
        sc->tbmaxy[i] = mxy;
        sc->tbmaxz[i] = mxz;
        sc->tcx[i] = (mnx + mxx) * 0.5;
        sc->tcy[i] = (mny + mxy) * 0.5;
        sc->tcz[i] = (mnz + mxz) * 0.5;
        sc->prim_idx[i] = i;
    }
    return s;
}

static double get_centroid_axis(const Scene *sc, int tri, int axis) {
    if (axis == 0) {
        return sc->tcx[tri];
    }
    if (axis == 1) {
        return sc->tcy[tri];
    }
    return sc->tcz[tri];
}

static int bin_of(double c, double cmin, double scale) {
    int b = (int)((c - cmin) * scale);
    if (b < 0) {
        return 0;
    }
    if (b >= N_BINS) {
        return N_BINS - 1;
    }
    return b;
}

typedef struct {
    int axis;
    int split_bin;
    double cost;
    double cmin;
    double scale;
} SahSplit;

static SahSplit eval_sah_axis(
    Scene *sc,
    int start,
    int count,
    int axis,
    double cmin,
    double cmax,
    double inv_parent_area
) {
    SahSplit out;
    out.axis = -1;
    out.split_bin = 0;
    out.cost = INF_T;
    out.cmin = cmin;
    out.scale = 0.0;

    double ext = cmax - cmin;
    if (ext <= EPS_DET) {
        return out;
    }
    double scale = (double)N_BINS / ext;
    out.scale = scale;

    for (int b = 0; b < N_BINS; b++) {
        sc->bin_cnt[b] = 0;
        sc->bin_minx[b] = INF_T;
        sc->bin_miny[b] = INF_T;
        sc->bin_minz[b] = INF_T;
        sc->bin_maxx[b] = NEG_INF;
        sc->bin_maxy[b] = NEG_INF;
        sc->bin_maxz[b] = NEG_INF;
    }

    for (int i = 0; i < count; i++) {
        int tri = sc->prim_idx[start + i];
        int b = bin_of(get_centroid_axis(sc, tri, axis), cmin, scale);
        sc->bin_cnt[b] = sc->bin_cnt[b] + 1;
        sc->bin_minx[b] = dmin(sc->bin_minx[b], sc->tbminx[tri]);
        sc->bin_miny[b] = dmin(sc->bin_miny[b], sc->tbminy[tri]);
        sc->bin_minz[b] = dmin(sc->bin_minz[b], sc->tbminz[tri]);
        sc->bin_maxx[b] = dmax(sc->bin_maxx[b], sc->tbmaxx[tri]);
        sc->bin_maxy[b] = dmax(sc->bin_maxy[b], sc->tbmaxy[tri]);
        sc->bin_maxz[b] = dmax(sc->bin_maxz[b], sc->tbmaxz[tri]);
    }

    double lmnx = INF_T, lmny = INF_T, lmnz = INF_T;
    double lmxx = NEG_INF, lmxy = NEG_INF, lmxz = NEG_INF;
    int lcnt = 0;
    for (int b = 0; b < N_BINS - 1; b++) {
        if (sc->bin_cnt[b] > 0) {
            lcnt = lcnt + sc->bin_cnt[b];
            lmnx = dmin(lmnx, sc->bin_minx[b]);
            lmny = dmin(lmny, sc->bin_miny[b]);
            lmnz = dmin(lmnz, sc->bin_minz[b]);
            lmxx = dmax(lmxx, sc->bin_maxx[b]);
            lmxy = dmax(lmxy, sc->bin_maxy[b]);
            lmxz = dmax(lmxz, sc->bin_maxz[b]);
        }
        sc->pref_cnt[b] = lcnt;
        sc->pref_area[b] = lcnt > 0 ? half_area(lmxx - lmnx, lmxy - lmny, lmxz - lmnz) : 0.0;
    }

    double rmnx = INF_T, rmny = INF_T, rmnz = INF_T;
    double rmxx = NEG_INF, rmxy = NEG_INF, rmxz = NEG_INF;
    int rcnt = 0;
    for (int b = N_BINS - 1; b > 0; b--) {
        if (sc->bin_cnt[b] > 0) {
            rcnt = rcnt + sc->bin_cnt[b];
            rmnx = dmin(rmnx, sc->bin_minx[b]);
            rmny = dmin(rmny, sc->bin_miny[b]);
            rmnz = dmin(rmnz, sc->bin_minz[b]);
            rmxx = dmax(rmxx, sc->bin_maxx[b]);
            rmxy = dmax(rmxy, sc->bin_maxy[b]);
            rmxz = dmax(rmxz, sc->bin_maxz[b]);
        }
        int sidx = b - 1;
        int lc = sc->pref_cnt[sidx];
        if (lc > 0 && rcnt > 0) {
            double rarea = half_area(rmxx - rmnx, rmxy - rmny, rmxz - rmnz);
            double cost = TRAV_COST
                + ((double)lc * sc->pref_area[sidx] + (double)rcnt * rarea) * inv_parent_area;
            if (cost < out.cost) {
                out.cost = cost;
                out.axis = axis;
                out.split_bin = sidx;
            }
        }
    }
    return out;
}

static int partition_prims(Scene *sc, int start, int count, SahSplit sp) {
    int i = start;
    int j = start + count - 1;
    while (i <= j) {
        int tri = sc->prim_idx[i];
        int b = bin_of(get_centroid_axis(sc, tri, sp.axis), sp.cmin, sp.scale);
        if (b <= sp.split_bin) {
            i = i + 1;
        } else {
            int tmp = sc->prim_idx[j];
            sc->prim_idx[j] = tri;
            sc->prim_idx[i] = tmp;
            j = j - 1;
        }
    }
    return i;
}

typedef struct {
    int nodes;
    int leaves;
} BuildStats;

static BuildStats build_bvh(Scene *sc) {
    int node_used = 1;
    int leaves = 0;
    int sp = 0;
    sc->stk_node[0] = 0;
    sc->stk_start[0] = 0;
    sc->stk_count[0] = N_TRIS;
    sp = 1;

    while (sp > 0) {
        sp = sp - 1;
        int nid = sc->stk_node[sp];
        int start = sc->stk_start[sp];
        int count = sc->stk_count[sp];

        double bmnx = INF_T, bmny = INF_T, bmnz = INF_T;
        double bmxx = NEG_INF, bmxy = NEG_INF, bmxz = NEG_INF;
        double cmnx = INF_T, cmny = INF_T, cmnz = INF_T;
        double cmxx = NEG_INF, cmxy = NEG_INF, cmxz = NEG_INF;

        for (int i = 0; i < count; i++) {
            int tri = sc->prim_idx[start + i];
            bmnx = dmin(bmnx, sc->tbminx[tri]);
            bmny = dmin(bmny, sc->tbminy[tri]);
            bmnz = dmin(bmnz, sc->tbminz[tri]);
            bmxx = dmax(bmxx, sc->tbmaxx[tri]);
            bmxy = dmax(bmxy, sc->tbmaxy[tri]);
            bmxz = dmax(bmxz, sc->tbmaxz[tri]);
            cmnx = dmin(cmnx, sc->tcx[tri]);
            cmny = dmin(cmny, sc->tcy[tri]);
            cmnz = dmin(cmnz, sc->tcz[tri]);
            cmxx = dmax(cmxx, sc->tcx[tri]);
            cmxy = dmax(cmxy, sc->tcy[tri]);
            cmxz = dmax(cmxz, sc->tcz[tri]);
        }

        sc->bminx[nid] = bmnx;
        sc->bminy[nid] = bmny;
        sc->bminz[nid] = bmnz;
        sc->bmaxx[nid] = bmxx;
        sc->bmaxy[nid] = bmxy;
        sc->bmaxz[nid] = bmxz;

        double parea = half_area(bmxx - bmnx, bmxy - bmny, bmxz - bmnz);
        if (count <= LEAF_MAX || parea <= EPS_DET || node_used + 2 > MAX_NODES) {
            sc->nleft[nid] = start;
            sc->nright[nid] = 0;
            sc->ncount[nid] = count;
            leaves = leaves + 1;
            continue;
        }

        double inv_pa = 1.0 / parea;
        SahSplit s0 = eval_sah_axis(sc, start, count, 0, cmnx, cmxx, inv_pa);
        SahSplit s1 = eval_sah_axis(sc, start, count, 1, cmny, cmxy, inv_pa);
        SahSplit s2 = eval_sah_axis(sc, start, count, 2, cmnz, cmxz, inv_pa);

        SahSplit best = s0;
        if (s1.cost < best.cost) {
            best = s1;
        }
        if (s2.cost < best.cost) {
            best = s2;
        }

        if (best.axis < 0 || best.cost >= (double)count) {
            sc->nleft[nid] = start;
            sc->nright[nid] = 0;
            sc->ncount[nid] = count;
            leaves = leaves + 1;
            continue;
        }

        int mid = partition_prims(sc, start, count, best);
        int lcnt = mid - start;
        int rcnt = count - lcnt;
        if (lcnt <= 0 || rcnt <= 0) {
            sc->nleft[nid] = start;
            sc->nright[nid] = 0;
            sc->ncount[nid] = count;
            leaves = leaves + 1;
            continue;
        }

        int lid = node_used;
        int rid = node_used + 1;
        node_used = node_used + 2;
        sc->nleft[nid] = lid;
        sc->nright[nid] = rid;
        sc->ncount[nid] = 0;

        sc->stk_node[sp] = rid;
        sc->stk_start[sp] = mid;
        sc->stk_count[sp] = rcnt;
        sp = sp + 1;

        sc->stk_node[sp] = lid;
        sc->stk_start[sp] = start;
        sc->stk_count[sp] = lcnt;
        sp = sp + 1;
    }

    BuildStats bs;
    bs.nodes = node_used;
    bs.leaves = leaves;
    return bs;
}

static double ray_aabb_hit(
    const Scene *sc,
    int nid,
    double ox,
    double oy,
    double oz,
    double idx,
    double idy,
    double idz,
    double t_max
) {
    double tx1 = (sc->bminx[nid] - ox) * idx;
    double tx2 = (sc->bmaxx[nid] - ox) * idx;
    double tmin = dmin(tx1, tx2);
    double tmax = dmax(tx1, tx2);

    double ty1 = (sc->bminy[nid] - oy) * idy;
    double ty2 = (sc->bmaxy[nid] - oy) * idy;
    tmin = dmax(tmin, dmin(ty1, ty2));
    tmax = dmin(tmax, dmax(ty1, ty2));

    double tz1 = (sc->bminz[nid] - oz) * idz;
    double tz2 = (sc->bmaxz[nid] - oz) * idz;
    tmin = dmax(tmin, dmin(tz1, tz2));
    tmax = dmin(tmax, dmax(tz1, tz2));

    if (tmax >= dmax(0.0, tmin) && tmin < t_max) {
        return tmin;
    }
    return INF_T;
}

typedef struct {
    int hit_tri;
    double hit_t;
    double hit_u;
    double hit_v;
    int64_t aabb_tests;
    int64_t tri_tests;
} RayHit;

static RayHit trace_ray(
    Scene *sc,
    double ox,
    double oy,
    double oz,
    double dx,
    double dy,
    double dz
) {
    double idx = safe_inv(dx);
    double idy = safe_inv(dy);
    double idz = safe_inv(dz);

    RayHit rh;
    rh.hit_tri = -1;
    rh.hit_t = INF_T;
    rh.hit_u = 0.0;
    rh.hit_v = 0.0;
    rh.aabb_tests = 1;
    rh.tri_tests = 0;

    double root_t = ray_aabb_hit(sc, 0, ox, oy, oz, idx, idy, idz, INF_T);
    if (root_t >= INF_T) {
        return rh;
    }

    int sp = 0;
    sc->trav_stk[0] = 0;
    sp = 1;

    while (sp > 0) {
        sp = sp - 1;
        int nid = sc->trav_stk[sp];
        int cnt = sc->ncount[nid];
        if (cnt > 0) {
            int start = sc->nleft[nid];
            for (int i = 0; i < cnt; i++) {
                int tri = sc->prim_idx[start + i];
                rh.tri_tests = rh.tri_tests + 1;

                double e1x = sc->te1x[tri];
                double e1y = sc->te1y[tri];
                double e1z = sc->te1z[tri];
                double e2x = sc->te2x[tri];
                double e2y = sc->te2y[tri];
                double e2z = sc->te2z[tri];

                double px = dy * e2z - dz * e2y;
                double py = dz * e2x - dx * e2z;
                double pz = dx * e2y - dy * e2x;
                double det = e1x * px + e1y * py + e1z * pz;

                if (fabs_d(det) > EPS_DET) {
                    double inv_det = 1.0 / det;
                    double tx = ox - sc->tv0x[tri];
                    double ty = oy - sc->tv0y[tri];
                    double tz = oz - sc->tv0z[tri];
                    double u = (tx * px + ty * py + tz * pz) * inv_det;
                    if (u >= 0.0 && u <= 1.0) {
                        double qx = ty * e1z - tz * e1y;
                        double qy = tz * e1x - tx * e1z;
                        double qz = tx * e1y - ty * e1x;
                        double v = (dx * qx + dy * qy + dz * qz) * inv_det;
                        if (v >= 0.0 && u + v <= 1.0) {
                            double t = (e2x * qx + e2y * qy + e2z * qz) * inv_det;
                            if (t > EPS_T && t < rh.hit_t) {
                                rh.hit_t = t;
                                rh.hit_u = u;
                                rh.hit_v = v;
                                rh.hit_tri = tri;
                            }
                        }
                    }
                }
            }
        } else {
            int lid = sc->nleft[nid];
            int rid = sc->nright[nid];
            double tl = ray_aabb_hit(sc, lid, ox, oy, oz, idx, idy, idz, rh.hit_t);
            double tr = ray_aabb_hit(sc, rid, ox, oy, oz, idx, idy, idz, rh.hit_t);
            rh.aabb_tests = rh.aabb_tests + 2;

            if (tl < rh.hit_t && tr < rh.hit_t) {
                if (tl <= tr) {
                    sc->trav_stk[sp] = rid;
                    sc->trav_stk[sp + 1] = lid;
                } else {
                    sc->trav_stk[sp] = lid;
                    sc->trav_stk[sp + 1] = rid;
                }
                sp = sp + 2;
            } else if (tl < rh.hit_t) {
                sc->trav_stk[sp] = lid;
                sp = sp + 1;
            } else if (tr < rh.hit_t) {
                sc->trav_stk[sp] = rid;
                sp = sp + 1;
            }
        }
    }
    return rh;
}

static int alloc_scene(Scene *sc) {
    sc->tv0x = (double *)calloc(N_TRIS, sizeof(double));
    sc->tv0y = (double *)calloc(N_TRIS, sizeof(double));
    sc->tv0z = (double *)calloc(N_TRIS, sizeof(double));
    sc->te1x = (double *)calloc(N_TRIS, sizeof(double));
    sc->te1y = (double *)calloc(N_TRIS, sizeof(double));
    sc->te1z = (double *)calloc(N_TRIS, sizeof(double));
    sc->te2x = (double *)calloc(N_TRIS, sizeof(double));
    sc->te2y = (double *)calloc(N_TRIS, sizeof(double));
    sc->te2z = (double *)calloc(N_TRIS, sizeof(double));
    sc->tbminx = (double *)calloc(N_TRIS, sizeof(double));
    sc->tbminy = (double *)calloc(N_TRIS, sizeof(double));
    sc->tbminz = (double *)calloc(N_TRIS, sizeof(double));
    sc->tbmaxx = (double *)calloc(N_TRIS, sizeof(double));
    sc->tbmaxy = (double *)calloc(N_TRIS, sizeof(double));
    sc->tbmaxz = (double *)calloc(N_TRIS, sizeof(double));
    sc->tcx = (double *)calloc(N_TRIS, sizeof(double));
    sc->tcy = (double *)calloc(N_TRIS, sizeof(double));
    sc->tcz = (double *)calloc(N_TRIS, sizeof(double));
    sc->prim_idx = (int *)calloc(N_TRIS, sizeof(int));
    sc->bminx = (double *)calloc(MAX_NODES, sizeof(double));
    sc->bminy = (double *)calloc(MAX_NODES, sizeof(double));
    sc->bminz = (double *)calloc(MAX_NODES, sizeof(double));
    sc->bmaxx = (double *)calloc(MAX_NODES, sizeof(double));
    sc->bmaxy = (double *)calloc(MAX_NODES, sizeof(double));
    sc->bmaxz = (double *)calloc(MAX_NODES, sizeof(double));
    sc->nleft = (int *)calloc(MAX_NODES, sizeof(int));
    sc->nright = (int *)calloc(MAX_NODES, sizeof(int));
    sc->ncount = (int *)calloc(MAX_NODES, sizeof(int));
    sc->stk_node = (int *)calloc(BUILD_STK_CAP, sizeof(int));
    sc->stk_start = (int *)calloc(BUILD_STK_CAP, sizeof(int));
    sc->stk_count = (int *)calloc(BUILD_STK_CAP, sizeof(int));
    sc->trav_stk = (int *)calloc(TRAV_STK_CAP, sizeof(int));
    sc->bin_cnt = (int *)calloc(N_BINS, sizeof(int));
    sc->bin_minx = (double *)calloc(N_BINS, sizeof(double));
    sc->bin_miny = (double *)calloc(N_BINS, sizeof(double));
    sc->bin_minz = (double *)calloc(N_BINS, sizeof(double));
    sc->bin_maxx = (double *)calloc(N_BINS, sizeof(double));
    sc->bin_maxy = (double *)calloc(N_BINS, sizeof(double));
    sc->bin_maxz = (double *)calloc(N_BINS, sizeof(double));
    sc->pref_cnt = (int *)calloc(N_BINS, sizeof(int));
    sc->pref_area = (double *)calloc(N_BINS, sizeof(double));
    return sc->tv0x && sc->bminx && sc->pref_area && sc->trav_stk;
}

static void free_scene(Scene *sc) {
    free(sc->tv0x); free(sc->tv0y); free(sc->tv0z);
    free(sc->te1x); free(sc->te1y); free(sc->te1z);
    free(sc->te2x); free(sc->te2y); free(sc->te2z);
    free(sc->tbminx); free(sc->tbminy); free(sc->tbminz);
    free(sc->tbmaxx); free(sc->tbmaxy); free(sc->tbmaxz);
    free(sc->tcx); free(sc->tcy); free(sc->tcz);
    free(sc->prim_idx);
    free(sc->bminx); free(sc->bminy); free(sc->bminz);
    free(sc->bmaxx); free(sc->bmaxy); free(sc->bmaxz);
    free(sc->nleft); free(sc->nright); free(sc->ncount);
    free(sc->stk_node); free(sc->stk_start); free(sc->stk_count);
    free(sc->trav_stk);
    free(sc->bin_cnt);
    free(sc->bin_minx); free(sc->bin_miny); free(sc->bin_minz);
    free(sc->bin_maxx); free(sc->bin_maxy); free(sc->bin_maxz);
    free(sc->pref_cnt); free(sc->pref_area);
}

int main(void) {
    Scene sc;
    if (!alloc_scene(&sc)) {
        return 1;
    }

    int64_t seed = INIT_SEED;
    uint64_t fnv = FNV64_OFFSET;
    int64_t total_nodes = 0;
    int64_t total_leaves = 0;
    int64_t total_hits = 0;
    int64_t total_aabb = 0;
    int64_t total_tri = 0;
    double t_sum = 0.0;

    for (int frame = 0; frame < N_FRAMES; frame++) {
        seed = generate_scene(&sc, seed, frame);
        BuildStats bs = build_bvh(&sc);
        total_nodes = total_nodes + (int64_t)bs.nodes;
        total_leaves = total_leaves + (int64_t)bs.leaves;
        fnv = fnv64_mix_u64(fnv, (uint64_t)bs.nodes);
        fnv = fnv64_mix_u64(fnv, (uint64_t)bs.leaves);

        double cam_x = ((double)frame - 3.5) * 1.4;
        double cam_y = ((double)(frame & 3) - 1.5) * 1.2;
        double cam_z = -34.0;

        for (int r = 0; r < N_RAYS; r++) {
            int px = r & (GRID_W - 1);
            int py = r >> 6;
            double sx = ((double)px + 0.5) * (1.0 / (double)GRID_W) * 2.0 - 1.0;
            double sy = ((double)py + 0.5) * (1.0 / (double)GRID_W) * 2.0 - 1.0;
            double dx = sx * 18.0 - cam_x * 0.25;
            double dy = sy * 18.0 - cam_y * 0.25;
            double dz = 34.0;

            RayHit rh = trace_ray(&sc, cam_x, cam_y, cam_z, dx, dy, dz);
            total_aabb = total_aabb + rh.aabb_tests;
            total_tri = total_tri + rh.tri_tests;
            if (rh.hit_tri >= 0) {
                total_hits = total_hits + 1;
                t_sum = t_sum + rh.hit_t;
                fnv = fnv64_mix_u64(fnv, (uint64_t)rh.hit_tri);
                fnv = fnv64_mix_u64(fnv, f64_to_u64_bits(rh.hit_t));
                fnv = fnv64_mix_u64(fnv, f64_to_u64_bits(rh.hit_u));
                fnv = fnv64_mix_u64(fnv, f64_to_u64_bits(rh.hit_v));
            }
        }
    }

    uint64_t t_bits = f64_to_u64_bits(t_sum);
    printf("render_bvh_sah_ray_tri tris=%d rays=%d frames=%d nodes=%lld leaves=%lld "
           "hits=%lld aabb=%lld tri_tests=%lld t_bits=%016llx checksum=%016llx\n",
           N_TRIS, N_RAYS, N_FRAMES,
           (long long)total_nodes,
           (long long)total_leaves,
           (long long)total_hits,
           (long long)total_aabb,
           (long long)total_tri,
           (unsigned long long)t_bits,
           (unsigned long long)fnv);

    free_scene(&sc);
    return 0;
}
