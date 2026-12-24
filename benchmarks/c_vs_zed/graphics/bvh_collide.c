/* 3D Bounding Volume Hierarchy (BVH) Spatial Collision Broadphase & Narrowphase Engine.
 *
 * - Deterministic 512-sphere 3D scene
 * - Flat-array BVH construction via top-down spatial median split (iterative stack)
 * - Iterative stack-based BVH Sphere-AABB / Sphere-Sphere broadphase + narrowphase
 * - Iterative stack-based BVH Ray-AABB slab + Ray-Sphere narrowphase
 * - Exact collision pair count, ray hit count, geometric checksum, and FNV-1a hash
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    N_OBJ = 512,
    MAX_NODES = 1024,
    LEAF_MAX = 4,
    STACK_CAP = 64
};

static const uint32_t FNV_OFFSET = 2166136261u;
static const uint32_t FNV_PRIME = 16777619u;

static inline int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) & 2147483647LL;
}

static inline double lcg_unit(int64_t s) {
    return (double)((s >> 6) & 65535LL) / 65536.0;
}

static inline uint32_t fnv_step(uint32_t h, int64_t v) {
    uint32_t low = (uint32_t)((uint64_t)v & 0xFFFFFFFFu);
    return (h ^ low) * FNV_PRIME;
}

static double newton_sqrt(double s) {
    if (s <= 0.0) return 0.0;
    double g = (s >= 1.0) ? s : 1.0;
    for (int i = 0; i < 32; i++) {
        g = 0.5 * (g + s / g);
    }
    return g;
}

static int64_t round_i64(double x) {
    double adj = (x >= 0.0) ? (x + 0.5) : (x - 0.5);
    return (int64_t)adj;
}

static double safe_inv(double d) {
    if (d >= 0.0 && d < 1.0e-9) return 1.0e9;
    if (d < 0.0 && d > -1.0e-9) return -1.0e9;
    return 1.0 / d;
}

typedef struct {
    double cx[N_OBJ], cy[N_OBJ], cz[N_OBJ], rad[N_OBJ];
    double min_x[MAX_NODES], min_y[MAX_NODES], min_z[MAX_NODES];
    double max_x[MAX_NODES], max_y[MAX_NODES], max_z[MAX_NODES];
    int left[MAX_NODES], right[MAX_NODES], start[MAX_NODES], count[MAX_NODES];
    int prim[N_OBJ];
    int node_count;
} BvhScene;

static void init_scene(BvhScene *sc) {
    int64_t s = 246813579LL;
    for (int i = 0; i < N_OBJ; i++) {
        s = lcg_next(s);
        sc->cx[i] = (lcg_unit(s) * 2.0 - 1.0) * 18.0;
        s = lcg_next(s);
        sc->cy[i] = (lcg_unit(s) * 2.0 - 1.0) * 18.0;
        s = lcg_next(s);
        sc->cz[i] = (lcg_unit(s) * 2.0 - 1.0) * 18.0;
        s = lcg_next(s);
        sc->rad[i] = 0.45 + lcg_unit(s) * 1.15;
        sc->prim[i] = i;
    }
}

static void compute_bounds(BvhScene *sc, int node_id, int st, int cnt, int *best_axis, double *mid_out) {
    double mnx = 1.0e20, mny = 1.0e20, mnz = 1.0e20;
    double mxx = -1.0e20, mxy = -1.0e20, mxz = -1.0e20;
    double cmnx = 1.0e20, cmny = 1.0e20, cmnz = 1.0e20;
    double cmxx = -1.0e20, cmxy = -1.0e20, cmxz = -1.0e20;
    for (int i = st; i < st + cnt; i++) {
        int p = sc->prim[i];
        double x = sc->cx[p], y = sc->cy[p], z = sc->cz[p], r = sc->rad[p];
        if (x - r < mnx) mnx = x - r;
        if (y - r < mny) mny = y - r;
        if (z - r < mnz) mnz = z - r;
        if (x + r > mxx) mxx = x + r;
        if (y + r > mxy) mxy = y + r;
        if (z + r > mxz) mxz = z + r;
        if (x < cmnx) cmnx = x;
        if (y < cmny) cmny = y;
        if (z < cmnz) cmnz = z;
        if (x > cmxx) cmxx = x;
        if (y > cmxy) cmxy = y;
        if (z > cmxz) cmxz = z;
    }
    sc->min_x[node_id] = mnx;
    sc->min_y[node_id] = mny;
    sc->min_z[node_id] = mnz;
    sc->max_x[node_id] = mxx;
    sc->max_y[node_id] = mxy;
    sc->max_z[node_id] = mxz;

    double ex = cmxx - cmnx;
    double ey = cmxy - cmny;
    double ez = cmxz - cmnz;
    if (ex >= ey && ex >= ez) {
        *best_axis = 0;
        *mid_out = 0.5 * (cmnx + cmxx);
    } else if (ey >= ez) {
        *best_axis = 1;
        *mid_out = 0.5 * (cmny + cmxy);
    } else {
        *best_axis = 2;
        *mid_out = 0.5 * (cmnz + cmxz);
    }
}

static void build_bvh(BvhScene *sc) {
    int stk_node[STACK_CAP];
    int stk_start[STACK_CAP];
    int stk_count[STACK_CAP];
    int sp = 0;

    sc->node_count = 1;
    stk_node[sp] = 0;
    stk_start[sp] = 0;
    stk_count[sp] = N_OBJ;
    sp++;

    while (sp > 0) {
        sp--;
        int nid = stk_node[sp];
        int st = stk_start[sp];
        int cnt = stk_count[sp];
        int axis = 0;
        double mid = 0.0;
        compute_bounds(sc, nid, st, cnt, &axis, &mid);

        if (cnt <= LEAF_MAX || sc->node_count + 2 > MAX_NODES) {
            sc->left[nid] = -1;
            sc->right[nid] = -1;
            sc->start[nid] = st;
            sc->count[nid] = cnt;
            continue;
        }

        int i = st;
        int j = st + cnt - 1;
        while (i <= j) {
            int p = sc->prim[i];
            double c = (axis == 0) ? sc->cx[p] : ((axis == 1) ? sc->cy[p] : sc->cz[p]);
            if (c < mid) {
                i++;
            } else {
                int tmp = sc->prim[i];
                sc->prim[i] = sc->prim[j];
                sc->prim[j] = tmp;
                j--;
            }
        }

        int lcnt = i - st;
        if (lcnt <= 0 || lcnt >= cnt) {
            lcnt = cnt / 2;
        }
        int rcnt = cnt - lcnt;
        int lid = sc->node_count;
        int rid = sc->node_count + 1;
        sc->node_count += 2;
        sc->left[nid] = lid;
        sc->right[nid] = rid;
        sc->start[nid] = st;
        sc->count[nid] = 0;

        stk_node[sp] = rid;
        stk_start[sp] = st + lcnt;
        stk_count[sp] = rcnt;
        sp++;
        stk_node[sp] = lid;
        stk_start[sp] = st;
        stk_count[sp] = lcnt;
        sp++;
    }
}

static int ray_hits_aabb(
    const BvhScene *sc, int nid,
    double ox, double oy, double oz,
    double idx, double idy, double idz,
    double best_t
) {
    double tx1 = (sc->min_x[nid] - ox) * idx;
    double tx2 = (sc->max_x[nid] - ox) * idx;
    double tmin = (tx1 < tx2) ? tx1 : tx2;
    double tmax = (tx1 > tx2) ? tx1 : tx2;

    double ty1 = (sc->min_y[nid] - oy) * idy;
    double ty2 = (sc->max_y[nid] - oy) * idy;
    double tymin = (ty1 < ty2) ? ty1 : ty2;
    double tymax = (ty1 > ty2) ? ty1 : ty2;
    if (tymin > tmin) tmin = tymin;
    if (tymax < tmax) tmax = tymax;

    double tz1 = (sc->min_z[nid] - oz) * idz;
    double tz2 = (sc->max_z[nid] - oz) * idz;
    double tzmin = (tz1 < tz2) ? tz1 : tz2;
    double tzmax = (tz1 > tz2) ? tz1 : tz2;
    if (tzmin > tmin) tmin = tzmin;
    if (tzmax < tmax) tmax = tzmax;

    return (tmax >= 0.0 && tmin <= tmax && tmin < best_t) ? 1 : 0;
}

static void query_sphere(
    const BvhScene *sc,
    double qx, double qy, double qz, double qr,
    int64_t *pairs_out, double *chk_out, uint32_t *hash_out
) {
    double qmnx = qx - qr, qmny = qy - qr, qmnz = qz - qr;
    double qmxx = qx + qr, qmxy = qy + qr, qmxz = qz + qr;
    int stk[STACK_CAP];
    int sp = 0;
    stk[sp++] = 0;
    while (sp > 0) {
        int nid = stk[--sp];
        if (sc->max_x[nid] < qmnx || sc->min_x[nid] > qmxx ||
            sc->max_y[nid] < qmny || sc->min_y[nid] > qmxy ||
            sc->max_z[nid] < qmnz || sc->min_z[nid] > qmxz) {
            continue;
        }
        int cnt = sc->count[nid];
        if (cnt > 0) {
            int st = sc->start[nid];
            for (int k = 0; k < cnt; k++) {
                int p = sc->prim[st + k];
                double dx = qx - sc->cx[p];
                double dy = qy - sc->cy[p];
                double dz = qz - sc->cz[p];
                double rsum = qr + sc->rad[p];
                double d2 = dx * dx + dy * dy + dz * dz;
                if (d2 <= rsum * rsum) {
                    *pairs_out += 1;
                    *chk_out = *chk_out + (rsum - newton_sqrt(d2));
                    *hash_out = fnv_step(*hash_out, p);
                }
            }
        } else {
            stk[sp++] = sc->right[nid];
            stk[sp++] = sc->left[nid];
        }
    }
}

static void query_ray(
    const BvhScene *sc,
    double ox, double oy, double oz,
    double dx, double dy, double dz,
    int64_t *hits_out, double *chk_out, uint32_t *hash_out
) {
    double idx = safe_inv(dx);
    double idy = safe_inv(dy);
    double idz = safe_inv(dz);
    double best_t = 1.0e20;
    int best_id = -1;
    int stk[STACK_CAP];
    int sp = 0;
    stk[sp++] = 0;

    while (sp > 0) {
        int nid = stk[--sp];
        if (!ray_hits_aabb(sc, nid, ox, oy, oz, idx, idy, idz, best_t)) {
            continue;
        }
        int cnt = sc->count[nid];
        if (cnt > 0) {
            int st = sc->start[nid];
            for (int k = 0; k < cnt; k++) {
                int p = sc->prim[st + k];
                double ocx = ox - sc->cx[p];
                double ocy = oy - sc->cy[p];
                double ocz = oz - sc->cz[p];
                double b = ocx * dx + ocy * dy + ocz * dz;
                double r = sc->rad[p];
                double c = (ocx * ocx + ocy * ocy + ocz * ocz) - r * r;
                double disc = b * b - c;
                if (disc >= 0.0) {
                    double t = (0.0 - b) - newton_sqrt(disc);
                    if (t > 1.0e-6 && t < best_t) {
                        best_t = t;
                        best_id = p;
                    }
                }
            }
        } else {
            stk[sp++] = sc->right[nid];
            stk[sp++] = sc->left[nid];
        }
    }
    if (best_id >= 0) {
        *hits_out += 1;
        *chk_out = *chk_out + best_t;
        *hash_out = fnv_step(*hash_out, best_id);
    }
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (int i = 0; s[i]; i++) {
        if (s[i] < '0' || s[i] > '9') return def_val;
        acc = acc * 10 + (s[i] - '0');
    }
    return acc > 0 ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int n_queries = (argc > 1) ? parse_pos_int(argv[1], 2000) : 2000;

    BvhScene *sc = (BvhScene *)malloc(sizeof(BvhScene));
    if (!sc) return 1;

    init_scene(sc);
    build_bvh(sc);

    int64_t s = 112233445LL;
    int64_t sphere_pairs = 0;
    int64_t ray_hits = 0;
    double geom_chk = 0.0;
    uint32_t h = FNV_OFFSET;

    for (int q = 0; q < n_queries; q++) {
        s = lcg_next(s);
        double qx = (lcg_unit(s) * 2.0 - 1.0) * 18.0;
        s = lcg_next(s);
        double qy = (lcg_unit(s) * 2.0 - 1.0) * 18.0;
        s = lcg_next(s);
        double qz = (lcg_unit(s) * 2.0 - 1.0) * 18.0;
        s = lcg_next(s);
        double qr = 0.6 + lcg_unit(s) * 1.4;
        query_sphere(sc, qx, qy, qz, qr, &sphere_pairs, &geom_chk, &h);

        s = lcg_next(s);
        double ox = (lcg_unit(s) * 2.0 - 1.0) * 24.0;
        s = lcg_next(s);
        double oy = (lcg_unit(s) * 2.0 - 1.0) * 24.0;
        s = lcg_next(s);
        double oz = -28.0 + lcg_unit(s) * 6.0;
        s = lcg_next(s);
        double tx = (lcg_unit(s) * 2.0 - 1.0) * 14.0;
        s = lcg_next(s);
        double ty = (lcg_unit(s) * 2.0 - 1.0) * 14.0;
        s = lcg_next(s);
        double tz = (lcg_unit(s) * 2.0 - 1.0) * 14.0;
        double dx = tx - ox, dy = ty - oy, dz = tz - oz;
        double inv_len = 1.0 / newton_sqrt(dx * dx + dy * dy + dz * dz);
        query_ray(sc, ox, oy, oz, dx * inv_len, dy * inv_len, dz * inv_len,
                  &ray_hits, &geom_chk, &h);
    }

    int64_t geom_e6 = round_i64(geom_chk * 1.0e6);
    printf("bench=bvh_collide n_obj=%d nodes=%d queries=%d sphere_pairs=%lld ray_hits=%lld\n",
           N_OBJ, sc->node_count, n_queries, (long long)sphere_pairs, (long long)ray_hits);
    printf("result geom_chk_e6=%lld hash=%08x\n", (long long)geom_e6, h);

    free(sc);
    return 0;
}
