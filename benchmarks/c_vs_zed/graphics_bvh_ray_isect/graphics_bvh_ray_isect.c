/*
 * Median-Split AABB BVH Tree Build + Slab Ray-Box & Moller-Trumbore Ray-Triangle
 * Batch Intersection Benchmark (C99).
 *
 * Builds a deterministic 4,096-triangle 3D scene (32x32 displaced terrain grid:
 * 2,048 tris + 3 level-3 subdivided octahedral spheres: 1,536 tris + 128 faceted
 * tetrahedral shards: 512 tris), constructs a Median-split AABB BVH via iterative
 * deterministic Quickselect along the longest centroid-extent axis, and traces a
 * deterministic batch of primary + jittered rays using iterative near-child-first
 * slab ray-box traversal and Moller-Trumbore ray-triangle intersection.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define GRID_N 32
#define N_TERRAIN_TRIS (GRID_N * GRID_N * 2)
#define N_SPHERE_TRIS (3 * 512)
#define N_SHARD_TRIS (128 * 4)
#define N_TRIS (N_TERRAIN_TRIS + N_SPHERE_TRIS + N_SHARD_TRIS)
#define MAX_NODES (N_TRIS * 2 + 4)
#define LEAF_MAX 4
#define BASE_RAYS 65536
#define RAY_W 256
#define STACK_CAP 128

#define INF_T 1.0e30
#define MT_EPS 1.0e-9
#define RAY_TMIN 1.0e-6

typedef struct {
    double x;
    double y;
    double z;
} Vec3;

typedef struct {
    double *tri_geo; /* stride 9: v0(3), e1(3), e2(3) */
    double *tri_bb;  /* stride 6: bmin(3), bmax(3) */
    double *tri_c;   /* stride 3: centroid(3) */
    int count;
} Mesh;

typedef struct {
    double *node_bb; /* stride 6: minx,miny,minz,maxx,maxy,maxz */
    int *node_tr;    /* stride 4: left,right,start,count */
    int *prim;       /* length N_TRIS */
    int node_count;
    int leaf_count;
    int max_depth;
} Bvh;

static double fmin2(double a, double b) {
    return a < b ? a : b;
}

static double fmax2(double a, double b) {
    return a > b ? a : b;
}

static Vec3 v3(double x, double y, double z) {
    Vec3 r;
    r.x = x;
    r.y = y;
    r.z = z;
    return r;
}

static Vec3 v3_norm(Vec3 a) {
    double len = sqrt(a.x * a.x + a.y * a.y + a.z * a.z);
    if (len <= 1.0e-12) {
        return v3(0.0, 0.0, 0.0);
    }
    double inv = 1.0 / len;
    return v3(a.x * inv, a.y * inv, a.z * inv);
}

static double safe_inv(double d) {
    if (d >= 0.0 && d < 1.0e-9) {
        return 1.0e9;
    }
    if (d < 0.0 && d > -1.0e-9) {
        return -1.0e9;
    }
    return 1.0 / d;
}

static int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) & 2147483647LL;
}

static uint64_t fnv64_step(uint64_t h, int64_t v) {
    h ^= (uint64_t)((uint32_t)v);
    h *= 1099511628211ULL;
    return h;
}

static void push_tri(Mesh *m, Vec3 a, Vec3 b, Vec3 c) {
    int idx = m->count;
    m->count = idx + 1;
    int g = idx * 9;
    int bb = idx * 6;
    int cc = idx * 3;
    m->tri_geo[g + 0] = a.x;
    m->tri_geo[g + 1] = a.y;
    m->tri_geo[g + 2] = a.z;
    m->tri_geo[g + 3] = b.x - a.x;
    m->tri_geo[g + 4] = b.y - a.y;
    m->tri_geo[g + 5] = b.z - a.z;
    m->tri_geo[g + 6] = c.x - a.x;
    m->tri_geo[g + 7] = c.y - a.y;
    m->tri_geo[g + 8] = c.z - a.z;

    double mnx = fmin2(fmin2(a.x, b.x), c.x);
    double mny = fmin2(fmin2(a.y, b.y), c.y);
    double mnz = fmin2(fmin2(a.z, b.z), c.z);
    double mxx = fmax2(fmax2(a.x, b.x), c.x);
    double mxy = fmax2(fmax2(a.y, b.y), c.y);
    double mxz = fmax2(fmax2(a.z, b.z), c.z);

    m->tri_bb[bb + 0] = mnx;
    m->tri_bb[bb + 1] = mny;
    m->tri_bb[bb + 2] = mnz;
    m->tri_bb[bb + 3] = mxx;
    m->tri_bb[bb + 4] = mxy;
    m->tri_bb[bb + 5] = mxz;

    m->tri_c[cc + 0] = 0.5 * (mnx + mxx);
    m->tri_c[cc + 1] = 0.5 * (mny + mxy);
    m->tri_c[cc + 2] = 0.5 * (mnz + mxz);
}

static double terrain_height(int ix, int iz) {
    double u = (double)ix * 0.125 - 2.0;
    double v = (double)iz * 0.125 - 2.0;
    double r2 = u * u + v * v;
    double mound = 0.55 / (1.0 + 0.45 * r2);
    int64_t h = lcg_next((int64_t)(ix * 73 + iz * 197 + 13));
    double jitter = ((double)(h & 4095) / 4096.0 - 0.5) * 0.16;
    return -1.35 + mound + jitter;
}

static void add_terrain(Mesh *m) {
    for (int iz = 0; iz < GRID_N; iz++) {
        for (int ix = 0; ix < GRID_N; ix++) {
            double x0 = -4.0 + (double)ix * 0.25;
            double x1 = x0 + 0.25;
            double z0 = -7.5 + (double)iz * 0.25;
            double z1 = z0 + 0.25;
            Vec3 p00 = v3(x0, terrain_height(ix, iz), z0);
            Vec3 p10 = v3(x1, terrain_height(ix + 1, iz), z0);
            Vec3 p01 = v3(x0, terrain_height(ix, iz + 1), z1);
            Vec3 p11 = v3(x1, terrain_height(ix + 1, iz + 1), z1);
            push_tri(m, p00, p10, p11);
            push_tri(m, p00, p11, p01);
        }
    }
}

static void add_octa_sub(Mesh *m, Vec3 a, Vec3 b, Vec3 c, int depth, Vec3 ctr, double rad) {
    if (depth == 0) {
        Vec3 sa = v3(ctr.x + a.x * rad, ctr.y + a.y * rad, ctr.z + a.z * rad);
        Vec3 sb = v3(ctr.x + b.x * rad, ctr.y + b.y * rad, ctr.z + b.z * rad);
        Vec3 sc = v3(ctr.x + c.x * rad, ctr.y + c.y * rad, ctr.z + c.z * rad);
        push_tri(m, sa, sb, sc);
        return;
    }
    Vec3 ab = v3_norm(v3(a.x + b.x, a.y + b.y, a.z + b.z));
    Vec3 bc = v3_norm(v3(b.x + c.x, b.y + c.y, b.z + c.z));
    Vec3 ca = v3_norm(v3(c.x + a.x, c.y + a.y, c.z + a.z));
    add_octa_sub(m, a, ab, ca, depth - 1, ctr, rad);
    add_octa_sub(m, b, bc, ab, depth - 1, ctr, rad);
    add_octa_sub(m, c, ca, bc, depth - 1, ctr, rad);
    add_octa_sub(m, ab, bc, ca, depth - 1, ctr, rad);
}

static void add_octa_sphere(Mesh *m, Vec3 ctr, double rad) {
    Vec3 px = v3(1.0, 0.0, 0.0);
    Vec3 nx = v3(-1.0, 0.0, 0.0);
    Vec3 py = v3(0.0, 1.0, 0.0);
    Vec3 ny = v3(0.0, -1.0, 0.0);
    Vec3 pz = v3(0.0, 0.0, 1.0);
    Vec3 nz = v3(0.0, 0.0, -1.0);
    add_octa_sub(m, py, pz, px, 3, ctr, rad);
    add_octa_sub(m, py, px, nz, 3, ctr, rad);
    add_octa_sub(m, py, nz, nx, 3, ctr, rad);
    add_octa_sub(m, py, nx, pz, 3, ctr, rad);
    add_octa_sub(m, ny, px, pz, 3, ctr, rad);
    add_octa_sub(m, ny, nz, px, 3, ctr, rad);
    add_octa_sub(m, ny, nx, nz, 3, ctr, rad);
    add_octa_sub(m, ny, pz, nx, 3, ctr, rad);
}

static void add_shards(Mesh *m) {
    int64_t rng = 987654321LL;
    for (int i = 0; i < 128; i++) {
        rng = lcg_next(rng);
        double cx = ((double)(rng & 65535) / 65536.0 - 0.5) * 6.4;
        rng = lcg_next(rng);
        double cy = ((double)(rng & 65535) / 65536.0 - 0.5) * 2.2 + 0.45;
        rng = lcg_next(rng);
        double cz = -1.6 - ((double)(rng & 65535) / 65536.0) * 5.2;
        rng = lcg_next(rng);
        double sc = 0.14 + ((double)(rng & 4095) / 4096.0) * 0.22;
        Vec3 p0 = v3(cx, cy + sc, cz);
        Vec3 p1 = v3(cx - sc, cy - sc * 0.5, cz + sc * 0.7);
        Vec3 p2 = v3(cx + sc, cy - sc * 0.5, cz + sc * 0.7);
        Vec3 p3 = v3(cx, cy - sc * 0.5, cz - sc);
        push_tri(m, p0, p1, p2);
        push_tri(m, p0, p2, p3);
        push_tri(m, p0, p3, p1);
        push_tri(m, p1, p3, p2);
    }
}

static void quickselect_median(int *prim, const double *tri_c, int start, int end, int mid, int axis) {
    int lo = start;
    int hi = end - 1;
    while (lo < hi) {
        int piv_idx = lo + ((hi - lo) / 2);
        int piv = prim[piv_idx];
        double pc = tri_c[piv * 3 + axis];
        prim[piv_idx] = prim[hi];
        prim[hi] = piv;
        int store = lo;
        for (int j = lo; j < hi; j++) {
            int pj = prim[j];
            double cj = tri_c[pj * 3 + axis];
            if (cj < pc || (cj == pc && pj < piv)) {
                prim[j] = prim[store];
                prim[store] = pj;
                store++;
            }
        }
        prim[hi] = prim[store];
        prim[store] = piv;
        if (store == mid) {
            break;
        }
        if (store < mid) {
            lo = store + 1;
        } else {
            hi = store - 1;
        }
    }
}

static void build_bvh(const Mesh *m, Bvh *bvh) {
    for (int i = 0; i < m->count; i++) {
        bvh->prim[i] = i;
    }
    int st_node[STACK_CAP];
    int st_start[STACK_CAP];
    int st_end[STACK_CAP];
    int st_depth[STACK_CAP];
    int sp = 0;

    bvh->node_count = 1;
    bvh->leaf_count = 0;
    bvh->max_depth = 0;

    st_node[0] = 0;
    st_start[0] = 0;
    st_end[0] = m->count;
    st_depth[0] = 1;
    sp = 1;

    while (sp > 0) {
        sp--;
        int ni = st_node[sp];
        int start = st_start[sp];
        int end = st_end[sp];
        int depth = st_depth[sp];
        if (depth > bvh->max_depth) {
            bvh->max_depth = depth;
        }

        double mnx = INF_T, mny = INF_T, mnz = INF_T;
        double mxx = -INF_T, mxy = -INF_T, mxz = -INF_T;
        double cmnx = INF_T, cmny = INF_T, cmnz = INF_T;
        double cmxx = -INF_T, cmxy = -INF_T, cmxz = -INF_T;

        for (int i = start; i < end; i++) {
            int ti = bvh->prim[i];
            int bb = ti * 6;
            int cc = ti * 3;
            mnx = fmin2(mnx, m->tri_bb[bb + 0]);
            mny = fmin2(mny, m->tri_bb[bb + 1]);
            mnz = fmin2(mnz, m->tri_bb[bb + 2]);
            mxx = fmax2(mxx, m->tri_bb[bb + 3]);
            mxy = fmax2(mxy, m->tri_bb[bb + 4]);
            mxz = fmax2(mxz, m->tri_bb[bb + 5]);
            double cx = m->tri_c[cc + 0];
            double cy = m->tri_c[cc + 1];
            double cz = m->tri_c[cc + 2];
            cmnx = fmin2(cmnx, cx);
            cmny = fmin2(cmny, cy);
            cmnz = fmin2(cmnz, cz);
            cmxx = fmax2(cmxx, cx);
            cmxy = fmax2(cmxy, cy);
            cmxz = fmax2(cmxz, cz);
        }

        int nbb = ni * 6;
        bvh->node_bb[nbb + 0] = mnx;
        bvh->node_bb[nbb + 1] = mny;
        bvh->node_bb[nbb + 2] = mnz;
        bvh->node_bb[nbb + 3] = mxx;
        bvh->node_bb[nbb + 4] = mxy;
        bvh->node_bb[nbb + 5] = mxz;

        int n = end - start;
        int ntr = ni * 4;
        if (n <= LEAF_MAX) {
            bvh->node_tr[ntr + 0] = -1;
            bvh->node_tr[ntr + 1] = -1;
            bvh->node_tr[ntr + 2] = start;
            bvh->node_tr[ntr + 3] = n;
            bvh->leaf_count++;
            continue;
        }

        double ex = cmxx - cmnx;
        double ey = cmxy - cmny;
        double ez = cmxz - cmnz;
        int axis = 0;
        if (ey > ex && ey >= ez) {
            axis = 1;
        } else if (ez > ex && ez > ey) {
            axis = 2;
        }

        int mid = start + (n / 2);
        quickselect_median(bvh->prim, m->tri_c, start, end, mid, axis);

        int lc = bvh->node_count;
        int rc = lc + 1;
        bvh->node_count = lc + 2;
        bvh->node_tr[ntr + 0] = lc;
        bvh->node_tr[ntr + 1] = rc;
        bvh->node_tr[ntr + 2] = 0;
        bvh->node_tr[ntr + 3] = 0;

        st_node[sp] = rc;
        st_start[sp] = mid;
        st_end[sp] = end;
        st_depth[sp] = depth + 1;
        sp++;

        st_node[sp] = lc;
        st_start[sp] = start;
        st_end[sp] = mid;
        st_depth[sp] = depth + 1;
        sp++;
    }
}

static double slab_hit(
    const double *node_bb,
    int ni,
    double ox, double oy, double oz,
    double ix, double iy, double iz,
    double tmax
) {
    int b = ni * 6;
    double tx1 = (node_bb[b + 0] - ox) * ix;
    double tx2 = (node_bb[b + 3] - ox) * ix;
    double tmin = fmin2(tx1, tx2);
    double txmax = fmax2(tx1, tx2);

    double ty1 = (node_bb[b + 1] - oy) * iy;
    double ty2 = (node_bb[b + 4] - oy) * iy;
    tmin = fmax2(tmin, fmin2(ty1, ty2));
    double tymax = fmin2(txmax, fmax2(ty1, ty2));

    double tz1 = (node_bb[b + 2] - oz) * iz;
    double tz2 = (node_bb[b + 5] - oz) * iz;
    tmin = fmax2(tmin, fmin2(tz1, tz2));
    double tzmax = fmin2(tymax, fmax2(tz1, tz2));

    if (tzmax >= fmax2(tmin, RAY_TMIN) && tmin < tmax) {
        return tmin;
    }
    return INF_T;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) {
        return def_val;
    }
    int acc = 0;
    for (int i = 0; s[i]; i++) {
        if (s[i] < '0' || s[i] > '9') {
            return def_val;
        }
        acc = acc * 10 + (s[i] - '0');
    }
    return acc > 0 ? acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int n_rays = BASE_RAYS * scale;
    int grid_h = (BASE_RAYS / RAY_W) * scale;

    Mesh mesh;
    mesh.tri_geo = (double *)malloc((size_t)N_TRIS * 9 * sizeof(double));
    mesh.tri_bb = (double *)malloc((size_t)N_TRIS * 6 * sizeof(double));
    mesh.tri_c = (double *)malloc((size_t)N_TRIS * 3 * sizeof(double));
    mesh.count = 0;

    add_terrain(&mesh);
    add_octa_sphere(&mesh, v3(-1.45, 0.15, -4.20), 0.95);
    add_octa_sphere(&mesh, v3(1.35, 0.25, -4.65), 1.05);
    add_octa_sphere(&mesh, v3(0.05, 0.95, -5.60), 0.85);
    add_shards(&mesh);

    Bvh bvh;
    bvh.node_bb = (double *)malloc((size_t)MAX_NODES * 6 * sizeof(double));
    bvh.node_tr = (int *)malloc((size_t)MAX_NODES * 4 * sizeof(int));
    bvh.prim = (int *)malloc((size_t)N_TRIS * sizeof(int));

    build_bvh(&mesh, &bvh);

    int stk[STACK_CAP];
    double stk_t[STACK_CAP];

    int64_t rng = 135792468LL;
    int64_t hit_count = 0;
    int64_t nodes_visited = 0;
    int64_t tris_tested = 0;
    int64_t t_sum_e6 = 0;
    int64_t uv_sum_e6 = 0;
    uint64_t fnv = 14695981039346656037ULL;

    fnv = fnv64_step(fnv, bvh.node_count);
    fnv = fnv64_step(fnv, bvh.leaf_count);
    fnv = fnv64_step(fnv, bvh.max_depth);

    const double ox = 0.0;
    const double oy = 0.55;
    const double oz = 1.35;

    for (int k = 0; k < n_rays; k++) {
        int gx = k % RAY_W;
        int gy = k / RAY_W;
        int64_t s1 = lcg_next(rng);
        int64_t s2 = lcg_next(s1);
        rng = s2;

        double u = ((double)gx + (double)((s1 >> 6) & 65535) / 65536.0) / (double)RAY_W * 2.0 - 1.0;
        double v = 1.0 - ((double)gy + (double)((s2 >> 6) & 65535) / 65536.0) / (double)grid_h * 2.0;
        Vec3 rd = v3_norm(v3(u * 1.55, v * 0.95 - 0.12, -1.75));
        double dx = rd.x, dy = rd.y, dz = rd.z;
        double ix = safe_inv(dx), iy = safe_inv(dy), iz = safe_inv(dz);

        double best_t = INF_T;
        int best_tri = -1;
        double best_u = 0.0;
        double best_v = 0.0;

        double root_t = slab_hit(bvh.node_bb, 0, ox, oy, oz, ix, iy, iz, best_t);
        if (root_t < best_t) {
            int sp = 1;
            stk[0] = 0;
            stk_t[0] = root_t;

            while (sp > 0) {
                sp--;
                double nt = stk_t[sp];
                if (nt >= best_t) {
                    continue;
                }
                int ni = stk[sp];
                nodes_visited++;
                int tr_off = ni * 4;
                int cnt = bvh.node_tr[tr_off + 3];
                if (cnt > 0) {
                    int start = bvh.node_tr[tr_off + 2];
                    int end = start + cnt;
                    for (int p = start; p < end; p++) {
                        int ti = bvh.prim[p];
                        tris_tested++;
                        int g = ti * 9;
                        double v0x = mesh.tri_geo[g + 0];
                        double v0y = mesh.tri_geo[g + 1];
                        double v0z = mesh.tri_geo[g + 2];
                        double e1x = mesh.tri_geo[g + 3];
                        double e1y = mesh.tri_geo[g + 4];
                        double e1z = mesh.tri_geo[g + 5];
                        double e2x = mesh.tri_geo[g + 6];
                        double e2y = mesh.tri_geo[g + 7];
                        double e2z = mesh.tri_geo[g + 8];

                        double px = dy * e2z - dz * e2y;
                        double py = dz * e2x - dx * e2z;
                        double pz = dx * e2y - dy * e2x;
                        double det = e1x * px + e1y * py + e1z * pz;
                        if (det > MT_EPS || det < -MT_EPS) {
                            double inv_det = 1.0 / det;
                            double tx = ox - v0x;
                            double ty = oy - v0y;
                            double tz = oz - v0z;
                            double bu = (tx * px + ty * py + tz * pz) * inv_det;
                            if (bu >= 0.0 && bu <= 1.0) {
                                double qx = ty * e1z - tz * e1y;
                                double qy = tz * e1x - tx * e1z;
                                double qz = tx * e1y - ty * e1x;
                                double bv = (dx * qx + dy * qy + dz * qz) * inv_det;
                                if (bv >= 0.0 && bu + bv <= 1.0) {
                                    double t = (e2x * qx + e2y * qy + e2z * qz) * inv_det;
                                    if (t > RAY_TMIN && t < best_t) {
                                        best_t = t;
                                        best_tri = ti;
                                        best_u = bu;
                                        best_v = bv;
                                    }
                                }
                            }
                        }
                    }
                } else {
                    int lc = bvh.node_tr[tr_off + 0];
                    int rc = bvh.node_tr[tr_off + 1];
                    double tl = slab_hit(bvh.node_bb, lc, ox, oy, oz, ix, iy, iz, best_t);
                    double tr = slab_hit(bvh.node_bb, rc, ox, oy, oz, ix, iy, iz, best_t);
                    int hl = tl < best_t;
                    int hr = tr < best_t;
                    if (hl && hr) {
                        if (tl <= tr) {
                            stk[sp] = rc;
                            stk_t[sp] = tr;
                            sp++;
                            stk[sp] = lc;
                            stk_t[sp] = tl;
                            sp++;
                        } else {
                            stk[sp] = lc;
                            stk_t[sp] = tl;
                            sp++;
                            stk[sp] = rc;
                            stk_t[sp] = tr;
                            sp++;
                        }
                    } else if (hl) {
                        stk[sp] = lc;
                        stk_t[sp] = tl;
                        sp++;
                    } else if (hr) {
                        stk[sp] = rc;
                        stk_t[sp] = tr;
                        sp++;
                    }
                }
            }
        }

        if (best_tri >= 0) {
            int64_t qt = (int64_t)(best_t * 1000000.0 + 0.5);
            int64_t qu = (int64_t)(best_u * 1000000.0 + 0.5);
            int64_t qv = (int64_t)(best_v * 1000000.0 + 0.5);
            hit_count++;
            t_sum_e6 += qt;
            uv_sum_e6 += qu + qv;
            fnv = fnv64_step(fnv, best_tri);
            fnv = fnv64_step(fnv, qt);
            fnv = fnv64_step(fnv, qu);
            fnv = fnv64_step(fnv, qv);
        }
    }

    printf("graphics_bvh_ray_isect scale=%d tris=%d rays=%d bvh_nodes=%d leaves=%d max_depth=%d "
           "hit_count=%lld nodes_visited=%lld tris_tested=%lld t_sum_e6=%lld uv_sum_e6=%lld "
           "fnv64=%016llx\n",
           scale, mesh.count, n_rays, bvh.node_count, bvh.leaf_count, bvh.max_depth,
           (long long)hit_count, (long long)nodes_visited, (long long)tris_tested,
           (long long)t_sum_e6, (long long)uv_sum_e6, (unsigned long long)fnv);

    free(mesh.tri_geo);
    free(mesh.tri_bb);
    free(mesh.tri_c);
    free(bvh.node_bb);
    free(bvh.node_tr);
    free(bvh.prim);
    return 0;
}
