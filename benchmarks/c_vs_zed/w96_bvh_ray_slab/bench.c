/*
 * Flat-Array BVH AABB Slab Ray-Intersection Traversal Benchmark (C99 Reference)
 *
 * Builds a deterministic 2,048-box 3D scene, constructs a flat-array binary BVH
 * via iterative longest-centroid-extent midpoint splitting, and casts 32,768
 * deterministic rays (scaled by optional CLI arg) with near-child-first slab
 * AABB traversal, printing hit count and closest-t bit-exact IEEE-754 FNV-1a
 * hex checksum.
 *
 * Compile: gcc -O3 -ffp-contract=off benchmarks/c_vs_zed/w96_bvh_ray_slab/bench.c -o /tmp/c_bin -lm
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define N_BOXES    2048
#define BASE_RAYS  32768
#define RAY_W      256
#define LEAF_MAX   4
#define MAX_NODES  4096
#define STACK_CAP  64
#define INF_T      1.0e30
#define RAY_TMIN   1.0e-6
#define DIR_EPS    1.0e-9
#define INV_2P24   0.000000059604644775390625

static inline double fmin2(double a, double b) {
    return a < b ? a : b;
}

static inline double fmax2(double a, double b) {
    return a > b ? a : b;
}

static inline uint32_t lcg_next(uint32_t s) {
    return (uint32_t)((uint64_t)s * 1664525ULL + 1013904223ULL);
}

static inline double lcg_u01(uint32_t s) {
    return (double)(s >> 8) * INV_2P24;
}

static inline uint64_t fnv64_byte(uint64_t h, uint32_t b) {
    h ^= (uint64_t)(b & 0xFFu);
    h *= 0x00000100000001b3ULL;
    return h;
}

static inline uint64_t fnv64_u32(uint64_t h, uint32_t v) {
    h = fnv64_byte(h, v);
    h = fnv64_byte(h, v >> 8);
    h = fnv64_byte(h, v >> 16);
    h = fnv64_byte(h, v >> 24);
    return h;
}

static inline uint64_t fnv64_f64_bits(uint64_t h, double x) {
    uint64_t bits = 0;
    if (x != 0.0) {
        memcpy(&bits, &x, sizeof(bits));
    }
    h = fnv64_u32(h, (uint32_t)(bits & 0xFFFFFFFFULL));
    h = fnv64_u32(h, (uint32_t)(bits >> 32));
    return h;
}

static inline double slab_hit(
    double ox, double oy, double oz,
    double ix, double iy, double iz,
    double best_t,
    double bx0, double by0, double bz0,
    double bx1, double by1, double bz1
) {
    double tx0 = (bx0 - ox) * ix;
    double tx1 = (bx1 - ox) * ix;
    double tmin_x = fmin2(tx0, tx1);
    double tmax_x = fmax2(tx0, tx1);

    double ty0 = (by0 - oy) * iy;
    double ty1 = (by1 - oy) * iy;
    double tmin_y = fmin2(ty0, ty1);
    double tmax_y = fmax2(ty0, ty1);

    double tz0 = (bz0 - oz) * iz;
    double tz1 = (bz1 - oz) * iz;
    double tmin_z = fmin2(tz0, tz1);
    double tmax_z = fmax2(tz0, tz1);

    double t_enter = fmax2(RAY_TMIN, fmax2(tmin_x, fmax2(tmin_y, tmin_z)));
    double t_exit  = fmin2(best_t,   fmin2(tmax_x, fmin2(tmax_y, tmax_z)));
    if (t_enter <= t_exit) {
        return t_enter;
    }
    return -1.0;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (size_t i = 0; s[i] != '\0'; i++) {
        if (s[i] >= '0' && s[i] <= '9') {
            acc = acc * 10 + (s[i] - '0');
        } else {
            return def_val;
        }
    }
    return acc > 0 ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int n_rays = BASE_RAYS * scale;
    int grid_h = (BASE_RAYS / RAY_W) * scale;

    double *box_bb   = (double *)malloc((size_t)(N_BOXES * 6) * sizeof(double));
    double *box_cent = (double *)malloc((size_t)(N_BOXES * 3) * sizeof(double));
    double *node_bb  = (double *)malloc((size_t)(MAX_NODES * 6) * sizeof(double));
    int    *node_l   = (int *)malloc((size_t)MAX_NODES * sizeof(int));
    int    *node_r   = (int *)malloc((size_t)MAX_NODES * sizeof(int));
    int    *prim     = (int *)malloc((size_t)N_BOXES * sizeof(int));

    if (!box_bb || !box_cent || !node_bb || !node_l || !node_r || !prim) {
        fprintf(stderr, "allocation failed\n");
        return 1;
    }

    /* 1. Generate deterministic 2,048-box scene */
    uint32_t rng = 0x12345678u;
    for (int i = 0; i < N_BOXES; i++) {
        rng = lcg_next(rng); double u0 = lcg_u01(rng);
        rng = lcg_next(rng); double u1 = lcg_u01(rng);
        rng = lcg_next(rng); double u2 = lcg_u01(rng);
        rng = lcg_next(rng); double u3 = lcg_u01(rng);
        rng = lcg_next(rng); double u4 = lcg_u01(rng);
        rng = lcg_next(rng); double u5 = lcg_u01(rng);

        double cx = (u0 - 0.5) * 32.0;
        double cy = (u1 - 0.5) * 20.0;
        double cz = (u2 - 0.5) * 32.0;
        double hx = 0.15 + u3 * 0.70;
        double hy = 0.15 + u4 * 0.70;
        double hz = 0.15 + u5 * 0.70;

        box_bb[i * 6 + 0] = cx - hx;
        box_bb[i * 6 + 1] = cy - hy;
        box_bb[i * 6 + 2] = cz - hz;
        box_bb[i * 6 + 3] = cx + hx;
        box_bb[i * 6 + 4] = cy + hy;
        box_bb[i * 6 + 5] = cz + hz;

        box_cent[i * 3 + 0] = cx;
        box_cent[i * 3 + 1] = cy;
        box_cent[i * 3 + 2] = cz;

        prim[i] = i;
    }

    /* 2. Build flat-array binary BVH iteratively */
    int b_node[STACK_CAP];
    int b_start[STACK_CAP];
    int b_count[STACK_CAP];
    int b_depth[STACK_CAP];
    int bsp = 0;

    b_node[0]  = 0;
    b_start[0] = 0;
    b_count[0] = N_BOXES;
    b_depth[0] = 0;
    bsp = 1;

    int node_count = 1;
    int leaf_count = 0;
    int max_depth  = 0;

    while (bsp > 0) {
        bsp--;
        int ni    = b_node[bsp];
        int start = b_start[bsp];
        int count = b_count[bsp];
        int depth = b_depth[bsp];
        if (depth > max_depth) max_depth = depth;

        double mn_x = INF_T, mn_y = INF_T, mn_z = INF_T;
        double mx_x = -INF_T, mx_y = -INF_T, mx_z = -INF_T;
        double cmn_x = INF_T, cmn_y = INF_T, cmn_z = INF_T;
        double cmx_x = -INF_T, cmx_y = -INF_T, cmx_z = -INF_T;

        for (int k = 0; k < count; k++) {
            int p = prim[start + k];
            int bo = p * 6;
            mn_x = fmin2(mn_x, box_bb[bo + 0]);
            mn_y = fmin2(mn_y, box_bb[bo + 1]);
            mn_z = fmin2(mn_z, box_bb[bo + 2]);
            mx_x = fmax2(mx_x, box_bb[bo + 3]);
            mx_y = fmax2(mx_y, box_bb[bo + 4]);
            mx_z = fmax2(mx_z, box_bb[bo + 5]);

            int co = p * 3;
            double pcx = box_cent[co + 0];
            double pcy = box_cent[co + 1];
            double pcz = box_cent[co + 2];
            cmn_x = fmin2(cmn_x, pcx);
            cmn_y = fmin2(cmn_y, pcy);
            cmn_z = fmin2(cmn_z, pcz);
            cmx_x = fmax2(cmx_x, pcx);
            cmx_y = fmax2(cmx_y, pcy);
            cmx_z = fmax2(cmx_z, pcz);
        }

        int no = ni * 6;
        node_bb[no + 0] = mn_x;
        node_bb[no + 1] = mn_y;
        node_bb[no + 2] = mn_z;
        node_bb[no + 3] = mx_x;
        node_bb[no + 4] = mx_y;
        node_bb[no + 5] = mx_z;

        if (count <= LEAF_MAX || depth >= STACK_CAP - 2 || node_count + 2 > MAX_NODES) {
            node_l[ni] = start;
            node_r[ni] = -count;
            leaf_count++;
        } else {
            double ex = cmx_x - cmn_x;
            double ey = cmx_y - cmn_y;
            double ez = cmx_z - cmn_z;
            int axis = 0;
            double mid_val = 0.5 * (cmn_x + cmx_x);
            if (ey > ex && ey >= ez) {
                axis = 1;
                mid_val = 0.5 * (cmn_y + cmx_y);
            } else if (ez > ex && ez > ey) {
                axis = 2;
                mid_val = 0.5 * (cmn_z + cmx_z);
            }

            /* Lomuto partition around mid_val */
            int split = start;
            for (int j = start; j < start + count; j++) {
                int pj = prim[j];
                if (box_cent[pj * 3 + axis] < mid_val) {
                    int tmp = prim[split];
                    prim[split] = pj;
                    prim[j] = tmp;
                    split++;
                }
            }

            int lcnt = split - start;
            if (lcnt == 0 || lcnt == count) {
                lcnt = count / 2;
                split = start + lcnt;
            }
            int rcnt = count - lcnt;

            int li = node_count;
            int ri = node_count + 1;
            node_count += 2;
            node_l[ni] = li;
            node_r[ni] = ri;

            b_node[bsp]  = ri;
            b_start[bsp] = split;
            b_count[bsp] = rcnt;
            b_depth[bsp] = depth + 1;
            bsp++;

            b_node[bsp]  = li;
            b_start[bsp] = start;
            b_count[bsp] = lcnt;
            b_depth[bsp] = depth + 1;
            bsp++;
        }
    }

    /* 3. Cast 32,768 * scale deterministic rays through the flat BVH */
    uint64_t h = 0xcbf29ce484222325ULL;
    h = fnv64_u32(h, (uint32_t)node_count);
    h = fnv64_u32(h, (uint32_t)leaf_count);
    h = fnv64_u32(h, (uint32_t)max_depth);

    int64_t hit_count = 0;
    int64_t nodes_visited = 0;
    int64_t box_tests = 0;

    int    stk[STACK_CAP];
    double stk_t[STACK_CAP];

    double ox = 0.0;
    double oy = 2.5;
    double oz = 24.0;
    double inv_w = 1.0 / (double)RAY_W;
    double inv_h = 1.0 / (double)grid_h;

    for (int r = 0; r < n_rays; r++) {
        int px = r % RAY_W;
        int py = r / RAY_W;

        double u = (((double)px + 0.5) * inv_w) * 2.0 - 1.0;
        double v = 1.0 - (((double)py + 0.5) * inv_h) * 2.0;

        double raw_dx = u * 18.0;
        double raw_dy = v * 11.25 - 2.5;
        double raw_dz = -24.0;
        double inv_len = 1.0 / sqrt(raw_dx * raw_dx + raw_dy * raw_dy + raw_dz * raw_dz);
        double dx = raw_dx * inv_len;
        double dy = raw_dy * inv_len;
        double dz = raw_dz * inv_len;

        if (dx >= 0.0 && dx < DIR_EPS) dx = DIR_EPS;
        else if (dx < 0.0 && dx > -DIR_EPS) dx = -DIR_EPS;
        if (dy >= 0.0 && dy < DIR_EPS) dy = DIR_EPS;
        else if (dy < 0.0 && dy > -DIR_EPS) dy = -DIR_EPS;
        if (dz >= 0.0 && dz < DIR_EPS) dz = DIR_EPS;
        else if (dz < 0.0 && dz > -DIR_EPS) dz = -DIR_EPS;

        double ix = 1.0 / dx;
        double iy = 1.0 / dy;
        double iz = 1.0 / dz;

        double best_t = INF_T;
        int best_box = -1;

        double t_root = slab_hit(
            ox, oy, oz, ix, iy, iz, best_t,
            node_bb[0], node_bb[1], node_bb[2],
            node_bb[3], node_bb[4], node_bb[5]
        );

        if (t_root >= 0.0) {
            stk[0] = 0;
            stk_t[0] = t_root;
            int sp = 1;

            while (sp > 0) {
                sp--;
                int ni = stk[sp];
                double nt = stk_t[sp];
                if (nt > best_t) {
                    continue;
                }
                nodes_visited++;
                int nr = node_r[ni];
                if (nr < 0) {
                    int start = node_l[ni];
                    int cnt = -nr;
                    for (int k = 0; k < cnt; k++) {
                        int bi = prim[start + k];
                        int bo = bi * 6;
                        box_tests++;
                        double th = slab_hit(
                            ox, oy, oz, ix, iy, iz, best_t,
                            box_bb[bo + 0], box_bb[bo + 1], box_bb[bo + 2],
                            box_bb[bo + 3], box_bb[bo + 4], box_bb[bo + 5]
                        );
                        if (th >= 0.0) {
                            if (th < best_t || (th == best_t && bi < best_box)) {
                                best_t = th;
                                best_box = bi;
                            }
                        }
                    }
                } else {
                    int li = node_l[ni];
                    int ri = nr;
                    int lo = li * 6;
                    int ro = ri * 6;
                    double tl = slab_hit(
                        ox, oy, oz, ix, iy, iz, best_t,
                        node_bb[lo + 0], node_bb[lo + 1], node_bb[lo + 2],
                        node_bb[lo + 3], node_bb[lo + 4], node_bb[lo + 5]
                    );
                    double tr = slab_hit(
                        ox, oy, oz, ix, iy, iz, best_t,
                        node_bb[ro + 0], node_bb[ro + 1], node_bb[ro + 2],
                        node_bb[ro + 3], node_bb[ro + 4], node_bb[ro + 5]
                    );
                    if (tl >= 0.0 && tr >= 0.0) {
                        if (tl <= tr) {
                            stk[sp] = ri; stk_t[sp] = tr; sp++;
                            stk[sp] = li; stk_t[sp] = tl; sp++;
                        } else {
                            stk[sp] = li; stk_t[sp] = tl; sp++;
                            stk[sp] = ri; stk_t[sp] = tr; sp++;
                        }
                    } else if (tl >= 0.0) {
                        stk[sp] = li; stk_t[sp] = tl; sp++;
                    } else if (tr >= 0.0) {
                        stk[sp] = ri; stk_t[sp] = tr; sp++;
                    }
                }
            }
        }

        if (best_box >= 0) {
            hit_count++;
            h = fnv64_u32(h, (uint32_t)best_box);
            h = fnv64_f64_bits(h, best_t);
        }
    }

    printf(
        "w96_bvh_ray_slab boxes=%d rays=%d bvh_nodes=%d leaves=%d max_depth=%d "
        "hit_count=%lld nodes_visited=%lld box_tests=%lld closest_t_fnv64=%016llx\n",
        N_BOXES, n_rays, node_count, leaf_count, max_depth,
        (long long)hit_count, (long long)nodes_visited, (long long)box_tests,
        (unsigned long long)h
    );

    free(box_bb);
    free(box_cent);
    free(node_bb);
    free(node_l);
    free(node_r);
    free(prim);
    return 0;
}
