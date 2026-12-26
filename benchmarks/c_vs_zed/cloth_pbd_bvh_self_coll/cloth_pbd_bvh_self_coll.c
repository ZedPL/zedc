/* 3D Position-Based Dynamics (PBD) Cloth Mesh Distance + 4-Vertex Dihedral Bending Constraints
 * + Dynamic AABB-BVH Vertex-Triangle Self-Collision Resolution (C99 Reference).
 * Pure deterministic computation, bit-exact IEEE-754 parity with Pure-Zed counterpart.
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define GRID_W 20
#define GRID_H 20
#define NUM_V (GRID_W * GRID_H)
#define NUM_T (2 * (GRID_W - 1) * (GRID_H - 1))
#define MAX_DIST_C 1500
#define MAX_BEND_C 1100
#define MAX_BVH_NODES 1536
#define BVH_LEAF_MAX 4
#define BASE_FRAMES 24
#define SUBSTEPS 3
#define SOLVER_ITERS 4
#define REBUILD_EVERY 8

static const double PI_V = 3.14159265358979323846;
static const double CELL = 0.10;
static const double DT = 0.004;
static const double GRAV = -9.81;
static const double DAMPING = 0.994;
static const double K_STRETCH = 0.85;
static const double K_SHEAR = 0.65;
static const double K_BEND = 0.35;
static const double THICKNESS = 0.045;
static const double THICK_SQ = 0.002025;
static const double K_SELF_COLL = 0.75;
static const double FLOOR_Y = -0.05;
static const double SPHERE_R = 0.40;

typedef struct {
    int n_dist;
    int d_i0[MAX_DIST_C];
    int d_i1[MAX_DIST_C];
    double d_rest[MAX_DIST_C];
    double d_stiff[MAX_DIST_C];

    int n_bend;
    int b_i0[MAX_BEND_C];
    int b_i1[MAX_BEND_C];
    int b_i2[MAX_BEND_C];
    int b_i3[MAX_BEND_C];

    int tri_a[NUM_T];
    int tri_b[NUM_T];
    int tri_c[NUM_T];
    int v_row[NUM_V];
    int v_col[NUM_V];
    double inv_m[NUM_V];
} Mesh;

typedef struct {
    double px[NUM_V];
    double py[NUM_V];
    double pz[NUM_V];
    double ox[NUM_V];
    double oy[NUM_V];
    double oz[NUM_V];
    double vx[NUM_V];
    double vy[NUM_V];
    double vz[NUM_V];

    double bvh_bb[MAX_BVH_NODES * 6];
    int bvh_tr[MAX_BVH_NODES * 4];
    int bvh_prim[NUM_T];
    double tri_cx[NUM_T];
    double tri_cy[NUM_T];
    double tri_cz[NUM_T];
    int bvh_node_count;

    int stk[64];
    int64_t st[8];
    uint64_t pos_h;
    uint64_t vel_h;
} Sim;

static inline double fmin2(double a, double b) { return a < b ? a : b; }
static inline double fmax2(double a, double b) { return a > b ? a : b; }
static inline double cf(double v, double lo, double hi) {
    return v < lo ? lo : (v > hi ? hi : v);
}

static inline int64_t ri64(double v) {
    return (int64_t)(v >= 0.0 ? (v + 0.5) : (v - 0.5));
}

static inline double fsin(double x) {
    double tp = 2.0 * PI_V;
    double hp = 0.5 * PI_V;
    double r0 = x - (double)ri64(x / tp) * tp;
    double r = (r0 > hp) ? (PI_V - r0) : ((r0 < -hp) ? (-PI_V - r0) : r0);
    double r2 = r * r;
    return r * (1.0 - r2 / 6.0 * (1.0 - r2 / 20.0 * (1.0 - r2 / 42.0 * (1.0 - r2 / 72.0))));
}

static inline double fcos(double x) { return fsin(x + 0.5 * PI_V); }

static inline uint32_t lcg_next(uint32_t s) {
    return (uint32_t)(((uint64_t)s * 1664525ULL + 1013904223ULL) & 0xffffffffULL);
}

static inline double lcg_signed(uint32_t s) {
    return (double)(s >> 8) / 8388608.0 - 1.0;
}

static inline uint64_t fnv64_step(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h ^= (u >> (k * 8)) & 0xffULL;
        h *= 1099511628211ULL;
    }
    return h;
}

static inline int vid(int r, int c) { return r * GRID_W + c; }

static void build_mesh(Mesh *m, Sim *s) {
    m->n_dist = 0;
    m->n_bend = 0;

    uint32_t rng = 324508639U;
    for (int r = 0; r < GRID_H; r++) {
        for (int c = 0; c < GRID_W; c++) {
            int i = vid(r, c);
            m->v_row[i] = r;
            m->v_col[i] = c;
            m->inv_m[i] = (r == 0 && (c == 0 || c == GRID_W - 1)) ? 0.0 : 1.0;

            rng = lcg_next(rng);
            double jx = lcg_signed(rng) * 0.002;
            rng = lcg_next(rng);
            double jy = lcg_signed(rng) * 0.002;
            rng = lcg_next(rng);
            double jz = lcg_signed(rng) * 0.002;

            double u = ((double)c - 9.5) * CELL;
            double v = ((double)r - 9.5) * CELL;
            double x = u + jx;
            double y = 0.36 + 0.08 * fcos(u * 2.5) + jy;
            double z = v * 0.72 + 0.14 * fsin(v * 3.0) + jz;

            s->px[i] = x;
            s->py[i] = y;
            s->pz[i] = z;
            s->ox[i] = x;
            s->oy[i] = y;
            s->oz[i] = z;
            s->vx[i] = 0.0;
            s->vy[i] = 0.0;
            s->vz[i] = 0.0;
        }
    }

    /* Structural horizontal */
    for (int r = 0; r < GRID_H; r++) {
        for (int c = 0; c < GRID_W - 1; c++) {
            int k = m->n_dist++;
            m->d_i0[k] = vid(r, c);
            m->d_i1[k] = vid(r, c + 1);
            m->d_rest[k] = CELL;
            m->d_stiff[k] = K_STRETCH;
        }
    }
    /* Structural vertical */
    for (int r = 0; r < GRID_H - 1; r++) {
        for (int c = 0; c < GRID_W; c++) {
            int k = m->n_dist++;
            m->d_i0[k] = vid(r, c);
            m->d_i1[k] = vid(r + 1, c);
            m->d_rest[k] = CELL;
            m->d_stiff[k] = K_STRETCH;
        }
    }
    /* Shear diagonals */
    double diag_len = CELL * sqrt(2.0);
    for (int r = 0; r < GRID_H - 1; r++) {
        for (int c = 0; c < GRID_W - 1; c++) {
            int k1 = m->n_dist++;
            m->d_i0[k1] = vid(r, c);
            m->d_i1[k1] = vid(r + 1, c + 1);
            m->d_rest[k1] = diag_len;
            m->d_stiff[k1] = K_SHEAR;

            int k2 = m->n_dist++;
            m->d_i0[k2] = vid(r, c + 1);
            m->d_i1[k2] = vid(r + 1, c);
            m->d_rest[k2] = diag_len;
            m->d_stiff[k2] = K_SHEAR;
        }
    }

    /* Triangles: T0 = (v00, v10, v11), T1 = (v00, v11, v01) */
    int ti = 0;
    for (int r = 0; r < GRID_H - 1; r++) {
        for (int c = 0; c < GRID_W - 1; c++) {
            int v00 = vid(r, c);
            int v01 = vid(r, c + 1);
            int v10 = vid(r + 1, c);
            int v11 = vid(r + 1, c + 1);

            m->tri_a[ti] = v00;
            m->tri_b[ti] = v10;
            m->tri_c[ti] = v11;
            ti++;

            m->tri_a[ti] = v00;
            m->tri_b[ti] = v11;
            m->tri_c[ti] = v01;
            ti++;

            /* Diagonal dihedral bend: shared edge (v00, v11), opp (v10, v01) */
            int kb = m->n_bend++;
            m->b_i0[kb] = v00;
            m->b_i1[kb] = v11;
            m->b_i2[kb] = v10;
            m->b_i3[kb] = v01;
        }
    }

    /* Interior vertical edge dihedral bend */
    for (int r = 0; r < GRID_H - 1; r++) {
        for (int c = 0; c < GRID_W - 2; c++) {
            int kb = m->n_bend++;
            m->b_i0[kb] = vid(r, c + 1);
            m->b_i1[kb] = vid(r + 1, c + 1);
            m->b_i2[kb] = vid(r, c);
            m->b_i3[kb] = vid(r + 1, c + 2);
        }
    }

    /* Interior horizontal edge dihedral bend */
    for (int r = 0; r < GRID_H - 2; r++) {
        for (int c = 0; c < GRID_W - 1; c++) {
            int kb = m->n_bend++;
            m->b_i0[kb] = vid(r + 1, c);
            m->b_i1[kb] = vid(r + 1, c + 1);
            m->b_i2[kb] = vid(r, c);
            m->b_i3[kb] = vid(r + 2, c + 1);
        }
    }

    for (int t = 0; t < NUM_T; t++) {
        s->bvh_prim[t] = t;
    }
}

static int bvh_build_node(const Mesh *m, Sim *s, int start, int count) {
    int ni = s->bvh_node_count++;
    double mnx = 1.0e30, mny = 1.0e30, mnz = 1.0e30;
    double mxx = -1.0e30, mxy = -1.0e30, mxz = -1.0e30;
    double cmnx = 1.0e30, cmny = 1.0e30, cmnz = 1.0e30;
    double cmxx = -1.0e30, cmxy = -1.0e30, cmxz = -1.0e30;

    for (int k = 0; k < count; k++) {
        int t = s->bvh_prim[start + k];
        int a = m->tri_a[t], b = m->tri_b[t], c = m->tri_c[t];
        double tx0 = fmin2(s->px[a], fmin2(s->px[b], s->px[c]));
        double ty0 = fmin2(s->py[a], fmin2(s->py[b], s->py[c]));
        double tz0 = fmin2(s->pz[a], fmin2(s->pz[b], s->pz[c]));
        double tx1 = fmax2(s->px[a], fmax2(s->px[b], s->px[c]));
        double ty1 = fmax2(s->py[a], fmax2(s->py[b], s->py[c]));
        double tz1 = fmax2(s->pz[a], fmax2(s->pz[b], s->pz[c]));
        mnx = fmin2(mnx, tx0);
        mny = fmin2(mny, ty0);
        mnz = fmin2(mnz, tz0);
        mxx = fmax2(mxx, tx1);
        mxy = fmax2(mxy, ty1);
        mxz = fmax2(mxz, tz1);

        double cx = s->tri_cx[t], cy = s->tri_cy[t], cz = s->tri_cz[t];
        cmnx = fmin2(cmnx, cx);
        cmny = fmin2(cmny, cy);
        cmnz = fmin2(cmnz, cz);
        cmxx = fmax2(cmxx, cx);
        cmxy = fmax2(cmxy, cy);
        cmxz = fmax2(cmxz, cz);
    }

    int b6 = ni * 6;
    s->bvh_bb[b6 + 0] = mnx;
    s->bvh_bb[b6 + 1] = mny;
    s->bvh_bb[b6 + 2] = mnz;
    s->bvh_bb[b6 + 3] = mxx;
    s->bvh_bb[b6 + 4] = mxy;
    s->bvh_bb[b6 + 5] = mxz;

    int t4 = ni * 4;
    if (count <= BVH_LEAF_MAX || s->bvh_node_count + 2 >= MAX_BVH_NODES) {
        s->bvh_tr[t4 + 0] = -1;
        s->bvh_tr[t4 + 1] = -1;
        s->bvh_tr[t4 + 2] = start;
        s->bvh_tr[t4 + 3] = count;
        return ni;
    }

    double ex = cmxx - cmnx;
    double ey = cmxy - cmny;
    double ez = cmxz - cmnz;
    int axis = 0;
    double mid = 0.5 * (cmnx + cmxx);
    if (ey > ex && ey >= ez) {
        axis = 1;
        mid = 0.5 * (cmny + cmxy);
    } else if (ez > ex && ez > ey) {
        axis = 2;
        mid = 0.5 * (cmnz + cmxz);
    }

    int i = start;
    int j = start + count - 1;
    while (i <= j) {
        int ti = s->bvh_prim[i];
        double cv = (axis == 0) ? s->tri_cx[ti] : ((axis == 1) ? s->tri_cy[ti] : s->tri_cz[ti]);
        if (cv < mid) {
            i++;
        } else {
            int tmp = s->bvh_prim[j];
            s->bvh_prim[j] = ti;
            s->bvh_prim[i] = tmp;
            j--;
        }
    }

    int left_cnt = i - start;
    if (left_cnt <= 0 || left_cnt >= count) {
        left_cnt = count / 2;
    }

    int lc = bvh_build_node(m, s, start, left_cnt);
    int rc = bvh_build_node(m, s, start + left_cnt, count - left_cnt);
    s->bvh_tr[t4 + 0] = lc;
    s->bvh_tr[t4 + 1] = rc;
    s->bvh_tr[t4 + 2] = 0;
    s->bvh_tr[t4 + 3] = 0;
    return ni;
}

static void bvh_rebuild(const Mesh *m, Sim *s) {
    for (int t = 0; t < NUM_T; t++) {
        int a = m->tri_a[t], b = m->tri_b[t], c = m->tri_c[t];
        s->tri_cx[t] = (s->px[a] + s->px[b] + s->px[c]) * (1.0 / 3.0);
        s->tri_cy[t] = (s->py[a] + s->py[b] + s->py[c]) * (1.0 / 3.0);
        s->tri_cz[t] = (s->pz[a] + s->pz[b] + s->pz[c]) * (1.0 / 3.0);
        s->bvh_prim[t] = t;
    }
    s->bvh_node_count = 0;
    bvh_build_node(m, s, 0, NUM_T);
    s->st[0]++;
}

static void bvh_refit(const Mesh *m, Sim *s) {
    for (int ni = s->bvh_node_count - 1; ni >= 0; ni--) {
        int t4 = ni * 4;
        int cnt = s->bvh_tr[t4 + 3];
        int b6 = ni * 6;
        if (cnt > 0) {
            int start = s->bvh_tr[t4 + 2];
            double mnx = 1.0e30, mny = 1.0e30, mnz = 1.0e30;
            double mxx = -1.0e30, mxy = -1.0e30, mxz = -1.0e30;
            for (int k = 0; k < cnt; k++) {
                int t = s->bvh_prim[start + k];
                int a = m->tri_a[t], b = m->tri_b[t], c = m->tri_c[t];
                mnx = fmin2(mnx, fmin2(s->px[a], fmin2(s->px[b], s->px[c])));
                mny = fmin2(mny, fmin2(s->py[a], fmin2(s->py[b], s->py[c])));
                mnz = fmin2(mnz, fmin2(s->pz[a], fmin2(s->pz[b], s->pz[c])));
                mxx = fmax2(mxx, fmax2(s->px[a], fmax2(s->px[b], s->px[c])));
                mxy = fmax2(mxy, fmax2(s->py[a], fmax2(s->py[b], s->py[c])));
                mxz = fmax2(mxz, fmax2(s->pz[a], fmax2(s->pz[b], s->pz[c])));
            }
            s->bvh_bb[b6 + 0] = mnx;
            s->bvh_bb[b6 + 1] = mny;
            s->bvh_bb[b6 + 2] = mnz;
            s->bvh_bb[b6 + 3] = mxx;
            s->bvh_bb[b6 + 4] = mxy;
            s->bvh_bb[b6 + 5] = mxz;
        } else {
            int lc = s->bvh_tr[t4 + 0] * 6;
            int rc = s->bvh_tr[t4 + 1] * 6;
            s->bvh_bb[b6 + 0] = fmin2(s->bvh_bb[lc + 0], s->bvh_bb[rc + 0]);
            s->bvh_bb[b6 + 1] = fmin2(s->bvh_bb[lc + 1], s->bvh_bb[rc + 1]);
            s->bvh_bb[b6 + 2] = fmin2(s->bvh_bb[lc + 2], s->bvh_bb[rc + 2]);
            s->bvh_bb[b6 + 3] = fmax2(s->bvh_bb[lc + 3], s->bvh_bb[rc + 3]);
            s->bvh_bb[b6 + 4] = fmax2(s->bvh_bb[lc + 4], s->bvh_bb[rc + 4]);
            s->bvh_bb[b6 + 5] = fmax2(s->bvh_bb[lc + 5], s->bvh_bb[rc + 5]);
        }
    }
    s->st[1]++;
}

static void solve_distance(const Mesh *m, Sim *s) {
    for (int k = 0; k < m->n_dist; k++) {
        int i = m->d_i0[k];
        int j = m->d_i1[k];
        double wi = m->inv_m[i];
        double wj = m->inv_m[j];
        double wsum = wi + wj;
        if (wsum <= 0.0) continue;

        double dx = s->px[j] - s->px[i];
        double dy = s->py[j] - s->py[i];
        double dz = s->pz[j] - s->pz[i];
        double d2 = dx * dx + dy * dy + dz * dz;
        if (d2 <= 1.0e-24) continue;
        double dist = sqrt(d2);
        double corr = m->d_stiff[k] * (dist - m->d_rest[k]) / (dist * wsum);
        double si = wi * corr;
        double sj = wj * corr;
        s->px[i] += si * dx;
        s->py[i] += si * dy;
        s->pz[i] += si * dz;
        s->px[j] -= sj * dx;
        s->py[j] -= sj * dy;
        s->pz[j] -= sj * dz;
    }
}

static void solve_bending(const Mesh *m, Sim *s) {
    for (int k = 0; k < m->n_bend; k++) {
        int i0 = m->b_i0[k];
        int i1 = m->b_i1[k];
        int i2 = m->b_i2[k];
        int i3 = m->b_i3[k];
        double w0 = m->inv_m[i0];
        double w1 = m->inv_m[i1];
        double w2 = m->inv_m[i2];
        double w3 = m->inv_m[i3];

        double ex = s->px[i1] - s->px[i0];
        double ey = s->py[i1] - s->py[i0];
        double ez = s->pz[i1] - s->pz[i0];

        double e1x = s->px[i2] - s->px[i0];
        double e1y = s->py[i2] - s->py[i0];
        double e1z = s->pz[i2] - s->pz[i0];

        double e2x = s->px[i3] - s->px[i0];
        double e2y = s->py[i3] - s->py[i0];
        double e2z = s->pz[i3] - s->pz[i0];

        double c1x = ey * e1z - ez * e1y;
        double c1y = ez * e1x - ex * e1z;
        double c1z = ex * e1y - ey * e1x;

        double c2x = e2y * ez - e2z * ey;
        double c2y = e2z * ex - e2x * ez;
        double c2z = e2x * ey - e2y * ex;

        double l1sq = c1x * c1x + c1y * c1y + c1z * c1z;
        double l2sq = c2x * c2x + c2y * c2y + c2z * c2z;
        if (l1sq <= 1.0e-20 || l2sq <= 1.0e-20) continue;

        double inv1 = 1.0 / sqrt(l1sq);
        double inv2 = 1.0 / sqrt(l2sq);
        double n1x = c1x * inv1, n1y = c1y * inv1, n1z = c1z * inv1;
        double n2x = c2x * inv2, n2y = c2y * inv2, n2z = c2z * inv2;

        double d = cf(n1x * n2x + n1y * n2y + n1z * n2z, -1.0, 1.0);
        double err = 1.0 - d;
        if (err <= 1.0e-7) continue;

        double q2x = ((n2y * ez - n2z * ey) - d * (n1y * ez - n1z * ey)) * inv1;
        double q2y = ((n2z * ex - n2x * ez) - d * (n1z * ex - n1x * ez)) * inv1;
        double q2z = ((n2x * ey - n2y * ex) - d * (n1x * ey - n1y * ex)) * inv1;

        double q3x = ((ey * n1z - ez * n1y) - d * (ey * n2z - ez * n2y)) * inv2;
        double q3y = ((ez * n1x - ex * n1z) - d * (ez * n2x - ex * n2z)) * inv2;
        double q3z = ((ex * n1y - ey * n1x) - d * (ex * n2y - ey * n2x)) * inv2;

        double q1x = ((e1y * n2z - e1z * n2y) - d * (e1y * n1z - e1z * n1y)) * inv1
                   + ((n1y * e2z - n1z * e2y) - d * (n2y * e2z - n2z * e2y)) * inv2;
        double q1y = ((e1z * n2x - e1x * n2z) - d * (e1z * n1x - e1x * n1z)) * inv1
                   + ((n1z * e2x - n1x * e2z) - d * (n2z * e2x - n2x * e2z)) * inv2;
        double q1z = ((e1x * n2y - e1y * n2x) - d * (e1x * n1y - e1y * n1x)) * inv1
                   + ((n1x * e2y - n1y * e2x) - d * (n2x * e2y - n2y * e2x)) * inv2;

        double q0x = -(q1x + q2x + q3x);
        double q0y = -(q1y + q2y + q3y);
        double q0z = -(q1z + q2z + q3z);

        double denom = w0 * (q0x * q0x + q0y * q0y + q0z * q0z)
                     + w1 * (q1x * q1x + q1y * q1y + q1z * q1z)
                     + w2 * (q2x * q2x + q2y * q2y + q2z * q2z)
                     + w3 * (q3x * q3x + q3y * q3y + q3z * q3z);
        if (denom <= 1.0e-18) continue;

        double lam = K_BEND * err / denom;
        double s0 = w0 * lam;
        double s1 = w1 * lam;
        double s2 = w2 * lam;
        double s3 = w3 * lam;

        s->px[i0] += s0 * q0x; s->py[i0] += s0 * q0y; s->pz[i0] += s0 * q0z;
        s->px[i1] += s1 * q1x; s->py[i1] += s1 * q1y; s->pz[i1] += s1 * q1z;
        s->px[i2] += s2 * q2x; s->py[i2] += s2 * q2y; s->pz[i2] += s2 * q2z;
        s->px[i3] += s3 * q3x; s->py[i3] += s3 * q3y; s->pz[i3] += s3 * q3z;
    }
}

static inline int is_1ring(const Mesh *m, int v, int u) {
    int dr = m->v_row[v] - m->v_row[u];
    int dc = m->v_col[v] - m->v_col[u];
    return (dr >= -1 && dr <= 1 && dc >= -1 && dc <= 1);
}

static void closest_pt_tri_bary(
    double px, double py, double pz,
    double ax, double ay, double az,
    double bx, double by, double bz,
    double cx, double cy, double cz,
    double *out_b0, double *out_b1, double *out_b2
) {
    double abx = bx - ax, aby = by - ay, abz = bz - az;
    double acx = cx - ax, acy = cy - ay, acz = cz - az;
    double apx = px - ax, apy = py - ay, apz = pz - az;

    double d1 = abx * apx + aby * apy + abz * apz;
    double d2 = acx * apx + acy * apy + acz * apz;
    if (d1 <= 0.0 && d2 <= 0.0) {
        *out_b0 = 1.0; *out_b1 = 0.0; *out_b2 = 0.0;
        return;
    }

    double bpx = px - bx, bpy = py - by, bpz = pz - bz;
    double d3 = abx * bpx + aby * bpy + abz * bpz;
    double d4 = acx * bpx + acy * bpy + acz * bpz;
    if (d3 >= 0.0 && d4 <= d3) {
        *out_b0 = 0.0; *out_b1 = 1.0; *out_b2 = 0.0;
        return;
    }

    double vc = d1 * d4 - d3 * d2;
    if (vc <= 0.0 && d1 >= 0.0 && d3 <= 0.0) {
        double v = d1 / (d1 - d3);
        *out_b0 = 1.0 - v; *out_b1 = v; *out_b2 = 0.0;
        return;
    }

    double cpx = px - cx, cpy = py - cy, cpz = pz - cz;
    double d5 = abx * cpx + aby * cpy + abz * cpz;
    double d6 = acx * cpx + acy * cpy + acz * cpz;
    if (d6 >= 0.0 && d5 <= d6) {
        *out_b0 = 0.0; *out_b1 = 0.0; *out_b2 = 1.0;
        return;
    }

    double vb = d5 * d2 - d1 * d6;
    if (vb <= 0.0 && d2 >= 0.0 && d6 <= 0.0) {
        double w = d2 / (d2 - d6);
        *out_b0 = 1.0 - w; *out_b1 = 0.0; *out_b2 = w;
        return;
    }

    double va = d3 * d6 - d5 * d4;
    if (va <= 0.0 && (d4 - d3) >= 0.0 && (d5 - d6) >= 0.0) {
        double w = (d4 - d3) / ((d4 - d3) + (d5 - d6));
        *out_b0 = 0.0; *out_b1 = 1.0 - w; *out_b2 = w;
        return;
    }

    double denom = 1.0 / (va + vb + vc);
    double v = vb * denom;
    double w = vc * denom;
    *out_b0 = 1.0 - v - w;
    *out_b1 = v;
    *out_b2 = w;
}

static void solve_bvh_self_collisions(const Mesh *m, Sim *s) {
    int64_t nodes_v = 0;
    int64_t tri_t = 0;
    int64_t hits = 0;

    for (int v = 0; v < NUM_V; v++) {
        double wv = m->inv_m[v];
        if (wv <= 0.0) continue;

        double vx = s->px[v], vy = s->py[v], vz = s->pz[v];
        double qmnx = vx - THICKNESS, qmny = vy - THICKNESS, qmnz = vz - THICKNESS;
        double qmxx = vx + THICKNESS, qmxy = vy + THICKNESS, qmxz = vz + THICKNESS;

        int sp = 0;
        s->stk[sp++] = 0;
        while (sp > 0) {
            int ni = s->stk[--sp];
            nodes_v++;
            int b6 = ni * 6;
            if (qmxx < s->bvh_bb[b6 + 0] || qmnx > s->bvh_bb[b6 + 3] ||
                qmxy < s->bvh_bb[b6 + 1] || qmny > s->bvh_bb[b6 + 4] ||
                qmxz < s->bvh_bb[b6 + 2] || qmnz > s->bvh_bb[b6 + 5]) {
                continue;
            }
            int t4 = ni * 4;
            int cnt = s->bvh_tr[t4 + 3];
            if (cnt > 0) {
                int start = s->bvh_tr[t4 + 2];
                for (int k = 0; k < cnt; k++) {
                    int t = s->bvh_prim[start + k];
                    int a = m->tri_a[t];
                    int b = m->tri_b[t];
                    int c = m->tri_c[t];
                    if (is_1ring(m, v, a) || is_1ring(m, v, b) || is_1ring(m, v, c)) {
                        continue;
                    }
                    tri_t++;
                    double b0, b1, b2;
                    closest_pt_tri_bary(
                        vx, vy, vz,
                        s->px[a], s->py[a], s->pz[a],
                        s->px[b], s->py[b], s->pz[b],
                        s->px[c], s->py[c], s->pz[c],
                        &b0, &b1, &b2
                    );
                    double qx = b0 * s->px[a] + b1 * s->px[b] + b2 * s->px[c];
                    double qy = b0 * s->py[a] + b1 * s->py[b] + b2 * s->py[c];
                    double qz = b0 * s->pz[a] + b1 * s->pz[b] + b2 * s->pz[c];
                    double dx = vx - qx;
                    double dy = vy - qy;
                    double dz = vz - qz;
                    double d2 = dx * dx + dy * dy + dz * dz;
                    if (d2 < THICK_SQ && d2 > 1.0e-18) {
                        hits++;
                        double dist = sqrt(d2);
                        double pen = THICKNESS - dist;
                        double invd = 1.0 / dist;
                        double nx = dx * invd, ny = dy * invd, nz = dz * invd;
                        double wa = m->inv_m[a];
                        double wb = m->inv_m[b];
                        double wc = m->inv_m[c];
                        double wsum = wv + wa * b0 * b0 + wb * b1 * b1 + wc * b2 * b2;
                        double sc = K_SELF_COLL * pen / wsum;
                        double sv = wv * sc;
                        double sa = wa * b0 * sc;
                        double sb = wb * b1 * sc;
                        double scw = wc * b2 * sc;

                        vx += sv * nx; vy += sv * ny; vz += sv * nz;
                        s->px[v] = vx; s->py[v] = vy; s->pz[v] = vz;
                        s->px[a] -= sa * nx; s->py[a] -= sa * ny; s->pz[a] -= sa * nz;
                        s->px[b] -= sb * nx; s->py[b] -= sb * ny; s->pz[b] -= sb * nz;
                        s->px[c] -= scw * nx; s->py[c] -= scw * ny; s->pz[c] -= scw * nz;

                        qmnx = vx - THICKNESS; qmny = vy - THICKNESS; qmnz = vz - THICKNESS;
                        qmxx = vx + THICKNESS; qmxy = vy + THICKNESS; qmxz = vz + THICKNESS;
                    }
                }
            } else {
                int lc = s->bvh_tr[t4 + 0];
                int rc = s->bvh_tr[t4 + 1];
                if (sp + 2 <= 64) {
                    s->stk[sp++] = rc;
                    s->stk[sp++] = lc;
                }
            }
        }
    }

    s->st[2] += nodes_v;
    s->st[3] += tri_t;
    s->st[4] += hits;
}

static void solve_env_collisions(const Mesh *m, Sim *s, double sx, double sy, double sz) {
    int64_t sh = 0;
    int64_t fh = 0;
    double r_eff = SPHERE_R + 0.015;
    double r2_eff = r_eff * r_eff;

    for (int i = 0; i < NUM_V; i++) {
        if (m->inv_m[i] <= 0.0) continue;
        double dx = s->px[i] - sx;
        double dy = s->py[i] - sy;
        double dz = s->pz[i] - sz;
        double d2 = dx * dx + dy * dy + dz * dz;
        if (d2 < r2_eff && d2 > 1.0e-18) {
            sh++;
            double invd = r_eff / sqrt(d2);
            s->px[i] = sx + dx * invd;
            s->py[i] = sy + dy * invd;
            s->pz[i] = sz + dz * invd;
        }
        if (s->py[i] < FLOOR_Y) {
            fh++;
            s->py[i] = FLOOR_Y;
            s->px[i] = s->ox[i] + (s->px[i] - s->ox[i]) * 0.75;
            s->pz[i] = s->oz[i] + (s->pz[i] - s->oz[i]) * 0.75;
        }
    }
    s->st[5] += sh;
    s->st[6] += fh;
}

static void step_substep(const Mesh *m, Sim *s, int step_idx) {
    double t = (double)step_idx * DT;
    double wind_x = 1.8 * fsin(t * 5.0) + 0.6;
    double wind_z = -2.2 * fcos(t * 3.7) - 0.8;
    double sx = 0.08 * fsin(t * 2.5);
    double sy = -0.18;
    double sz = 0.05 * fcos(t * 2.0);

    for (int i = 0; i < NUM_V; i++) {
        s->ox[i] = s->px[i];
        s->oy[i] = s->py[i];
        s->oz[i] = s->pz[i];
        if (m->inv_m[i] > 0.0) {
            double ax = wind_x * (0.6 + 0.4 * fsin(s->pz[i] * 3.0 + t * 4.0));
            double ay = GRAV;
            double az = wind_z * (0.6 + 0.4 * fcos(s->px[i] * 3.0 + t * 3.0));
            double vx = (s->vx[i] + ax * DT) * DAMPING;
            double vy = (s->vy[i] + ay * DT) * DAMPING;
            double vz = (s->vz[i] + az * DT) * DAMPING;
            s->px[i] += vx * DT;
            s->py[i] += vy * DT;
            s->pz[i] += vz * DT;
        }
    }

    for (int it = 0; it < SOLVER_ITERS; it++) {
        solve_distance(m, s);
        solve_bending(m, s);
        solve_env_collisions(m, s, sx, sy, sz);
    }

    if ((step_idx % REBUILD_EVERY) == 0) {
        bvh_rebuild(m, s);
    } else {
        bvh_refit(m, s);
    }
    solve_bvh_self_collisions(m, s);
    solve_env_collisions(m, s, sx, sy, sz);

    double inv_dt = 1.0 / DT;
    for (int i = 0; i < NUM_V; i++) {
        if (m->inv_m[i] > 0.0) {
            s->vx[i] = (s->px[i] - s->ox[i]) * inv_dt;
            s->vy[i] = (s->py[i] - s->oy[i]) * inv_dt;
            s->vz[i] = (s->pz[i] - s->oz[i]) * inv_dt;
        } else {
            s->vx[i] = 0.0;
            s->vy[i] = 0.0;
            s->vz[i] = 0.0;
        }
    }
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        long v = strtol(argv[1], NULL, 10);
        if (v > 0 && v <= 1000000) scale = (int)v;
    }
    int frames = BASE_FRAMES * scale;
    int total_substeps = frames * SUBSTEPS;

    Mesh *m = (Mesh *)calloc(1, sizeof(Mesh));
    Sim *s = (Sim *)calloc(1, sizeof(Sim));
    build_mesh(m, s);
    s->pos_h = 14695981039346656037ULL;
    s->vel_h = 14695981039346656037ULL;

    int step_idx = 0;
    for (int f = 0; f < frames; f++) {
        for (int sb = 0; sb < SUBSTEPS; sb++) {
            step_substep(m, s, step_idx);
            step_idx++;
        }
        for (int i = 0; i < NUM_V; i++) {
            s->pos_h = fnv64_step(s->pos_h, ri64(s->px[i] * 100000.0));
            s->pos_h = fnv64_step(s->pos_h, ri64(s->py[i] * 100000.0));
            s->pos_h = fnv64_step(s->pos_h, ri64(s->pz[i] * 100000.0));
            s->vel_h = fnv64_step(s->vel_h, ri64(s->vx[i] * 100000.0));
            s->vel_h = fnv64_step(s->vel_h, ri64(s->vy[i] * 100000.0));
            s->vel_h = fnv64_step(s->vel_h, ri64(s->vz[i] * 100000.0));
        }
    }

    double ke = 0.0;
    double sum_y = 0.0;
    for (int i = 0; i < NUM_V; i++) {
        double v2 = s->vx[i] * s->vx[i] + s->vy[i] * s->vy[i] + s->vz[i] * s->vz[i];
        ke += 0.5 * v2;
        sum_y += s->py[i];
    }
    double mean_y = sum_y / (double)NUM_V;

    printf("cloth_pbd_bvh_self_coll scale=%d grid=%dx%d verts=%d tris=%d frames=%d substeps=%d dist_c=%d bend_c=%d bvh_nodes=%d\n",
           scale, GRID_W, GRID_H, NUM_V, NUM_T, frames, total_substeps, m->n_dist, m->n_bend, s->bvh_node_count);
    printf("stats bvh_rebuilds=%lld bvh_refits=%lld bvh_nodes_visited=%lld tri_tests=%lld self_coll_hits=%lld sphere_hits=%lld floor_hits=%lld\n",
           (long long)s->st[0], (long long)s->st[1], (long long)s->st[2], (long long)s->st[3],
           (long long)s->st[4], (long long)s->st[5], (long long)s->st[6]);
    printf("result ke_e4=%lld mean_y_e4=%lld pos_fnv64=%016llx vel_fnv64=%016llx\n",
           (long long)ri64(ke * 10000.0), (long long)ri64(mean_y * 10000.0),
           (unsigned long long)s->pos_h, (unsigned long long)s->vel_h);

    free(m);
    free(s);
    return 0;
}
