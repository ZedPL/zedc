/* 3D Rigid-Body Sequential Impulse / Projected Gauss-Seidel (PGS) Contact Friction Solver
 * with Union-Find Island Decomposition, Warm-Starting, and Circular Coulomb Friction Cone
 * (C99 Reference).
 * Pure deterministic computation, bit-exact IEEE-754 parity with Pure-Zed counterpart.
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define N_BODIES 96
#define MAX_CONTACTS 1024
#define WARM_CAP 2048
#define WARM_MASK (WARM_CAP - 1)
#define SOLVER_ITERS 16
#define BASE_STEPS 240

#define PROPS_STRIDE 7
#define POSE_STRIDE 7
#define VEL_STRIDE 6
#define INVI_STRIDE 6
#define CGEOM_STRIDE 20

static const double DT = 0.008333333333333333;
static const double INV_DT = 120.0;
static const double GRAV = 9.81;
static const double ARENA_HALF = 3.2;
static const double BAUMGARTE = 0.22;
static const double SLOP = 0.004;
static const double REST_THRESH = 0.75;
static const double WARM_SCALE = 0.85;
static const double LIN_DAMP = 0.9985;
static const double ANG_DAMP = 0.996;
static const double AGIT_AMP = 2.4;

typedef struct {
    double x, y, z;
} Vec3;

typedef struct {
    double props[N_BODIES * PROPS_STRIDE];
    double pose[N_BODIES * POSE_STRIDE];
    double vel[N_BODIES * VEL_STRIDE];
    double inv_i[N_BODIES * INVI_STRIDE];
    int c_ids[MAX_CONTACTS * 2];
    double c_geom[MAX_CONTACTS * CGEOM_STRIDE];
    double c_imp[MAX_CONTACTS * 3];
    int warm_key[WARM_CAP];
    double warm_val[WARM_CAP * 3];
    int uf[N_BODIES];
    int uf_sz[N_BODIES];
    int n_contacts;
    int64_t tot_contacts;
    int64_t tot_warm_hits;
    int64_t tot_islands;
    int64_t max_island;
    double tot_jn;
    double tot_jt;
    uint64_t state_hash;
} World;

static inline Vec3 v3(double x, double y, double z) {
    Vec3 r = {x, y, z};
    return r;
}

static inline Vec3 vadd(Vec3 a, Vec3 b) { return v3(a.x + b.x, a.y + b.y, a.z + b.z); }
static inline Vec3 vsub(Vec3 a, Vec3 b) { return v3(a.x - b.x, a.y - b.y, a.z - b.z); }
static inline Vec3 vmul(Vec3 a, double s) { return v3(a.x * s, a.y * s, a.z * s); }
static inline double vdot(Vec3 a, Vec3 b) { return a.x * b.x + a.y * b.y + a.z * b.z; }

static inline Vec3 vcross(Vec3 a, Vec3 b) {
    return v3(a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x);
}

static inline Vec3 vnorm(Vec3 v) {
    double l2 = vdot(v, v);
    if (l2 <= 1.0e-18) return v3(0.0, 1.0, 0.0);
    double inv = 1.0 / sqrt(l2);
    return v3(v.x * inv, v.y * inv, v.z * inv);
}

static inline double fmax2(double a, double b) { return a > b ? a : b; }
static inline double fabs_d(double a) { return a < 0.0 ? -a : a; }
static inline int64_t ri64(double v) { return (int64_t)(v >= 0.0 ? v + 0.5 : v - 0.5); }

static inline int lcg_next(int s) {
    int64_t t = ((int64_t)(s & 2147483647) * 1103515245LL + 12345LL) & 2147483647LL;
    return (int)t;
}

static inline double lcg_unit(int s) { return (double)(s & 65535) / 65536.0; }

static inline double tri_wave(int step) {
    int m = step & 63;
    double u = (double)m / 32.0;
    return u < 1.0 ? (2.0 * u - 1.0) : (3.0 - 2.0 * u);
}

static inline uint64_t fnv64_step(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h ^= (u >> (k * 8)) & 0xFFULL;
        h *= 1099511628211ULL;
    }
    return h;
}

static inline Vec3 sym3_mul(const double *inv_i, int bi, Vec3 v) {
    int o = bi * INVI_STRIDE;
    double i00 = inv_i[o + 0], i01 = inv_i[o + 1], i02 = inv_i[o + 2];
    double i11 = inv_i[o + 3], i12 = inv_i[o + 4], i22 = inv_i[o + 5];
    return v3(i00 * v.x + i01 * v.y + i02 * v.z,
              i01 * v.x + i11 * v.y + i12 * v.z,
              i02 * v.x + i12 * v.y + i22 * v.z);
}

static void init_world(World *w) {
    int seed = 13374219;
    for (int i = 0; i < WARM_CAP; i++) {
        w->warm_key[i] = -1;
        w->warm_val[i * 3 + 0] = 0.0;
        w->warm_val[i * 3 + 1] = 0.0;
        w->warm_val[i * 3 + 2] = 0.0;
    }
    for (int i = 0; i < N_BODIES; i++) {
        int gx = i & 3;
        int gz = (i >> 2) & 3;
        int gy = i >> 4;
        seed = lcg_next(seed);
        double jx = (lcg_unit(seed) - 0.5) * 0.24;
        seed = lcg_next(seed);
        double jz = (lcg_unit(seed) - 0.5) * 0.24;
        seed = lcg_next(seed);
        double rad = 0.34 + lcg_unit(seed) * 0.14;
        seed = lcg_next(seed);
        double mass = 1.0 + lcg_unit(seed) * 2.5;
        double inv_m = 1.0 / mass;
        double r2 = rad * rad;
        double inv_ix = 1.0 / (0.38 * mass * r2);
        double inv_iy = 1.0 / (0.44 * mass * r2);
        double inv_iz = 1.0 / (0.50 * mass * r2);
        seed = lcg_next(seed);
        double mu = 0.35 + lcg_unit(seed) * 0.25;
        seed = lcg_next(seed);
        double rest = 0.15 + lcg_unit(seed) * 0.20;
        int op = i * PROPS_STRIDE;
        w->props[op + 0] = rad;
        w->props[op + 1] = inv_m;
        w->props[op + 2] = inv_ix;
        w->props[op + 3] = inv_iy;
        w->props[op + 4] = inv_iz;
        w->props[op + 5] = mu;
        w->props[op + 6] = rest;

        double px = -1.65 + (double)gx * 1.10 + jx;
        double py = 0.55 + (double)gy * 0.92;
        double pz = -1.65 + (double)gz * 1.10 + jz;
        int oq = i * POSE_STRIDE;
        w->pose[oq + 0] = px;
        w->pose[oq + 1] = py;
        w->pose[oq + 2] = pz;
        w->pose[oq + 3] = 1.0;
        w->pose[oq + 4] = 0.0;
        w->pose[oq + 5] = 0.0;
        w->pose[oq + 6] = 0.0;

        seed = lcg_next(seed);
        double vx = (lcg_unit(seed) - 0.5) * 2.2;
        seed = lcg_next(seed);
        double vz = (lcg_unit(seed) - 0.5) * 2.2;
        seed = lcg_next(seed);
        double wy = (lcg_unit(seed) - 0.5) * 3.0;
        int ov = i * VEL_STRIDE;
        w->vel[ov + 0] = vx;
        w->vel[ov + 1] = -0.5;
        w->vel[ov + 2] = vz;
        w->vel[ov + 3] = 0.4 * vx;
        w->vel[ov + 4] = wy;
        w->vel[ov + 5] = -0.4 * vz;
    }
    w->state_hash = 14695981039346656037ULL;
}

static void update_inertia_and_forces(World *w, int step) {
    double agit_x = AGIT_AMP * tri_wave(step);
    double agit_z = AGIT_AMP * tri_wave(step + 16);
    for (int i = 0; i < N_BODIES; i++) {
        int oq = i * POSE_STRIDE;
        int op = i * PROPS_STRIDE;
        int ov = i * VEL_STRIDE;
        int oi = i * INVI_STRIDE;
        double qw = w->pose[oq + 3], qx = w->pose[oq + 4];
        double qy = w->pose[oq + 5], qz = w->pose[oq + 6];
        double r00 = 1.0 - 2.0 * (qy * qy + qz * qz);
        double r01 = 2.0 * (qx * qy - qw * qz);
        double r02 = 2.0 * (qx * qz + qw * qy);
        double r10 = 2.0 * (qx * qy + qw * qz);
        double r11 = 1.0 - 2.0 * (qx * qx + qz * qz);
        double r12 = 2.0 * (qy * qz - qw * qx);
        double r20 = 2.0 * (qx * qz - qw * qy);
        double r21 = 2.0 * (qy * qz + qw * qx);
        double r22 = 1.0 - 2.0 * (qx * qx + qy * qy);
        double ix = w->props[op + 2], iy = w->props[op + 3], iz = w->props[op + 4];
        w->inv_i[oi + 0] = r00 * r00 * ix + r01 * r01 * iy + r02 * r02 * iz;
        w->inv_i[oi + 1] = r00 * r10 * ix + r01 * r11 * iy + r02 * r12 * iz;
        w->inv_i[oi + 2] = r00 * r20 * ix + r01 * r21 * iy + r02 * r22 * iz;
        w->inv_i[oi + 3] = r10 * r10 * ix + r11 * r11 * iy + r12 * r12 * iz;
        w->inv_i[oi + 4] = r10 * r20 * ix + r11 * r21 * iy + r12 * r22 * iz;
        w->inv_i[oi + 5] = r20 * r20 * ix + r21 * r21 * iy + r22 * r22 * iz;

        double inv_m = w->props[op + 1];
        double ax = (i & 1) == 0 ? agit_x : -agit_x * 0.5;
        double az = (i & 2) == 0 ? agit_z : -agit_z * 0.5;
        w->vel[ov + 0] = (w->vel[ov + 0] + ax * inv_m * DT) * LIN_DAMP;
        w->vel[ov + 1] = (w->vel[ov + 1] - GRAV * DT) * LIN_DAMP;
        w->vel[ov + 2] = (w->vel[ov + 2] + az * inv_m * DT) * LIN_DAMP;
        w->vel[ov + 3] = w->vel[ov + 3] * ANG_DAMP;
        w->vel[ov + 4] = w->vel[ov + 4] * ANG_DAMP;
        w->vel[ov + 5] = w->vel[ov + 5] * ANG_DAMP;
    }
}

static int warm_find(const World *w, int key) {
    int slot = ((key * 2654435761U) >> 21) & WARM_MASK;
    for (int p = 0; p < 16; p++) {
        int idx = (slot + p) & WARM_MASK;
        int k = w->warm_key[idx];
        if (k == key) return idx;
        if (k < 0) return -1;
    }
    return -1;
}

static void warm_store(World *w, int key, double jn, double jt1, double jt2) {
    int slot = ((key * 2654435761U) >> 21) & WARM_MASK;
    for (int p = 0; p < 16; p++) {
        int idx = (slot + p) & WARM_MASK;
        int k = w->warm_key[idx];
        if (k < 0 || k == key) {
            w->warm_key[idx] = key;
            w->warm_val[idx * 3 + 0] = jn;
            w->warm_val[idx * 3 + 1] = jt1;
            w->warm_val[idx * 3 + 2] = jt2;
            return;
        }
    }
}

static void apply_impulse_pair(World *w, int a, int b, Vec3 ra, Vec3 rb, Vec3 imp) {
    double inv_ma = w->props[a * PROPS_STRIDE + 1];
    int ova = a * VEL_STRIDE;
    w->vel[ova + 0] -= imp.x * inv_ma;
    w->vel[ova + 1] -= imp.y * inv_ma;
    w->vel[ova + 2] -= imp.z * inv_ma;
    Vec3 d_wa = sym3_mul(w->inv_i, a, vcross(ra, imp));
    w->vel[ova + 3] -= d_wa.x;
    w->vel[ova + 4] -= d_wa.y;
    w->vel[ova + 5] -= d_wa.z;
    if (b < N_BODIES) {
        double inv_mb = w->props[b * PROPS_STRIDE + 1];
        int ovb = b * VEL_STRIDE;
        w->vel[ovb + 0] += imp.x * inv_mb;
        w->vel[ovb + 1] += imp.y * inv_mb;
        w->vel[ovb + 2] += imp.z * inv_mb;
        Vec3 d_wb = sym3_mul(w->inv_i, b, vcross(rb, imp));
        w->vel[ovb + 3] += d_wb.x;
        w->vel[ovb + 4] += d_wb.y;
        w->vel[ovb + 5] += d_wb.z;
    }
}

static void add_contact(World *w, int a, int b, Vec3 n, Vec3 ra, Vec3 rb, double pen) {
    if (w->n_contacts >= MAX_CONTACTS) return;
    int cid = w->n_contacts;
    w->n_contacts = cid + 1;
    w->c_ids[cid * 2 + 0] = a;
    w->c_ids[cid * 2 + 1] = b;

    Vec3 ref = fabs_d(n.x) < 0.57735 ? v3(1.0, 0.0, 0.0) : v3(0.0, 1.0, 0.0);
    Vec3 t1 = vnorm(vcross(n, ref));
    Vec3 t2 = vcross(n, t1);

    double inv_ma = w->props[a * PROPS_STRIDE + 1];
    double inv_mb = b < N_BODIES ? w->props[b * PROPS_STRIDE + 1] : 0.0;
    double base_m = inv_ma + inv_mb;

    Vec3 ran = vcross(ra, n);
    double kn = base_m + vdot(sym3_mul(w->inv_i, a, ran), ran);
    Vec3 rat1 = vcross(ra, t1);
    double kt1 = base_m + vdot(sym3_mul(w->inv_i, a, rat1), rat1);
    Vec3 rat2 = vcross(ra, t2);
    double kt2 = base_m + vdot(sym3_mul(w->inv_i, a, rat2), rat2);
    if (b < N_BODIES) {
        Vec3 rbn = vcross(rb, n);
        kn += vdot(sym3_mul(w->inv_i, b, rbn), rbn);
        Vec3 rbt1 = vcross(rb, t1);
        kt1 += vdot(sym3_mul(w->inv_i, b, rbt1), rbt1);
        Vec3 rbt2 = vcross(rb, t2);
        kt2 += vdot(sym3_mul(w->inv_i, b, rbt2), rbt2);
    }

    int ova = a * VEL_STRIDE;
    Vec3 va = v3(w->vel[ova + 0], w->vel[ova + 1], w->vel[ova + 2]);
    Vec3 wa = v3(w->vel[ova + 3], w->vel[ova + 4], w->vel[ova + 5]);
    Vec3 vpa = vadd(va, vcross(wa, ra));
    Vec3 vpb = v3(0.0, 0.0, 0.0);
    if (b < N_BODIES) {
        int ovb = b * VEL_STRIDE;
        Vec3 vb = v3(w->vel[ovb + 0], w->vel[ovb + 1], w->vel[ovb + 2]);
        Vec3 wb = v3(w->vel[ovb + 3], w->vel[ovb + 4], w->vel[ovb + 5]);
        vpb = vadd(vb, vcross(wb, rb));
    }
    double vn = vdot(vsub(vpb, vpa), n);
    double rest = b < N_BODIES
        ? fmax2(w->props[a * PROPS_STRIDE + 6], w->props[b * PROPS_STRIDE + 6])
        : w->props[a * PROPS_STRIDE + 6];
    double mu = b < N_BODIES
        ? sqrt(w->props[a * PROPS_STRIDE + 5] * w->props[b * PROPS_STRIDE + 5])
        : w->props[a * PROPS_STRIDE + 5];
    double bias = BAUMGARTE * INV_DT * fmax2(0.0, pen - SLOP);
    if (vn < -REST_THRESH) bias += -rest * vn;

    int og = cid * CGEOM_STRIDE;
    w->c_geom[og + 0] = n.x;   w->c_geom[og + 1] = n.y;   w->c_geom[og + 2] = n.z;
    w->c_geom[og + 3] = t1.x;  w->c_geom[og + 4] = t1.y;  w->c_geom[og + 5] = t1.z;
    w->c_geom[og + 6] = t2.x;  w->c_geom[og + 7] = t2.y;  w->c_geom[og + 8] = t2.z;
    w->c_geom[og + 9] = ra.x;  w->c_geom[og + 10] = ra.y; w->c_geom[og + 11] = ra.z;
    w->c_geom[og + 12] = rb.x; w->c_geom[og + 13] = rb.y; w->c_geom[og + 14] = rb.z;
    w->c_geom[og + 15] = kn > 1.0e-12 ? 1.0 / kn : 0.0;
    w->c_geom[og + 16] = kt1 > 1.0e-12 ? 1.0 / kt1 : 0.0;
    w->c_geom[og + 17] = kt2 > 1.0e-12 ? 1.0 / kt2 : 0.0;
    w->c_geom[og + 18] = bias;
    w->c_geom[og + 19] = mu;

    int key = (a << 10) | b;
    int ws = warm_find(w, key);
    double jn = 0.0, jt1 = 0.0, jt2 = 0.0;
    if (ws >= 0) {
        w->tot_warm_hits += 1;
        jn = w->warm_val[ws * 3 + 0] * WARM_SCALE;
        jt1 = w->warm_val[ws * 3 + 1] * WARM_SCALE;
        jt2 = w->warm_val[ws * 3 + 2] * WARM_SCALE;
        Vec3 wimp = vadd(vmul(n, jn), vadd(vmul(t1, jt1), vmul(t2, jt2)));
        apply_impulse_pair(w, a, b, ra, rb, wimp);
    }
    w->c_imp[cid * 3 + 0] = jn;
    w->c_imp[cid * 3 + 1] = jt1;
    w->c_imp[cid * 3 + 2] = jt2;
}

static void detect_contacts(World *w) {
    w->n_contacts = 0;
    for (int i = 0; i < N_BODIES; i++) {
        int oq = i * POSE_STRIDE;
        double px = w->pose[oq + 0], py = w->pose[oq + 1], pz = w->pose[oq + 2];
        double rad = w->props[i * PROPS_STRIDE + 0];
        if (py < rad) {
            double pen = rad - py;
            add_contact(w, i, N_BODIES + 0, v3(0.0, -1.0, 0.0),
                        v3(0.0, -(rad - 0.5 * pen), 0.0), v3(0.0, 0.0, 0.0), pen);
        }
        if (px - rad < -ARENA_HALF) {
            double pen = rad - (px + ARENA_HALF);
            add_contact(w, i, N_BODIES + 1, v3(-1.0, 0.0, 0.0),
                        v3(-(rad - 0.5 * pen), 0.0, 0.0), v3(0.0, 0.0, 0.0), pen);
        }
        if (px + rad > ARENA_HALF) {
            double pen = rad - (ARENA_HALF - px);
            add_contact(w, i, N_BODIES + 2, v3(1.0, 0.0, 0.0),
                        v3(rad - 0.5 * pen, 0.0, 0.0), v3(0.0, 0.0, 0.0), pen);
        }
        if (pz - rad < -ARENA_HALF) {
            double pen = rad - (pz + ARENA_HALF);
            add_contact(w, i, N_BODIES + 3, v3(0.0, 0.0, -1.0),
                        v3(0.0, 0.0, -(rad - 0.5 * pen)), v3(0.0, 0.0, 0.0), pen);
        }
        if (pz + rad > ARENA_HALF) {
            double pen = rad - (ARENA_HALF - pz);
            add_contact(w, i, N_BODIES + 4, v3(0.0, 0.0, 1.0),
                        v3(0.0, 0.0, rad - 0.5 * pen), v3(0.0, 0.0, 0.0), pen);
        }
    }
    for (int i = 0; i < N_BODIES; i++) {
        int oqi = i * POSE_STRIDE;
        double xi = w->pose[oqi + 0], yi = w->pose[oqi + 1], zi = w->pose[oqi + 2];
        double ri = w->props[i * PROPS_STRIDE + 0];
        for (int j = i + 1; j < N_BODIES; j++) {
            int oqj = j * POSE_STRIDE;
            double dx = w->pose[oqj + 0] - xi;
            double dy = w->pose[oqj + 1] - yi;
            double dz = w->pose[oqj + 2] - zi;
            double rsum = ri + w->props[j * PROPS_STRIDE + 0];
            double d2 = dx * dx + dy * dy + dz * dz;
            if (d2 < rsum * rsum) {
                double dist = sqrt(d2);
                Vec3 n = dist > 1.0e-9 ? v3(dx / dist, dy / dist, dz / dist) : v3(0.0, 1.0, 0.0);
                double pen = rsum - dist;
                Vec3 ra = vmul(n, ri - 0.5 * pen);
                Vec3 rb = vmul(n, -(w->props[j * PROPS_STRIDE + 0] - 0.5 * pen));
                add_contact(w, i, j, n, ra, rb, pen);
            }
        }
    }
    w->tot_contacts += (int64_t)w->n_contacts;
}

static int uf_find(int *uf, int x) {
    int r = x;
    while (uf[r] != r) {
        uf[r] = uf[uf[r]];
        r = uf[r];
    }
    return r;
}

static void count_islands(World *w) {
    for (int i = 0; i < N_BODIES; i++) {
        w->uf[i] = i;
        w->uf_sz[i] = 1;
    }
    for (int c = 0; c < w->n_contacts; c++) {
        int a = w->c_ids[c * 2 + 0];
        int b = w->c_ids[c * 2 + 1];
        if (b < N_BODIES) {
            int ra = uf_find(w->uf, a);
            int rb = uf_find(w->uf, b);
            if (ra != rb) {
                if (w->uf_sz[ra] < w->uf_sz[rb]) {
                    w->uf[ra] = rb;
                    w->uf_sz[rb] += w->uf_sz[ra];
                } else {
                    w->uf[rb] = ra;
                    w->uf_sz[ra] += w->uf_sz[rb];
                }
            }
        }
    }
    int n_isl = 0;
    int max_sz = 0;
    for (int i = 0; i < N_BODIES; i++) {
        if (w->uf[i] == i && w->uf_sz[i] > 1) {
            n_isl += 1;
            if (w->uf_sz[i] > max_sz) max_sz = w->uf_sz[i];
        }
    }
    w->tot_islands += (int64_t)n_isl;
    if ((int64_t)max_sz > w->max_island) w->max_island = (int64_t)max_sz;
}

static void solve_pgs(World *w) {
    int nc = w->n_contacts;
    for (int iter = 0; iter < SOLVER_ITERS; iter++) {
        for (int c = 0; c < nc; c++) {
            int a = w->c_ids[c * 2 + 0];
            int b = w->c_ids[c * 2 + 1];
            int og = c * CGEOM_STRIDE;
            Vec3 n = v3(w->c_geom[og + 0], w->c_geom[og + 1], w->c_geom[og + 2]);
            Vec3 t1 = v3(w->c_geom[og + 3], w->c_geom[og + 4], w->c_geom[og + 5]);
            Vec3 t2 = v3(w->c_geom[og + 6], w->c_geom[og + 7], w->c_geom[og + 8]);
            Vec3 ra = v3(w->c_geom[og + 9], w->c_geom[og + 10], w->c_geom[og + 11]);
            Vec3 rb = v3(w->c_geom[og + 12], w->c_geom[og + 13], w->c_geom[og + 14]);
            double kn_inv = w->c_geom[og + 15];
            double kt1_inv = w->c_geom[og + 16];
            double kt2_inv = w->c_geom[og + 17];
            double bias = w->c_geom[og + 18];
            double mu = w->c_geom[og + 19];

            int ova = a * VEL_STRIDE;
            Vec3 vpa = vadd(v3(w->vel[ova + 0], w->vel[ova + 1], w->vel[ova + 2]),
                            vcross(v3(w->vel[ova + 3], w->vel[ova + 4], w->vel[ova + 5]), ra));
            Vec3 vpb = v3(0.0, 0.0, 0.0);
            if (b < N_BODIES) {
                int ovb = b * VEL_STRIDE;
                vpb = vadd(v3(w->vel[ovb + 0], w->vel[ovb + 1], w->vel[ovb + 2]),
                           vcross(v3(w->vel[ovb + 3], w->vel[ovb + 4], w->vel[ovb + 5]), rb));
            }
            Vec3 vrel = vsub(vpb, vpa);
            double vn = vdot(vrel, n);
            double old_jn = w->c_imp[c * 3 + 0];
            double new_jn = fmax2(0.0, old_jn + (-vn + bias) * kn_inv);
            double djn = new_jn - old_jn;
            w->c_imp[c * 3 + 0] = new_jn;
            if (djn != 0.0) {
                apply_impulse_pair(w, a, b, ra, rb, vmul(n, djn));
            }

            vpa = vadd(v3(w->vel[ova + 0], w->vel[ova + 1], w->vel[ova + 2]),
                       vcross(v3(w->vel[ova + 3], w->vel[ova + 4], w->vel[ova + 5]), ra));
            if (b < N_BODIES) {
                int ovb = b * VEL_STRIDE;
                vpb = vadd(v3(w->vel[ovb + 0], w->vel[ovb + 1], w->vel[ovb + 2]),
                           vcross(v3(w->vel[ovb + 3], w->vel[ovb + 4], w->vel[ovb + 5]), rb));
            } else {
                vpb = v3(0.0, 0.0, 0.0);
            }
            vrel = vsub(vpb, vpa);
            double old_jt1 = w->c_imp[c * 3 + 1];
            double old_jt2 = w->c_imp[c * 3 + 2];
            double nt1 = old_jt1 - vdot(vrel, t1) * kt1_inv;
            double nt2 = old_jt2 - vdot(vrel, t2) * kt2_inv;
            double max_f = mu * new_jn;
            double mag2 = nt1 * nt1 + nt2 * nt2;
            if (mag2 > max_f * max_f) {
                double sc = max_f / sqrt(mag2);
                nt1 *= sc;
                nt2 *= sc;
            }
            double djt1 = nt1 - old_jt1;
            double djt2 = nt2 - old_jt2;
            w->c_imp[c * 3 + 1] = nt1;
            w->c_imp[c * 3 + 2] = nt2;
            if (djt1 != 0.0 || djt2 != 0.0) {
                apply_impulse_pair(w, a, b, ra, rb, vadd(vmul(t1, djt1), vmul(t2, djt2)));
            }
        }
    }
    for (int i = 0; i < WARM_CAP; i++) w->warm_key[i] = -1;
    for (int c = 0; c < nc; c++) {
        int a = w->c_ids[c * 2 + 0];
        int b = w->c_ids[c * 2 + 1];
        double jn = w->c_imp[c * 3 + 0];
        double jt1 = w->c_imp[c * 3 + 1];
        double jt2 = w->c_imp[c * 3 + 2];
        w->tot_jn += jn;
        w->tot_jt += sqrt(jt1 * jt1 + jt2 * jt2);
        warm_store(w, (a << 10) | b, jn, jt1, jt2);
    }
}

static void integrate_and_hash(World *w) {
    for (int i = 0; i < N_BODIES; i++) {
        int oq = i * POSE_STRIDE;
        int ov = i * VEL_STRIDE;
        w->pose[oq + 0] += w->vel[ov + 0] * DT;
        w->pose[oq + 1] += w->vel[ov + 1] * DT;
        w->pose[oq + 2] += w->vel[ov + 2] * DT;

        double qw = w->pose[oq + 3], qx = w->pose[oq + 4];
        double qy = w->pose[oq + 5], qz = w->pose[oq + 6];
        double wx = w->vel[ov + 3], wy = w->vel[ov + 4], wz = w->vel[ov + 5];
        double hdt = 0.5 * DT;
        double nw = qw + hdt * (-wx * qx - wy * qy - wz * qz);
        double nx = qx + hdt * (wx * qw + wy * qz - wz * qy);
        double ny = qy + hdt * (-wx * qz + wy * qw + wz * qx);
        double nz = qz + hdt * (wx * qy - wy * qx + wz * qw);
        double qinv = 1.0 / sqrt(nw * nw + nx * nx + ny * ny + nz * nz);
        w->pose[oq + 3] = nw * qinv;
        w->pose[oq + 4] = nx * qinv;
        w->pose[oq + 5] = ny * qinv;
        w->pose[oq + 6] = nz * qinv;
    }
    for (int i = 0; i < N_BODIES; i++) {
        int oq = i * POSE_STRIDE;
        int ov = i * VEL_STRIDE;
        w->state_hash = fnv64_step(w->state_hash, ri64(w->pose[oq + 0] * 10000.0));
        w->state_hash = fnv64_step(w->state_hash, ri64(w->pose[oq + 1] * 10000.0));
        w->state_hash = fnv64_step(w->state_hash, ri64(w->pose[oq + 2] * 10000.0));
        w->state_hash = fnv64_step(w->state_hash, ri64(w->vel[ov + 3] * 1000.0));
        w->state_hash = fnv64_step(w->state_hash, ri64(w->vel[ov + 4] * 1000.0));
        w->state_hash = fnv64_step(w->state_hash, ri64(w->vel[ov + 5] * 1000.0));
    }
}

static double kinetic_energy(const World *w) {
    double ke = 0.0;
    for (int i = 0; i < N_BODIES; i++) {
        int ov = i * VEL_STRIDE;
        double m = 1.0 / w->props[i * PROPS_STRIDE + 1];
        double vx = w->vel[ov + 0], vy = w->vel[ov + 1], vz = w->vel[ov + 2];
        double wx = w->vel[ov + 3], wy = w->vel[ov + 4], wz = w->vel[ov + 5];
        ke += 0.5 * m * (vx * vx + vy * vy + vz * vz);
        ke += 0.5 * (wx * wx + wy * wy + wz * wz);
    }
    return ke;
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        long v = strtol(argv[1], NULL, 10);
        if (v > 0 && v <= 1000000) scale = (int)v;
    }
    int steps = BASE_STEPS * scale;
    World *w = (World *)calloc(1, sizeof(World));
    init_world(w);
    for (int s = 0; s < steps; s++) {
        update_inertia_and_forces(w, s);
        detect_contacts(w);
        count_islands(w);
        solve_pgs(w);
        integrate_and_hash(w);
    }
    double ke = kinetic_energy(w);
    printf("physics_rigid_pgs_contacts scale=%d bodies=%d steps=%d iters=%d\n",
           scale, N_BODIES, steps, SOLVER_ITERS);
    printf("stats contacts=%lld warm_hits=%lld islands=%lld max_island=%lld\n",
           (long long)w->tot_contacts, (long long)w->tot_warm_hits,
           (long long)w->tot_islands, (long long)w->max_island);
    printf("result jn_e3=%lld jt_e3=%lld ke_e3=%lld fnv64=%016llx\n",
           (long long)ri64(w->tot_jn * 1000.0), (long long)ri64(w->tot_jt * 1000.0),
           (long long)ri64(ke * 1000.0), (unsigned long long)w->state_hash);
    free(w);
    return 0;
}
