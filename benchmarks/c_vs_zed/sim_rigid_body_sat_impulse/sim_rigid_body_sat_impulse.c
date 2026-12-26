/*
 * Deterministic 2D Convex-Polygon Rigid-Body Physics Benchmark:
 * Separating Axis Theorem (SAT) Collision Detection + Sequential Impulse
 * Contact Solver (Strict C99).
 *
 * Deterministic workload (fixed LCG seed, zero external inputs):
 *   - N_BODIES = 128 convex polygons (4-, 5-, 6-, and 8-gons) in a bounded
 *     2D arena [-5.0, 5.0] x [0.0, 15.0] under gravity.
 *   - N_STEPS = 40 steps x SUBSTEPS = 12 substeps per step (DT = 0.0025).
 *   - Per substep:
 *       1. Semi-implicit Euler force & damping velocity integration.
 *       2. World-space vertex transform (deterministic polynomial sin/cos)
 *          and per-body AABB update.
 *       3. Arena boundary contacts + all-pairs AABB broadphase + 2D convex
 *          polygon SAT narrowphase (edge normal projections, minimum
 *          penetration axis, deepest support-pair contact point).
 *       4. Sequential impulse contact solver (SOLVER_ITERS = 12) with
 *          accumulated normal impulse clamping, Baumgarte stabilization,
 *          restitution bias, and Coulomb friction cone clamping.
 *       5. Position & orientation integration.
 *   - Strict IEEE-754 non-contracting f64 arithmetic (-ffp-contract=off).
 *   - Exact IEEE-754 bit-cast uint64 FNV-1a checksum and bit-cast kinetic
 *     energy.
 *
 * Bit-exact parity with Pure Zed (`sim_rigid_body_sat_impulse.zed`).
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    N_BODIES = 128,
    N_STEPS = 40,
    SUBSTEPS = 12,
    SOLVER_ITERS = 12,
    MAX_VERTS = 8,
    VERT_BUF_LEN = N_BODIES * MAX_VERTS,
    MAX_CONTACTS = 2048
};

static const double PI = 3.14159265358979323846;
static const double TWO_PI = 6.28318530717958647692;
static const double HALF_PI = 1.57079632679489661923;
static const double DT = 0.0025;
static const double INV_DT = 400.0;
static const double GRAV = -9.81;
static const double LIN_DAMP = 0.999;
static const double ANG_DAMP = 0.998;
static const double BAUMGARTE = 0.2;
static const double SLOP = 0.005;
static const double RESTITUTION = 0.25;
static const double REST_THRESH = 0.5;
static const double MU = 0.35;
static const double ARENA_X = 5.0;
static const double ARENA_Y = 15.0;

static const int64_t INIT_SEED = 75128LL;
static const int64_t LCG_MASK = 2147483647LL;
static const int64_t LCG_MUL = 1103515245LL;
static const int64_t LCG_INC = 12345LL;
static const uint64_t FNV64_OFFSET = 0xcbf29ce484222325ULL;
static const uint64_t FNV64_PRIME = 0x00000100000001b3ULL;

typedef struct {
    int v_cnt[N_BODIES];
    double inv_m[N_BODIES];
    double inv_i[N_BODIES];
    double mass[N_BODIES];
    double inertia[N_BODIES];
    double lv_x[VERT_BUF_LEN];
    double lv_y[VERT_BUF_LEN];
    double wv_x[VERT_BUF_LEN];
    double wv_y[VERT_BUF_LEN];
    double px[N_BODIES];
    double py[N_BODIES];
    double ang[N_BODIES];
    double vx[N_BODIES];
    double vy[N_BODIES];
    double omega[N_BODIES];
    double min_x[N_BODIES];
    double max_x[N_BODIES];
    double min_y[N_BODIES];
    double max_y[N_BODIES];
    int ca[MAX_CONTACTS];
    int cb[MAX_CONTACTS];
    double cnx[MAX_CONTACTS];
    double cny[MAX_CONTACTS];
    double cpx[MAX_CONTACTS];
    double cpy[MAX_CONTACTS];
    double cdepth[MAX_CONTACTS];
    double cjn[MAX_CONTACTS];
    double cjt[MAX_CONTACTS];
    double cra_x[MAX_CONTACTS];
    double cra_y[MAX_CONTACTS];
    double crb_x[MAX_CONTACTS];
    double crb_y[MAX_CONTACTS];
    double ckn[MAX_CONTACTS];
    double ckt[MAX_CONTACTS];
    double cbias[MAX_CONTACTS];
    int nc;
    int64_t broad_pairs;
    int64_t total_contacts;
} Sim;

typedef struct {
    int hit;
    double depth;
    double nx;
    double ny;
    double cpx;
    double cpy;
} SatHit;

static int64_t lcg_next(int64_t s) {
    return ((s & LCG_MASK) * LCG_MUL + LCG_INC) & LCG_MASK;
}

static double lcg_unit(int64_t s) {
    return (double)((s >> 8) & 65535LL) / 65536.0;
}

static double clamp_d(double v, double lo, double hi) {
    if (v < lo) {
        return lo;
    }
    if (v > hi) {
        return hi;
    }
    return v;
}

static double reduce_angle(double x) {
    double q = x / TWO_PI;
    int64_t k = (int64_t)(q >= 0.0 ? q + 0.5 : q - 0.5);
    double r = x - (double)k * TWO_PI;
    if (r > PI) {
        r = r - TWO_PI;
    }
    if (r < -PI) {
        r = r + TWO_PI;
    }
    return r;
}

static double sin_d(double x) {
    double r = reduce_angle(x);
    if (r > HALF_PI) {
        r = PI - r;
    } else if (r < -HALF_PI) {
        r = -PI - r;
    }
    double r2 = r * r;
    double p = 1.0 / 39916800.0;
    p = -1.0 / 362880.0 + r2 * p;
    p = 1.0 / 5040.0 + r2 * p;
    p = -1.0 / 120.0 + r2 * p;
    p = 1.0 / 6.0 + r2 * p;
    return r * (1.0 - r2 * p);
}

static double cos_d(double x) {
    return sin_d(x + HALF_PI);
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

static uint64_t fnv64_f64_slice(uint64_t h, const double *arr, int n) {
    for (int i = 0; i < n; i++) {
        h = fnv64_mix_u64(h, f64_to_u64_bits(arr[i]));
    }
    return h;
}

static void init_sim(Sim *sim) {
    memset(sim, 0, sizeof(*sim));
    int64_t s = INIT_SEED;
    for (int i = 0; i < N_BODIES; i++) {
        int kind = i % 4;
        int nv = (kind == 0) ? 4 : (kind == 1) ? 5 : (kind == 2) ? 6 : 8;
        sim->v_cnt[i] = nv;

        s = lcg_next(s);
        double rad = 0.48 + 0.14 * lcg_unit(s);
        s = lcg_next(s);
        double rx = rad * (0.88 + 0.24 * lcg_unit(s));
        s = lcg_next(s);
        double ry = rad * (0.88 + 0.24 * lcg_unit(s));
        s = lcg_next(s);
        double ph = 0.25 * lcg_unit(s);

        int base = i * MAX_VERTS;
        for (int k = 0; k < nv; k++) {
            double th = (TWO_PI * (double)k) / (double)nv + ph;
            sim->lv_x[base + k] = rx * cos_d(th);
            sim->lv_y[base + k] = ry * sin_d(th);
        }

        double area2 = 0.0;
        double iner_num = 0.0;
        for (int k = 0; k < nv; k++) {
            int kn = (k + 1 == nv) ? 0 : (k + 1);
            double x0 = sim->lv_x[base + k];
            double y0 = sim->lv_y[base + k];
            double x1 = sim->lv_x[base + kn];
            double y1 = sim->lv_y[base + kn];
            double cr = x0 * y1 - x1 * y0;
            area2 = area2 + cr;
            iner_num = iner_num + cr * (x0 * x0 + x0 * x1 + x1 * x1 + y0 * y0 + y0 * y1 + y1 * y1);
        }
        double m = 0.5 * area2;
        double iner = iner_num / 12.0;
        sim->mass[i] = m;
        sim->inertia[i] = iner;
        sim->inv_m[i] = 1.0 / m;
        sim->inv_i[i] = 1.0 / iner;

        int col = i % 8;
        int row = i / 8;
        s = lcg_next(s);
        double jx = (lcg_unit(s) - 0.5) * 0.35;
        s = lcg_next(s);
        double jy = (lcg_unit(s) - 0.5) * 0.25;
        s = lcg_next(s);
        double ang = (lcg_unit(s) - 0.5) * TWO_PI;
        s = lcg_next(s);
        double vx = (lcg_unit(s) - 0.5) * 2.4;
        s = lcg_next(s);
        double vy = (lcg_unit(s) - 0.5) * 1.2 - 0.8;
        s = lcg_next(s);
        double om = (lcg_unit(s) - 0.5) * 2.0;

        sim->px[i] = -3.9 + (double)col * 1.12 + ((row % 2) == 1 ? 0.22 : -0.22) + jx;
        sim->py[i] = 0.75 + (double)row * 0.88 + jy;
        sim->ang[i] = ang;
        sim->vx[i] = vx;
        sim->vy[i] = vy;
        sim->omega[i] = om;
    }
}

static void update_world_verts(Sim *sim) {
    for (int i = 0; i < N_BODIES; i++) {
        double c = cos_d(sim->ang[i]);
        double s = sin_d(sim->ang[i]);
        double pxi = sim->px[i];
        double pyi = sim->py[i];
        int nv = sim->v_cnt[i];
        int base = i * MAX_VERTS;
        double mnx = 1.0e30;
        double mxx = -1.0e30;
        double mny = 1.0e30;
        double mxy = -1.0e30;
        for (int k = 0; k < nv; k++) {
            double lx = sim->lv_x[base + k];
            double ly = sim->lv_y[base + k];
            double wx = pxi + c * lx - s * ly;
            double wy = pyi + s * lx + c * ly;
            sim->wv_x[base + k] = wx;
            sim->wv_y[base + k] = wy;
            if (wx < mnx) mnx = wx;
            if (wx > mxx) mxx = wx;
            if (wy < mny) mny = wy;
            if (wy > mxy) mxy = wy;
        }
        sim->min_x[i] = mnx;
        sim->max_x[i] = mxx;
        sim->min_y[i] = mny;
        sim->max_y[i] = mxy;
    }
}

static void push_contact(
    Sim *sim,
    int a,
    int b,
    double nx,
    double ny,
    double cpx,
    double cpy,
    double depth
) {
    if (sim->nc >= MAX_CONTACTS) {
        return;
    }
    int k = sim->nc;
    sim->ca[k] = a;
    sim->cb[k] = b;
    sim->cnx[k] = nx;
    sim->cny[k] = ny;
    sim->cpx[k] = cpx;
    sim->cpy[k] = cpy;
    sim->cdepth[k] = depth;
    sim->cjn[k] = 0.0;
    sim->cjt[k] = 0.0;
    sim->nc = k + 1;
}

static void add_wall_contacts(Sim *sim) {
    for (int i = 0; i < N_BODIES; i++) {
        int nv = sim->v_cnt[i];
        int base = i * MAX_VERTS;
        if (sim->min_y[i] < 0.0) {
            int best = 0;
            double best_y = sim->wv_y[base];
            for (int k = 1; k < nv; k++) {
                if (sim->wv_y[base + k] < best_y) {
                    best_y = sim->wv_y[base + k];
                    best = k;
                }
            }
            push_contact(sim, i, -1, 0.0, -1.0, sim->wv_x[base + best], best_y, 0.0 - best_y);
        }
        if (sim->max_y[i] > ARENA_Y) {
            int best = 0;
            double best_y = sim->wv_y[base];
            for (int k = 1; k < nv; k++) {
                if (sim->wv_y[base + k] > best_y) {
                    best_y = sim->wv_y[base + k];
                    best = k;
                }
            }
            push_contact(sim, i, -1, 0.0, 1.0, sim->wv_x[base + best], best_y, best_y - ARENA_Y);
        }
        if (sim->min_x[i] < -ARENA_X) {
            int best = 0;
            double best_x = sim->wv_x[base];
            for (int k = 1; k < nv; k++) {
                if (sim->wv_x[base + k] < best_x) {
                    best_x = sim->wv_x[base + k];
                    best = k;
                }
            }
            push_contact(sim, i, -1, -1.0, 0.0, best_x, sim->wv_y[base + best], -ARENA_X - best_x);
        }
        if (sim->max_x[i] > ARENA_X) {
            int best = 0;
            double best_x = sim->wv_x[base];
            for (int k = 1; k < nv; k++) {
                if (sim->wv_x[base + k] > best_x) {
                    best_x = sim->wv_x[base + k];
                    best = k;
                }
            }
            push_contact(sim, i, -1, 1.0, 0.0, best_x, sim->wv_y[base + best], best_x - ARENA_X);
        }
    }
}

static int sat_test_axes(
    const Sim *sim,
    int ref_id,
    int a,
    int b,
    double *best_depth,
    double *best_nx,
    double *best_ny
) {
    int n_ref = sim->v_cnt[ref_id];
    int base_ref = ref_id * MAX_VERTS;
    int na = sim->v_cnt[a];
    int base_a = a * MAX_VERTS;
    int nb = sim->v_cnt[b];
    int base_b = b * MAX_VERTS;

    for (int e = 0; e < n_ref; e++) {
        int en = (e + 1 == n_ref) ? 0 : (e + 1);
        double ex = sim->wv_x[base_ref + en] - sim->wv_x[base_ref + e];
        double ey = sim->wv_y[base_ref + en] - sim->wv_y[base_ref + e];
        double nx = ey;
        double ny = 0.0 - ex;
        double len = sqrt(nx * nx + ny * ny);
        if (len > 1.0e-12) {
            double inv_l = 1.0 / len;
            nx = nx * inv_l;
            ny = ny * inv_l;
            double min_a = sim->wv_x[base_a] * nx + sim->wv_y[base_a] * ny;
            double max_a = min_a;
            for (int k = 1; k < na; k++) {
                double p = sim->wv_x[base_a + k] * nx + sim->wv_y[base_a + k] * ny;
                if (p < min_a) min_a = p;
                if (p > max_a) max_a = p;
            }
            double min_b = sim->wv_x[base_b] * nx + sim->wv_y[base_b] * ny;
            double max_b = min_b;
            for (int k = 1; k < nb; k++) {
                double p = sim->wv_x[base_b + k] * nx + sim->wv_y[base_b + k] * ny;
                if (p < min_b) min_b = p;
                if (p > max_b) max_b = p;
            }
            double hi = max_a < max_b ? max_a : max_b;
            double lo = min_a > min_b ? min_a : min_b;
            double ov = hi - lo;
            if (ov <= 0.0) {
                return 0;
            }
            if (ov < *best_depth) {
                *best_depth = ov;
                *best_nx = nx;
                *best_ny = ny;
            }
        }
    }
    return 1;
}

static SatHit sat_pair(const Sim *sim, int a, int b) {
    SatHit res;
    res.hit = 0;
    res.depth = 1.0e30;
    res.nx = 0.0;
    res.ny = 0.0;
    res.cpx = 0.0;
    res.cpy = 0.0;

    if (!sat_test_axes(sim, a, a, b, &res.depth, &res.nx, &res.ny)) {
        return res;
    }
    if (!sat_test_axes(sim, b, a, b, &res.depth, &res.nx, &res.ny)) {
        return res;
    }
    if ((sim->px[b] - sim->px[a]) * res.nx + (sim->py[b] - sim->py[a]) * res.ny < 0.0) {
        res.nx = 0.0 - res.nx;
        res.ny = 0.0 - res.ny;
    }

    int na = sim->v_cnt[a];
    int base_a = a * MAX_VERTS;
    int best_a = 0;
    double best_pa = sim->wv_x[base_a] * res.nx + sim->wv_y[base_a] * res.ny;
    for (int k = 1; k < na; k++) {
        double p = sim->wv_x[base_a + k] * res.nx + sim->wv_y[base_a + k] * res.ny;
        if (p > best_pa) {
            best_pa = p;
            best_a = k;
        }
    }

    int nb = sim->v_cnt[b];
    int base_b = b * MAX_VERTS;
    int best_b = 0;
    double best_pb = sim->wv_x[base_b] * res.nx + sim->wv_y[base_b] * res.ny;
    for (int k = 1; k < nb; k++) {
        double p = sim->wv_x[base_b + k] * res.nx + sim->wv_y[base_b + k] * res.ny;
        if (p < best_pb) {
            best_pb = p;
            best_b = k;
        }
    }

    res.hit = 1;
    res.cpx = 0.5 * (sim->wv_x[base_a + best_a] + sim->wv_x[base_b + best_b]);
    res.cpy = 0.5 * (sim->wv_y[base_a + best_a] + sim->wv_y[base_b + best_b]);
    return res;
}

static void solve_contacts(Sim *sim) {
    int nc = sim->nc;
    for (int k = 0; k < nc; k++) {
        int a = sim->ca[k];
        int b = sim->cb[k];
        double nx = sim->cnx[k];
        double ny = sim->cny[k];
        double ra_x = sim->cpx[k] - sim->px[a];
        double ra_y = sim->cpy[k] - sim->py[a];
        double rb_x = b >= 0 ? sim->cpx[k] - sim->px[b] : 0.0;
        double rb_y = b >= 0 ? sim->cpy[k] - sim->py[b] : 0.0;
        double im_a = sim->inv_m[a];
        double ii_a = sim->inv_i[a];
        double im_b = b >= 0 ? sim->inv_m[b] : 0.0;
        double ii_b = b >= 0 ? sim->inv_i[b] : 0.0;

        double rn_a = ra_x * ny - ra_y * nx;
        double rn_b = rb_x * ny - rb_y * nx;
        double denom_n = im_a + im_b + rn_a * rn_a * ii_a + rn_b * rn_b * ii_b;
        double kn = denom_n > 1.0e-12 ? 1.0 / denom_n : 0.0;

        double tx = 0.0 - ny;
        double ty = nx;
        double rt_a = ra_x * ty - ra_y * tx;
        double rt_b = rb_x * ty - rb_y * tx;
        double denom_t = im_a + im_b + rt_a * rt_a * ii_a + rt_b * rt_b * ii_b;
        double kt = denom_t > 1.0e-12 ? 1.0 / denom_t : 0.0;

        double va_x = sim->vx[a] - sim->omega[a] * ra_y;
        double va_y = sim->vy[a] + sim->omega[a] * ra_x;
        double vb_x = b >= 0 ? sim->vx[b] - sim->omega[b] * rb_y : 0.0;
        double vb_y = b >= 0 ? sim->vy[b] + sim->omega[b] * rb_x : 0.0;
        double vn0 = (vb_x - va_x) * nx + (vb_y - va_y) * ny;
        double e_bias = vn0 < -REST_THRESH ? (0.0 - RESTITUTION * vn0) : 0.0;
        double depth = sim->cdepth[k];
        double p_bias = depth > SLOP ? (BAUMGARTE * INV_DT) * (depth - SLOP) : 0.0;

        sim->cra_x[k] = ra_x;
        sim->cra_y[k] = ra_y;
        sim->crb_x[k] = rb_x;
        sim->crb_y[k] = rb_y;
        sim->ckn[k] = kn;
        sim->ckt[k] = kt;
        sim->cbias[k] = p_bias + e_bias;
    }

    for (int it = 0; it < SOLVER_ITERS; it++) {
        for (int k = 0; k < nc; k++) {
            int a = sim->ca[k];
            int b = sim->cb[k];
            double nx = sim->cnx[k];
            double ny = sim->cny[k];
            double ra_x = sim->cra_x[k];
            double ra_y = sim->cra_y[k];
            double rb_x = sim->crb_x[k];
            double rb_y = sim->crb_y[k];
            double im_a = sim->inv_m[a];
            double ii_a = sim->inv_i[a];
            double im_b = b >= 0 ? sim->inv_m[b] : 0.0;
            double ii_b = b >= 0 ? sim->inv_i[b] : 0.0;

            double va_x = sim->vx[a] - sim->omega[a] * ra_y;
            double va_y = sim->vy[a] + sim->omega[a] * ra_x;
            double vb_x = b >= 0 ? sim->vx[b] - sim->omega[b] * rb_y : 0.0;
            double vb_y = b >= 0 ? sim->vy[b] + sim->omega[b] * rb_x : 0.0;
            double vn = (vb_x - va_x) * nx + (vb_y - va_y) * ny;
            double djn_raw = (sim->cbias[k] - vn) * sim->ckn[k];
            double old_jn = sim->cjn[k];
            double new_jn = old_jn + djn_raw;
            if (new_jn < 0.0) {
                new_jn = 0.0;
            }
            double djn = new_jn - old_jn;
            sim->cjn[k] = new_jn;

            double jnx = djn * nx;
            double jny = djn * ny;
            sim->vx[a] = sim->vx[a] - jnx * im_a;
            sim->vy[a] = sim->vy[a] - jny * im_a;
            sim->omega[a] = sim->omega[a] - (ra_x * jny - ra_y * jnx) * ii_a;
            if (b >= 0) {
                sim->vx[b] = sim->vx[b] + jnx * im_b;
                sim->vy[b] = sim->vy[b] + jny * im_b;
                sim->omega[b] = sim->omega[b] + (rb_x * jny - rb_y * jnx) * ii_b;
            }

            double tx = 0.0 - ny;
            double ty = nx;
            double va2_x = sim->vx[a] - sim->omega[a] * ra_y;
            double va2_y = sim->vy[a] + sim->omega[a] * ra_x;
            double vb2_x = b >= 0 ? sim->vx[b] - sim->omega[b] * rb_y : 0.0;
            double vb2_y = b >= 0 ? sim->vy[b] + sim->omega[b] * rb_x : 0.0;
            double vt = (vb2_x - va2_x) * tx + (vb2_y - va2_y) * ty;
            double djt_raw = (0.0 - vt) * sim->ckt[k];
            double max_f = MU * new_jn;
            double old_jt = sim->cjt[k];
            double new_jt = clamp_d(old_jt + djt_raw, 0.0 - max_f, max_f);
            double djt = new_jt - old_jt;
            sim->cjt[k] = new_jt;

            double jtx = djt * tx;
            double jty = djt * ty;
            sim->vx[a] = sim->vx[a] - jtx * im_a;
            sim->vy[a] = sim->vy[a] - jty * im_a;
            sim->omega[a] = sim->omega[a] - (ra_x * jty - ra_y * jtx) * ii_a;
            if (b >= 0) {
                sim->vx[b] = sim->vx[b] + jtx * im_b;
                sim->vy[b] = sim->vy[b] + jty * im_b;
                sim->omega[b] = sim->omega[b] + (rb_x * jty - rb_y * jtx) * ii_b;
            }
        }
    }
}

static void step_substep(Sim *sim) {
    for (int i = 0; i < N_BODIES; i++) {
        sim->vx[i] = sim->vx[i] * LIN_DAMP;
        sim->vy[i] = (sim->vy[i] + GRAV * DT) * LIN_DAMP;
        sim->omega[i] = sim->omega[i] * ANG_DAMP;
    }

    update_world_verts(sim);
    sim->nc = 0;
    add_wall_contacts(sim);

    for (int i = 0; i < N_BODIES; i++) {
        for (int j = i + 1; j < N_BODIES; j++) {
            if (sim->max_x[i] >= sim->min_x[j] && sim->max_x[j] >= sim->min_x[i]
                && sim->max_y[i] >= sim->min_y[j] && sim->max_y[j] >= sim->min_y[i]) {
                sim->broad_pairs = sim->broad_pairs + 1;
                SatHit h = sat_pair(sim, i, j);
                if (h.hit) {
                    push_contact(sim, i, j, h.nx, h.ny, h.cpx, h.cpy, h.depth);
                }
            }
        }
    }

    sim->total_contacts = sim->total_contacts + sim->nc;
    solve_contacts(sim);

    for (int i = 0; i < N_BODIES; i++) {
        sim->px[i] = sim->px[i] + sim->vx[i] * DT;
        sim->py[i] = sim->py[i] + sim->vy[i] * DT;
        sim->ang[i] = sim->ang[i] + sim->omega[i] * DT;
    }
}

int main(void) {
    Sim *sim = (Sim *)malloc(sizeof(Sim));
    if (!sim) {
        return 1;
    }
    init_sim(sim);

    for (int step = 0; step < N_STEPS; step++) {
        for (int sub = 0; sub < SUBSTEPS; sub++) {
            step_substep(sim);
        }
    }

    double ke = 0.0;
    for (int i = 0; i < N_BODIES; i++) {
        double v2 = sim->vx[i] * sim->vx[i] + sim->vy[i] * sim->vy[i];
        ke = ke + 0.5 * sim->mass[i] * v2 + 0.5 * sim->inertia[i] * sim->omega[i] * sim->omega[i];
    }

    uint64_t fnv = FNV64_OFFSET;
    fnv = fnv64_mix_u64(fnv, (uint64_t)sim->broad_pairs);
    fnv = fnv64_mix_u64(fnv, (uint64_t)sim->total_contacts);
    fnv = fnv64_mix_u64(fnv, f64_to_u64_bits(ke));
    fnv = fnv64_f64_slice(fnv, sim->px, N_BODIES);
    fnv = fnv64_f64_slice(fnv, sim->py, N_BODIES);
    fnv = fnv64_f64_slice(fnv, sim->ang, N_BODIES);
    fnv = fnv64_f64_slice(fnv, sim->vx, N_BODIES);
    fnv = fnv64_f64_slice(fnv, sim->vy, N_BODIES);
    fnv = fnv64_f64_slice(fnv, sim->omega, N_BODIES);

    uint64_t ke_bits = f64_to_u64_bits(ke);
    printf("sim_rigid_body_sat_impulse bodies=%d steps=%d substeps=%d iters=%d "
           "broad=%lld contacts=%lld ke_bits=%016llx checksum=%016llx\n",
           N_BODIES, N_STEPS, SUBSTEPS, SOLVER_ITERS,
           (long long)sim->broad_pairs,
           (long long)sim->total_contacts,
           (unsigned long long)ke_bits,
           (unsigned long long)fnv);

    free(sim);
    return 0;
}
