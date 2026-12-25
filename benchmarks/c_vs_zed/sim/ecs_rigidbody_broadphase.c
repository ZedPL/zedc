/*
 * ECS Archetype 2D Rigid-Body Physics Engine Benchmark (C99 Reference).
 *
 * Structure-of-Arrays (SoA) ECS storage for 512 rigid bodies (480 dynamic discs +
 * 32 static bumper pegs) inside a bounded 24x24 arena, stepped for 200 substeps:
 *   1. Semi-implicit Euler force & damping integration
 *   2. AABB update + 1D X-axis insertion-sort Sweep-and-Prune (SAP) broadphase
 *   3. Narrowphase circle-circle & arena-wall contact manifold generation
 *   4. Sequential impulse velocity solver with Baumgarte stabilization and
 *      clamped Coulomb friction (linear + angular velocity coupling)
 *   5. Position/angle integration, total kinetic energy, and 64-bit FNV-1a hash
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define N_BODIES 512
#define N_STATIC 32
#define N_DYNAMIC (N_BODIES - N_STATIC)
#define WALL_BODY N_BODIES
#define N_SLOTS (N_BODIES + 1)
#define N_SUBSTEPS 200
#define SOLVER_ITERS 32
#define MAX_CONTACTS 8192

#define ARENA_W 24.0
#define ARENA_H 24.0
#define DT 0.008333333333333333
#define GRAV_Y (-9.81)
#define LIN_DAMP 0.999
#define ANG_DAMP 0.998
#define BAUMGARTE_BETA 0.2
#define PEN_SLOP 0.005
#define RESTIT_THRESH 1.0
#define WALL_RESTIT 0.35
#define WALL_FRIC 0.45

#define BASE_SEED 20260417LL
#define FNV64_OFF_HI 3421674724ULL
#define FNV64_OFF_LO 2216829733ULL
#define FNV64_PRIME_LO 435ULL
#define FNV64_PRIME_HI_SHIFT 256ULL
#define U32_MASK 0xffffffffULL

typedef struct {
    uint64_t hi;
    uint64_t lo;
} Hash64;

typedef struct {
    double px[N_SLOTS];
    double py[N_SLOTS];
    double ang[N_SLOTS];
    double vx[N_SLOTS];
    double vy[N_SLOTS];
    double om[N_SLOTS];
    double rad[N_SLOTS];
    double inv_m[N_SLOTS];
    double inv_i[N_SLOTS];
    double restit[N_SLOTS];
    double fric[N_SLOTS];
    double min_x[N_BODIES];
    double max_x[N_BODIES];
    double min_y[N_BODIES];
    double max_y[N_BODIES];
    int sap_order[N_BODIES];

    int c_a[MAX_CONTACTS];
    int c_b[MAX_CONTACTS];
    double c_nx[MAX_CONTACTS];
    double c_ny[MAX_CONTACTS];
    double c_rax[MAX_CONTACTS];
    double c_ray[MAX_CONTACTS];
    double c_rbx[MAX_CONTACTS];
    double c_rby[MAX_CONTACTS];
    double c_eff_n[MAX_CONTACTS];
    double c_eff_t[MAX_CONTACTS];
    double c_bias[MAX_CONTACTS];
    double c_mu[MAX_CONTACTS];
    double c_jn[MAX_CONTACTS];
    double c_jt[MAX_CONTACTS];
    int n_contacts;
    int64_t total_contacts;
} World;

static int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) % 2147483648LL;
}

static int64_t round_i64(double x) {
    double adj = (x >= 0.0) ? (x + 0.5) : (x - 0.5);
    return (int64_t)adj;
}

static Hash64 fnv64_step(Hash64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    uint64_t v_lo = uv & U32_MASK;
    uint64_t v_hi = (uv >> 32) & U32_MASK;
    uint64_t xlo = h.lo ^ v_lo;
    uint64_t xhi = h.hi ^ v_hi;
    uint64_t plo = xlo * FNV64_PRIME_LO;
    uint64_t nlo = plo & U32_MASK;
    uint64_t nhi = (xhi * FNV64_PRIME_LO + xlo * FNV64_PRIME_HI_SHIFT + (plo >> 32)) & U32_MASK;
    Hash64 out = {nhi, nlo};
    return out;
}

static void init_world(World *w) {
    int64_t seed = BASE_SEED;
    w->total_contacts = 0;
    w->n_contacts = 0;

    for (int i = 0; i < N_STATIC; i++) {
        int row = i / 8;
        int col = i % 8;
        double offset = ((row % 2) == 0) ? 1.5 : 2.75;
        w->px[i] = offset + (double)col * 2.75;
        w->py[i] = 3.5 + (double)row * 3.8;
        w->ang[i] = 0.0;
        w->vx[i] = 0.0;
        w->vy[i] = 0.0;
        w->om[i] = 0.0;
        w->rad[i] = 0.58;
        w->inv_m[i] = 0.0;
        w->inv_i[i] = 0.0;
        w->restit[i] = 0.4;
        w->fric[i] = 0.45;
        w->sap_order[i] = i;
    }

    for (int i = N_STATIC; i < N_BODIES; i++) {
        int idx = i - N_STATIC;
        int gx = idx % 24;
        int gy = idx / 24;
        seed = lcg_next(seed);
        double jx = ((double)seed / 2147483648.0 - 0.5) * 0.14;
        seed = lcg_next(seed);
        double jy = ((double)seed / 2147483648.0 - 0.5) * 0.14;
        seed = lcg_next(seed);
        double r = 0.34 + ((double)seed / 2147483648.0) * 0.12;
        seed = lcg_next(seed);
        double vx0 = ((double)seed / 2147483648.0 - 0.5) * 4.0;
        seed = lcg_next(seed);
        double vy0 = ((double)seed / 2147483648.0 - 0.5) * 2.0 - 1.5;
        seed = lcg_next(seed);
        double om0 = ((double)seed / 2147483648.0 - 0.5) * 3.0;

        double px = 1.0 + (double)gx * 0.94 + jx;
        double py = 2.0 + (double)gy * 1.04 + jy;
        double density = ((idx % 5) == 0) ? 2.5 : 1.0;
        double mass = density * r * r * 3.141592653589793;
        double inertia = 0.5 * mass * r * r;

        w->px[i] = px;
        w->py[i] = py;
        w->ang[i] = 0.0;
        w->vx[i] = vx0;
        w->vy[i] = vy0;
        w->om[i] = om0;
        w->rad[i] = r;
        w->inv_m[i] = 1.0 / mass;
        w->inv_i[i] = 1.0 / inertia;
        w->restit[i] = 0.3 + 0.05 * (double)(idx % 4);
        w->fric[i] = 0.35 + 0.05 * (double)(idx % 3);
        w->sap_order[i] = i;
    }

    w->px[WALL_BODY] = 0.0;
    w->py[WALL_BODY] = 0.0;
    w->ang[WALL_BODY] = 0.0;
    w->vx[WALL_BODY] = 0.0;
    w->vy[WALL_BODY] = 0.0;
    w->om[WALL_BODY] = 0.0;
    w->rad[WALL_BODY] = 0.0;
    w->inv_m[WALL_BODY] = 0.0;
    w->inv_i[WALL_BODY] = 0.0;
    w->restit[WALL_BODY] = WALL_RESTIT;
    w->fric[WALL_BODY] = WALL_FRIC;
}

static void add_contact(
    World *w,
    int a,
    int b,
    double nx,
    double ny,
    double pen,
    double rax,
    double ray,
    double rbx,
    double rby,
    double restit,
    double mu
) {
    int k = w->n_contacts;
    if (k >= MAX_CONTACTS) {
        return;
    }
    double ima = w->inv_m[a];
    double imb = w->inv_m[b];
    double iia = w->inv_i[a];
    double iib = w->inv_i[b];
    double ran = rax * ny - ray * nx;
    double rbn = rbx * ny - rby * nx;
    double kn = ima + imb + ran * ran * iia + rbn * rbn * iib;
    if (kn <= 0.0) {
        return;
    }
    double tx = -ny;
    double ty = nx;
    double rat = rax * ty - ray * tx;
    double rbt = rbx * ty - rby * tx;
    double kt = ima + imb + rat * rat * iia + rbt * rbt * iib;

    double rvx = (w->vx[b] - w->om[b] * rby) - (w->vx[a] - w->om[a] * ray);
    double rvy = (w->vy[b] + w->om[b] * rbx) - (w->vy[a] + w->om[a] * rax);
    double vn = rvx * nx + rvy * ny;
    double slop_pen = pen - PEN_SLOP;
    double pos_bias = (slop_pen > 0.0) ? ((BAUMGARTE_BETA / DT) * slop_pen) : 0.0;
    double bounce_bias = (vn < -RESTIT_THRESH) ? (-restit * vn) : 0.0;

    w->c_a[k] = a;
    w->c_b[k] = b;
    w->c_nx[k] = nx;
    w->c_ny[k] = ny;
    w->c_rax[k] = rax;
    w->c_ray[k] = ray;
    w->c_rbx[k] = rbx;
    w->c_rby[k] = rby;
    w->c_eff_n[k] = 1.0 / kn;
    w->c_eff_t[k] = (kt > 0.0) ? (1.0 / kt) : 0.0;
    w->c_bias[k] = pos_bias + bounce_bias;
    w->c_mu[k] = mu;
    w->c_jn[k] = 0.0;
    w->c_jt[k] = 0.0;
    w->n_contacts = k + 1;
}

static void integrate_forces_and_aabb(World *w) {
    for (int i = 0; i < N_BODIES; i++) {
        if (w->inv_m[i] > 0.0) {
            w->vx[i] = w->vx[i] * LIN_DAMP;
            w->vy[i] = (w->vy[i] + GRAV_Y * DT) * LIN_DAMP;
            w->om[i] = w->om[i] * ANG_DAMP;
        }
        double r = w->rad[i];
        w->min_x[i] = w->px[i] - r;
        w->max_x[i] = w->px[i] + r;
        w->min_y[i] = w->py[i] - r;
        w->max_y[i] = w->py[i] + r;
    }
}

static void sort_sap_x(World *w) {
    for (int i = 1; i < N_BODIES; i++) {
        int key = w->sap_order[i];
        double key_x = w->min_x[key];
        int j = i - 1;
        while (j >= 0 && w->min_x[w->sap_order[j]] > key_x) {
            w->sap_order[j + 1] = w->sap_order[j];
            j = j - 1;
        }
        w->sap_order[j + 1] = key;
    }
}

static void broadphase_and_narrowphase(World *w) {
    w->n_contacts = 0;

    for (int i = 0; i < N_BODIES; i++) {
        if (w->inv_m[i] <= 0.0) {
            continue;
        }
        double r = w->rad[i];
        double x = w->px[i];
        double y = w->py[i];
        double e = (w->restit[i] < WALL_RESTIT) ? w->restit[i] : WALL_RESTIT;
        double mu = sqrt(w->fric[i] * WALL_FRIC);
        if (y - r < 0.0) {
            add_contact(w, i, WALL_BODY, 0.0, -1.0, r - y, 0.0, -r, 0.0, 0.0, e, mu);
        }
        if (y + r > ARENA_H) {
            add_contact(w, i, WALL_BODY, 0.0, 1.0, y + r - ARENA_H, 0.0, r, 0.0, 0.0, e, mu);
        }
        if (x - r < 0.0) {
            add_contact(w, i, WALL_BODY, -1.0, 0.0, r - x, -r, 0.0, 0.0, 0.0, e, mu);
        }
        if (x + r > ARENA_W) {
            add_contact(w, i, WALL_BODY, 1.0, 0.0, x + r - ARENA_W, r, 0.0, 0.0, 0.0, e, mu);
        }
    }

    for (int si = 0; si < N_BODIES; si++) {
        int a = w->sap_order[si];
        double a_max_x = w->max_x[a];
        double a_min_y = w->min_y[a];
        double a_max_y = w->max_y[a];
        double a_px = w->px[a];
        double a_py = w->py[a];
        double a_rad = w->rad[a];
        double a_im = w->inv_m[a];

        for (int sj = si + 1; sj < N_BODIES; sj++) {
            int b = w->sap_order[sj];
            if (w->min_x[b] > a_max_x) {
                break;
            }
            if (w->max_y[b] < a_min_y || w->min_y[b] > a_max_y) {
                continue;
            }
            if (a_im == 0.0 && w->inv_m[b] == 0.0) {
                continue;
            }
            double dx = w->px[b] - a_px;
            double dy = w->py[b] - a_py;
            double rsum = a_rad + w->rad[b];
            double d2 = dx * dx + dy * dy;
            if (d2 < rsum * rsum) {
                double dist = sqrt(d2);
                double nx = (dist > 1.0e-9) ? (dx / dist) : 1.0;
                double ny = (dist > 1.0e-9) ? (dy / dist) : 0.0;
                double pen = rsum - dist;
                double rax = nx * a_rad;
                double ray = ny * a_rad;
                double rbx = -nx * w->rad[b];
                double rby = -ny * w->rad[b];
                double e = (w->restit[a] < w->restit[b]) ? w->restit[a] : w->restit[b];
                double mu = sqrt(w->fric[a] * w->fric[b]);
                add_contact(w, a, b, nx, ny, pen, rax, ray, rbx, rby, e, mu);
            }
        }
    }

    w->total_contacts += (int64_t)w->n_contacts;
}

static void solve_impulses(World *w) {
    int nc = w->n_contacts;
    for (int iter = 0; iter < SOLVER_ITERS; iter++) {
        for (int k = 0; k < nc; k++) {
            int a = w->c_a[k];
            int b = w->c_b[k];
            double nx = w->c_nx[k];
            double ny = w->c_ny[k];
            double rax = w->c_rax[k];
            double ray = w->c_ray[k];
            double rbx = w->c_rbx[k];
            double rby = w->c_rby[k];
            double ima = w->inv_m[a];
            double imb = w->inv_m[b];
            double iia = w->inv_i[a];
            double iib = w->inv_i[b];

            double vxa = w->vx[a];
            double vya = w->vy[a];
            double oma = w->om[a];
            double vxb = w->vx[b];
            double vyb = w->vy[b];
            double omb = w->om[b];

            double rvx = (vxb - omb * rby) - (vxa - oma * ray);
            double rvy = (vyb + omb * rbx) - (vya + oma * rax);
            double vn = rvx * nx + rvy * ny;
            double djn_raw = -(vn - w->c_bias[k]) * w->c_eff_n[k];
            double jn_old = w->c_jn[k];
            double jn_new = jn_old + djn_raw;
            if (jn_new < 0.0) {
                jn_new = 0.0;
            }
            double djn = jn_new - jn_old;
            w->c_jn[k] = jn_new;

            double pnx = djn * nx;
            double pny = djn * ny;
            vxa = vxa - pnx * ima;
            vya = vya - pny * ima;
            oma = oma - (rax * pny - ray * pnx) * iia;
            vxb = vxb + pnx * imb;
            vyb = vyb + pny * imb;
            omb = omb + (rbx * pny - rby * pnx) * iib;

            double tx = -ny;
            double ty = nx;
            double rvx2 = (vxb - omb * rby) - (vxa - oma * ray);
            double rvy2 = (vyb + omb * rbx) - (vya + oma * rax);
            double vt = rvx2 * tx + rvy2 * ty;
            double djt_raw = -vt * w->c_eff_t[k];
            double max_jt = w->c_mu[k] * jn_new;
            double jt_old = w->c_jt[k];
            double jt_new = jt_old + djt_raw;
            if (jt_new > max_jt) {
                jt_new = max_jt;
            } else if (jt_new < -max_jt) {
                jt_new = -max_jt;
            }
            double djt = jt_new - jt_old;
            w->c_jt[k] = jt_new;

            double ptx = djt * tx;
            double pty = djt * ty;
            w->vx[a] = vxa - ptx * ima;
            w->vy[a] = vya - pty * ima;
            w->om[a] = oma - (rax * pty - ray * ptx) * iia;
            w->vx[b] = vxb + ptx * imb;
            w->vy[b] = vyb + pty * imb;
            w->om[b] = omb + (rbx * pty - rby * ptx) * iib;
        }
    }
}

static void integrate_positions(World *w) {
    for (int i = 0; i < N_BODIES; i++) {
        if (w->inv_m[i] > 0.0) {
            w->px[i] = w->px[i] + w->vx[i] * DT;
            w->py[i] = w->py[i] + w->vy[i] * DT;
            w->ang[i] = w->ang[i] + w->om[i] * DT;
        }
    }
}

int main(void) {
    World *w = (World *)calloc(1, sizeof(World));
    if (!w) {
        return 1;
    }
    init_world(w);
    for (int step = 0; step < N_SUBSTEPS; step++) {
        integrate_forces_and_aabb(w);
        sort_sap_x(w);
        broadphase_and_narrowphase(w);
        solve_impulses(w);
        integrate_positions(w);
    }

    double ke = 0.0;
    Hash64 h = {FNV64_OFF_HI, FNV64_OFF_LO};
    h = fnv64_step(h, w->total_contacts);
    for (int i = 0; i < N_BODIES; i++) {
        double im = w->inv_m[i];
        double ii = w->inv_i[i];
        if (im > 0.0) {
            double v2 = w->vx[i] * w->vx[i] + w->vy[i] * w->vy[i];
            ke = ke + 0.5 * v2 / im + 0.5 * (w->om[i] * w->om[i]) / ii;
        }
        h = fnv64_step(h, round_i64(w->px[i] * 1.0e6));
        h = fnv64_step(h, round_i64(w->py[i] * 1.0e6));
        h = fnv64_step(h, round_i64(w->ang[i] * 1.0e6));
        h = fnv64_step(h, round_i64(w->vx[i] * 1.0e6));
        h = fnv64_step(h, round_i64(w->vy[i] * 1.0e6));
        h = fnv64_step(h, round_i64(w->om[i] * 1.0e6));
    }

    int64_t ke_e6 = round_i64(ke * 1.0e6);
    printf(
        "ecs_rigidbody_broadphase bodies=%d substeps=%d iters=%d contacts=%lld ke_e6=%lld "
        "fnv64=%08llx%08llx\n",
        N_BODIES,
        N_SUBSTEPS,
        SOLVER_ITERS,
        (long long)w->total_contacts,
        (long long)ke_e6,
        (unsigned long long)h.hi,
        (unsigned long long)h.lo
    );
    free(w);
    return 0;
}
