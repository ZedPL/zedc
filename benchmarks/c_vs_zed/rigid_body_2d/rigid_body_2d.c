/*
 * Deterministic 2D Rigid-Body Circle/AABB Impulse Physics Engine Benchmark (C99 Reference).
 *
 * Simulates 128 dynamic rigid-body circles in a 20x20 walled arena over N*32 fixed timesteps
 * (1x: N=1 => 32 steps, 8x: N=8 => 256 steps) using Sweep-and-Prune (SAP) broadphase,
 * exact circle-circle and wall contact manifold generation, and an 8-iteration sequential
 * impulse velocity solver with Baumgarte position stabilization and Coulomb friction
 * (including angular velocity coupling). Uses strict IEEE-754 f64 arithmetic (-ffp-contract=off)
 * and hardware sqrt only (zero transcendental libm calls).
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define NUM_BODIES 128
#define MAX_CONTACTS 1024
#define SOLVER_ITERS 8

static const double DT = 0.015625;
static const double INV_DT = 64.0;
static const double GRAVITY_Y = -9.8125;
static const double WALL_MIN_X = 0.0;
static const double WALL_MAX_X = 14.5;
static const double WALL_MIN_Y = 0.0;
static const double WALL_MAX_Y = 20.0;
static const double RESTITUTION = 0.375;
static const double FRICTION = 0.25;
static const double BAUMGARTE = 0.2;
static const double SLOP = 0.00390625;
static const double LIN_DAMP = 0.9990234375;
static const double ANG_DAMP = 0.99609375;
static const double PI_VAL = 3.141592653589793;

static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

typedef struct {
    double px[NUM_BODIES];
    double py[NUM_BODIES];
    double vx[NUM_BODIES];
    double vy[NUM_BODIES];
    double omega[NUM_BODIES];
    double rad[NUM_BODIES];
    double inv_m[NUM_BODIES];
    double inv_i[NUM_BODIES];
    double min_x[NUM_BODIES];
    double max_x[NUM_BODIES];
    int order[NUM_BODIES];
} World;

typedef struct {
    int a[MAX_CONTACTS];
    int b[MAX_CONTACTS];
    double nx[MAX_CONTACTS];
    double ny[MAX_CONTACTS];
    double kn[MAX_CONTACTS];
    double kt[MAX_CONTACTS];
    double bias[MAX_CONTACTS];
    double jn[MAX_CONTACTS];
    double jt[MAX_CONTACTS];
    int count;
} Contacts;

static inline uint64_t fnv64_byte(uint64_t h, uint32_t b) {
    return (h ^ (uint64_t)(b & 0xFFu)) * FNV64_PRIME;
}

static inline uint64_t fnv64_u32(uint64_t h, uint32_t u) {
    h = fnv64_byte(h, u & 0xFFu);
    h = fnv64_byte(h, (u >> 8) & 0xFFu);
    h = fnv64_byte(h, (u >> 16) & 0xFFu);
    h = fnv64_byte(h, (u >> 24) & 0xFFu);
    return h;
}

static inline int64_t quant_i64(double v, double sc) {
    return (int64_t)floor(v * sc + 0.5);
}

static inline uint32_t lcg_next(uint32_t s) {
    return (uint32_t)((uint64_t)s * 1664525ULL + 1013904223ULL);
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        char c = s[i];
        if (c < '0' || c > '9') {
            return def_val;
        }
        acc = acc * 10 + (int64_t)(c - '0');
        if (acc > 1000000) {
            return def_val;
        }
    }
    return acc > 0 ? (int)acc : def_val;
}

static void init_world(World *w) {
    uint32_t seed = 2463534242u;
    for (int i = 0; i < NUM_BODIES; i++) {
        int col = i % 16;
        int row = i / 16;
        uint32_t s1 = lcg_next(seed);
        uint32_t s2 = lcg_next(s1);
        uint32_t s3 = lcg_next(s2);
        seed = s3;
        double u0 = (double)((s1 >> 8) & 1023u) / 1024.0;
        double u1 = (double)((s2 >> 8) & 1023u) / 1024.0;
        double u2 = (double)((s3 >> 8) & 1023u) / 1024.0;
        double r = 0.35 + 0.15 * u0;
        double stag = ((row % 2) == 1) ? 0.18 : 0.0;
        double x = 0.55 + (double)col * 0.84 + stag;
        double y = 0.45 + (double)row * 0.82 + 0.05 * (u0 - 0.5);
        double mass = PI_VAL * r * r;
        w->px[i] = x;
        w->py[i] = y;
        w->vx[i] = (u1 - 0.5) * 2.5;
        w->vy[i] = (u2 - 0.5) * 1.5;
        w->omega[i] = (u1 - u2) * 2.0;
        w->rad[i] = r;
        w->inv_m[i] = 1.0 / mass;
        w->inv_i[i] = 1.0 / (0.5 * mass * r * r);
        w->min_x[i] = x - r;
        w->max_x[i] = x + r;
        w->order[i] = i;
    }
}

static void integrate_forces(World *w) {
    for (int i = 0; i < NUM_BODIES; i++) {
        w->vx[i] = w->vx[i] * LIN_DAMP;
        w->vy[i] = (w->vy[i] + GRAVITY_Y * DT) * LIN_DAMP;
        w->omega[i] = w->omega[i] * ANG_DAMP;
        double r = w->rad[i];
        w->min_x[i] = w->px[i] - r;
        w->max_x[i] = w->px[i] + r;
    }
}

static void sap_sort(World *w) {
    for (int i = 1; i < NUM_BODIES; i++) {
        int key = w->order[i];
        double key_x = w->min_x[key];
        int j = i - 1;
        while (j >= 0 && w->min_x[w->order[j]] > key_x) {
            w->order[j + 1] = w->order[j];
            j--;
        }
        w->order[j + 1] = key;
    }
}

static void add_contact(World *w, Contacts *cs, int a, int b, double nx, double ny, double pen) {
    if (cs->count >= MAX_CONTACTS) {
        return;
    }
    int c = cs->count;
    double ra = w->rad[a];
    double inv_ma = w->inv_m[a];
    double inv_ia = w->inv_i[a];
    double rb = (b >= 0) ? w->rad[b] : 0.0;
    double inv_mb = (b >= 0) ? w->inv_m[b] : 0.0;
    double inv_ib = (b >= 0) ? w->inv_i[b] : 0.0;
    double vxb = (b >= 0) ? w->vx[b] : 0.0;
    double vyb = (b >= 0) ? w->vy[b] : 0.0;
    double vn0 = (vxb - w->vx[a]) * nx + (vyb - w->vy[a]) * ny;
    double bounce = (vn0 < -1.0) ? ((0.0 - RESTITUTION) * vn0) : 0.0;
    double slop_pen = (pen > SLOP) ? (pen - SLOP) : 0.0;
    double baum = BAUMGARTE * INV_DT * slop_pen;
    double inv_kn = inv_ma + inv_mb;
    double inv_kt = inv_kn + inv_ia * ra * ra + inv_ib * rb * rb;

    cs->a[c] = a;
    cs->b[c] = b;
    cs->nx[c] = nx;
    cs->ny[c] = ny;
    cs->kn[c] = 1.0 / inv_kn;
    cs->kt[c] = 1.0 / inv_kt;
    cs->bias[c] = baum + bounce;
    cs->jn[c] = 0.0;
    cs->jt[c] = 0.0;
    cs->count = c + 1;
}

static void generate_contacts(World *w, Contacts *cs) {
    cs->count = 0;
    for (int i = 0; i < NUM_BODIES; i++) {
        double r = w->rad[i];
        double x = w->px[i];
        double y = w->py[i];
        if (x - r < WALL_MIN_X) {
            add_contact(w, cs, i, -1, -1.0, 0.0, WALL_MIN_X - (x - r));
        }
        if (x + r > WALL_MAX_X) {
            add_contact(w, cs, i, -1, 1.0, 0.0, (x + r) - WALL_MAX_X);
        }
        if (y - r < WALL_MIN_Y) {
            add_contact(w, cs, i, -1, 0.0, -1.0, WALL_MIN_Y - (y - r));
        }
        if (y + r > WALL_MAX_Y) {
            add_contact(w, cs, i, -1, 0.0, 1.0, (y + r) - WALL_MAX_Y);
        }
    }
    for (int si = 0; si < NUM_BODIES; si++) {
        int a = w->order[si];
        double a_max_x = w->max_x[a];
        double ax = w->px[a];
        double ay = w->py[a];
        double ra = w->rad[a];
        for (int sj = si + 1; sj < NUM_BODIES; sj++) {
            int b = w->order[sj];
            if (w->min_x[b] > a_max_x) {
                break;
            }
            double by = w->py[b];
            double rb = w->rad[b];
            if (ay + ra >= by - rb && by + rb >= ay - ra) {
                double dx = w->px[b] - ax;
                double dy = by - ay;
                double rsum = ra + rb;
                double d2 = dx * dx + dy * dy;
                if (d2 < rsum * rsum) {
                    if (d2 > 0.000000000000000001) {
                        double dist = sqrt(d2);
                        add_contact(w, cs, a, b, dx / dist, dy / dist, rsum - dist);
                    } else {
                        add_contact(w, cs, a, b, 1.0, 0.0, rsum);
                    }
                }
            }
        }
    }
}

static void solve_velocities(World *w, Contacts *cs) {
    int nc = cs->count;
    for (int iter = 0; iter < SOLVER_ITERS; iter++) {
        for (int c = 0; c < nc; c++) {
            int a = cs->a[c];
            int b = cs->b[c];
            double nx = cs->nx[c];
            double ny = cs->ny[c];
            double tx = 0.0 - ny;
            double ty = nx;
            double ra = w->rad[a];
            double inv_ma = w->inv_m[a];
            double inv_ia = w->inv_i[a];
            double vxa = w->vx[a];
            double vya = w->vy[a];
            double wa = w->omega[a];
            double rb = (b >= 0) ? w->rad[b] : 0.0;
            double inv_mb = (b >= 0) ? w->inv_m[b] : 0.0;
            double inv_ib = (b >= 0) ? w->inv_i[b] : 0.0;
            double vxb = (b >= 0) ? w->vx[b] : 0.0;
            double vyb = (b >= 0) ? w->vy[b] : 0.0;
            double wb = (b >= 0) ? w->omega[b] : 0.0;

            double vn = (vxb - vxa) * nx + (vyb - vya) * ny;
            double djn = (cs->bias[c] - vn) * cs->kn[c];
            double jn_old = cs->jn[c];
            double jn_new = jn_old + djn;
            if (jn_new < 0.0) {
                jn_new = 0.0;
            }
            double djnc = jn_new - jn_old;
            cs->jn[c] = jn_new;

            double pxn = djnc * nx;
            double pyn = djnc * ny;
            vxa = vxa - pxn * inv_ma;
            vya = vya - pyn * inv_ma;
            if (b >= 0) {
                vxb = vxb + pxn * inv_mb;
                vyb = vyb + pyn * inv_mb;
            }

            double vt = (vxb - vxa) * tx + (vyb - vya) * ty - wb * rb - wa * ra;
            double djt = (0.0 - vt) * cs->kt[c];
            double max_f = FRICTION * jn_new;
            double jt_old = cs->jt[c];
            double jt_new = jt_old + djt;
            if (jt_new > max_f) {
                jt_new = max_f;
            }
            if (jt_new < 0.0 - max_f) {
                jt_new = 0.0 - max_f;
            }
            double djtc = jt_new - jt_old;
            cs->jt[c] = jt_new;

            double pxt = djtc * tx;
            double pyt = djtc * ty;
            vxa = vxa - pxt * inv_ma;
            vya = vya - pyt * inv_ma;
            wa = wa - djtc * inv_ia * ra;
            w->vx[a] = vxa;
            w->vy[a] = vya;
            w->omega[a] = wa;
            if (b >= 0) {
                w->vx[b] = vxb + pxt * inv_mb;
                w->vy[b] = vyb + pyt * inv_mb;
                w->omega[b] = wb - djtc * inv_ib * rb;
            }
        }
    }
}

static void integrate_positions(World *w) {
    for (int i = 0; i < NUM_BODIES; i++) {
        w->px[i] = w->px[i] + w->vx[i] * DT;
        w->py[i] = w->py[i] + w->vy[i] * DT;
    }
}

static double compute_ke(const World *w) {
    double ke = 0.0;
    for (int i = 0; i < NUM_BODIES; i++) {
        double m = 1.0 / w->inv_m[i];
        double inertia = 1.0 / w->inv_i[i];
        double vx = w->vx[i];
        double vy = w->vy[i];
        double om = w->omega[i];
        ke = ke + 0.5 * m * (vx * vx + vy * vy) + 0.5 * inertia * (om * om);
    }
    return ke;
}

static uint64_t compute_fnv64(const World *w, int64_t total_contacts) {
    uint64_t h = FNV64_OFFSET;
    h = fnv64_u32(h, (uint32_t)(total_contacts & 0xFFFFFFFFLL));
    for (int i = 0; i < NUM_BODIES; i++) {
        h = fnv64_u32(h, (uint32_t)quant_i64(w->px[i], 10000.0));
        h = fnv64_u32(h, (uint32_t)quant_i64(w->py[i], 10000.0));
        h = fnv64_u32(h, (uint32_t)quant_i64(w->vx[i], 10000.0));
        h = fnv64_u32(h, (uint32_t)quant_i64(w->vy[i], 10000.0));
        h = fnv64_u32(h, (uint32_t)quant_i64(w->omega[i], 10000.0));
    }
    return h;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int steps = scale * 32;
    World w;
    Contacts cs;
    init_world(&w);

    int64_t total_contacts = 0;
    int final_contacts = 0;
    for (int s = 0; s < steps; s++) {
        integrate_forces(&w);
        sap_sort(&w);
        generate_contacts(&w, &cs);
        total_contacts += (int64_t)cs.count;
        final_contacts = cs.count;
        solve_velocities(&w, &cs);
        integrate_positions(&w);
    }

    int64_t ke_e4 = quant_i64(compute_ke(&w), 10000.0);
    int64_t ke_whole = ke_e4 / 10000;
    int64_t ke_frac = ke_e4 % 10000;
    if (ke_frac < 0) {
        ke_frac = -ke_frac;
    }
    uint64_t fnv = compute_fnv64(&w, total_contacts);

    printf("rigid_body_2d scale=%d bodies=%d steps=%d iters=%d\n",
           scale, NUM_BODIES, steps, SOLVER_ITERS);
    printf("result contacts=%lld final_contacts=%d ke=%lld.%04lld fnv64=%016llx\n",
           (long long)total_contacts,
           final_contacts,
           (long long)ke_whole,
           (long long)ke_frac,
           (unsigned long long)fnv);
    return 0;
}
