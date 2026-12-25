/*
 * Deterministic 2D Rigid-Body Sequential-Impulse Contact Solver with
 * AABB Sweep-and-Prune Broadphase (C99 Reference Implementation).
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define N_DYN 128
#define N_STAT 16
#define N_BODY (N_DYN + N_STAT)
#define MAX_C 1024
#define SOLVER_ITERS 10

static const double ARENA_W = 14.0;
static const double ARENA_H = 16.0;
static const double PI_VAL = 3.141592653589793;
static const double DT = 0.008333333333333333;
static const double INV_DT = 120.0;
static const double GRAV = 9.81;
static const double SHAKE_AMP = 5.5;
static const double LIN_DAMP = 0.999;
static const double ANG_DAMP = 0.998;
static const double BAUMGARTE = 0.2;
static const double SLOP = 0.005;
static const double RESTITUTION = 0.25;
static const double REST_THRESH = 0.8;
static const double MU = 0.42;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

typedef struct {
    double x[N_BODY], y[N_BODY], ang[N_BODY];
    double vx[N_BODY], vy[N_BODY], om[N_BODY];
    double rad[N_BODY], inv_m[N_BODY], inv_i[N_BODY];
    double min_x[N_BODY], max_x[N_BODY], min_y[N_BODY], max_y[N_BODY];
    int order[N_BODY];
    int64_t sap_swaps;
    int64_t sap_pairs;
    int64_t tot_contacts;
    double tot_imp;
} World;

typedef struct {
    int a[MAX_C], b[MAX_C];
    double nx[MAX_C], ny[MAX_C];
    double rax[MAX_C], ray[MAX_C], rbx[MAX_C], rby[MAX_C];
    double eff_n[MAX_C], eff_t[MAX_C], bias[MAX_C];
    double jn[MAX_C], jt[MAX_C];
    int n;
} Contacts;

static int64_t round_i64(double v) {
    if (!isfinite(v)) return 0;
    return (int64_t)(v >= 0.0 ? v + 0.5 : v - 0.5);
}

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static double lcg_unit(int64_t s) {
    return (double)(s & 65535LL) / 65536.0;
}

static double clamp_f(double v, double lo, double hi) {
    if (v < lo) return lo;
    if (v > hi) return hi;
    return v;
}

static double wave(double phase) {
    double p = phase + 1024.0;
    int64_t k = isfinite(p) ? (int64_t)p : 0;
    double u = p - (double)k;
    if (u < 0.5) {
        double s = u * 2.0;
        return 4.0 * s * (1.0 - s);
    } else {
        double s = (u - 0.5) * 2.0;
        return 0.0 - 4.0 * s * (1.0 - s);
    }
}

static Hash64 fnv64_byte(Hash64 h, uint8_t b) {
    uint64_t xlo = (uint64_t)(h.lo ^ (uint32_t)b);
    uint64_t plo = xlo * 435ULL;
    uint64_t nhi = ((uint64_t)h.hi * 435ULL + (xlo & 16777215ULL) * 256ULL + (plo >> 32)) & 0xFFFFFFFFULL;
    Hash64 out = {(uint32_t)nhi, (uint32_t)(plo & 0xFFFFFFFFULL)};
    return out;
}

static Hash64 fnv64_i64(Hash64 h, int64_t v) {
    for (int k = 0; k < 8; k++) {
        h = fnv64_byte(h, (uint8_t)(((uint64_t)v >> (k * 8)) & 255ULL));
    }
    return h;
}

static int parse_scale(const char *s) {
    int64_t acc = 0;
    int ok = (s != NULL && s[0] != '\0');
    for (size_t i = 0; ok && s[i] != '\0'; i++) {
        int b = (unsigned char)s[i] - 48;
        if (b >= 0 && b <= 9 && acc <= 1000000) {
            acc = acc * 10 + b;
        } else {
            ok = 0;
        }
    }
    return (ok && acc > 0 && acc <= 1000000) ? (int)acc : 1;
}

static void init_world(World *w) {
    memset(w, 0, sizeof(*w));
    int64_t rng = 135792468LL;
    for (int i = 0; i < N_DYN; i++) {
        int row = i / 16;
        int col = i % 16;
        rng = lcg_next(rng);
        double jx = (lcg_unit(rng) - 0.5) * 0.16;
        rng = lcg_next(rng);
        double jy = (lcg_unit(rng) - 0.5) * 0.14;
        rng = lcg_next(rng);
        double rv = 0.28 + lcg_unit(rng) * 0.14;
        rng = lcg_next(rng);
        double ivx = (lcg_unit(rng) - 0.5) * 2.8;
        rng = lcg_next(rng);
        double ivy = (lcg_unit(rng) - 0.5) * 1.6;
        rng = lcg_next(rng);
        double iom = (lcg_unit(rng) - 0.5) * 3.0;

        double mass = PI_VAL * rv * rv * 2.0;
        double inertia = 0.5 * mass * rv * rv;
        w->x[i] = 1.60 + (double)col * 0.66 + jx;
        w->y[i] = 0.38 + (double)row * 0.64 + jy;
        w->ang[i] = 0.0;
        w->vx[i] = ivx;
        w->vy[i] = ivy;
        w->om[i] = iom;
        w->rad[i] = rv;
        w->inv_m[i] = 1.0 / mass;
        w->inv_i[i] = 1.0 / inertia;
        w->order[i] = i;
    }

    for (int k = 0; k < N_STAT; k++) {
        int idx = N_DYN + k;
        double px = 0.0;
        double py = 0.0;
        if (k < 5) {
            px = 2.0 + (double)k * 2.5;
            py = 1.9;
        } else if (k < 11) {
            px = 1.25 + (double)(k - 5) * 2.3;
            py = 3.9;
        } else {
            px = 2.0 + (double)(k - 11) * 2.5;
            py = 5.9;
        }
        w->x[idx] = px;
        w->y[idx] = py;
        w->rad[idx] = 0.42;
        w->inv_m[idx] = 0.0;
        w->inv_i[idx] = 0.0;
        w->order[idx] = idx;
    }
}

static void integrate_vel(World *w, double gx) {
    for (int i = 0; i < N_DYN; i++) {
        w->vx[i] = (w->vx[i] + gx * DT) * LIN_DAMP;
        w->vy[i] = (w->vy[i] - GRAV * DT) * LIN_DAMP;
        w->om[i] = w->om[i] * ANG_DAMP;
    }
}

static void update_sap(World *w) {
    for (int i = 0; i < N_BODY; i++) {
        double r = w->rad[i];
        w->min_x[i] = w->x[i] - r;
        w->max_x[i] = w->x[i] + r;
        w->min_y[i] = w->y[i] - r;
        w->max_y[i] = w->y[i] + r;
    }
    for (int i = 1; i < N_BODY; i++) {
        int key = w->order[i];
        double kx = w->min_x[key];
        int j = i - 1;
        while (j >= 0 && w->min_x[w->order[j]] > kx) {
            w->order[j + 1] = w->order[j];
            w->sap_swaps++;
            j--;
        }
        w->order[j + 1] = key;
    }
}

static void add_contact(
    const World *w,
    Contacts *c,
    int a,
    int b,
    double nx,
    double ny,
    double rax,
    double ray,
    double rbx,
    double rby,
    double pen
) {
    if (c->n >= MAX_C) return;
    int k = c->n++;
    double ima = w->inv_m[a];
    double iia = w->inv_i[a];
    double imb = (b >= 0) ? w->inv_m[b] : 0.0;
    double iib = (b >= 0) ? w->inv_i[b] : 0.0;

    double rna = rax * ny - ray * nx;
    double rnb = rbx * ny - rby * nx;
    double kn = ima + imb + iia * rna * rna + iib * rnb * rnb;
    double eff_n = (kn > 1e-12) ? (1.0 / kn) : 0.0;

    double tx = 0.0 - ny;
    double ty = nx;
    double rta = rax * ty - ray * tx;
    double rtb = rbx * ty - rby * tx;
    double kt = ima + imb + iia * rta * rta + iib * rtb * rtb;
    double eff_t = (kt > 1e-12) ? (1.0 / kt) : 0.0;

    double vax = w->vx[a] - w->om[a] * ray;
    double vay = w->vy[a] + w->om[a] * rax;
    double vbx = (b >= 0) ? (w->vx[b] - w->om[b] * rby) : 0.0;
    double vby = (b >= 0) ? (w->vy[b] + w->om[b] * rbx) : 0.0;
    double vn = (vbx - vax) * nx + (vby - vay) * ny;

    double pos_pen = (pen > SLOP) ? (pen - SLOP) : 0.0;
    double b_pos = BAUMGARTE * INV_DT * pos_pen;
    double b_rest = (vn < 0.0 - REST_THRESH) ? ((0.0 - RESTITUTION) * vn) : 0.0;

    c->a[k] = a;
    c->b[k] = b;
    c->nx[k] = nx;
    c->ny[k] = ny;
    c->rax[k] = rax;
    c->ray[k] = ray;
    c->rbx[k] = rbx;
    c->rby[k] = rby;
    c->eff_n[k] = eff_n;
    c->eff_t[k] = eff_t;
    c->bias[k] = b_pos + b_rest;
    c->jn[k] = 0.0;
    c->jt[k] = 0.0;
}

static void detect_pairs(World *w, Contacts *c) {
    c->n = 0;
    for (int i = 0; i < N_BODY; i++) {
        int a = w->order[i];
        double ax1 = w->max_x[a];
        double ay0 = w->min_y[a];
        double ay1 = w->max_y[a];
        for (int j = i + 1; j < N_BODY; j++) {
            int b = w->order[j];
            if (w->min_x[b] > ax1) break;
            w->sap_pairs++;
            if (w->min_y[b] <= ay1 && w->max_y[b] >= ay0 &&
                (w->inv_m[a] > 0.0 || w->inv_m[b] > 0.0)) {
                double dx = w->x[b] - w->x[a];
                double dy = w->y[b] - w->y[a];
                double rsum = w->rad[a] + w->rad[b];
                double d2 = dx * dx + dy * dy;
                if (d2 < rsum * rsum) {
                    double dist = sqrt(d2);
                    double nx = (dist > 1e-9) ? (dx / dist) : 0.0;
                    double ny = (dist > 1e-9) ? (dy / dist) : 1.0;
                    double pen = rsum - dist;
                    double cx = w->x[a] + nx * (w->rad[a] - 0.5 * pen);
                    double cy = w->y[a] + ny * (w->rad[a] - 0.5 * pen);
                    add_contact(
                        w, c, a, b, nx, ny,
                        cx - w->x[a], cy - w->y[a],
                        cx - w->x[b], cy - w->y[b],
                        pen
                    );
                }
            }
        }
    }
}

static void detect_walls(const World *w, Contacts *c) {
    for (int a = 0; a < N_DYN; a++) {
        double r = w->rad[a];
        if (w->y[a] - r < 0.0) {
            add_contact(w, c, a, -1, 0.0, -1.0, 0.0, 0.0 - r, 0.0, 0.0, r - w->y[a]);
        }
        if (w->x[a] - r < 0.0) {
            add_contact(w, c, a, -1, -1.0, 0.0, 0.0 - r, 0.0, 0.0, 0.0, r - w->x[a]);
        }
        if (w->x[a] + r > ARENA_W) {
            add_contact(w, c, a, -1, 1.0, 0.0, r, 0.0, 0.0, 0.0, w->x[a] + r - ARENA_W);
        }
        if (w->y[a] + r > ARENA_H) {
            add_contact(w, c, a, -1, 0.0, 1.0, 0.0, r, 0.0, 0.0, w->y[a] + r - ARENA_H);
        }
    }
}

static void solve_contacts(World *w, Contacts *c) {
    for (int it = 0; it < SOLVER_ITERS; it++) {
        for (int k = 0; k < c->n; k++) {
            int a = c->a[k];
            int b = c->b[k];
            double nx = c->nx[k], ny = c->ny[k];
            double rax = c->rax[k], ray = c->ray[k];
            double rbx = c->rbx[k], rby = c->rby[k];
            double ima = w->inv_m[a], iia = w->inv_i[a];
            double imb = (b >= 0) ? w->inv_m[b] : 0.0;
            double iib = (b >= 0) ? w->inv_i[b] : 0.0;

            double vax = w->vx[a] - w->om[a] * ray;
            double vay = w->vy[a] + w->om[a] * rax;
            double vbx = (b >= 0) ? (w->vx[b] - w->om[b] * rby) : 0.0;
            double vby = (b >= 0) ? (w->vy[b] + w->om[b] * rbx) : 0.0;

            double vn = (vbx - vax) * nx + (vby - vay) * ny;
            double jn_old = c->jn[k];
            double jn_new = jn_old + c->eff_n[k] * (c->bias[k] - vn);
            if (jn_new < 0.0) jn_new = 0.0;
            double djn = jn_new - jn_old;
            c->jn[k] = jn_new;

            double px = djn * nx;
            double py = djn * ny;
            w->vx[a] -= ima * px;
            w->vy[a] -= ima * py;
            w->om[a] -= iia * (rax * py - ray * px);
            if (b >= 0) {
                w->vx[b] += imb * px;
                w->vy[b] += imb * py;
                w->om[b] += iib * (rbx * py - rby * px);
            }

            double tx = 0.0 - ny;
            double ty = nx;
            double vax2 = w->vx[a] - w->om[a] * ray;
            double vay2 = w->vy[a] + w->om[a] * rax;
            double vbx2 = (b >= 0) ? (w->vx[b] - w->om[b] * rby) : 0.0;
            double vby2 = (b >= 0) ? (w->vy[b] + w->om[b] * rbx) : 0.0;

            double vt = (vbx2 - vax2) * tx + (vby2 - vay2) * ty;
            double jt_old = c->jt[k];
            double max_f = MU * jn_new;
            double jt_new = clamp_f(jt_old - c->eff_t[k] * vt, 0.0 - max_f, max_f);
            double djt = jt_new - jt_old;
            c->jt[k] = jt_new;

            double fx = djt * tx;
            double fy = djt * ty;
            w->vx[a] -= ima * fx;
            w->vy[a] -= ima * fy;
            w->om[a] -= iia * (rax * fy - ray * fx);
            if (b >= 0) {
                w->vx[b] += imb * fx;
                w->vy[b] += imb * fy;
                w->om[b] += iib * (rbx * fy - rby * fx);
            }
        }
    }
    w->tot_contacts += (int64_t)c->n;
    for (int k = 0; k < c->n; k++) {
        w->tot_imp += c->jn[k];
    }
}

static void integrate_pos(World *w) {
    for (int i = 0; i < N_DYN; i++) {
        w->x[i] += w->vx[i] * DT;
        w->y[i] += w->vy[i] * DT;
        w->ang[i] += w->om[i] * DT;
    }
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_scale(argv[1]) : 1;
    int steps = 200 * scale;
    World w;
    Contacts c;
    init_world(&w);

    for (int s = 0; s < steps; s++) {
        double gx = SHAKE_AMP * wave((double)s * 0.0125);
        integrate_vel(&w, gx);
        update_sap(&w);
        detect_pairs(&w, &c);
        detect_walls(&w, &c);
        solve_contacts(&w, &c);
        integrate_pos(&w);
    }

    double ke = 0.0;
    double pe = 0.0;
    Hash64 h = {3421674724U, 2216829733U};
    for (int i = 0; i < N_DYN; i++) {
        double m = 1.0 / w.inv_m[i];
        double inertia = 1.0 / w.inv_i[i];
        ke += 0.5 * m * (w.vx[i] * w.vx[i] + w.vy[i] * w.vy[i]) + 0.5 * inertia * w.om[i] * w.om[i];
        pe += m * GRAV * w.y[i];
        h = fnv64_i64(h, round_i64(w.x[i] * 100000.0));
        h = fnv64_i64(h, round_i64(w.y[i] * 100000.0));
        h = fnv64_i64(h, round_i64(w.ang[i] * 10000.0));
    }

    int64_t imp_e4 = round_i64(w.tot_imp * 10000.0);
    int64_t ke_e6 = round_i64(ke * 1000000.0);
    int64_t pe_e6 = round_i64(pe * 1000000.0);
    printf(
        "physics_rigid_body_impulse scale=%d bodies=%d dyn=%d steps=%d iters=%d\n",
        scale, N_BODY, N_DYN, steps, SOLVER_ITERS
    );
    printf(
        "result sap_swaps=%lld sap_pairs=%lld contacts=%lld imp_e4=%lld ke_e6=%lld pe_e6=%lld state_fnv64=%08x%08x\n",
        (long long)w.sap_swaps,
        (long long)w.sap_pairs,
        (long long)w.tot_contacts,
        (long long)imp_e4,
        (long long)ke_e6,
        (long long)pe_e6,
        h.hi,
        h.lo
    );
    return 0;
}
