/*
 * Deterministic 2D Rigid-Body Physics Engine Benchmark
 * (Axis-Aligned SAP Broadphase + Circle-Circle / Circle-AABB Manifolds
 *  + Baumgarte Stabilization + Sequential Impulse Coulomb Friction & Restitution)
 *
 * ISO C99 reference implementation for bit-identical parity with Pure-Zed.
 * Compile: gcc -O3 -march=native -ffp-contract=off -Wall -Wextra -Werror rigid2d_impulse.c -lm
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define N_BODIES 96
#define N_BOXES 8
#define MAX_CONTACTS 1024
#define SOLVER_ITERS 10
#define STEPS_PER_SCALE 40

#define DT (1.0 / 60.0)
#define GRAVITY (-9.81)
#define BAUM_BETA 0.22
#define PEN_SLOP 0.005
#define RESTITUTION 0.25
#define REST_THRESH (-0.5)
#define FRICTION_MU 0.42
#define FNV64_OFFSET UINT64_C(0xcbf29ce484222325)
#define FNV64_PRIME UINT64_C(0x100000001b3)

typedef struct {
    double x0[N_BOXES];
    double y0[N_BOXES];
    double x1[N_BOXES];
    double y1[N_BOXES];
} StaticBoxes;

typedef struct {
    double rad[N_BODIES];
    double inv_m[N_BODIES];
    double inv_i[N_BODIES];
    double px[N_BODIES];
    double py[N_BODIES];
    double theta[N_BODIES];
    double vx[N_BODIES];
    double vy[N_BODIES];
    double omega[N_BODIES];
    double min_x[N_BODIES];
    double max_x[N_BODIES];
    int sap_ord[N_BODIES];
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

static int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5);
}

static uint32_t lcg_next(uint32_t s) {
    return (uint32_t)((uint64_t)s * UINT64_C(1664525) + UINT64_C(1013904223));
}

static double clamp_f64(double v, double lo, double hi) {
    if (v < lo) {
        return lo;
    }
    if (v > hi) {
        return hi;
    }
    return v;
}

static uint64_t fnv64_u32(uint64_t h, uint32_t v) {
    for (int k = 0; k < 4; k++) {
        h ^= (uint64_t)((v >> (k * 8)) & 0xFFu);
        h *= FNV64_PRIME;
    }
    return h;
}

static uint64_t fnv64_f64(uint64_t h, double x) {
    uint64_t bits = 0;
    if (x != 0.0) {
        memcpy(&bits, &x, sizeof(bits));
    }
    h = fnv64_u32(h, (uint32_t)(bits & UINT64_C(0xFFFFFFFF)));
    h = fnv64_u32(h, (uint32_t)(bits >> 32));
    return h;
}

static int parse_pos_int(const char *s, int def_val) {
    if (s == NULL || s[0] == '\0') {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9') {
            return def_val;
        }
        acc = acc * 10 + (int64_t)(s[i] - '0');
        if (acc > 1000000) {
            return def_val;
        }
    }
    return (acc > 0) ? (int)acc : def_val;
}

static void init_boxes(StaticBoxes *bx) {
    const double x0s[N_BOXES] = {0.0, 0.0, -1.0, 24.0, 2.0, 15.0, 11.4, 8.0};
    const double y0s[N_BOXES] = {-1.0, 20.0, 0.0, 0.0, 5.5, 5.5, 0.0, 11.2};
    const double x1s[N_BOXES] = {24.0, 24.0, 0.0, 25.0, 9.0, 22.0, 12.6, 16.0};
    const double y1s[N_BOXES] = {0.0, 21.0, 20.0, 20.0, 6.3, 6.3, 4.2, 12.0};
    for (int i = 0; i < N_BOXES; i++) {
        bx->x0[i] = x0s[i];
        bx->y0[i] = y0s[i];
        bx->x1[i] = x1s[i];
        bx->y1[i] = y1s[i];
    }
}

static void init_world(World *w) {
    uint32_t rng = 0x5EED1234u;
    for (int i = 0; i < N_BODIES; i++) {
        rng = lcg_next(rng);
        double u0 = (double)(rng & 0xFFFFu) * (1.0 / 65536.0);
        rng = lcg_next(rng);
        double u1 = (double)(rng & 0xFFFFu) * (1.0 / 65536.0);
        double r = 0.36 + 0.14 * u0;
        double m = 2.0 * r * r;
        double inertia = 0.5 * m * r * r;
        double x = 0.0;
        double y = 0.0;
        double vx = (u1 - 0.5) * 0.8;
        double vy = 0.0;
        if (i < 24) {
            int col = i % 6;
            int row = i / 6;
            x = 2.6 + (double)col * 1.12 + (double)(row % 2) * 0.28 + (u0 - 0.5) * 0.04;
            y = 0.52 + (double)row * 1.04;
        } else if (i < 48) {
            int k = i - 24;
            int col = k % 6;
            int row = k / 6;
            x = 15.2 + (double)col * 1.12 + (double)(row % 2) * 0.28 + (u0 - 0.5) * 0.04;
            y = 0.52 + (double)row * 1.04;
        } else if (i < 72) {
            int k = i - 48;
            int col = k % 6;
            int row = k / 6;
            x = 2.6 + (double)col * 1.10 + (double)(row % 2) * 0.22;
            y = 6.82 + (double)row * 1.04;
        } else {
            int k = i - 72;
            int col = k % 8;
            int row = k / 8;
            x = 4.2 + (double)col * 2.15 + (u0 - 0.5) * 0.12;
            y = 13.0 + (double)row * 1.45;
            vx = (u1 - 0.5) * 3.5;
            vy = -2.2 - u0 * 1.8;
        }
        w->rad[i] = r;
        w->inv_m[i] = 1.0 / m;
        w->inv_i[i] = 1.0 / inertia;
        w->px[i] = x;
        w->py[i] = y;
        w->theta[i] = 0.0;
        w->vx[i] = vx;
        w->vy[i] = vy;
        w->omega[i] = (u0 - 0.5) * 1.2;
        w->min_x[i] = x - r;
        w->max_x[i] = x + r;
        w->sap_ord[i] = i;
    }
}

static void integrate_forces(World *w) {
    for (int i = 0; i < N_BODIES; i++) {
        w->vy[i] = w->vy[i] + GRAVITY * DT;
        w->min_x[i] = w->px[i] - w->rad[i];
        w->max_x[i] = w->px[i] + w->rad[i];
    }
}

static void sap_sort(World *w) {
    for (int i = 1; i < N_BODIES; i++) {
        int key = w->sap_ord[i];
        double kx = w->min_x[key];
        int j = i - 1;
        while (j >= 0) {
            int oj = w->sap_ord[j];
            double ox = w->min_x[oj];
            if (ox > kx || (ox == kx && oj > key)) {
                w->sap_ord[j + 1] = oj;
                j--;
            } else {
                break;
            }
        }
        w->sap_ord[j + 1] = key;
    }
}

static void add_contact(
    const World *w,
    Contacts *cs,
    int a,
    int b,
    double nx,
    double ny,
    double pen
) {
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
    double inv_kn = inv_ma + inv_mb;
    double inv_kt = inv_kn + inv_ia * ra * ra + inv_ib * rb * rb;
    double pen_corr = (pen > PEN_SLOP) ? (pen - PEN_SLOP) : 0.0;
    double baum = -(BAUM_BETA / DT) * pen_corr;
    double rest = (vn0 < REST_THRESH) ? (RESTITUTION * vn0) : 0.0;
    cs->a[c] = a;
    cs->b[c] = b;
    cs->nx[c] = nx;
    cs->ny[c] = ny;
    cs->kn[c] = 1.0 / inv_kn;
    cs->kt[c] = 1.0 / inv_kt;
    cs->bias[c] = baum + rest;
    cs->jn[c] = 0.0;
    cs->jt[c] = 0.0;
    cs->count = c + 1;
}

static int gen_circle_contacts(const World *w, Contacts *cs) {
    int sap_pairs = 0;
    for (int i = 0; i < N_BODIES; i++) {
        int a = w->sap_ord[i];
        double max_xa = w->max_x[a];
        double pxa = w->px[a];
        double pya = w->py[a];
        double ra = w->rad[a];
        for (int j = i + 1; j < N_BODIES; j++) {
            int b = w->sap_ord[j];
            if (w->min_x[b] > max_xa) {
                break;
            }
            double rsum = ra + w->rad[b];
            double dy = w->py[b] - pya;
            if (dy < -rsum || dy > rsum) {
                continue;
            }
            sap_pairs++;
            double dx = w->px[b] - pxa;
            double d2 = dx * dx + dy * dy;
            if (d2 < rsum * rsum) {
                double nx = 1.0;
                double ny = 0.0;
                double pen = rsum;
                if (d2 > 1.0e-12) {
                    double dist = sqrt(d2);
                    nx = dx / dist;
                    ny = dy / dist;
                    pen = rsum - dist;
                }
                add_contact(w, cs, a, b, nx, ny, pen);
            }
        }
    }
    return sap_pairs;
}

static void gen_box_contacts(const World *w, const StaticBoxes *bx, Contacts *cs) {
    for (int i = 0; i < N_BODIES; i++) {
        double px = w->px[i];
        double py = w->py[i];
        double r = w->rad[i];
        double r2 = r * r;
        for (int k = 0; k < N_BOXES; k++) {
            double x0 = bx->x0[k];
            double y0 = bx->y0[k];
            double x1 = bx->x1[k];
            double y1 = bx->y1[k];
            if (px + r < x0 || px - r > x1 || py + r < y0 || py - r > y1) {
                continue;
            }
            double cx = clamp_f64(px, x0, x1);
            double cy = clamp_f64(py, y0, y1);
            double dx = px - cx;
            double dy = py - cy;
            double d2 = dx * dx + dy * dy;
            if (d2 < r2) {
                double nx = 0.0;
                double ny = -1.0;
                double pen = r;
                if (d2 > 1.0e-12) {
                    double dist = sqrt(d2);
                    nx = -dx / dist;
                    ny = -dy / dist;
                    pen = r - dist;
                } else {
                    double dl = px - x0;
                    double dr = x1 - px;
                    double db = py - y0;
                    double dt = y1 - py;
                    double md = dl;
                    nx = 1.0;
                    ny = 0.0;
                    if (dr < md) {
                        md = dr;
                        nx = -1.0;
                        ny = 0.0;
                    }
                    if (db < md) {
                        md = db;
                        nx = 0.0;
                        ny = 1.0;
                    }
                    if (dt < md) {
                        md = dt;
                        nx = 0.0;
                        ny = -1.0;
                    }
                    pen = r + md;
                }
                add_contact(w, cs, i, -1, nx, ny, pen);
            }
        }
    }
}

static void solve_impulses(World *w, Contacts *cs) {
    for (int iter = 0; iter < SOLVER_ITERS; iter++) {
        for (int c = 0; c < cs->count; c++) {
            int a = cs->a[c];
            int b = cs->b[c];
            double nx = cs->nx[c];
            double ny = cs->ny[c];
            double tx = -ny;
            double ty = nx;
            double inv_ma = w->inv_m[a];
            double inv_ia = w->inv_i[a];
            double ra = w->rad[a];
            double inv_mb = (b >= 0) ? w->inv_m[b] : 0.0;
            double inv_ib = (b >= 0) ? w->inv_i[b] : 0.0;
            double rb = (b >= 0) ? w->rad[b] : 0.0;

            double vxa = w->vx[a];
            double vya = w->vy[a];
            double oma = w->omega[a];
            double vxb = (b >= 0) ? w->vx[b] : 0.0;
            double vyb = (b >= 0) ? w->vy[b] : 0.0;
            double omb = (b >= 0) ? w->omega[b] : 0.0;

            double vn = (vxb - vxa) * nx + (vyb - vya) * ny;
            double djn = -cs->kn[c] * (vn + cs->bias[c]);
            double jn_old = cs->jn[c];
            double jn_new = jn_old + djn;
            if (jn_new < 0.0) {
                jn_new = 0.0;
            }
            double djna = jn_new - jn_old;
            cs->jn[c] = jn_new;

            vxa = vxa - djna * inv_ma * nx;
            vya = vya - djna * inv_ma * ny;
            if (b >= 0) {
                vxb = vxb + djna * inv_mb * nx;
                vyb = vyb + djna * inv_mb * ny;
            }

            double vt = (vxb - vxa) * tx + (vyb - vya) * ty - oma * ra - omb * rb;
            double djt = -cs->kt[c] * vt;
            double max_jt = FRICTION_MU * jn_new;
            double jt_old = cs->jt[c];
            double jt_new = clamp_f64(jt_old + djt, -max_jt, max_jt);
            double djta = jt_new - jt_old;
            cs->jt[c] = jt_new;

            w->vx[a] = vxa - djta * inv_ma * tx;
            w->vy[a] = vya - djta * inv_ma * ty;
            w->omega[a] = oma - djta * ra * inv_ia;
            if (b >= 0) {
                w->vx[b] = vxb + djta * inv_mb * tx;
                w->vy[b] = vyb + djta * inv_mb * ty;
                w->omega[b] = omb - djta * rb * inv_ib;
            }
        }
    }
}

static void integrate_positions(World *w) {
    for (int i = 0; i < N_BODIES; i++) {
        w->px[i] = w->px[i] + w->vx[i] * DT;
        w->py[i] = w->py[i] + w->vy[i] * DT;
        w->theta[i] = w->theta[i] + w->omega[i] * DT;
    }
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int steps = scale * STEPS_PER_SCALE;
    StaticBoxes bx;
    World w;
    Contacts cs;
    init_boxes(&bx);
    init_world(&w);

    int64_t total_sap = 0;
    int64_t total_contacts = 0;
    int last_contacts = 0;

    for (int step = 0; step < steps; step++) {
        integrate_forces(&w);
        sap_sort(&w);
        cs.count = 0;
        total_sap += (int64_t)gen_circle_contacts(&w, &cs);
        gen_box_contacts(&w, &bx, &cs);
        solve_impulses(&w, &cs);
        integrate_positions(&w);
        total_contacts += (int64_t)cs.count;
        last_contacts = cs.count;
    }

    double ke_lin = 0.0;
    double ke_rot = 0.0;
    double pe = 0.0;
    uint64_t h = FNV64_OFFSET;
    h = fnv64_u32(h, (uint32_t)(total_sap & UINT64_C(0xFFFFFFFF)));
    h = fnv64_u32(h, (uint32_t)(total_contacts & UINT64_C(0xFFFFFFFF)));
    h = fnv64_u32(h, (uint32_t)last_contacts);
    for (int i = 0; i < N_BODIES; i++) {
        double m = 1.0 / w.inv_m[i];
        double inertia = 1.0 / w.inv_i[i];
        ke_lin = ke_lin + 0.5 * m * (w.vx[i] * w.vx[i] + w.vy[i] * w.vy[i]);
        ke_rot = ke_rot + 0.5 * inertia * (w.omega[i] * w.omega[i]);
        pe = pe + m * 9.81 * w.py[i];
        h = fnv64_f64(h, w.px[i]);
        h = fnv64_f64(h, w.py[i]);
        h = fnv64_f64(h, w.theta[i]);
        h = fnv64_f64(h, w.vx[i]);
        h = fnv64_f64(h, w.vy[i]);
        h = fnv64_f64(h, w.omega[i]);
    }
    double total_e = ke_lin + ke_rot + pe;
    h = fnv64_f64(fnv64_f64(fnv64_f64(fnv64_f64(h, ke_lin), ke_rot), pe), total_e);

    printf("rigid2d_impulse scale=%d bodies=%d boxes=%d steps=%d iters=%d\n",
           scale, N_BODIES, N_BOXES, steps, SOLVER_ITERS);
    printf("contacts sap_pairs=%lld total=%lld final=%d\n",
           (long long)total_sap, (long long)total_contacts, last_contacts);
    printf("energy ke_lin_e6=%lld ke_rot_e6=%lld pe_e6=%lld total_e6=%lld\n",
           (long long)round_i64(ke_lin * 1.0e6),
           (long long)round_i64(ke_rot * 1.0e6),
           (long long)round_i64(pe * 1.0e6),
           (long long)round_i64(total_e * 1.0e6));
    printf("checksum state_fnv64=%016llx\n", (unsigned long long)h);
    return 0;
}
