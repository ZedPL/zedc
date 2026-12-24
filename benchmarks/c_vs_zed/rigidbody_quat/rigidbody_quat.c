/*
 * 3D Quaternionic Rigid-Body Physics Engine Benchmark (C99 Reference).
 *
 * Simulates 96 rigid spheres in a bounded 3D arena over N * 32 fixed-dt timesteps:
 *   - Symplectic Euler velocity/position integration with linear & angular damping
 *   - Exact Hamilton quaternion derivative q' = normalize(q + 0.5*dt*omega*q) (hardware sqrt only)
 *   - Sweep-and-Prune (SAP) broadphase AABB sweep + narrowphase sphere-sphere & sphere-plane contacts
 *   - 4-iteration Gauss-Seidel sequential impulse solver with restitution, isotropic 2D Coulomb
 *     tangent friction (linear + angular torque coupling), and Baumgarte positional correction
 *   - Deterministic contacts, linear+angular KE (e6), max quaternion drift (e9), COM (e6), and
 *     64-bit FNV-1a digest.
 *
 * Build: gcc -std=c99 -O3 -march=native -ffp-contract=off -Wall -Wextra -Werror rigidbody_quat.c -lm
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define NUM_BODIES 96
#define STATIC_BODY 96
#define BASE_STEPS 32
#define SOLVER_ITERS 4
#define MAX_CONTACTS 1024
#define BODY_STRIDE 16
#define AABB_STRIDE 6
#define CDAT_STRIDE 16

static const double DT = 0.0078125;
static const double HALF_DT = 0.00390625;
static const double INV_DT = 128.0;
static const double GRAV_Y = -9.8125;
static const double LIN_DAMP = 0.9990234375;
static const double ANG_DAMP = 0.998046875;
static const double RESTITUTION = 0.875;
static const double REST_THRESH = 0.25;
static const double MU_FRIC = 0.375;
static const double BAUM_BETA = 0.1875;
static const double BAUM_SLOP = 0.0078125;
static const double ARENA_X = 2.4375;
static const double ARENA_Z = 1.625;
static const double ARENA_Y_MIN = 0.0;
static const double ARENA_Y_MAX = 3.3125;
static const double EPS_D2 = 1.0 / 1099511627776.0;

static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

static inline int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) & 2147483647LL;
}

static inline double lcg_sym(int64_t s) {
    int64_t bits = (s >> 16) & 4095LL;
    return ((double)bits - 2048.0) * (1.0 / 2048.0);
}

static inline double body_mass(int i) {
    return 0.75 + 0.25 * (double)(i % 4);
}

static inline int64_t round_i64(double x) {
    double adj = (x >= 0.0) ? (x + 0.5) : (x - 0.5);
    return (int64_t)adj;
}

static inline uint64_t fnv64_byte(uint64_t h, uint32_t b) {
    return (h ^ (uint64_t)(b & 0xFFu)) * FNV64_PRIME;
}

static inline uint64_t fnv64_i64(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h = fnv64_byte(h, (uint32_t)((u >> (k * 8)) & 0xFFu));
    }
    return h;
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

static void init_bodies(double *bodies, int *order) {
    int64_t rng = 135792468LL;
    double i_coeff = 2.0 / 5.0;
    for (int i = 0; i < NUM_BODIES; i++) {
        int ix = i % 6;
        int iz = (i / 6) % 4;
        int iy = i / 24;
        int64_t r1 = lcg_next(rng);
        int64_t r2 = lcg_next(r1);
        int64_t r3 = lcg_next(r2);
        int64_t r4 = lcg_next(r3);
        int64_t r5 = lcg_next(r4);
        int64_t r6 = lcg_next(r5);
        int64_t r7 = lcg_next(r6);
        int64_t r8 = lcg_next(r7);
        int64_t r9 = lcg_next(r8);
        int64_t r10 = lcg_next(r9);
        int64_t r11 = lcg_next(r10);
        int64_t r12 = lcg_next(r11);
        rng = r12;

        double px = ((double)ix - 2.5) * 0.78125 + 0.03125 * lcg_sym(r1);
        double py = 0.40625 + (double)iy * 0.78125 + 0.03125 * lcg_sym(r2);
        double pz = ((double)iz - 1.5) * 0.78125 + 0.03125 * lcg_sym(r3);

        double vx = (0.0 - 0.75 * pz) + 2.5 * lcg_sym(r4);
        double vy = -0.5 + 2.0 * lcg_sym(r5);
        double vz = 0.75 * px + 2.5 * lcg_sym(r6);

        double wx = 4.0 * lcg_sym(r7);
        double wy = 4.0 * lcg_sym(r8);
        double wz = 4.0 * lcg_sym(r9);

        double qw0 = 1.0;
        double qx0 = 0.5 * lcg_sym(r10);
        double qy0 = 0.5 * lcg_sym(r11);
        double qz0 = 0.5 * lcg_sym(r12);
        double inv_q = 1.0 / sqrt(qw0 * qw0 + qx0 * qx0 + qy0 * qy0 + qz0 * qz0);

        double rad = 0.375 + 0.03125 * (double)((i + iy) % 4);
        double mass = body_mass(i);
        double inv_m = 1.0 / mass;
        double inv_i = 1.0 / (i_coeff * mass * rad * rad);

        int o = i * BODY_STRIDE;
        bodies[o + 0] = px;
        bodies[o + 1] = py;
        bodies[o + 2] = pz;
        bodies[o + 3] = vx;
        bodies[o + 4] = vy;
        bodies[o + 5] = vz;
        bodies[o + 6] = wx;
        bodies[o + 7] = wy;
        bodies[o + 8] = wz;
        bodies[o + 9] = qw0 * inv_q;
        bodies[o + 10] = qx0 * inv_q;
        bodies[o + 11] = qy0 * inv_q;
        bodies[o + 12] = qz0 * inv_q;
        bodies[o + 13] = rad;
        bodies[o + 14] = inv_m;
        bodies[o + 15] = inv_i;
        order[i] = i;
    }
}

static void apply_forces(double *bodies) {
    for (int i = 0; i < NUM_BODIES; i++) {
        int o = i * BODY_STRIDE;
        bodies[o + 3] = bodies[o + 3] * LIN_DAMP;
        bodies[o + 4] = (bodies[o + 4] + DT * GRAV_Y) * LIN_DAMP;
        bodies[o + 5] = bodies[o + 5] * LIN_DAMP;
        bodies[o + 6] = bodies[o + 6] * ANG_DAMP;
        bodies[o + 7] = bodies[o + 7] * ANG_DAMP;
        bodies[o + 8] = bodies[o + 8] * ANG_DAMP;
    }
}

static void update_aabbs(const double *bodies, double *aabb) {
    for (int i = 0; i < NUM_BODIES; i++) {
        int bo = i * BODY_STRIDE;
        int ao = i * AABB_STRIDE;
        double px = bodies[bo + 0];
        double py = bodies[bo + 1];
        double pz = bodies[bo + 2];
        double r = bodies[bo + 13];
        aabb[ao + 0] = px - r;
        aabb[ao + 1] = px + r;
        aabb[ao + 2] = py - r;
        aabb[ao + 3] = py + r;
        aabb[ao + 4] = pz - r;
        aabb[ao + 5] = pz + r;
    }
}

static void sap_sort(const double *aabb, int *order) {
    for (int i = 1; i < NUM_BODIES; i++) {
        int key = order[i];
        double key_x = aabb[key * AABB_STRIDE];
        int j = i - 1;
        while (j >= 0) {
            int cur = order[j];
            double cur_x = aabb[cur * AABB_STRIDE];
            if (cur_x > key_x || (cur_x == key_x && cur > key)) {
                order[j + 1] = cur;
                j--;
            } else {
                break;
            }
        }
        order[j + 1] = key;
    }
}

static int emit_contact(const double *bodies, int *c_idx, double *c_dat, int cnt,
                        int a, int b, double nx, double ny, double nz, double pen) {
    if (cnt >= MAX_CONTACTS) {
        return cnt;
    }
    int ao = a * BODY_STRIDE;
    double vax = bodies[ao + 3];
    double vay = bodies[ao + 4];
    double vaz = bodies[ao + 5];
    double wax = bodies[ao + 6];
    double way = bodies[ao + 7];
    double waz = bodies[ao + 8];
    double ra = bodies[ao + 13];
    double ima = bodies[ao + 14];
    double iia = bodies[ao + 15];

    int bo = b * BODY_STRIDE;
    double vbx = bodies[bo + 3];
    double vby = bodies[bo + 4];
    double vbz = bodies[bo + 5];
    double wbx = bodies[bo + 6];
    double wby = bodies[bo + 7];
    double wbz = bodies[bo + 8];
    double rb = bodies[bo + 13];
    double imb = bodies[bo + 14];
    double iib = bodies[bo + 15];

    int use_x = fabs(nx) < 0.625;
    double itl = 1.0 / sqrt(use_x ? (ny * ny + nz * nz) : (nx * nx + ny * ny));
    double t1x = use_x ? 0.0 : ((0.0 - ny) * itl);
    double t1y = (use_x ? (0.0 - nz) : nx) * itl;
    double t1z = use_x ? (ny * itl) : 0.0;
    double t2x = ny * t1z - nz * t1y;
    double t2y = nz * t1x - nx * t1z;
    double t2z = nx * t1y - ny * t1x;

    double rax = nx * ra, ray = ny * ra, raz = nz * ra;
    double rbx = (0.0 - nx) * rb, rby = (0.0 - ny) * rb, rbz = (0.0 - nz) * rb;

    double vcax = vax + (way * raz - waz * ray);
    double vcay = vay + (waz * rax - wax * raz);
    double vcaz = vaz + (wax * ray - way * rax);
    double vcbx = vbx + (wby * rbz - wbz * rby);
    double vcby = vby + (wbz * rbx - wbx * rbz);
    double vcbz = vbz + (wbx * rby - wby * rbx);
    double vn0 = (vcbx - vcax) * nx + (vcby - vcay) * ny + (vcbz - vcaz) * nz;

    double pen_ex = (pen > BAUM_SLOP) ? (pen - BAUM_SLOP) : 0.0;
    double baum = (BAUM_BETA * INV_DT) * pen_ex;
    double rest = (vn0 < (0.0 - REST_THRESH)) ? ((0.0 - RESTITUTION) * vn0) : 0.0;
    double bias = (baum > rest) ? baum : rest;

    double kn = 1.0 / (ima + imb);
    double rta_x = ray * t1z - raz * t1y;
    double rta_y = raz * t1x - rax * t1z;
    double rta_z = rax * t1y - ray * t1x;
    double rtb_x = rby * t1z - rbz * t1y;
    double rtb_y = rbz * t1x - rbx * t1z;
    double rtb_z = rbx * t1y - rby * t1x;
    double inv_kt = ima + imb
        + iia * (rta_x * rta_x + rta_y * rta_y + rta_z * rta_z)
        + iib * (rtb_x * rtb_x + rtb_y * rtb_y + rtb_z * rtb_z);
    double kt = 1.0 / inv_kt;

    c_idx[cnt * 2 + 0] = a;
    c_idx[cnt * 2 + 1] = b;
    int co = cnt * CDAT_STRIDE;
    c_dat[co + 0] = nx;
    c_dat[co + 1] = ny;
    c_dat[co + 2] = nz;
    c_dat[co + 3] = t1x;
    c_dat[co + 4] = t1y;
    c_dat[co + 5] = t1z;
    c_dat[co + 6] = t2x;
    c_dat[co + 7] = t2y;
    c_dat[co + 8] = t2z;
    c_dat[co + 9] = bias;
    c_dat[co + 10] = kn;
    c_dat[co + 11] = kt;
    c_dat[co + 12] = 0.0;
    c_dat[co + 13] = 0.0;
    c_dat[co + 14] = 0.0;
    c_dat[co + 15] = pen;
    return cnt + 1;
}

static int generate_sphere_contacts(const double *bodies, const double *aabb,
                                    const int *order, int *c_idx, double *c_dat) {
    int cnt = 0;
    for (int s = 0; s < NUM_BODIES; s++) {
        int a = order[s];
        int aa = a * AABB_STRIDE;
        double ax_max = aabb[aa + 1];
        double ay_min = aabb[aa + 2];
        double ay_max = aabb[aa + 3];
        double az_min = aabb[aa + 4];
        double az_max = aabb[aa + 5];
        int ao = a * BODY_STRIDE;
        double pax = bodies[ao + 0];
        double pay = bodies[ao + 1];
        double paz = bodies[ao + 2];
        double ra = bodies[ao + 13];
        for (int t = s + 1; t < NUM_BODIES; t++) {
            int b = order[t];
            int ba = b * AABB_STRIDE;
            if (aabb[ba + 0] > ax_max) {
                break;
            }
            if (ay_min <= aabb[ba + 3] && ay_max >= aabb[ba + 2]
                && az_min <= aabb[ba + 5] && az_max >= aabb[ba + 4]) {
                int bo = b * BODY_STRIDE;
                double dx = bodies[bo + 0] - pax;
                double dy = bodies[bo + 1] - pay;
                double dz = bodies[bo + 2] - paz;
                double r_sum = ra + bodies[bo + 13];
                double d2 = dx * dx + dy * dy + dz * dz;
                if (d2 < r_sum * r_sum) {
                    if (d2 > EPS_D2) {
                        double dist = sqrt(d2);
                        double inv_d = 1.0 / dist;
                        cnt = emit_contact(bodies, c_idx, c_dat, cnt, a, b,
                                           dx * inv_d, dy * inv_d, dz * inv_d, r_sum - dist);
                    } else {
                        cnt = emit_contact(bodies, c_idx, c_dat, cnt, a, b,
                                           0.0, 1.0, 0.0, r_sum);
                    }
                }
            }
        }
    }
    return cnt;
}

static int generate_plane_contacts(const double *bodies, int *c_idx, double *c_dat, int cnt) {
    for (int i = 0; i < NUM_BODIES; i++) {
        int o = i * BODY_STRIDE;
        double px = bodies[o + 0];
        double py = bodies[o + 1];
        double pz = bodies[o + 2];
        double r = bodies[o + 13];
        double p0 = (ARENA_Y_MIN + r) - py;
        if (p0 > 0.0) {
            cnt = emit_contact(bodies, c_idx, c_dat, cnt, i, STATIC_BODY, 0.0, -1.0, 0.0, p0);
        }
        double p1 = (py + r) - ARENA_Y_MAX;
        if (p1 > 0.0) {
            cnt = emit_contact(bodies, c_idx, c_dat, cnt, i, STATIC_BODY, 0.0, 1.0, 0.0, p1);
        }
        double p2 = ((0.0 - ARENA_X) + r) - px;
        if (p2 > 0.0) {
            cnt = emit_contact(bodies, c_idx, c_dat, cnt, i, STATIC_BODY, -1.0, 0.0, 0.0, p2);
        }
        double p3 = (px + r) - ARENA_X;
        if (p3 > 0.0) {
            cnt = emit_contact(bodies, c_idx, c_dat, cnt, i, STATIC_BODY, 1.0, 0.0, 0.0, p3);
        }
        double p4 = ((0.0 - ARENA_Z) + r) - pz;
        if (p4 > 0.0) {
            cnt = emit_contact(bodies, c_idx, c_dat, cnt, i, STATIC_BODY, 0.0, 0.0, -1.0, p4);
        }
        double p5 = (pz + r) - ARENA_Z;
        if (p5 > 0.0) {
            cnt = emit_contact(bodies, c_idx, c_dat, cnt, i, STATIC_BODY, 0.0, 0.0, 1.0, p5);
        }
    }
    return cnt;
}

static void solve_one_contact(double *bodies, double *c_dat, int a, int b, int co) {
    double nx = c_dat[co + 0];
    double ny = c_dat[co + 1];
    double nz = c_dat[co + 2];
    double t1x = c_dat[co + 3];
    double t1y = c_dat[co + 4];
    double t1z = c_dat[co + 5];
    double t2x = c_dat[co + 6];
    double t2y = c_dat[co + 7];
    double t2z = c_dat[co + 8];
    double bias = c_dat[co + 9];
    double kn = c_dat[co + 10];
    double kt = c_dat[co + 11];
    double jn = c_dat[co + 12];
    double jt1 = c_dat[co + 13];
    double jt2 = c_dat[co + 14];

    int ao = a * BODY_STRIDE;
    double vax = bodies[ao + 3];
    double vay = bodies[ao + 4];
    double vaz = bodies[ao + 5];
    double wax = bodies[ao + 6];
    double way = bodies[ao + 7];
    double waz = bodies[ao + 8];
    double ra = bodies[ao + 13];
    double ima = bodies[ao + 14];
    double iia = bodies[ao + 15];

    int bo = b * BODY_STRIDE;
    double vbx = bodies[bo + 3];
    double vby = bodies[bo + 4];
    double vbz = bodies[bo + 5];
    double wbx = bodies[bo + 6];
    double wby = bodies[bo + 7];
    double wbz = bodies[bo + 8];
    double rb = bodies[bo + 13];
    double imb = bodies[bo + 14];
    double iib = bodies[bo + 15];

    double rax = nx * ra, ray = ny * ra, raz = nz * ra;
    double rbx = (0.0 - nx) * rb, rby = (0.0 - ny) * rb, rbz = (0.0 - nz) * rb;

    double vrx = (vbx + (wby * rbz - wbz * rby)) - (vax + (way * raz - waz * ray));
    double vry = (vby + (wbz * rbx - wbx * rbz)) - (vay + (waz * rax - wax * raz));
    double vrz = (vbz + (wbx * rby - wby * rbx)) - (vaz + (wax * ray - way * rax));

    double vn = vrx * nx + vry * ny + vrz * nz;
    double jn_cand = jn + (bias - vn) * kn;
    double jn_new = (jn_cand > 0.0) ? jn_cand : 0.0;
    double djn = jn_new - jn;

    double vax1 = vax - (ima * djn) * nx;
    double vay1 = vay - (ima * djn) * ny;
    double vaz1 = vaz - (ima * djn) * nz;
    double vbx1 = vbx + (imb * djn) * nx;
    double vby1 = vby + (imb * djn) * ny;
    double vbz1 = vbz + (imb * djn) * nz;

    double vt1 = vrx * t1x + vry * t1y + vrz * t1z;
    double vt2 = vrx * t2x + vry * t2y + vrz * t2z;
    double c1 = jt1 - vt1 * kt;
    double c2 = jt2 - vt2 * kt;
    double max_f = MU_FRIC * jn_new;
    double mag2 = c1 * c1 + c2 * c2;
    double fsc = (mag2 > max_f * max_f) ? ((mag2 > EPS_D2) ? (max_f / sqrt(mag2)) : 0.0) : 1.0;
    double jt1_new = c1 * fsc;
    double jt2_new = c2 * fsc;
    double djt1 = jt1_new - jt1;
    double djt2 = jt2_new - jt2;
    double jx = djt1 * t1x + djt2 * t2x;
    double jy = djt1 * t1y + djt2 * t2y;
    double jz = djt1 * t1z + djt2 * t2z;

    bodies[ao + 3] = vax1 - ima * jx;
    bodies[ao + 4] = vay1 - ima * jy;
    bodies[ao + 5] = vaz1 - ima * jz;
    bodies[ao + 6] = wax - iia * (ray * jz - raz * jy);
    bodies[ao + 7] = way - iia * (raz * jx - rax * jz);
    bodies[ao + 8] = waz - iia * (rax * jy - ray * jx);
    if (b < NUM_BODIES) {
        bodies[bo + 3] = vbx1 + imb * jx;
        bodies[bo + 4] = vby1 + imb * jy;
        bodies[bo + 5] = vbz1 + imb * jz;
        bodies[bo + 6] = wbx + iib * (rby * jz - rbz * jy);
        bodies[bo + 7] = wby + iib * (rbz * jx - rbx * jz);
        bodies[bo + 8] = wbz + iib * (rbx * jy - rby * jx);
    }
    c_dat[co + 12] = jn_new;
    c_dat[co + 13] = jt1_new;
    c_dat[co + 14] = jt2_new;
}

static void solve_contacts(double *bodies, const int *c_idx, double *c_dat, int cnt) {
    for (int it = 0; it < SOLVER_ITERS; it++) {
        for (int c = 0; c < cnt; c++) {
            solve_one_contact(bodies, c_dat, c_idx[c * 2], c_idx[c * 2 + 1], c * CDAT_STRIDE);
        }
    }
}

static double integrate_bodies(double *bodies, double max_step_drift) {
    for (int i = 0; i < NUM_BODIES; i++) {
        int o = i * BODY_STRIDE;
        bodies[o + 0] = bodies[o + 0] + DT * bodies[o + 3];
        bodies[o + 1] = bodies[o + 1] + DT * bodies[o + 4];
        bodies[o + 2] = bodies[o + 2] + DT * bodies[o + 5];

        double wx = bodies[o + 6];
        double wy = bodies[o + 7];
        double wz = bodies[o + 8];
        double qw = bodies[o + 9];
        double qx = bodies[o + 10];
        double qy = bodies[o + 11];
        double qz = bodies[o + 12];

        double dw = 0.0 - (wx * qx + wy * qy + wz * qz);
        double dx = wx * qw + wy * qz - wz * qy;
        double dy = wy * qw + wz * qx - wx * qz;
        double dz = wz * qw + wx * qy - wy * qx;

        double nw = qw + HALF_DT * dw;
        double nx = qx + HALF_DT * dx;
        double ny = qy + HALF_DT * dy;
        double nz = qz + HALF_DT * dz;

        double qlen = sqrt(nw * nw + nx * nx + ny * ny + nz * nz);
        double d = fabs(qlen - 1.0);
        if (d > max_step_drift) {
            max_step_drift = d;
        }
        double inv_q = 1.0 / qlen;
        bodies[o + 9] = nw * inv_q;
        bodies[o + 10] = nx * inv_q;
        bodies[o + 11] = ny * inv_q;
        bodies[o + 12] = nz * inv_q;
    }
    return max_step_drift;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int steps = scale * BASE_STEPS;

    double *bodies = (double *)calloc((size_t)((NUM_BODIES + 1) * BODY_STRIDE), sizeof(double));
    double *aabb = (double *)calloc((size_t)(NUM_BODIES * AABB_STRIDE), sizeof(double));
    int *order = (int *)calloc((size_t)NUM_BODIES, sizeof(int));
    int *c_idx = (int *)calloc((size_t)(MAX_CONTACTS * 2), sizeof(int));
    double *c_dat = (double *)calloc((size_t)(MAX_CONTACTS * CDAT_STRIDE), sizeof(double));
    if (!bodies || !aabb || !order || !c_idx || !c_dat) {
        free(bodies); free(aabb); free(order); free(c_idx); free(c_dat);
        return 1;
    }

    init_bodies(bodies, order);

    int64_t total_contacts = 0;
    double max_step_drift = 0.0;
    for (int st = 0; st < steps; st++) {
        apply_forces(bodies);
        update_aabbs(bodies, aabb);
        sap_sort(aabb, order);
        int cnt = generate_sphere_contacts(bodies, aabb, order, c_idx, c_dat);
        cnt = generate_plane_contacts(bodies, c_idx, c_dat, cnt);
        total_contacts += (int64_t)cnt;
        solve_contacts(bodies, c_idx, c_dat, cnt);
        max_step_drift = integrate_bodies(bodies, max_step_drift);
    }

    double ke_tot = 0.0;
    double max_q_drift = 0.0;
    double tot_m = 0.0;
    double com_x = 0.0, com_y = 0.0, com_z = 0.0;
    double i_coeff = 2.0 / 5.0;
    uint64_t h = fnv64_i64(FNV64_OFFSET, total_contacts);

    for (int i = 0; i < NUM_BODIES; i++) {
        int o = i * BODY_STRIDE;
        double px = bodies[o + 0];
        double py = bodies[o + 1];
        double pz = bodies[o + 2];
        double vx = bodies[o + 3];
        double vy = bodies[o + 4];
        double vz = bodies[o + 5];
        double wx = bodies[o + 6];
        double wy = bodies[o + 7];
        double wz = bodies[o + 8];
        double qw = bodies[o + 9];
        double qx = bodies[o + 10];
        double qy = bodies[o + 11];
        double qz = bodies[o + 12];
        double r = bodies[o + 13];
        double m = body_mass(i);
        double inert = i_coeff * m * r * r;

        ke_tot += 0.5 * m * (vx * vx + vy * vy + vz * vz)
            + 0.5 * inert * (wx * wx + wy * wy + wz * wz);
        double qd = fabs(sqrt(qw * qw + qx * qx + qy * qy + qz * qz) - 1.0);
        if (qd > max_q_drift) {
            max_q_drift = qd;
        }
        tot_m += m;
        com_x += m * px;
        com_y += m * py;
        com_z += m * pz;

        h = fnv64_i64(h, round_i64(px * 1000000.0));
        h = fnv64_i64(h, round_i64(py * 1000000.0));
        h = fnv64_i64(h, round_i64(pz * 1000000.0));
        h = fnv64_i64(h, round_i64(vx * 1000000.0));
        h = fnv64_i64(h, round_i64(vy * 1000000.0));
        h = fnv64_i64(h, round_i64(vz * 1000000.0));
        h = fnv64_i64(h, round_i64(wx * 1000000.0));
        h = fnv64_i64(h, round_i64(wy * 1000000.0));
        h = fnv64_i64(h, round_i64(wz * 1000000.0));
        h = fnv64_i64(h, round_i64(qw * 1000000000.0));
        h = fnv64_i64(h, round_i64(qx * 1000000000.0));
        h = fnv64_i64(h, round_i64(qy * 1000000000.0));
        h = fnv64_i64(h, round_i64(qz * 1000000000.0));
    }

    double inv_tm = 1.0 / tot_m;
    printf("rigidbody_quat scale=%d bodies=%d steps=%d iters=%d\n",
           scale, NUM_BODIES, steps, SOLVER_ITERS);
    printf("result contacts=%lld ke_e6=%lld q_drift_e9=%lld q_step_drift_e9=%lld com_e6=(%lld,%lld,%lld) fnv64=%016llx\n",
           (long long)total_contacts,
           (long long)round_i64(ke_tot * 1000000.0),
           (long long)round_i64(max_q_drift * 1000000000.0),
           (long long)round_i64(max_step_drift * 1000000000.0),
           (long long)round_i64(com_x * inv_tm * 1000000.0),
           (long long)round_i64(com_y * inv_tm * 1000000.0),
           (long long)round_i64(com_z * inv_tm * 1000000.0),
           (unsigned long long)h);

    free(bodies); free(aabb); free(order); free(c_idx); free(c_dat);
    return 0;
}
