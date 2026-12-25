/* 3D Barnes-Hut / FMM Octree Gravitational Solver with Quadrupole Expansions & Leapfrog Conservation.
 * Clean C99 baseline: flat-array octree, bottom-up P2M/M2M traceless quadrupole tensor,
 * explicit-stack opening-angle traversal (theta=0.55, eps2=0.02, hardware sqrt),
 * symplectic Kick-Drift-Kick leapfrog integration, and split-32 FNV-1a 64-bit state checksum.
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define N_BODIES 384
#define MAX_NODES 4096
#define MAX_DEPTH 14
#define THETA2 0.3025
#define EPS2 0.02
#define DT 0.015
#define HALF_DT 0.0075

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Fnv64;

static int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5);
}

static int64_t lcg(int64_t s) {
    return (s * 1103515245LL + 12345LL) % 2147483648LL;
}

static void sample_dir(int64_t *seed, double *ux, double *uy, double *uz) {
    double nx = 1.0, ny = 0.0, nz = 0.0, s2 = 0.0;
    int64_t s = *seed;
    while (s2 <= 0.01 || s2 > 1.0) {
        int64_t s1 = lcg(s);
        int64_t s2s = lcg(s1);
        int64_t s3 = lcg(s2s);
        nx = (double)(s1 % 65536LL) / 32768.0 - 1.0;
        ny = (double)(s2s % 65536LL) / 32768.0 - 1.0;
        nz = (double)(s3 % 65536LL) / 32768.0 - 1.0;
        s2 = nx * nx + ny * ny + nz * nz;
        s = s3;
    }
    double inv = 1.0 / sqrt(s2);
    *ux = nx * inv;
    *uy = ny * inv;
    *uz = nz * inv;
    *seed = s;
}

static void init_clusters(int n, double *pos, double *vel) {
    double inv_n = 1.0 / (double)n;
    int64_t seed = 20261224LL;
    double tm = 0.0, cmx = 0.0, cmy = 0.0, cmz = 0.0;
    double pvx = 0.0, pvy = 0.0, pvz = 0.0;
    int half_n = n / 2;
    for (int i = 0; i < n; i++) {
        int64_t s1 = lcg(seed);
        double u = 0.02 + 0.88 * ((double)(s1 % 65536LL) / 65536.0);
        double c = 0.5 + 0.5 * u;
        for (int k = 0; k < 5; k++) {
            c = (2.0 * c + u / (c * c)) / 3.0;
        }
        double r = 0.85 / sqrt(1.0 / (c * c) - 1.0);
        double dx, dy, dz;
        seed = s1;
        sample_dir(&seed, &dx, &dy, &dz);
        double side = (i < half_n) ? -1.0 : 1.0;
        double ox = side * 1.6;
        double oy = side * 0.25;
        double oz = side * 0.1;
        double px = ox + r * dx;
        double py = oy + r * dy;
        double pz = oz + r * dz;
        double vxu, vyu, vzu;
        sample_dir(&seed, &vxu, &vyu, &vzu);
        int64_t s2 = lcg(seed);
        double v_rms = sqrt(0.35 / sqrt(r * r + 0.7225));
        double vm = v_rms * (0.35 + 0.7 * ((double)(s2 % 65536LL) / 65536.0));
        double orb_vx = -side * 0.08;
        double orb_vy = side * 0.32;
        double orb_vz = side * 0.05;
        double vx = orb_vx + vm * vxu;
        double vy = orb_vy + vm * vyu;
        double vz = orb_vz + vm * vzu;
        int64_t s3 = lcg(s2);
        double pm = (0.75 + 0.5 * ((double)(s3 % 65536LL) / 65536.0)) * inv_n;
        pos[i * 4 + 0] = px;
        pos[i * 4 + 1] = py;
        pos[i * 4 + 2] = pz;
        pos[i * 4 + 3] = pm;
        vel[i * 3 + 0] = vx;
        vel[i * 3 + 1] = vy;
        vel[i * 3 + 2] = vz;
        tm += pm;
        cmx += pm * px;
        cmy += pm * py;
        cmz += pm * pz;
        pvx += pm * vx;
        pvy += pm * vy;
        pvz += pm * vz;
        seed = s3;
    }
    double inv_tm = 1.0 / tm;
    cmx *= inv_tm;
    cmy *= inv_tm;
    cmz *= inv_tm;
    pvx *= inv_tm;
    pvy *= inv_tm;
    pvz *= inv_tm;
    for (int i = 0; i < n; i++) {
        pos[i * 4 + 0] -= cmx;
        pos[i * 4 + 1] -= cmy;
        pos[i * 4 + 2] -= cmz;
        vel[i * 3 + 0] -= pvx;
        vel[i * 3 + 1] -= pvy;
        vel[i * 3 + 2] -= pvz;
    }
}

static int oct_of(const double *nf, int cb, double px, double py, double pz) {
    return (px >= nf[cb] ? 1 : 0) + (py >= nf[cb + 1] ? 2 : 0) + (pz >= nf[cb + 2] ? 4 : 0);
}

static void set_node(double *nf, double *nq, int *ch, int *bd, int nid,
                     double x, double y, double z, double h, int bv) {
    int b = nid * 8;
    nf[b + 0] = x;
    nf[b + 1] = y;
    nf[b + 2] = z;
    nf[b + 3] = h;
    nf[b + 4] = 0.0;
    nf[b + 5] = 0.0;
    nf[b + 6] = 0.0;
    nf[b + 7] = 0.0;
    int qb = nid * 6;
    for (int k = 0; k < 6; k++) nq[qb + k] = 0.0;
    for (int k = 0; k < 8; k++) ch[b + k] = -1;
    bd[nid] = bv;
}

static int spawn_node(double *nf, double *nq, int *ch, int *bd, int cb, int o, int nn, int bv) {
    double nh = nf[cb + 3] * 0.5;
    double nx = nf[cb + 0] + ((o & 1) != 0 ? nh : -nh);
    double ny = nf[cb + 1] + ((o & 2) != 0 ? nh : -nh);
    double nz = nf[cb + 2] + ((o & 4) != 0 ? nh : -nh);
    set_node(nf, nq, ch, bd, nn, nx, ny, nz, nh, bv);
    ch[cb + o] = nn;
    return nn + 1;
}

static int insert_body(const double *pos, int i, double *nf, double *nq,
                       int *ch, int *bd, int *next_b, int nn) {
    double px = pos[i * 4 + 0];
    double py = pos[i * 4 + 1];
    double pz = pos[i * 4 + 2];
    int cur = 0;
    int depth = 0;
    for (;;) {
        int bv = bd[cur];
        if (bv == -1) {
            bd[cur] = i;
            next_b[i] = -1;
            return nn;
        }
        int cb = cur * 8;
        if (bv == -2) {
            int o = oct_of(nf, cb, px, py, pz);
            int c = ch[cb + o];
            if (c < 0) {
                if (nn < MAX_NODES) {
                    nn = spawn_node(nf, nq, ch, bd, cb, o, nn, i);
                    next_b[i] = -1;
                    return nn;
                }
                return nn;
            }
            cur = c;
            depth++;
        } else {
            if (depth >= MAX_DEPTH || nn + 2 > MAX_NODES) {
                next_b[i] = bv;
                bd[cur] = i;
                return nn;
            }
            bd[cur] = -2;
            int ob = bv;
            double ox = pos[ob * 4 + 0];
            double oy = pos[ob * 4 + 1];
            double oz = pos[ob * 4 + 2];
            int oo = oct_of(nf, cb, ox, oy, oz);
            nn = spawn_node(nf, nq, ch, bd, cb, oo, nn, ob);
            int on = oct_of(nf, cb, px, py, pz);
            if (on != oo) {
                nn = spawn_node(nf, nq, ch, bd, cb, on, nn, i);
                next_b[i] = -1;
                return nn;
            }
            cur = ch[cb + on];
            depth++;
        }
    }
}

static int build_octree(const double *pos, int n, double *nf, double *nq,
                        int *ch, int *bd, int *next_b) {
    double minx = pos[0], maxx = pos[0];
    double miny = pos[1], maxy = pos[1];
    double minz = pos[2], maxz = pos[2];
    for (int i = 1; i < n; i++) {
        double x = pos[i * 4 + 0];
        double y = pos[i * 4 + 1];
        double z = pos[i * 4 + 2];
        if (x < minx) minx = x;
        if (x > maxx) maxx = x;
        if (y < miny) miny = y;
        if (y > maxy) maxy = y;
        if (z < minz) minz = z;
        if (z > maxz) maxz = z;
    }
    double sx = maxx - minx;
    double sy = maxy - miny;
    double sz = maxz - minz;
    double span = sx;
    if (sy > span) span = sy;
    if (sz > span) span = sz;
    double half = span * 0.5 + 1.0e-3;
    set_node(nf, nq, ch, bd, 0, (minx + maxx) * 0.5, (miny + maxy) * 0.5,
             (minz + maxz) * 0.5, half, -1);
    int nn = 1;
    for (int i = 0; i < n; i++) {
        next_b[i] = -1;
        nn = insert_body(pos, i, nf, nq, ch, bd, next_b, nn);
    }
    return nn;
}

static void compute_quadrupoles(const double *pos, double *nf, double *nq,
                                int *ch, const int *bd, const int *next_b, int nn) {
    for (int nid = nn - 1; nid >= 0; nid--) {
        int b = nid * 8;
        int qb = nid * 6;
        int bv = bd[nid];
        if (bv >= 0) {
            double tm = 0.0, mx = 0.0, my = 0.0, mz = 0.0;
            int cnt = 0;
            for (int bi = bv; bi >= 0; bi = next_b[bi]) {
                double m = pos[bi * 4 + 3];
                tm += m;
                mx += m * pos[bi * 4 + 0];
                my += m * pos[bi * 4 + 1];
                mz += m * pos[bi * 4 + 2];
                cnt++;
            }
            double inv = tm > 0.0 ? 1.0 / tm : 0.0;
            double cx = mx * inv;
            double cy = my * inv;
            double cz = mz * inv;
            nf[b + 4] = tm;
            nf[b + 5] = cx;
            nf[b + 6] = cy;
            nf[b + 7] = cz;
            double qxx = 0.0, qyy = 0.0, qzz = 0.0, qxy = 0.0, qxz = 0.0, qyz = 0.0;
            if (cnt > 1) {
                for (int bi = bv; bi >= 0; bi = next_b[bi]) {
                    double m = pos[bi * 4 + 3];
                    double dx = pos[bi * 4 + 0] - cx;
                    double dy = pos[bi * 4 + 1] - cy;
                    double dz = pos[bi * 4 + 2] - cz;
                    double r2 = dx * dx + dy * dy + dz * dz;
                    qxx += m * (3.0 * dx * dx - r2);
                    qyy += m * (3.0 * dy * dy - r2);
                    qzz += m * (3.0 * dz * dz - r2);
                    qxy += m * (3.0 * dx * dy);
                    qxz += m * (3.0 * dx * dz);
                    qyz += m * (3.0 * dy * dz);
                }
            }
            nq[qb + 0] = qxx;
            nq[qb + 1] = qyy;
            nq[qb + 2] = qzz;
            nq[qb + 3] = qxy;
            nq[qb + 4] = qxz;
            nq[qb + 5] = qyz;
        } else if (bv == -2) {
            double tm = 0.0, mx = 0.0, my = 0.0, mz = 0.0;
            int cnt = 0;
            for (int k = 0; k < 8; k++) {
                int c = ch[b + k];
                if (c >= 0) {
                    double cm = nf[c * 8 + 4];
                    if (cm > 0.0) {
                        ch[b + cnt] = c;
                        cnt++;
                        tm += cm;
                        mx += cm * nf[c * 8 + 5];
                        my += cm * nf[c * 8 + 6];
                        mz += cm * nf[c * 8 + 7];
                    }
                }
            }
            for (int k = cnt; k < 8; k++) ch[b + k] = -1;
            double inv = tm > 0.0 ? 1.0 / tm : 0.0;
            double cx = mx * inv;
            double cy = my * inv;
            double cz = mz * inv;
            nf[b + 4] = tm;
            nf[b + 5] = cx;
            nf[b + 6] = cy;
            nf[b + 7] = cz;
            double qxx = 0.0, qyy = 0.0, qzz = 0.0, qxy = 0.0, qxz = 0.0, qyz = 0.0;
            for (int k = 0; k < cnt; k++) {
                int c = ch[b + k];
                int cb2 = c * 8;
                int cqb = c * 6;
                double cm = nf[cb2 + 4];
                double dx = nf[cb2 + 5] - cx;
                double dy = nf[cb2 + 6] - cy;
                double dz = nf[cb2 + 7] - cz;
                double r2 = dx * dx + dy * dy + dz * dz;
                qxx += nq[cqb + 0] + cm * (3.0 * dx * dx - r2);
                qyy += nq[cqb + 1] + cm * (3.0 * dy * dy - r2);
                qzz += nq[cqb + 2] + cm * (3.0 * dz * dz - r2);
                qxy += nq[cqb + 3] + cm * (3.0 * dx * dy);
                qxz += nq[cqb + 4] + cm * (3.0 * dx * dz);
                qyz += nq[cqb + 5] + cm * (3.0 * dy * dz);
            }
            nq[qb + 0] = qxx;
            nq[qb + 1] = qyy;
            nq[qb + 2] = qzz;
            nq[qb + 3] = qxy;
            nq[qb + 4] = qxz;
            nq[qb + 5] = qyz;
        }
    }
}

static void eval_all(const double *pos, int n, const double *nf, const double *nq,
                     const int *ch, const int *bd, const int *next_b,
                     double *acc, int *stk, int64_t *quad_out, int64_t *dir_out) {
    int64_t qe = 0, de = 0;
    for (int i = 0; i < n; i++) {
        double px = pos[i * 4 + 0];
        double py = pos[i * 4 + 1];
        double pz = pos[i * 4 + 2];
        double ax = 0.0, ay = 0.0, az = 0.0, phi = 0.0;
        stk[0] = 0;
        int top = 1;
        while (top > 0) {
            top--;
            int nid = stk[top];
            int bv = bd[nid];
            if (bv >= 0) {
                for (int bi = bv; bi >= 0; bi = next_b[bi]) {
                    if (bi != i) {
                        double rx = pos[bi * 4 + 0] - px;
                        double ry = pos[bi * 4 + 1] - py;
                        double rz = pos[bi * 4 + 2] - pz;
                        double bm = pos[bi * 4 + 3];
                        double rs2 = rx * rx + ry * ry + rz * rz + EPS2;
                        double s1 = 1.0 / sqrt(rs2);
                        double s3 = s1 * s1 * s1;
                        double fac = bm * s3;
                        ax += fac * rx;
                        ay += fac * ry;
                        az += fac * rz;
                        phi -= bm * s1;
                        de++;
                    }
                }
            } else if (bv == -2) {
                int b = nid * 8;
                double m = nf[b + 4];
                if (m > 0.0) {
                    double rx = nf[b + 5] - px;
                    double ry = nf[b + 6] - py;
                    double rz = nf[b + 7] - pz;
                    double d2 = rx * rx + ry * ry + rz * rz;
                    double size = nf[b + 3] * 2.0;
                    if (size * size < THETA2 * d2) {
                        int qb = nid * 6;
                        double rs2 = d2 + EPS2;
                        double s1 = 1.0 / sqrt(rs2);
                        double s2 = s1 * s1;
                        double s3 = s2 * s1;
                        double s5 = s3 * s2;
                        double s7 = s5 * s2;
                        double qx = nq[qb + 0] * rx + nq[qb + 3] * ry + nq[qb + 4] * rz;
                        double qy = nq[qb + 3] * rx + nq[qb + 1] * ry + nq[qb + 5] * rz;
                        double qz = nq[qb + 4] * rx + nq[qb + 5] * ry + nq[qb + 2] * rz;
                        double qr = rx * qx + ry * qy + rz * qz;
                        double fr = m * s3 + 2.5 * qr * s7;
                        ax += fr * rx - qx * s5;
                        ay += fr * ry - qy * s5;
                        az += fr * rz - qz * s5;
                        phi -= m * s1 + 0.5 * qr * s5;
                        qe++;
                    } else {
                        for (int k = 0; k < 8; k++) {
                            int c = ch[b + k];
                            if (c < 0) break;
                            if (top < 256) {
                                stk[top] = c;
                                top++;
                            }
                        }
                    }
                }
            }
        }
        acc[i * 4 + 0] = ax;
        acc[i * 4 + 1] = ay;
        acc[i * 4 + 2] = az;
        acc[i * 4 + 3] = phi;
    }
    *quad_out = qe;
    *dir_out = de;
}

static void kick_drift(double *pos, double *vel, const double *acc, int n) {
    for (int i = 0; i < n; i++) {
        double vx = vel[i * 3 + 0] + acc[i * 4 + 0] * HALF_DT;
        double vy = vel[i * 3 + 1] + acc[i * 4 + 1] * HALF_DT;
        double vz = vel[i * 3 + 2] + acc[i * 4 + 2] * HALF_DT;
        vel[i * 3 + 0] = vx;
        vel[i * 3 + 1] = vy;
        vel[i * 3 + 2] = vz;
        pos[i * 4 + 0] += vx * DT;
        pos[i * 4 + 1] += vy * DT;
        pos[i * 4 + 2] += vz * DT;
    }
}

static void kick_half(double *vel, const double *acc, int n) {
    for (int i = 0; i < n; i++) {
        vel[i * 3 + 0] += acc[i * 4 + 0] * HALF_DT;
        vel[i * 3 + 1] += acc[i * 4 + 1] * HALF_DT;
        vel[i * 3 + 2] += acc[i * 4 + 2] * HALF_DT;
    }
}

static void compute_diagnostics(const double *pos, const double *vel, const double *acc, int n,
                                double *ke_out, double *pe_out, double *lmag_out) {
    double ke = 0.0, pe = 0.0, lx = 0.0, ly = 0.0, lz = 0.0;
    for (int i = 0; i < n; i++) {
        double px = pos[i * 4 + 0];
        double py = pos[i * 4 + 1];
        double pz = pos[i * 4 + 2];
        double m = pos[i * 4 + 3];
        double vx = vel[i * 3 + 0];
        double vy = vel[i * 3 + 1];
        double vz = vel[i * 3 + 2];
        ke += 0.5 * m * (vx * vx + vy * vy + vz * vz);
        pe += 0.5 * m * acc[i * 4 + 3];
        lx += m * (py * vz - pz * vy);
        ly += m * (pz * vx - px * vz);
        lz += m * (px * vy - py * vx);
    }
    *ke_out = ke;
    *pe_out = pe;
    *lmag_out = sqrt(lx * lx + ly * ly + lz * lz);
}

static Fnv64 fnv_byte(Fnv64 h, int b) {
    uint64_t lo = (uint64_t)(h.lo ^ (uint32_t)(b & 255));
    uint64_t hi = (uint64_t)h.hi;
    uint64_t p0 = lo * 435ULL;
    uint64_t p1 = hi * 435ULL + lo * 256ULL + (p0 >> 32);
    Fnv64 out;
    out.lo = (uint32_t)(p0 & 0xFFFFFFFFULL);
    out.hi = (uint32_t)(p1 & 0xFFFFFFFFULL);
    return out;
}

static Fnv64 fnv_i64(Fnv64 h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h = fnv_byte(h, (int)((u >> (k * 8)) & 255ULL));
    }
    return h;
}

static Fnv64 hash_state(const double *pos, const double *vel, const double *acc, int n) {
    Fnv64 h = {0xcbf29ce4U, 0x84222325U};
    for (int i = 0; i < n; i++) {
        h = fnv_i64(h, round_i64(pos[i * 4 + 0] * 1.0e6));
        h = fnv_i64(h, round_i64(pos[i * 4 + 1] * 1.0e6));
        h = fnv_i64(h, round_i64(pos[i * 4 + 2] * 1.0e6));
        h = fnv_i64(h, round_i64(vel[i * 3 + 0] * 1.0e6));
        h = fnv_i64(h, round_i64(vel[i * 3 + 1] * 1.0e6));
        h = fnv_i64(h, round_i64(vel[i * 3 + 2] * 1.0e6));
        h = fnv_i64(h, round_i64(acc[i * 4 + 3] * 1.0e6));
    }
    return h;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) return def_val;
    int acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        int d = (int)(unsigned char)s[i] - 48;
        if (d < 0 || d > 9 || acc * 10 + d > 1000000) return def_val;
        acc = acc * 10 + d;
    }
    return acc > 0 ? acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int steps = 4 * scale;
    double *pos = (double *)calloc((size_t)N_BODIES * 4, sizeof(double));
    double *vel = (double *)calloc((size_t)N_BODIES * 3, sizeof(double));
    double *acc = (double *)calloc((size_t)N_BODIES * 4, sizeof(double));
    double *nf = (double *)calloc((size_t)MAX_NODES * 8, sizeof(double));
    double *nq = (double *)calloc((size_t)MAX_NODES * 6, sizeof(double));
    int *ch = (int *)calloc((size_t)MAX_NODES * 8, sizeof(int));
    int *bd = (int *)calloc((size_t)MAX_NODES, sizeof(int));
    int *next_b = (int *)calloc((size_t)N_BODIES, sizeof(int));
    int *stk = (int *)calloc(256, sizeof(int));
    init_clusters(N_BODIES, pos, vel);
    int nn0 = build_octree(pos, N_BODIES, nf, nq, ch, bd, next_b);
    compute_quadrupoles(pos, nf, nq, ch, bd, next_b, nn0);
    int64_t qe0 = 0, de0 = 0;
    eval_all(pos, N_BODIES, nf, nq, ch, bd, next_b, acc, stk, &qe0, &de0);
    double ke0 = 0.0, pe0 = 0.0, l0 = 0.0;
    compute_diagnostics(pos, vel, acc, N_BODIES, &ke0, &pe0, &l0);
    double e0 = ke0 + pe0;
    double inv_abs_e0 = fabs(e0) > 1.0e-12 ? 1.0 / fabs(e0) : 0.0;
    int64_t nt = nn0, qt = qe0, dt = de0;
    double max_rel_de = 0.0;
    for (int step = 0; step < steps; step++) {
        kick_drift(pos, vel, acc, N_BODIES);
        int nn = build_octree(pos, N_BODIES, nf, nq, ch, bd, next_b);
        compute_quadrupoles(pos, nf, nq, ch, bd, next_b, nn);
        int64_t qe = 0, de = 0;
        eval_all(pos, N_BODIES, nf, nq, ch, bd, next_b, acc, stk, &qe, &de);
        kick_half(vel, acc, N_BODIES);
        double ke = 0.0, pe = 0.0, lm = 0.0;
        compute_diagnostics(pos, vel, acc, N_BODIES, &ke, &pe, &lm);
        double rel_de = fabs((ke + pe) - e0) * inv_abs_e0;
        if (rel_de > max_rel_de) max_rel_de = rel_de;
        nt += nn;
        qt += qe;
        dt += de;
    }
    double ke1 = 0.0, pe1 = 0.0, l1 = 0.0;
    compute_diagnostics(pos, vel, acc, N_BODIES, &ke1, &pe1, &l1);
    double e1 = ke1 + pe1;
    double virial = fabs(pe1) > 1.0e-12 ? (2.0 * ke1) / fabs(pe1) : 0.0;
    double l_drift = fabs(l1 - l0);
    Fnv64 h = hash_state(pos, vel, acc, N_BODIES);
    printf("sim_nbody_fmm_octree scale=%d n=%d steps=%d theta_e2=55 eps2_e4=200 dt_e4=150\n",
           scale, N_BODIES, steps);
    printf("tree nodes_total=%lld quad_evals=%lld direct_evals=%lld\n",
           (long long)nt, (long long)qt, (long long)dt);
    printf("energy e0_e6=%lld e1_e6=%lld max_rel_de_e6=%lld virial_e6=%lld ang_mom_drift_e6=%lld\n",
           (long long)round_i64(e0 * 1.0e6), (long long)round_i64(e1 * 1.0e6),
           (long long)round_i64(max_rel_de * 1.0e6), (long long)round_i64(virial * 1.0e6),
           (long long)round_i64(l_drift * 1.0e6));
    printf("state_fnv64=%08x%08x\n", h.hi, h.lo);
    free(pos);
    free(vel);
    free(acc);
    free(nf);
    free(nq);
    free(ch);
    free(bd);
    free(next_b);
    free(stk);
    return 0;
}
