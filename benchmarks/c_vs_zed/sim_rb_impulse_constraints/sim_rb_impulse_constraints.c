// 2D Rigid-Body Physics Engine with Spatial-Hash Broadphase, SAT & Circle-OBB Narrowphase
// Contact Manifolds, and Sequential-Impulse Baumgarte Constraint Solver (C99 Reference).

#include <stdint.h>
#include <stdio.h>

#define N_BODIES 96
#define GRID_W 12
#define GRID_H 12
#define N_CELLS 144
#define MAX_CONTACTS 1024
#define BASE_STEPS 40
#define SOLVER_ITERS 8

#define WORLD_W 12.0
#define WORLD_H 12.0
#define GRAV_Y (-9.81)
#define DT 0.01
#define BAUMGARTE 0.2
#define SLOP 0.005
#define RESTITUTION 0.25
#define MU 0.4
#define LIN_DAMP 0.999
#define ANG_DAMP 0.998

#define PI_VAL 3.14159265358979323846
#define TWO_PI 6.28318530717958647692
#define HALF_PI 1.57079632679489661923
#define INV_TWO_PI 0.15915494309189533577

typedef struct {
    int kind[N_BODIES];
    double hx[N_BODIES], hy[N_BODIES];
    double inv_m[N_BODIES], inv_i[N_BODIES];
} BodyGeom;

typedef struct {
    double x[N_BODIES], y[N_BODIES], ang[N_BODIES];
    double vx[N_BODIES], vy[N_BODIES], w[N_BODIES];
    double ca[N_BODIES], sa[N_BODIES];
    int head[N_CELLS], next[N_BODIES];
    int ca_i[MAX_CONTACTS], cb_i[MAX_CONTACTS];
    double px[MAX_CONTACTS], py[MAX_CONTACTS];
    double nx[MAX_CONTACTS], ny[MAX_CONTACTS];
    double pen[MAX_CONTACTS], jn[MAX_CONTACTS], jt[MAX_CONTACTS];
    double rax[MAX_CONTACTS], ray[MAX_CONTACTS], rbx[MAX_CONTACTS], rby[MAX_CONTACTS];
    double kn[MAX_CONTACTS], kt[MAX_CONTACTS], bias[MAX_CONTACTS];
    int c_cnt;
    int64_t total_contacts;
    int64_t total_pairs;
} SimState;

static double abs_f64(double v) { return (v < 0.0) ? -v : v; }

static double clamp_f64(double v, double lo, double hi) {
    return (v < lo) ? lo : ((v > hi) ? hi : v);
}

static int64_t round_i64(double v) {
    double adj = (v >= 0.0) ? (v + 0.5) : (v - 0.5);
    return (int64_t)adj;
}

static double sqrt_f64(double x) {
    if (x <= 0.0) return 0.0;
    double g = (x >= 1.0) ? (x * 0.5) : 1.0;
    for (int k = 0; k < 24; k++) {
        g = 0.5 * (g + x / g);
    }
    return g;
}

static double sin_f64(double a) {
    int64_t k = round_i64(a * INV_TWO_PI);
    double r = a - (double)k * TWO_PI;
    double u = (r > HALF_PI) ? (PI_VAL - r) : ((r < -HALF_PI) ? (-PI_VAL - r) : r);
    double u2 = u * u;
    double p = 1.0 / 6227020800.0 - u2 / 1307674368000.0;
    p = 1.0 / 39916800.0 - u2 * p;
    p = 1.0 / 362880.0 - u2 * p;
    p = 1.0 / 5040.0 - u2 * p;
    p = 1.0 / 120.0 - u2 * p;
    p = 1.0 / 6.0 - u2 * p;
    return u * (1.0 - u2 * p);
}

static double cos_f64(double a) { return sin_f64(a + HALF_PI); }

static int cell_idx(double c, int lim) {
    int v = (int)c;
    if (c < 0.0) v = 0;
    if (v < 0) return 0;
    if (v >= lim) return lim - 1;
    return v;
}

static uint64_t fnv64_i64(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h ^= (u >> (k * 8)) & 255ULL;
        h *= 1099511628211ULL;
    }
    return h;
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        unsigned char b = (unsigned char)s[i];
        if (b >= 48 && b <= 57 && acc * 10 + (int64_t)(b - 48) <= 1000000) {
            acc = acc * 10 + (int64_t)(b - 48);
        } else {
            return def_val;
        }
    }
    return (acc > 0) ? acc : def_val;
}

static void add_contact(SimState *st, int a, int b, double px, double py,
                        double nx, double ny, double pen) {
    int k = st->c_cnt;
    if (k >= MAX_CONTACTS) return;
    st->ca_i[k] = a;
    st->cb_i[k] = b;
    st->px[k] = px;
    st->py[k] = py;
    st->nx[k] = nx;
    st->ny[k] = ny;
    st->pen[k] = pen;
    st->jn[k] = 0.0;
    st->jt[k] = 0.0;
    st->c_cnt = k + 1;
}

static void init_scene(BodyGeom *g, SimState *st) {
    int64_t seed = 104729;
    for (int i = 0; i < N_BODIES; i++) {
        int col = i % 12;
        int row = i / 12;
        seed = (seed * 1103515245 + 12345) & 2147483647;
        double r1 = (double)(seed % 1000) * 0.001;
        seed = (seed * 1103515245 + 12345) & 2147483647;
        double r2 = (double)(seed % 1000) * 0.001;
        seed = (seed * 1103515245 + 12345) & 2147483647;
        double r3 = (double)(seed % 1000) * 0.001;
        int kd = (row + col) % 2;
        g->kind[i] = kd;
        if (kd == 0) {
            double rad = 0.24 + r1 * 0.12;
            double m = PI_VAL * rad * rad;
            double iner = 0.5 * m * rad * rad;
            g->hx[i] = rad;
            g->hy[i] = rad;
            g->inv_m[i] = 1.0 / m;
            g->inv_i[i] = 1.0 / iner;
        } else {
            double hx = 0.22 + r1 * 0.12;
            double hy = 0.18 + r2 * 0.12;
            double m = 4.0 * hx * hy;
            double iner = m * (hx * hx + hy * hy) / 3.0;
            g->hx[i] = hx;
            g->hy[i] = hy;
            g->inv_m[i] = 1.0 / m;
            g->inv_i[i] = 1.0 / iner;
        }
        st->x[i] = 0.85 + (double)col * 0.94 + (r2 - 0.5) * 0.16;
        st->y[i] = 0.95 + (double)row * 0.94 + (r3 - 0.5) * 0.12;
        st->ang[i] = (r3 - 0.5) * 1.4;
        st->vx[i] = (r1 - 0.5) * 3.0;
        st->vy[i] = (r2 - 0.5) * 1.5;
        st->w[i] = (r3 - 0.5) * 2.5;
        st->ca[i] = cos_f64(st->ang[i]);
        st->sa[i] = sin_f64(st->ang[i]);
        st->next[i] = -1;
    }
    for (int c = 0; c < N_CELLS; c++) st->head[c] = -1;
    st->c_cnt = 0;
    st->total_contacts = 0;
    st->total_pairs = 0;
}

static void collide_walls(const BodyGeom *g, SimState *st, int i) {
    double xi = st->x[i], yi = st->y[i];
    double hxi = g->hx[i], hyi = g->hy[i];
    if (g->kind[i] == 0) {
        if (yi - hxi < 0.0) add_contact(st, i, -1, xi, 0.0, 0.0, -1.0, hxi - yi);
        if (xi - hxi < 0.0) add_contact(st, i, -1, 0.0, yi, -1.0, 0.0, hxi - xi);
        if (xi + hxi > WORLD_W) add_contact(st, i, -1, WORLD_W, yi, 1.0, 0.0, xi + hxi - WORLD_W);
        if (yi + hxi > WORLD_H) add_contact(st, i, -1, xi, WORLD_H, 0.0, 1.0, yi + hxi - WORLD_H);
    } else {
        double c = st->ca[i], s = st->sa[i];
        for (int k = 0; k < 4; k++) {
            double sx = (k == 0 || k == 3) ? -1.0 : 1.0;
            double sy = (k < 2) ? -1.0 : 1.0;
            double lx = sx * hxi, ly = sy * hyi;
            double wx = xi + lx * c - ly * s;
            double wy = yi + lx * s + ly * c;
            if (wy < 0.0) add_contact(st, i, -1, wx, 0.0, 0.0, -1.0, -wy);
            if (wx < 0.0) add_contact(st, i, -1, 0.0, wy, -1.0, 0.0, -wx);
            if (wx > WORLD_W) add_contact(st, i, -1, WORLD_W, wy, 1.0, 0.0, wx - WORLD_W);
            if (wy > WORLD_H) add_contact(st, i, -1, wx, WORLD_H, 0.0, 1.0, wy - WORLD_H);
        }
    }
}

static void collide_circle_circle(const BodyGeom *g, SimState *st, int i, int j) {
    double dx = st->x[j] - st->x[i];
    double dy = st->y[j] - st->y[i];
    double rA = g->hx[i], rB = g->hx[j];
    double rsum = rA + rB;
    double d2 = dx * dx + dy * dy;
    if (d2 >= rsum * rsum) return;
    double nx, ny, pen;
    if (d2 > 1.0e-12) {
        double d = sqrt_f64(d2);
        nx = dx / d;
        ny = dy / d;
        pen = rsum - d;
    } else {
        nx = 1.0;
        ny = 0.0;
        pen = rsum;
    }
    double px = st->x[i] + nx * (rA - 0.5 * pen);
    double py = st->y[i] + ny * (rA - 0.5 * pen);
    add_contact(st, i, j, px, py, nx, ny, pen);
}

static void collide_circle_box(const BodyGeom *g, SimState *st, int ci, int bi, int flip) {
    double xc = st->x[ci], yc = st->y[ci], rad = g->hx[ci];
    double xb = st->x[bi], yb = st->y[bi];
    double cb = st->ca[bi], sb = st->sa[bi];
    double hx = g->hx[bi], hy = g->hy[bi];
    double dx = xc - xb, dy = yc - yb;
    double lx = dx * cb + dy * sb;
    double ly = -dx * sb + dy * cb;
    double clx = clamp_f64(lx, -hx, hx);
    double cly = clamp_f64(ly, -hy, hy);
    double dlx = lx - clx, dly = ly - cly;
    double d2 = dlx * dlx + dly * dly;
    double lnx, lny, pen, plx, ply;
    if (d2 > 1.0e-12) {
        if (d2 >= rad * rad) return;
        double d = sqrt_f64(d2);
        lnx = -dlx / d;
        lny = -dly / d;
        pen = rad - d;
        plx = clx;
        ply = cly;
    } else {
        double ox = hx - abs_f64(lx);
        double oy = hy - abs_f64(ly);
        if (ox < oy) {
            double sgn = (lx >= 0.0) ? 1.0 : -1.0;
            lnx = -sgn;
            lny = 0.0;
            pen = ox + rad;
            plx = sgn * hx;
            ply = ly;
        } else {
            double sgn = (ly >= 0.0) ? 1.0 : -1.0;
            lnx = 0.0;
            lny = -sgn;
            pen = oy + rad;
            plx = lx;
            ply = sgn * hy;
        }
    }
    double nx = lnx * cb - lny * sb;
    double ny = lnx * sb + lny * cb;
    double px = xb + plx * cb - ply * sb;
    double py = yb + plx * sb + ply * cb;
    if (flip) {
        add_contact(st, bi, ci, px, py, -nx, -ny, pen);
    } else {
        add_contact(st, ci, bi, px, py, nx, ny, pen);
    }
}

static void collide_box_box(const BodyGeom *g, SimState *st, int i, int j) {
    double xA = st->x[i], yA = st->y[i], cA = st->ca[i], sA = st->sa[i];
    double xB = st->x[j], yB = st->y[j], cB = st->ca[j], sB = st->sa[j];
    double hxA = g->hx[i], hyA = g->hy[i], hxB = g->hx[j], hyB = g->hy[j];
    double dx = xB - xA, dy = yB - yA;
    double axx[4] = {cA, -sA, cB, -sB};
    double axy[4] = {sA, cA, sB, cB};
    double min_ov = 1.0e30;
    int best = -1;
    for (int k = 0; k < 4; k++) {
        double ax = axx[k], ay = axy[k];
        double dist = abs_f64(dx * ax + dy * ay);
        double rA = hxA * abs_f64(cA * ax + sA * ay) + hyA * abs_f64(-sA * ax + cA * ay);
        double rB = hxB * abs_f64(cB * ax + sB * ay) + hyB * abs_f64(-sB * ax + cB * ay);
        double ov = rA + rB - dist;
        if (ov <= 0.0) return;
        if (ov < min_ov) {
            min_ov = ov;
            best = k;
        }
    }
    double nx = axx[best], ny = axy[best];
    if (dx * nx + dy * ny < 0.0) {
        nx = -nx;
        ny = -ny;
    }
    int ref_is_a = (best < 2);
    double rnx = ref_is_a ? nx : -nx;
    double rny = ref_is_a ? ny : -ny;
    double rtx = -rny, rty = rnx;
    double rx = ref_is_a ? xA : xB;
    double ry = ref_is_a ? yA : yB;
    double ref_e = ref_is_a ? ((best == 0) ? hxA : hyA) : ((best == 2) ? hxB : hyB);
    double ref_t = ref_is_a ? ((best == 0) ? hyA : hxA) : ((best == 2) ? hyB : hxB);
    double rfcx = rx + rnx * ref_e, rfcy = ry + rny * ref_e;
    double ix = ref_is_a ? xB : xA, iy = ref_is_a ? yB : yA;
    double ic = ref_is_a ? cB : cA, is = ref_is_a ? sB : sA;
    double ihx = ref_is_a ? hxB : hxA, ihy = ref_is_a ? hyB : hyA;
    double d0 = ic * rnx + is * rny;
    double d1 = -is * rnx + ic * rny;
    double p0x, p0y, p1x, p1y;
    if (abs_f64(d0) >= abs_f64(d1)) {
        double sgn = (d0 > 0.0) ? -1.0 : 1.0;
        double fcx = ix + sgn * ihx * ic, fcy = iy + sgn * ihx * is;
        p0x = fcx - ihy * (-is);
        p0y = fcy - ihy * ic;
        p1x = fcx + ihy * (-is);
        p1y = fcy + ihy * ic;
    } else {
        double sgn = (d1 > 0.0) ? -1.0 : 1.0;
        double fcx = ix + sgn * ihy * (-is), fcy = iy + sgn * ihy * ic;
        p0x = fcx - ihx * ic;
        p0y = fcy - ihx * is;
        p1x = fcx + ihx * ic;
        p1y = fcy + ihx * is;
    }
    double s0 = (p0x - rfcx) * rtx + (p0y - rfcy) * rty;
    double s1 = (p1x - rfcx) * rtx + (p1y - rfcy) * rty;
    double ds = s1 - s0;
    double tlo = 0.0, thi = 1.0;
    if (abs_f64(ds) > 1.0e-12) {
        double ta = (-ref_t - s0) / ds;
        double tb = (ref_t - s0) / ds;
        double lo = (ta < tb) ? ta : tb;
        double hi = (ta > tb) ? ta : tb;
        if (lo > tlo) tlo = lo;
        if (hi < thi) thi = hi;
    } else if (s0 < -ref_t || s0 > ref_t) {
        return;
    }
    if (tlo > thi) return;
    double q0x = p0x + tlo * (p1x - p0x), q0y = p0y + tlo * (p1y - p0y);
    double pen0 = -((q0x - rfcx) * rnx + (q0y - rfcy) * rny);
    if (pen0 > 0.0) add_contact(st, i, j, q0x, q0y, nx, ny, pen0);
    if (thi - tlo > 1.0e-9) {
        double q1x = p0x + thi * (p1x - p0x), q1y = p0y + thi * (p1y - p0y);
        double pen1 = -((q1x - rfcx) * rnx + (q1y - rfcy) * rny);
        if (pen1 > 0.0) add_contact(st, i, j, q1x, q1y, nx, ny, pen1);
    }
}

static void broadphase_narrowphase(const BodyGeom *g, SimState *st) {
    for (int c = 0; c < N_CELLS; c++) st->head[c] = -1;
    for (int i = 0; i < N_BODIES; i++) {
        int h = cell_idx(st->y[i], GRID_H) * GRID_W + cell_idx(st->x[i], GRID_W);
        st->next[i] = st->head[h];
        st->head[h] = i;
    }
    st->c_cnt = 0;
    for (int i = 0; i < N_BODIES; i++) {
        collide_walls(g, st, i);
        int cx = cell_idx(st->x[i], GRID_W);
        int cy = cell_idx(st->y[i], GRID_H);
        int x0 = (cx > 0) ? (cx - 1) : 0;
        int x1 = (cx + 1 < GRID_W) ? (cx + 1) : (GRID_W - 1);
        int y0 = (cy > 0) ? (cy - 1) : 0;
        int y1 = (cy + 1 < GRID_H) ? (cy + 1) : (GRID_H - 1);
        for (int ny = y0; ny <= y1; ny++) {
            for (int nx = x0; nx <= x1; nx++) {
                int j = st->head[ny * GRID_W + nx];
                while (j >= 0) {
                    if (j > i) {
                        st->total_pairs++;
                        int kA = g->kind[i], kB = g->kind[j];
                        if (kA == 0 && kB == 0) {
                            collide_circle_circle(g, st, i, j);
                        } else if (kA == 0 && kB == 1) {
                            collide_circle_box(g, st, i, j, 0);
                        } else if (kA == 1 && kB == 0) {
                            collide_circle_box(g, st, j, i, 1);
                        } else {
                            collide_box_box(g, st, i, j);
                        }
                    }
                    j = st->next[j];
                }
            }
        }
    }
    st->total_contacts += (int64_t)st->c_cnt;
}

static void solve_constraints(const BodyGeom *g, SimState *st) {
    int cnt = st->c_cnt;
    for (int k = 0; k < cnt; k++) {
        int a = st->ca_i[k], b = st->cb_i[k];
        double nx = st->nx[k], ny = st->ny[k];
        double tx = -ny, ty = nx;
        double rax = st->px[k] - st->x[a], ray = st->py[k] - st->y[a];
        double rbx = (b >= 0) ? (st->px[k] - st->x[b]) : 0.0;
        double rby = (b >= 0) ? (st->py[k] - st->y[b]) : 0.0;
        double imA = g->inv_m[a], iiA = g->inv_i[a];
        double imB = (b >= 0) ? g->inv_m[b] : 0.0;
        double iiB = (b >= 0) ? g->inv_i[b] : 0.0;
        double ran = rax * ny - ray * nx;
        double rbn = rbx * ny - rby * nx;
        double kd = imA + imB + ran * ran * iiA + rbn * rbn * iiB;
        double rat = rax * ty - ray * tx;
        double rbt = rbx * ty - rby * tx;
        double td = imA + imB + rat * rat * iiA + rbt * rbt * iiB;
        double vAx = st->vx[a] - st->w[a] * ray;
        double vAy = st->vy[a] + st->w[a] * rax;
        double vBx = (b >= 0) ? (st->vx[b] - st->w[b] * rby) : 0.0;
        double vBy = (b >= 0) ? (st->vy[b] + st->w[b] * rbx) : 0.0;
        double vn0 = (vBx - vAx) * nx + (vBy - vAy) * ny;
        double pe = (st->pen[k] > SLOP) ? (st->pen[k] - SLOP) : 0.0;
        double rb = (vn0 < -1.0) ? (-RESTITUTION * vn0) : 0.0;
        st->rax[k] = rax;
        st->ray[k] = ray;
        st->rbx[k] = rbx;
        st->rby[k] = rby;
        st->kn[k] = (kd > 1.0e-12) ? (1.0 / kd) : 0.0;
        st->kt[k] = (td > 1.0e-12) ? (1.0 / td) : 0.0;
        st->bias[k] = (BAUMGARTE / DT) * pe + rb;
    }
    for (int it = 0; it < SOLVER_ITERS; it++) {
        for (int k = 0; k < cnt; k++) {
            int a = st->ca_i[k], b = st->cb_i[k];
            double nx = st->nx[k], ny = st->ny[k];
            double tx = -ny, ty = nx;
            double rax = st->rax[k], ray = st->ray[k];
            double rbx = st->rbx[k], rby = st->rby[k];
            double imA = g->inv_m[a], iiA = g->inv_i[a];
            double imB = (b >= 0) ? g->inv_m[b] : 0.0;
            double iiB = (b >= 0) ? g->inv_i[b] : 0.0;
            double vxA = st->vx[a], vyA = st->vy[a], wA = st->w[a];
            double vxB = (b >= 0) ? st->vx[b] : 0.0;
            double vyB = (b >= 0) ? st->vy[b] : 0.0;
            double wB = (b >= 0) ? st->w[b] : 0.0;
            double rvx = (vxB - wB * rby) - (vxA - wA * ray);
            double rvy = (vyB + wB * rbx) - (vyA + wA * rax);
            double vn = rvx * nx + rvy * ny;
            double djn = (st->bias[k] - vn) * st->kn[k];
            double jn_old = st->jn[k];
            double jn_new = (jn_old + djn > 0.0) ? (jn_old + djn) : 0.0;
            double dj = jn_new - jn_old;
            st->jn[k] = jn_new;
            double pnx = dj * nx, pny = dj * ny;
            vxA = vxA - imA * pnx;
            vyA = vyA - imA * pny;
            wA = wA - iiA * (rax * pny - ray * pnx);
            if (b >= 0) {
                vxB = vxB + imB * pnx;
                vyB = vyB + imB * pny;
                wB = wB + iiB * (rbx * pny - rby * pnx);
            }
            double rvx2 = (vxB - wB * rby) - (vxA - wA * ray);
            double rvy2 = (vyB + wB * rbx) - (vyA + wA * rax);
            double vt = rvx2 * tx + rvy2 * ty;
            double djt = -vt * st->kt[k];
            double maxf = MU * jn_new;
            double jt_old = st->jt[k];
            double jt_new = clamp_f64(jt_old + djt, -maxf, maxf);
            double df = jt_new - jt_old;
            st->jt[k] = jt_new;
            double ptx = df * tx, pty = df * ty;
            st->vx[a] = vxA - imA * ptx;
            st->vy[a] = vyA - imA * pty;
            st->w[a] = wA - iiA * (rax * pty - ray * ptx);
            if (b >= 0) {
                st->vx[b] = vxB + imB * ptx;
                st->vy[b] = vyB + imB * pty;
                st->w[b] = wB + iiB * (rbx * pty - rby * ptx);
            }
        }
    }
}

static void step_sim(const BodyGeom *g, SimState *st) {
    for (int i = 0; i < N_BODIES; i++) {
        st->vx[i] = st->vx[i] * LIN_DAMP;
        st->vy[i] = (st->vy[i] + GRAV_Y * DT) * LIN_DAMP;
        st->w[i] = st->w[i] * ANG_DAMP;
    }
    broadphase_narrowphase(g, st);
    solve_constraints(g, st);
    for (int i = 0; i < N_BODIES; i++) {
        st->x[i] = st->x[i] + st->vx[i] * DT;
        st->y[i] = st->y[i] + st->vy[i] * DT;
        st->ang[i] = st->ang[i] + st->w[i] * DT;
        st->ca[i] = cos_f64(st->ang[i]);
        st->sa[i] = sin_f64(st->ang[i]);
    }
}

int main(int argc, char **argv) {
    int64_t scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int64_t steps = scale * BASE_STEPS;
    BodyGeom geom;
    SimState st;
    init_scene(&geom, &st);
    for (int64_t s = 0; s < steps; s++) {
        step_sim(&geom, &st);
    }
    double ke = 0.0;
    uint64_t pos_h = 14695981039346656037ULL;
    for (int i = 0; i < N_BODIES; i++) {
        double m = 1.0 / geom.inv_m[i];
        double iner = 1.0 / geom.inv_i[i];
        double v2 = st.vx[i] * st.vx[i] + st.vy[i] * st.vy[i];
        ke = ke + 0.5 * m * v2 + 0.5 * iner * st.w[i] * st.w[i];
        pos_h = fnv64_i64(pos_h, round_i64(st.x[i] * 1.0e6));
        pos_h = fnv64_i64(pos_h, round_i64(st.y[i] * 1.0e6));
        pos_h = fnv64_i64(pos_h, round_i64(st.ang[i] * 1.0e6));
    }
    printf("sim_rb_impulse_constraints scale=%lld bodies=%d steps=%lld iters=%d\n",
           (long long)scale, N_BODIES, (long long)steps, SOLVER_ITERS);
    printf("result ke_e6=%lld contacts=%lld broadphase_pairs=%lld pos_checksum=%016llx\n",
           (long long)round_i64(ke * 1.0e6),
           (long long)st.total_contacts,
           (long long)st.total_pairs,
           (unsigned long long)pos_h);
    return 0;
}
