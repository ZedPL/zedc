/* Extended Position-Based Dynamics (XPBD) 2D Cloth Grid Solver & Shaded Renderer (C99). */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    GRID_W = 32,
    GRID_H = 32,
    NUM_V = 1024,
    BASE_STEPS = 32,
    SUBSTEPS = 4,
    SOLVER_ITERS = 3,
    MAX_SCALE = 1000000,
    MAX_DIST_C = 4096,
    MAX_BEND_C = 2048
};

static const double SPACING = 1.0 / 31.0;
static const double DT = 1.0 / 240.0;
static const double INV_DT = 240.0;
static const double INV_DT2 = 57600.0;
static const double GRAVITY_Y = -9.81;
static const double VEL_DAMP = 0.996;
static const double ALPHA_STRUCT = 1.0e-6;
static const double ALPHA_SHEAR = 5.0e-5;
static const double ALPHA_BEND = 4.0e-3;
static const double SPH_X = 0.0;
static const double SPH_Y = 0.05;
static const double SPH_Z = 0.35;
static const double SPH_R = 0.26;
static const double SPH_R2 = 0.0676;
static const double FLOOR_Y = -1.0;
static const double EPS_DIST2 = 1.0e-18;

typedef struct {
    uint64_t hi;
    uint64_t lo;
} Hash64;

typedef struct {
    double inv_m[NUM_V];
    int d_a[MAX_DIST_C];
    int d_b[MAX_DIST_C];
    double d_rest[MAX_DIST_C];
    double d_alpha[MAX_DIST_C];
    int d_len;
    int b_a[MAX_BEND_C];
    int b_b[MAX_BEND_C];
    double b_rest[MAX_BEND_C];
    double b_alpha[MAX_BEND_C];
    int b_len;
} ClothTopology;

typedef struct {
    double x[NUM_V];
    double y[NUM_V];
    double z[NUM_V];
    double px[NUM_V];
    double py[NUM_V];
    double pz[NUM_V];
    double vx[NUM_V];
    double vy[NUM_V];
    double vz[NUM_V];
    double lam_d[MAX_DIST_C];
    double lam_b[MAX_BEND_C];
    int64_t sphere_hits;
    int64_t floor_hits;
} ClothState;

typedef struct {
    double ke;
    double pe;
    double avg_d_err;
    double avg_b_err;
    int64_t lum_sum;
    Hash64 digest;
} RenderSummary;

static int64_t trunc_i64(double v) {
    if (!isfinite(v)) {
        return 0;
    }
    return (int64_t)v;
}

static int64_t round_i64(double v) {
    return trunc_i64(v >= 0.0 ? v + 0.5 : v - 0.5);
}

static int64_t clamp_int(int64_t v, int64_t lo, int64_t hi) {
    if (v < lo) {
        return lo;
    }
    if (v > hi) {
        return hi;
    }
    return v;
}

static double abs_f64(double v) {
    return v < 0.0 ? (0.0 - v) : v;
}

static double smooth_wave(double u) {
    int64_t k = trunc_i64(u);
    double p0 = u - (double)k;
    double p = p0 < 0.0 ? (p0 + 1.0) : p0;
    return 20.0 * p * (1.0 - p) * (p - 0.5);
}

static Hash64 fnv64_byte(Hash64 h, uint64_t b) {
    uint64_t xlo = h.lo ^ (b & 255u);
    uint64_t plo = xlo * 435u;
    uint64_t nhi = (h.hi * 435u + (xlo & 16777215u) * 256u + (plo >> 32)) & 4294967295u;
    Hash64 out;
    out.hi = nhi;
    out.lo = plo & 4294967295u;
    return out;
}

static Hash64 fnv64_i64(Hash64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h = fnv64_byte(h, (uv >> (k * 8)) & 255u);
    }
    return h;
}

static int parse_pos_int(const char *s, int def_val) {
    size_t len = strlen(s);
    if (len == 0) {
        return def_val;
    }
    int64_t acc = 0;
    for (size_t i = 0; i < len; i++) {
        unsigned char b = (unsigned char)s[i];
        if (b < '0' || b > '9') {
            return def_val;
        }
        int64_t nxt = acc * 10 + (int64_t)(b - '0');
        if (nxt > MAX_SCALE) {
            return def_val;
        }
        acc = nxt;
    }
    return acc > 0 ? (int)acc : def_val;
}

static int parse_scale(int argc, char **argv) {
    if (argc > 2 && strcmp(argv[1], "--scale") == 0) {
        return parse_pos_int(argv[2], 1);
    }
    if (argc > 1) {
        return parse_pos_int(argv[1], 1);
    }
    return 1;
}

static void add_dist_constr(
    ClothTopology *topo,
    const double *x,
    const double *y,
    const double *z,
    int a,
    int b,
    double alpha
) {
    int idx = topo->d_len++;
    double dx = x[a] - x[b];
    double dy = y[a] - y[b];
    double dz = z[a] - z[b];
    topo->d_a[idx] = a;
    topo->d_b[idx] = b;
    topo->d_rest[idx] = sqrt(dx * dx + dy * dy + dz * dz);
    topo->d_alpha[idx] = alpha * INV_DT2;
}

static void add_bend_constr(
    ClothTopology *topo,
    const double *x,
    const double *y,
    const double *z,
    int a,
    int b,
    double alpha
) {
    int idx = topo->b_len++;
    double dx = x[a] - x[b];
    double dy = y[a] - y[b];
    double dz = z[a] - z[b];
    topo->b_a[idx] = a;
    topo->b_b[idx] = b;
    topo->b_rest[idx] = sqrt(dx * dx + dy * dy + dz * dz);
    topo->b_alpha[idx] = alpha * INV_DT2;
}

static void init_cloth(ClothTopology *topo, ClothState *st) {
    memset(topo, 0, sizeof(*topo));
    memset(st, 0, sizeof(*st));
    for (int i = 0; i < NUM_V; i++) {
        int ix = i % GRID_W;
        int iy = i / GRID_W;
        st->x[i] = ((double)ix - 15.5) * SPACING;
        st->y[i] = 0.5 - (double)iy * SPACING * 0.25;
        st->z[i] = (double)iy * SPACING * 0.95;
        st->px[i] = st->x[i];
        st->py[i] = st->y[i];
        st->pz[i] = st->z[i];
        if (iy == 0 && (ix == 0 || ix == 10 || ix == 21 || ix == 31)) {
            topo->inv_m[i] = 0.0;
        } else {
            topo->inv_m[i] = 1.0;
        }
    }
    for (int iy = 0; iy < GRID_H; iy++) {
        for (int ix = 0; ix < GRID_W; ix++) {
            int idx = iy * GRID_W + ix;
            if (ix + 1 < GRID_W) {
                add_dist_constr(topo, st->x, st->y, st->z, idx, idx + 1, ALPHA_STRUCT);
            }
            if (iy + 1 < GRID_H) {
                add_dist_constr(topo, st->x, st->y, st->z, idx, idx + GRID_W, ALPHA_STRUCT);
            }
            if (ix + 1 < GRID_W && iy + 1 < GRID_H) {
                add_dist_constr(topo, st->x, st->y, st->z, idx, idx + GRID_W + 1, ALPHA_SHEAR);
                add_dist_constr(topo, st->x, st->y, st->z, idx + 1, idx + GRID_W, ALPHA_SHEAR);
            }
        }
    }
    for (int iy = 0; iy < GRID_H; iy++) {
        for (int ix = 0; ix < GRID_W; ix++) {
            int idx = iy * GRID_W + ix;
            if (ix + 2 < GRID_W) {
                add_bend_constr(topo, st->x, st->y, st->z, idx, idx + 2, ALPHA_BEND);
            }
            if (iy + 2 < GRID_H) {
                add_bend_constr(topo, st->x, st->y, st->z, idx, idx + GRID_W * 2, ALPHA_BEND);
            }
        }
    }
}

static void predict_step(const ClothTopology *topo, ClothState *st, int sub_idx) {
    double t = (double)sub_idx * DT;
    for (int i = 0; i < NUM_V; i++) {
        double xi = st->x[i];
        double yi = st->y[i];
        double zi = st->z[i];
        if (topo->inv_m[i] > 0.0) {
            double wx = 0.6 * smooth_wave(yi * 1.7 + t * 1.9);
            double wz = 2.4 + 1.8 * smooth_wave(xi * 1.5 + t * 2.1)
                + 0.9 * smooth_wave(yi * 2.0 - t * 1.3);
            double nvx = st->vx[i] + wx * DT;
            double nvy = st->vy[i] + GRAVITY_Y * DT;
            double nvz = st->vz[i] + wz * DT;
            st->vx[i] = nvx;
            st->vy[i] = nvy;
            st->vz[i] = nvz;
            st->px[i] = xi + nvx * DT;
            st->py[i] = yi + nvy * DT;
            st->pz[i] = zi + nvz * DT;
        } else {
            st->px[i] = xi;
            st->py[i] = yi;
            st->pz[i] = zi;
        }
    }
    for (int c = 0; c < topo->d_len; c++) {
        st->lam_d[c] = 0.0;
    }
    for (int c = 0; c < topo->b_len; c++) {
        st->lam_b[c] = 0.0;
    }
}

static void solve_constraint_group(
    const double *inv_m,
    const int *ca,
    const int *cb,
    const double *crest,
    const double *calpha,
    int n,
    double *px,
    double *py,
    double *pz,
    double *lam
) {
    for (int c = 0; c < n; c++) {
        int a = ca[c];
        int b = cb[c];
        double w1 = inv_m[a];
        double w2 = inv_m[b];
        double wsum = w1 + w2;
        if (wsum > 0.0) {
            double dx = px[a] - px[b];
            double dy = py[a] - py[b];
            double dz = pz[a] - pz[b];
            double d2 = dx * dx + dy * dy + dz * dz;
            if (d2 > EPS_DIST2) {
                double dist = sqrt(d2);
                double atilde = calpha[c];
                double l_old = lam[c];
                double c_val = dist - crest[c];
                double dlam = (0.0 - c_val - atilde * l_old) / (wsum + atilde);
                lam[c] = l_old + dlam;
                double sc = dlam / dist;
                if (w1 > 0.0) {
                    px[a] = px[a] + w1 * sc * dx;
                    py[a] = py[a] + w1 * sc * dy;
                    pz[a] = pz[a] + w1 * sc * dz;
                }
                if (w2 > 0.0) {
                    px[b] = px[b] - w2 * sc * dx;
                    py[b] = py[b] - w2 * sc * dy;
                    pz[b] = pz[b] - w2 * sc * dz;
                }
            }
        }
    }
}

static void project_obstacles(const ClothTopology *topo, ClothState *st) {
    for (int i = 0; i < NUM_V; i++) {
        if (topo->inv_m[i] > 0.0) {
            double x1 = st->px[i];
            double y1 = st->py[i];
            double z1 = st->pz[i];
            double dx = x1 - SPH_X;
            double dy = y1 - SPH_Y;
            double dz = z1 - SPH_Z;
            double d2 = dx * dx + dy * dy + dz * dz;
            if (d2 < SPH_R2 && d2 > EPS_DIST2) {
                double inv_d = SPH_R / sqrt(d2);
                double nx = SPH_X + dx * inv_d;
                double ny = SPH_Y + dy * inv_d;
                double nz = SPH_Z + dz * inv_d;
                st->px[i] = nx;
                st->py[i] = ny;
                st->pz[i] = nz;
                st->sphere_hits++;
                if (ny < FLOOR_Y) {
                    st->py[i] = FLOOR_Y;
                    st->floor_hits++;
                }
            } else if (y1 < FLOOR_Y) {
                st->py[i] = FLOOR_Y;
                st->floor_hits++;
            }
        }
    }
}

static void finish_substep(const ClothTopology *topo, ClothState *st) {
    for (int i = 0; i < NUM_V; i++) {
        if (topo->inv_m[i] > 0.0) {
            double pxi = st->px[i];
            double pyi = st->py[i];
            double pzi = st->pz[i];
            st->vx[i] = (pxi - st->x[i]) * INV_DT * VEL_DAMP;
            st->vy[i] = (pyi - st->y[i]) * INV_DT * VEL_DAMP;
            st->vz[i] = (pzi - st->z[i]) * INV_DT * VEL_DAMP;
            st->x[i] = pxi;
            st->y[i] = pyi;
            st->z[i] = pzi;
        }
    }
}

static void run_substep(const ClothTopology *topo, ClothState *st, int sub_idx) {
    predict_step(topo, st, sub_idx);
    for (int it = 0; it < SOLVER_ITERS; it++) {
        solve_constraint_group(
            topo->inv_m, topo->d_a, topo->d_b, topo->d_rest, topo->d_alpha, topo->d_len,
            st->px, st->py, st->pz, st->lam_d
        );
        solve_constraint_group(
            topo->inv_m, topo->b_a, topo->b_b, topo->b_rest, topo->b_alpha, topo->b_len,
            st->px, st->py, st->pz, st->lam_b
        );
        project_obstacles(topo, st);
    }
    finish_substep(topo, st);
}

static double mean_constr_err(
    const double *x,
    const double *y,
    const double *z,
    const int *ca,
    const int *cb,
    const double *crest,
    int n
) {
    double tot = 0.0;
    for (int c = 0; c < n; c++) {
        int a = ca[c];
        int b = cb[c];
        double dx = x[a] - x[b];
        double dy = y[a] - y[b];
        double dz = z[a] - z[b];
        tot += abs_f64(sqrt(dx * dx + dy * dy + dz * dz) - crest[c]);
    }
    return n > 0 ? (tot / (double)n) : 0.0;
}

static RenderSummary shade_and_digest(const ClothTopology *topo, const ClothState *st) {
    RenderSummary sm;
    sm.avg_d_err = mean_constr_err(st->x, st->y, st->z, topo->d_a, topo->d_b, topo->d_rest, topo->d_len);
    sm.avg_b_err = mean_constr_err(st->x, st->y, st->z, topo->b_a, topo->b_b, topo->b_rest, topo->b_len);
    double ke = 0.0;
    double pe = 0.0;
    int64_t lum = 0;
    Hash64 h = { 3421674724u, 2216829733u };
    for (int i = 0; i < NUM_V; i++) {
        int ix = i % GRID_W;
        int iy = i / GRID_W;
        int il = ix > 0 ? (i - 1) : i;
        int ir = ix + 1 < GRID_W ? (i + 1) : i;
        int iu = iy > 0 ? (i - GRID_W) : i;
        int id = iy + 1 < GRID_H ? (i + GRID_W) : i;
        double tx = st->x[ir] - st->x[il];
        double ty = st->y[ir] - st->y[il];
        double tz = st->z[ir] - st->z[il];
        double bx = st->x[id] - st->x[iu];
        double by = st->y[id] - st->y[iu];
        double bz = st->z[id] - st->z[iu];
        double nx0 = ty * bz - tz * by;
        double ny0 = tz * bx - tx * bz;
        double nz0 = tx * by - ty * bx;
        double nlen = sqrt(nx0 * nx0 + ny0 * ny0 + nz0 * nz0 + 1.0e-18);
        double nx = nx0 / nlen;
        double ny = ny0 / nlen;
        double nz = nz0 / nlen;
        double ndotl = abs_f64(nx * 0.48 + ny * 0.64 + nz * 0.60);
        double ndoth = abs_f64(
            nx * 0.2672612419124244 + ny * 0.3563483225498992 + nz * 0.890870806374748
        );
        double spec2 = ndoth * ndoth;
        double spec = spec2 * spec2 * 0.35;
        int chk = ((ix / 4) + (iy / 4)) % 2;
        double base_r = chk == 0 ? 0.78 : 0.22;
        double base_g = chk == 0 ? 0.24 : 0.46;
        double base_b = chk == 0 ? 0.28 : 0.74;
        int64_t r8 = clamp_int(round_i64((base_r * (0.20 + 0.80 * ndotl) + spec) * 255.0), 0, 255);
        int64_t g8 = clamp_int(round_i64((base_g * (0.20 + 0.80 * ndotl) + spec) * 255.0), 0, 255);
        int64_t b8 = clamp_int(round_i64((base_b * (0.20 + 0.80 * ndotl) + spec) * 255.0), 0, 255);
        lum += (54 * r8 + 183 * g8 + 19 * b8) / 256;
        if (topo->inv_m[i] > 0.0) {
            double vxi = st->vx[i];
            double vyi = st->vy[i];
            double vzi = st->vz[i];
            ke += 0.5 * (vxi * vxi + vyi * vyi + vzi * vzi);
            pe += 9.81 * (st->y[i] + 1.0);
        }
        h = fnv64_i64(h, round_i64(st->x[i] * 100000.0));
        h = fnv64_i64(h, round_i64(st->y[i] * 100000.0));
        h = fnv64_i64(h, round_i64(st->z[i] * 100000.0));
        int64_t rgb = (r8 << 16) | (g8 << 8) | b8;
        h = fnv64_i64(h, rgb);
    }
    sm.ke = ke;
    sm.pe = pe;
    sm.lum_sum = lum;
    sm.digest = h;
    return sm;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    int steps = BASE_STEPS * scale;
    int total_subs = steps * SUBSTEPS;
    ClothTopology *topo = (ClothTopology *)malloc(sizeof(ClothTopology));
    ClothState *st = (ClothState *)malloc(sizeof(ClothState));
    if (topo == NULL || st == NULL) {
        free(topo);
        free(st);
        return 1;
    }
    init_cloth(topo, st);
    for (int s = 0; s < total_subs; s++) {
        run_substep(topo, st, s);
    }
    RenderSummary sm = shade_and_digest(topo, st);
    int64_t ke_e4 = round_i64(sm.ke * 10000.0);
    int64_t pe_e4 = round_i64(sm.pe * 10000.0);
    int64_t derr_e6 = round_i64(sm.avg_d_err * 1000000.0);
    int64_t berr_e6 = round_i64(sm.avg_b_err * 1000000.0);
    printf(
        "render_cloth_xpbd_constraints scale=%d grid=%dx%d steps=%d dist_c=%d bend_c=%d\n"
        "result sphere_hits=%lld floor_hits=%lld lum_sum=%lld ke_e4=%lld pe_e4=%lld"
        " derr_e6=%lld berr_e6=%lld fnv64=%08x%08x\n",
        scale,
        GRID_W,
        GRID_H,
        steps,
        topo->d_len,
        topo->b_len,
        (long long)st->sphere_hits,
        (long long)st->floor_hits,
        (long long)sm.lum_sum,
        (long long)ke_e4,
        (long long)pe_e4,
        (long long)derr_e6,
        (long long)berr_e6,
        (unsigned int)sm.digest.hi,
        (unsigned int)sm.digest.lo
    );
    free(topo);
    free(st);
    return 0;
}
