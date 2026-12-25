/*
 * 3D Weakly Compressible Smoothed-Particle Hydrodynamics (WCSPH) Dam-Break Benchmark.
 *
 * Simulates 512 fluid particles (8x8x8 dam block) in a [0, 1.6] x [0, 1.0] x [0, 0.8] tank
 * using a flat-array Teschner spatial hash grid (1024 buckets, 27-neighbor 3x3x3 cell stencil
 * with exact cell-coordinate collision filtering), 3D M4 cubic-spline kernel and analytical
 * gradient, Tait equation of state (gamma = 7) with non-negative pressure clamping, Monaghan
 * artificial viscosity, XSPH velocity smoothing, and symplectic Euler integration with tank
 * wall restitution and tangential friction.
 *
 * Exact deterministic IEEE-754 operation ordering (-ffp-contract=off, hardware sqrt only,
 * zero libm transcendentals) matching sim_sph_wcsph_3d.zed bit-for-bit.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    DAM_NX = 8,
    DAM_NY = 8,
    DAM_NZ = 8,
    N_PARTICLES = 512,
    BASE_STEPS = 16,
    HASH_SIZE = 1024,
    HASH_MASK = 1023,
    HASH_P1 = 73856093,
    HASH_P2 = 19349663,
    HASH_P3 = 83492791,
    MAX_SCALE = 1000000
};

static const double PI_VAL = 3.14159265358979323846;
static const double DOMAIN_X = 1.6;
static const double DOMAIN_Y = 1.0;
static const double DOMAIN_Z = 0.8;
static const double WALL_EPS = 0.015625;
static const double PARTICLE_DX = 0.0625;
static const double H_RAD = 0.078125;
static const double R_SUP2 = 0.0244140625;
static const double INV_H = 12.8;
static const double INV_CELL = 6.4;
static const double MASS = 0.244140625;
static const double RHO0 = 1000.0;
static const double RHO_MIN = 250.0;
static const double CS_SOUND = 25.0;
static const double TAIT_GAMMA = 7.0;
static const double ALPHA_VISC = 0.12;
static const double XSPH_EPS = 0.05;
static const double GRAV_Y = -9.81;
static const double DT = 0.0005;
static const double RESTIT = 0.4;
static const double TANG_DAMP = 0.96;
static const double R_MIN_EPS = 1.0e-12;
static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

typedef struct {
    double sigma3;
    double dsigma3;
    double tait_b;
    double eta2;
} KernelParams;

typedef struct {
    double x[N_PARTICLES];
    double y[N_PARTICLES];
    double z[N_PARTICLES];
    double vx[N_PARTICLES];
    double vy[N_PARTICLES];
    double vz[N_PARTICLES];
    double rho[N_PARTICLES];
    double prs[N_PARTICLES];
    double p_r2[N_PARTICLES];
    double ax[N_PARTICLES];
    double ay[N_PARTICLES];
    double az[N_PARTICLES];
    double xsph_x[N_PARTICLES];
    double xsph_y[N_PARTICLES];
    double xsph_z[N_PARTICLES];
    int64_t cx[N_PARTICLES];
    int64_t cy[N_PARTICLES];
    int64_t cz[N_PARTICLES];
    int64_t head[HASH_SIZE];
    int64_t next[N_PARTICLES];
    int64_t interactions;
} WcsphState;

static int64_t round_i64(double v) {
    double adj = (v >= 0.0) ? (v + 0.5) : (v - 0.5);
    return (int64_t)adj;
}

static int64_t floor_cell(double coord) {
    double s = coord * INV_CELL;
    int64_t t = (int64_t)s;
    return ((double)t > s) ? (t - 1) : t;
}

static int64_t spatial_hash(int64_t cx, int64_t cy, int64_t cz) {
    uint64_t h1 = ((uint64_t)cx * (uint64_t)HASH_P1) ^ ((uint64_t)cy * (uint64_t)HASH_P2);
    return (int64_t)((h1 ^ ((uint64_t)cz * (uint64_t)HASH_P3)) & (uint64_t)HASH_MASK);
}

static uint64_t fnv64_i64(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        uint64_t b = (u >> (k * 8)) & 0xFFULL;
        h = (h ^ b) * FNV64_PRIME;
    }
    return h;
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (size_t i = 0; s[i] != '\0'; i++) {
        unsigned char b = (unsigned char)s[i];
        if (b < '0' || b > '9') return def_val;
        int64_t nxt = acc * 10 + (int64_t)(b - '0');
        if (nxt > MAX_SCALE) return def_val;
        acc = nxt;
    }
    return (acc > 0) ? acc : def_val;
}

static KernelParams make_kernels(void) {
    KernelParams kp;
    double h3 = (H_RAD * H_RAD) * H_RAD;
    kp.sigma3 = 1.0 / (PI_VAL * h3);
    kp.dsigma3 = kp.sigma3 * INV_H;
    kp.tait_b = (RHO0 * (CS_SOUND * CS_SOUND)) / TAIT_GAMMA;
    kp.eta2 = 0.01 * (H_RAD * H_RAD);
    return kp;
}

static double cubic_w(double q, double sigma3) {
    if (q < 1.0) {
        double q2 = q * q;
        double q3 = q2 * q;
        return sigma3 * ((1.0 - (1.5 * q2)) + (0.75 * q3));
    }
    if (q < 2.0) {
        double t = 2.0 - q;
        double t3 = (t * t) * t;
        return sigma3 * (0.25 * t3);
    }
    return 0.0;
}

static double cubic_dw_dr(double q, double dsigma3) {
    if (q < 1.0) {
        double q2 = q * q;
        return dsigma3 * (((0.0 - 3.0) * q) + (2.25 * q2));
    }
    if (q < 2.0) {
        double t = 2.0 - q;
        return dsigma3 * ((0.0 - 0.75) * (t * t));
    }
    return 0.0;
}

static void init_dam_break(WcsphState *st) {
    for (int i = 0; i < N_PARTICLES; i++) {
        int ix = i % DAM_NX;
        int iy = (i / DAM_NX) % DAM_NY;
        int iz = i / (DAM_NX * DAM_NY);
        int jx = ((i * 7 + 3) % 11) - 5;
        int jz = ((i * 13 + 5) % 11) - 5;
        st->x[i] = (PARTICLE_DX + ((double)ix * PARTICLE_DX)) + ((double)jx * 0.00025);
        st->y[i] = PARTICLE_DX + ((double)iy * PARTICLE_DX);
        st->z[i] = (0.15 + ((double)iz * PARTICLE_DX)) + ((double)jz * 0.00025);
        st->vx[i] = 0.0;
        st->vy[i] = 0.0;
        st->vz[i] = 0.0;
        st->rho[i] = RHO0;
        st->prs[i] = 0.0;
        st->p_r2[i] = 0.0;
        st->ax[i] = 0.0;
        st->ay[i] = 0.0;
        st->az[i] = 0.0;
        st->xsph_x[i] = 0.0;
        st->xsph_y[i] = 0.0;
        st->xsph_z[i] = 0.0;
        st->cx[i] = 0;
        st->cy[i] = 0;
        st->cz[i] = 0;
        st->next[i] = -1;
    }
    for (int b = 0; b < HASH_SIZE; b++) {
        st->head[b] = -1;
    }
    st->interactions = 0;
}

static void build_spatial_hash(WcsphState *st) {
    for (int b = 0; b < HASH_SIZE; b++) {
        st->head[b] = -1;
    }
    for (int i = 0; i < N_PARTICLES; i++) {
        int64_t cx = floor_cell(st->x[i]);
        int64_t cy = floor_cell(st->y[i]);
        int64_t cz = floor_cell(st->z[i]);
        int64_t b = spatial_hash(cx, cy, cz);
        st->cx[i] = cx;
        st->cy[i] = cy;
        st->cz[i] = cz;
        st->next[i] = st->head[b];
        st->head[b] = i;
    }
}

static void compute_density_pressure(WcsphState *st, const KernelParams *kp) {
    for (int i = 0; i < N_PARTICLES; i++) {
        double xi = st->x[i];
        double yi = st->y[i];
        double zi = st->z[i];
        int64_t cxi = st->cx[i];
        int64_t cyi = st->cy[i];
        int64_t czi = st->cz[i];
        double rho_acc = MASS * kp->sigma3;
        for (int64_t dz = -1; dz <= 1; dz++) {
            int64_t ncz = czi + dz;
            for (int64_t dy = -1; dy <= 1; dy++) {
                int64_t ncy = cyi + dy;
                for (int64_t dx = -1; dx <= 1; dx++) {
                    int64_t ncx = cxi + dx;
                    int64_t b = spatial_hash(ncx, ncy, ncz);
                    for (int64_t j = st->head[b]; j >= 0; j = st->next[j]) {
                        if (j != i && st->cx[j] == ncx && st->cy[j] == ncy && st->cz[j] == ncz) {
                            double rx = xi - st->x[j];
                            double ry = yi - st->y[j];
                            double rz = zi - st->z[j];
                            double r2 = ((rx * rx) + (ry * ry)) + (rz * rz);
                            if (r2 < R_SUP2) {
                                double q = sqrt(r2) * INV_H;
                                rho_acc = rho_acc + (MASS * cubic_w(q, kp->sigma3));
                            }
                        }
                    }
                }
            }
        }
        double rho_c = (rho_acc < RHO_MIN) ? RHO_MIN : rho_acc;
        double ratio = rho_c / RHO0;
        double r2 = ratio * ratio;
        double r4 = r2 * r2;
        double r7 = (r4 * r2) * ratio;
        double p_raw = kp->tait_b * (r7 - 1.0);
        double p_c = (p_raw > 0.0) ? p_raw : 0.0;
        st->rho[i] = rho_c;
        st->prs[i] = p_c;
        st->p_r2[i] = p_c / (rho_c * rho_c);
    }
}

static void compute_forces(WcsphState *st, const KernelParams *kp) {
    int64_t inter = 0;
    for (int i = 0; i < N_PARTICLES; i++) {
        double xi = st->x[i];
        double yi = st->y[i];
        double zi = st->z[i];
        double vxi = st->vx[i];
        double vyi = st->vy[i];
        double vzi = st->vz[i];
        double rhoi = st->rho[i];
        double pr2i = st->p_r2[i];
        int64_t cxi = st->cx[i];
        int64_t cyi = st->cy[i];
        int64_t czi = st->cz[i];
        double axi = 0.0;
        double ayi = GRAV_Y;
        double azi = 0.0;
        double xxi = 0.0;
        double xyi = 0.0;
        double xzi = 0.0;
        for (int64_t dz = -1; dz <= 1; dz++) {
            int64_t ncz = czi + dz;
            for (int64_t dy = -1; dy <= 1; dy++) {
                int64_t ncy = cyi + dy;
                for (int64_t dx = -1; dx <= 1; dx++) {
                    int64_t ncx = cxi + dx;
                    int64_t b = spatial_hash(ncx, ncy, ncz);
                    for (int64_t j = st->head[b]; j >= 0; j = st->next[j]) {
                        if (j != i && st->cx[j] == ncx && st->cy[j] == ncy && st->cz[j] == ncz) {
                            double rx = xi - st->x[j];
                            double ry = yi - st->y[j];
                            double rz = zi - st->z[j];
                            double r2 = ((rx * rx) + (ry * ry)) + (rz * rz);
                            if (r2 < R_SUP2 && r2 > R_MIN_EPS) {
                                double r = sqrt(r2);
                                double q = r * INV_H;
                                double rhoj = st->rho[j];
                                double rho_bar = 0.5 * (rhoi + rhoj);
                                double dvx = vxi - st->vx[j];
                                double dvy = vyi - st->vy[j];
                                double dvz = vzi - st->vz[j];
                                double vr = ((dvx * rx) + (dvy * ry)) + (dvz * rz);
                                double pi_ij = 0.0;
                                if (vr < 0.0) {
                                    double mu = (H_RAD * vr) / (r2 + kp->eta2);
                                    pi_ij = ((0.0 - (ALPHA_VISC * CS_SOUND)) * mu) / rho_bar;
                                }
                                double dw = cubic_dw_dr(q, kp->dsigma3);
                                double coeff = (0.0 - MASS) * ((pr2i + st->p_r2[j]) + pi_ij);
                                double gscale = coeff * (dw / r);
                                axi = axi + (gscale * rx);
                                ayi = ayi + (gscale * ry);
                                azi = azi + (gscale * rz);
                                double wij = cubic_w(q, kp->sigma3);
                                double xs = ((XSPH_EPS * MASS) * wij) / rho_bar;
                                xxi = xxi - (xs * dvx);
                                xyi = xyi - (xs * dvy);
                                xzi = xzi - (xs * dvz);
                                inter = inter + 1;
                            }
                        }
                    }
                }
            }
        }
        st->ax[i] = axi;
        st->ay[i] = ayi;
        st->az[i] = azi;
        st->xsph_x[i] = xxi;
        st->xsph_y[i] = xyi;
        st->xsph_z[i] = xzi;
    }
    st->interactions = st->interactions + inter;
}

static void integrate_step(WcsphState *st) {
    double max_x = DOMAIN_X - WALL_EPS;
    double max_y = DOMAIN_Y - WALL_EPS;
    double max_z = DOMAIN_Z - WALL_EPS;
    for (int i = 0; i < N_PARTICLES; i++) {
        double vx = st->vx[i] + (DT * st->ax[i]);
        double vy = st->vy[i] + (DT * st->ay[i]);
        double vz = st->vz[i] + (DT * st->az[i]);
        double x = st->x[i] + (DT * (vx + st->xsph_x[i]));
        double y = st->y[i] + (DT * (vy + st->xsph_y[i]));
        double z = st->z[i] + (DT * (vz + st->xsph_z[i]));
        if (x < WALL_EPS) {
            x = WALL_EPS;
            vx = (0.0 - vx) * RESTIT;
            vy = vy * TANG_DAMP;
            vz = vz * TANG_DAMP;
        } else if (x > max_x) {
            x = max_x;
            vx = (0.0 - vx) * RESTIT;
            vy = vy * TANG_DAMP;
            vz = vz * TANG_DAMP;
        }
        if (y < WALL_EPS) {
            y = WALL_EPS;
            vy = (0.0 - vy) * RESTIT;
            vx = vx * TANG_DAMP;
            vz = vz * TANG_DAMP;
        } else if (y > max_y) {
            y = max_y;
            vy = (0.0 - vy) * RESTIT;
            vx = vx * TANG_DAMP;
            vz = vz * TANG_DAMP;
        }
        if (z < WALL_EPS) {
            z = WALL_EPS;
            vz = (0.0 - vz) * RESTIT;
            vx = vx * TANG_DAMP;
            vy = vy * TANG_DAMP;
        } else if (z > max_z) {
            z = max_z;
            vz = (0.0 - vz) * RESTIT;
            vx = vx * TANG_DAMP;
            vy = vy * TANG_DAMP;
        }
        st->x[i] = x;
        st->y[i] = y;
        st->z[i] = z;
        st->vx[i] = vx;
        st->vy[i] = vy;
        st->vz[i] = vz;
    }
}

int main(int argc, char **argv) {
    int64_t scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int64_t steps = scale * BASE_STEPS;
    KernelParams kp = make_kernels();
    WcsphState *st = (WcsphState *)calloc(1, sizeof(WcsphState));
    if (!st) return 1;
    init_dam_break(st);
    for (int64_t s = 0; s < steps; s++) {
        build_spatial_hash(st);
        compute_density_pressure(st, &kp);
        compute_forces(st, &kp);
        integrate_step(st);
    }

    double ke = 0.0;
    double sum_rho = 0.0;
    double max_p = 0.0;
    double max_v2 = 0.0;
    uint64_t h = FNV64_OFFSET;
    for (int i = 0; i < N_PARTICLES; i++) {
        double vxi = st->vx[i];
        double vyi = st->vy[i];
        double vzi = st->vz[i];
        double rhoi = st->rho[i];
        double pi = st->prs[i];
        double v2 = ((vxi * vxi) + (vyi * vyi)) + (vzi * vzi);
        ke = ke + ((0.5 * MASS) * v2);
        sum_rho = sum_rho + rhoi;
        if (pi > max_p) max_p = pi;
        if (v2 > max_v2) max_v2 = v2;
        h = fnv64_i64(h, round_i64(st->x[i] * 1.0e6));
        h = fnv64_i64(h, round_i64(st->y[i] * 1.0e6));
        h = fnv64_i64(h, round_i64(st->z[i] * 1.0e6));
        h = fnv64_i64(h, round_i64(vxi * 1.0e6));
        h = fnv64_i64(h, round_i64(vyi * 1.0e6));
        h = fnv64_i64(h, round_i64(vzi * 1.0e6));
        h = fnv64_i64(h, round_i64(rhoi * 1.0e3));
        h = fnv64_i64(h, round_i64(pi * 1.0e3));
    }

    double mean_rho = sum_rho / (double)N_PARTICLES;
    double max_speed = sqrt(max_v2);
    printf("sim_sph_wcsph_3d scale=%lld particles=%d steps=%lld hash=%d\n",
           (long long)scale, N_PARTICLES, (long long)steps, HASH_SIZE);
    printf("result ke_e6=%lld mean_rho_e6=%lld max_p_e3=%lld max_speed_e6=%lld "
           "interactions=%lld fnv64=%016llx\n",
           (long long)round_i64(ke * 1.0e6),
           (long long)round_i64(mean_rho * 1.0e6),
           (long long)round_i64(max_p * 1.0e3),
           (long long)round_i64(max_speed * 1.0e6),
           (long long)st->interactions,
           (unsigned long long)h);

    free(st);
    return 0;
}
