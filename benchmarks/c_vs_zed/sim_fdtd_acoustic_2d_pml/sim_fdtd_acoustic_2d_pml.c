/*
 * 2D Staggered-Grid Acoustic Pressure/Velocity FDTD with Split-Field PML
 * Absorbing Sponge Layer Benchmark (Strict C99).
 *
 * Deterministic workload (zero external inputs):
 *   - Grid: 128x128 staggered Virieux/Yee acoustic grid (CELLS = 16384),
 *     PML_W = 16 cubically graded absorbing sponge on all 4 boundaries,
 *     STEPS = 60 time steps per shot across N_SHOTS = 10 seismic survey
 *     emitter positions (dt = 0.4, dx = dy = 1.0, CFL <= 0.5).
 *   - Heterogeneous 2D acoustic medium:
 *       1. Background water-like medium (rho = 1.0, c = 1.0, kappa = 1.0)
 *       2. Low-velocity circular acoustic lens at (76, 56), r = 14
 *          (rho = 1.2, c = 0.75, kappa = 0.675)
 *       3. High-impedance dense reflector slab x in [92..100], y in [28..100]
 *          (rho = 2.5, c = 1.25, kappa = 3.90625)
 *       4. Attenuating porous sediment block x in [40..54], y in [76..94]
 *          (rho = 1.5, c = 0.85, kappa = 1.08375, gamma_loss = 0.03)
 *       5. Rigid zero-velocity circular scatterer at (64, 34), r = 6
 *   - Phased zero-DC rational Ricker acoustic dipole emitter swept across
 *     10 survey positions; exact IEEE-754 bit-cast uint64 FNV-1a checksum
 *     chained across all 5 field arrays after every shot.
 *   - Strict IEEE-754 non-contracting f64 arithmetic (-ffp-contract=off).
 *
 * Bit-exact parity with Pure Zed (`sim_fdtd_acoustic_2d_pml.zed`).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    GRID_NX = 128,
    GRID_NY = 128,
    CELLS = GRID_NX * GRID_NY,
    PML_W = 16,
    STEPS = 60,
    N_SHOTS = 10
};

static const double DT = 0.4;
static const double PML_SMAX = 0.45;
static const double LOSS_GAMMA = 0.03;
static const uint64_t FNV64_OFFSET = 0xcbf29ce484222325ULL;
static const uint64_t FNV64_PRIME = 0x00000100000001b3ULL;

typedef struct {
    double *avx;
    double *bvx;
    double *avy;
    double *bvy;
    double *cpx;
    double *dpx;
    double *cpy;
    double *dpy;
    double *inv_kappa;
    double *rho;
} Coeffs;

typedef struct {
    double *p;
    double *px;
    double *py;
    double *vx;
    double *vy;
} Fields;

static inline int idx2(int x, int y) {
    return y * GRID_NX + x;
}

static inline double dabs(double x) {
    return x < 0.0 ? (0.0 - x) : x;
}

static inline int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? (x + 0.5) : (x - 0.5));
}

static double *alloc_zeros(int n) {
    double *ptr = (double *)calloc((size_t)n, sizeof(double));
    if (!ptr) {
        fprintf(stderr, "oom\n");
        exit(1);
    }
    return ptr;
}

static void zero_slice(double *a, int n) {
    for (int i = 0; i < n; ++i) {
        a[i] = 0.0;
    }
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
    for (int i = 0; i < n; ++i) {
        h = fnv64_mix_u64(h, f64_to_u64_bits(arr[i]));
    }
    return h;
}

static void fmt_fixed6(char *buf, size_t cap, double v) {
    int64_t q = round_i64(v * 1000000.0);
    if (q == 0) {
        snprintf(buf, cap, "0.000000");
        return;
    }
    int neg = q < 0;
    uint64_t aq = neg ? (uint64_t)(0 - q) : (uint64_t)q;
    snprintf(
        buf,
        cap,
        "%s%llu.%06llu",
        neg ? "-" : "",
        (unsigned long long)(aq / 1000000ULL),
        (unsigned long long)(aq % 1000000ULL)
    );
}

static double pml_sigma(double pos, int n_axis) {
    double w = (double)PML_W;
    double lim = (double)(n_axis - 1) - w;
    double depth = 0.0;
    if (pos < w) {
        depth = (w - pos) / w;
    } else if (pos > lim) {
        depth = (pos - lim) / w;
    }
    if (depth <= 0.0) {
        return 0.0;
    }
    return PML_SMAX * depth * depth * depth;
}

static int cell_is_rigid(int x, int y) {
    int rx = x - 64;
    int ry = y - 34;
    return (rx * rx + ry * ry <= 36) ? 1 : 0;
}

static int cell_is_lossy(int x, int y) {
    return (x >= 40 && x <= 54 && y >= 76 && y <= 94) ? 1 : 0;
}

static double cell_rho(int x, int y) {
    int lx = x - 76;
    int ly = y - 56;
    if (lx * lx + ly * ly <= 196) {
        return 1.2;
    }
    if (x >= 92 && x <= 100 && y >= 28 && y <= 100) {
        return 2.5;
    }
    if (cell_is_lossy(x, y)) {
        return 1.5;
    }
    return 1.0;
}

static double cell_kappa(int x, int y) {
    int lx = x - 76;
    int ly = y - 56;
    if (lx * lx + ly * ly <= 196) {
        return 0.675;
    }
    if (x >= 92 && x <= 100 && y >= 28 && y <= 100) {
        return 3.90625;
    }
    if (cell_is_lossy(x, y)) {
        return 1.08375;
    }
    return 1.0;
}

static Coeffs init_coeffs(void) {
    Coeffs c;
    c.avx = alloc_zeros(CELLS);
    c.bvx = alloc_zeros(CELLS);
    c.avy = alloc_zeros(CELLS);
    c.bvy = alloc_zeros(CELLS);
    c.cpx = alloc_zeros(CELLS);
    c.dpx = alloc_zeros(CELLS);
    c.cpy = alloc_zeros(CELLS);
    c.dpy = alloc_zeros(CELLS);
    c.inv_kappa = alloc_zeros(CELLS);
    c.rho = alloc_zeros(CELLS);

    for (int y = 0; y < GRID_NY; ++y) {
        double sy = pml_sigma((double)y, GRID_NY);
        double sy_half = pml_sigma((double)y + 0.5, GRID_NY);
        for (int x = 0; x < GRID_NX; ++x) {
            double sx = pml_sigma((double)x, GRID_NX);
            double sx_half = pml_sigma((double)x + 0.5, GRID_NX);
            int ci = idx2(x, y);
            int rigid = cell_is_rigid(x, y);
            int lossy = cell_is_lossy(x, y);
            double rho_c = cell_rho(x, y);
            double kap_c = cell_kappa(x, y);
            c.rho[ci] = rho_c;
            c.inv_kappa[ci] = 1.0 / kap_c;

            double extra_loss = lossy ? LOSS_GAMMA : 0.0;
            double ax = 0.5 * DT * (sx + extra_loss);
            double ay = 0.5 * DT * (sy + extra_loss);
            if (rigid) {
                c.cpx[ci] = 0.0;
                c.dpx[ci] = 0.0;
                c.cpy[ci] = 0.0;
                c.dpy[ci] = 0.0;
            } else {
                c.cpx[ci] = (1.0 - ax) / (1.0 + ax);
                c.dpx[ci] = (kap_c * DT) / (1.0 + ax);
                c.cpy[ci] = (1.0 - ay) / (1.0 + ay);
                c.dpy[ci] = (kap_c * DT) / (1.0 + ay);
            }

            if (x < GRID_NX - 1) {
                int rigid_x = rigid || cell_is_rigid(x + 1, y);
                if (rigid_x) {
                    c.avx[ci] = 0.0;
                    c.bvx[ci] = 0.0;
                } else {
                    double rho_hx = 0.5 * (rho_c + cell_rho(x + 1, y));
                    double avx_s = 0.5 * DT * (sx_half + extra_loss);
                    c.avx[ci] = (1.0 - avx_s) / (1.0 + avx_s);
                    c.bvx[ci] = (DT / rho_hx) / (1.0 + avx_s);
                }
            }

            if (y < GRID_NY - 1) {
                int rigid_y = rigid || cell_is_rigid(x, y + 1);
                if (rigid_y) {
                    c.avy[ci] = 0.0;
                    c.bvy[ci] = 0.0;
                } else {
                    double rho_hy = 0.5 * (rho_c + cell_rho(x, y + 1));
                    double avy_s = 0.5 * DT * (sy_half + extra_loss);
                    c.avy[ci] = (1.0 - avy_s) / (1.0 + avy_s);
                    c.bvy[ci] = (DT / rho_hy) / (1.0 + avy_s);
                }
            }
        }
    }
    return c;
}

static void step_fdtd(Fields *f, const Coeffs *c, int step, int src_x, int src_y) {
    /* Update staggered particle velocity vx at (x + 1/2, y) */
    for (int y = 0; y < GRID_NY; ++y) {
        int row = y * GRID_NX;
        for (int x = 0; x < GRID_NX - 1; ++x) {
            int ci = row + x;
            f->vx[ci] = c->avx[ci] * f->vx[ci] - c->bvx[ci] * (f->p[ci + 1] - f->p[ci]);
        }
    }

    /* Update staggered particle velocity vy at (x, y + 1/2) */
    for (int y = 0; y < GRID_NY - 1; ++y) {
        int row = y * GRID_NX;
        int next_row = (y + 1) * GRID_NX;
        for (int x = 0; x < GRID_NX; ++x) {
            int ci = row + x;
            f->vy[ci] = c->avy[ci] * f->vy[ci] - c->bvy[ci] * (f->p[next_row + x] - f->p[ci]);
        }
    }

    /* Update split pressure px, py and total pressure p = px + py on interior */
    for (int y = 1; y < GRID_NY - 1; ++y) {
        int row = y * GRID_NX;
        int prev_row = (y - 1) * GRID_NX;
        for (int x = 1; x < GRID_NX - 1; ++x) {
            int ci = row + x;
            double npx = c->cpx[ci] * f->px[ci] - c->dpx[ci] * (f->vx[ci] - f->vx[ci - 1]);
            double npy = c->cpy[ci] * f->py[ci] - c->dpy[ci] * (f->vy[ci] - f->vy[prev_row + x]);
            f->px[ci] = npx;
            f->py[ci] = npy;
            f->p[ci] = npx + npy;
        }
    }

    /* Inject phased zero-DC rational Ricker acoustic dipole source */
    double u = ((double)step - 16.0) / 6.0;
    double u2 = u * u;
    double d = 1.0 + u2;
    double d2 = d * d;
    double pulse = (1.0 - 2.0 * u2) / (d2 * d2);
    int s0 = idx2(src_x, src_y);
    int s1 = idx2(src_x, src_y + 6);
    f->px[s0] = f->px[s0] + 0.5 * pulse;
    f->py[s0] = f->py[s0] + 0.5 * pulse;
    f->p[s0] = f->px[s0] + f->py[s0];
    f->px[s1] = f->px[s1] + 0.25 * pulse;
    f->py[s1] = f->py[s1] + 0.25 * pulse;
    f->p[s1] = f->px[s1] + f->py[s1];
}

int main(void) {
    Coeffs c = init_coeffs();
    Fields f;
    f.p = alloc_zeros(CELLS);
    f.px = alloc_zeros(CELLS);
    f.py = alloc_zeros(CELLS);
    f.vx = alloc_zeros(CELLS);
    f.vy = alloc_zeros(CELLS);

    double total_e_pot_int = 0.0;
    double total_e_pot_pml = 0.0;
    double total_e_kin = 0.0;
    double max_p = 0.0;
    uint64_t fnv = FNV64_OFFSET;

    for (int shot = 0; shot < N_SHOTS; ++shot) {
        zero_slice(f.p, CELLS);
        zero_slice(f.px, CELLS);
        zero_slice(f.py, CELLS);
        zero_slice(f.vx, CELLS);
        zero_slice(f.vy, CELLS);

        int src_x = 24 + shot * 8;
        int src_y = 44 + (shot % 3) * 20;
        for (int step = 0; step < STEPS; ++step) {
            step_fdtd(&f, &c, step, src_x, src_y);
        }

        double e_pot_int = 0.0;
        double e_pot_pml = 0.0;
        double e_kin = 0.0;
        for (int y = 0; y < GRID_NY; ++y) {
            int in_y = (y >= PML_W && y < GRID_NY - PML_W) ? 1 : 0;
            for (int x = 0; x < GRID_NX; ++x) {
                int ci = idx2(x, y);
                int in_core = (in_y && x >= PML_W && x < GRID_NX - PML_W) ? 1 : 0;
                double pv = f.p[ci];
                double vxv = f.vx[ci];
                double vyv = f.vy[ci];
                double ep = (pv * pv) * c.inv_kappa[ci];
                if (in_core) {
                    e_pot_int = e_pot_int + ep;
                } else {
                    e_pot_pml = e_pot_pml + ep;
                }
                e_kin = e_kin + c.rho[ci] * (vxv * vxv + vyv * vyv);
                double ap = dabs(pv);
                if (ap > max_p) {
                    max_p = ap;
                }
            }
        }
        total_e_pot_int = total_e_pot_int + 0.5 * e_pot_int;
        total_e_pot_pml = total_e_pot_pml + 0.5 * e_pot_pml;
        total_e_kin = total_e_kin + 0.5 * e_kin;

        fnv = fnv64_f64_slice(fnv, f.p, CELLS);
        fnv = fnv64_f64_slice(fnv, f.px, CELLS);
        fnv = fnv64_f64_slice(fnv, f.py, CELLS);
        fnv = fnv64_f64_slice(fnv, f.vx, CELLS);
        fnv = fnv64_f64_slice(fnv, f.vy, CELLS);
    }

    char s_eint[64];
    char s_epml[64];
    char s_ekin[64];
    char s_maxp[64];
    char s_plens[64];
    char s_pslab[64];
    char s_ppml[64];
    fmt_fixed6(s_eint, sizeof(s_eint), total_e_pot_int);
    fmt_fixed6(s_epml, sizeof(s_epml), total_e_pot_pml);
    fmt_fixed6(s_ekin, sizeof(s_ekin), total_e_kin);
    fmt_fixed6(s_maxp, sizeof(s_maxp), max_p);
    fmt_fixed6(s_plens, sizeof(s_plens), f.p[idx2(80, 52)]);
    fmt_fixed6(s_pslab, sizeof(s_pslab), f.p[idx2(104, 44)]);
    fmt_fixed6(s_ppml, sizeof(s_ppml), f.p[idx2(114, 44)]);

    printf(
        "sim_fdtd_acoustic_2d_pml nx=%d ny=%d pml=%d steps=%d shots=%d\n"
        "result e_pot_int=%s e_pot_pml=%s e_kin=%s max_p=%s "
        "p_lens=%s p_slab=%s p_pml=%s fnv64=%016llx\n",
        GRID_NX,
        GRID_NY,
        PML_W,
        STEPS,
        N_SHOTS,
        s_eint,
        s_epml,
        s_ekin,
        s_maxp,
        s_plens,
        s_pslab,
        s_ppml,
        (unsigned long long)fnv
    );

    free(c.avx);
    free(c.bvx);
    free(c.avy);
    free(c.bvy);
    free(c.cpx);
    free(c.dpx);
    free(c.cpy);
    free(c.dpy);
    free(c.inv_kappa);
    free(c.rho);
    free(f.p);
    free(f.px);
    free(f.py);
    free(f.vx);
    free(f.vy);
    return 0;
}
