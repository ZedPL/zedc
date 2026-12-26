/* 2D Yee-Grid Maxwell EM FDTD Wave Propagation with Berenger Split-Field PML.
 *
 * Evolves 2D TMz staggered electromagnetic fields (Ez = Ezx + Ezy, Hx, Hy) on a
 * 160x160 Yee grid (Courant S = 0.5) surrounded by a 16-cell cubically graded
 * Berenger Split-Field Perfectly Matched Layer (PML) on all 4 boundaries.
 * Interior contains a dielectric focusing cylinder (eps_r = 2.25), high-index
 * dielectric slab (eps_r = 4.0), lossy absorber block (eps_r = 3.0), and a
 * metallic PEC scatterer cylinder driven by a phased rational Ricker dipole.
 *
 * Clean C99 reference:
 *   gcc -O3 -Wall -Wextra -Werror sim_fdtd_maxwell_2d_pml.c -o c_bin -lm
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    GRID_NX = 160,
    GRID_NY = 160,
    CELLS = GRID_NX * GRID_NY,
    PML_W = 16,
    BASE_STEPS = 240
};

static const double COURANT_S = 0.5;
static const double PML_SMAX = 0.45;
static const double LOSS_SIGMA = 0.04;

static inline int idx2(int x, int y) {
    return y * GRID_NX + x;
}

static inline double dabs(double x) {
    return x < 0.0 ? (0.0 - x) : x;
}

static inline int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? (x + 0.5) : (x - 0.5));
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !*s) {
        return def_val;
    }
    int64_t acc = 0;
    for (const unsigned char *p = (const unsigned char *)s; *p; ++p) {
        if (*p < '0' || *p > '9') {
            return def_val;
        }
        int64_t next = acc * 10 + (int64_t)(*p - '0');
        if (next > 1000000) {
            return def_val;
        }
        acc = next;
    }
    return acc > 0 ? (int)acc : def_val;
}

static int parse_scale_args(int argc, char **argv) {
    int scale = 1;
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            scale = parse_pos_int(argv[i + 1], 1);
            i += 1;
        } else if (i == 1) {
            scale = parse_pos_int(argv[i], 1);
        }
    }
    return scale;
}

static void fnv_fold_i64(uint32_t *hi, uint32_t *lo, int64_t v) {
    uint64_t u = (uint64_t)v;
    uint32_t h = *hi;
    uint32_t l = *lo;
    for (int k = 0; k < 8; ++k) {
        uint64_t xlo = (uint64_t)(l ^ (uint32_t)((u >> (k * 8)) & 255u));
        uint64_t plo = xlo * 435u;
        uint64_t nh = (uint64_t)h * 435u + (plo >> 32) + ((xlo & 16777215u) << 8);
        h = (uint32_t)(nh & 0xFFFFFFFFu);
        l = (uint32_t)(plo & 0xFFFFFFFFu);
    }
    *hi = h;
    *lo = l;
}

static void fmt_fixed6(char *buf, size_t cap, double v) {
    int64_t q = round_i64(v * 1000000.0);
    if (q == 0) {
        snprintf(buf, cap, "0.000000");
        return;
    }
    int neg = q < 0;
    uint64_t aq = neg ? (uint64_t)(0 - q) : (uint64_t)q;
    snprintf(buf, cap, "%s%llu.%06llu", neg ? "-" : "",
             (unsigned long long)(aq / 1000000u),
             (unsigned long long)(aq % 1000000u));
}

static double pml_sigma(double pos, int n_axis) {
    double w = (double)PML_W;
    double depth = 0.0;
    if (pos < w) {
        depth = (w - pos) / w;
    } else if (pos > (double)(n_axis - 1) - w) {
        depth = (pos - ((double)(n_axis - 1) - w)) / w;
    }
    if (depth <= 0.0) {
        return 0.0;
    }
    return PML_SMAX * depth * depth * depth;
}

typedef struct {
    double *cax;
    double *cbx;
    double *cay;
    double *cby;
    double *dax;
    double *dbx;
    double *day;
    double *dby;
    double *eps_r;
} Coeffs;

typedef struct {
    double *ez;
    double *ezx;
    double *ezy;
    double *hx;
    double *hy;
} Fields;

static double *alloc_zeros(int n) {
    double *p = (double *)calloc((size_t)n, sizeof(double));
    if (!p) {
        fprintf(stderr, "oom\n");
        exit(1);
    }
    return p;
}

static Coeffs init_coeffs(void) {
    Coeffs c;
    c.cax = alloc_zeros(CELLS);
    c.cbx = alloc_zeros(CELLS);
    c.cay = alloc_zeros(CELLS);
    c.cby = alloc_zeros(CELLS);
    c.dax = alloc_zeros(GRID_NX);
    c.dbx = alloc_zeros(GRID_NX);
    c.day = alloc_zeros(GRID_NY);
    c.dby = alloc_zeros(GRID_NY);
    c.eps_r = alloc_zeros(CELLS);

    for (int x = 0; x < GRID_NX; ++x) {
        double sxm = pml_sigma((double)x + 0.5, GRID_NX);
        c.dax[x] = (1.0 - sxm) / (1.0 + sxm);
        c.dbx[x] = COURANT_S / (1.0 + sxm);
    }
    for (int y = 0; y < GRID_NY; ++y) {
        double sym = pml_sigma((double)y + 0.5, GRID_NY);
        c.day[y] = (1.0 - sym) / (1.0 + sym);
        c.dby[y] = COURANT_S / (1.0 + sym);
    }

    for (int y = 0; y < GRID_NY; ++y) {
        double sy = pml_sigma((double)y, GRID_NY);
        for (int x = 0; x < GRID_NX; ++x) {
            double sx = pml_sigma((double)x, GRID_NX);
            int ci = idx2(x, y);
            int lx = x - 86;
            int ly = y - 80;
            int px = x - 64;
            int py = y - 100;
            int is_pec = (px * px + py * py <= 49) ? 1 : 0;
            int is_loss = (x >= 60 && x <= 70 && y >= 50 && y <= 64) ? 1 : 0;
            double er = 1.0;
            if (lx * lx + ly * ly <= 324) {
                er = 2.25;
            } else if (x >= 110 && x <= 120 && y >= 42 && y <= 118) {
                er = 4.0;
            } else if (is_loss) {
                er = 3.0;
            }
            c.eps_r[ci] = er;
            if (is_pec) {
                c.cax[ci] = 0.0;
                c.cbx[ci] = 0.0;
                c.cay[ci] = 0.0;
                c.cby[ci] = 0.0;
            } else {
                double ex_loss = (sx + (is_loss ? LOSS_SIGMA : 0.0)) / er;
                double ey_loss = (sy + (is_loss ? LOSS_SIGMA : 0.0)) / er;
                c.cax[ci] = (1.0 - ex_loss) / (1.0 + ex_loss);
                c.cbx[ci] = (COURANT_S / er) / (1.0 + ex_loss);
                c.cay[ci] = (1.0 - ey_loss) / (1.0 + ey_loss);
                c.cby[ci] = (COURANT_S / er) / (1.0 + ey_loss);
            }
        }
    }
    return c;
}

static void step_fdtd(Fields *f, const Coeffs *c, int step) {
    /* Update Hx at (x, y + 1/2) */
    for (int y = 0; y < GRID_NY - 1; ++y) {
        double da = c->day[y];
        double db = c->dby[y];
        int row = y * GRID_NX;
        int next_row = (y + 1) * GRID_NX;
        for (int x = 0; x < GRID_NX; ++x) {
            int ci = row + x;
            f->hx[ci] = da * f->hx[ci] - db * (f->ez[next_row + x] - f->ez[ci]);
        }
    }

    /* Update Hy at (x + 1/2, y) */
    for (int y = 0; y < GRID_NY; ++y) {
        int row = y * GRID_NX;
        for (int x = 0; x < GRID_NX - 1; ++x) {
            int ci = row + x;
            f->hy[ci] = c->dax[x] * f->hy[ci] + c->dbx[x] * (f->ez[ci + 1] - f->ez[ci]);
        }
    }

    /* Update split Ezx, Ezy and total Ez = Ezx + Ezy on interior (PEC outer wall) */
    for (int y = 1; y < GRID_NY - 1; ++y) {
        int row = y * GRID_NX;
        int prev_row = (y - 1) * GRID_NX;
        for (int x = 1; x < GRID_NX - 1; ++x) {
            int ci = row + x;
            double nvx = c->cax[ci] * f->ezx[ci] + c->cbx[ci] * (f->hy[ci] - f->hy[ci - 1]);
            double nvy = c->cay[ci] * f->ezy[ci] - c->cby[ci] * (f->hx[ci] - f->hx[prev_row + x]);
            f->ezx[ci] = nvx;
            f->ezy[ci] = nvy;
            f->ez[ci] = nvx + nvy;
        }
    }

    /* Inject phased zero-DC rational Ricker dipole source */
    double u = ((double)step - 24.0) / 8.0;
    double u2 = u * u;
    double d = 1.0 + u2;
    double d2 = d * d;
    double pulse = (1.0 - 2.0 * u2) / (d2 * d2);
    int s0 = idx2(44, 80);
    int s1 = idx2(44, 86);
    f->ezx[s0] += 0.5 * pulse;
    f->ezy[s0] += 0.5 * pulse;
    f->ez[s0] = f->ezx[s0] + f->ezy[s0];
    f->ezx[s1] += 0.25 * pulse;
    f->ezy[s1] += 0.25 * pulse;
    f->ez[s1] = f->ezx[s1] + f->ezy[s1];
}

int main(int argc, char **argv) {
    int scale = parse_scale_args(argc, argv);
    int steps = BASE_STEPS * scale;

    Coeffs c = init_coeffs();
    Fields f;
    f.ez = alloc_zeros(CELLS);
    f.ezx = alloc_zeros(CELLS);
    f.ezy = alloc_zeros(CELLS);
    f.hx = alloc_zeros(CELLS);
    f.hy = alloc_zeros(CELLS);

    for (int step = 0; step < steps; ++step) {
        step_fdtd(&f, &c, step);
    }

    double e_int = 0.0;
    double e_pml = 0.0;
    double h_en = 0.0;
    double max_ez = 0.0;
    uint32_t hi = 3421674724u;
    uint32_t lo = 2216829733u;

    for (int y = 0; y < GRID_NY; ++y) {
        int in_y = (y >= PML_W && y < GRID_NY - PML_W) ? 1 : 0;
        for (int x = 0; x < GRID_NX; ++x) {
            int ci = idx2(x, y);
            int in_core = (in_y && x >= PML_W && x < GRID_NX - PML_W) ? 1 : 0;
            double ezv = f.ez[ci];
            double ezxv = f.ezx[ci];
            double ezyv = f.ezy[ci];
            double hxv = f.hx[ci];
            double hyv = f.hy[ci];
            double e2 = c.eps_r[ci] * (ezv * ezv);
            if (in_core) {
                e_int += e2;
            } else {
                e_pml += e2;
            }
            h_en += hxv * hxv + hyv * hyv;
            double ae = dabs(ezv);
            if (ae > max_ez) {
                max_ez = ae;
            }
            fnv_fold_i64(&hi, &lo, round_i64(ezv * 1.0e9));
            fnv_fold_i64(&hi, &lo, round_i64(ezxv * 1.0e9));
            fnv_fold_i64(&hi, &lo, round_i64(ezyv * 1.0e9));
            fnv_fold_i64(&hi, &lo, round_i64(hxv * 1.0e9));
            fnv_fold_i64(&hi, &lo, round_i64(hyv * 1.0e9));
        }
    }

    char s_eint[64], s_epml[64], s_hen[64], s_max[64], s_pt[64], s_ps[64], s_pp[64];
    fmt_fixed6(s_eint, sizeof(s_eint), 0.5 * e_int);
    fmt_fixed6(s_epml, sizeof(s_epml), 0.5 * e_pml);
    fmt_fixed6(s_hen, sizeof(s_hen), 0.5 * h_en);
    fmt_fixed6(s_max, sizeof(s_max), max_ez);
    fmt_fixed6(s_pt, sizeof(s_pt), f.ez[idx2(128, 80)]);
    fmt_fixed6(s_ps, sizeof(s_ps), f.ez[idx2(76, 114)]);
    fmt_fixed6(s_pp, sizeof(s_pp), f.ez[idx2(150, 80)]);

    printf("sim_fdtd_maxwell_2d_pml scale=%d nx=%d ny=%d pml=%d steps=%d\n",
           scale, GRID_NX, GRID_NY, PML_W, steps);
    printf("result e_int=%s e_pml=%s h_en=%s max_ez=%s p_trans=%s p_scat=%s p_pml=%s fnv64=%08x%08x\n",
           s_eint, s_epml, s_hen, s_max, s_pt, s_ps, s_pp, hi, lo);

    free(c.cax);
    free(c.cbx);
    free(c.cay);
    free(c.cby);
    free(c.dax);
    free(c.dbx);
    free(c.day);
    free(c.dby);
    free(c.eps_r);
    free(f.ez);
    free(f.ezx);
    free(f.ezy);
    free(f.hx);
    free(f.hy);
    return 0;
}
