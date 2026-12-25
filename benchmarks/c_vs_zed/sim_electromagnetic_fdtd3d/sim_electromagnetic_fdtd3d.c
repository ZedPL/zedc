/* 3D Yee-Grid Maxwell FDTD Electromagnetic Wave Propagation with Mur Absorbing Boundaries.
 *
 * Clean C99 reference benchmark:
 *   gcc -std=c99 -O3 -march=native -ffp-contract=off sim_electromagnetic_fdtd3d.c -o fdtd3d_c -lm
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    GRID_N = 24,
    GRID_N2 = GRID_N * GRID_N,
    CELLS = GRID_N * GRID_N * GRID_N,
    MUR_LEN = 24 * GRID_N2,
    BASE_STEPS = 24
};

static const double COURANT_S = 0.5;
static const double DB_COEFF = 0.5;
static const double MUR_C = (0.5 - 1.0) / (0.5 + 1.0);

static inline int idx3(int i, int j, int k) {
    return (k * GRID_N + j) * GRID_N + i;
}

static inline double dabs(double x) {
    return x < 0.0 ? (0.0 - x) : x;
}

static inline int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? (x + 0.5) : (x - 0.5));
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !*s) return def_val;
    int64_t acc = 0;
    for (const unsigned char *p = (const unsigned char *)s; *p; ++p) {
        if (*p < '0' || *p > '9') return def_val;
        int64_t next = acc * 10 + (int64_t)(*p - '0');
        if (next > 1000000) return def_val;
        acc = next;
    }
    return acc > 0 ? (int)acc : def_val;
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

static void init_materials(double *cb, double *eps_r) {
    for (int k = 0; k < GRID_N; ++k) {
        for (int j = 0; j < GRID_N; ++j) {
            for (int i = 0; i < GRID_N; ++i) {
                int id = idx3(i, j, k);
                int dx = i - 14;
                int dy = j - 12;
                int dz = k - 12;
                int d2 = dx * dx + dy * dy + dz * dz;
                double er = 1.0;
                if (d2 <= 16) {
                    er = 2.25;
                } else if (i >= 16 && i <= 18 && j >= 8 && j <= 16 && k >= 8 && k <= 16) {
                    er = 4.0;
                }
                eps_r[id] = er;
                cb[id] = COURANT_S / er;
            }
        }
    }
}

static void update_hx(double *hx, const double *ey, const double *ez) {
    for (int k = 0; k < GRID_N - 1; ++k) {
        for (int j = 0; j < GRID_N - 1; ++j) {
            for (int i = 0; i < GRID_N; ++i) {
                int id = idx3(i, j, k);
                double curl = (ez[id + GRID_N] - ez[id]) - (ey[id + GRID_N2] - ey[id]);
                hx[id] = hx[id] - DB_COEFF * curl;
            }
        }
    }
}

static void update_hy(double *hy, const double *ex, const double *ez) {
    for (int k = 0; k < GRID_N - 1; ++k) {
        for (int j = 0; j < GRID_N; ++j) {
            for (int i = 0; i < GRID_N - 1; ++i) {
                int id = idx3(i, j, k);
                double curl = (ex[id + GRID_N2] - ex[id]) - (ez[id + 1] - ez[id]);
                hy[id] = hy[id] - DB_COEFF * curl;
            }
        }
    }
}

static void update_hz(double *hz, const double *ex, const double *ey) {
    for (int k = 0; k < GRID_N; ++k) {
        for (int j = 0; j < GRID_N - 1; ++j) {
            for (int i = 0; i < GRID_N - 1; ++i) {
                int id = idx3(i, j, k);
                double curl = (ey[id + 1] - ey[id]) - (ex[id + GRID_N] - ex[id]);
                hz[id] = hz[id] - DB_COEFF * curl;
            }
        }
    }
}

static void save_mur_x(double *mur, const double *ey, const double *ez) {
    for (int j = 0; j < GRID_N; ++j) {
        for (int k = 0; k < GRID_N; ++k) {
            int p = j * GRID_N + k;
            int b0 = idx3(0, j, k);
            int i0 = idx3(1, j, k);
            int b1 = idx3(GRID_N - 1, j, k);
            int i1 = idx3(GRID_N - 2, j, k);
            mur[0 * GRID_N2 + p] = ey[b0];
            mur[1 * GRID_N2 + p] = ey[i0];
            mur[2 * GRID_N2 + p] = ez[b0];
            mur[3 * GRID_N2 + p] = ez[i0];
            mur[4 * GRID_N2 + p] = ey[b1];
            mur[5 * GRID_N2 + p] = ey[i1];
            mur[6 * GRID_N2 + p] = ez[b1];
            mur[7 * GRID_N2 + p] = ez[i1];
        }
    }
}

static void save_mur_y(double *mur, const double *ex, const double *ez) {
    for (int i = 0; i < GRID_N; ++i) {
        for (int k = 0; k < GRID_N; ++k) {
            int p = i * GRID_N + k;
            int b0 = idx3(i, 0, k);
            int i0 = idx3(i, 1, k);
            int b1 = idx3(i, GRID_N - 1, k);
            int i1 = idx3(i, GRID_N - 2, k);
            mur[8 * GRID_N2 + p] = ex[b0];
            mur[9 * GRID_N2 + p] = ex[i0];
            mur[10 * GRID_N2 + p] = ez[b0];
            mur[11 * GRID_N2 + p] = ez[i0];
            mur[12 * GRID_N2 + p] = ex[b1];
            mur[13 * GRID_N2 + p] = ex[i1];
            mur[14 * GRID_N2 + p] = ez[b1];
            mur[15 * GRID_N2 + p] = ez[i1];
        }
    }
}

static void save_mur_z(double *mur, const double *ex, const double *ey) {
    for (int i = 0; i < GRID_N; ++i) {
        for (int j = 0; j < GRID_N; ++j) {
            int p = i * GRID_N + j;
            int b0 = idx3(i, j, 0);
            int i0 = idx3(i, j, 1);
            int b1 = idx3(i, j, GRID_N - 1);
            int i1 = idx3(i, j, GRID_N - 2);
            mur[16 * GRID_N2 + p] = ex[b0];
            mur[17 * GRID_N2 + p] = ex[i0];
            mur[18 * GRID_N2 + p] = ey[b0];
            mur[19 * GRID_N2 + p] = ey[i0];
            mur[20 * GRID_N2 + p] = ex[b1];
            mur[21 * GRID_N2 + p] = ex[i1];
            mur[22 * GRID_N2 + p] = ey[b1];
            mur[23 * GRID_N2 + p] = ey[i1];
        }
    }
}

static void update_ex(double *ex, const double *hy, const double *hz, const double *cb) {
    for (int k = 1; k < GRID_N - 1; ++k) {
        for (int j = 1; j < GRID_N - 1; ++j) {
            for (int i = 0; i < GRID_N; ++i) {
                int id = idx3(i, j, k);
                double curl = (hz[id] - hz[id - GRID_N]) - (hy[id] - hy[id - GRID_N2]);
                ex[id] = ex[id] + cb[id] * curl;
            }
        }
    }
}

static void update_ey(double *ey, const double *hx, const double *hz, const double *cb) {
    for (int k = 1; k < GRID_N - 1; ++k) {
        for (int j = 0; j < GRID_N; ++j) {
            for (int i = 1; i < GRID_N - 1; ++i) {
                int id = idx3(i, j, k);
                double curl = (hx[id] - hx[id - GRID_N2]) - (hz[id] - hz[id - 1]);
                ey[id] = ey[id] + cb[id] * curl;
            }
        }
    }
}

static void update_ez(double *ez, const double *hx, const double *hy, const double *cb) {
    for (int k = 0; k < GRID_N; ++k) {
        for (int j = 1; j < GRID_N - 1; ++j) {
            for (int i = 1; i < GRID_N - 1; ++i) {
                int id = idx3(i, j, k);
                double curl = (hy[id] - hy[id - 1]) - (hx[id] - hx[id - GRID_N]);
                ez[id] = ez[id] + cb[id] * curl;
            }
        }
    }
}

static void apply_mur_x(double *ey, double *ez, const double *mur) {
    for (int j = 0; j < GRID_N; ++j) {
        for (int k = 0; k < GRID_N; ++k) {
            int p = j * GRID_N + k;
            int b0 = idx3(0, j, k);
            int i0 = idx3(1, j, k);
            int b1 = idx3(GRID_N - 1, j, k);
            int i1 = idx3(GRID_N - 2, j, k);
            ey[b0] = mur[1 * GRID_N2 + p] + MUR_C * (ey[i0] - mur[0 * GRID_N2 + p]);
            ez[b0] = mur[3 * GRID_N2 + p] + MUR_C * (ez[i0] - mur[2 * GRID_N2 + p]);
            ey[b1] = mur[5 * GRID_N2 + p] + MUR_C * (ey[i1] - mur[4 * GRID_N2 + p]);
            ez[b1] = mur[7 * GRID_N2 + p] + MUR_C * (ez[i1] - mur[6 * GRID_N2 + p]);
        }
    }
}

static void apply_mur_y(double *ex, double *ez, const double *mur) {
    for (int i = 0; i < GRID_N; ++i) {
        for (int k = 0; k < GRID_N; ++k) {
            int p = i * GRID_N + k;
            int b0 = idx3(i, 0, k);
            int i0 = idx3(i, 1, k);
            int b1 = idx3(i, GRID_N - 1, k);
            int i1 = idx3(i, GRID_N - 2, k);
            ex[b0] = mur[9 * GRID_N2 + p] + MUR_C * (ex[i0] - mur[8 * GRID_N2 + p]);
            ez[b0] = mur[11 * GRID_N2 + p] + MUR_C * (ez[i0] - mur[10 * GRID_N2 + p]);
            ex[b1] = mur[13 * GRID_N2 + p] + MUR_C * (ex[i1] - mur[12 * GRID_N2 + p]);
            ez[b1] = mur[15 * GRID_N2 + p] + MUR_C * (ez[i1] - mur[14 * GRID_N2 + p]);
        }
    }
}

static void apply_mur_z(double *ex, double *ey, const double *mur) {
    for (int i = 0; i < GRID_N; ++i) {
        for (int j = 0; j < GRID_N; ++j) {
            int p = i * GRID_N + j;
            int b0 = idx3(i, j, 0);
            int i0 = idx3(i, j, 1);
            int b1 = idx3(i, j, GRID_N - 1);
            int i1 = idx3(i, j, GRID_N - 2);
            ex[b0] = mur[17 * GRID_N2 + p] + MUR_C * (ex[i0] - mur[16 * GRID_N2 + p]);
            ey[b0] = mur[19 * GRID_N2 + p] + MUR_C * (ey[i0] - mur[18 * GRID_N2 + p]);
            ex[b1] = mur[21 * GRID_N2 + p] + MUR_C * (ex[i1] - mur[20 * GRID_N2 + p]);
            ey[b1] = mur[23 * GRID_N2 + p] + MUR_C * (ey[i1] - mur[22 * GRID_N2 + p]);
        }
    }
}

static void format_fixed6(double v, char *buf, size_t n) {
    int64_t q = round_i64(v * 1000000.0);
    if (q == 0) {
        snprintf(buf, n, "0.000000");
        return;
    }
    int neg = q < 0;
    int64_t aq = neg ? -q : q;
    snprintf(buf, n, "%s%lld.%06lld",
             neg ? "-" : "",
             (long long)(aq / 1000000),
             (long long)(aq % 1000000));
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int steps = BASE_STEPS * scale;

    double *ex = (double *)calloc(CELLS, sizeof(double));
    double *ey = (double *)calloc(CELLS, sizeof(double));
    double *ez = (double *)calloc(CELLS, sizeof(double));
    double *hx = (double *)calloc(CELLS, sizeof(double));
    double *hy = (double *)calloc(CELLS, sizeof(double));
    double *hz = (double *)calloc(CELLS, sizeof(double));
    double *cb = (double *)calloc(CELLS, sizeof(double));
    double *eps_r = (double *)calloc(CELLS, sizeof(double));
    double *mur = (double *)calloc(MUR_LEN, sizeof(double));

    init_materials(cb, eps_r);

    int src0 = idx3(9, 12, 12);
    int src1 = idx3(9, 12, 11);

    for (int s = 0; s < steps; ++s) {
        update_hx(hx, ey, ez);
        update_hy(hy, ex, ez);
        update_hz(hz, ex, ey);

        save_mur_x(mur, ey, ez);
        save_mur_y(mur, ex, ez);
        save_mur_z(mur, ex, ey);

        update_ex(ex, hy, hz, cb);
        update_ey(ey, hx, hz, cb);
        update_ez(ez, hx, hy, cb);

        double u = ((double)(s % 48) - 10.0) * 0.25;
        double u2 = u * u;
        double d = 1.0 + u2;
        double d2 = d * d;
        double pulse = (1.0 - 2.0 * u2) / (d2 * d2);
        ez[src0] = ez[src0] + pulse;
        ez[src1] = ez[src1] + 0.5 * pulse;

        apply_mur_x(ey, ez, mur);
        apply_mur_y(ex, ez, mur);
        apply_mur_z(ex, ey, mur);
    }

    double e_en = 0.0;
    double h_en = 0.0;
    double max_e = 0.0;
    uint32_t h_hi = 3421674724u;
    uint32_t h_lo = 2216829733u;

    for (int ci = 0; ci < CELLS; ++ci) {
        double vx = ex[ci];
        double vy = ey[ci];
        double vz = ez[ci];
        double bx = hx[ci];
        double by = hy[ci];
        double bz = hz[ci];
        e_en = e_en + eps_r[ci] * (vx * vx + vy * vy + vz * vz);
        h_en = h_en + (bx * bx + by * by + bz * bz);
        double ax = dabs(vx);
        double ay = dabs(vy);
        double az = dabs(vz);
        if (ax > max_e) max_e = ax;
        if (ay > max_e) max_e = ay;
        if (az > max_e) max_e = az;
        fnv_fold_i64(&h_hi, &h_lo, round_i64(vx * 1.0e9));
        fnv_fold_i64(&h_hi, &h_lo, round_i64(vy * 1.0e9));
        fnv_fold_i64(&h_hi, &h_lo, round_i64(vz * 1.0e9));
        fnv_fold_i64(&h_hi, &h_lo, round_i64(bx * 1.0e9));
        fnv_fold_i64(&h_hi, &h_lo, round_i64(by * 1.0e9));
        fnv_fold_i64(&h_hi, &h_lo, round_i64(bz * 1.0e9));
    }

    e_en = 0.5 * e_en;
    h_en = 0.5 * h_en;
    double probe_ez = ez[idx3(19, 12, 12)];

    char s_e[64], s_h[64], s_tot[64], s_max[64], s_probe[64];
    format_fixed6(e_en, s_e, sizeof(s_e));
    format_fixed6(h_en, s_h, sizeof(s_h));
    format_fixed6(e_en + h_en, s_tot, sizeof(s_tot));
    format_fixed6(max_e, s_max, sizeof(s_max));
    format_fixed6(probe_ez, s_probe, sizeof(s_probe));

    printf("sim_electromagnetic_fdtd3d scale=%d n=%d steps=%d\n", scale, GRID_N, steps);
    printf("result e_energy=%s h_energy=%s tot_energy=%s max_e=%s probe_ez=%s fnv64=%08x%08x\n",
           s_e, s_h, s_tot, s_max, s_probe, h_hi, h_lo);

    free(ex);
    free(ey);
    free(ez);
    free(hx);
    free(hy);
    free(hz);
    free(cb);
    free(eps_r);
    free(mur);
    return 0;
}
