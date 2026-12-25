/* 3D Lennard-Jones Molecular Dynamics with Cell/Verlet Neighbor Lists & Velocity-Verlet Integrator.
 * Clean C99 baseline: 6x6x6 FCC lattice (864 atoms, rho*=0.60, T*=1.20), 4x4x4 periodic cell list,
 * half-list CSR Verlet neighbor list with automatic skin-displacement rebuild trigger,
 * shifted-potential LJ 12-6 forces, symplectic Velocity-Verlet NVE integration, and FNV-1a checksum.
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define N_FCC 6
#define N_ATOMS 864
#define M_CELLS 4
#define TOT_CELLS 64
#define MAX_PAIRS 48000

#define BOX_L 11.292432346572342
#define HALF_L 5.646216173286171
#define BOX_VOL 1440.0
#define RHO_STAR 0.6
#define T_TARGET 1.2
#define RC2 6.25
#define RLIST2 7.84
#define SKIN2 0.09
#define DT 0.004
#define HALF_DT 0.002

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Fnv64;

typedef struct {
    int head[TOT_CELLS];
    int next[N_ATOMS];
    int nb_off[N_ATOMS + 1];
    int nb_idx[MAX_PAIRS];
    int npairs;
} VerletList;

static int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5);
}

static int64_t lcg(int64_t s) {
    return (s * 1103515245LL + 12345LL) % 2147483648LL;
}

static double wrap_coord(double x) {
    if (x >= BOX_L) {
        return x - BOX_L;
    }
    if (x < 0.0) {
        return x + BOX_L;
    }
    return x;
}

static double min_img(double d) {
    if (d > HALF_L) {
        return d - BOX_L;
    }
    if (d < -HALF_L) {
        return d + BOX_L;
    }
    return d;
}

static int cell_coord(double x, double inv_cell) {
    int c = (int)(x * inv_cell);
    if (c < 0) {
        return 0;
    }
    if (c >= M_CELLS) {
        return M_CELLS - 1;
    }
    return c;
}

static void init_fcc_lattice(double *pos, double *vel) {
    double a = BOX_L / (double)N_FCC;
    static const double bx[4] = {0.0, 0.5, 0.5, 0.0};
    static const double by[4] = {0.0, 0.5, 0.0, 0.5};
    static const double bz[4] = {0.0, 0.0, 0.5, 0.5};
    int64_t seed = 20261224LL;
    double svx = 0.0, svy = 0.0, svz = 0.0;
    int idx = 0;
    for (int ix = 0; ix < N_FCC; ix++) {
        for (int iy = 0; iy < N_FCC; iy++) {
            for (int iz = 0; iz < N_FCC; iz++) {
                for (int b = 0; b < 4; b++) {
                    double px = ((double)ix + bx[b] + 0.25) * a;
                    double py = ((double)iy + by[b] + 0.25) * a;
                    double pz = ((double)iz + bz[b] + 0.25) * a;
                    int64_t s1 = lcg(seed);
                    int64_t s2 = lcg(s1);
                    int64_t s3 = lcg(s2);
                    double vx = (double)(s1 % 65536LL) / 65536.0 - 0.5;
                    double vy = (double)(s2 % 65536LL) / 65536.0 - 0.5;
                    double vz = (double)(s3 % 65536LL) / 65536.0 - 0.5;
                    int base = idx * 3;
                    pos[base + 0] = px;
                    pos[base + 1] = py;
                    pos[base + 2] = pz;
                    vel[base + 0] = vx;
                    vel[base + 1] = vy;
                    vel[base + 2] = vz;
                    svx += vx;
                    svy += vy;
                    svz += vz;
                    seed = s3;
                    idx++;
                }
            }
        }
    }
    double inv_n = 1.0 / (double)N_ATOMS;
    double mvx = svx * inv_n;
    double mvy = svy * inv_n;
    double mvz = svz * inv_n;
    double ke = 0.0;
    for (int i = 0; i < N_ATOMS; i++) {
        int base = i * 3;
        double vx = vel[base + 0] - mvx;
        double vy = vel[base + 1] - mvy;
        double vz = vel[base + 2] - mvz;
        vel[base + 0] = vx;
        vel[base + 1] = vy;
        vel[base + 2] = vz;
        ke += 0.5 * (vx * vx + vy * vy + vz * vz);
    }
    double scale_v = sqrt((1.5 * (double)(N_ATOMS - 1) * T_TARGET) / ke);
    for (int k = 0; k < N_ATOMS * 3; k++) {
        vel[k] *= scale_v;
    }
}

static void build_cell_list(const double *pos, VerletList *vl) {
    double inv_cell = (double)M_CELLS / BOX_L;
    for (int c = 0; c < TOT_CELLS; c++) {
        vl->head[c] = -1;
    }
    for (int i = 0; i < N_ATOMS; i++) {
        int base = i * 3;
        int cx = cell_coord(pos[base + 0], inv_cell);
        int cy = cell_coord(pos[base + 1], inv_cell);
        int cz = cell_coord(pos[base + 2], inv_cell);
        int cid = (cx * M_CELLS + cy) * M_CELLS + cz;
        vl->next[i] = vl->head[cid];
        vl->head[cid] = i;
    }
}

static void build_verlet(const double *pos, VerletList *vl) {
    double inv_cell = (double)M_CELLS / BOX_L;
    build_cell_list(pos, vl);
    int np = 0;
    for (int i = 0; i < N_ATOMS; i++) {
        vl->nb_off[i] = np;
        int ib = i * 3;
        double xi = pos[ib + 0];
        double yi = pos[ib + 1];
        double zi = pos[ib + 2];
        int cx = cell_coord(xi, inv_cell);
        int cy = cell_coord(yi, inv_cell);
        int cz = cell_coord(zi, inv_cell);
        for (int ox = 0; ox < 3; ox++) {
            int ncx = (cx + ox + M_CELLS - 1) % M_CELLS;
            for (int oy = 0; oy < 3; oy++) {
                int ncy = (cy + oy + M_CELLS - 1) % M_CELLS;
                for (int oz = 0; oz < 3; oz++) {
                    int ncz = (cz + oz + M_CELLS - 1) % M_CELLS;
                    int cid = (ncx * M_CELLS + ncy) * M_CELLS + ncz;
                    int j = vl->head[cid];
                    while (j >= 0) {
                        if (j > i) {
                            int jb = j * 3;
                            double dx = min_img(xi - pos[jb + 0]);
                            double dy = min_img(yi - pos[jb + 1]);
                            double dz = min_img(zi - pos[jb + 2]);
                            double r2 = dx * dx + dy * dy + dz * dz;
                            if (r2 < RLIST2 && np < MAX_PAIRS) {
                                vl->nb_idx[np] = j;
                                np++;
                            }
                        }
                        j = vl->next[j];
                    }
                }
            }
        }
    }
    vl->nb_off[N_ATOMS] = np;
    vl->npairs = np;
}

static void eval_forces(
    const double *pos,
    const VerletList *vl,
    double *frc,
    double v_shift,
    double *out_pe,
    double *out_virial,
    int64_t *out_active
) {
    for (int k = 0; k < N_ATOMS * 3; k++) {
        frc[k] = 0.0;
    }
    double pe = 0.0;
    double virial = 0.0;
    int64_t active = 0;
    for (int i = 0; i < N_ATOMS; i++) {
        int ib = i * 3;
        double xi = pos[ib + 0];
        double yi = pos[ib + 1];
        double zi = pos[ib + 2];
        double fxi = 0.0, fyi = 0.0, fzi = 0.0;
        int start = vl->nb_off[i];
        int end = vl->nb_off[i + 1];
        for (int k = start; k < end; k++) {
            int j = vl->nb_idx[k];
            int jb = j * 3;
            double dx = min_img(xi - pos[jb + 0]);
            double dy = min_img(yi - pos[jb + 1]);
            double dz = min_img(zi - pos[jb + 2]);
            double r2 = dx * dx + dy * dy + dz * dz;
            if (r2 < RC2) {
                double inv_r2 = 1.0 / r2;
                double sr6 = inv_r2 * inv_r2 * inv_r2;
                double sr12 = sr6 * sr6;
                double f_sc = 24.0 * inv_r2 * (2.0 * sr12 - sr6);
                double fx = f_sc * dx;
                double fy = f_sc * dy;
                double fz = f_sc * dz;
                fxi += fx;
                fyi += fy;
                fzi += fz;
                frc[jb + 0] -= fx;
                frc[jb + 1] -= fy;
                frc[jb + 2] -= fz;
                pe += 4.0 * (sr12 - sr6) - v_shift;
                virial += f_sc * r2;
                active++;
            }
        }
        frc[ib + 0] += fxi;
        frc[ib + 1] += fyi;
        frc[ib + 2] += fzi;
    }
    *out_pe = pe;
    *out_virial = virial;
    *out_active = active;
}

static void vel_half_kick(double *vel, const double *frc) {
    for (int k = 0; k < N_ATOMS * 3; k++) {
        vel[k] += HALF_DT * frc[k];
    }
}

static double drift_and_disp(double *pos, const double *vel, double *disp) {
    double max_d2 = 0.0;
    for (int i = 0; i < N_ATOMS; i++) {
        int b = i * 3;
        double dx = vel[b + 0] * DT;
        double dy = vel[b + 1] * DT;
        double dz = vel[b + 2] * DT;
        pos[b + 0] = wrap_coord(pos[b + 0] + dx);
        pos[b + 1] = wrap_coord(pos[b + 1] + dy);
        pos[b + 2] = wrap_coord(pos[b + 2] + dz);
        double ux = disp[b + 0] + dx;
        double uy = disp[b + 1] + dy;
        double uz = disp[b + 2] + dz;
        disp[b + 0] = ux;
        disp[b + 1] = uy;
        disp[b + 2] = uz;
        double d2 = ux * ux + uy * uy + uz * uz;
        if (d2 > max_d2) {
            max_d2 = d2;
        }
    }
    return max_d2;
}

static void compute_ke_mom(const double *vel, double *out_ke, double *out_mom) {
    double ke = 0.0;
    double px = 0.0, py = 0.0, pz = 0.0;
    for (int i = 0; i < N_ATOMS; i++) {
        int b = i * 3;
        double vx = vel[b + 0];
        double vy = vel[b + 1];
        double vz = vel[b + 2];
        ke += 0.5 * (vx * vx + vy * vy + vz * vz);
        px += vx;
        py += vy;
        pz += vz;
    }
    *out_ke = ke;
    *out_mom = sqrt(px * px + py * py + pz * pz);
}

static Fnv64 fnv_f64(Fnv64 h, double x) {
    uint64_t v = (uint64_t)round_i64(x * 1.0e6);
    for (int k = 0; k < 8; k++) {
        uint64_t lo = (uint64_t)(h.lo ^ (uint32_t)((v >> (k * 8)) & 255ULL));
        uint64_t p0 = lo * 435ULL;
        uint64_t p1 = (uint64_t)h.hi * 435ULL + lo * 256ULL + (p0 >> 32);
        h.hi = (uint32_t)(p1 & 4294967295ULL);
        h.lo = (uint32_t)(p0 & 4294967295ULL);
    }
    return h;
}

static Fnv64 hash_state(const double *pos, const double *vel, const double *frc) {
    Fnv64 h = {3421674724U, 2216829733U};
    for (int i = 0; i < N_ATOMS; i++) {
        int b = i * 3;
        h = fnv_f64(h, pos[b + 0]);
        h = fnv_f64(h, pos[b + 1]);
        h = fnv_f64(h, pos[b + 2]);
        h = fnv_f64(h, vel[b + 0]);
        h = fnv_f64(h, vel[b + 1]);
        h = fnv_f64(h, vel[b + 2]);
        h = fnv_f64(h, frc[b + 0]);
        h = fnv_f64(h, frc[b + 1]);
        h = fnv_f64(h, frc[b + 2]);
    }
    return h;
}

static int parse_scale(int argc, char **argv) {
    if (argc <= 1) {
        return 1;
    }
    const char *s = argv[1];
    int acc = 0;
    int ok = s[0] != '\0';
    for (int i = 0; s[i] != '\0' && ok; i++) {
        unsigned char b = (unsigned char)s[i];
        if (b >= 48 && b <= 57 && acc * 10 + (int)(b - 48) <= 1000000) {
            acc = acc * 10 + (int)(b - 48);
        } else {
            ok = 0;
        }
    }
    return (ok && acc > 0) ? acc : 1;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    int steps = 40 * scale;
    double inv_rc2 = 1.0 / RC2;
    double sr6_c = inv_rc2 * inv_rc2 * inv_rc2;
    double v_shift = 4.0 * (sr6_c * sr6_c - sr6_c);

    double *pos = (double *)calloc(N_ATOMS * 3, sizeof(double));
    double *vel = (double *)calloc(N_ATOMS * 3, sizeof(double));
    double *frc = (double *)calloc(N_ATOMS * 3, sizeof(double));
    double *disp = (double *)calloc(N_ATOMS * 3, sizeof(double));
    VerletList *vl = (VerletList *)calloc(1, sizeof(VerletList));
    if (!pos || !vel || !frc || !disp || !vl) {
        return 1;
    }

    init_fcc_lattice(pos, vel);
    build_verlet(pos, vl);

    double pe0 = 0.0, vir0 = 0.0;
    int64_t act0 = 0;
    eval_forces(pos, vl, frc, v_shift, &pe0, &vir0, &act0);

    double ke0 = 0.0, mom0 = 0.0;
    compute_ke_mom(vel, &ke0, &mom0);
    double e0 = ke0 + pe0;
    double inv_e0 = fabs(e0) > 1.0e-12 ? 1.0 / fabs(e0) : 0.0;

    int64_t rebuilds = 1;
    int64_t pairs_built = (int64_t)vl->npairs;
    int64_t active_total = act0;
    double max_rel_de = 0.0;
    double temp_sum = 0.0;
    double press_sum = 0.0;
    double pe = pe0;
    double vir = vir0;

    for (int step = 0; step < steps; step++) {
        vel_half_kick(vel, frc);
        double max_d2 = drift_and_disp(pos, vel, disp);
        if (4.0 * max_d2 >= SKIN2) {
            build_verlet(pos, vl);
            for (int k = 0; k < N_ATOMS * 3; k++) {
                disp[k] = 0.0;
            }
            rebuilds++;
            pairs_built += (int64_t)vl->npairs;
        }
        int64_t act = 0;
        eval_forces(pos, vl, frc, v_shift, &pe, &vir, &act);
        vel_half_kick(vel, frc);
        double ke = 0.0, mom = 0.0;
        compute_ke_mom(vel, &ke, &mom);
        double rel_de = fabs((ke + pe) - e0) * inv_e0;
        if (rel_de > max_rel_de) {
            max_rel_de = rel_de;
        }
        double temp = (2.0 * ke) / (3.0 * (double)(N_ATOMS - 1));
        double press = RHO_STAR * temp + vir / (3.0 * BOX_VOL);
        temp_sum += temp;
        press_sum += press;
        active_total += act;
    }

    double ke1 = 0.0, mom1 = 0.0;
    compute_ke_mom(vel, &ke1, &mom1);
    double e1 = ke1 + pe;
    double mean_temp = temp_sum / (double)steps;
    double mean_press = press_sum / (double)steps;
    Fnv64 h = hash_state(pos, vel, frc);

    printf(
        "sim_molecular_dynamics_lj scale=%d n=%d steps=%d cells=%d rc_e2=250 skin_e2=30 dt_e4=40\n",
        scale,
        N_ATOMS,
        steps,
        TOT_CELLS
    );
    printf(
        "neighbors rebuilds=%lld pairs_built=%lld active_evals=%lld\n",
        (long long)rebuilds,
        (long long)pairs_built,
        (long long)active_total
    );
    printf(
        "energy e0_e6=%lld e1_e6=%lld max_rel_de_e6=%lld ke1_e6=%lld pe1_e6=%lld\n",
        (long long)round_i64(e0 * 1.0e6),
        (long long)round_i64(e1 * 1.0e6),
        (long long)round_i64(max_rel_de * 1.0e6),
        (long long)round_i64(ke1 * 1.0e6),
        (long long)round_i64(pe * 1.0e6)
    );
    printf(
        "thermo mean_temp_e6=%lld mean_press_e6=%lld mom_drift_e6=%lld\n",
        (long long)round_i64(mean_temp * 1.0e6),
        (long long)round_i64(mean_press * 1.0e6),
        (long long)round_i64(fabs(mom1 - mom0) * 1.0e6)
    );
    printf("state_fnv64=%08x%08x\n", h.hi, h.lo);

    free(pos);
    free(vel);
    free(frc);
    free(disp);
    free(vl);
    return 0;
}
