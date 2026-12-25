/* 6-DOF Damped Least-Squares IK + Deterministic RRT* Rewiring Motion Planner (C99 Reference).
 *
 * Workload: 6-DOF articulated manipulator (standard DH chain) solving reachable 6-DOF pose
 *           targets via adaptive Levenberg-Marquardt damped least-squares (6x6 Cholesky),
 *           followed by deterministic RRT* motion planning with swept capsule-vs-sphere
 *           collision checking, best-parent selection, neighborhood rewiring, and cost
 *           propagation around 3D spherical obstacles.
 * Config:   tasks=4*scale (1x: 4 tasks, 8x: 32 tasks), 6 obstacles, 180 RRT* iters/task.
 * Parity:   Strict IEEE-754 bit-exact f64 parity with Pure-Zed (-ffp-contract=off, sqrt only).
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    DOF = 6,
    NUM_OBS = 6,
    MAX_NODES = 192,
    RRT_ITERS = 180,
    IK_ITERS = 40,
    IK_RESTARTS = 6,
    EDGE_STEPS = 6,
    TASKS_PER_SCALE = 4
};

static const double DH_A[6] = {0.0, 0.55, 0.45, 0.0, 0.0, 0.0};
static const double DH_D[6] = {0.35, 0.0, 0.0, 0.14, 0.12, 0.10};
static const double DH_CA[6] = {0.0, 1.0, 1.0, 0.0, 0.0, 1.0};
static const double DH_SA[6] = {1.0, 0.0, 0.0, 1.0, -1.0, 0.0};

static const double LINK_RAD = 0.045;
static const double Q_LIM = 2.8;
static const double STEP_LEN = 0.85;
static const double GOAL_RAD = 1.25;
static const double IK_POS_TOL = 1.0e-4;
static const double IK_ORI_TOL = 1.0e-3;
static const double INV_HALF_PI = 0.63661977236758134308;
static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static double lcg_unit(int64_t s) {
    return (double)s * (1.0 / 2147483648.0);
}

static int64_t round_i64(double x) {
    return (int64_t)((x >= 0.0) ? (x + 0.5) : (x - 0.5));
}

static double clamp_d(double x, double lo, double hi) {
    return (x < lo) ? lo : ((x > hi) ? hi : x);
}

static double poly_sin(double x) {
    double x2 = x * x;
    return x * (1.0 + x2 * (-1.0 / 6.0 + x2 * (1.0 / 120.0
        + x2 * (-1.0 / 5040.0 + x2 * (1.0 / 362880.0 - x2 / 39916800.0)))));
}

static double poly_cos(double x) {
    double x2 = x * x;
    return 1.0 + x2 * (-0.5 + x2 * (1.0 / 24.0
        + x2 * (-1.0 / 720.0 + x2 * (1.0 / 40320.0 - x2 / 3628800.0))));
}

static void fast_sincos(double x, double *sout, double *cout) {
    int64_t q = round_i64(x * INV_HALF_PI);
    double r = (x - (double)q * 1.57079632673412561417)
        - (double)q * 6.07710050650619224932e-11;
    double s = poly_sin(r);
    double c = poly_cos(r);
    int64_t m = q & 3LL;
    if (m == 0) {
        *sout = s;
        *cout = c;
    } else if (m == 1) {
        *sout = c;
        *cout = 0.0 - s;
    } else if (m == 2) {
        *sout = 0.0 - s;
        *cout = 0.0 - c;
    } else {
        *sout = 0.0 - c;
        *cout = s;
    }
}

static uint64_t fnv_fold_i64(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h = (h ^ ((u >> (k * 8)) & 255ULL)) * FNV64_PRIME;
    }
    return h;
}

static void fk_chain(const double *q, double *fk_p, double *fk_z, double *fk_r) {
    double r00 = 1.0, r01 = 0.0, r02 = 0.0;
    double r10 = 0.0, r11 = 1.0, r12 = 0.0;
    double r20 = 0.0, r21 = 0.0, r22 = 1.0;
    double px = 0.0, py = 0.0, pz = 0.0;

    for (int j = 0; j < DOF; j++) {
        fk_p[j * 3 + 0] = px;
        fk_p[j * 3 + 1] = py;
        fk_p[j * 3 + 2] = pz;
        fk_z[j * 3 + 0] = r02;
        fk_z[j * 3 + 1] = r12;
        fk_z[j * 3 + 2] = r22;

        double st = 0.0, ct = 0.0;
        fast_sincos(q[j], &st, &ct);
        double aj = DH_A[j];
        double dj = DH_D[j];
        double ca = DH_CA[j];
        double sa = DH_SA[j];

        double lx = aj * ct;
        double ly = aj * st;
        px = px + r00 * lx + r01 * ly + r02 * dj;
        py = py + r10 * lx + r11 * ly + r12 * dj;
        pz = pz + r20 * lx + r21 * ly + r22 * dj;

        double l01 = (0.0 - st) * ca;
        double l11 = ct * ca;
        double l02 = st * sa;
        double l12 = (0.0 - ct) * sa;

        double n00 = r00 * ct + r01 * st;
        double n01 = r00 * l01 + r01 * l11 + r02 * sa;
        double n02 = r00 * l02 + r01 * l12 + r02 * ca;
        double n10 = r10 * ct + r11 * st;
        double n11 = r10 * l01 + r11 * l11 + r12 * sa;
        double n12 = r10 * l02 + r11 * l12 + r12 * ca;
        double n20 = r20 * ct + r21 * st;
        double n21 = r20 * l01 + r21 * l11 + r22 * sa;
        double n22 = r20 * l02 + r21 * l12 + r22 * ca;
        r00 = n00; r01 = n01; r02 = n02;
        r10 = n10; r11 = n11; r12 = n12;
        r20 = n20; r21 = n21; r22 = n22;
    }
    fk_p[18] = px; fk_p[19] = py; fk_p[20] = pz;
    fk_r[0] = r00; fk_r[1] = r01; fk_r[2] = r02;
    fk_r[3] = r10; fk_r[4] = r11; fk_r[5] = r12;
    fk_r[6] = r20; fk_r[7] = r21; fk_r[8] = r22;
}

static int seg_sphere_hit(
    double ax, double ay, double az,
    double bx, double by, double bz,
    double cx, double cy, double cz,
    double rad
) {
    double dx = bx - ax;
    double dy = by - ay;
    double dz = bz - az;
    double len2 = dx * dx + dy * dy + dz * dz;
    double t = 0.0;
    if (len2 > 1.0e-12) {
        t = ((cx - ax) * dx + (cy - ay) * dy + (cz - az) * dz) / len2;
        t = clamp_d(t, 0.0, 1.0);
    }
    double ex = ax + t * dx - cx;
    double ey = ay + t * dy - cy;
    double ez = az + t * dz - cz;
    return (ex * ex + ey * ey + ez * ez) <= rad * rad;
}

static int config_collides(const double *q, const double *obs, double *fk_p, double *fk_z, double *fk_r) {
    fk_chain(q, fk_p, fk_z, fk_r);
    for (int k = 1; k < DOF; k++) {
        double ax = fk_p[k * 3 + 0], ay = fk_p[k * 3 + 1], az = fk_p[k * 3 + 2];
        double bx = fk_p[(k + 1) * 3 + 0], by = fk_p[(k + 1) * 3 + 1], bz = fk_p[(k + 1) * 3 + 2];
        for (int m = 0; m < NUM_OBS; m++) {
            double cx = obs[m * 4 + 0], cy = obs[m * 4 + 1], cz = obs[m * 4 + 2];
            double rad = obs[m * 4 + 3] + LINK_RAD;
            if (seg_sphere_hit(ax, ay, az, bx, by, bz, cx, cy, cz, rad)) {
                return 1;
            }
        }
    }
    return 0;
}

static int edge_free(
    const double *qa, const double *qb, const double *obs,
    double *q_tmp, double *fk_p, double *fk_z, double *fk_r
) {
    for (int s = 1; s <= EDGE_STEPS; s++) {
        double alpha = (double)s / (double)EDGE_STEPS;
        for (int j = 0; j < DOF; j++) {
            q_tmp[j] = qa[j] + alpha * (qb[j] - qa[j]);
        }
        if (config_collides(q_tmp, obs, fk_p, fk_z, fk_r)) {
            return 0;
        }
    }
    return 1;
}

static double dist6(const double *a, const double *b) {
    double s = 0.0;
    for (int j = 0; j < DOF; j++) {
        double d = a[j] - b[j];
        s = s + d * d;
    }
    return sqrt(s);
}

static void pose_error(const double *fk_p, const double *fk_r, const double *tgt, double *err6) {
    err6[0] = tgt[0] - fk_p[18];
    err6[1] = tgt[1] - fk_p[19];
    err6[2] = tgt[2] - fk_p[20];
    double ox = 0.0, oy = 0.0, oz = 0.0;
    for (int c = 0; c < 3; c++) {
        double ax = fk_r[0 * 3 + c], ay = fk_r[1 * 3 + c], az = fk_r[2 * 3 + c];
        double bx = tgt[3 + 0 * 3 + c], by = tgt[3 + 1 * 3 + c], bz = tgt[3 + 2 * 3 + c];
        ox = ox + (ay * bz - az * by);
        oy = oy + (az * bx - ax * bz);
        oz = oz + (ax * by - ay * bx);
    }
    err6[3] = 0.5 * ox;
    err6[4] = 0.5 * oy;
    err6[5] = 0.5 * oz;
}

static int solve_dls_step(
    const double *fk_p, const double *fk_z, const double *err6, double lam,
    double *jac, double *mat, double *sol, double *dq
) {
    double px = fk_p[18], py = fk_p[19], pz = fk_p[20];
    for (int j = 0; j < DOF; j++) {
        double zx = fk_z[j * 3 + 0], zy = fk_z[j * 3 + 1], zz = fk_z[j * 3 + 2];
        double rx = px - fk_p[j * 3 + 0], ry = py - fk_p[j * 3 + 1], rz = pz - fk_p[j * 3 + 2];
        jac[0 * 6 + j] = zy * rz - zz * ry;
        jac[1 * 6 + j] = zz * rx - zx * rz;
        jac[2 * 6 + j] = zx * ry - zy * rx;
        jac[3 * 6 + j] = zx;
        jac[4 * 6 + j] = zy;
        jac[5 * 6 + j] = zz;
    }
    double l2 = lam * lam;
    for (int r = 0; r < 6; r++) {
        for (int c = 0; c <= r; c++) {
            double acc = 0.0;
            for (int k = 0; k < 6; k++) {
                acc = acc + jac[r * 6 + k] * jac[c * 6 + k];
            }
            if (r == c) {
                acc = acc + l2;
            }
            mat[r * 6 + c] = acc;
            mat[c * 6 + r] = acc;
        }
    }
    for (int r = 0; r < 6; r++) {
        for (int c = 0; c <= r; c++) {
            double acc = mat[r * 6 + c];
            for (int k = 0; k < c; k++) {
                acc = acc - mat[r * 6 + k] * mat[c * 6 + k];
            }
            if (r == c) {
                if (acc <= 1.0e-18) {
                    return 0;
                }
                mat[r * 6 + r] = sqrt(acc);
            } else {
                mat[r * 6 + c] = acc / mat[c * 6 + c];
            }
        }
    }
    for (int r = 0; r < 6; r++) {
        double acc = err6[r];
        for (int k = 0; k < r; k++) {
            acc = acc - mat[r * 6 + k] * sol[k];
        }
        sol[r] = acc / mat[r * 6 + r];
    }
    for (int r = 5; r >= 0; r--) {
        double acc = sol[r];
        for (int k = r + 1; k < 6; k++) {
            acc = acc - mat[k * 6 + r] * sol[k];
        }
        sol[r] = acc / mat[r * 6 + r];
    }
    for (int j = 0; j < 6; j++) {
        double acc = 0.0;
        for (int r = 0; r < 6; r++) {
            acc = acc + jac[r * 6 + j] * sol[r];
        }
        dq[j] = clamp_d(acc, -0.45, 0.45);
    }
    return 1;
}

static int solve_ik(
    const double *tgt, const double *obs, int64_t *rng,
    double *q_out, double *pos_err_out, double *ori_err_out, int *iters_out
) {
    double fk_p[21], fk_z[18], fk_r[9], err6[6], jac[36], mat[36], sol[6], dq[6];
    double q[6], q_try[6], best_q[6];
    double best_score = 1.0e30;
    double best_pe = 1.0e30;
    double best_oe = 1.0e30;
    int best_ok = 0;
    int total_iters = 0;
    for (int j = 0; j < DOF; j++) {
        best_q[j] = 0.0;
    }

    for (int rs = 0; rs < IK_RESTARTS; rs++) {
        for (int j = 0; j < DOF; j++) {
            *rng = lcg_next(*rng);
            q[j] = (lcg_unit(*rng) * 2.0 - 1.0) * 1.4;
        }
        double lam = 0.15;
        fk_chain(q, fk_p, fk_z, fk_r);
        pose_error(fk_p, fk_r, tgt, err6);
        double pe = sqrt(err6[0] * err6[0] + err6[1] * err6[1] + err6[2] * err6[2]);
        double oe = sqrt(err6[3] * err6[3] + err6[4] * err6[4] + err6[5] * err6[5]);
        double cost = pe * pe + 0.25 * oe * oe;

        for (int it = 0; it < IK_ITERS; it++) {
            if (pe < IK_POS_TOL && oe < IK_ORI_TOL) {
                break;
            }
            total_iters = total_iters + 1;
            if (!solve_dls_step(fk_p, fk_z, err6, lam, jac, mat, sol, dq)) {
                lam = clamp_d(lam * 2.5, 1.0e-4, 4.0);
                continue;
            }
            for (int j = 0; j < DOF; j++) {
                q_try[j] = clamp_d(q[j] + dq[j], 0.0 - Q_LIM, Q_LIM);
            }
            fk_chain(q_try, fk_p, fk_z, fk_r);
            pose_error(fk_p, fk_r, tgt, err6);
            double npe = sqrt(err6[0] * err6[0] + err6[1] * err6[1] + err6[2] * err6[2]);
            double noe = sqrt(err6[3] * err6[3] + err6[4] * err6[4] + err6[5] * err6[5]);
            double ncost = npe * npe + 0.25 * noe * noe;
            if (ncost < cost) {
                for (int j = 0; j < DOF; j++) {
                    q[j] = q_try[j];
                }
                pe = npe;
                oe = noe;
                cost = ncost;
                lam = clamp_d(lam * 0.65, 1.0e-4, 4.0);
            } else {
                fk_chain(q, fk_p, fk_z, fk_r);
                pose_error(fk_p, fk_r, tgt, err6);
                lam = clamp_d(lam * 2.2, 1.0e-4, 4.0);
            }
        }
        int free = !config_collides(q, obs, fk_p, fk_z, fk_r);
        int conv = (pe < 1.0e-3 && oe < 1.0e-2);
        double score = pe + 0.5 * oe + (free ? 0.0 : 100.0);
        if (score < best_score) {
            best_score = score;
            best_pe = pe;
            best_oe = oe;
            best_ok = (free && conv) ? 1 : 0;
            for (int j = 0; j < DOF; j++) {
                best_q[j] = q[j];
            }
        }
        if (best_ok) {
            break;
        }
    }
    for (int j = 0; j < DOF; j++) {
        q_out[j] = best_q[j];
    }
    *pos_err_out = best_pe;
    *ori_err_out = best_oe;
    *iters_out = total_iters;
    return best_ok;
}

static void init_scene(int64_t *rng, double *obs, double *q_start, double *tgt) {
    double fk_p[21], fk_z[18], fk_r[9], q_ref[6];
    for (int m = 0; m < NUM_OBS; m++) {
        *rng = lcg_next(*rng);
        double ang = (lcg_unit(*rng) * 2.0 - 1.0) * 3.0 + (double)m * 1.0471975511965976;
        *rng = lcg_next(*rng);
        double rad_xy = 0.50 + lcg_unit(*rng) * 0.42;
        *rng = lcg_next(*rng);
        double cz = 0.25 + lcg_unit(*rng) * 0.70;
        *rng = lcg_next(*rng);
        double sr = 0.10 + lcg_unit(*rng) * 0.05;
        double sa = 0.0, ca = 0.0;
        fast_sincos(ang, &sa, &ca);
        obs[m * 4 + 0] = rad_xy * ca;
        obs[m * 4 + 1] = rad_xy * sa;
        obs[m * 4 + 2] = cz;
        obs[m * 4 + 3] = sr;
    }
    for (int attempt = 0; attempt < 64; attempt++) {
        for (int j = 0; j < DOF; j++) {
            *rng = lcg_next(*rng);
            q_start[j] = (lcg_unit(*rng) * 2.0 - 1.0) * 1.6;
        }
        if (!config_collides(q_start, obs, fk_p, fk_z, fk_r)) {
            break;
        }
    }
    for (int attempt = 0; attempt < 64; attempt++) {
        for (int j = 0; j < DOF; j++) {
            *rng = lcg_next(*rng);
            q_ref[j] = (lcg_unit(*rng) * 2.0 - 1.0) * 1.8;
        }
        if (dist6(q_start, q_ref) >= 1.8 && !config_collides(q_ref, obs, fk_p, fk_z, fk_r)) {
            break;
        }
    }
    fk_chain(q_ref, fk_p, fk_z, fk_r);
    tgt[0] = fk_p[18];
    tgt[1] = fk_p[19];
    tgt[2] = fk_p[20];
    for (int i = 0; i < 9; i++) {
        tgt[3 + i] = fk_r[i];
    }
}

typedef struct {
    int nodes;
    int rewires;
    int path_ok;
    int path_edges;
    double path_cost;
    uint64_t h;
} PlanRes;

static PlanRes run_rrt_star(
    const double *q_start, const double *q_goal, const double *obs, int64_t *rng, uint64_t h
) {
    double tree_q[MAX_NODES * DOF];
    double tree_cost[MAX_NODES];
    double nb_dist[MAX_NODES];
    int parent[MAX_NODES];
    int nb_idx[MAX_NODES];
    int bfs_q[MAX_NODES];
    double q_rand[DOF], q_new[DOF], q_tmp[DOF], fk_p[21], fk_z[18], fk_r[9];

    for (int j = 0; j < DOF; j++) {
        tree_q[j] = q_start[j];
    }
    tree_cost[0] = 0.0;
    parent[0] = -1;
    int n_nodes = 1;
    int rewires = 0;

    for (int it = 0; it < RRT_ITERS; it++) {
        if ((it & 7) == 7) {
            for (int j = 0; j < DOF; j++) {
                q_rand[j] = q_goal[j];
            }
        } else {
            for (int j = 0; j < DOF; j++) {
                *rng = lcg_next(*rng);
                q_rand[j] = (lcg_unit(*rng) * 2.0 - 1.0) * 2.2;
            }
        }
        int near_i = 0;
        double near_d = dist6(&tree_q[0], q_rand);
        for (int i = 1; i < n_nodes; i++) {
            double d = dist6(&tree_q[i * DOF], q_rand);
            if (d < near_d) {
                near_d = d;
                near_i = i;
            }
        }
        if (near_d < 1.0e-9) {
            continue;
        }
        double scale_s = (near_d > STEP_LEN) ? (STEP_LEN / near_d) : 1.0;
        for (int j = 0; j < DOF; j++) {
            double base = tree_q[near_i * DOF + j];
            q_new[j] = clamp_d(base + scale_s * (q_rand[j] - base), 0.0 - Q_LIM, Q_LIM);
        }
        if (!edge_free(&tree_q[near_i * DOF], q_new, obs, q_tmp, fk_p, fk_z, fk_r)) {
            continue;
        }
        double r_rad = 6.5 / sqrt(sqrt((double)n_nodes + 1.0));
        if (r_rad > 2.85) {
            r_rad = 2.85;
        }
        int n_nb = 0;
        for (int i = 0; i < n_nodes; i++) {
            double d = dist6(&tree_q[i * DOF], q_new);
            if (d <= r_rad) {
                nb_idx[n_nb] = i;
                nb_dist[n_nb] = d;
                n_nb = n_nb + 1;
            }
        }
        int best_p = near_i;
        double best_c = tree_cost[near_i] + dist6(&tree_q[near_i * DOF], q_new);
        for (int k = 0; k < n_nb; k++) {
            int idx = nb_idx[k];
            double cand_c = tree_cost[idx] + nb_dist[k];
            if (cand_c + 1.0e-9 < best_c) {
                if (edge_free(&tree_q[idx * DOF], q_new, obs, q_tmp, fk_p, fk_z, fk_r)) {
                    best_c = cand_c;
                    best_p = idx;
                }
            }
        }
        int new_i = n_nodes;
        for (int j = 0; j < DOF; j++) {
            tree_q[new_i * DOF + j] = q_new[j];
        }
        tree_cost[new_i] = best_c;
        parent[new_i] = best_p;
        n_nodes = n_nodes + 1;

        for (int k = 0; k < n_nb; k++) {
            int idx = nb_idx[k];
            if (idx == best_p) {
                continue;
            }
            double rw_c = best_c + nb_dist[k];
            if (rw_c + 1.0e-9 < tree_cost[idx]) {
                if (edge_free(&tree_q[new_i * DOF], &tree_q[idx * DOF], obs, q_tmp, fk_p, fk_z, fk_r)) {
                    double delta = tree_cost[idx] - rw_c;
                    parent[idx] = new_i;
                    tree_cost[idx] = rw_c;
                    rewires = rewires + 1;
                    int qh = 0, qt = 0;
                    bfs_q[qt] = idx;
                    qt = qt + 1;
                    while (qh < qt) {
                        int u = bfs_q[qh];
                        qh = qh + 1;
                        for (int v = 0; v < n_nodes; v++) {
                            if (parent[v] == u) {
                                tree_cost[v] = tree_cost[v] - delta;
                                bfs_q[qt] = v;
                                qt = qt + 1;
                            }
                        }
                    }
                }
            }
        }
    }

    int goal_p = -1;
    double goal_c = 1.0e30;
    for (int i = 0; i < n_nodes; i++) {
        double d = dist6(&tree_q[i * DOF], q_goal);
        if (d <= GOAL_RAD && tree_cost[i] + d < goal_c) {
            if (edge_free(&tree_q[i * DOF], q_goal, obs, q_tmp, fk_p, fk_z, fk_r)) {
                goal_c = tree_cost[i] + d;
                goal_p = i;
            }
        }
    }
    int path_ok = 0;
    int path_edges = 0;
    double path_cost = 0.0;
    if (goal_p >= 0) {
        path_ok = 1;
        path_cost = goal_c;
        int cur = goal_p;
        path_edges = 1;
        while (cur > 0 && parent[cur] >= 0 && path_edges < MAX_NODES) {
            cur = parent[cur];
            path_edges = path_edges + 1;
        }
    }
    h = fnv_fold_i64(h, (int64_t)n_nodes);
    h = fnv_fold_i64(h, (int64_t)rewires);
    h = fnv_fold_i64(h, (int64_t)path_ok);
    h = fnv_fold_i64(h, (int64_t)path_edges);
    h = fnv_fold_i64(h, round_i64(path_cost * 1.0e6));
    for (int i = 0; i < n_nodes; i++) {
        h = fnv_fold_i64(h, round_i64(tree_cost[i] * 1.0e6));
        h = fnv_fold_i64(h, (int64_t)parent[i]);
    }
    PlanRes res = {n_nodes, rewires, path_ok, path_edges, path_cost, h};
    return res;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9' || acc > 100000) {
            return def_val;
        }
        acc = acc * 10 + (s[i] - '0');
    }
    return (acc > 0 && acc <= 1000000) ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int tasks = TASKS_PER_SCALE * scale;
    double obs[NUM_OBS * 4], q_start[DOF], q_goal[DOF], tgt[12];
    int total_ik_ok = 0, total_ik_iters = 0, total_nodes = 0;
    int total_rewires = 0, total_paths = 0, total_edges = 0;
    double sum_pe = 0.0, sum_oe = 0.0, sum_cost = 0.0;
    uint64_t h = FNV64_OFFSET;

    for (int t = 0; t < tasks; t++) {
        int64_t rng = 135791LL + (int64_t)t * 104729LL;
        init_scene(&rng, obs, q_start, tgt);
        double pe = 0.0, oe = 0.0;
        int ik_it = 0;
        int ik_ok = solve_ik(tgt, obs, &rng, q_goal, &pe, &oe, &ik_it);
        total_ik_ok = total_ik_ok + ik_ok;
        total_ik_iters = total_ik_iters + ik_it;
        sum_pe = sum_pe + pe;
        sum_oe = sum_oe + oe;
        h = fnv_fold_i64(h, (int64_t)ik_ok);
        h = fnv_fold_i64(h, round_i64(pe * 1.0e9));
        h = fnv_fold_i64(h, round_i64(oe * 1.0e9));
        for (int j = 0; j < DOF; j++) {
            h = fnv_fold_i64(h, round_i64(q_goal[j] * 1.0e6));
        }
        PlanRes pr = run_rrt_star(q_start, q_goal, obs, &rng, h);
        total_nodes = total_nodes + pr.nodes;
        total_rewires = total_rewires + pr.rewires;
        total_paths = total_paths + pr.path_ok;
        total_edges = total_edges + pr.path_edges;
        sum_cost = sum_cost + pr.path_cost;
        h = pr.h;
    }

    printf(
        "robotics_rrt_star_ik scale=%d tasks=%d dof=6 obs=6 iters=180\n"
        "ik ok=%d/%d iters=%d sum_pos_err_e6=%lld sum_ori_err_e6=%lld\n"
        "rrt nodes=%d rewires=%d paths=%d/%d edges=%d sum_cost_e6=%lld fnv64=%016llx\n",
        scale, tasks,
        total_ik_ok, tasks, total_ik_iters,
        (long long)round_i64(sum_pe * 1.0e6), (long long)round_i64(sum_oe * 1.0e6),
        total_nodes, total_rewires, total_paths, tasks, total_edges,
        (long long)round_i64(sum_cost * 1.0e6), (unsigned long long)h
    );
    return 0;
}
