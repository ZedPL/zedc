/*
 * 2D Pose-Graph SLAM Gauss-Newton Sparse Normal Equations + Schur Complement + Cholesky Solve
 * Reference C99 implementation over 64 robot poses (192 DOF) and 256 landmarks (512 DOF).
 *
 * Pure IEEE-754 arithmetic (bit-exact with Pure Zed implementation under -ffp-contract=off).
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define N_POSES 64
#define N_LANDMARKS 256
#define POSE_DIM (N_POSES * 3)
#define LM_DIM (N_LANDMARKS * 2)
#define MAX_LOOPS 64
#define MAX_OBS_PER_LM 8
#define MAX_OBS (N_LANDMARKS * MAX_OBS_PER_LM)
#define GN_ITERS 6
#define EPISODES_PER_SCALE 8

static const double PI_V = 3.14159265358979323846;
static const double HALF_PI = 1.57079632679489661923;
static const double TWO_PI = 6.28318530717958647692;
static const double ODOM_W_XY = 50.0;
static const double ODOM_W_TH = 160.0;
static const double LOOP_W_XY = 60.0;
static const double LOOP_W_TH = 180.0;
static const double OBS_W_R = 80.0;
static const double OBS_W_B = 200.0;
static const double PRIOR_W = 1000000.0;
static const double LM_LAMBDA = 1.0e-3;
static const double HUBER_DELTA = 2.5;

static inline int64_t ri64(double v) {
    return (int64_t)(v >= 0.0 ? (v + 0.5) : (v - 0.5));
}

static inline double wrap_angle(double a) {
    return a - (double)ri64(a / TWO_PI) * TWO_PI;
}

static inline double fsin(double x) {
    double r0 = x - (double)ri64(x / TWO_PI) * TWO_PI;
    double r = r0 > HALF_PI ? (PI_V - r0) : (r0 < -HALF_PI ? (-PI_V - r0) : r0);
    double r2 = r * r;
    return r * (1.0 - r2 / 6.0 * (1.0 - r2 / 20.0 * (1.0 - r2 / 42.0 *
           (1.0 - r2 / 72.0 * (1.0 - r2 / 110.0)))));
}

static inline double fcos(double x) {
    return fsin(x + HALF_PI);
}

static inline double fatan_unit(double t) {
    double u = t / (1.0 + sqrt(1.0 + t * t));
    double u2 = u * u;
    double p = u * (1.0 + u2 * (-1.0 / 3.0 + u2 * (1.0 / 5.0 + u2 *
               (-1.0 / 7.0 + u2 * (1.0 / 9.0 + u2 * (-1.0 / 11.0 + u2 * (1.0 / 13.0)))))));
    return 2.0 * p;
}

static inline double fatan2(double y, double x) {
    double ax = x < 0.0 ? -x : x;
    double ay = y < 0.0 ? -y : y;
    if (ax == 0.0 && ay == 0.0) return 0.0;
    double ang;
    if (ax >= ay) {
        ang = fatan_unit(ay / ax);
    } else {
        ang = HALF_PI - fatan_unit(ax / ay);
    }
    if (x < 0.0) ang = PI_V - ang;
    return y < 0.0 ? -ang : ang;
}

static inline uint32_t rng_next(uint32_t s) {
    return (uint32_t)(s * 1664525u + 1013904223u);
}

static inline double rng_tri(uint32_t *st) {
    uint32_t s1 = rng_next(*st);
    uint32_t s2 = rng_next(s1);
    *st = s2;
    return (double)s1 / 4294967296.0 + (double)s2 / 4294967296.0 - 1.0;
}

static inline uint64_t fnv64_step(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h ^= (u >> (k * 8)) & 255ULL;
        h *= 1099511628211ULL;
    }
    return h;
}

typedef struct {
    double gx[N_POSES], gy[N_POSES], gth[N_POSES];
    double glx[N_LANDMARKS], gly[N_LANDMARKS];
    double px[N_POSES], py[N_POSES], pth[N_POSES];
    double lx[N_LANDMARKS], ly[N_LANDMARKS];

    /* Odometry measurements (N_POSES - 1) */
    double odom_dx[N_POSES], odom_dy[N_POSES], odom_dth[N_POSES];

    /* Loop closure pose-pose edges */
    int n_loops;
    int loop_i[MAX_LOOPS], loop_j[MAX_LOOPS];
    double loop_dx[MAX_LOOPS], loop_dy[MAX_LOOPS], loop_dth[MAX_LOOPS];

    /* Landmark-to-pose CSR observations */
    int n_obs;
    int lm_off[N_LANDMARKS + 1];
    int obs_pose[MAX_OBS];
    double obs_r[MAX_OBS], obs_b[MAX_OBS];

    /* Sparse normal equation buffers */
    double hpp[POSE_DIM * POSE_DIM];
    double bp[POSE_DIM];
    double hll[N_LANDMARKS * 3];
    double hll_inv[N_LANDMARKS * 3];
    double bl[LM_DIM];
    double hpl[MAX_OBS * 6];
    double chol[POSE_DIM * POSE_DIM];
    double yvec[POSE_DIM];
    double dp[POSE_DIM];
} SlamWs;

static void build_episode(SlamWs *ws, int ep) {
    uint32_t s = 2654435769u ^ (uint32_t)((uint64_t)ep * 2654435761ULL);
    double phase = (double)ep * 0.17;
    double rscale = 1.0 + 0.03 * fsin((double)ep * 0.41);

    for (int i = 0; i < N_POSES; i++) {
        double t = (double)i * TWO_PI / (double)N_POSES + phase;
        ws->gx[i] = rscale * (10.0 * fsin(t) + 1.5 * fcos(2.0 * t));
        ws->gy[i] = rscale * (8.0 * fsin(2.0 * t) + 1.2 * fsin(3.0 * t));
    }
    for (int i = 0; i < N_POSES; i++) {
        int nxt = (i + 1) % N_POSES;
        ws->gth[i] = fatan2(ws->gy[nxt] - ws->gy[i], ws->gx[nxt] - ws->gx[i]);
    }

    for (int lm = 0; lm < N_LANDMARKS; lm++) {
        int r = lm / 16;
        int c = lm % 16;
        double jx = rng_tri(&s) * 0.55;
        double jy = rng_tri(&s) * 0.55;
        ws->glx[lm] = -12.75 + (double)c * 1.7 + jx;
        ws->gly[lm] = -10.5 + (double)r * 1.4 + jy;
    }

    /* Odometry edges */
    for (int i = 0; i < N_POSES - 1; i++) {
        double dx = ws->gx[i + 1] - ws->gx[i];
        double dy = ws->gy[i + 1] - ws->gy[i];
        double ci = fcos(ws->gth[i]);
        double si = fsin(ws->gth[i]);
        double nx = rng_tri(&s) * 0.04;
        double ny = rng_tri(&s) * 0.04;
        double nt = rng_tri(&s) * 0.015;
        ws->odom_dx[i] = ci * dx + si * dy + nx;
        ws->odom_dy[i] = -si * dx + ci * dy + ny;
        ws->odom_dth[i] = wrap_angle(ws->gth[i + 1] - ws->gth[i] + nt);
    }

    /* Loop-closure pose-pose edges */
    int nl = 0;
    for (int i = 0; i < N_POSES && nl < MAX_LOOPS; i++) {
        for (int j = i + 8; j < N_POSES && nl < MAX_LOOPS; j++) {
            double dx = ws->gx[j] - ws->gx[i];
            double dy = ws->gy[j] - ws->gy[i];
            double d2 = dx * dx + dy * dy;
            if (d2 < 25.0) {
                double ci = fcos(ws->gth[i]);
                double si = fsin(ws->gth[i]);
                double nx = rng_tri(&s) * 0.05;
                double ny = rng_tri(&s) * 0.05;
                double nt = rng_tri(&s) * 0.02;
                ws->loop_i[nl] = i;
                ws->loop_j[nl] = j;
                ws->loop_dx[nl] = ci * dx + si * dy + nx;
                ws->loop_dy[nl] = -si * dx + ci * dy + ny;
                ws->loop_dth[nl] = wrap_angle(ws->gth[j] - ws->gth[i] + nt);
                nl++;
            }
        }
    }
    ws->n_loops = nl;

    /* Pose-landmark range-bearing observations in landmark CSR */
    int n_obs = 0;
    ws->lm_off[0] = 0;
    for (int lm = 0; lm < N_LANDMARKS; lm++) {
        int cnt = 0;
        for (int p = 0; p < N_POSES && cnt < MAX_OBS_PER_LM; p++) {
            double dx = ws->glx[lm] - ws->gx[p];
            double dy = ws->gly[lm] - ws->gy[p];
            double d2 = dx * dx + dy * dy;
            if (d2 > 0.09 && d2 < 52.0) {
                double nr = rng_tri(&s) * 0.045;
                double nb = rng_tri(&s) * 0.018;
                double rm = sqrt(d2) + nr;
                if (rm < 0.2) rm = 0.2;
                ws->obs_pose[n_obs] = p;
                ws->obs_r[n_obs] = rm;
                ws->obs_b[n_obs] = wrap_angle(fatan2(dy, dx) - ws->gth[p] + nb);
                n_obs++;
                cnt++;
            }
        }
        if (cnt < 2) {
            /* Guarantee at least 2 observations from nearest poses */
            int best0 = 0, best1 = 1;
            double bd0 = 1.0e30, bd1 = 1.0e30;
            for (int p = 0; p < N_POSES; p++) {
                double dx = ws->glx[lm] - ws->gx[p];
                double dy = ws->gly[lm] - ws->gy[p];
                double d2 = dx * dx + dy * dy;
                if (d2 < bd0) {
                    bd1 = bd0;
                    best1 = best0;
                    bd0 = d2;
                    best0 = p;
                } else if (d2 < bd1) {
                    bd1 = d2;
                    best1 = p;
                }
            }
            int picks[2] = { best0, best1 };
            for (int k = 0; k < 2; k++) {
                int p = picks[k];
                int dup = 0;
                for (int e = ws->lm_off[lm]; e < n_obs; e++) {
                    if (ws->obs_pose[e] == p) dup = 1;
                }
                if (!dup && cnt < MAX_OBS_PER_LM) {
                    double dx = ws->glx[lm] - ws->gx[p];
                    double dy = ws->gly[lm] - ws->gy[p];
                    double d2 = dx * dx + dy * dy;
                    double nr = rng_tri(&s) * 0.045;
                    double nb = rng_tri(&s) * 0.018;
                    double rm = sqrt(d2 > 0.04 ? d2 : 0.04) + nr;
                    if (rm < 0.2) rm = 0.2;
                    ws->obs_pose[n_obs] = p;
                    ws->obs_r[n_obs] = rm;
                    ws->obs_b[n_obs] = wrap_angle(fatan2(dy, dx) - ws->gth[p] + nb);
                    n_obs++;
                    cnt++;
                }
            }
        }
        ws->lm_off[lm + 1] = n_obs;
    }
    ws->n_obs = n_obs;

    /* Dead-reckoning pose initialization */
    ws->px[0] = ws->gx[0];
    ws->py[0] = ws->gy[0];
    ws->pth[0] = ws->gth[0];
    for (int i = 0; i < N_POSES - 1; i++) {
        double ci = fcos(ws->pth[i]);
        double si = fsin(ws->pth[i]);
        ws->px[i + 1] = ws->px[i] + ci * ws->odom_dx[i] - si * ws->odom_dy[i];
        ws->py[i + 1] = ws->py[i] + si * ws->odom_dx[i] + ci * ws->odom_dy[i];
        ws->pth[i + 1] = wrap_angle(ws->pth[i] + ws->odom_dth[i]);
    }

    /* Landmark triangulation initialization from dead-reckoned poses */
    for (int lm = 0; lm < N_LANDMARKS; lm++) {
        int s_off = ws->lm_off[lm];
        int e_off = ws->lm_off[lm + 1];
        double sx = 0.0, sy = 0.0;
        int cnt = e_off - s_off;
        for (int k = s_off; k < e_off; k++) {
            int p = ws->obs_pose[k];
            double ang = ws->pth[p] + ws->obs_b[k];
            sx += ws->px[p] + ws->obs_r[k] * fcos(ang);
            sy += ws->py[p] + ws->obs_r[k] * fsin(ang);
        }
        double inv = cnt > 0 ? (1.0 / (double)cnt) : 0.0;
        ws->lx[lm] = sx * inv;
        ws->ly[lm] = sy * inv;
    }
}

static void add_pose_edge(
    SlamWs *ws,
    int pi,
    int pj,
    double zx,
    double zy,
    double zth,
    double wxy,
    double wth,
    int use_huber,
    double *chi2_acc
) {
    double dx = ws->px[pj] - ws->px[pi];
    double dy = ws->py[pj] - ws->py[pi];
    double ci = fcos(ws->pth[pi]);
    double si = fsin(ws->pth[pi]);

    double e0 = (ci * dx + si * dy) - zx;
    double e1 = (-si * dx + ci * dy) - zy;
    double e2 = wrap_angle(ws->pth[pj] - ws->pth[pi] - zth);

    double rho = wxy * (e0 * e0 + e1 * e1) + wth * e2 * e2;
    *chi2_acc += rho;

    double kh = 1.0;
    if (use_huber && rho > HUBER_DELTA * HUBER_DELTA) {
        kh = HUBER_DELTA / sqrt(rho);
    }
    double wx = kh * wxy;
    double wt = kh * wth;

    /* A = de/dpi (3x3), B = de/dpj (3x3) */
    double a00 = -ci, a01 = -si, a02 = -si * dx + ci * dy;
    double a10 = si,  a11 = -ci, a12 = -ci * dx - si * dy;
    double b00 = ci,  b01 = si;
    double b10 = -si, b11 = ci;

    int ri = pi * 3;
    int rj = pj * 3;

    ws->bp[ri + 0] += a00 * wx * e0 + a10 * wx * e1;
    ws->bp[ri + 1] += a01 * wx * e0 + a11 * wx * e1;
    ws->bp[ri + 2] += a02 * wx * e0 + a12 * wx * e1 - wt * e2;
    ws->bp[rj + 0] += b00 * wx * e0 + b10 * wx * e1;
    ws->bp[rj + 1] += b01 * wx * e0 + b11 * wx * e1;
    ws->bp[rj + 2] += wt * e2;

    double aa00 = a00 * wx * a00 + a10 * wx * a10;
    double aa01 = a00 * wx * a01 + a10 * wx * a11;
    double aa02 = a00 * wx * a02 + a10 * wx * a12;
    double aa11 = a01 * wx * a01 + a11 * wx * a11;
    double aa12 = a01 * wx * a02 + a11 * wx * a12;
    double aa22 = a02 * wx * a02 + a12 * wx * a12 + wt;

    double bb00 = b00 * wx * b00 + b10 * wx * b10;
    double bb01 = b00 * wx * b01 + b10 * wx * b11;
    double bb11 = b01 * wx * b01 + b11 * wx * b11;

    double ab00 = a00 * wx * b00 + a10 * wx * b10;
    double ab01 = a00 * wx * b01 + a10 * wx * b11;
    double ab10 = a01 * wx * b00 + a11 * wx * b10;
    double ab11 = a01 * wx * b01 + a11 * wx * b11;
    double ab20 = a02 * wx * b00 + a12 * wx * b10;
    double ab21 = a02 * wx * b01 + a12 * wx * b11;
    double ab22 = -wt;

    int r0 = ri * POSE_DIM;
    int r1 = (ri + 1) * POSE_DIM;
    int r2 = (ri + 2) * POSE_DIM;
    int c0 = rj * POSE_DIM;
    int c1 = (rj + 1) * POSE_DIM;
    int c2 = (rj + 2) * POSE_DIM;

    ws->hpp[r0 + ri]     += aa00; ws->hpp[r0 + ri + 1] += aa01; ws->hpp[r0 + ri + 2] += aa02;
    ws->hpp[r1 + ri]     += aa01; ws->hpp[r1 + ri + 1] += aa11; ws->hpp[r1 + ri + 2] += aa12;
    ws->hpp[r2 + ri]     += aa02; ws->hpp[r2 + ri + 1] += aa12; ws->hpp[r2 + ri + 2] += aa22;

    ws->hpp[c0 + rj]     += bb00; ws->hpp[c0 + rj + 1] += bb01;
    ws->hpp[c1 + rj]     += bb01; ws->hpp[c1 + rj + 1] += bb11;
    ws->hpp[c2 + rj + 2] += wt;

    ws->hpp[r0 + rj]     += ab00; ws->hpp[r0 + rj + 1] += ab01;
    ws->hpp[r1 + rj]     += ab10; ws->hpp[r1 + rj + 1] += ab11;
    ws->hpp[r2 + rj]     += ab20; ws->hpp[r2 + rj + 1] += ab21; ws->hpp[r2 + rj + 2] += ab22;

    ws->hpp[c0 + ri]     += ab00; ws->hpp[c1 + ri]     += ab01;
    ws->hpp[c0 + ri + 1] += ab10; ws->hpp[c1 + ri + 1] += ab11;
    ws->hpp[c0 + ri + 2] += ab20; ws->hpp[c1 + ri + 2] += ab21; ws->hpp[c2 + ri + 2] += ab22;
}

static double gn_step(SlamWs *ws) {
    memset(ws->hpp, 0, sizeof(ws->hpp));
    memset(ws->bp, 0, sizeof(ws->bp));
    memset(ws->hll, 0, sizeof(ws->hll));
    memset(ws->bl, 0, sizeof(ws->bl));

    /* LM damping on pose diagonal + anchor prior on pose 0 */
    for (int i = 0; i < POSE_DIM; i++) {
        ws->hpp[i * POSE_DIM + i] = LM_LAMBDA;
    }
    ws->hpp[0 * POSE_DIM + 0] += PRIOR_W;
    ws->hpp[1 * POSE_DIM + 1] += PRIOR_W;
    ws->hpp[2 * POSE_DIM + 2] += PRIOR_W;
    ws->bp[0] += PRIOR_W * (ws->px[0] - ws->gx[0]);
    ws->bp[1] += PRIOR_W * (ws->py[0] - ws->gy[0]);
    ws->bp[2] += PRIOR_W * wrap_angle(ws->pth[0] - ws->gth[0]);

    double chi2 = 0.0;

    /* 1. Odometry pose-pose factors */
    for (int i = 0; i < N_POSES - 1; i++) {
        add_pose_edge(ws, i, i + 1, ws->odom_dx[i], ws->odom_dy[i], ws->odom_dth[i],
                      ODOM_W_XY, ODOM_W_TH, 0, &chi2);
    }

    /* 2. Loop-closure pose-pose factors */
    for (int l = 0; l < ws->n_loops; l++) {
        add_pose_edge(ws, ws->loop_i[l], ws->loop_j[l],
                      ws->loop_dx[l], ws->loop_dy[l], ws->loop_dth[l],
                      LOOP_W_XY, LOOP_W_TH, 1, &chi2);
    }

    /* 3. Pose-landmark range-bearing factors */
    for (int lm = 0; lm < N_LANDMARKS; lm++) {
        int s_off = ws->lm_off[lm];
        int e_off = ws->lm_off[lm + 1];
        double h00 = LM_LAMBDA, h01 = 0.0, h11 = LM_LAMBDA;
        double bl0 = 0.0, bl1 = 0.0;

        for (int k = s_off; k < e_off; k++) {
            int p = ws->obs_pose[k];
            double dx = ws->lx[lm] - ws->px[p];
            double dy = ws->ly[lm] - ws->py[p];
            double q = dx * dx + dy * dy;
            if (q < 1.0e-6) q = 1.0e-6;
            double r = sqrt(q);
            double er = r - ws->obs_r[k];
            double eb = wrap_angle(fatan2(dy, dx) - ws->pth[p] - ws->obs_b[k]);

            double rho = OBS_W_R * er * er + OBS_W_B * eb * eb;
            chi2 += rho;
            double kh = (rho > HUBER_DELTA * HUBER_DELTA) ? (HUBER_DELTA / sqrt(rho)) : 1.0;
            double wr = kh * OBS_W_R;
            double wb = kh * OBS_W_B;

            double jp00 = -dx / r, jp01 = -dy / r;
            double jp10 =  dy / q, jp11 = -dx / q, jp12 = -1.0;
            double jl00 =  dx / r, jl01 =  dy / r;
            double jl10 = -dy / q, jl11 =  dx / q;

            int rp = p * 3;
            /* Hpp[p,p] += Jp^T W Jp */
            ws->hpp[(rp + 0) * POSE_DIM + (rp + 0)] += wr * jp00 * jp00 + wb * jp10 * jp10;
            ws->hpp[(rp + 0) * POSE_DIM + (rp + 1)] += wr * jp00 * jp01 + wb * jp10 * jp11;
            ws->hpp[(rp + 0) * POSE_DIM + (rp + 2)] += wb * jp10 * jp12;
            ws->hpp[(rp + 1) * POSE_DIM + (rp + 0)] += wr * jp01 * jp00 + wb * jp11 * jp10;
            ws->hpp[(rp + 1) * POSE_DIM + (rp + 1)] += wr * jp01 * jp01 + wb * jp11 * jp11;
            ws->hpp[(rp + 1) * POSE_DIM + (rp + 2)] += wb * jp11 * jp12;
            ws->hpp[(rp + 2) * POSE_DIM + (rp + 0)] += wb * jp12 * jp10;
            ws->hpp[(rp + 2) * POSE_DIM + (rp + 1)] += wb * jp12 * jp11;
            ws->hpp[(rp + 2) * POSE_DIM + (rp + 2)] += wb * jp12 * jp12;

            /* bp[p] += Jp^T W e */
            ws->bp[rp + 0] += wr * jp00 * er + wb * jp10 * eb;
            ws->bp[rp + 1] += wr * jp01 * er + wb * jp11 * eb;
            ws->bp[rp + 2] += wb * jp12 * eb;

            /* Hll[lm] += Jl^T W Jl */
            h00 += wr * jl00 * jl00 + wb * jl10 * jl10;
            h01 += wr * jl00 * jl01 + wb * jl10 * jl11;
            h11 += wr * jl01 * jl01 + wb * jl11 * jl11;

            /* bl[lm] += Jl^T W e */
            bl0 += wr * jl00 * er + wb * jl10 * eb;
            bl1 += wr * jl01 * er + wb * jl11 * eb;

            /* Hpl[k] = Jp^T W Jl (3x2) */
            int ho = k * 6;
            ws->hpl[ho + 0] = wr * jp00 * jl00 + wb * jp10 * jl10;
            ws->hpl[ho + 1] = wr * jp00 * jl01 + wb * jp10 * jl11;
            ws->hpl[ho + 2] = wr * jp01 * jl00 + wb * jp11 * jl10;
            ws->hpl[ho + 3] = wr * jp01 * jl01 + wb * jp11 * jl11;
            ws->hpl[ho + 4] = wb * jp12 * jl10;
            ws->hpl[ho + 5] = wb * jp12 * jl11;
        }

        ws->hll[lm * 3 + 0] = h00;
        ws->hll[lm * 3 + 1] = h01;
        ws->hll[lm * 3 + 2] = h11;
        ws->bl[lm * 2 + 0] = bl0;
        ws->bl[lm * 2 + 1] = bl1;

        /* 4. Exact 2x2 inverse of Hll[lm] and Schur complement into Hpp, bp */
        double det = h00 * h11 - h01 * h01;
        double inv_det = det > 1.0e-18 ? (1.0 / det) : 0.0;
        double i00 = h11 * inv_det;
        double i01 = -h01 * inv_det;
        double i11 = h00 * inv_det;
        ws->hll_inv[lm * 3 + 0] = i00;
        ws->hll_inv[lm * 3 + 1] = i01;
        ws->hll_inv[lm * 3 + 2] = i11;

        double w0 = i00 * bl0 + i01 * bl1;
        double w1 = i01 * bl0 + i11 * bl1;

        for (int a = s_off; a < e_off; a++) {
            int pa = ws->obs_pose[a] * 3;
            int ha = a * 6;
            double a00 = ws->hpl[ha + 0], a01 = ws->hpl[ha + 1];
            double a10 = ws->hpl[ha + 2], a11 = ws->hpl[ha + 3];
            double a20 = ws->hpl[ha + 4], a21 = ws->hpl[ha + 5];

            ws->bp[pa + 0] -= a00 * w0 + a01 * w1;
            ws->bp[pa + 1] -= a10 * w0 + a11 * w1;
            ws->bp[pa + 2] -= a20 * w0 + a21 * w1;

            double m00 = a00 * i00 + a01 * i01, m01 = a00 * i01 + a01 * i11;
            double m10 = a10 * i00 + a11 * i01, m11 = a10 * i01 + a11 * i11;
            double m20 = a20 * i00 + a21 * i01, m21 = a20 * i01 + a21 * i11;

            for (int b = s_off; b < e_off; b++) {
                int pb = ws->obs_pose[b] * 3;
                int hb = b * 6;
                double b00 = ws->hpl[hb + 0], b01 = ws->hpl[hb + 1];
                double b10 = ws->hpl[hb + 2], b11 = ws->hpl[hb + 3];
                double b20 = ws->hpl[hb + 4], b21 = ws->hpl[hb + 5];

                ws->hpp[(pa + 0) * POSE_DIM + (pb + 0)] -= m00 * b00 + m01 * b01;
                ws->hpp[(pa + 0) * POSE_DIM + (pb + 1)] -= m00 * b10 + m01 * b11;
                ws->hpp[(pa + 0) * POSE_DIM + (pb + 2)] -= m00 * b20 + m01 * b21;
                ws->hpp[(pa + 1) * POSE_DIM + (pb + 0)] -= m10 * b00 + m11 * b01;
                ws->hpp[(pa + 1) * POSE_DIM + (pb + 1)] -= m10 * b10 + m11 * b11;
                ws->hpp[(pa + 1) * POSE_DIM + (pb + 2)] -= m10 * b20 + m11 * b21;
                ws->hpp[(pa + 2) * POSE_DIM + (pb + 0)] -= m20 * b00 + m21 * b01;
                ws->hpp[(pa + 2) * POSE_DIM + (pb + 1)] -= m20 * b10 + m21 * b11;
                ws->hpp[(pa + 2) * POSE_DIM + (pb + 2)] -= m20 * b20 + m21 * b21;
            }
        }
    }

    /* 5. Cholesky factorization S = L L^T on POSE_DIM x POSE_DIM */
    for (int i = 0; i < POSE_DIM; i++) {
        int ri = i * POSE_DIM;
        for (int j = 0; j <= i; j++) {
            int rj = j * POSE_DIM;
            double sum = ws->hpp[ri + j];
            for (int k = 0; k < j; k++) {
                sum -= ws->chol[ri + k] * ws->chol[rj + k];
            }
            if (i == j) {
                ws->chol[ri + i] = sqrt(sum > 1.0e-12 ? sum : 1.0e-12);
            } else {
                ws->chol[ri + j] = sum / ws->chol[rj + j];
            }
        }
    }

    /* 6. Forward solve L y = -bp */
    for (int i = 0; i < POSE_DIM; i++) {
        int ri = i * POSE_DIM;
        double sum = -ws->bp[i];
        for (int k = 0; k < i; k++) {
            sum -= ws->chol[ri + k] * ws->yvec[k];
        }
        ws->yvec[i] = sum / ws->chol[ri + i];
    }

    /* 7. Backward solve L^T dp = y */
    for (int i = POSE_DIM - 1; i >= 0; i--) {
        double sum = ws->yvec[i];
        for (int k = i + 1; k < POSE_DIM; k++) {
            sum -= ws->chol[k * POSE_DIM + i] * ws->dp[k];
        }
        ws->dp[i] = sum / ws->chol[i * POSE_DIM + i];
    }

    /* 8. Update poses */
    for (int i = 0; i < N_POSES; i++) {
        ws->px[i] += ws->dp[i * 3 + 0];
        ws->py[i] += ws->dp[i * 3 + 1];
        ws->pth[i] = wrap_angle(ws->pth[i] + ws->dp[i * 3 + 2]);
    }

    /* 9. Back-substitute and update all 256 landmarks */
    for (int lm = 0; lm < N_LANDMARKS; lm++) {
        int s_off = ws->lm_off[lm];
        int e_off = ws->lm_off[lm + 1];
        double r0 = ws->bl[lm * 2 + 0];
        double r1 = ws->bl[lm * 2 + 1];
        for (int a = s_off; a < e_off; a++) {
            int pa = ws->obs_pose[a] * 3;
            int ha = a * 6;
            double d0 = ws->dp[pa + 0];
            double d1 = ws->dp[pa + 1];
            double d2 = ws->dp[pa + 2];
            r0 += ws->hpl[ha + 0] * d0 + ws->hpl[ha + 2] * d1 + ws->hpl[ha + 4] * d2;
            r1 += ws->hpl[ha + 1] * d0 + ws->hpl[ha + 3] * d1 + ws->hpl[ha + 5] * d2;
        }
        double i00 = ws->hll_inv[lm * 3 + 0];
        double i01 = ws->hll_inv[lm * 3 + 1];
        double i11 = ws->hll_inv[lm * 3 + 2];
        ws->lx[lm] -= i00 * r0 + i01 * r1;
        ws->ly[lm] -= i01 * r0 + i11 * r1;
    }

    return chi2;
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        long v = strtol(argv[1], NULL, 10);
        if (v > 0 && v <= 1000000) scale = (int)v;
    }
    int episodes = EPISODES_PER_SCALE * scale;
    SlamWs *ws = (SlamWs *)calloc(1, sizeof(SlamWs));
    if (!ws) return 1;

    uint64_t fnv = 14695981039346656037ULL;
    int64_t total_loops = 0;
    int64_t total_obs = 0;
    double sum_chi2_init = 0.0;
    double sum_chi2_final = 0.0;
    double sum_pose_rmse = 0.0;
    double sum_lm_rmse = 0.0;

    for (int ep = 0; ep < episodes; ep++) {
        build_episode(ws, ep);
        total_loops += ws->n_loops;
        total_obs += ws->n_obs;

        double c0 = 0.0, cf = 0.0;
        for (int it = 0; it < GN_ITERS; it++) {
            double c = gn_step(ws);
            if (it == 0) c0 = c;
            cf = c;
        }
        sum_chi2_init += c0;
        sum_chi2_final += cf;

        double pe2 = 0.0;
        for (int i = 0; i < N_POSES; i++) {
            double ex = ws->px[i] - ws->gx[i];
            double ey = ws->py[i] - ws->gy[i];
            pe2 += ex * ex + ey * ey;
            fnv = fnv64_step(fnv, ri64(ws->px[i] * 1000000.0));
            fnv = fnv64_step(fnv, ri64(ws->py[i] * 1000000.0));
            fnv = fnv64_step(fnv, ri64(ws->pth[i] * 1000000.0));
        }
        double le2 = 0.0;
        for (int lm = 0; lm < N_LANDMARKS; lm++) {
            double ex = ws->lx[lm] - ws->glx[lm];
            double ey = ws->ly[lm] - ws->gly[lm];
            le2 += ex * ex + ey * ey;
            fnv = fnv64_step(fnv, ri64(ws->lx[lm] * 1000000.0));
            fnv = fnv64_step(fnv, ri64(ws->ly[lm] * 1000000.0));
        }
        sum_pose_rmse += sqrt(pe2 / (double)N_POSES);
        sum_lm_rmse += sqrt(le2 / (double)N_LANDMARKS);
        fnv = fnv64_step(fnv, ri64(cf * 10000.0));
    }

    printf("kalman_slam_ekf_pose_graph scale=%d episodes=%d poses=%d landmarks=%d iters=%d\n",
           scale, episodes, N_POSES, N_LANDMARKS, GN_ITERS);
    printf("stats loops=%lld obs=%lld chi2_init_e2=%lld chi2_final_e2=%lld pose_rmse_e6=%lld lm_rmse_e6=%lld\n",
           (long long)total_loops, (long long)total_obs,
           (long long)ri64(sum_chi2_init * 100.0), (long long)ri64(sum_chi2_final * 100.0),
           (long long)ri64((sum_pose_rmse / (double)episodes) * 1000000.0),
           (long long)ri64((sum_lm_rmse / (double)episodes) * 1000000.0));
    printf("result fnv64=%016llx\n", (unsigned long long)fnv);

    free(ws);
    return 0;
}
