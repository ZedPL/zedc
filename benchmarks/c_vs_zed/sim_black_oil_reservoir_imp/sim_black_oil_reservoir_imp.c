/*
 * 2D Two-Phase Porous-Media Darcy Flow IMPES Reservoir Simulator (C99).
 *
 * Implements on an NxN heterogeneous reservoir grid (N = 80, dx = dy = 10 m, h = 5 m):
 *   - Deterministic fluvial channel + shale baffle permeability & porosity fields
 *   - Corey quadratic relative permeabilities (water/oil, M = 4 viscosity ratio)
 *   - Smooth rational capillary pressure Pc(Sw) and slight rock/fluid compressibility
 *   - Peaceman BHP-controlled quarter-five-spot injectors and producers
 *   - 5-point TPFA pressure assembly with phase-upwind mobilities & Red-Black SOR solve
 *   - Strictly conservative upwind water saturation transport with adaptive CFL dt
 *   - 64-bit FNV-1a verification digest over pressure, saturation, and production totals.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define GRID_N 80
#define CELLS (GRID_N * GRID_N)
#define NUM_STEPS 180
#define PRESSURE_ITERS 48

static const double THICK = 5.0;
static const double BULK_VOL = 500.0;
static const double SWC = 0.20;
static const double SW_MAX = 0.80;
static const double INV_SW_SPAN = 1.0 / 0.60;
static const double LAM_W_MAX = 0.80;
static const double LAM_O_MAX = 0.225;
static const double PC0 = 2.0;

static const double P_INIT = 200.0;
static const double SW_INIT = 0.22;
static const double P_INJ = 260.0;
static const double P_PROD = 140.0;
static const double PEACEMAN_COEF = 2.0973870062624395;

static const double SOR_OMEGA = 1.65;
static const double CFL_LIMIT = 0.45;
static const double DT_MIN = 0.05;
static const double DT_MAX = 2.0;
static const double EPS_FLUX = 1.0e-12;
static const double SCALE_E6 = 1.0e6;
static const double SCALE_E9 = 1.0e9;

static const uint32_t PRNG_SEED = UINT32_C(305419896);
static const uint64_t FNV64_OFFSET = UINT64_C(0xcbf29ce484222325);
static const uint64_t FNV64_PRIME = UINT64_C(0x00000100000001b3);

static inline double clamp_f64(double x, double lo, double hi) {
    return x < lo ? lo : (x > hi ? hi : x);
}

static inline int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5);
}

static inline uint32_t xorshift32(uint32_t s) {
    s ^= (s << 13);
    s ^= (s >> 17);
    s ^= (s << 5);
    return s;
}

static inline double prng_unit(uint32_t s) {
    return ((double)(s & UINT32_C(0x00ffffff)) / 16777216.0) * 2.0 - 1.0;
}

static inline uint64_t fnv64_step(uint64_t h, int64_t v) {
    return (h ^ (uint64_t)v) * FNV64_PRIME;
}

typedef struct {
    double pv[CELLS];
    double tx_geo[CELLS];
    double ty_geo[CELLS];
    double wi[CELLS];
    int well_type[CELLS];
    double well_bhp[CELLS];
} GridProps;

typedef struct {
    double lam_w[CELLS];
    double lam_o[CELLS];
    double pc[CELLS];
    double tx[CELLS];
    double ty[CELLS];
    double diag[CELLS];
    double rhs[CELLS];
    double net_qw[CELLS];
    double out_q[CELLS];
} WorkBufs;

static void init_reservoir(GridProps *gp, double *p, double *sw) {
    double perm[CELLS];
    uint32_t rng = PRNG_SEED;

    for (int j = 0; j < GRID_N; j++) {
        for (int i = 0; i < GRID_N; i++) {
            int idx = j * GRID_N + i;
            rng = xorshift32(rng);
            double u1 = prng_unit(rng);
            rng = xorshift32(rng);
            double u2 = prng_unit(rng);

            double x = ((double)i + 0.5) / (double)GRID_N;
            double y = ((double)j + 0.5) / (double)GRID_N;

            double chan_y = x + 0.14 * (4.0 * x * (1.0 - x) - 0.5);
            double d_chan = (y - chan_y) / 0.11;
            double k_chan = 1.15 / (1.0 + d_chan * d_chan);

            double sx = (x - 0.58) / 0.14;
            double sy = (y - 0.42) / 0.10;
            double k_shale = 0.20 / (1.0 + sx * sx + sy * sy);

            double bx = (x - 0.30) / 0.18;
            double by = (y - 0.72) / 0.12;
            double k_lobe = 0.45 / (1.0 + bx * bx + by * by);

            double k_base = clamp_f64(0.28 + k_chan + k_lobe - k_shale, 0.04, 2.20);
            double k_val = clamp_f64(k_base * (1.0 + 0.18 * u1), 0.03, 2.50);
            double phi_val = clamp_f64(0.18 + 0.04 * k_chan + 0.025 * u2, 0.12, 0.30);

            perm[idx] = k_val;
            gp->pv[idx] = BULK_VOL * phi_val;
            gp->wi[idx] = 0.0;
            gp->well_type[idx] = 0;
            gp->well_bhp[idx] = 0.0;
            p[idx] = P_INIT;
            sw[idx] = SW_INIT;
        }
    }

    for (int j = 0; j < GRID_N; j++) {
        for (int i = 0; i < GRID_N; i++) {
            int idx = j * GRID_N + i;
            if (i + 1 < GRID_N) {
                double kl = perm[idx];
                double kr = perm[idx + 1];
                gp->tx_geo[idx] = THICK * (2.0 * kl * kr / (kl + kr));
            } else {
                gp->tx_geo[idx] = 0.0;
            }
            if (j + 1 < GRID_N) {
                double kb = perm[idx];
                double kt = perm[idx + GRID_N];
                gp->ty_geo[idx] = THICK * (2.0 * kb * kt / (kb + kt));
            } else {
                gp->ty_geo[idx] = 0.0;
            }
        }
    }

    int w_i[4] = {2, 2, GRID_N - 3, GRID_N - 3};
    int w_j[4] = {2, GRID_N - 3, GRID_N - 3, 2};
    int w_t[4] = {1, 1, -1, -1};
    double w_p[4] = {P_INJ, P_INJ, P_PROD, P_PROD};

    for (int w = 0; w < 4; w++) {
        int idx = w_j[w] * GRID_N + w_i[w];
        gp->well_type[idx] = w_t[w];
        gp->well_bhp[idx] = w_p[w];
        gp->wi[idx] = PEACEMAN_COEF * perm[idx] * THICK;
    }
}

static void eval_mobilities(const double *sw, WorkBufs *wb) {
    for (int idx = 0; idx < CELLS; idx++) {
        double se = clamp_f64((sw[idx] - SWC) * INV_SW_SPAN, 0.0, 1.0);
        double om = 1.0 - se;
        wb->lam_w[idx] = LAM_W_MAX * se * se;
        wb->lam_o[idx] = LAM_O_MAX * om * om;
        wb->pc[idx] = PC0 * om * om / (1.0 + 4.0 * se);
    }
}

static void assemble_pressure_sys(
    const GridProps *gp, const double *p, const double *sw, double dt_est, WorkBufs *wb
) {
    double inv_dt = 1.0 / dt_est;

    for (int idx = 0; idx < CELLS; idx++) {
        double sw_i = sw[idx];
        double ct = 1.0e-5 + sw_i * 4.0e-5 + (1.0 - sw_i) * 1.2e-4;
        double acc = gp->pv[idx] * ct * inv_dt;
        double d_val = acc;
        double r_val = acc * p[idx];
        int wt = gp->well_type[idx];
        if (wt == 1) {
            double c_w = gp->wi[idx] * LAM_W_MAX;
            d_val += c_w;
            r_val += c_w * gp->well_bhp[idx];
        } else if (wt == -1) {
            double c_w = gp->wi[idx] * (wb->lam_w[idx] + wb->lam_o[idx]);
            d_val += c_w;
            r_val += c_w * gp->well_bhp[idx];
        }
        wb->diag[idx] = d_val;
        wb->rhs[idx] = r_val;
    }

    for (int j = 0; j < GRID_N; j++) {
        int row = j * GRID_N;
        for (int i = 0; i < GRID_N; i++) {
            int idx = row + i;
            if (i + 1 < GRID_N) {
                int r_idx = idx + 1;
                double dpo = p[r_idx] - p[idx];
                double dpc = wb->pc[r_idx] - wb->pc[idx];
                double lw = (dpo - dpc) >= 0.0 ? wb->lam_w[r_idx] : wb->lam_w[idx];
                double lo = dpo >= 0.0 ? wb->lam_o[r_idx] : wb->lam_o[idx];
                double tg = gp->tx_geo[idx];
                double tt = tg * (lw + lo);
                double qc = tg * lw * dpc;
                wb->tx[idx] = tt;
                wb->diag[idx] += tt;
                wb->diag[r_idx] += tt;
                wb->rhs[idx] -= qc;
                wb->rhs[r_idx] += qc;
            } else {
                wb->tx[idx] = 0.0;
            }
            if (j + 1 < GRID_N) {
                int t_idx = idx + GRID_N;
                double dpo = p[t_idx] - p[idx];
                double dpc = wb->pc[t_idx] - wb->pc[idx];
                double lw = (dpo - dpc) >= 0.0 ? wb->lam_w[t_idx] : wb->lam_w[idx];
                double lo = dpo >= 0.0 ? wb->lam_o[t_idx] : wb->lam_o[idx];
                double tg = gp->ty_geo[idx];
                double tt = tg * (lw + lo);
                double qc = tg * lw * dpc;
                wb->ty[idx] = tt;
                wb->diag[idx] += tt;
                wb->diag[t_idx] += tt;
                wb->rhs[idx] -= qc;
                wb->rhs[t_idx] += qc;
            } else {
                wb->ty[idx] = 0.0;
            }
        }
    }
}

static void solve_pressure_rb_sor(const WorkBufs *wb, double *p) {
    for (int it = 0; it < PRESSURE_ITERS; it++) {
        for (int color = 0; color < 2; color++) {
            for (int j = 0; j < GRID_N; j++) {
                int row = j * GRID_N;
                int start_i = (j + color) & 1;
                for (int i = start_i; i < GRID_N; i += 2) {
                    int idx = row + i;
                    double sum = wb->rhs[idx];
                    if (i > 0) sum += wb->tx[idx - 1] * p[idx - 1];
                    if (i + 1 < GRID_N) sum += wb->tx[idx] * p[idx + 1];
                    if (j > 0) sum += wb->ty[idx - GRID_N] * p[idx - GRID_N];
                    if (j + 1 < GRID_N) sum += wb->ty[idx] * p[idx + GRID_N];
                    double p_old = p[idx];
                    p[idx] = p_old + SOR_OMEGA * (sum / wb->diag[idx] - p_old);
                }
            }
        }
    }
}

static double pressure_residual_l2(const WorkBufs *wb, const double *p) {
    double sum_sq = 0.0;
    for (int j = 0; j < GRID_N; j++) {
        int row = j * GRID_N;
        for (int i = 0; i < GRID_N; i++) {
            int idx = row + i;
            double ax = wb->diag[idx] * p[idx];
            if (i > 0) ax -= wb->tx[idx - 1] * p[idx - 1];
            if (i + 1 < GRID_N) ax -= wb->tx[idx] * p[idx + 1];
            if (j > 0) ax -= wb->ty[idx - GRID_N] * p[idx - GRID_N];
            if (j + 1 < GRID_N) ax -= wb->ty[idx] * p[idx + GRID_N];
            double res = wb->rhs[idx] - ax;
            sum_sq += res * res;
        }
    }
    return sqrt(sum_sq / (double)CELLS);
}

typedef struct {
    double dt;
    double inj_rate;
    double prod_wat_rate;
    double prod_oil_rate;
} TransportStats;

static TransportStats transport_saturation(
    const GridProps *gp, const double *p, WorkBufs *wb, double *sw
) {
    for (int idx = 0; idx < CELLS; idx++) {
        wb->net_qw[idx] = 0.0;
        wb->out_q[idx] = 0.0;
    }

    for (int j = 0; j < GRID_N; j++) {
        int row = j * GRID_N;
        for (int i = 0; i < GRID_N; i++) {
            int idx = row + i;
            if (i + 1 < GRID_N) {
                int r_idx = idx + 1;
                double dpw = (p[idx] - wb->pc[idx]) - (p[r_idx] - wb->pc[r_idx]);
                double lw = dpw >= 0.0 ? wb->lam_w[idx] : wb->lam_w[r_idx];
                double qw = gp->tx_geo[idx] * lw * dpw;
                wb->net_qw[idx] -= qw;
                wb->net_qw[r_idx] += qw;
                if (qw > 0.0) {
                    wb->out_q[idx] += qw;
                } else {
                    wb->out_q[r_idx] += (0.0 - qw);
                }
            }
            if (j + 1 < GRID_N) {
                int t_idx = idx + GRID_N;
                double dpw = (p[idx] - wb->pc[idx]) - (p[t_idx] - wb->pc[t_idx]);
                double lw = dpw >= 0.0 ? wb->lam_w[idx] : wb->lam_w[t_idx];
                double qw = gp->ty_geo[idx] * lw * dpw;
                wb->net_qw[idx] -= qw;
                wb->net_qw[t_idx] += qw;
                if (qw > 0.0) {
                    wb->out_q[idx] += qw;
                } else {
                    wb->out_q[t_idx] += (0.0 - qw);
                }
            }
        }
    }

    double inj_rate = 0.0;
    double prod_wat_rate = 0.0;
    double prod_oil_rate = 0.0;
    double dt = DT_MAX;

    for (int idx = 0; idx < CELLS; idx++) {
        int wt = gp->well_type[idx];
        if (wt == 1) {
            double dp = gp->well_bhp[idx] - p[idx];
            if (dp > 0.0) {
                double q_in = gp->wi[idx] * LAM_W_MAX * dp;
                wb->net_qw[idx] += q_in;
                wb->out_q[idx] += q_in;
                inj_rate += q_in;
            }
        } else if (wt == -1) {
            double dp = p[idx] - gp->well_bhp[idx];
            if (dp > 0.0) {
                double qw_out = gp->wi[idx] * wb->lam_w[idx] * dp;
                double qo_out = gp->wi[idx] * wb->lam_o[idx] * dp;
                wb->net_qw[idx] -= qw_out;
                wb->out_q[idx] += (qw_out + qo_out);
                prod_wat_rate += qw_out;
                prod_oil_rate += qo_out;
            }
        }
        double denom = wb->out_q[idx] > EPS_FLUX ? wb->out_q[idx] : EPS_FLUX;
        double cell_dt = CFL_LIMIT * gp->pv[idx] / denom;
        if (cell_dt < dt) dt = cell_dt;
    }

    dt = clamp_f64(dt, DT_MIN, DT_MAX);
    for (int idx = 0; idx < CELLS; idx++) {
        double next_sw = sw[idx] + dt * wb->net_qw[idx] / gp->pv[idx];
        sw[idx] = clamp_f64(next_sw, SWC, SW_MAX);
    }

    TransportStats ts = {dt, inj_rate, prod_wat_rate, prod_oil_rate};
    return ts;
}

int main(void) {
    GridProps *gp = (GridProps *)malloc(sizeof(GridProps));
    WorkBufs *wb = (WorkBufs *)malloc(sizeof(WorkBufs));
    double *p = (double *)malloc(CELLS * sizeof(double));
    double *sw = (double *)malloc(CELLS * sizeof(double));
    if (!gp || !wb || !p || !sw) {
        free(gp);
        free(wb);
        free(p);
        free(sw);
        return 1;
    }

    init_reservoir(gp, p, sw);

    double dt_est = 0.5;
    double sim_time = 0.0;
    double cum_inj = 0.0;
    double cum_wat = 0.0;
    double cum_oil = 0.0;
    double last_wcut = 0.0;
    double max_res = 0.0;

    for (int step = 0; step < NUM_STEPS; step++) {
        eval_mobilities(sw, wb);
        assemble_pressure_sys(gp, p, sw, dt_est, wb);
        solve_pressure_rb_sor(wb, p);
        double res = pressure_residual_l2(wb, p);
        if (res > max_res) max_res = res;
        TransportStats ts = transport_saturation(gp, p, wb, sw);
        dt_est = ts.dt;
        sim_time += ts.dt;
        cum_inj += ts.dt * ts.inj_rate;
        cum_wat += ts.dt * ts.prod_wat_rate;
        cum_oil += ts.dt * ts.prod_oil_rate;
        double tot_prod = ts.prod_wat_rate + ts.prod_oil_rate;
        last_wcut = tot_prod > EPS_FLUX ? (ts.prod_wat_rate / tot_prod) : 0.0;
    }

    double sum_p = 0.0;
    double sum_sw = 0.0;
    uint64_t h = FNV64_OFFSET;
    for (int idx = 0; idx < CELLS; idx++) {
        sum_p += p[idx];
        sum_sw += sw[idx];
        h = fnv64_step(h, round_i64(p[idx] * SCALE_E6));
        h = fnv64_step(h, round_i64(sw[idx] * SCALE_E6));
    }

    printf(
        "bench=sim_black_oil_reservoir_imp n=%d steps=%d sor_iters=%d sim_time_e6=%lld\n"
        "result avg_p_e6=%lld avg_sw_e6=%lld cum_oil_e6=%lld cum_wat_e6=%lld "
        "cum_inj_e6=%lld water_cut_e6=%lld max_res_e9=%lld fnv64=%016llx\n",
        GRID_N,
        NUM_STEPS,
        PRESSURE_ITERS,
        (long long)round_i64(sim_time * SCALE_E6),
        (long long)round_i64((sum_p / (double)CELLS) * SCALE_E6),
        (long long)round_i64((sum_sw / (double)CELLS) * SCALE_E6),
        (long long)round_i64(cum_oil * SCALE_E6),
        (long long)round_i64(cum_wat * SCALE_E6),
        (long long)round_i64(cum_inj * SCALE_E6),
        (long long)round_i64(last_wcut * SCALE_E6),
        (long long)round_i64(max_res * SCALE_E9),
        (unsigned long long)h
    );

    free(gp);
    free(wb);
    free(p);
    free(sw);
    return 0;
}
