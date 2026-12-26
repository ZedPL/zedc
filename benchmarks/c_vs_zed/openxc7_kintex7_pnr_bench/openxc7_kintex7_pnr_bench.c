/* OpenXC7 Kintex-7 CLB Simulated-Annealing HPWL Placer + PathFinder
 * Negotiated-Congestion PIP Router + DAG Static Timing Analysis Benchmark
 * (C99 Reference).
 *
 * Pure deterministic computation with bit-exact parity against the Pure-Zed
 * counterpart (`openxc7_kintex7_pnr_bench.zed`).
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define GRID_W 24
#define GRID_H 24
#define N_TILES (GRID_W * GRID_H)

#define N_PI 32
#define N_LEVELS 12
#define CELLS_PER_LEVEL 32
#define N_MOVABLE (N_LEVELS * CELLS_PER_LEVEL)
#define N_PO 32
#define N_NODES (N_PI + N_MOVABLE + N_PO)
#define N_NETS (N_PI + N_MOVABLE)

#define WX_PITCH 10
#define WY_PITCH 12

#define SA_TEMPS 64
#define SA_MOVES_BASE 450

#define N_DIRS 8
#define N_PIPS (N_TILES * N_DIRS)
#define CAP_SINGLE 3
#define CAP_QUAD 2
#define PF_ITERS_BASE 8
#define HIST_STEP_Q8 96
#define HIST_MAX_Q8 16384
#define T_CLK_TARGET_PS 14000
#define INT_PIN_OVERHEAD_PS 45

#define MAX_SINKS 2048
#define MAX_CELL_NETS 2560
#define HEAP_CAP 8192

#define LCG_MASK 2147483647LL
#define INF_COST 1000000000LL

typedef struct {
    int64_t cell_delay[N_NODES];
    int64_t net_w[N_NETS];
    int64_t net_sink_off[N_NETS];
    int64_t net_sink_cnt[N_NETS];
    int64_t net_sinks[MAX_SINKS];
    int64_t total_sinks;

    int64_t cell_net_off[N_NODES];
    int64_t cell_net_cnt[N_NODES];
    int64_t cell_nets[MAX_CELL_NETS];
} Netlist;

typedef struct {
    int64_t cell_x[N_NODES];
    int64_t cell_y[N_NODES];
    int64_t grid_occ[N_TILES];
    int64_t net_hpwl[N_NETS];
    int64_t net_stamp[N_NETS];
    int64_t init_hpwl;
    int64_t final_hpwl;
    int64_t sa_moves;
    int64_t sa_accepted;
    int64_t sa_swaps;
} PlaceState;

typedef struct {
    int64_t pip_occ[N_PIPS];
    int64_t pip_hist[N_PIPS];
    int64_t net_pip_stamp[N_PIPS];
    int64_t sink_delay_ps[MAX_SINKS];

    int64_t in_tree_stamp[N_TILES];
    int64_t tree_nodes[N_TILES];
    int64_t tree_delay[N_TILES];

    int64_t dist_stamp[N_TILES];
    int64_t dist_g[N_TILES];
    int64_t parent_node[N_TILES];
    int64_t parent_pip[N_TILES];

    int64_t heap[HEAP_CAP];
    int64_t path_nodes[N_TILES];
    int64_t path_pips[N_TILES];

    int64_t init_ovf;
    int64_t final_ovf;
    int64_t final_max_occ;
    int64_t total_pips_used;
    int64_t quad_pips_used;
    int64_t routed_sinks;
    int64_t heap_pops;
} RouteState;

typedef struct {
    int64_t arrival_ps[N_NODES];
    int64_t required_ps[N_NODES];
    int64_t slack_ps[N_NODES];
    int64_t pre_cpd_ps;
    int64_t post_cpd_ps;
    int64_t wns_ps;
    int64_t tns_ps;
    int64_t failing_endpoints;
} StaState;

static inline int64_t iabs64(int64_t x) {
    return x < 0 ? -x : x;
}

static inline int64_t clamp64(int64_t v, int64_t lo, int64_t hi) {
    if (v < lo) return lo;
    if (v > hi) return hi;
    return v;
}

static inline int64_t lcg_next(int64_t s) {
    return (s * 1664525LL + 1013904223LL) & LCG_MASK;
}

/* Deterministic pure-integer Q16 approximation of 65536 * exp(-x_q12 / 4096). */
static inline int64_t exp_neg_q16(int64_t x_q12) {
    if (x_q12 <= 0) return 65536;
    if (x_q12 >= 32768) return 0;
    int64_t y_q12 = (x_q12 * 5909LL) >> 12;
    int64_t k = y_q12 >> 12;
    if (k >= 16) return 0;
    int64_t f = y_q12 & 4095LL;
    int64_t t1 = (f * 45426LL) >> 12;
    int64_t f2 = (f * f) >> 12;
    int64_t t2 = (f2 * 15743LL) >> 12;
    int64_t f3 = (f2 * f) >> 12;
    int64_t t3 = (f3 * 3085LL) >> 12;
    int64_t val = 65536LL - t1 + t2 - t3;
    if (val < 0) return 0;
    return val >> k;
}

static inline uint64_t fnv64_step(uint64_t h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h ^= (uv >> (k * 8)) & 0xffULL;
        h *= 1099511628211ULL;
    }
    return h;
}

static inline int64_t pip_base_ps(int64_t dir) {
    if (dir < 2) return 110;
    if (dir < 4) return 122;
    if (dir < 6) return 230;
    return 250;
}

static inline int64_t pip_cap(int64_t dir) {
    return dir < 4 ? CAP_SINGLE : CAP_QUAD;
}

static inline int64_t pip_target(int64_t ux, int64_t uy, int64_t dir) {
    int64_t vx = ux;
    int64_t vy = uy;
    if (dir == 0) {
        vx = ux + 1;
    } else if (dir == 1) {
        vx = ux - 1;
    } else if (dir == 2) {
        vy = uy - 1;
    } else if (dir == 3) {
        vy = uy + 1;
    } else if (dir == 4) {
        vx = ux + 4;
    } else if (dir == 5) {
        vx = ux - 4;
    } else if (dir == 6) {
        vy = uy - 4;
    } else {
        vy = uy + 4;
    }
    if (vx < 0 || vx >= GRID_W || vy < 0 || vy >= GRID_H) return -1;
    return vy * GRID_W + vx;
}

static void build_netlist(Netlist *nl, int64_t *rng_out) {
    int64_t rng = 900917LL;

    /* Primitive cell delays (Kintex-7 xc7k325t-2, picoseconds). */
    for (int64_t i = 0; i < N_PI; i++) {
        nl->cell_delay[i] = 80;
    }
    for (int64_t lvl = 0; lvl < N_LEVELS; lvl++) {
        for (int64_t s = 0; s < CELLS_PER_LEVEL; s++) {
            int64_t c = N_PI + lvl * CELLS_PER_LEVEL + s;
            int64_t kind = (c * 7 + lvl * 3) & 3;
            if (kind == 0) {
                nl->cell_delay[c] = 124; /* LUT6 */
            } else if (kind == 1) {
                nl->cell_delay[c] = 168; /* CARRY4 */
            } else if (kind == 2) {
                nl->cell_delay[c] = 142; /* MUXF7 */
            } else {
                nl->cell_delay[c] = 185; /* SRL16E */
            }
        }
    }
    for (int64_t i = 0; i < N_PO; i++) {
        nl->cell_delay[N_PI + N_MOVABLE + i] = 95;
    }

    /* Temporary per-cell fanin table (up to 4 fanins per node). */
    int64_t in_cnt[N_NODES];
    int64_t in_src[N_NODES * 4];
    for (int64_t i = 0; i < N_NODES; i++) {
        in_cnt[i] = 0;
        for (int64_t j = 0; j < 4; j++) {
            in_src[i * 4 + j] = -1;
        }
    }
    for (int64_t n = 0; n < N_NETS; n++) {
        nl->net_sink_cnt[n] = 0;
    }

    /* Connect movable CLBs in strict topological order (level 0..11). */
    for (int64_t lvl = 0; lvl < N_LEVELS; lvl++) {
        for (int64_t s = 0; s < CELLS_PER_LEVEL; s++) {
            int64_t c = N_PI + lvl * CELLS_PER_LEVEL + s;
            rng = lcg_next(rng);
            int64_t k_in = 2 + (rng % 3); /* 2, 3, or 4 fanins */
            int64_t cnt = 0;
            for (int64_t f = 0; f < k_in; f++) {
                rng = lcg_next(rng);
                int64_t src_lvl;
                if (f == 0 || lvl == 0) {
                    src_lvl = lvl; /* 0 -> PI, lvl -> previous CLB level */
                } else {
                    int64_t r100 = rng % 100;
                    rng = lcg_next(rng);
                    if (r100 < 60) {
                        src_lvl = lvl;
                    } else if (r100 < 85 && lvl >= 2) {
                        src_lvl = lvl - 1;
                    } else {
                        src_lvl = rng % (lvl + 1);
                    }
                }
                rng = lcg_next(rng);
                int64_t src_slot;
                if (f == 0) {
                    int64_t off = (rng % 5) - 2;
                    src_slot = (s + off + CELLS_PER_LEVEL) % CELLS_PER_LEVEL;
                } else if (f == 1) {
                    int64_t off = (rng % 9) - 4;
                    src_slot = (s + off + CELLS_PER_LEVEL) % CELLS_PER_LEVEL;
                } else {
                    src_slot = rng % CELLS_PER_LEVEL;
                }
                int64_t drv = src_lvl * CELLS_PER_LEVEL + src_slot;
                int dup = 0;
                for (int64_t p = 0; p < cnt; p++) {
                    if (in_src[c * 4 + p] == drv) {
                        dup = 1;
                        break;
                    }
                }
                if (!dup) {
                    in_src[c * 4 + cnt] = drv;
                    cnt++;
                    nl->net_sink_cnt[drv]++;
                }
            }
            in_cnt[c] = cnt;
        }
    }

    /* Connect Primary Outputs to final level CLBs via coprime permutation. */
    for (int64_t p = 0; p < N_PO; p++) {
        int64_t po_id = N_PI + N_MOVABLE + p;
        int64_t drv = N_PI + (N_LEVELS - 1) * CELLS_PER_LEVEL + ((p * 5 + 3) % CELLS_PER_LEVEL);
        in_src[po_id * 4] = drv;
        in_cnt[po_id] = 1;
        nl->net_sink_cnt[drv]++;
    }

    /* Build net -> sinks CSR. */
    int64_t cur_off = 0;
    int64_t net_fill[N_NETS];
    for (int64_t n = 0; n < N_NETS; n++) {
        nl->net_sink_off[n] = cur_off;
        net_fill[n] = cur_off;
        int64_t sc = nl->net_sink_cnt[n];
        nl->net_w[n] = 10 + (sc > 4 ? 4 : sc);
        cur_off += sc;
    }
    nl->total_sinks = cur_off;

    for (int64_t c = N_PI; c < N_NODES; c++) {
        int64_t ic = in_cnt[c];
        for (int64_t j = 0; j < ic; j++) {
            int64_t drv = in_src[c * 4 + j];
            int64_t pos = net_fill[drv];
            nl->net_sinks[pos] = c;
            net_fill[drv] = pos + 1;
        }
    }

    /* Build cell -> incident nets CSR (driven net + fanin nets). */
    int64_t cn_off = 0;
    for (int64_t c = 0; c < N_NODES; c++) {
        nl->cell_net_off[c] = cn_off;
        int64_t cnt = 0;
        if (c < N_NETS && nl->net_sink_cnt[c] > 0) {
            nl->cell_nets[cn_off + cnt] = c;
            cnt++;
        }
        int64_t ic = in_cnt[c];
        for (int64_t j = 0; j < ic; j++) {
            nl->cell_nets[cn_off + cnt] = in_src[c * 4 + j];
            cnt++;
        }
        nl->cell_net_cnt[c] = cnt;
        cn_off += cnt;
    }

    *rng_out = rng;
}

static inline int64_t eval_net_hpwl_virt(
    const Netlist *nl,
    const PlaceState *ps,
    int64_t net_id,
    int64_t c1, int64_t nx1, int64_t ny1,
    int64_t c2, int64_t nx2, int64_t ny2
) {
    int64_t sc = nl->net_sink_cnt[net_id];
    if (sc <= 0) return 0;
    int64_t sx = (net_id == c1) ? nx1 : ((net_id == c2) ? nx2 : ps->cell_x[net_id]);
    int64_t sy = (net_id == c1) ? ny1 : ((net_id == c2) ? ny2 : ps->cell_y[net_id]);
    int64_t mnx = sx, mxx = sx, mny = sy, mxy = sy;
    int64_t off = nl->net_sink_off[net_id];
    for (int64_t k = 0; k < sc; k++) {
        int64_t sk = nl->net_sinks[off + k];
        int64_t x = (sk == c1) ? nx1 : ((sk == c2) ? nx2 : ps->cell_x[sk]);
        int64_t y = (sk == c1) ? ny1 : ((sk == c2) ? ny2 : ps->cell_y[sk]);
        if (x < mnx) mnx = x;
        if (x > mxx) mxx = x;
        if (y < mny) mny = y;
        if (y > mxy) mxy = y;
    }
    return nl->net_w[net_id] * (WX_PITCH * (mxx - mnx) + WY_PITCH * (mxy - mny));
}

static void init_placement(const Netlist *nl, PlaceState *ps, int64_t *rng_io) {
    int64_t rng = *rng_io;
    for (int64_t t = 0; t < N_TILES; t++) {
        ps->grid_occ[t] = -1;
    }
    for (int64_t n = 0; n < N_NETS; n++) {
        ps->net_stamp[n] = 0;
    }

    /* Fixed West IOB column for PIs and East IOB column for POs. */
    for (int64_t i = 0; i < N_PI; i++) {
        ps->cell_x[i] = 0;
        ps->cell_y[i] = (i * GRID_H) / N_PI;
    }
    for (int64_t i = 0; i < N_PO; i++) {
        int64_t id = N_PI + N_MOVABLE + i;
        ps->cell_x[id] = GRID_W - 1;
        ps->cell_y[id] = (i * GRID_H) / N_PO;
    }

    /* Shuffle interior CLB sites (x in 1..GRID_W-2, y in 0..GRID_H-1). */
    int64_t n_int = (GRID_W - 2) * GRID_H;
    int64_t sites[N_TILES];
    int64_t idx = 0;
    for (int64_t y = 0; y < GRID_H; y++) {
        for (int64_t x = 1; x < GRID_W - 1; x++) {
            sites[idx++] = y * GRID_W + x;
        }
    }
    for (int64_t i = n_int - 1; i > 0; i--) {
        rng = lcg_next(rng);
        int64_t j = rng % (i + 1);
        int64_t tmp = sites[i];
        sites[i] = sites[j];
        sites[j] = tmp;
    }
    for (int64_t i = 0; i < N_MOVABLE; i++) {
        int64_t c = N_PI + i;
        int64_t tile = sites[i];
        ps->cell_x[c] = tile % GRID_W;
        ps->cell_y[c] = tile / GRID_W;
        ps->grid_occ[tile] = c;
    }

    int64_t total_hpwl = 0;
    for (int64_t n = 0; n < N_NETS; n++) {
        int64_t h = eval_net_hpwl_virt(nl, ps, n, -1, 0, 0, -1, 0, 0);
        ps->net_hpwl[n] = h;
        total_hpwl += h;
    }
    ps->init_hpwl = total_hpwl;
    ps->final_hpwl = total_hpwl;
    ps->sa_moves = 0;
    ps->sa_accepted = 0;
    ps->sa_swaps = 0;
    *rng_io = rng;
}

static void run_sa_placer(const Netlist *nl, PlaceState *ps, int64_t scale, int64_t *rng_io) {
    int64_t rng = *rng_io;
    int64_t moves_per_temp = SA_MOVES_BASE * scale;
    int64_t temp_q4 = 48000;
    int64_t rlim = 20;
    int64_t cur_hpwl = ps->init_hpwl;
    int64_t stamp = 0;
    int64_t tot_moves = 0;
    int64_t tot_acc = 0;
    int64_t tot_swaps = 0;

    int64_t aff_nets[16];
    int64_t aff_new[16];

    for (int64_t tstep = 0; tstep < SA_TEMPS; tstep++) {
        int64_t step_acc = 0;
        for (int64_t m = 0; m < moves_per_temp; m++) {
            tot_moves++;
            rng = lcg_next(rng);
            int64_t c1 = N_PI + (rng % N_MOVABLE);
            int64_t x1 = ps->cell_x[c1];
            int64_t y1 = ps->cell_y[c1];

            int64_t span = 2 * rlim + 1;
            rng = lcg_next(rng);
            int64_t dx = (rng % span) - rlim;
            rng = lcg_next(rng);
            int64_t dy = (rng % span) - rlim;

            int64_t nx = clamp64(x1 + dx, 1, GRID_W - 2);
            int64_t ny = clamp64(y1 + dy, 0, GRID_H - 1);
            if (nx == x1 && ny == y1) continue;

            int64_t dst_tile = ny * GRID_W + nx;
            int64_t c2 = ps->grid_occ[dst_tile];
            stamp++;

            int64_t n_aff = 0;
            int64_t delta = 0;

            int64_t off1 = nl->cell_net_off[c1];
            int64_t cnt1 = nl->cell_net_cnt[c1];
            for (int64_t i = 0; i < cnt1; i++) {
                int64_t nid = nl->cell_nets[off1 + i];
                if (ps->net_stamp[nid] != stamp) {
                    ps->net_stamp[nid] = stamp;
                    int64_t nh = eval_net_hpwl_virt(nl, ps, nid, c1, nx, ny, c2, x1, y1);
                    delta += nh - ps->net_hpwl[nid];
                    aff_nets[n_aff] = nid;
                    aff_new[n_aff] = nh;
                    n_aff++;
                }
            }
            if (c2 >= 0) {
                int64_t off2 = nl->cell_net_off[c2];
                int64_t cnt2 = nl->cell_net_cnt[c2];
                for (int64_t i = 0; i < cnt2; i++) {
                    int64_t nid = nl->cell_nets[off2 + i];
                    if (ps->net_stamp[nid] != stamp) {
                        ps->net_stamp[nid] = stamp;
                        int64_t nh = eval_net_hpwl_virt(nl, ps, nid, c1, nx, ny, c2, x1, y1);
                        delta += nh - ps->net_hpwl[nid];
                        aff_nets[n_aff] = nid;
                        aff_new[n_aff] = nh;
                        n_aff++;
                    }
                }
            }

            int accept = 0;
            if (delta <= 0) {
                accept = 1;
            } else {
                int64_t x_q12 = (delta * 65536LL) / temp_q4;
                int64_t prob = exp_neg_q16(x_q12);
                rng = lcg_next(rng);
                if ((rng & 65535LL) < prob) {
                    accept = 1;
                }
            }

            if (accept) {
                int64_t src_tile = y1 * GRID_W + x1;
                ps->cell_x[c1] = nx;
                ps->cell_y[c1] = ny;
                ps->grid_occ[dst_tile] = c1;
                if (c2 >= 0) {
                    ps->cell_x[c2] = x1;
                    ps->cell_y[c2] = y1;
                    ps->grid_occ[src_tile] = c2;
                    tot_swaps++;
                } else {
                    ps->grid_occ[src_tile] = -1;
                }
                for (int64_t i = 0; i < n_aff; i++) {
                    ps->net_hpwl[aff_nets[i]] = aff_new[i];
                }
                cur_hpwl += delta;
                step_acc++;
                tot_acc++;
            }
        }

        if (step_acc * 100 > 44 * moves_per_temp) {
            rlim = clamp64(rlim + 2, 2, GRID_W - 2);
        } else if (step_acc * 100 < 36 * moves_per_temp) {
            rlim = clamp64(rlim - 2, 2, GRID_W - 2);
        }
        temp_q4 = (temp_q4 * 90LL) / 100LL;
        if (temp_q4 < 16) temp_q4 = 16;
    }

    ps->final_hpwl = cur_hpwl;
    ps->sa_moves = tot_moves;
    ps->sa_accepted = tot_acc;
    ps->sa_swaps = tot_swaps;
    *rng_io = rng;
}

static inline void heap_push(int64_t *heap, int64_t *hsz, int64_t key) {
    int64_t idx = *hsz;
    if (idx >= HEAP_CAP) return;
    heap[idx] = key;
    *hsz = idx + 1;
    while (idx > 0) {
        int64_t par = (idx - 1) >> 1;
        if (heap[par] <= heap[idx]) break;
        int64_t tmp = heap[par];
        heap[par] = heap[idx];
        heap[idx] = tmp;
        idx = par;
    }
}

static inline int64_t heap_pop(int64_t *heap, int64_t *hsz) {
    int64_t top = heap[0];
    int64_t n = *hsz - 1;
    *hsz = n;
    if (n > 0) {
        heap[0] = heap[n];
        int64_t idx = 0;
        while (1) {
            int64_t l = idx * 2 + 1;
            int64_t r = l + 1;
            int64_t sm = idx;
            if (l < n && heap[l] < heap[sm]) sm = l;
            if (r < n && heap[r] < heap[sm]) sm = r;
            if (sm == idx) break;
            int64_t tmp = heap[idx];
            heap[idx] = heap[sm];
            heap[sm] = tmp;
            idx = sm;
        }
    }
    return top;
}

static void run_pathfinder_router(const Netlist *nl, const PlaceState *ps, RouteState *rs, int64_t scale) {
    for (int64_t e = 0; e < N_PIPS; e++) {
        rs->pip_hist[e] = 0;
        rs->net_pip_stamp[e] = 0;
    }
    for (int64_t t = 0; t < N_TILES; t++) {
        rs->in_tree_stamp[t] = 0;
        rs->dist_stamp[t] = 0;
    }

    int64_t pf_iters = PF_ITERS_BASE * scale;
    int64_t net_stamp = 0;
    int64_t search_stamp = 0;
    int64_t init_ovf = 0;
    int64_t final_ovf = 0;
    int64_t final_max_occ = 0;
    int64_t tot_pips_last = 0;
    int64_t quad_pips_last = 0;
    int64_t routed_last = 0;
    int64_t total_pops = 0;

    for (int64_t iter = 0; iter < pf_iters; iter++) {
        for (int64_t e = 0; e < N_PIPS; e++) {
            rs->pip_occ[e] = 0;
        }
        int64_t pres_fac_q8 = 128 + iter * 96;
        int64_t iter_pips = 0;
        int64_t iter_quad = 0;
        int64_t iter_routed = 0;

        for (int64_t n = 0; n < N_NETS; n++) {
            int64_t sc = nl->net_sink_cnt[n];
            if (sc <= 0) continue;

            net_stamp++;
            int64_t src_t = ps->cell_y[n] * GRID_W + ps->cell_x[n];
            rs->in_tree_stamp[src_t] = net_stamp;
            rs->tree_nodes[0] = src_t;
            rs->tree_delay[src_t] = 0;
            int64_t tree_len = 1;

            int64_t off = nl->net_sink_off[n];
            for (int64_t k = 0; k < sc; k++) {
                int64_t sink_idx = off + k;
                int64_t sk = nl->net_sinks[sink_idx];
                int64_t dst_x = ps->cell_x[sk];
                int64_t dst_y = ps->cell_y[sk];
                int64_t dst_t = dst_y * GRID_W + dst_x;

                if (rs->in_tree_stamp[dst_t] == net_stamp) {
                    rs->sink_delay_ps[sink_idx] = rs->tree_delay[dst_t];
                    iter_routed++;
                    continue;
                }

                /* Multi-source A* from all current Steiner tree nodes to dst_t. */
                search_stamp++;
                int64_t hsz = 0;
                for (int64_t ti = 0; ti < tree_len; ti++) {
                    int64_t u = rs->tree_nodes[ti];
                    rs->dist_stamp[u] = search_stamp;
                    rs->dist_g[u] = 0;
                    rs->parent_node[u] = -1;
                    rs->parent_pip[u] = -1;
                    int64_t ux = u % GRID_W;
                    int64_t uy = u / GRID_W;
                    int64_t h = (iabs64(ux - dst_x) + iabs64(uy - dst_y)) * 55;
                    heap_push(rs->heap, &hsz, h * 1024 + u);
                }

                int found = 0;
                while (hsz > 0) {
                    int64_t key = heap_pop(rs->heap, &hsz);
                    total_pops++;
                    int64_t u = key & 1023LL;
                    int64_t f_pop = key >> 10;
                    int64_t ux = u % GRID_W;
                    int64_t uy = u / GRID_W;
                    int64_t h_u = (iabs64(ux - dst_x) + iabs64(uy - dst_y)) * 55;
                    int64_t g_u = rs->dist_g[u];
                    if (f_pop > g_u + h_u) continue;
                    if (u == dst_t) {
                        found = 1;
                        break;
                    }

                    for (int64_t dir = 0; dir < N_DIRS; dir++) {
                        int64_t v = pip_target(ux, uy, dir);
                        if (v < 0) continue;
                        int64_t e = u * N_DIRS + dir;
                        int64_t base = pip_base_ps(dir);
                        int64_t step_c;
                        if (rs->net_pip_stamp[e] == net_stamp) {
                            step_c = base >> 2;
                        } else {
                            int64_t cap = pip_cap(dir);
                            int64_t occ = rs->pip_occ[e];
                            int64_t ovf = (occ + 1 > cap) ? (occ + 1 - cap) : 0;
                            int64_t pres_q8 = 256 + pres_fac_q8 * ovf;
                            int64_t hist_q8 = 256 + rs->pip_hist[e];
                            int64_t mult_q8 = (hist_q8 * pres_q8) >> 8;
                            step_c = (base * mult_q8) >> 8;
                            if (step_c < 1) step_c = 1;
                        }
                        int64_t ng = g_u + step_c;
                        if (rs->dist_stamp[v] != search_stamp || ng < rs->dist_g[v]) {
                            rs->dist_stamp[v] = search_stamp;
                            rs->dist_g[v] = ng;
                            rs->parent_node[v] = u;
                            rs->parent_pip[v] = e;
                            int64_t vx = v % GRID_W;
                            int64_t vy = v / GRID_W;
                            int64_t h_v = (iabs64(vx - dst_x) + iabs64(vy - dst_y)) * 55;
                            heap_push(rs->heap, &hsz, (ng + h_v) * 1024 + v);
                        }
                    }
                }

                if (found) {
                    int64_t plen = 0;
                    int64_t cur = dst_t;
                    while (rs->in_tree_stamp[cur] != net_stamp) {
                        rs->path_nodes[plen] = cur;
                        rs->path_pips[plen] = rs->parent_pip[cur];
                        plen++;
                        cur = rs->parent_node[cur];
                    }
                    int64_t cur_delay = rs->tree_delay[cur];
                    for (int64_t i = plen - 1; i >= 0; i--) {
                        int64_t node = rs->path_nodes[i];
                        int64_t e = rs->path_pips[i];
                        int64_t dir = e & 7LL;
                        cur_delay += pip_base_ps(dir);
                        rs->in_tree_stamp[node] = net_stamp;
                        rs->tree_delay[node] = cur_delay;
                        rs->tree_nodes[tree_len++] = node;
                        if (rs->net_pip_stamp[e] != net_stamp) {
                            rs->net_pip_stamp[e] = net_stamp;
                            rs->pip_occ[e]++;
                            iter_pips++;
                            if (dir >= 4) iter_quad++;
                        }
                    }
                    rs->sink_delay_ps[sink_idx] = cur_delay;
                    iter_routed++;
                }
            }
        }

        int64_t iter_ovf = 0;
        int64_t iter_max = 0;
        for (int64_t e = 0; e < N_PIPS; e++) {
            int64_t occ = rs->pip_occ[e];
            if (occ > iter_max) iter_max = occ;
            int64_t cap = pip_cap(e & 7LL);
            if (occ > cap) {
                iter_ovf += (occ - cap);
                int64_t nh = rs->pip_hist[e] + HIST_STEP_Q8;
                rs->pip_hist[e] = nh > HIST_MAX_Q8 ? HIST_MAX_Q8 : nh;
            }
        }
        if (iter == 0) init_ovf = iter_ovf;
        final_ovf = iter_ovf;
        final_max_occ = iter_max;
        tot_pips_last = iter_pips;
        quad_pips_last = iter_quad;
        routed_last = iter_routed;
    }

    rs->init_ovf = init_ovf;
    rs->final_ovf = final_ovf;
    rs->final_max_occ = final_max_occ;
    rs->total_pips_used = tot_pips_last;
    rs->quad_pips_used = quad_pips_last;
    rs->routed_sinks = routed_last;
    rs->heap_pops = total_pops;
}

static void run_dag_sta(const Netlist *nl, const PlaceState *ps, const RouteState *rs, StaState *sta) {
    /* 1. Pre-route (placed Manhattan estimate) forward STA. */
    int64_t pre_arr[N_NODES];
    for (int64_t v = 0; v < N_NODES; v++) {
        pre_arr[v] = (v < N_PI) ? nl->cell_delay[v] : 0;
    }
    for (int64_t n = 0; n < N_NETS; n++) {
        int64_t sc = nl->net_sink_cnt[n];
        int64_t off = nl->net_sink_off[n];
        int64_t sx = ps->cell_x[n];
        int64_t sy = ps->cell_y[n];
        int64_t base_arr = pre_arr[n];
        for (int64_t k = 0; k < sc; k++) {
            int64_t sk = nl->net_sinks[off + k];
            int64_t wire_est = 65 + 75 * iabs64(ps->cell_x[sk] - sx) + 85 * iabs64(ps->cell_y[sk] - sy);
            int64_t cand = base_arr + wire_est + nl->cell_delay[sk];
            if (cand > pre_arr[sk]) pre_arr[sk] = cand;
        }
    }
    int64_t pre_cpd = 0;
    for (int64_t i = 0; i < N_PO; i++) {
        int64_t v = N_PI + N_MOVABLE + i;
        if (pre_arr[v] > pre_cpd) pre_cpd = pre_arr[v];
    }
    sta->pre_cpd_ps = pre_cpd;

    /* 2. Post-route (exact routed PIP delay) forward + backward STA. */
    for (int64_t v = 0; v < N_NODES; v++) {
        sta->arrival_ps[v] = (v < N_PI) ? nl->cell_delay[v] : 0;
        sta->required_ps[v] = (v >= N_PI + N_MOVABLE) ? T_CLK_TARGET_PS : INF_COST;
    }
    for (int64_t n = 0; n < N_NETS; n++) {
        int64_t sc = nl->net_sink_cnt[n];
        int64_t off = nl->net_sink_off[n];
        int64_t base_arr = sta->arrival_ps[n];
        for (int64_t k = 0; k < sc; k++) {
            int64_t sink_idx = off + k;
            int64_t sk = nl->net_sinks[sink_idx];
            int64_t cand = base_arr + INT_PIN_OVERHEAD_PS + rs->sink_delay_ps[sink_idx] + nl->cell_delay[sk];
            if (cand > sta->arrival_ps[sk]) sta->arrival_ps[sk] = cand;
        }
    }

    int64_t post_cpd = 0;
    for (int64_t i = 0; i < N_PO; i++) {
        int64_t v = N_PI + N_MOVABLE + i;
        if (sta->arrival_ps[v] > post_cpd) post_cpd = sta->arrival_ps[v];
    }
    sta->post_cpd_ps = post_cpd;

    for (int64_t n = N_NETS - 1; n >= 0; n--) {
        int64_t sc = nl->net_sink_cnt[n];
        int64_t off = nl->net_sink_off[n];
        int64_t req_n = sta->required_ps[n];
        for (int64_t k = 0; k < sc; k++) {
            int64_t sink_idx = off + k;
            int64_t sk = nl->net_sinks[sink_idx];
            int64_t cand = sta->required_ps[sk] - nl->cell_delay[sk] - INT_PIN_OVERHEAD_PS - rs->sink_delay_ps[sink_idx];
            if (cand < req_n) req_n = cand;
        }
        sta->required_ps[n] = req_n;
    }

    for (int64_t v = 0; v < N_NODES; v++) {
        sta->slack_ps[v] = sta->required_ps[v] - sta->arrival_ps[v];
    }

    int64_t wns = INF_COST;
    int64_t tns = 0;
    int64_t fail_cnt = 0;
    for (int64_t i = 0; i < N_PO; i++) {
        int64_t sl = sta->slack_ps[N_PI + N_MOVABLE + i];
        if (sl < wns) wns = sl;
        if (sl < 0) {
            tns += sl;
            fail_cnt++;
        }
    }
    sta->wns_ps = wns;
    sta->tns_ps = tns;
    sta->failing_endpoints = fail_cnt;
}

int main(int argc, char **argv) {
    int64_t scale = 1;
    if (argc > 1) {
        char *endp = NULL;
        long v = strtol(argv[1], &endp, 10);
        if (endp != argv[1] && *endp == '\0' && v > 0 && v <= 1000) {
            scale = (int64_t)v;
        }
    }

    Netlist *nl = (Netlist *)calloc(1, sizeof(Netlist));
    PlaceState *ps = (PlaceState *)calloc(1, sizeof(PlaceState));
    RouteState *rs = (RouteState *)calloc(1, sizeof(RouteState));
    StaState *sta = (StaState *)calloc(1, sizeof(StaState));
    if (!nl || !ps || !rs || !sta) {
        free(nl);
        free(ps);
        free(rs);
        free(sta);
        return 1;
    }

    int64_t rng = 0;
    build_netlist(nl, &rng);
    init_placement(nl, ps, &rng);
    run_sa_placer(nl, ps, scale, &rng);

    /* Full recomputation check of final HPWL and placement legality. */
    int64_t recomputed_hpwl = 0;
    for (int64_t n = 0; n < N_NETS; n++) {
        recomputed_hpwl += eval_net_hpwl_virt(nl, ps, n, -1, 0, 0, -1, 0, 0);
    }
    int64_t legal_cells = 0;
    for (int64_t i = 0; i < N_MOVABLE; i++) {
        int64_t c = N_PI + i;
        int64_t x = ps->cell_x[c];
        int64_t y = ps->cell_y[c];
        if (x >= 1 && x <= GRID_W - 2 && y >= 0 && y < GRID_H && ps->grid_occ[y * GRID_W + x] == c) {
            legal_cells++;
        }
    }

    run_pathfinder_router(nl, ps, rs, scale);
    run_dag_sta(nl, ps, rs, sta);

    uint64_t h = 14695981039346656037ULL;
    h = fnv64_step(h, ps->init_hpwl);
    h = fnv64_step(h, ps->final_hpwl);
    h = fnv64_step(h, ps->sa_accepted);
    h = fnv64_step(h, ps->sa_swaps);
    h = fnv64_step(h, rs->init_ovf);
    h = fnv64_step(h, rs->final_ovf);
    h = fnv64_step(h, rs->final_max_occ);
    h = fnv64_step(h, rs->total_pips_used);
    h = fnv64_step(h, rs->quad_pips_used);
    h = fnv64_step(h, rs->heap_pops);
    h = fnv64_step(h, sta->pre_cpd_ps);
    h = fnv64_step(h, sta->post_cpd_ps);
    h = fnv64_step(h, sta->wns_ps);
    h = fnv64_step(h, sta->tns_ps);
    h = fnv64_step(h, sta->failing_endpoints);
    for (int64_t v = 0; v < N_NODES; v++) {
        h = fnv64_step(h, ps->cell_x[v]);
        h = fnv64_step(h, ps->cell_y[v]);
        h = fnv64_step(h, sta->arrival_ps[v]);
        h = fnv64_step(h, sta->slack_ps[v]);
    }
    for (int64_t e = 0; e < N_PIPS; e++) {
        h = fnv64_step(h, rs->pip_occ[e]);
    }
    for (int64_t s = 0; s < nl->total_sinks; s++) {
        h = fnv64_step(h, rs->sink_delay_ps[s]);
    }

    int ok = (legal_cells == N_MOVABLE)
        && (recomputed_hpwl == ps->final_hpwl)
        && (ps->final_hpwl < ps->init_hpwl)
        && (rs->routed_sinks == nl->total_sinks)
        && (rs->final_ovf <= rs->init_ovf)
        && (sta->post_cpd_ps > 0);

    printf("openxc7_kintex7_pnr_bench scale=%lld grid=%dx%d cells=%d nets=%d sinks=%lld\n",
           (long long)scale, GRID_W, GRID_H, N_MOVABLE, N_NETS, (long long)nl->total_sinks);
    printf("placer hpwl_init=%lld hpwl_final=%lld moves=%lld accepted=%lld swaps=%lld\n",
           (long long)ps->init_hpwl, (long long)ps->final_hpwl, (long long)ps->sa_moves,
           (long long)ps->sa_accepted, (long long)ps->sa_swaps);
    printf("router iters=%lld ovf_init=%lld ovf_final=%lld max_occ=%lld pips=%lld quad_pips=%lld routed=%lld pops=%lld\n",
           (long long)(PF_ITERS_BASE * scale), (long long)rs->init_ovf, (long long)rs->final_ovf,
           (long long)rs->final_max_occ, (long long)rs->total_pips_used, (long long)rs->quad_pips_used,
           (long long)rs->routed_sinks, (long long)rs->heap_pops);
    printf("sta pre_cpd_ps=%lld post_cpd_ps=%lld wns_ps=%lld tns_ps=%lld failing=%lld ok=%d checksum=%016llx\n",
           (long long)sta->pre_cpd_ps, (long long)sta->post_cpd_ps, (long long)sta->wns_ps,
           (long long)sta->tns_ps, (long long)sta->failing_endpoints, ok, (unsigned long long)h);

    free(nl);
    free(ps);
    free(rs);
    free(sta);
    return ok ? 0 : 1;
}
