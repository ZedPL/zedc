/*
 * OpenXC7 / Kintex-7 FPGA LUT6/CLB Packing, Timing-Driven Critical-Path STA,
 * and Manhattan Routing-Congestion Solver over an AIG Netlist (C99).
 *
 * Implements:
 *   1. Deterministic structured AIG generator (reconvergent 4-gate mux/XOR/carry
 *      motifs + sliding-window fanin cones) in topological order.
 *   2. Demand-driven K=6 cone formation mapping active AIG nodes to 6-input LUT6
 *      primitives with topological depth tracking.
 *   3. Xilinx Kintex-7 fracturable LUT5+LUT5 (O5/O6) dual-output pairing,
 *      4-BEL SLICEL packing (<= 4 LUT6 sites, <= 20 unique inputs per slice),
 *      and CLB grid placement with greedy pairwise HPWL swap refinement.
 *   4. Kintex-7 (xc7k325t-2) picosecond Static Timing Analysis (forward arrival,
 *      backward required/slack, critical-path delay, and Q8 criticality).
 *   5. Timing-driven PathFinder negotiated-congestion Manhattan router over 2D
 *      horizontal/vertical CLB routing channels with history-cost updates and
 *      64-bit FNV-1a verification checksum.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    N_PI = 64,
    ANDS_PER_SCALE = 1536,
    POS_PER_SCALE = 128,
    K_LUT = 6,
    FRAC_MAX_IN = 5,
    SLICE_MAX_BELS = 4,
    SLICE_MAX_IN = 20,
    SLICES_PER_CLB = 2,
    PAIR_WIN = 48,
    PACK_WIN = 64,
    SWAP_PASSES = 2,
    CHAN_CAP = 64,
    ROUTE_ITERS = 6,
    T_LUT6_PS = 124,
    T_LUT5_FRAC_PS = 148,
    T_INTRA_SLICE_PS = 95,
    T_INTRA_CLB_PS = 165,
    T_HOP_X_PS = 118,
    T_HOP_Y_PS = 132,
    T_CLK_TARGET_PS = 5000,
    HIST_STEP_Q8 = 96,
    PRES_BASE_Q8 = 64,
    PRES_STEP_Q8 = 48,
    LCG_MASK = 2147483647
};

static const uint64_t FNV_OFFSET = UINT64_C(14695981039346656037);
static const uint64_t FNV_PRIME = UINT64_C(1099511628211);

static inline int64_t lcg_next(int64_t s) {
    return (s * INT64_C(1103515245) + INT64_C(12345)) & (int64_t)LCG_MASK;
}

static inline int64_t iabs64(int64_t x) {
    return x < 0 ? -x : x;
}

static inline int64_t imax64(int64_t a, int64_t b) {
    return a > b ? a : b;
}

static inline int64_t imin64(int64_t a, int64_t b) {
    return a < b ? a : b;
}

static inline uint64_t fnv64_i64(uint64_t h, int64_t v) {
    uint64_t x = (uint64_t)v;
    for (int i = 0; i < 8; i++) {
        h ^= (x & UINT64_C(0xff));
        h *= FNV_PRIME;
        x >>= 8;
    }
    return h;
}

static int64_t parse_scale_arg(const char *s, int64_t def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (size_t i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9') return def_val;
        int64_t nxt = acc * 10 + (int64_t)(s[i] - '0');
        if (nxt > 1000000) return def_val;
        acc = nxt;
    }
    return acc >= 1 ? acc : def_val;
}

static int64_t parse_scale_args(int argc, char **argv) {
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            return parse_scale_arg(argv[i + 1], 1);
        }
    }
    if (argc > 1) return parse_scale_arg(argv[1], 1);
    return 1;
}

typedef struct {
    int64_t n_nodes;
    int64_t n_pi;
    int64_t n_and;
    int64_t n_po;
    int64_t *fanin0;
    int64_t *fanin1;
    int64_t *po_lits;
    int64_t *fanout;
    int64_t *aig_depth;
} Aig;

static void build_aig(int64_t scale, Aig *aig) {
    int64_t n_and = (int64_t)ANDS_PER_SCALE * scale;
    int64_t n_po = (int64_t)POS_PER_SCALE * scale;
    int64_t n_nodes = 1 + N_PI + n_and;
    int64_t first_and = 1 + N_PI;

    aig->n_nodes = n_nodes;
    aig->n_pi = N_PI;
    aig->n_and = n_and;
    aig->n_po = n_po;
    aig->fanin0 = (int64_t *)calloc((size_t)n_nodes, sizeof(int64_t));
    aig->fanin1 = (int64_t *)calloc((size_t)n_nodes, sizeof(int64_t));
    aig->po_lits = (int64_t *)calloc((size_t)n_po, sizeof(int64_t));
    aig->fanout = (int64_t *)calloc((size_t)n_nodes, sizeof(int64_t));
    aig->aig_depth = (int64_t *)calloc((size_t)n_nodes, sizeof(int64_t));

    int64_t s = lcg_next((INT64_C(246813579) + scale * INT64_C(2654435761)) & LCG_MASK);
    for (int64_t idx = 0; idx < n_and; idx++) {
        int64_t u = first_and + idx;
        int64_t mode = idx & 3;
        int64_t lo_node = (u - 1 > 40) ? (u - 40) : 1;
        int64_t span = u - lo_node;
        int64_t lit0 = 0;
        int64_t lit1 = 0;

        if (mode == 0 || idx < 2) {
            s = lcg_next(s);
            int64_t n0 = lo_node + (s % span);
            s = lcg_next(s);
            int64_t c0 = s & 1;
            s = lcg_next(s);
            int64_t n1 = lo_node + (s % span);
            if (n1 == n0) n1 = (n0 > 1) ? (n0 - 1) : ((n0 + 1 < u) ? (n0 + 1) : 1);
            s = lcg_next(s);
            int64_t c1 = s & 1;
            lit0 = (n0 << 1) | c0;
            lit1 = (n1 << 1) | c1;
        } else if (mode == 1) {
            int64_t prev = u - 1;
            int64_t p0 = aig->fanin0[prev] >> 1;
            int64_t p1 = aig->fanin1[prev] >> 1;
            s = lcg_next(s);
            int64_t n1 = ((s & 3) != 0) ? p1 : (lo_node + (s % span));
            if (n1 == p0) n1 = (p0 > 1) ? (p0 - 1) : 1;
            s = lcg_next(s);
            lit0 = (p0 << 1) | (s & 1);
            lit1 = (n1 << 1) | ((s >> 1) & 1);
        } else if (mode == 2) {
            int64_t prev1 = u - 1;
            int64_t prev2 = u - 2;
            s = lcg_next(s);
            int64_t n0 = ((s & 1) == 0) ? prev2 : (aig->fanin0[prev2] >> 1);
            int64_t n1 = prev1;
            if (n0 == n1) n0 = (n1 > 1) ? (n1 - 1) : 1;
            s = lcg_next(s);
            lit0 = (n0 << 1) | (s & 1);
            lit1 = (n1 << 1) | ((s >> 1) & 1);
        } else {
            int64_t prev1 = u - 1;
            int64_t prev2 = u - 2;
            s = lcg_next(s);
            int64_t n0 = ((s & 3) != 0) ? prev1 : prev2;
            s = lcg_next(s);
            int64_t n1 = ((s & 1) == 0) ? prev2 : (lo_node + (s % span));
            if (n1 == n0) n1 = (n0 > 1) ? (n0 - 1) : 1;
            s = lcg_next(s);
            lit0 = (n0 << 1) | (s & 1);
            lit1 = (n1 << 1) | ((s >> 1) & 1);
        }

        aig->fanin0[u] = lit0;
        aig->fanin1[u] = lit1;
        int64_t d0 = aig->aig_depth[lit0 >> 1];
        int64_t d1 = aig->aig_depth[lit1 >> 1];
        aig->aig_depth[u] = imax64(d0, d1) + 1;
        aig->fanout[lit0 >> 1] += 1;
        aig->fanout[lit1 >> 1] += 1;
    }

    int64_t tail_start = first_and + (n_and * 3) / 4;
    int64_t tail_span = n_nodes - tail_start;
    for (int64_t k = 0; k < n_po; k++) {
        s = lcg_next(s);
        int64_t node = tail_start + (s % tail_span);
        s = lcg_next(s);
        int64_t inv = s & 1;
        aig->po_lits[k] = (node << 1) | inv;
        aig->fanout[node] += 1;
    }
}

typedef struct {
    int64_t n_luts;
    int64_t max_lut_depth;
    int64_t *node_to_lut;   /* size n_nodes: -1 if not a mapped LUT */
    int64_t *lut_node;      /* size n_luts: original AIG node ID */
    int64_t *lut_size;      /* size n_luts: 1..6 */
    int64_t *lut_in;        /* size n_luts * 6: input node IDs (PI or mapped LUT node) */
    int64_t *lut_depth;     /* size n_luts: topological LUT depth */
    int64_t *lut_fanout;    /* size n_luts: fanout in mapped LUT netlist */
} LutNet;

static int64_t insert_unique_sorted(int64_t *arr, int64_t sz, int64_t val) {
    for (int64_t i = 0; i < sz; i++) {
        if (arr[i] == val) return sz;
    }
    int64_t pos = sz;
    while (pos > 0 && arr[pos - 1] > val) {
        arr[pos] = arr[pos - 1];
        pos--;
    }
    arr[pos] = val;
    return sz + 1;
}

static int64_t count_union_if_expand(const int64_t *leaves, int64_t sz, int64_t rem_idx,
                                     int64_t c0, int64_t c1) {
    int64_t tmp[8];
    int64_t tsz = 0;
    for (int64_t i = 0; i < sz; i++) {
        if (i != rem_idx) {
            tmp[tsz++] = leaves[i];
        }
    }
    if (c0 > 0) tsz = insert_unique_sorted(tmp, tsz, c0);
    if (c1 > 0) tsz = insert_unique_sorted(tmp, tsz, c1);
    return tsz;
}

static int64_t expand_cone_lut6(const Aig *aig, int64_t root, int64_t *out_leaves) {
    int64_t leaves[8];
    int64_t sz = 0;
    int64_t first_and = 1 + aig->n_pi;
    int64_t f0 = aig->fanin0[root] >> 1;
    int64_t f1 = aig->fanin1[root] >> 1;
    if (f0 > 0) sz = insert_unique_sorted(leaves, sz, f0);
    if (f1 > 0) sz = insert_unique_sorted(leaves, sz, f1);

    for (int64_t step = 0; step < 12; step++) {
        int64_t best_idx = -1;
        int64_t best_score = -1000000;
        for (int64_t i = 0; i < sz; i++) {
            int64_t cand = leaves[i];
            if (cand < first_and) continue;
            int64_t c0 = aig->fanin0[cand] >> 1;
            int64_t c1 = aig->fanin1[cand] >> 1;
            int64_t nsz = count_union_if_expand(leaves, sz, i, c0, c1);
            if (nsz > K_LUT) continue;
            /* Prefer deepest leaves, low fanout (reconvergent absorption), smaller growth */
            int64_t delta = nsz - sz;
            int64_t fo_pen = imin64(aig->fanout[cand], 8) * 16;
            int64_t score = aig->aig_depth[cand] * 32 - delta * 24 - fo_pen;
            if (score > best_score) {
                best_score = score;
                best_idx = i;
            }
        }
        if (best_idx < 0) break;
        int64_t cand = leaves[best_idx];
        int64_t c0 = aig->fanin0[cand] >> 1;
        int64_t c1 = aig->fanin1[cand] >> 1;
        int64_t next_leaves[8];
        int64_t nsz = 0;
        for (int64_t i = 0; i < sz; i++) {
            if (i != best_idx) next_leaves[nsz++] = leaves[i];
        }
        if (c0 > 0) nsz = insert_unique_sorted(next_leaves, nsz, c0);
        if (c1 > 0) nsz = insert_unique_sorted(next_leaves, nsz, c1);
        sz = nsz;
        for (int64_t i = 0; i < sz; i++) leaves[i] = next_leaves[i];
    }

    for (int64_t i = 0; i < K_LUT; i++) {
        out_leaves[i] = (i < sz) ? leaves[i] : 0;
    }
    return sz;
}

static void map_aig_to_lut6(const Aig *aig, LutNet *net) {
    int64_t n_nodes = aig->n_nodes;
    int64_t first_and = 1 + aig->n_pi;
    int64_t *needed = (int64_t *)calloc((size_t)n_nodes, sizeof(int64_t));
    int64_t *cone_sz = (int64_t *)calloc((size_t)n_nodes, sizeof(int64_t));
    int64_t *cone_in = (int64_t *)calloc((size_t)(n_nodes * K_LUT), sizeof(int64_t));

    for (int64_t k = 0; k < aig->n_po; k++) {
        int64_t node = aig->po_lits[k] >> 1;
        if (node >= first_and) needed[node] = 1;
    }

    for (int64_t u = n_nodes - 1; u >= first_and; u--) {
        if (needed[u] == 0) continue;
        int64_t leaves[K_LUT];
        int64_t sz = expand_cone_lut6(aig, u, leaves);
        cone_sz[u] = sz;
        for (int64_t i = 0; i < K_LUT; i++) {
            cone_in[u * K_LUT + i] = leaves[i];
            if (i < sz && leaves[i] >= first_and) {
                needed[leaves[i]] = 1;
            }
        }
    }

    int64_t n_luts = 0;
    for (int64_t u = first_and; u < n_nodes; u++) {
        if (needed[u] != 0) n_luts++;
    }

    net->n_luts = n_luts;
    net->node_to_lut = (int64_t *)malloc((size_t)n_nodes * sizeof(int64_t));
    for (int64_t i = 0; i < n_nodes; i++) net->node_to_lut[i] = -1;
    net->lut_node = (int64_t *)calloc((size_t)n_luts, sizeof(int64_t));
    net->lut_size = (int64_t *)calloc((size_t)n_luts, sizeof(int64_t));
    net->lut_in = (int64_t *)calloc((size_t)(n_luts * K_LUT), sizeof(int64_t));
    net->lut_depth = (int64_t *)calloc((size_t)n_luts, sizeof(int64_t));
    net->lut_fanout = (int64_t *)calloc((size_t)n_luts, sizeof(int64_t));

    int64_t lid = 0;
    int64_t max_dep = 0;
    for (int64_t u = first_and; u < n_nodes; u++) {
        if (needed[u] == 0) continue;
        net->node_to_lut[u] = lid;
        net->lut_node[lid] = u;
        int64_t sz = cone_sz[u];
        net->lut_size[lid] = sz;
        int64_t d = 0;
        for (int64_t i = 0; i < K_LUT; i++) {
            int64_t lf = cone_in[u * K_LUT + i];
            net->lut_in[lid * K_LUT + i] = lf;
            if (i < sz && lf >= first_and) {
                int64_t pl = net->node_to_lut[lf];
                if (pl >= 0) {
                    net->lut_fanout[pl] += 1;
                    d = imax64(d, net->lut_depth[pl]);
                }
            }
        }
        net->lut_depth[lid] = d + 1;
        max_dep = imax64(max_dep, d + 1);
        lid++;
    }

    for (int64_t k = 0; k < aig->n_po; k++) {
        int64_t node = aig->po_lits[k] >> 1;
        int64_t pl = net->node_to_lut[node];
        if (pl >= 0) net->lut_fanout[pl] += 1;
    }
    net->max_lut_depth = max_dep;

    free(needed);
    free(cone_sz);
    free(cone_in);
}

typedef struct {
    int64_t n_sites;
    int64_t n_frac_pairs;
    int64_t n_slices;
    int64_t n_clbs;
    int64_t grid_w;
    int64_t init_hpwl;
    int64_t final_hpwl;
    int64_t *lut_is_frac;   /* size n_luts */
    int64_t *lut_slice;     /* size n_luts */
    int64_t *slice_x;       /* size n_slices */
    int64_t *slice_y;       /* size n_slices */
    int64_t *slice_bel_cnt; /* size n_slices */
    int64_t *slice_in_cnt;  /* size n_slices */
} PackPlace;

static int64_t sorted_union_count(const int64_t *a, int64_t na, const int64_t *b, int64_t nb) {
    int64_t i = 0, j = 0, cnt = 0;
    while (i < na && j < nb) {
        if (a[i] < b[j]) {
            i++;
            cnt++;
        } else if (b[j] < a[i]) {
            j++;
            cnt++;
        } else {
            i++;
            j++;
            cnt++;
        }
    }
    cnt += (na - i) + (nb - j);
    return cnt;
}

static int64_t compute_hpwl(const Aig *aig, const LutNet *net, const int64_t *lut_slice,
                            const int64_t *sx, const int64_t *sy) {
    int64_t n_luts = net->n_luts;
    int64_t first_and = 1 + aig->n_pi;
    int64_t *min_x = (int64_t *)malloc((size_t)n_luts * sizeof(int64_t));
    int64_t *max_x = (int64_t *)malloc((size_t)n_luts * sizeof(int64_t));
    int64_t *min_y = (int64_t *)malloc((size_t)n_luts * sizeof(int64_t));
    int64_t *max_y = (int64_t *)malloc((size_t)n_luts * sizeof(int64_t));

    for (int64_t l = 0; l < n_luts; l++) {
        int64_t sl = lut_slice[l];
        min_x[l] = sx[sl];
        max_x[l] = sx[sl];
        min_y[l] = sy[sl];
        max_y[l] = sy[sl];
    }

    for (int64_t l = 0; l < n_luts; l++) {
        int64_t sl = lut_slice[l];
        int64_t x = sx[sl];
        int64_t y = sy[sl];
        int64_t sz = net->lut_size[l];
        for (int64_t i = 0; i < sz; i++) {
            int64_t lf = net->lut_in[l * K_LUT + i];
            if (lf >= first_and) {
                int64_t drv = net->node_to_lut[lf];
                if (drv >= 0) {
                    if (x < min_x[drv]) min_x[drv] = x;
                    if (x > max_x[drv]) max_x[drv] = x;
                    if (y < min_y[drv]) min_y[drv] = y;
                    if (y > max_y[drv]) max_y[drv] = y;
                }
            }
        }
    }

    int64_t total = 0;
    for (int64_t l = 0; l < n_luts; l++) {
        total += (max_x[l] - min_x[l]) + (max_y[l] - min_y[l]);
    }
    free(min_x);
    free(max_x);
    free(min_y);
    free(max_y);
    return total;
}

static void pack_and_place_kintex7(const Aig *aig, const LutNet *net, PackPlace *pp) {
    int64_t n_luts = net->n_luts;
    int64_t *paired = (int64_t *)calloc((size_t)n_luts, sizeof(int64_t));
    int64_t *site_l0 = (int64_t *)calloc((size_t)n_luts, sizeof(int64_t));
    int64_t *site_l1 = (int64_t *)malloc((size_t)n_luts * sizeof(int64_t));
    int64_t *site_in = (int64_t *)calloc((size_t)(n_luts * K_LUT), sizeof(int64_t));
    int64_t *site_sz = (int64_t *)calloc((size_t)n_luts, sizeof(int64_t));
    pp->lut_is_frac = (int64_t *)calloc((size_t)n_luts, sizeof(int64_t));

    int64_t n_sites = 0;
    int64_t n_frac = 0;

    /* Step 3a: Fracturable LUT5+LUT5 (O5/O6) pairing on same LUT depth */
    for (int64_t i = 0; i < n_luts; i++) {
        if (paired[i] != 0) continue;
        paired[i] = 1;
        int64_t partner = -1;
        int64_t best_shared = -1;

        if (net->lut_size[i] <= FRAC_MAX_IN) {
            int64_t lim = imin64(n_luts, i + 1 + PAIR_WIN);
            for (int64_t j = i + 1; j < lim; j++) {
                if (paired[j] != 0) continue;
                if (net->lut_size[j] > FRAC_MAX_IN) continue;
                if (net->lut_depth[j] != net->lut_depth[i]) continue;
                int64_t ucnt = sorted_union_count(&net->lut_in[i * K_LUT], net->lut_size[i],
                                                  &net->lut_in[j * K_LUT], net->lut_size[j]);
                if (ucnt <= FRAC_MAX_IN) {
                    int64_t shared = net->lut_size[i] + net->lut_size[j] - ucnt;
                    if (shared > best_shared) {
                        best_shared = shared;
                        partner = j;
                    }
                }
            }
        }

        site_l0[n_sites] = i;
        site_l1[n_sites] = partner;
        int64_t tmp[8];
        int64_t tsz = 0;
        for (int64_t k = 0; k < net->lut_size[i]; k++) {
            tsz = insert_unique_sorted(tmp, tsz, net->lut_in[i * K_LUT + k]);
        }
        if (partner >= 0) {
            paired[partner] = 1;
            pp->lut_is_frac[i] = 1;
            pp->lut_is_frac[partner] = 1;
            n_frac++;
            for (int64_t k = 0; k < net->lut_size[partner]; k++) {
                tsz = insert_unique_sorted(tmp, tsz, net->lut_in[partner * K_LUT + k]);
            }
        }
        site_sz[n_sites] = tsz;
        for (int64_t k = 0; k < K_LUT; k++) {
            site_in[n_sites * K_LUT + k] = (k < tsz) ? tmp[k] : 0;
        }
        n_sites++;
    }

    /* Step 3b: Pack LUT6 sites into Kintex-7 4-BEL SLICELs (<= 4 sites, <= 20 unique inputs) */
    int64_t *site_used = (int64_t *)calloc((size_t)n_sites, sizeof(int64_t));
    pp->lut_slice = (int64_t *)calloc((size_t)n_luts, sizeof(int64_t));
    pp->slice_bel_cnt = (int64_t *)calloc((size_t)n_sites, sizeof(int64_t));
    pp->slice_in_cnt = (int64_t *)calloc((size_t)n_sites, sizeof(int64_t));

    int64_t n_slices = 0;
    for (int64_t seed = 0; seed < n_sites; seed++) {
        if (site_used[seed] != 0) continue;
        site_used[seed] = 1;
        int64_t sl_in[32];
        int64_t sl_in_sz = 0;
        int64_t sl_nodes[8];
        int64_t sl_nd_sz = 0;

        int64_t l0 = site_l0[seed];
        int64_t l1 = site_l1[seed];
        pp->lut_slice[l0] = n_slices;
        sl_nodes[sl_nd_sz++] = net->lut_node[l0];
        if (l1 >= 0) {
            pp->lut_slice[l1] = n_slices;
            sl_nodes[sl_nd_sz++] = net->lut_node[l1];
        }
        for (int64_t k = 0; k < site_sz[seed]; k++) {
            sl_in_sz = insert_unique_sorted(sl_in, sl_in_sz, site_in[seed * K_LUT + k]);
        }

        int64_t bels = 1;
        while (bels < SLICE_MAX_BELS) {
            int64_t best_c = -1;
            int64_t best_attr = -1;
            int64_t lim = imin64(n_sites, seed + 1 + PACK_WIN);
            for (int64_t c = seed + 1; c < lim; c++) {
                if (site_used[c] != 0) continue;
                int64_t csz = site_sz[c];
                int64_t ucnt = sorted_union_count(sl_in, sl_in_sz, &site_in[c * K_LUT], csz);
                if (ucnt > SLICE_MAX_IN) continue;
                int64_t shared = sl_in_sz + csz - ucnt;
                int64_t direct = 0;
                for (int64_t k = 0; k < csz; k++) {
                    int64_t inp = site_in[c * K_LUT + k];
                    for (int64_t m = 0; m < sl_nd_sz; m++) {
                        if (inp == sl_nodes[m]) direct += 3;
                    }
                }
                int64_t attr = shared * 4 + direct * 6;
                if (attr > best_attr) {
                    best_attr = attr;
                    best_c = c;
                }
            }
            if (best_c < 0) break;
            site_used[best_c] = 1;
            int64_t cl0 = site_l0[best_c];
            int64_t cl1 = site_l1[best_c];
            pp->lut_slice[cl0] = n_slices;
            sl_nodes[sl_nd_sz++] = net->lut_node[cl0];
            if (cl1 >= 0) {
                pp->lut_slice[cl1] = n_slices;
                sl_nodes[sl_nd_sz++] = net->lut_node[cl1];
            }
            for (int64_t k = 0; k < site_sz[best_c]; k++) {
                sl_in_sz = insert_unique_sorted(sl_in, sl_in_sz, site_in[best_c * K_LUT + k]);
            }
            bels++;
        }
        pp->slice_bel_cnt[n_slices] = bels;
        pp->slice_in_cnt[n_slices] = sl_in_sz;
        n_slices++;
    }

    int64_t n_clbs = (n_slices + SLICES_PER_CLB - 1) / SLICES_PER_CLB;
    int64_t grid_w = 4;
    while (grid_w * grid_w < n_clbs) grid_w++;

    pp->n_sites = n_sites;
    pp->n_frac_pairs = n_frac;
    pp->n_slices = n_slices;
    pp->n_clbs = n_clbs;
    pp->grid_w = grid_w;
    pp->slice_x = (int64_t *)calloc((size_t)n_slices, sizeof(int64_t));
    pp->slice_y = (int64_t *)calloc((size_t)n_slices, sizeof(int64_t));

    /* Initial snake-order CLB placement (2 slices per CLB tile) */
    for (int64_t s = 0; s < n_slices; s++) {
        int64_t clb = s / SLICES_PER_CLB;
        int64_t gy = clb / grid_w;
        int64_t rem = clb % grid_w;
        int64_t gx = ((gy & 1) == 0) ? rem : (grid_w - 1 - rem);
        pp->slice_x[s] = gx;
        pp->slice_y[s] = gy;
    }

    int64_t cur_hpwl = compute_hpwl(aig, net, pp->lut_slice, pp->slice_x, pp->slice_y);
    pp->init_hpwl = cur_hpwl;

    /* Deterministic pairwise slice swap refinement minimizing total HPWL */
    int64_t stride_tbl[4] = {1, 3, 7, 13};
    for (int64_t pass = 0; pass < SWAP_PASSES; pass++) {
        for (int64_t k = 0; k < 4; k++) {
            int64_t stp = stride_tbl[k];
            for (int64_t a = 0; a + stp < n_slices; a += 2) {
                int64_t b = a + stp;
                int64_t ax = pp->slice_x[a], ay = pp->slice_y[a];
                int64_t bx = pp->slice_x[b], by = pp->slice_y[b];
                if (ax == bx && ay == by) continue;
                pp->slice_x[a] = bx;
                pp->slice_y[a] = by;
                pp->slice_x[b] = ax;
                pp->slice_y[b] = ay;
                int64_t trial = compute_hpwl(aig, net, pp->lut_slice, pp->slice_x, pp->slice_y);
                if (trial < cur_hpwl) {
                    cur_hpwl = trial;
                } else {
                    pp->slice_x[a] = ax;
                    pp->slice_y[a] = ay;
                    pp->slice_x[b] = bx;
                    pp->slice_y[b] = by;
                }
            }
        }
    }
    pp->final_hpwl = cur_hpwl;

    free(paired);
    free(site_l0);
    free(site_l1);
    free(site_in);
    free(site_sz);
    free(site_used);
}

typedef struct {
    int64_t cpd_ps;
    int64_t wns_ps;
    int64_t tns_ps;
    int64_t *arrival_ps;
    int64_t *required_ps;
    int64_t *slack_ps;
    int64_t *crit_q8;
} StaRes;

static int64_t wire_delay_ps(const PackPlace *pp, int64_t src_sl, int64_t dst_sl) {
    if (src_sl == dst_sl) return T_INTRA_SLICE_PS;
    int64_t dx = iabs64(pp->slice_x[dst_sl] - pp->slice_x[src_sl]);
    int64_t dy = iabs64(pp->slice_y[dst_sl] - pp->slice_y[src_sl]);
    if (dx == 0 && dy == 0) return T_INTRA_CLB_PS;
    return T_INTRA_CLB_PS + dx * T_HOP_X_PS + dy * T_HOP_Y_PS;
}

static void run_kintex7_sta(const Aig *aig, const LutNet *net, const PackPlace *pp, StaRes *sta) {
    int64_t n_luts = net->n_luts;
    int64_t first_and = 1 + aig->n_pi;
    sta->arrival_ps = (int64_t *)calloc((size_t)n_luts, sizeof(int64_t));
    sta->required_ps = (int64_t *)malloc((size_t)n_luts * sizeof(int64_t));
    sta->slack_ps = (int64_t *)calloc((size_t)n_luts, sizeof(int64_t));
    sta->crit_q8 = (int64_t *)calloc((size_t)n_luts, sizeof(int64_t));

    /* Forward arrival time propagation */
    for (int64_t l = 0; l < n_luts; l++) {
        int64_t cell_d = (pp->lut_is_frac[l] != 0) ? T_LUT5_FRAC_PS : T_LUT6_PS;
        int64_t dst_sl = pp->lut_slice[l];
        int64_t max_in = 0;
        int64_t sz = net->lut_size[l];
        for (int64_t i = 0; i < sz; i++) {
            int64_t lf = net->lut_in[l * K_LUT + i];
            if (lf >= first_and) {
                int64_t drv = net->node_to_lut[lf];
                if (drv >= 0) {
                    int64_t w = wire_delay_ps(pp, pp->lut_slice[drv], dst_sl);
                    max_in = imax64(max_in, sta->arrival_ps[drv] + w);
                }
            }
        }
        sta->arrival_ps[l] = max_in + cell_d;
    }

    int64_t cpd = 0;
    for (int64_t k = 0; k < aig->n_po; k++) {
        int64_t node = aig->po_lits[k] >> 1;
        int64_t pl = net->node_to_lut[node];
        if (pl >= 0) cpd = imax64(cpd, sta->arrival_ps[pl]);
    }
    sta->cpd_ps = cpd;

    int64_t anchor = imax64(cpd, T_CLK_TARGET_PS);
    for (int64_t l = 0; l < n_luts; l++) sta->required_ps[l] = anchor;
    for (int64_t k = 0; k < aig->n_po; k++) {
        int64_t node = aig->po_lits[k] >> 1;
        int64_t pl = net->node_to_lut[node];
        if (pl >= 0) sta->required_ps[pl] = T_CLK_TARGET_PS;
    }

    /* Backward required time propagation */
    for (int64_t l = n_luts - 1; l >= 0; l--) {
        int64_t cell_d = (pp->lut_is_frac[l] != 0) ? T_LUT5_FRAC_PS : T_LUT6_PS;
        int64_t dst_sl = pp->lut_slice[l];
        int64_t req_in = sta->required_ps[l] - cell_d;
        int64_t sz = net->lut_size[l];
        for (int64_t i = 0; i < sz; i++) {
            int64_t lf = net->lut_in[l * K_LUT + i];
            if (lf >= first_and) {
                int64_t drv = net->node_to_lut[lf];
                if (drv >= 0) {
                    int64_t w = wire_delay_ps(pp, pp->lut_slice[drv], dst_sl);
                    int64_t cand = req_in - w;
                    if (cand < sta->required_ps[drv]) sta->required_ps[drv] = cand;
                }
            }
        }
    }

    int64_t wns = 1000000000;
    int64_t tns = 0;
    int64_t cpd_div = imax64(cpd, 1);
    for (int64_t l = 0; l < n_luts; l++) {
        int64_t slk = sta->required_ps[l] - sta->arrival_ps[l];
        sta->slack_ps[l] = slk;
        if (slk < wns) wns = slk;
        if (slk < 0) tns += slk;
        int64_t adj_slk = slk - (T_CLK_TARGET_PS - cpd);
        int64_t raw_c = 256 - (adj_slk * 256) / cpd_div;
        if (raw_c < 16) raw_c = 16;
        if (raw_c > 256) raw_c = 256;
        sta->crit_q8[l] = raw_c;
    }
    sta->wns_ps = wns;
    sta->tns_ps = tns;
}

typedef struct {
    int64_t init_overflow;
    int64_t final_overflow;
    int64_t max_occ;
    int64_t total_wire_hops;
    int64_t *h_occ;
    int64_t *v_occ;
    int64_t n_edges;
} RouteRes;

static int64_t score_hv_path(int64_t x0, int64_t y0, int64_t x1, int64_t y1, int64_t gw,
                             int64_t mode, int64_t crit, int64_t pres_f,
                             const int64_t *h_occ, const int64_t *v_occ,
                             const int64_t *h_hist, const int64_t *v_hist) {
    int64_t cost = 0;
    int64_t w_cong = 256 - (crit / 2);
    int64_t xm = (x0 + x1) / 2;
    int64_t ym = (y0 + y1) / 2;

    if (mode == 0) {
        /* H then V */
        int64_t xa = imin64(x0, x1), xb = imax64(x0, x1);
        for (int64_t x = xa; x < xb; x++) {
            int64_t idx = y0 * gw + x;
            int64_t ov = imax64(0, h_occ[idx] + 1 - CHAN_CAP);
            cost += crit * T_HOP_X_PS + w_cong * (h_hist[idx] + ov * pres_f);
        }
        int64_t ya = imin64(y0, y1), yb = imax64(y0, y1);
        for (int64_t y = ya; y < yb; y++) {
            int64_t idx = y * gw + x1;
            int64_t ov = imax64(0, v_occ[idx] + 1 - CHAN_CAP);
            cost += crit * T_HOP_Y_PS + w_cong * (v_hist[idx] + ov * pres_f);
        }
    } else if (mode == 1) {
        /* V then H */
        int64_t ya = imin64(y0, y1), yb = imax64(y0, y1);
        for (int64_t y = ya; y < yb; y++) {
            int64_t idx = y * gw + x0;
            int64_t ov = imax64(0, v_occ[idx] + 1 - CHAN_CAP);
            cost += crit * T_HOP_Y_PS + w_cong * (v_hist[idx] + ov * pres_f);
        }
        int64_t xa = imin64(x0, x1), xb = imax64(x0, x1);
        for (int64_t x = xa; x < xb; x++) {
            int64_t idx = y1 * gw + x;
            int64_t ov = imax64(0, h_occ[idx] + 1 - CHAN_CAP);
            cost += crit * T_HOP_X_PS + w_cong * (h_hist[idx] + ov * pres_f);
        }
    } else if (mode == 2) {
        /* Z-route: H(x0->xm at y0), V(y0->y1 at xm), H(xm->x1 at y1) */
        int64_t xa = imin64(x0, xm), xb = imax64(x0, xm);
        for (int64_t x = xa; x < xb; x++) {
            int64_t idx = y0 * gw + x;
            int64_t ov = imax64(0, h_occ[idx] + 1 - CHAN_CAP);
            cost += crit * T_HOP_X_PS + w_cong * (h_hist[idx] + ov * pres_f);
        }
        int64_t ya = imin64(y0, y1), yb = imax64(y0, y1);
        for (int64_t y = ya; y < yb; y++) {
            int64_t idx = y * gw + xm;
            int64_t ov = imax64(0, v_occ[idx] + 1 - CHAN_CAP);
            cost += crit * T_HOP_Y_PS + w_cong * (v_hist[idx] + ov * pres_f);
        }
        int64_t xc = imin64(xm, x1), xd = imax64(xm, x1);
        for (int64_t x = xc; x < xd; x++) {
            int64_t idx = y1 * gw + x;
            int64_t ov = imax64(0, h_occ[idx] + 1 - CHAN_CAP);
            cost += crit * T_HOP_X_PS + w_cong * (h_hist[idx] + ov * pres_f);
        }
    } else {
        /* Z-route: V(y0->ym at x0), H(x0->x1 at ym), V(ym->y1 at x1) */
        int64_t ya = imin64(y0, ym), yb = imax64(y0, ym);
        for (int64_t y = ya; y < yb; y++) {
            int64_t idx = y * gw + x0;
            int64_t ov = imax64(0, v_occ[idx] + 1 - CHAN_CAP);
            cost += crit * T_HOP_Y_PS + w_cong * (v_hist[idx] + ov * pres_f);
        }
        int64_t xa = imin64(x0, x1), xb = imax64(x0, x1);
        for (int64_t x = xa; x < xb; x++) {
            int64_t idx = ym * gw + x;
            int64_t ov = imax64(0, h_occ[idx] + 1 - CHAN_CAP);
            cost += crit * T_HOP_X_PS + w_cong * (h_hist[idx] + ov * pres_f);
        }
        int64_t yc = imin64(ym, y1), yd = imax64(ym, y1);
        for (int64_t y = yc; y < yd; y++) {
            int64_t idx = y * gw + x1;
            int64_t ov = imax64(0, v_occ[idx] + 1 - CHAN_CAP);
            cost += crit * T_HOP_Y_PS + w_cong * (v_hist[idx] + ov * pres_f);
        }
    }
    return cost;
}

static int64_t commit_hv_path(int64_t x0, int64_t y0, int64_t x1, int64_t y1, int64_t gw,
                              int64_t mode, int64_t *h_occ, int64_t *v_occ) {
    int64_t hops = 0;
    int64_t xm = (x0 + x1) / 2;
    int64_t ym = (y0 + y1) / 2;

    if (mode == 0) {
        int64_t xa = imin64(x0, x1), xb = imax64(x0, x1);
        for (int64_t x = xa; x < xb; x++) { h_occ[y0 * gw + x] += 1; hops++; }
        int64_t ya = imin64(y0, y1), yb = imax64(y0, y1);
        for (int64_t y = ya; y < yb; y++) { v_occ[y * gw + x1] += 1; hops++; }
    } else if (mode == 1) {
        int64_t ya = imin64(y0, y1), yb = imax64(y0, y1);
        for (int64_t y = ya; y < yb; y++) { v_occ[y * gw + x0] += 1; hops++; }
        int64_t xa = imin64(x0, x1), xb = imax64(x0, x1);
        for (int64_t x = xa; x < xb; x++) { h_occ[y1 * gw + x] += 1; hops++; }
    } else if (mode == 2) {
        int64_t xa = imin64(x0, xm), xb = imax64(x0, xm);
        for (int64_t x = xa; x < xb; x++) { h_occ[y0 * gw + x] += 1; hops++; }
        int64_t ya = imin64(y0, y1), yb = imax64(y0, y1);
        for (int64_t y = ya; y < yb; y++) { v_occ[y * gw + xm] += 1; hops++; }
        int64_t xc = imin64(xm, x1), xd = imax64(xm, x1);
        for (int64_t x = xc; x < xd; x++) { h_occ[y1 * gw + x] += 1; hops++; }
    } else {
        int64_t ya = imin64(y0, ym), yb = imax64(y0, ym);
        for (int64_t y = ya; y < yb; y++) { v_occ[y * gw + x0] += 1; hops++; }
        int64_t xa = imin64(x0, x1), xb = imax64(x0, x1);
        for (int64_t x = xa; x < xb; x++) { h_occ[ym * gw + x] += 1; hops++; }
        int64_t yc = imin64(ym, y1), yd = imax64(ym, y1);
        for (int64_t y = yc; y < yd; y++) { v_occ[y * gw + x1] += 1; hops++; }
    }
    return hops;
}

static void solve_manhattan_routing(const Aig *aig, const LutNet *net, const PackPlace *pp,
                                    const StaRes *sta, RouteRes *rr) {
    int64_t gw = pp->grid_w;
    int64_t n_edges = gw * gw;
    int64_t first_and = 1 + aig->n_pi;
    int64_t *h_occ = (int64_t *)calloc((size_t)n_edges, sizeof(int64_t));
    int64_t *v_occ = (int64_t *)calloc((size_t)n_edges, sizeof(int64_t));
    int64_t *h_hist = (int64_t *)calloc((size_t)n_edges, sizeof(int64_t));
    int64_t *v_hist = (int64_t *)calloc((size_t)n_edges, sizeof(int64_t));

    int64_t init_ovf = 0;
    int64_t final_ovf = 0;
    int64_t max_occ = 0;
    int64_t total_hops = 0;

    for (int64_t iter = 0; iter < ROUTE_ITERS; iter++) {
        memset(h_occ, 0, (size_t)n_edges * sizeof(int64_t));
        memset(v_occ, 0, (size_t)n_edges * sizeof(int64_t));
        int64_t pres_f = PRES_BASE_Q8 + iter * PRES_STEP_Q8;
        int64_t iter_hops = 0;

        for (int64_t l = 0; l < net->n_luts; l++) {
            int64_t dst_sl = pp->lut_slice[l];
            int64_t x1 = pp->slice_x[dst_sl];
            int64_t y1 = pp->slice_y[dst_sl];
            int64_t crit = sta->crit_q8[l];
            int64_t sz = net->lut_size[l];
            for (int64_t i = 0; i < sz; i++) {
                int64_t lf = net->lut_in[l * K_LUT + i];
                if (lf < first_and) continue;
                int64_t drv = net->node_to_lut[lf];
                if (drv < 0) continue;
                int64_t src_sl = pp->lut_slice[drv];
                int64_t x0 = pp->slice_x[src_sl];
                int64_t y0 = pp->slice_y[src_sl];
                if (x0 == x1 && y0 == y1) continue;

                int64_t best_m = 0;
                int64_t best_c = score_hv_path(x0, y0, x1, y1, gw, 0, crit, pres_f,
                                               h_occ, v_occ, h_hist, v_hist);
                for (int64_t m = 1; m < 4; m++) {
                    int64_t c = score_hv_path(x0, y0, x1, y1, gw, m, crit, pres_f,
                                              h_occ, v_occ, h_hist, v_hist);
                    if (c < best_c) {
                        best_c = c;
                        best_m = m;
                    }
                }
                iter_hops += commit_hv_path(x0, y0, x1, y1, gw, best_m, h_occ, v_occ);
            }
        }

        int64_t ovf = 0;
        int64_t mocc = 0;
        for (int64_t e = 0; e < n_edges; e++) {
            if (h_occ[e] > mocc) mocc = h_occ[e];
            if (v_occ[e] > mocc) mocc = v_occ[e];
            if (h_occ[e] > CHAN_CAP) {
                int64_t d = h_occ[e] - CHAN_CAP;
                ovf += d;
                h_hist[e] += d * HIST_STEP_Q8;
            }
            if (v_occ[e] > CHAN_CAP) {
                int64_t d = v_occ[e] - CHAN_CAP;
                ovf += d;
                v_hist[e] += d * HIST_STEP_Q8;
            }
        }
        if (iter == 0) init_ovf = ovf;
        final_ovf = ovf;
        max_occ = mocc;
        total_hops = iter_hops;
    }

    rr->init_overflow = init_ovf;
    rr->final_overflow = final_ovf;
    rr->max_occ = max_occ;
    rr->total_wire_hops = total_hops;
    rr->h_occ = h_occ;
    rr->v_occ = v_occ;
    rr->n_edges = n_edges;
    free(h_hist);
    free(v_hist);
}

int main(int argc, char **argv) {
    int64_t scale = parse_scale_args(argc, argv);

    Aig aig;
    build_aig(scale, &aig);
    int64_t aig_depth = 0;
    for (int64_t k = 0; k < aig.n_po; k++) {
        aig_depth = imax64(aig_depth, aig.aig_depth[aig.po_lits[k] >> 1]);
    }

    LutNet net;
    map_aig_to_lut6(&aig, &net);

    PackPlace pp;
    pack_and_place_kintex7(&aig, &net, &pp);

    StaRes sta;
    run_kintex7_sta(&aig, &net, &pp, &sta);

    RouteRes rr;
    solve_manhattan_routing(&aig, &net, &pp, &sta, &rr);

    uint64_t h = FNV_OFFSET;
    for (int64_t l = 0; l < net.n_luts; l++) {
        h = fnv64_i64(h, net.lut_node[l]);
        h = fnv64_i64(h, net.lut_size[l]);
        h = fnv64_i64(h, pp.lut_slice[l]);
        h = fnv64_i64(h, sta.arrival_ps[l]);
        h = fnv64_i64(h, sta.slack_ps[l]);
    }
    for (int64_t s = 0; s < pp.n_slices; s++) {
        h = fnv64_i64(h, pp.slice_x[s]);
        h = fnv64_i64(h, pp.slice_y[s]);
        h = fnv64_i64(h, pp.slice_bel_cnt[s]);
    }
    for (int64_t e = 0; e < rr.n_edges; e++) {
        h = fnv64_i64(h, rr.h_occ[e]);
        h = fnv64_i64(h, rr.v_occ[e]);
    }
    h = fnv64_i64(h, net.n_luts);
    h = fnv64_i64(h, pp.n_frac_pairs);
    h = fnv64_i64(h, pp.n_slices);
    h = fnv64_i64(h, sta.cpd_ps);
    h = fnv64_i64(h, rr.final_overflow);
    h = fnv64_i64(h, rr.total_wire_hops);

    int ok = (net.n_luts > 0 && net.n_luts <= aig.n_and &&
              pp.n_slices > 0 && pp.n_slices <= net.n_luts &&
              net.max_lut_depth > 0 && net.max_lut_depth <= aig_depth &&
              pp.final_hpwl <= pp.init_hpwl &&
              sta.cpd_ps > 0 &&
              rr.final_overflow <= rr.init_overflow &&
              rr.total_wire_hops > 0) ? 1 : 0;

    printf("fpga_openxc7_kintex7_lut6_pack scale=%" PRId64 " ands=%" PRId64
           " luts=%" PRId64 " frac_pairs=%" PRId64 " slices=%" PRId64
           " clbs=%" PRId64 " lut_depth=%" PRId64 " hpwl=%" PRId64
           " cpd_ps=%" PRId64 " wns_ps=%" PRId64 " ovf0=%" PRId64
           " ovf_final=%" PRId64 " max_occ=%" PRId64 " wire_hops=%" PRId64
           " ok=%d checksum=%016" PRIx64 "\n",
           scale, aig.n_and, net.n_luts, pp.n_frac_pairs, pp.n_slices,
           pp.n_clbs, net.max_lut_depth, pp.final_hpwl, sta.cpd_ps,
           sta.wns_ps, rr.init_overflow, rr.final_overflow, rr.max_occ,
           rr.total_wire_hops, ok, h);

    free(aig.fanin0); free(aig.fanin1); free(aig.po_lits);
    free(aig.fanout); free(aig.aig_depth);
    free(net.node_to_lut); free(net.lut_node); free(net.lut_size);
    free(net.lut_in); free(net.lut_depth); free(net.lut_fanout);
    free(pp.lut_is_frac); free(pp.lut_slice); free(pp.slice_x);
    free(pp.slice_y); free(pp.slice_bel_cnt); free(pp.slice_in_cnt);
    free(sta.arrival_ps); free(sta.required_ps); free(sta.slack_ps); free(sta.crit_q8);
    free(rr.h_occ); free(rr.v_occ);
    return ok ? 0 : 1;
}
