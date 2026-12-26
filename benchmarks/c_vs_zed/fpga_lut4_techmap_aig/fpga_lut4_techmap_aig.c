/*
 * OpenXC7/FPGA 4-LUT Technology Mapping & K-Feasible Cut Enumeration on an
 * And-Inverter Graph (AIG) with Multi-Pass Area/Depth DP (C99 Reference).
 *
 * Implements:
 *   1. Deterministic structured AIG generator (reconvergent 4-gate mux/XOR/carry
 *      motifs + sliding-window fanin cones) in topological order, O(n) nodes.
 *   2. K=4 priority cut enumeration (MAX_CUTS=8 per node) with 64-bit signature
 *      dominance filtering and exact 16-bit LUT4 truth-table composition.
 *   3. Three-pass area/depth DP:
 *        - Pass 0: Delay-optimal forward DP + backward required-time / ref count.
 *        - Pass 1: Area-flow recovery under timing slack (Q8 fixed-point).
 *        - Pass 2: Exact local area recovery under timing slack + cover extraction.
 *   4. Bit-parallel 128-vector Functional Equivalence Check (FEC) comparing the
 *      original AIG against the mapped 4-LUT netlist across all Primary Outputs,
 *      plus split-limb 64-bit FNV-1a checksum with bit-exact Pure-Zed parity.
 *
 * Complexity class: O(n) in time and memory with respect to scale.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    N_PI = 64,
    ANDS_PER_SCALE = 2048,
    POS_PER_SCALE = 128,
    K_LUT = 4,
    MAX_CUTS = 8,
    AF_UNIT = 256,
    INF_DEPTH = 1000000000,
    LCG_MASK = 2147483647,
    TRIVIAL_TT = 43690, /* 0xAAAA: identity on leaf 0 */
    SIM_BATCHES = 4
};

static const int64_t U32_MASK = 4294967295LL;
static const int64_t FNV_PRIME = 1099511628211LL;
static const int64_t AF_CAP = 1000000000000LL;

typedef struct {
    int64_t hi;
    int64_t lo;
} Hash64;

static Hash64 hash_init(void) {
    Hash64 h = {3421674724LL, 2216829733LL};
    return h;
}

static Hash64 fnv64_byte(Hash64 h, int64_t b) {
    int64_t lo0 = h.lo ^ (b & 255LL);
    int64_t hi0 = h.hi;
    int64_t p_lo = FNV_PRIME & U32_MASK;
    int64_t p_hi = FNV_PRIME >> 32;
    int64_t a0 = lo0 & 65535LL;
    int64_t a1 = (lo0 >> 16) & 65535LL;
    int64_t b0 = p_lo & 65535LL;
    int64_t b1 = (p_lo >> 16) & 65535LL;
    int64_t t0 = a0 * b0;
    int64_t t1 = a0 * b1 + a1 * b0 + (t0 >> 16);
    int64_t lo_out = ((t1 & 65535LL) << 16) | (t0 & 65535LL);
    int64_t carry = (a1 * b1 + (t1 >> 16)) & U32_MASK;
    int64_t hi_out = (carry + lo0 * p_hi + hi0 * p_lo) & U32_MASK;
    Hash64 out = {hi_out, lo_out};
    return out;
}

static Hash64 fnv64_i64(Hash64 h, int64_t v) {
    int64_t x = v;
    for (int i = 0; i < 8; i++) {
        h = fnv64_byte(h, x & 255LL);
        x = (x >> 8) & 72057594037927935LL;
    }
    return h;
}

static int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) & (int64_t)LCG_MASK;
}

static int parse_scale_arg(const char *s, int def_val) {
    if (!s || s[0] == '\0') return def_val;
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9') return def_val;
        acc = acc * 10 + (int64_t)(s[i] - '0');
        if (acc > 1000000LL) return def_val;
    }
    return acc >= 1 ? (int)acc : def_val;
}

static int parse_scale_args(int argc, char **argv) {
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            return parse_scale_arg(argv[i + 1], 1);
        }
    }
    if (argc > 1) return parse_scale_arg(argv[1], 1);
    return 1;
}

static int64_t leaf_sig_bit(int leaf) {
    return 1LL << (leaf & 62);
}

typedef struct {
    int size;
    int l0;
    int l1;
    int l2;
    int l3;
    int64_t sig;
    int tt;
    int delay;
    int64_t af;
} Cut;

typedef struct {
    int n_nodes;
    int n_pi;
    int n_and;
    int n_po;
    int *fanin0;
    int *fanin1;
    int *po_lits;
    int *fanout;
    int *aig_depth;
    int *cut_cnt;
    int *cut_size;
    int *cut_l0;
    int *cut_l1;
    int *cut_l2;
    int *cut_l3;
    int64_t *cut_sig;
    int *cut_tt;
    int *arrival;
    int64_t *area_flow;
    int *best_cut;
    int *required;
    int *map_refs;
    int *est_refs;
} AigMapper;

static void init_mapper(AigMapper *m, int scale) {
    m->n_pi = N_PI;
    m->n_and = ANDS_PER_SCALE * scale;
    m->n_po = POS_PER_SCALE * scale;
    m->n_nodes = 1 + m->n_pi + m->n_and;
    int nn = m->n_nodes;
    int slots = nn * MAX_CUTS;

    m->fanin0 = (int *)calloc((size_t)nn, sizeof(int));
    m->fanin1 = (int *)calloc((size_t)nn, sizeof(int));
    m->po_lits = (int *)calloc((size_t)m->n_po, sizeof(int));
    m->fanout = (int *)calloc((size_t)nn, sizeof(int));
    m->aig_depth = (int *)calloc((size_t)nn, sizeof(int));
    m->cut_cnt = (int *)calloc((size_t)nn, sizeof(int));
    m->cut_size = (int *)calloc((size_t)slots, sizeof(int));
    m->cut_l0 = (int *)calloc((size_t)slots, sizeof(int));
    m->cut_l1 = (int *)calloc((size_t)slots, sizeof(int));
    m->cut_l2 = (int *)calloc((size_t)slots, sizeof(int));
    m->cut_l3 = (int *)calloc((size_t)slots, sizeof(int));
    m->cut_sig = (int64_t *)calloc((size_t)slots, sizeof(int64_t));
    m->cut_tt = (int *)calloc((size_t)slots, sizeof(int));
    m->arrival = (int *)calloc((size_t)nn, sizeof(int));
    m->area_flow = (int64_t *)calloc((size_t)nn, sizeof(int64_t));
    m->best_cut = (int *)calloc((size_t)nn, sizeof(int));
    m->required = (int *)calloc((size_t)nn, sizeof(int));
    m->map_refs = (int *)calloc((size_t)nn, sizeof(int));
    m->est_refs = (int *)calloc((size_t)nn, sizeof(int));
}

static void free_mapper(AigMapper *m) {
    free(m->fanin0);
    free(m->fanin1);
    free(m->po_lits);
    free(m->fanout);
    free(m->aig_depth);
    free(m->cut_cnt);
    free(m->cut_size);
    free(m->cut_l0);
    free(m->cut_l1);
    free(m->cut_l2);
    free(m->cut_l3);
    free(m->cut_sig);
    free(m->cut_tt);
    free(m->arrival);
    free(m->area_flow);
    free(m->best_cut);
    free(m->required);
    free(m->map_refs);
    free(m->est_refs);
}

static void build_aig(AigMapper *m, int scale) {
    int64_t s = lcg_next((135792468LL + (int64_t)scale * 2654435761LL) & (int64_t)LCG_MASK);
    int first_and = 1 + m->n_pi;

    for (int u = first_and; u < m->n_nodes; u++) {
        int g = u - first_and;
        int mode = g & 3;
        int win = u - 1;
        int lo_node = (win > 32) ? (u - 32) : 1;
        int span = u - lo_node;
        int lit0 = 2;
        int lit1 = 2;

        if (mode == 0 || g < 2) {
            s = lcg_next(s);
            int n0 = lo_node + (int)(s % (int64_t)span);
            s = lcg_next(s);
            int c0 = (int)(s & 1LL);
            s = lcg_next(s);
            int n1 = lo_node + (int)(s % (int64_t)span);
            if (n1 == n0) {
                n1 = (n0 > 1) ? (n0 - 1) : (n0 + 1 < u ? n0 + 1 : 1);
            }
            s = lcg_next(s);
            int c1 = (int)(s & 1LL);
            lit0 = (n0 << 1) | c0;
            lit1 = (n1 << 1) | c1;
        } else if (mode == 1) {
            /* Reconvergent branch sharing fanin0 of (u-1) with inverted polarity. */
            int prev_l0 = m->fanin0[u - 1];
            lit0 = prev_l0 ^ 1;
            int lo2 = (u - 24 > 1) ? (u - 24) : 1;
            int span2 = u - lo2;
            s = lcg_next(s);
            int n1 = lo2 + (int)(s % (int64_t)span2);
            s = lcg_next(s);
            int c1 = (int)(s & 1LL);
            lit1 = (n1 << 1) | c1;
        } else if (mode == 2) {
            /* MUX/XOR merge gate combining (u-2) and (u-1). */
            s = lcg_next(s);
            int c0 = (int)(s & 1LL);
            s = lcg_next(s);
            int c1 = (int)(s & 1LL);
            lit0 = ((u - 2) << 1) | (c0 ^ 1);
            lit1 = ((u - 1) << 1) | (c1 ^ 1);
        } else {
            /* Local chain + reconvergent side input. */
            s = lcg_next(s);
            int c0 = (int)(s & 1LL);
            int lo3 = (u - 16 > 1) ? (u - 16) : 1;
            int span3 = (u - 1) - lo3;
            if (span3 < 1) span3 = 1;
            s = lcg_next(s);
            int n1 = lo3 + (int)(s % (int64_t)span3);
            s = lcg_next(s);
            int c1 = (int)(s & 1LL);
            lit0 = ((u - 1) << 1) | c0;
            lit1 = (n1 << 1) | c1;
        }

        m->fanin0[u] = lit0;
        m->fanin1[u] = lit1;
        int f0 = lit0 >> 1;
        int f1 = lit1 >> 1;
        m->fanout[f0] += 1;
        m->fanout[f1] += 1;
        int d0 = m->aig_depth[f0];
        int d1 = m->aig_depth[f1];
        m->aig_depth[u] = 1 + ((d0 > d1) ? d0 : d1);
    }

    for (int k = 0; k < m->n_po; k++) {
        int off = (k * 13 + 7) % m->n_and;
        int node = first_and + off;
        s = lcg_next(s);
        int pol = (int)(s & 1LL);
        m->po_lits[k] = (node << 1) | pol;
        m->fanout[node] += 1;
    }

    for (int u = 0; u < m->n_nodes; u++) {
        m->est_refs[u] = (m->fanout[u] > 1) ? m->fanout[u] : 1;
    }
}

static int cut_leaf_at(const Cut *c, int idx) {
    if (idx == 0) return c->l0;
    if (idx == 1) return c->l1;
    if (idx == 2) return c->l2;
    return c->l3;
}

static int cut_is_subset(const Cut *sub, const Cut *sup) {
    if (sub->size > sup->size) return 0;
    if ((sub->sig & sup->sig) != sub->sig) return 0;
    int j = 0;
    for (int i = 0; i < sub->size; i++) {
        int lv = cut_leaf_at(sub, i);
        while (j < sup->size && cut_leaf_at(sup, j) < lv) {
            j++;
        }
        if (j >= sup->size || cut_leaf_at(sup, j) != lv) return 0;
    }
    return 1;
}

static int merge_two_cuts(
    const Cut *a,
    const Cut *b,
    int c0,
    int c1,
    const int *arrival,
    const int64_t *area_flow,
    const int *est_refs,
    Cut *out
) {
    int ml[4] = {0, 0, 0, 0};
    int pa[4] = {0, 0, 0, 0};
    int pb[4] = {0, 0, 0, 0};
    int ia = 0;
    int ib = 0;
    int sz = 0;

    while (ia < a->size || ib < b->size) {
        if (sz >= K_LUT) return 0;
        int take_a = 0;
        int take_b = 0;
        int lv = 0;
        if (ia < a->size && ib < b->size) {
            int la = cut_leaf_at(a, ia);
            int lb = cut_leaf_at(b, ib);
            if (la < lb) {
                lv = la;
                take_a = 1;
            } else if (lb < la) {
                lv = lb;
                take_b = 1;
            } else {
                lv = la;
                take_a = 1;
                take_b = 1;
            }
        } else if (ia < a->size) {
            lv = cut_leaf_at(a, ia);
            take_a = 1;
        } else {
            lv = cut_leaf_at(b, ib);
            take_b = 1;
        }
        ml[sz] = lv;
        if (take_a) {
            pa[ia] = sz;
            ia++;
        }
        if (take_b) {
            pb[ib] = sz;
            ib++;
        }
        sz++;
    }

    int tt = 0;
    for (int x = 0; x < 16; x++) {
        int idx_a = 0;
        if (a->size > 0 && ((x >> pa[0]) & 1)) idx_a |= 1;
        if (a->size > 1 && ((x >> pa[1]) & 1)) idx_a |= 2;
        if (a->size > 2 && ((x >> pa[2]) & 1)) idx_a |= 4;
        if (a->size > 3 && ((x >> pa[3]) & 1)) idx_a |= 8;

        int idx_b = 0;
        if (b->size > 0 && ((x >> pb[0]) & 1)) idx_b |= 1;
        if (b->size > 1 && ((x >> pb[1]) & 1)) idx_b |= 2;
        if (b->size > 2 && ((x >> pb[2]) & 1)) idx_b |= 4;
        if (b->size > 3 && ((x >> pb[3]) & 1)) idx_b |= 8;

        int va = ((a->tt >> idx_a) & 1) ^ c0;
        int vb = ((b->tt >> idx_b) & 1) ^ c1;
        if ((va & vb) != 0) {
            tt |= (1 << x);
        }
    }

    int max_arr = 0;
    int64_t af_sum = (int64_t)AF_UNIT;
    int64_t sig = 0;
    for (int i = 0; i < sz; i++) {
        int lv = ml[i];
        sig |= leaf_sig_bit(lv);
        if (arrival[lv] > max_arr) max_arr = arrival[lv];
        int er = est_refs[lv];
        af_sum += area_flow[lv] / (int64_t)er;
        if (af_sum > AF_CAP) af_sum = AF_CAP;
    }

    out->size = sz;
    out->l0 = ml[0];
    out->l1 = ml[1];
    out->l2 = ml[2];
    out->l3 = ml[3];
    out->sig = sig;
    out->tt = tt;
    out->delay = 1 + max_arr;
    out->af = af_sum;
    return 1;
}

static int cut_better_delay(const Cut *a, const Cut *b) {
    if (a->delay != b->delay) return a->delay < b->delay;
    if (a->af != b->af) return a->af < b->af;
    if (a->size != b->size) return a->size < b->size;
    return a->tt < b->tt;
}

static Cut load_cut(const AigMapper *m, int u, int ci) {
    int slot = u * MAX_CUTS + ci;
    Cut c;
    c.size = m->cut_size[slot];
    c.l0 = m->cut_l0[slot];
    c.l1 = m->cut_l1[slot];
    c.l2 = m->cut_l2[slot];
    c.l3 = m->cut_l3[slot];
    c.sig = m->cut_sig[slot];
    c.tt = m->cut_tt[slot];
    c.delay = 0;
    c.af = 0;
    return c;
}

static void store_cut(AigMapper *m, int u, int ci, const Cut *c) {
    int slot = u * MAX_CUTS + ci;
    m->cut_size[slot] = c->size;
    m->cut_l0[slot] = c->l0;
    m->cut_l1[slot] = c->l1;
    m->cut_l2[slot] = c->l2;
    m->cut_l3[slot] = c->l3;
    m->cut_sig[slot] = c->sig;
    m->cut_tt[slot] = c->tt;
}

static int64_t pass0_enum_cuts_delay_dp(AigMapper *m) {
    int64_t total_enum = 0;
    int first_and = 1 + m->n_pi;

    /* Initialize trivial cuts for PIs (1..N_PI). */
    for (int u = 1; u <= m->n_pi; u++) {
        Cut triv = {1, u, 0, 0, 0, leaf_sig_bit(u), TRIVIAL_TT, 0, 0};
        store_cut(m, u, 0, &triv);
        m->cut_cnt[u] = 1;
        m->arrival[u] = 0;
        m->area_flow[u] = 0;
        m->best_cut[u] = 0;
    }

    for (int u = first_and; u < m->n_nodes; u++) {
        int lit0 = m->fanin0[u];
        int lit1 = m->fanin1[u];
        int f0 = lit0 >> 1;
        int f1 = lit1 >> 1;
        int c0 = lit0 & 1;
        int c1 = lit1 & 1;
        int cnt0 = m->cut_cnt[f0];
        int cnt1 = m->cut_cnt[f1];

        Cut kept[MAX_CUTS];
        int n_kept = 0;

        for (int i = 0; i < cnt0; i++) {
            Cut ca = load_cut(m, f0, i);
            for (int j = 0; j < cnt1; j++) {
                Cut cb = load_cut(m, f1, j);
                Cut cand;
                if (!merge_two_cuts(&ca, &cb, c0, c1, m->arrival, m->area_flow, m->est_refs, &cand)) {
                    continue;
                }
                total_enum++;

                /* Dominance check against kept cuts. */
                int dominated = 0;
                for (int k = 0; k < n_kept; k++) {
                    if (cut_is_subset(&kept[k], &cand)) {
                        dominated = 1;
                        break;
                    }
                }
                if (dominated) continue;

                /* Remove any kept cuts dominated by cand. */
                int w = 0;
                for (int k = 0; k < n_kept; k++) {
                    if (!cut_is_subset(&cand, &kept[k])) {
                        kept[w++] = kept[k];
                    }
                }
                n_kept = w;

                /* Insert cand in sorted priority order (max MAX_CUTS - 1 non-trivial). */
                int limit = MAX_CUTS - 1;
                int pos = n_kept;
                while (pos > 0 && cut_better_delay(&cand, &kept[pos - 1])) {
                    if (pos < limit) kept[pos] = kept[pos - 1];
                    pos--;
                }
                if (pos < limit) {
                    kept[pos] = cand;
                    if (n_kept < limit) n_kept++;
                }
            }
        }

        for (int k = 0; k < n_kept; k++) {
            store_cut(m, u, k, &kept[k]);
        }
        /* Always append trivial cut {u} at slot n_kept for downstream consumers. */
        Cut triv = {1, u, 0, 0, 0, leaf_sig_bit(u), TRIVIAL_TT, 0, 0};
        store_cut(m, u, n_kept, &triv);
        m->cut_cnt[u] = n_kept + 1;

        m->best_cut[u] = 0;
        m->arrival[u] = kept[0].delay;
        m->area_flow[u] = kept[0].af;
    }

    return total_enum;
}

typedef struct {
    int lut_count;
    int lut_depth;
    int total_pins;
} CoverStats;

static CoverStats backward_timing_and_cover(AigMapper *m, int update_est) {
    int first_and = 1 + m->n_pi;
    for (int u = 0; u < m->n_nodes; u++) {
        m->required[u] = INF_DEPTH;
        m->map_refs[u] = 0;
    }

    int max_depth = 0;
    for (int k = 0; k < m->n_po; k++) {
        int node = m->po_lits[k] >> 1;
        if (m->arrival[node] > max_depth) max_depth = m->arrival[node];
    }
    for (int k = 0; k < m->n_po; k++) {
        int node = m->po_lits[k] >> 1;
        m->required[node] = max_depth;
        m->map_refs[node] += 1;
    }

    int lut_count = 0;
    int total_pins = 0;
    for (int u = m->n_nodes - 1; u >= first_and; u--) {
        if (m->map_refs[u] <= 0) continue;
        lut_count++;
        Cut bc = load_cut(m, u, m->best_cut[u]);
        total_pins += bc.size;
        int req_leaf = m->required[u] - 1;
        for (int i = 0; i < bc.size; i++) {
            int lv = cut_leaf_at(&bc, i);
            if (req_leaf < m->required[lv]) m->required[lv] = req_leaf;
            m->map_refs[lv] += 1;
        }
    }

    if (update_est) {
        for (int u = 1; u < m->n_nodes; u++) {
            int blended = (m->fanout[u] + 2 * m->map_refs[u] + 2) / 3;
            m->est_refs[u] = (blended > 1) ? blended : 1;
        }
    }

    CoverStats st = {lut_count, max_depth, total_pins};
    return st;
}

static void pass1_area_flow_recovery(AigMapper *m) {
    int first_and = 1 + m->n_pi;
    for (int u = first_and; u < m->n_nodes; u++) {
        int n_nontriv = m->cut_cnt[u] - 1;
        int req_u = m->required[u];
        int best_ci = 0;
        int best_del = INF_DEPTH;
        int64_t best_af = (int64_t)INF_DEPTH * (int64_t)AF_UNIT;
        int best_sz = K_LUT + 1;
        int found_slack = 0;

        for (int ci = 0; ci < n_nontriv; ci++) {
            Cut c = load_cut(m, u, ci);
            int max_arr = 0;
            int64_t af_sum = (int64_t)AF_UNIT;
            for (int i = 0; i < c.size; i++) {
                int lv = cut_leaf_at(&c, i);
                if (m->arrival[lv] > max_arr) max_arr = m->arrival[lv];
                af_sum += m->area_flow[lv] / (int64_t)m->est_refs[lv];
                if (af_sum > AF_CAP) af_sum = AF_CAP;
            }
            int del = 1 + max_arr;
            int fits = (del <= req_u) ? 1 : 0;

            int better = 0;
            if (fits && !found_slack) {
                better = 1;
            } else if (fits == found_slack) {
                if (af_sum < best_af) {
                    better = 1;
                } else if (af_sum == best_af && del < best_del) {
                    better = 1;
                } else if (af_sum == best_af && del == best_del && c.size < best_sz) {
                    better = 1;
                }
            }
            if (better) {
                found_slack = fits;
                best_ci = ci;
                best_del = del;
                best_af = af_sum;
                best_sz = c.size;
            }
        }

        m->best_cut[u] = best_ci;
        m->arrival[u] = best_del;
        m->area_flow[u] = best_af;
    }
}

static void pass2_exact_area_recovery(AigMapper *m) {
    int first_and = 1 + m->n_pi;
    for (int u = first_and; u < m->n_nodes; u++) {
        int n_nontriv = m->cut_cnt[u] - 1;
        int req_u = m->required[u];
        int best_ci = 0;
        int best_del = INF_DEPTH;
        int64_t best_ea = (int64_t)INF_DEPTH * (int64_t)AF_UNIT;
        int best_sz = K_LUT + 1;
        int found_slack = 0;

        for (int ci = 0; ci < n_nontriv; ci++) {
            Cut c = load_cut(m, u, ci);
            int max_arr = 0;
            int64_t ea_sum = (int64_t)AF_UNIT;
            for (int i = 0; i < c.size; i++) {
                int lv = cut_leaf_at(&c, i);
                if (m->arrival[lv] > max_arr) max_arr = m->arrival[lv];
                if (lv >= first_and) {
                    int mr = m->map_refs[lv];
                    if (mr == 0) {
                        ea_sum += (int64_t)AF_UNIT;
                    } else {
                        ea_sum += (int64_t)AF_UNIT / (int64_t)(mr + 1);
                    }
                }
            }
            int del = 1 + max_arr;
            int fits = (del <= req_u) ? 1 : 0;

            int better = 0;
            if (fits && !found_slack) {
                better = 1;
            } else if (fits == found_slack) {
                if (ea_sum < best_ea) {
                    better = 1;
                } else if (ea_sum == best_ea && c.size < best_sz) {
                    better = 1;
                } else if (ea_sum == best_ea && c.size == best_sz && del < best_del) {
                    better = 1;
                }
            }
            if (better) {
                found_slack = fits;
                best_ci = ci;
                best_del = del;
                best_ea = ea_sum;
                best_sz = c.size;
            }
        }

        m->best_cut[u] = best_ci;
        m->arrival[u] = best_del;
    }
}

static int64_t eval_lut4_vec32(int tt, int64_t v0, int64_t v1, int64_t v2, int64_t v3) {
    int64_t n0 = v0 ^ U32_MASK;
    int64_t n1 = v1 ^ U32_MASK;
    int64_t n2 = v2 ^ U32_MASK;
    int64_t n3 = v3 ^ U32_MASK;
    int64_t res = 0;
    for (int x = 0; x < 16; x++) {
        if (((tt >> x) & 1) != 0) {
            int64_t m0 = (x & 1) ? v0 : n0;
            int64_t m1 = (x & 2) ? v1 : n1;
            int64_t m2 = (x & 4) ? v2 : n2;
            int64_t m3 = (x & 8) ? v3 : n3;
            res |= (m0 & m1 & m2 & m3);
        }
    }
    return res & U32_MASK;
}

typedef struct {
    int fec_ok;
    Hash64 fnv;
} FecRes;

static FecRes verify_fec_128vec(const AigMapper *m, int scale, Hash64 h0) {
    int nn = m->n_nodes;
    int first_and = 1 + m->n_pi;
    int64_t *aig_v = (int64_t *)calloc((size_t)nn, sizeof(int64_t));
    int64_t *lut_v = (int64_t *)calloc((size_t)nn, sizeof(int64_t));
    int ok = 1;
    Hash64 h = h0;
    int64_t s = lcg_next((987654321LL + (int64_t)scale * 1013904223LL) & (int64_t)LCG_MASK);

    for (int b = 0; b < SIM_BATCHES; b++) {
        aig_v[0] = 0;
        lut_v[0] = 0;
        for (int p = 1; p <= m->n_pi; p++) {
            s = lcg_next(s);
            int64_t lo16 = s & 65535LL;
            s = lcg_next(s);
            int64_t hi16 = s & 65535LL;
            int64_t pat = (hi16 << 16) | lo16;
            aig_v[p] = pat;
            lut_v[p] = pat;
        }
        for (int u = first_and; u < nn; u++) {
            int lit0 = m->fanin0[u];
            int lit1 = m->fanin1[u];
            int64_t w0 = aig_v[lit0 >> 1] ^ ((lit0 & 1) ? U32_MASK : 0LL);
            int64_t w1 = aig_v[lit1 >> 1] ^ ((lit1 & 1) ? U32_MASK : 0LL);
            aig_v[u] = (w0 & w1) & U32_MASK;

            if (m->map_refs[u] > 0) {
                Cut bc = load_cut(m, u, m->best_cut[u]);
                int64_t lv0 = (bc.size > 0) ? lut_v[bc.l0] : 0LL;
                int64_t lv1 = (bc.size > 1) ? lut_v[bc.l1] : 0LL;
                int64_t lv2 = (bc.size > 2) ? lut_v[bc.l2] : 0LL;
                int64_t lv3 = (bc.size > 3) ? lut_v[bc.l3] : 0LL;
                lut_v[u] = eval_lut4_vec32(bc.tt, lv0, lv1, lv2, lv3);
            } else {
                lut_v[u] = 0;
            }
        }
        for (int k = 0; k < m->n_po; k++) {
            int lit = m->po_lits[k];
            int node = lit >> 1;
            int64_t mask = (lit & 1) ? U32_MASK : 0LL;
            int64_t av = aig_v[node] ^ mask;
            int64_t lv = lut_v[node] ^ mask;
            if (av != lv) ok = 0;
            h = fnv64_i64(h, lv);
        }
    }

    free(aig_v);
    free(lut_v);
    FecRes out = {ok, h};
    return out;
}

int main(int argc, char **argv) {
    int scale = parse_scale_args(argc, argv);
    AigMapper m;
    init_mapper(&m, scale);
    build_aig(&m, scale);

    int aig_depth = 0;
    for (int k = 0; k < m.n_po; k++) {
        int node = m.po_lits[k] >> 1;
        if (m.aig_depth[node] > aig_depth) aig_depth = m.aig_depth[node];
    }

    int64_t total_cuts = pass0_enum_cuts_delay_dp(&m);
    CoverStats st0 = backward_timing_and_cover(&m, 1);

    pass1_area_flow_recovery(&m);
    CoverStats st1 = backward_timing_and_cover(&m, 1);

    pass2_exact_area_recovery(&m);
    CoverStats st2 = backward_timing_and_cover(&m, 0);

    Hash64 h = hash_init();
    int first_and = 1 + m.n_pi;
    for (int u = first_and; u < m.n_nodes; u++) {
        if (m.map_refs[u] > 0) {
            Cut bc = load_cut(&m, u, m.best_cut[u]);
            h = fnv64_i64(h, (int64_t)u);
            h = fnv64_i64(h, (int64_t)bc.tt);
            h = fnv64_i64(h, (int64_t)bc.size);
            h = fnv64_i64(h, (int64_t)m.arrival[u]);
        }
    }

    FecRes fec = verify_fec_128vec(&m, scale, h);
    Hash64 hf = fnv64_i64(fnv64_i64(fnv64_i64(fec.fnv, (int64_t)st2.lut_count),
                                    (int64_t)st2.lut_depth),
                          (int64_t)st2.total_pins);

    int ok = (fec.fec_ok == 1 && st2.lut_count > 0 && st2.lut_count <= m.n_and &&
              st2.lut_depth > 0 && st2.lut_depth <= aig_depth)
                 ? 1
                 : 0;

    printf("fpga_lut4_techmap_aig scale=%d pis=%d ands=%d pos=%d cuts=%lld aig_depth=%d"
           " lut_depth=%d luts_p0=%d luts_p1=%d luts_final=%d pins=%d fec_ok=%d"
           " checksum=%08x%08x\n",
           scale, m.n_pi, m.n_and, m.n_po, (long long)total_cuts, aig_depth,
           st2.lut_depth, st0.lut_count, st1.lut_count, st2.lut_count,
           st2.total_pins, fec.fec_ok, (unsigned int)hf.hi, (unsigned int)hf.lo);

    free_mapper(&m);
    return ok ? 0 : 1;
}
