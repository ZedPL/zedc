/*
 * Highest-Label Preflow-Push (HLPP) Max-Flow with Global Relabeling & Gap Heuristic (C99).
 *
 * Constructs deterministic 600-node layered flow networks (s=0, 23 internal layers of 26 nodes,
 * t=599) with choke layers, skip-layer express arcs, intra-layer lateral redistribution arcs,
 * and sparse backward feedback arcs in a contiguous CSR residual graph. Runs Phase-1 HLPP with
 * current-arc pointers, height-bucketed active lists, gap relabeling, and periodic reverse-BFS
 * global relabeling, verifies exact max-flow / min-cut duality on every instance, and prints
 * exact max-flow and min-cut checksum.
 *
 * Bit-exact parity with Pure Zed (`graph_push_relabel_gap_hlpp.zed`).
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define BASE_INSTANCES 200
#define NUM_LAYERS 23
#define LAYER_WIDTH 26
#define N_NODES 600
#define M31 2147483647LL
#define M32 4294967295ULL
#define LCG_MUL 1103515245LL
#define LCG_INC 12345LL

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

typedef struct {
    int64_t n;
    int64_t m_dir;
    int64_t m_arcs;
    int64_t s;
    int64_t t;
    int64_t *row_ptr;
    int64_t *to;
    int64_t *rev;
    int64_t *cap;
    int64_t *orig_cap;
} CsrGraph;

typedef struct {
    int64_t *eu;
    int64_t *ev;
    int64_t *ec;
    int64_t *deg;
    int64_t len;
    int64_t cap;
    int64_t rng;
} RawEdges;

typedef struct {
    int64_t flow;
    int64_t pushes;
    int64_t relabels;
    int64_t global_relabels;
    int64_t gap_events;
    int64_t gap_nodes;
} HlppRes;

typedef struct {
    int64_t ok;
    int64_t cut_cap;
    int64_t cut_edges;
    int64_t s_nodes;
    Hash64 cut_hash;
} CutRes;

static int64_t min_i64(int64_t a, int64_t b) {
    return a < b ? a : b;
}

static int64_t lcg_next(int64_t s) {
    return ((s & M31) * LCG_MUL + LCG_INC) & M31;
}

static Hash64 hash_init(void) {
    Hash64 h;
    h.hi = 3421674724U;
    h.lo = 2216829733U;
    return h;
}

static Hash64 fnv_step(Hash64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    uint64_t xlo = (uint64_t)h.lo ^ (uv & M32);
    uint64_t xhi = (uint64_t)h.hi ^ ((uv >> 32) & M32);
    uint64_t plo = xlo * 435ULL;
    Hash64 out;
    out.hi = (uint32_t)((xhi * 435ULL + xlo * 256ULL + (plo >> 32)) & M32);
    out.lo = (uint32_t)(plo & M32);
    return out;
}

static void fnv_hex(Hash64 h, char out[17]) {
    static const char HEX[] = "0123456789abcdef";
    for (int i = 0; i < 16; i++) {
        uint32_t word = i < 8 ? h.hi : h.lo;
        uint32_t shift = (uint32_t)((7 - (i & 7)) * 4);
        out[i] = HEX[(word >> shift) & 15U];
    }
    out[16] = '\0';
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (s == NULL || s[0] == '\0') {
        return def_val;
    }
    int64_t acc = 0;
    for (size_t i = 0; s[i] != '\0'; i++) {
        unsigned char b = (unsigned char)s[i];
        if (b < '0' || b > '9') {
            return def_val;
        }
        int64_t nxt = acc * 10 + (int64_t)(b - '0');
        if (nxt > 1000000) {
            return def_val;
        }
        acc = nxt;
    }
    return acc > 0 ? acc : def_val;
}

static int64_t parse_cli_scale(int argc, char **argv) {
    int64_t val = 1;
    for (int i = 1; i < argc; i++) {
        const char *a = argv[i];
        if (a[0] == '-' && a[1] == '-' && a[2] == 's' && a[3] == 'c' &&
            a[4] == 'a' && a[5] == 'l' && a[6] == 'e' && a[7] == '\0') {
            if (i + 1 < argc) {
                val = parse_pos_int(argv[i + 1], 1);
                break;
            }
        } else if (a[0] != '-') {
            val = parse_pos_int(a, 1);
            break;
        }
    }
    return val < 1 ? 1 : val;
}

static void raw_push(RawEdges *re, int64_t u, int64_t v, int64_t c) {
    if (re->len >= re->cap) {
        int64_t ncap = re->cap == 0 ? 4096 : re->cap * 2;
        re->eu = (int64_t *)realloc(re->eu, (size_t)ncap * sizeof(int64_t));
        re->ev = (int64_t *)realloc(re->ev, (size_t)ncap * sizeof(int64_t));
        re->ec = (int64_t *)realloc(re->ec, (size_t)ncap * sizeof(int64_t));
        re->cap = ncap;
    }
    re->eu[re->len] = u;
    re->ev[re->len] = v;
    re->ec[re->len] = c;
    re->len++;
    re->deg[u]++;
    re->deg[v]++;
}

static int is_choke_layer(int64_t layer, int64_t inst) {
    int64_t alt = 8 + (inst % 5);
    return layer == 5 || layer == 11 || layer == 17 || layer == alt;
}

static CsrGraph build_layered_600(int64_t seed0, int64_t inst) {
    RawEdges re;
    re.eu = NULL;
    re.ev = NULL;
    re.ec = NULL;
    re.deg = (int64_t *)calloc((size_t)N_NODES, sizeof(int64_t));
    re.len = 0;
    re.cap = 0;
    re.rng = seed0;

    int64_t s = 0;
    int64_t t = N_NODES - 1;

    for (int64_t j = 0; j < LAYER_WIDTH; j++) {
        re.rng = lcg_next(re.rng);
        raw_push(&re, s, 1 + j, 900 + (re.rng & 511));
    }

    int64_t last_base = 1 + (NUM_LAYERS - 1) * LAYER_WIDTH;
    for (int64_t j = 0; j < LAYER_WIDTH; j++) {
        re.rng = lcg_next(re.rng);
        raw_push(&re, last_base + j, t, 900 + (re.rng & 511));
    }

    for (int64_t l = 0; l < NUM_LAYERS; l++) {
        int64_t base = 1 + l * LAYER_WIDTH;
        int choke = is_choke_layer(l, inst);

        if (l + 1 < NUM_LAYERS) {
            int64_t nb = 1 + (l + 1) * LAYER_WIDTH;
            for (int64_t j = 0; j < LAYER_WIDTH; j++) {
                int64_t u = base + j;
                if (choke) {
                    for (int64_t k = 0; k < 3; k++) {
                        int64_t dst = (j + k * 7 + l) % LAYER_WIDTH;
                        re.rng = lcg_next(re.rng);
                        raw_push(&re, u, nb + dst, 12 + (re.rng & 63));
                    }
                } else {
                    for (int64_t k = 0; k < 2; k++) {
                        int64_t dst = (j + k) % LAYER_WIDTH;
                        re.rng = lcg_next(re.rng);
                        raw_push(&re, u, nb + dst, 120 + (re.rng & 255));
                    }
                    for (int64_t k = 0; k < 2; k++) {
                        re.rng = lcg_next(re.rng);
                        int64_t dst = (re.rng >> 4) % LAYER_WIDTH;
                        re.rng = lcg_next(re.rng);
                        raw_push(&re, u, nb + dst, 80 + (re.rng & 255));
                    }
                }
            }
        }

        if (l + 2 < NUM_LAYERS) {
            int64_t sb = 1 + (l + 2) * LAYER_WIDTH;
            int cross_choke = choke || is_choke_layer(l + 1, inst);
            for (int64_t j = 0; j < LAYER_WIDTH; j++) {
                if (((j + l) & 1) == 0) {
                    int64_t dst = (j * 5 + l * 3 + 1) % LAYER_WIDTH;
                    re.rng = lcg_next(re.rng);
                    int64_t c = cross_choke ? (15 + (re.rng & 31)) : (40 + (re.rng & 127));
                    raw_push(&re, base + j, sb + dst, c);
                }
            }
        }

        for (int64_t j = 0; j < LAYER_WIDTH; j++) {
            int64_t u = base + j;
            re.rng = lcg_next(re.rng);
            raw_push(&re, u, base + ((j + 1) % LAYER_WIDTH), 60 + (re.rng & 127));
            if (j % 3 == 0) {
                re.rng = lcg_next(re.rng);
                raw_push(&re, u, base + ((j + LAYER_WIDTH - 1) % LAYER_WIDTH), 45 + (re.rng & 95));
            }
        }

        if (l >= 2 && l < NUM_LAYERS - 1) {
            int64_t pb = 1 + (l - 1) * LAYER_WIDTH;
            for (int64_t j = 0; j < LAYER_WIDTH; j++) {
                if ((j + l + inst) % 5 == 0) {
                    int64_t dst = (j * 3 + 7) % LAYER_WIDTH;
                    re.rng = lcg_next(re.rng);
                    raw_push(&re, base + j, pb + dst, 25 + (re.rng & 63));
                }
            }
        }
    }

    CsrGraph g;
    g.n = N_NODES;
    g.m_dir = re.len;
    g.m_arcs = re.len * 2;
    g.s = s;
    g.t = t;
    g.row_ptr = (int64_t *)malloc((size_t)(N_NODES + 1) * sizeof(int64_t));
    g.to = (int64_t *)malloc((size_t)g.m_arcs * sizeof(int64_t));
    g.rev = (int64_t *)malloc((size_t)g.m_arcs * sizeof(int64_t));
    g.cap = (int64_t *)malloc((size_t)g.m_arcs * sizeof(int64_t));
    g.orig_cap = (int64_t *)malloc((size_t)g.m_arcs * sizeof(int64_t));

    int64_t *pos = (int64_t *)malloc((size_t)N_NODES * sizeof(int64_t));
    g.row_ptr[0] = 0;
    for (int64_t v = 0; v < N_NODES; v++) {
        pos[v] = g.row_ptr[v];
        g.row_ptr[v + 1] = g.row_ptr[v] + re.deg[v];
    }

    for (int64_t i = 0; i < re.len; i++) {
        int64_t u = re.eu[i];
        int64_t v = re.ev[i];
        int64_t c = re.ec[i];
        int64_t pu = pos[u]++;
        int64_t pv = pos[v]++;
        g.to[pu] = v;
        g.rev[pu] = pv;
        g.cap[pu] = c;
        g.orig_cap[pu] = c;
        g.to[pv] = u;
        g.rev[pv] = pu;
        g.cap[pv] = 0;
        g.orig_cap[pv] = 0;
    }

    free(pos);
    free(re.eu);
    free(re.ev);
    free(re.ec);
    free(re.deg);
    return g;
}

static void free_graph(CsrGraph *g) {
    free(g->row_ptr);
    free(g->to);
    free(g->rev);
    free(g->cap);
    free(g->orig_cap);
}

static void global_relabel(
    const CsrGraph *g,
    int64_t *height,
    int64_t *excess,
    int64_t *cur,
    int64_t *count,
    int64_t *b_head,
    int64_t *b_next,
    int64_t *q,
    int64_t *max_h_out
) {
    int64_t n = g->n;
    int64_t s = g->s;
    int64_t t = g->t;

    for (int64_t v = 0; v < n; v++) {
        height[v] = n;
        cur[v] = g->row_ptr[v];
        b_head[v] = -1;
        b_next[v] = -1;
        count[v] = 0;
    }
    count[n] = 0;

    height[t] = 0;
    int64_t qh = 0;
    int64_t qt = 0;
    q[qt++] = t;

    while (qh < qt) {
        int64_t v = q[qh++];
        int64_t nh = height[v] + 1;
        int64_t end = g->row_ptr[v + 1];
        for (int64_t e = g->row_ptr[v]; e < end; e++) {
            int64_t u = g->to[e];
            if (u != s && height[u] == n && g->cap[g->rev[e]] > 0) {
                height[u] = nh;
                q[qt++] = u;
            }
        }
    }

    int64_t max_h = -1;
    for (int64_t v = 0; v < n; v++) {
        int64_t h = height[v];
        count[h]++;
        if (v != s && v != t && excess[v] > 0 && h < n) {
            b_next[v] = b_head[h];
            b_head[h] = v;
            if (h > max_h) {
                max_h = h;
            }
        }
    }
    *max_h_out = max_h;
}

static HlppRes hlpp_solve(CsrGraph *g) {
    int64_t n = g->n;
    int64_t s = g->s;
    int64_t t = g->t;

    int64_t *height = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *excess = (int64_t *)calloc((size_t)n, sizeof(int64_t));
    int64_t *cur = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *count = (int64_t *)malloc((size_t)(n + 1) * sizeof(int64_t));
    int64_t *b_head = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *b_next = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *q = (int64_t *)malloc((size_t)n * sizeof(int64_t));

    int64_t pushes = 0;
    int64_t relabels = 0;
    int64_t global_relabels = 0;
    int64_t relabels_since_gr = 0;
    int64_t gap_events = 0;
    int64_t gap_nodes = 0;
    int64_t max_h = -1;

    for (int64_t e = g->row_ptr[s]; e < g->row_ptr[s + 1]; e++) {
        int64_t v = g->to[e];
        int64_t c = g->cap[e];
        if (v != s && c > 0) {
            g->cap[e] = 0;
            g->cap[g->rev[e]] += c;
            excess[v] += c;
            excess[s] -= c;
            pushes++;
        }
    }

    global_relabel(g, height, excess, cur, count, b_head, b_next, q, &max_h);
    global_relabels++;

    while (max_h >= 0) {
        int64_t u = b_head[max_h];
        if (u < 0) {
            max_h--;
            continue;
        }
        b_head[max_h] = b_next[u];
        b_next[u] = -1;

        if (excess[u] <= 0 || height[u] >= n) {
            continue;
        }

        while (excess[u] > 0 && height[u] < n) {
            int64_t end = g->row_ptr[u + 1];
            int64_t e = cur[u];
            int64_t hu = height[u];
            while (e < end && excess[u] > 0) {
                int64_t c = g->cap[e];
                int64_t v = g->to[e];
                if (c > 0 && hu == height[v] + 1) {
                    int64_t delta = min_i64(excess[u], c);
                    g->cap[e] = c - delta;
                    g->cap[g->rev[e]] += delta;
                    int was_zero = excess[v] == 0;
                    excess[u] -= delta;
                    excess[v] += delta;
                    pushes++;
                    if (was_zero && v != s && v != t && height[v] < n) {
                        int64_t hv = height[v];
                        b_next[v] = b_head[hv];
                        b_head[hv] = v;
                        if (hv > max_h) {
                            max_h = hv;
                        }
                    }
                    if (excess[u] == 0) {
                        break;
                    }
                }
                e++;
            }
            cur[u] = e;

            if (excess[u] > 0) {
                int64_t old_h = height[u];
                int64_t min_h = n;
                for (int64_t re_i = g->row_ptr[u]; re_i < end; re_i++) {
                    if (g->cap[re_i] > 0) {
                        int64_t cand = height[g->to[re_i]] + 1;
                        if (cand < min_h) {
                            min_h = cand;
                        }
                    }
                }

                count[old_h]--;
                if (old_h < n && count[old_h] == 0) {
                    gap_events++;
                    for (int64_t w = 0; w < n; w++) {
                        int64_t hw = height[w];
                        if (w != s && w != t && hw > old_h && hw < n) {
                            count[hw]--;
                            height[w] = n;
                            count[n]++;
                            gap_nodes++;
                        }
                    }
                    for (int64_t bh = old_h; bh < n; bh++) {
                        b_head[bh] = -1;
                    }
                    if (max_h >= old_h) {
                        max_h = old_h - 1;
                    }
                    height[u] = n;
                    count[n]++;
                } else {
                    int64_t new_h = min_h < n ? min_h : n;
                    height[u] = new_h;
                    count[new_h]++;
                    cur[u] = g->row_ptr[u];
                }

                relabels++;
                relabels_since_gr++;
                if (relabels_since_gr >= n) {
                    global_relabel(g, height, excess, cur, count, b_head, b_next, q, &max_h);
                    global_relabels++;
                    relabels_since_gr = 0;
                    break;
                }
            }
        }
    }

    HlppRes res;
    res.flow = excess[t];
    res.pushes = pushes;
    res.relabels = relabels;
    res.global_relabels = global_relabels;
    res.gap_events = gap_events;
    res.gap_nodes = gap_nodes;

    free(height);
    free(excess);
    free(cur);
    free(count);
    free(b_head);
    free(b_next);
    free(q);
    return res;
}

static CutRes verify_min_cut(const CsrGraph *g, int64_t flow) {
    int64_t n = g->n;
    int64_t s = g->s;
    int64_t t = g->t;

    int64_t *in_t = (int64_t *)calloc((size_t)n, sizeof(int64_t));
    int64_t *q = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    in_t[t] = 1;
    int64_t qh = 0;
    int64_t qt = 0;
    q[qt++] = t;

    while (qh < qt) {
        int64_t v = q[qh++];
        int64_t end = g->row_ptr[v + 1];
        for (int64_t e = g->row_ptr[v]; e < end; e++) {
            int64_t u = g->to[e];
            if (in_t[u] == 0 && g->cap[g->rev[e]] > 0) {
                in_t[u] = 1;
                q[qt++] = u;
            }
        }
    }

    int64_t s_nodes = 0;
    int64_t cut_cap = 0;
    int64_t cut_edges = 0;
    Hash64 ch = hash_init();
    ch = fnv_step(ch, flow);

    for (int64_t u = 0; u < n; u++) {
        if (in_t[u] == 0) {
            s_nodes++;
            ch = fnv_step(ch, u + 1);
            int64_t end = g->row_ptr[u + 1];
            for (int64_t e = g->row_ptr[u]; e < end; e++) {
                int64_t oc = g->orig_cap[e];
                int64_t v = g->to[e];
                if (oc > 0 && in_t[v] == 1) {
                    cut_cap += oc;
                    cut_edges++;
                    ch = fnv_step(ch, (u << 12) + v);
                    ch = fnv_step(ch, oc);
                }
            }
        }
    }

    int64_t st_sep = (in_t[s] == 0 && in_t[t] == 1) ? 1 : 0;
    free(in_t);
    free(q);

    CutRes cr;
    cr.ok = (st_sep && cut_cap == flow && s_nodes > 0 && s_nodes < n) ? 1 : 0;
    cr.cut_cap = cut_cap;
    cr.cut_edges = cut_edges;
    cr.s_nodes = s_nodes;
    cr.cut_hash = ch;
    return cr;
}

int main(int argc, char **argv) {
    int64_t scale = parse_cli_scale(argc, argv);
    int64_t n_inst = BASE_INSTANCES * scale;

    int64_t tot_nodes = 0;
    int64_t tot_edges = 0;
    int64_t tot_flow = 0;
    int64_t tot_cut = 0;
    int64_t tot_ok = 0;
    int64_t tot_pushes = 0;
    int64_t tot_relabels = 0;
    int64_t tot_gr = 0;
    int64_t tot_gaps = 0;
    int64_t tot_gap_nodes = 0;
    int64_t tot_cut_edges = 0;
    int64_t tot_s_nodes = 0;
    Hash64 agg_hash = hash_init();

    for (int64_t idx = 0; idx < n_inst; idx++) {
        int64_t seed0 = (19088743LL + idx * 2654435761LL) & M31;
        CsrGraph g = build_layered_600(seed0, idx);
        HlppRes hr = hlpp_solve(&g);
        CutRes cr = verify_min_cut(&g, hr.flow);

        tot_nodes += g.n;
        tot_edges += g.m_dir;
        tot_flow += hr.flow;
        tot_cut += cr.cut_cap;
        tot_ok += cr.ok;
        tot_pushes += hr.pushes;
        tot_relabels += hr.relabels;
        tot_gr += hr.global_relabels;
        tot_gaps += hr.gap_events;
        tot_gap_nodes += hr.gap_nodes;
        tot_cut_edges += cr.cut_edges;
        tot_s_nodes += cr.s_nodes;

        agg_hash = fnv_step(agg_hash, hr.flow);
        agg_hash = fnv_step(agg_hash, cr.cut_cap);
        agg_hash = fnv_step(agg_hash, cr.s_nodes);
        agg_hash = fnv_step(agg_hash, cr.cut_edges);
        agg_hash = fnv_step(agg_hash, (int64_t)cr.cut_hash.hi);
        agg_hash = fnv_step(agg_hash, (int64_t)cr.cut_hash.lo);
        agg_hash = fnv_step(agg_hash, hr.pushes);
        agg_hash = fnv_step(agg_hash, hr.relabels);
        agg_hash = fnv_step(agg_hash, hr.global_relabels);
        agg_hash = fnv_step(agg_hash, hr.gap_events);
        agg_hash = fnv_step(agg_hash, hr.gap_nodes);

        free_graph(&g);
    }

    char hex[17];
    fnv_hex(agg_hash, hex);
    printf(
        "graph_push_relabel_gap_hlpp scale=%" PRId64 " instances=%" PRId64 " nodes=%" PRId64
        " edges=%" PRId64 " max_flow=%" PRId64 " min_cut_cap=%" PRId64
        " min_cut_s_nodes=%" PRId64 " min_cut_edges=%" PRId64 " cut_check=%" PRId64 "/%" PRId64
        " pushes=%" PRId64 " relabels=%" PRId64 " global_relabels=%" PRId64
        " gap_events=%" PRId64 " gap_nodes=%" PRId64 " min_cut_checksum=%s\n",
        scale,
        n_inst,
        tot_nodes,
        tot_edges,
        tot_flow,
        tot_cut,
        tot_s_nodes,
        tot_cut_edges,
        tot_ok,
        n_inst,
        tot_pushes,
        tot_relabels,
        tot_gr,
        tot_gaps,
        tot_gap_nodes,
        hex
    );
    return 0;
}
