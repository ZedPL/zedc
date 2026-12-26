/*
 * Dinic's Maximum Flow on Deterministic Dense Layered Capacity Networks (C99).
 *
 * Builds deterministic dense layered capacity networks with choke layers, skip-layer
 * express arcs, intra-layer lateral redistribution arcs, and sparse back-pressure arcs
 * in a contiguous CSR residual graph (`row_ptr`, `to`, `rev`, `cap`, `orig_cap`).
 * Runs multi-phase Dinic's algorithm (BFS level graphs + iterative DFS blocking flow
 * pushes with current-arc pointers and dead-end pruning), verifies exact max-flow /
 * min-cut duality and flow conservation on every instance, and prints a single-line
 * deterministic summary with a 64-bit FNV-1a checksum.
 *
 * Bit-exact parity with Pure Zed (`graph_dinic_maxflow_layered.zed`).
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define FLOW_INF 1000000000000LL
#define INSTS_PER_SCALE 48
#define LAYER_COUNT 10
#define LAYER_WIDTH 24
#define FWD_FANOUT 8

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
} CsrFlowGraph;

typedef struct {
    int64_t flow;
    int64_t phases;
    int64_t paths;
    int64_t pushed_arcs;
} DinicRes;

typedef struct {
    int64_t ok;
    int64_t cut_cap;
    int64_t cut_edges;
    int64_t s_nodes;
} CutRes;

static int64_t min_i64(int64_t a, int64_t b) {
    return a < b ? a : b;
}

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static Hash64 fnv_init(void) {
    Hash64 h;
    h.hi = 3421674724U;
    h.lo = 2216829733U;
    return h;
}

static Hash64 fnv_step(Hash64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    uint64_t xlo = (uint64_t)(h.lo ^ (uint32_t)(uv & 0xFFFFFFFFULL));
    uint64_t xhi = (uint64_t)(h.hi ^ (uint32_t)((uv >> 32) & 0xFFFFFFFFULL));
    uint64_t plo = xlo * 435ULL;
    Hash64 out;
    out.hi = (uint32_t)((xhi * 435ULL + xlo * 256ULL + (plo >> 32)) & 0xFFFFFFFFULL);
    out.lo = (uint32_t)(plo & 0xFFFFFFFFULL);
    return out;
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || s[0] == '\0') {
        return def_val;
    }
    int64_t acc = 0;
    for (size_t i = 0; s[i] != '\0'; ++i) {
        unsigned char c = (unsigned char)s[i];
        if (c < '0' || c > '9') {
            return def_val;
        }
        int64_t next = acc * 10 + (int64_t)(c - '0');
        if (next > 1000000) {
            return def_val;
        }
        acc = next;
    }
    return acc > 0 ? acc : def_val;
}

static int64_t parse_cli_scale(int argc, char **argv) {
    int64_t scale = 1;
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            scale = parse_pos_int(argv[i + 1], 1);
            break;
        }
        if (argv[i][0] != '-') {
            scale = parse_pos_int(argv[i], 1);
            break;
        }
    }
    if (scale < 1) {
        scale = 1;
    }
    return scale;
}

static void push_raw_edge(
    int64_t *eu,
    int64_t *ev,
    int64_t *ec,
    int64_t *deg,
    int64_t *m_dir,
    int64_t u,
    int64_t v,
    int64_t c
) {
    int64_t idx = *m_dir;
    eu[idx] = u;
    ev[idx] = v;
    ec[idx] = c;
    deg[u] += 1;
    deg[v] += 1;
    *m_dir = idx + 1;
}

static CsrFlowGraph build_dense_layered_csr(int64_t layers, int64_t width, int64_t seed0) {
    int64_t n = 2 + layers * width;
    int64_t max_dir = 2 * width + layers * width * (FWD_FANOUT + 5) + 64;
    int64_t *eu = (int64_t *)malloc((size_t)max_dir * sizeof(int64_t));
    int64_t *ev = (int64_t *)malloc((size_t)max_dir * sizeof(int64_t));
    int64_t *ec = (int64_t *)malloc((size_t)max_dir * sizeof(int64_t));
    int64_t *deg = (int64_t *)calloc((size_t)n, sizeof(int64_t));
    if (!eu || !ev || !ec || !deg) {
        fprintf(stderr, "allocation failed\n");
        exit(1);
    }

    int64_t m_dir = 0;
    int64_t rng = seed0;

    for (int64_t i = 0; i < width; ++i) {
        rng = lcg_next(rng);
        push_raw_edge(eu, ev, ec, deg, &m_dir, 0, 1 + i, 80 + (rng % 171));
        rng = lcg_next(rng);
        push_raw_edge(
            eu, ev, ec, deg, &m_dir, 1 + (layers - 1) * width + i, n - 1, 80 + (rng % 171)
        );
    }

    for (int64_t l = 0; l < layers; ++l) {
        int64_t base = 1 + l * width;
        int64_t is_choke = (l == 3 || l == 6) ? 1 : 0;
        for (int64_t i = 0; i < width; ++i) {
            int64_t u = base + i;
            if (l + 1 < layers) {
                int64_t nb = 1 + (l + 1) * width;
                for (int64_t k = 0; k < 4; ++k) {
                    int64_t dst = (i + k * 5 + (l % 3)) % width;
                    rng = lcg_next(rng);
                    int64_t cap = is_choke ? (6 + (rng % 25)) : (15 + (rng % 61));
                    push_raw_edge(eu, ev, ec, deg, &m_dir, u, nb + dst, cap);
                }
                for (int64_t k = 0; k < 4; ++k) {
                    rng = lcg_next(rng);
                    int64_t dst = (i + 1 + (rng % (width - 1))) % width;
                    rng = lcg_next(rng);
                    int64_t cap = is_choke ? (4 + (rng % 19)) : (10 + (rng % 45));
                    push_raw_edge(eu, ev, ec, deg, &m_dir, u, nb + dst, cap);
                }
            }
            if (l + 2 < layers && ((i + l) % 2) == 0) {
                int64_t sb = 1 + (l + 2) * width;
                rng = lcg_next(rng);
                push_raw_edge(eu, ev, ec, deg, &m_dir, u, sb + ((i + 3) % width), 5 + (rng % 21));
                rng = lcg_next(rng);
                int64_t s_dst = rng % width;
                rng = lcg_next(rng);
                push_raw_edge(eu, ev, ec, deg, &m_dir, u, sb + s_dst, 4 + (rng % 17));
            }
            rng = lcg_next(rng);
            push_raw_edge(eu, ev, ec, deg, &m_dir, u, base + ((i + 1) % width), 8 + (rng % 29));
            rng = lcg_next(rng);
            push_raw_edge(eu, ev, ec, deg, &m_dir, u, base + ((i + 7) % width), 4 + (rng % 17));
            if (l > 0 && ((i * 3 + l) % 5) == 0) {
                int64_t pb = 1 + (l - 1) * width;
                rng = lcg_next(rng);
                push_raw_edge(eu, ev, ec, deg, &m_dir, u, pb + ((i + 2) % width), 3 + (rng % 15));
            }
        }
    }

    int64_t m_arcs = m_dir * 2;
    int64_t *row_ptr = (int64_t *)malloc((size_t)(n + 1) * sizeof(int64_t));
    int64_t *cursor = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *to = (int64_t *)malloc((size_t)m_arcs * sizeof(int64_t));
    int64_t *rev = (int64_t *)malloc((size_t)m_arcs * sizeof(int64_t));
    int64_t *cap = (int64_t *)malloc((size_t)m_arcs * sizeof(int64_t));
    int64_t *orig_cap = (int64_t *)malloc((size_t)m_arcs * sizeof(int64_t));
    if (!row_ptr || !cursor || !to || !rev || !cap || !orig_cap) {
        fprintf(stderr, "allocation failed\n");
        exit(1);
    }

    int64_t acc = 0;
    for (int64_t i = 0; i < n; ++i) {
        row_ptr[i] = acc;
        cursor[i] = acc;
        acc += deg[i];
    }
    row_ptr[n] = acc;

    for (int64_t e = 0; e < m_dir; ++e) {
        int64_t u = eu[e];
        int64_t v = ev[e];
        int64_t c = ec[e];
        int64_t pu = cursor[u];
        cursor[u] = pu + 1;
        int64_t pv = cursor[v];
        cursor[v] = pv + 1;
        to[pu] = v;
        rev[pu] = pv;
        cap[pu] = c;
        orig_cap[pu] = c;
        to[pv] = u;
        rev[pv] = pu;
        cap[pv] = 0;
        orig_cap[pv] = 0;
    }

    free(eu);
    free(ev);
    free(ec);
    free(deg);
    free(cursor);

    CsrFlowGraph g;
    g.n = n;
    g.m_dir = m_dir;
    g.m_arcs = m_arcs;
    g.s = 0;
    g.t = n - 1;
    g.row_ptr = row_ptr;
    g.to = to;
    g.rev = rev;
    g.cap = cap;
    g.orig_cap = orig_cap;
    return g;
}

static void free_csr_flow_graph(CsrFlowGraph *g) {
    free(g->row_ptr);
    free(g->to);
    free(g->rev);
    free(g->cap);
    free(g->orig_cap);
}

static int64_t dinic_bfs(const CsrFlowGraph *g, int64_t *lvl, int64_t *q) {
    for (int64_t i = 0; i < g->n; ++i) {
        lvl[i] = -1;
    }
    lvl[g->s] = 0;
    q[0] = g->s;
    int64_t qh = 0;
    int64_t qt = 1;
    while (qh < qt) {
        int64_t u = q[qh++];
        int64_t lu = lvl[u] + 1;
        int64_t start = g->row_ptr[u];
        int64_t end = g->row_ptr[u + 1];
        for (int64_t e = start; e < end; ++e) {
            int64_t v = g->to[e];
            if (g->cap[e] > 0 && lvl[v] < 0) {
                lvl[v] = lu;
                q[qt++] = v;
            }
        }
    }
    return lvl[g->t];
}

static DinicRes dinic_solve(CsrFlowGraph *g) {
    int64_t n = g->n;
    int64_t *lvl = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *q = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *ptr = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *stk_u = (int64_t *)malloc((size_t)(n + 1) * sizeof(int64_t));
    int64_t *stk_e = (int64_t *)malloc((size_t)(n + 1) * sizeof(int64_t));
    int64_t *stk_b = (int64_t *)malloc((size_t)(n + 1) * sizeof(int64_t));
    if (!lvl || !q || !ptr || !stk_u || !stk_e || !stk_b) {
        fprintf(stderr, "allocation failed\n");
        exit(1);
    }

    int64_t flow = 0;
    int64_t phases = 0;
    int64_t paths = 0;
    int64_t pushed_arcs = 0;

    while (dinic_bfs(g, lvl, q) >= 0) {
        phases += 1;
        for (int64_t i = 0; i < n; ++i) {
            ptr[i] = g->row_ptr[i];
        }
        stk_u[0] = g->s;
        stk_e[0] = -1;
        stk_b[0] = FLOW_INF;
        int64_t top = 0;
        while (top >= 0) {
            int64_t u = stk_u[top];
            if (u == g->t) {
                int64_t bn = stk_b[top];
                int64_t ret_top = top;
                for (int64_t k = top; k >= 1; --k) {
                    int64_t e = stk_e[k];
                    int64_t re = g->rev[e];
                    int64_t nc = g->cap[e] - bn;
                    g->cap[e] = nc;
                    g->cap[re] += bn;
                    stk_b[k] -= bn;
                    if (nc == 0) {
                        ret_top = k - 1;
                    }
                }
                flow += bn;
                paths += 1;
                pushed_arcs += top;
                top = ret_top;
            } else {
                int64_t e = ptr[u];
                int64_t end = g->row_ptr[u + 1];
                int64_t lu = lvl[u] + 1;
                while (e < end && (g->cap[e] <= 0 || lvl[g->to[e]] != lu)) {
                    e += 1;
                }
                ptr[u] = e;
                if (e < end) {
                    int64_t v = g->to[e];
                    int64_t nb = min_i64(stk_b[top], g->cap[e]);
                    top += 1;
                    stk_u[top] = v;
                    stk_e[top] = e;
                    stk_b[top] = nb;
                } else {
                    lvl[u] = -1;
                    top -= 1;
                    if (top >= 0) {
                        int64_t pu = stk_u[top];
                        if (ptr[pu] < g->row_ptr[pu + 1]) {
                            ptr[pu] += 1;
                        }
                    }
                }
            }
        }
    }

    free(lvl);
    free(q);
    free(ptr);
    free(stk_u);
    free(stk_e);
    free(stk_b);

    DinicRes res;
    res.flow = flow;
    res.phases = phases;
    res.paths = paths;
    res.pushed_arcs = pushed_arcs;
    return res;
}

static CutRes verify_min_cut(const CsrFlowGraph *g, int64_t max_flow) {
    int64_t n = g->n;
    int64_t *lvl = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *q = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *bal = (int64_t *)calloc((size_t)n, sizeof(int64_t));
    if (!lvl || !q || !bal) {
        fprintf(stderr, "allocation failed\n");
        exit(1);
    }

    int64_t t_lvl = dinic_bfs(g, lvl, q);
    int64_t s_nodes = 0;
    for (int64_t i = 0; i < n; ++i) {
        if (lvl[i] >= 0) {
            s_nodes += 1;
        }
    }

    int64_t cut_cap = 0;
    int64_t cut_edges = 0;
    int64_t cap_err = 0;
    int64_t cut_err = 0;

    for (int64_t e = 0; e < g->m_arcs; ++e) {
        int64_t oc = g->orig_cap[e];
        if (oc > 0) {
            int64_t re = g->rev[e];
            int64_t u = g->to[re];
            int64_t v = g->to[e];
            int64_t rc_fwd = g->cap[e];
            int64_t rc_rev = g->cap[re];
            int ru = lvl[u] >= 0;
            int rv = lvl[v] >= 0;
            bal[u] += rc_rev;
            bal[v] -= rc_rev;
            if (rc_fwd < 0 || rc_rev < 0 || rc_fwd + rc_rev != oc) {
                cap_err += 1;
            }
            if (ru && !rv) {
                cut_cap += oc;
                cut_edges += 1;
                if (rc_fwd != 0) {
                    cut_err += 1;
                }
            }
            if (!ru && rv && rc_rev != 0) {
                cut_err += 1;
            }
        }
    }

    int64_t cons_err = 0;
    for (int64_t i = 0; i < n; ++i) {
        int64_t exp_b = (i == g->s) ? max_flow : ((i == g->t) ? -max_flow : 0);
        if (bal[i] != exp_b) {
            cons_err += 1;
        }
    }

    int64_t ok = (lvl[g->s] == 0 && t_lvl < 0 && cut_cap == max_flow && cap_err == 0
                  && cut_err == 0 && cons_err == 0)
                     ? 1
                     : 0;

    free(lvl);
    free(q);
    free(bal);

    CutRes cr;
    cr.ok = ok;
    cr.cut_cap = cut_cap;
    cr.cut_edges = cut_edges;
    cr.s_nodes = s_nodes;
    return cr;
}

static Hash64 hash_instance(Hash64 h, const CsrFlowGraph *g, DinicRes dr, CutRes cr) {
    h = fnv_step(h, dr.flow);
    h = fnv_step(h, cr.cut_cap);
    h = fnv_step(h, dr.phases);
    h = fnv_step(h, dr.paths);
    h = fnv_step(h, dr.pushed_arcs);
    h = fnv_step(h, cr.cut_edges);
    h = fnv_step(h, cr.s_nodes);
    h = fnv_step(h, cr.ok);
    for (int64_t e = 0; e < g->m_arcs; e += 8) {
        h = fnv_step(h, g->cap[e]);
    }
    return h;
}

int main(int argc, char **argv) {
    int64_t scale = parse_cli_scale(argc, argv);
    int64_t n_inst = scale * INSTS_PER_SCALE;
    int64_t tot_nodes = 0;
    int64_t tot_edges = 0;
    int64_t tot_flow = 0;
    int64_t tot_cut = 0;
    int64_t tot_ok = 0;
    int64_t tot_phases = 0;
    int64_t tot_paths = 0;
    int64_t tot_pushed = 0;
    int64_t tot_cut_edges = 0;
    int64_t tot_s_nodes = 0;
    Hash64 h = fnv_init();

    for (int64_t idx = 0; idx < n_inst; ++idx) {
        int64_t seed0 = (193847561LL + idx * 2654435761LL) & 2147483647LL;
        CsrFlowGraph g = build_dense_layered_csr(LAYER_COUNT, LAYER_WIDTH, seed0);
        DinicRes dr = dinic_solve(&g);
        CutRes cr = verify_min_cut(&g, dr.flow);
        tot_nodes += g.n;
        tot_edges += g.m_dir;
        tot_flow += dr.flow;
        tot_cut += cr.cut_cap;
        tot_ok += cr.ok;
        tot_phases += dr.phases;
        tot_paths += dr.paths;
        tot_pushed += dr.pushed_arcs;
        tot_cut_edges += cr.cut_edges;
        tot_s_nodes += cr.s_nodes;
        h = hash_instance(h, &g, dr, cr);
        free_csr_flow_graph(&g);
    }

    printf(
        "graph_dinic_maxflow_layered scale=%" PRId64 " instances=%" PRId64 " nodes=%" PRId64
        " edges=%" PRId64 " total_max_flow=%" PRId64 " total_cut_cap=%" PRId64
        " min_cut_s_nodes=%" PRId64 " cut_edges=%" PRId64 " cut_check=%" PRId64 "/%" PRId64
        " bfs_phases=%" PRId64 " aug_paths=%" PRId64 " pushed_arcs=%" PRId64
        " fnv64=%08" PRIx32 "%08" PRIx32 "\n",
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
        tot_phases,
        tot_paths,
        tot_pushed,
        h.hi,
        h.lo
    );
    return 0;
}
