/*
 * Highest-Label Preflow-Push (HLPP) Maximum Flow with Global Relabeling & Gap Heuristic (C99).
 *
 * Builds deterministic dense layered capacity networks with choke layers, skip-layer express
 * arcs, intra-layer lateral redistribution arcs, and sparse backward arcs in a contiguous CSR
 * residual graph (`row_ptr`, `to`, `rev`, `cap`, `orig_cap`). Runs Highest-Label Preflow-Push
 * (HLPP) with current-arc pointers, height-bucketed active lists, gap relabeling, and periodic
 * two-stage global relabeling (reverse BFS from sink `t` then source `s`), verifies exact
 * max-flow / min-cut duality and flow conservation on every instance, and prints a single-line
 * deterministic summary with a 64-bit FNV-1a checksum.
 *
 * Bit-exact parity with Pure Zed (`graph_push_relabel_hlpp.zed`).
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define INSTS_PER_SCALE 48
#define LAYER_COUNT 12
#define LAYER_WIDTH 32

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

static CsrFlowGraph build_layered_csr(int64_t layers, int64_t width, int64_t seed0) {
    int64_t n = 2 + layers * width;
    int64_t max_dir = 2 * width + layers * width * 10 + 64;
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
        push_raw_edge(eu, ev, ec, deg, &m_dir, 0, 1 + i, 120 + (rng % 241));
        rng = lcg_next(rng);
        push_raw_edge(
            eu, ev, ec, deg, &m_dir, 1 + (layers - 1) * width + i, n - 1, 120 + (rng % 241)
        );
    }

    for (int64_t l = 0; l < layers; ++l) {
        int64_t base = 1 + l * width;
        int64_t is_choke = (l == 2 || l == 5 || l == 8) ? 1 : 0;
        for (int64_t i = 0; i < width; ++i) {
            int64_t u = base + i;
            if (l + 1 < layers) {
                int64_t nb = 1 + (l + 1) * width;
                for (int64_t k = 0; k < 3; ++k) {
                    int64_t dst = (i + k * 5 + (l % 3)) % width;
                    rng = lcg_next(rng);
                    int64_t cap = is_choke ? (5 + (rng % 23)) : (18 + (rng % 67));
                    push_raw_edge(eu, ev, ec, deg, &m_dir, u, nb + dst, cap);
                }
                for (int64_t k = 0; k < 3; ++k) {
                    rng = lcg_next(rng);
                    int64_t dst = (i + 1 + (rng % (width - 1))) % width;
                    rng = lcg_next(rng);
                    int64_t cap = is_choke ? (4 + (rng % 17)) : (12 + (rng % 49));
                    push_raw_edge(eu, ev, ec, deg, &m_dir, u, nb + dst, cap);
                }
            }
            if (l + 2 < layers && ((i + l) % 2) == 0) {
                int64_t sb = 1 + (l + 2) * width;
                rng = lcg_next(rng);
                push_raw_edge(eu, ev, ec, deg, &m_dir, u, sb + ((i + 3) % width), 6 + (rng % 21));
            }
            rng = lcg_next(rng);
            push_raw_edge(eu, ev, ec, deg, &m_dir, u, base + ((i + 1) % width), 9 + (rng % 27));
            rng = lcg_next(rng);
            push_raw_edge(eu, ev, ec, deg, &m_dir, u, base + ((i + 5) % width), 5 + (rng % 19));
            if (l > 0 && ((i * 3 + l) % 4) == 0) {
                int64_t pb = 1 + (l - 1) * width;
                rng = lcg_next(rng);
                push_raw_edge(eu, ev, ec, deg, &m_dir, u, pb + ((i + 2) % width), 4 + (rng % 15));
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

static int64_t global_relabel(
    const CsrFlowGraph *g,
    int64_t *height,
    int64_t *count,
    int64_t *cur,
    const int64_t *excess,
    int64_t *b_head,
    int64_t *b_next,
    int64_t *q
) {
    int64_t n = g->n;
    int64_t s = g->s;
    int64_t t = g->t;
    int64_t h_lim = 2 * n;

    for (int64_t i = 0; i < n; ++i) {
        height[i] = h_lim;
        cur[i] = g->row_ptr[i];
        b_next[i] = -1;
    }
    for (int64_t i = 0; i <= h_lim; ++i) {
        count[i] = 0;
    }
    for (int64_t i = 0; i < h_lim; ++i) {
        b_head[i] = -1;
    }

    height[t] = 0;
    int64_t qh = 0;
    int64_t qt = 0;
    q[qt++] = t;
    while (qh < qt) {
        int64_t v = q[qh++];
        int64_t hv = height[v];
        int64_t start = g->row_ptr[v];
        int64_t end = g->row_ptr[v + 1];
        for (int64_t e = start; e < end; ++e) {
            int64_t u = g->to[e];
            int64_t re = g->rev[e];
            if (u != s && height[u] == h_lim && g->cap[re] > 0) {
                height[u] = hv + 1;
                q[qt++] = u;
            }
        }
    }

    height[s] = n;
    qh = 0;
    qt = 0;
    q[qt++] = s;
    while (qh < qt) {
        int64_t v = q[qh++];
        int64_t hv = height[v];
        int64_t start = g->row_ptr[v];
        int64_t end = g->row_ptr[v + 1];
        for (int64_t e = start; e < end; ++e) {
            int64_t u = g->to[e];
            int64_t re = g->rev[e];
            if (u != t && height[u] == h_lim && g->cap[re] > 0) {
                height[u] = hv + 1;
                q[qt++] = u;
            }
        }
    }

    int64_t max_h = -1;
    for (int64_t v = 0; v < n; ++v) {
        int64_t hv = height[v];
        count[hv] += 1;
        if (v != s && v != t && excess[v] > 0 && hv < h_lim) {
            b_next[v] = b_head[hv];
            b_head[hv] = v;
            if (hv > max_h) {
                max_h = hv;
            }
        }
    }
    return max_h;
}

static HlppRes hlpp_solve(CsrFlowGraph *g) {
    int64_t n = g->n;
    int64_t s = g->s;
    int64_t t = g->t;
    int64_t h_lim = 2 * n;

    int64_t *height = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *excess = (int64_t *)calloc((size_t)n, sizeof(int64_t));
    int64_t *cur = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *count = (int64_t *)calloc((size_t)(h_lim + 1), sizeof(int64_t));
    int64_t *b_head = (int64_t *)malloc((size_t)h_lim * sizeof(int64_t));
    int64_t *b_next = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *q = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    if (!height || !excess || !cur || !count || !b_head || !b_next || !q) {
        fprintf(stderr, "allocation failed\n");
        exit(1);
    }

    int64_t pushes = 0;
    int64_t relabels = 0;
    int64_t global_relabels = 0;
    int64_t gap_events = 0;
    int64_t gap_nodes = 0;

    for (int64_t e = g->row_ptr[s]; e < g->row_ptr[s + 1]; ++e) {
        int64_t c = g->cap[e];
        if (c > 0) {
            int64_t v = g->to[e];
            int64_t re = g->rev[e];
            g->cap[e] = 0;
            g->cap[re] += c;
            excess[v] += c;
            excess[s] -= c;
            pushes += 1;
        }
    }

    int64_t max_h = global_relabel(g, height, count, cur, excess, b_head, b_next, q);
    global_relabels += 1;
    int64_t relabels_since_gr = 0;
    int64_t gr_threshold = 2 * n;

    while (max_h >= 0) {
        while (max_h >= 0 && b_head[max_h] < 0) {
            max_h -= 1;
        }
        if (max_h < 0) {
            break;
        }

        int64_t u = b_head[max_h];
        b_head[max_h] = b_next[u];
        b_next[u] = -1;

        int64_t end = g->row_ptr[u + 1];
        int64_t e = cur[u];
        int64_t hu = height[u];
        while (excess[u] > 0 && e < end) {
            int64_t c = g->cap[e];
            int64_t v = g->to[e];
            if (c > 0 && hu == height[v] + 1) {
                int64_t delta = min_i64(excess[u], c);
                int64_t re = g->rev[e];
                g->cap[e] = c - delta;
                g->cap[re] += delta;
                excess[u] -= delta;
                int64_t prev_ex = excess[v];
                excess[v] = prev_ex + delta;
                pushes += 1;
                if (v != s && v != t && prev_ex == 0 && height[v] < h_lim) {
                    int64_t hv = height[v];
                    b_next[v] = b_head[hv];
                    b_head[hv] = v;
                    if (hv > max_h) {
                        max_h = hv;
                    }
                }
                if (c == delta) {
                    e += 1;
                }
            } else {
                e += 1;
            }
        }
        cur[u] = e;

        if (excess[u] > 0) {
            int64_t old_h = height[u];
            int64_t min_h = h_lim;
            for (int64_t a = g->row_ptr[u]; a < end; ++a) {
                if (g->cap[a] > 0) {
                    int64_t hv = height[g->to[a]];
                    if (hv < min_h) {
                        min_h = hv;
                    }
                }
            }
            int64_t new_h = (min_h + 1 < h_lim) ? (min_h + 1) : h_lim;
            count[old_h] -= 1;
            height[u] = new_h;
            count[new_h] += 1;
            cur[u] = g->row_ptr[u];
            relabels += 1;
            relabels_since_gr += 1;

            if (old_h > 0 && old_h < n && count[old_h] == 0) {
                gap_events += 1;
                int64_t raised = 0;
                for (int64_t v = 0; v < n; ++v) {
                    if (v != s && v != t && height[v] > old_h && height[v] < n) {
                        count[height[v]] -= 1;
                        height[v] = n + 1;
                        count[n + 1] += 1;
                        cur[v] = g->row_ptr[v];
                        raised += 1;
                    }
                }
                gap_nodes += raised;
                for (int64_t h = old_h + 1; h < n; ++h) {
                    int64_t node = b_head[h];
                    b_head[h] = -1;
                    while (node >= 0) {
                        int64_t nxt = b_next[node];
                        b_next[node] = b_head[n + 1];
                        b_head[n + 1] = node;
                        if (n + 1 > max_h) {
                            max_h = n + 1;
                        }
                        node = nxt;
                    }
                }
            }

            if (height[u] < h_lim) {
                int64_t hu2 = height[u];
                b_next[u] = b_head[hu2];
                b_head[hu2] = u;
                if (hu2 > max_h) {
                    max_h = hu2;
                }
            }

            if (relabels_since_gr >= gr_threshold) {
                max_h = global_relabel(g, height, count, cur, excess, b_head, b_next, q);
                global_relabels += 1;
                relabels_since_gr = 0;
            }
        }
    }

    int64_t max_flow = excess[t];

    free(height);
    free(excess);
    free(cur);
    free(count);
    free(b_head);
    free(b_next);
    free(q);

    HlppRes res;
    res.flow = max_flow;
    res.pushes = pushes;
    res.relabels = relabels;
    res.global_relabels = global_relabels;
    res.gap_events = gap_events;
    res.gap_nodes = gap_nodes;
    return res;
}

static CutRes verify_min_cut(const CsrFlowGraph *g, int64_t max_flow) {
    int64_t n = g->n;
    int64_t *vis = (int64_t *)calloc((size_t)n, sizeof(int64_t));
    int64_t *q = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *bal = (int64_t *)calloc((size_t)n, sizeof(int64_t));
    if (!vis || !q || !bal) {
        fprintf(stderr, "allocation failed\n");
        exit(1);
    }

    int64_t qh = 0;
    int64_t qt = 0;
    vis[g->s] = 1;
    q[qt++] = g->s;
    while (qh < qt) {
        int64_t u = q[qh++];
        for (int64_t e = g->row_ptr[u]; e < g->row_ptr[u + 1]; ++e) {
            int64_t v = g->to[e];
            if (g->cap[e] > 0 && vis[v] == 0) {
                vis[v] = 1;
                q[qt++] = v;
            }
        }
    }

    int64_t s_nodes = qt;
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
            int64_t ru = vis[u];
            int64_t rv = vis[v];
            bal[u] += rc_rev;
            bal[v] -= rc_rev;
            if (rc_fwd < 0 || rc_rev < 0 || rc_fwd + rc_rev != oc) {
                cap_err += 1;
            }
            if (ru != 0 && rv == 0) {
                cut_cap += oc;
                cut_edges += 1;
                if (rc_fwd != 0) {
                    cut_err += 1;
                }
            } else if (ru == 0 && rv != 0) {
                if (rc_rev != 0) {
                    cut_err += 1;
                }
            }
        }
    }

    int64_t cons_err = 0;
    for (int64_t i = 0; i < n; ++i) {
        int64_t exp_b = (i == g->s) ? max_flow : (i == g->t ? -max_flow : 0);
        if (bal[i] != exp_b) {
            cons_err += 1;
        }
    }

    int64_t ok = (vis[g->s] == 1 && vis[g->t] == 0 && cut_cap == max_flow && cap_err == 0 &&
                  cut_err == 0 && cons_err == 0)
                     ? 1
                     : 0;

    free(vis);
    free(q);
    free(bal);

    CutRes cr;
    cr.ok = ok;
    cr.cut_cap = cut_cap;
    cr.cut_edges = cut_edges;
    cr.s_nodes = s_nodes;
    return cr;
}

static Hash64 hash_instance(Hash64 h, const CsrFlowGraph *g, HlppRes hr, CutRes cr) {
    h = fnv_step(h, hr.flow);
    h = fnv_step(h, cr.cut_cap);
    h = fnv_step(h, hr.pushes);
    h = fnv_step(h, hr.relabels);
    h = fnv_step(h, hr.global_relabels);
    h = fnv_step(h, hr.gap_events);
    h = fnv_step(h, hr.gap_nodes);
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
    int64_t tot_pushes = 0;
    int64_t tot_relabels = 0;
    int64_t tot_gr = 0;
    int64_t tot_gaps = 0;
    int64_t tot_gap_nodes = 0;
    int64_t tot_cut_edges = 0;
    int64_t tot_s_nodes = 0;
    Hash64 h = fnv_init();

    for (int64_t idx = 0; idx < n_inst; ++idx) {
        int64_t seed0 = (271828183LL + idx * 2654435761LL) & 2147483647LL;
        CsrFlowGraph g = build_layered_csr(LAYER_COUNT, LAYER_WIDTH, seed0);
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
        h = hash_instance(h, &g, hr, cr);
        free_csr_flow_graph(&g);
    }

    printf(
        "graph_push_relabel_hlpp scale=%" PRId64 " instances=%" PRId64 " nodes=%" PRId64
        " edges=%" PRId64 " total_max_flow=%" PRId64 " total_cut_cap=%" PRId64
        " min_cut_s_nodes=%" PRId64 " cut_edges=%" PRId64 " cut_check=%" PRId64 "/%" PRId64
        " pushes=%" PRId64 " relabels=%" PRId64 " global_relabels=%" PRId64
        " gap_events=%" PRId64 " gap_nodes=%" PRId64 " fnv64=%08" PRIx32 "%08" PRIx32 "\n",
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
        h.hi,
        h.lo
    );
    return 0;
}
