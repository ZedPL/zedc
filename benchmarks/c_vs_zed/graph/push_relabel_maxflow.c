/*
 * Deterministic Goldberg-Tarjan Highest-Label Push-Relabel Maximum Flow Benchmark (C99).
 *
 * Deterministically generates layered + random-shortcut capacitated flow networks in CSR
 * format with explicit reverse-edge pointers, runs Phase 1 Highest-Label Preflow-Push with
 * current-arc pointers, gap relabeling, and periodic BFS global relabeling, converts the
 * maximum preflow to an exact flow in Phase 2, verifies strict flow conservation and
 * residual S-T min-cut == max-flow equality, and prints deterministic checksums.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define INSTS_PER_SCALE 32
#define LAYER_COUNT 16
#define LAYER_WIDTH 24
#define SHORTCUT_EDGES 768
#define GR_WORK_MULT 4
#define LCG_MASK 2147483647LL
#define LCG_MUL 1103515245LL
#define LCG_INC 12345LL
#define FNV_OFFSET 0xcbf29ce484222325ULL
#define FNV_PRIME 1099511628211ULL

typedef struct {
    int64_t n;
    int64_t m;
    int64_t s;
    int64_t t;
    int64_t *head;
    int64_t *to;
    int64_t *rev;
    int64_t *cap;
    int64_t *orig_cap;
} CsrGraph;

typedef struct {
    int64_t flow;
    int64_t pushes;
    int64_t relabels;
    int64_t gaps;
    int64_t global_relabels;
} PrRes;

typedef struct {
    int64_t ok;
    int64_t cut_cap;
    int64_t cut_edges;
    int64_t s_nodes;
} CutRes;

static int64_t lcg_next(int64_t s) {
    return ((s & LCG_MASK) * LCG_MUL + LCG_INC) & LCG_MASK;
}

static int64_t min_i64(int64_t a, int64_t b) {
    return (a < b) ? a : b;
}

static uint64_t fnv_u32(uint64_t h, uint32_t v) {
    for (int k = 0; k < 4; k++) {
        h ^= (uint64_t)((v >> (k * 8)) & 255U);
        h *= FNV_PRIME;
    }
    return h;
}

static uint64_t fnv_i64(uint64_t h, int64_t x) {
    uint64_t u = (uint64_t)x;
    h = fnv_u32(h, (uint32_t)(u & 0xffffffffULL));
    return fnv_u32(h, (uint32_t)((u >> 32) & 0xffffffffULL));
}

static int64_t parse_pos_int(const char *s, int64_t fallback) {
    if (s == NULL || s[0] == '\0') {
        return fallback;
    }
    int64_t acc = 0;
    int64_t saw = 0;
    for (int64_t i = 0; s[i] != '\0'; i++) {
        unsigned char c = (unsigned char)s[i];
        if (c >= '0' && c <= '9') {
            acc = acc * 10 + (int64_t)(c - '0');
            saw = 1;
        } else {
            break;
        }
    }
    return (saw && acc > 0) ? acc : fallback;
}

static void build_csr_network(
    CsrGraph *g,
    int64_t layers,
    int64_t width,
    int64_t shortcuts,
    int64_t seed0,
    int64_t *eu,
    int64_t *ev,
    int64_t *ecap,
    int64_t *pos
) {
    int64_t n = 2 + layers * width;
    int64_t s = 0;
    int64_t t = n - 1;
    int64_t seed = seed0;
    int64_t ec = 0;

    /* Source to layer 0 and partial bypass into layer 1 */
    for (int64_t j = 0; j < width; j++) {
        seed = lcg_next(seed);
        eu[ec] = s;
        ev[ec] = 1 + j;
        ecap[ec] = 48 + (seed % 145);
        ec++;
    }
    for (int64_t j = 0; j < width; j += 3) {
        seed = lcg_next(seed);
        eu[ec] = s;
        ev[ec] = 1 + width + j;
        ecap[ec] = 20 + (seed % 65);
        ec++;
    }

    /* Inter-layer forward bands + random neighbor + intra-layer ring */
    for (int64_t l = 0; l < layers; l++) {
        int64_t base = 1 + l * width;
        for (int64_t j = 0; j < width; j++) {
            int64_t u = base + j;
            int64_t nxt_ring = base + ((j + 1) % width);
            seed = lcg_next(seed);
            eu[ec] = u;
            ev[ec] = nxt_ring;
            ecap[ec] = 6 + (seed % 29);
            ec++;

            if (l + 1 < layers) {
                int64_t nbase = 1 + (l + 1) * width;
                for (int64_t d = 0; d < 2; d++) {
                    seed = lcg_next(seed);
                    eu[ec] = u;
                    ev[ec] = nbase + ((j + d) % width);
                    ecap[ec] = 14 + (seed % 61);
                    ec++;
                }
                seed = lcg_next(seed);
                int64_t rj = seed % width;
                seed = lcg_next(seed);
                eu[ec] = u;
                ev[ec] = nbase + rj;
                ecap[ec] = 8 + (seed % 49);
                ec++;
            }
        }
    }

    /* Layer layers-1 and partial bypass from layers-2 to sink */
    int64_t last_base = 1 + (layers - 1) * width;
    for (int64_t j = 0; j < width; j++) {
        seed = lcg_next(seed);
        eu[ec] = last_base + j;
        ev[ec] = t;
        ecap[ec] = 48 + (seed % 145);
        ec++;
    }
    int64_t prev_base = 1 + (layers - 2) * width;
    for (int64_t j = 0; j < width; j += 3) {
        seed = lcg_next(seed);
        eu[ec] = prev_base + j;
        ev[ec] = t;
        ecap[ec] = 20 + (seed % 65);
        ec++;
    }

    /* Deterministic random-shortcut edges (forward skips + occasional backward edges) */
    for (int64_t k = 0; k < shortcuts; k++) {
        seed = lcg_next(seed);
        int64_t l1 = seed % layers;
        seed = lcg_next(seed);
        int64_t j1 = seed % width;
        seed = lcg_next(seed);
        int64_t span = 2 + (seed % 4);
        seed = lcg_next(seed);
        int64_t l2 = ((k & 7) == 0) ? (l1 - (1 + (seed % 3))) : (l1 + span);
        if (l2 < 0) {
            l2 = 0;
        }
        if (l2 >= layers) {
            l2 = layers - 1;
        }
        seed = lcg_next(seed);
        int64_t j2 = seed % width;
        int64_t u = 1 + l1 * width + j1;
        int64_t v = 1 + l2 * width + j2;
        if (u == v) {
            v = 1 + l2 * width + ((j2 + 1) % width);
        }
        seed = lcg_next(seed);
        eu[ec] = u;
        ev[ec] = v;
        ecap[ec] = 5 + (seed % 43);
        ec++;
    }

    int64_t m = ec * 2;
    g->n = n;
    g->m = m;
    g->s = s;
    g->t = t;
    g->head = (int64_t *)malloc((size_t)(n + 1) * sizeof(int64_t));
    g->to = (int64_t *)malloc((size_t)m * sizeof(int64_t));
    g->rev = (int64_t *)malloc((size_t)m * sizeof(int64_t));
    g->cap = (int64_t *)malloc((size_t)m * sizeof(int64_t));
    g->orig_cap = (int64_t *)malloc((size_t)m * sizeof(int64_t));

    for (int64_t i = 0; i <= n; i++) {
        g->head[i] = 0;
    }
    for (int64_t k = 0; k < ec; k++) {
        g->head[eu[k] + 1]++;
        g->head[ev[k] + 1]++;
    }
    for (int64_t i = 0; i < n; i++) {
        g->head[i + 1] += g->head[i];
        pos[i] = g->head[i];
    }
    for (int64_t k = 0; k < ec; k++) {
        int64_t u = eu[k];
        int64_t v = ev[k];
        int64_t c = ecap[k];
        int64_t pf = pos[u]++;
        int64_t pr = pos[v]++;
        g->to[pf] = v;
        g->rev[pf] = pr;
        g->cap[pf] = c;
        g->orig_cap[pf] = c;
        g->to[pr] = u;
        g->rev[pr] = pf;
        g->cap[pr] = 0;
        g->orig_cap[pr] = 0;
    }
}

static void free_csr_graph(CsrGraph *g) {
    free(g->head);
    free(g->to);
    free(g->rev);
    free(g->cap);
    free(g->orig_cap);
}

static int64_t global_relabel(
    const CsrGraph *g,
    int64_t *height,
    int64_t *count,
    int64_t *cur,
    int64_t *bhead,
    int64_t *bnext,
    int64_t *q,
    const int64_t *excess
) {
    int64_t n = g->n;
    int64_t s = g->s;
    int64_t t = g->t;
    for (int64_t i = 0; i < n; i++) {
        height[i] = n;
        count[i] = 0;
        bhead[i] = -1;
    }
    count[n] = 0;
    height[t] = 0;
    q[0] = t;
    int64_t qh = 0;
    int64_t qt = 1;
    while (qh < qt) {
        int64_t v = q[qh++];
        int64_t nv = height[v] + 1;
        int64_t e0 = g->head[v];
        int64_t e1 = g->head[v + 1];
        for (int64_t e = e0; e < e1; e++) {
            int64_t u = g->to[e];
            if (u != s && height[u] == n && g->cap[g->rev[e]] > 0) {
                height[u] = nv;
                q[qt++] = u;
            }
        }
    }
    int64_t max_h = -1;
    for (int64_t v = 0; v < n; v++) {
        int64_t hv = height[v];
        count[hv]++;
        cur[v] = g->head[v];
        if (v != s && v != t && hv < n && excess[v] > 0) {
            bnext[v] = bhead[hv];
            bhead[hv] = v;
            if (hv > max_h) {
                max_h = hv;
            }
        }
    }
    return max_h;
}

static void phase2_return_excess(
    CsrGraph *g,
    int64_t *height,
    int64_t *cur,
    int64_t *excess,
    int64_t *q,
    int64_t *in_q
) {
    int64_t n = g->n;
    int64_t s = g->s;
    int64_t t = g->t;
    for (int64_t i = 0; i < n; i++) {
        height[i] = n;
        in_q[i] = 0;
        cur[i] = g->head[i];
    }
    height[s] = 0;
    q[0] = s;
    int64_t qh = 0;
    int64_t qt = 1;
    while (qh < qt) {
        int64_t v = q[qh++];
        int64_t nv = height[v] + 1;
        for (int64_t e = g->head[v]; e < g->head[v + 1]; e++) {
            int64_t u = g->to[e];
            int64_t re = g->rev[e];
            if (u != t && height[u] == n && g->orig_cap[re] == 0 && g->cap[re] > 0) {
                height[u] = nv;
                q[qt++] = u;
            }
        }
    }

    int64_t head_q = 0;
    int64_t tail_q = 0;
    int64_t qlen = 0;
    for (int64_t v = 0; v < n; v++) {
        if (v != s && v != t && excess[v] > 0) {
            q[tail_q] = v;
            tail_q = (tail_q + 1 == n) ? 0 : (tail_q + 1);
            qlen++;
            in_q[v] = 1;
        }
    }

    while (qlen > 0) {
        int64_t u = q[head_q];
        head_q = (head_q + 1 == n) ? 0 : (head_q + 1);
        qlen--;
        in_q[u] = 0;
        while (excess[u] > 0) {
            int64_t e = cur[u];
            int64_t e1 = g->head[u + 1];
            while (e < e1 && excess[u] > 0) {
                int64_t v = g->to[e];
                if (g->orig_cap[e] == 0 && g->cap[e] > 0 && v != t && height[u] == height[v] + 1) {
                    int64_t delta = min_i64(excess[u], g->cap[e]);
                    g->cap[e] -= delta;
                    g->cap[g->rev[e]] += delta;
                    excess[u] -= delta;
                    excess[v] += delta;
                    if (v != s && v != t && in_q[v] == 0) {
                        q[tail_q] = v;
                        tail_q = (tail_q + 1 == n) ? 0 : (tail_q + 1);
                        qlen++;
                        in_q[v] = 1;
                    }
                    if (excess[u] == 0) {
                        break;
                    }
                }
                e++;
            }
            cur[u] = e;
            if (excess[u] > 0) {
                int64_t min_h = 2 * n;
                for (int64_t ee = g->head[u]; ee < e1; ee++) {
                    int64_t v = g->to[ee];
                    if (g->orig_cap[ee] == 0 && g->cap[ee] > 0 && v != t) {
                        int64_t cand = height[v] + 1;
                        if (cand < min_h) {
                            min_h = cand;
                        }
                    }
                }
                height[u] = min_h;
                cur[u] = g->head[u];
            }
        }
    }
}

static PrRes push_relabel_solve(
    CsrGraph *g,
    int64_t *height,
    int64_t *count,
    int64_t *cur,
    int64_t *excess,
    int64_t *bhead,
    int64_t *bnext,
    int64_t *q,
    int64_t *in_q
) {
    int64_t n = g->n;
    int64_t s = g->s;
    int64_t t = g->t;
    int64_t pushes = 0;
    int64_t relabels = 0;
    int64_t gaps = 0;
    int64_t global_relabels = 0;

    for (int64_t i = 0; i < n; i++) {
        excess[i] = 0;
        bnext[i] = -1;
    }

    /* Saturate all outgoing edges from source s */
    for (int64_t e = g->head[s]; e < g->head[s + 1]; e++) {
        int64_t c = g->cap[e];
        if (c > 0) {
            int64_t v = g->to[e];
            g->cap[e] = 0;
            g->cap[g->rev[e]] += c;
            excess[s] -= c;
            excess[v] += c;
            pushes++;
        }
    }

    int64_t max_h = global_relabel(g, height, count, cur, bhead, bnext, q, excess);
    global_relabels++;
    int64_t work = 0;
    int64_t gr_thresh = GR_WORK_MULT * n;

    while (max_h >= 0) {
        int64_t u = bhead[max_h];
        if (u < 0) {
            max_h--;
            continue;
        }
        bhead[max_h] = bnext[u];
        bnext[u] = -1;
        if (height[u] != max_h || excess[u] <= 0) {
            continue;
        }

        int64_t e = cur[u];
        int64_t e1 = g->head[u + 1];
        int64_t hu = height[u];
        while (e < e1 && excess[u] > 0) {
            int64_t v = g->to[e];
            if (g->cap[e] > 0 && hu == height[v] + 1) {
                int64_t delta = min_i64(excess[u], g->cap[e]);
                int64_t prev_ex = excess[v];
                g->cap[e] -= delta;
                g->cap[g->rev[e]] += delta;
                excess[u] -= delta;
                excess[v] = prev_ex + delta;
                pushes++;
                if (prev_ex == 0 && v != s && v != t && height[v] < n) {
                    int64_t hv = height[v];
                    bnext[v] = bhead[hv];
                    bhead[hv] = v;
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
            for (int64_t ee = g->head[u]; ee < e1; ee++) {
                if (g->cap[ee] > 0) {
                    int64_t cand = height[g->to[ee]] + 1;
                    if (cand < min_h) {
                        min_h = cand;
                    }
                }
            }
            count[old_h]--;
            relabels++;
            work += (e1 - g->head[u]) + 1;

            if (count[old_h] == 0 && old_h > 0 && old_h < n) {
                gaps++;
                for (int64_t w = 0; w < n; w++) {
                    if (w != s && w != t && height[w] > old_h && height[w] < n) {
                        count[height[w]]--;
                        height[w] = n;
                        count[n]++;
                    }
                }
                min_h = n;
            }

            height[u] = min_h;
            count[min_h]++;
            cur[u] = g->head[u];

            if (min_h < n) {
                bnext[u] = bhead[min_h];
                bhead[min_h] = u;
                if (min_h > max_h) {
                    max_h = min_h;
                }
            }

            if (work >= gr_thresh) {
                max_h = global_relabel(g, height, count, cur, bhead, bnext, q, excess);
                global_relabels++;
                work = 0;
            }
        }
    }

    int64_t max_flow = excess[t];
    phase2_return_excess(g, height, cur, excess, q, in_q);

    PrRes res = {max_flow, pushes, relabels, gaps, global_relabels};
    return res;
}

static CutRes verify_flow_and_min_cut(
    const CsrGraph *g,
    int64_t max_flow,
    int64_t *vis,
    int64_t *q,
    int64_t *bal
) {
    int64_t n = g->n;
    int64_t s = g->s;
    int64_t t = g->t;
    for (int64_t i = 0; i < n; i++) {
        vis[i] = 0;
        bal[i] = 0;
    }

    vis[s] = 1;
    q[0] = s;
    int64_t qh = 0;
    int64_t qt = 1;
    while (qh < qt) {
        int64_t u = q[qh++];
        for (int64_t e = g->head[u]; e < g->head[u + 1]; e++) {
            int64_t v = g->to[e];
            if (vis[v] == 0 && g->cap[e] > 0) {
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

    for (int64_t u = 0; u < n; u++) {
        for (int64_t e = g->head[u]; e < g->head[u + 1]; e++) {
            int64_t oc = g->orig_cap[e];
            if (oc > 0) {
                int64_t v = g->to[e];
                int64_t rc_fwd = g->cap[e];
                int64_t rc_rev = g->cap[g->rev[e]];
                int64_t fl = oc - rc_fwd;
                if (rc_fwd < 0 || rc_rev < 0 || rc_fwd + rc_rev != oc || fl != rc_rev) {
                    cap_err++;
                }
                bal[u] += fl;
                bal[v] -= fl;
                if (vis[u] != 0 && vis[v] == 0) {
                    cut_cap += oc;
                    cut_edges++;
                    if (rc_fwd != 0) {
                        cut_err++;
                    }
                } else if (vis[u] == 0 && vis[v] != 0) {
                    if (rc_rev != 0) {
                        cut_err++;
                    }
                }
            }
        }
    }

    int64_t cons_err = 0;
    for (int64_t i = 0; i < n; i++) {
        int64_t exp_b = (i == s) ? max_flow : ((i == t) ? -max_flow : 0);
        if (bal[i] != exp_b) {
            cons_err++;
        }
    }

    int64_t ok = (vis[s] == 1 && vis[t] == 0 && cut_cap == max_flow && cap_err == 0 && cut_err == 0
                  && cons_err == 0)
                     ? 1
                     : 0;
    CutRes r = {ok, cut_cap, cut_edges, s_nodes};
    return r;
}

int main(int argc, char **argv) {
    int64_t scale = ((argc > 1) ? parse_pos_int(argv[1], 1) : 1) & 1048575LL;
    int64_t n_inst = scale * INSTS_PER_SCALE;
    int64_t max_n = 2 + LAYER_COUNT * LAYER_WIDTH;
    int64_t max_dir_edges = LAYER_WIDTH * 4 + LAYER_COUNT * LAYER_WIDTH * 4 + SHORTCUT_EDGES + 64;

    int64_t *eu = (int64_t *)malloc((size_t)max_dir_edges * sizeof(int64_t));
    int64_t *ev = (int64_t *)malloc((size_t)max_dir_edges * sizeof(int64_t));
    int64_t *ecap = (int64_t *)malloc((size_t)max_dir_edges * sizeof(int64_t));
    int64_t *pos = (int64_t *)malloc((size_t)max_n * sizeof(int64_t));
    int64_t *height = (int64_t *)malloc((size_t)max_n * sizeof(int64_t));
    int64_t *count = (int64_t *)malloc((size_t)(max_n + 1) * sizeof(int64_t));
    int64_t *cur = (int64_t *)malloc((size_t)max_n * sizeof(int64_t));
    int64_t *excess = (int64_t *)malloc((size_t)max_n * sizeof(int64_t));
    int64_t *bhead = (int64_t *)malloc((size_t)max_n * sizeof(int64_t));
    int64_t *bnext = (int64_t *)malloc((size_t)max_n * sizeof(int64_t));
    int64_t *q = (int64_t *)malloc((size_t)max_n * sizeof(int64_t));
    int64_t *in_q = (int64_t *)malloc((size_t)max_n * sizeof(int64_t));
    int64_t *bal = (int64_t *)malloc((size_t)max_n * sizeof(int64_t));

    int64_t tot_flow = 0;
    int64_t tot_cut = 0;
    int64_t tot_ok = 0;
    int64_t tot_pushes = 0;
    int64_t tot_relabels = 0;
    int64_t tot_gaps = 0;
    int64_t tot_gr = 0;
    int64_t tot_cut_edges = 0;
    int64_t tot_s_nodes = 0;
    int64_t tot_nodes = 0;
    int64_t tot_edges = 0;
    uint64_t h = FNV_OFFSET;

    for (int64_t idx = 0; idx < n_inst; idx++) {
        int64_t seed0 = (246813579LL + idx * 2654435761LL) & LCG_MASK;
        CsrGraph g;
        build_csr_network(&g, LAYER_COUNT, LAYER_WIDTH, SHORTCUT_EDGES, seed0, eu, ev, ecap, pos);
        PrRes pr = push_relabel_solve(&g, height, count, cur, excess, bhead, bnext, q, in_q);
        CutRes cr = verify_flow_and_min_cut(&g, pr.flow, height, q, bal);

        tot_flow += pr.flow;
        tot_cut += cr.cut_cap;
        tot_ok += cr.ok;
        tot_pushes += pr.pushes;
        tot_relabels += pr.relabels;
        tot_gaps += pr.gaps;
        tot_gr += pr.global_relabels;
        tot_cut_edges += cr.cut_edges;
        tot_s_nodes += cr.s_nodes;
        tot_nodes += g.n;
        tot_edges += g.m / 2;

        h = fnv_i64(h, pr.flow);
        h = fnv_i64(h, cr.cut_cap);
        h = fnv_i64(h, pr.pushes);
        h = fnv_i64(h, pr.relabels);
        h = fnv_i64(h, pr.gaps);
        h = fnv_i64(h, pr.global_relabels);
        h = fnv_i64(h, cr.cut_edges);
        h = fnv_i64(h, cr.s_nodes);
        h = fnv_i64(h, cr.ok);
        for (int64_t e = 0; e < g.m; e += 8) {
            h = fnv_i64(h, g.cap[e]);
        }
        free_csr_graph(&g);
    }

    printf("push_relabel_maxflow scale=%" PRId64 " instances=%" PRId64 " nodes=%" PRId64
           " edges=%" PRId64 " total_max_flow=%" PRId64 " total_cut_cap=%" PRId64
           " min_cut_s_nodes=%" PRId64 " cut_edges=%" PRId64 " verify=%" PRId64 "/%" PRId64
           " pushes=%" PRId64 " relabels=%" PRId64 " gaps=%" PRId64 " global_relabels=%" PRId64
           " fnv64=%016" PRIx64 "\n",
           scale, n_inst, tot_nodes, tot_edges, tot_flow, tot_cut, tot_s_nodes, tot_cut_edges,
           tot_ok, n_inst, tot_pushes, tot_relabels, tot_gaps, tot_gr, h);

    free(eu);
    free(ev);
    free(ecap);
    free(pos);
    free(height);
    free(count);
    free(cur);
    free(excess);
    free(bhead);
    free(bnext);
    free(q);
    free(in_q);
    free(bal);
    return 0;
}
