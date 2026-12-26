/*
 * Edmonds Blossom Maximum-Cardinality Matching on General Non-Bipartite Graphs
 * with Alternating-Tree Contraction, Expansion & Tutte-Berge Dual Verifier (C99).
 *
 * Bit-exact C99 counterpart to `graph_edmonds_blossom_match.zed`.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BASE_INSTANCES = 240,
    M31 = 2147483647,
    LCG_MUL = 1103515245,
    LCG_INC = 12345,
    SEED_BASE = 246813579,
    SEED_STRIDE = 31415927
};

static const uint64_t M32 = 4294967295ULL;
static const uint64_t FNV_INIT_HI = 3421674724ULL;
static const uint64_t FNV_INIT_LO = 2216829733ULL;

typedef struct {
    uint64_t hi;
    uint64_t lo;
} U64;

typedef struct {
    int64_t n;
    int64_t m;
    int64_t *row_ptr;
    int64_t *col_idx;
} Graph;

typedef struct {
    int64_t *match_v;
    int64_t matched_pairs;
    int64_t blossoms;
    int64_t contracted;
    int64_t aug_edges;
} BlossomResult;

typedef struct {
    int64_t dual_a;
    int64_t odd_comps;
    int64_t verify_err;
} VerifyResult;

typedef struct {
    int64_t total_verts;
    int64_t total_edges;
    int64_t total_matched;
    int64_t total_blossoms;
    int64_t total_contracted;
    int64_t total_aug_edges;
    int64_t total_dual_a;
    int64_t total_odd_comps;
    int64_t verify_err;
    U64 h;
} BenchSummary;

static int64_t lcg_next(int64_t s) {
    return ((s & M31) * (int64_t)LCG_MUL + (int64_t)LCG_INC) & M31;
}

static U64 fnv_init(void) {
    U64 h;
    h.hi = FNV_INIT_HI;
    h.lo = FNV_INIT_LO;
    return h;
}

static U64 fnv_i64(U64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; ++k) {
        uint64_t byte = (uv >> (k * 8)) & 255ULL;
        uint64_t x = h.lo ^ byte;
        uint64_t prod = x * 435ULL;
        uint64_t nh = (h.hi * 435ULL + (prod >> 32) + (x & 16777215ULL) * 256ULL) & M32;
        h.hi = nh;
        h.lo = prod & M32;
    }
    return h;
}

static void add_undir_edge(
    int64_t n,
    int64_t u,
    int64_t v,
    int64_t *seen,
    int64_t *eu,
    int64_t *ev,
    int64_t *m_out
) {
    if (u == v || u < 0 || u >= n || v < 0 || v >= n) {
        return;
    }
    int64_t a = u < v ? u : v;
    int64_t b = u < v ? v : u;
    int64_t idx = a * n + b;
    if (seen[idx] != 0) {
        return;
    }
    seen[idx] = 1;
    int64_t m = *m_out;
    eu[m] = a;
    ev[m] = b;
    *m_out = m + 1;
}

static Graph gen_graph(int64_t inst_idx) {
    int64_t n = 128 + (inst_idx % 4) * 32;
    int64_t kind = inst_idx % 3;
    int64_t s = lcg_next((SEED_BASE + inst_idx * SEED_STRIDE) & M31);

    int64_t max_edges = n * 6;
    int64_t *seen = (int64_t *)calloc((size_t)(n * n), sizeof(int64_t));
    int64_t *eu = (int64_t *)malloc((size_t)max_edges * sizeof(int64_t));
    int64_t *ev = (int64_t *)malloc((size_t)max_edges * sizeof(int64_t));
    if (!seen || !eu || !ev) {
        fprintf(stderr, "oom\n");
        exit(2);
    }

    int64_t m = 0;

    if (kind == 0) {
        /* Odd-cycle flower chains (3, 5, 7-cycles) + stems + sparse chords. */
        int64_t cur = 0;
        int64_t cyc_idx = 0;
        while (cur < n) {
            int64_t clen = 3 + (cyc_idx % 3) * 2;
            if (cur + clen > n) {
                clen = n - cur;
            }
            if (clen >= 3) {
                for (int64_t j = 0; j < clen; ++j) {
                    add_undir_edge(n, cur + j, cur + ((j + 1) % clen), seen, eu, ev, &m);
                }
            } else if (clen == 2) {
                add_undir_edge(n, cur, cur + 1, seen, eu, ev, &m);
            }
            if (cur > 0) {
                s = lcg_next(s);
                int64_t prev_anchor = (s >> 8) % cur;
                add_undir_edge(n, prev_anchor, cur, seen, eu, ev, &m);
            }
            cur += clen;
            cyc_idx += 1;
        }
        int64_t extra = n;
        for (int64_t k = 0; k < extra; ++k) {
            s = lcg_next(s);
            int64_t u = (s >> 8) % n;
            s = lcg_next(s);
            int64_t v = (s >> 8) % n;
            add_undir_edge(n, u, v, seen, eu, ev, &m);
        }
    } else if (kind == 1) {
        /* Sparse general non-bipartite random graph with embedded triangles. */
        int64_t n_tri = n / 4;
        for (int64_t t = 0; t < n_tri; ++t) {
            s = lcg_next(s);
            int64_t a = (s >> 8) % n;
            s = lcg_next(s);
            int64_t b = (s >> 8) % n;
            s = lcg_next(s);
            int64_t c = (s >> 8) % n;
            add_undir_edge(n, a, b, seen, eu, ev, &m);
            add_undir_edge(n, b, c, seen, eu, ev, &m);
            add_undir_edge(n, c, a, seen, eu, ev, &m);
        }
        int64_t extra = (n * 3) / 2;
        for (int64_t k = 0; k < extra; ++k) {
            s = lcg_next(s);
            int64_t u = (s >> 8) % n;
            s = lcg_next(s);
            int64_t v = (s >> 8) % n;
            add_undir_edge(n, u, v, seen, eu, ev, &m);
        }
    } else {
        /* Petersen-like 5-cycle + star-chord blocks + inter-block bridges. */
        int64_t blk = 0;
        while (blk + 10 <= n) {
            for (int64_t j = 0; j < 5; ++j) {
                add_undir_edge(n, blk + j, blk + ((j + 1) % 5), seen, eu, ev, &m);
                add_undir_edge(n, blk + 5 + j, blk + 5 + ((j + 2) % 5), seen, eu, ev, &m);
                add_undir_edge(n, blk + j, blk + 5 + j, seen, eu, ev, &m);
            }
            if (blk > 0) {
                s = lcg_next(s);
                int64_t a = (blk - 10) + ((s >> 8) % 10);
                s = lcg_next(s);
                int64_t b = blk + ((s >> 8) % 10);
                add_undir_edge(n, a, b, seen, eu, ev, &m);
            }
            blk += 10;
        }
        int64_t extra = n;
        for (int64_t k = 0; k < extra; ++k) {
            s = lcg_next(s);
            int64_t u = (s >> 8) % n;
            s = lcg_next(s);
            int64_t v = (s >> 8) % n;
            add_undir_edge(n, u, v, seen, eu, ev, &m);
        }
    }

    int64_t *deg = (int64_t *)calloc((size_t)n, sizeof(int64_t));
    int64_t *row_ptr = (int64_t *)malloc((size_t)(n + 1) * sizeof(int64_t));
    int64_t *cursor = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *col_idx = (int64_t *)malloc((size_t)(m * 2 > 0 ? m * 2 : 1) * sizeof(int64_t));
    if (!deg || !row_ptr || !cursor || !col_idx) {
        fprintf(stderr, "oom\n");
        exit(2);
    }

    for (int64_t i = 0; i < m; ++i) {
        deg[eu[i]] += 1;
        deg[ev[i]] += 1;
    }

    row_ptr[0] = 0;
    for (int64_t u = 0; u < n; ++u) {
        cursor[u] = row_ptr[u];
        row_ptr[u + 1] = row_ptr[u] + deg[u];
    }

    for (int64_t i = 0; i < m; ++i) {
        int64_t u = eu[i];
        int64_t v = ev[i];
        col_idx[cursor[u]] = v;
        cursor[u] += 1;
        col_idx[cursor[v]] = u;
        cursor[v] += 1;
    }

    free(seen);
    free(eu);
    free(ev);
    free(deg);
    free(cursor);

    Graph g;
    g.n = n;
    g.m = m;
    g.row_ptr = row_ptr;
    g.col_idx = col_idx;
    return g;
}

static int64_t find_lca(
    int64_t a,
    int64_t b,
    const int64_t *match_v,
    const int64_t *p,
    const int64_t *base,
    int64_t *lca_mark,
    int64_t stamp
) {
    int64_t x = a;
    for (;;) {
        x = base[x];
        lca_mark[x] = stamp;
        if (match_v[x] == -1) {
            break;
        }
        x = p[match_v[x]];
    }
    int64_t y = b;
    for (;;) {
        y = base[y];
        if (lca_mark[y] == stamp) {
            return y;
        }
        if (match_v[y] == -1) {
            return -1;
        }
        y = p[match_v[y]];
    }
}

static void mark_path(
    int64_t v,
    int64_t curbase,
    int64_t children,
    const int64_t *match_v,
    const int64_t *base,
    int64_t *p,
    int64_t *blossom_mark,
    int64_t b_stamp
) {
    while (base[v] != curbase) {
        blossom_mark[base[v]] = b_stamp;
        blossom_mark[base[match_v[v]]] = b_stamp;
        p[v] = children;
        children = match_v[v];
        v = p[match_v[v]];
    }
}

static BlossomResult run_edmonds_blossom(const Graph *g) {
    int64_t n = g->n;
    int64_t *match_v = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *p = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *base = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *used = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *q = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *lca_mark = (int64_t *)calloc((size_t)n, sizeof(int64_t));
    int64_t *blossom_mark = (int64_t *)calloc((size_t)n, sizeof(int64_t));
    if (!match_v || !p || !base || !used || !q || !lca_mark || !blossom_mark) {
        fprintf(stderr, "oom\n");
        exit(2);
    }

    for (int64_t i = 0; i < n; ++i) {
        match_v[i] = -1;
    }

    int64_t lca_stamp = 0;
    int64_t b_stamp = 0;
    int64_t matched_pairs = 0;
    int64_t blossoms = 0;
    int64_t contracted = 0;
    int64_t aug_edges = 0;

    for (int64_t root = 0; root < n; ++root) {
        if (match_v[root] != -1) {
            continue;
        }
        for (int64_t i = 0; i < n; ++i) {
            used[i] = 0;
            p[i] = -1;
            base[i] = i;
        }
        used[root] = 1;
        int64_t qh = 0;
        int64_t qt = 0;
        q[qt] = root;
        qt += 1;

        int64_t found_end = -1;
        while (qh < qt && found_end == -1) {
            int64_t v = q[qh];
            qh += 1;
            int64_t es = g->row_ptr[v];
            int64_t ee = g->row_ptr[v + 1];
            for (int64_t ei = es; ei < ee && found_end == -1; ++ei) {
                int64_t to = g->col_idx[ei];
                if (base[v] == base[to] || match_v[v] == to) {
                    continue;
                }
                if (used[to] != 0) {
                    lca_stamp += 1;
                    int64_t curbase = find_lca(v, to, match_v, p, base, lca_mark, lca_stamp);
                    b_stamp += 1;
                    mark_path(v, curbase, to, match_v, base, p, blossom_mark, b_stamp);
                    mark_path(to, curbase, v, match_v, base, p, blossom_mark, b_stamp);
                    int64_t cnt = 0;
                    for (int64_t i = 0; i < n; ++i) {
                        if (blossom_mark[base[i]] == b_stamp) {
                            base[i] = curbase;
                            cnt += 1;
                            if (used[i] == 0) {
                                used[i] = 1;
                                q[qt] = i;
                                qt += 1;
                            }
                        }
                    }
                    blossoms += 1;
                    contracted += cnt;
                } else if (p[to] == -1) {
                    p[to] = v;
                    if (match_v[to] == -1) {
                        found_end = to;
                    } else {
                        int64_t m_to = match_v[to];
                        used[m_to] = 1;
                        q[qt] = m_to;
                        qt += 1;
                    }
                }
            }
        }

        if (found_end != -1) {
            int64_t cur = found_end;
            while (cur != -1) {
                int64_t pv = p[cur];
                int64_t ppv = match_v[pv];
                match_v[cur] = pv;
                match_v[pv] = cur;
                cur = ppv;
                aug_edges += 1;
            }
            matched_pairs += 1;
        }
    }

    free(p);
    free(base);
    free(used);
    free(q);
    free(lca_mark);
    free(blossom_mark);

    BlossomResult res;
    res.match_v = match_v;
    res.matched_pairs = matched_pairs;
    res.blossoms = blossoms;
    res.contracted = contracted;
    res.aug_edges = aug_edges;
    return res;
}

static int64_t has_edge(const Graph *g, int64_t u, int64_t v) {
    int64_t es = g->row_ptr[u];
    int64_t ee = g->row_ptr[u + 1];
    for (int64_t ei = es; ei < ee; ++ei) {
        if (g->col_idx[ei] == v) {
            return 1;
        }
    }
    return 0;
}

static VerifyResult verify_tutte_berge(const Graph *g, const BlossomResult *br) {
    int64_t n = g->n;
    int64_t err = 0;

    /* 1. Primal matching validity check. */
    int64_t deg_matched = 0;
    for (int64_t u = 0; u < n; ++u) {
        int64_t mv = br->match_v[u];
        if (mv != -1) {
            if (mv < 0 || mv >= n || mv == u || br->match_v[mv] != u || has_edge(g, u, mv) == 0) {
                err += 1;
            }
            deg_matched += 1;
        }
    }
    if (deg_matched != br->matched_pairs * 2) {
        err += 1;
    }

    /* 2. Multi-source Gallai-Edmonds alternating forest from all unmatched vertices. */
    int64_t *p = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *base = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *used = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *q = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *lca_mark = (int64_t *)calloc((size_t)n, sizeof(int64_t));
    int64_t *blossom_mark = (int64_t *)calloc((size_t)n, sizeof(int64_t));
    if (!p || !base || !used || !q || !lca_mark || !blossom_mark) {
        fprintf(stderr, "oom\n");
        exit(2);
    }

    int64_t qh = 0;
    int64_t qt = 0;
    for (int64_t i = 0; i < n; ++i) {
        p[i] = -1;
        base[i] = i;
        if (br->match_v[i] == -1) {
            used[i] = 1;
            q[qt] = i;
            qt += 1;
        } else {
            used[i] = 0;
        }
    }

    int64_t lca_stamp = 0;
    int64_t b_stamp = 0;
    while (qh < qt) {
        int64_t v = q[qh];
        qh += 1;
        int64_t es = g->row_ptr[v];
        int64_t ee = g->row_ptr[v + 1];
        for (int64_t ei = es; ei < ee; ++ei) {
            int64_t to = g->col_idx[ei];
            if (base[v] == base[to] || br->match_v[v] == to) {
                continue;
            }
            if (used[to] != 0) {
                lca_stamp += 1;
                int64_t curbase = find_lca(v, to, br->match_v, p, base, lca_mark, lca_stamp);
                if (curbase == -1) {
                    err += 1;
                } else {
                    b_stamp += 1;
                    mark_path(v, curbase, to, br->match_v, base, p, blossom_mark, b_stamp);
                    mark_path(to, curbase, v, br->match_v, base, p, blossom_mark, b_stamp);
                    for (int64_t i = 0; i < n; ++i) {
                        if (blossom_mark[base[i]] == b_stamp) {
                            base[i] = curbase;
                            if (used[i] == 0) {
                                used[i] = 1;
                                q[qt] = i;
                                qt += 1;
                            }
                        }
                    }
                }
            } else if (p[to] == -1) {
                p[to] = v;
                int64_t m_to = br->match_v[to];
                if (m_to == -1) {
                    err += 1;
                } else {
                    used[m_to] = 1;
                    q[qt] = m_to;
                    qt += 1;
                }
            }
        }
    }

    /* 3. Barrier set A = {v : used[v] == 0 && p[v] != -1}; count odd components of G \ A. */
    int64_t dual_a = 0;
    int64_t *in_a = (int64_t *)calloc((size_t)n, sizeof(int64_t));
    int64_t *vis = (int64_t *)calloc((size_t)n, sizeof(int64_t));
    if (!in_a || !vis) {
        fprintf(stderr, "oom\n");
        exit(2);
    }
    for (int64_t i = 0; i < n; ++i) {
        if (used[i] == 0 && p[i] != -1) {
            in_a[i] = 1;
            dual_a += 1;
        }
    }

    int64_t odd_comps = 0;
    for (int64_t s = 0; s < n; ++s) {
        if (in_a[s] != 0 || vis[s] != 0) {
            continue;
        }
        int64_t ch = 0;
        int64_t ct = 0;
        q[ct] = s;
        ct += 1;
        vis[s] = 1;
        while (ch < ct) {
            int64_t u = q[ch];
            ch += 1;
            int64_t es = g->row_ptr[u];
            int64_t ee = g->row_ptr[u + 1];
            for (int64_t ei = es; ei < ee; ++ei) {
                int64_t w = g->col_idx[ei];
                if (in_a[w] == 0 && vis[w] == 0) {
                    vis[w] = 1;
                    q[ct] = w;
                    ct += 1;
                }
            }
        }
        if ((ct & 1) != 0) {
            odd_comps += 1;
        }
    }

    /* Tutte-Berge exact optimality equality: 2 * |M| == n - (odd_comps - |A|). */
    if (br->matched_pairs * 2 != n - (odd_comps - dual_a)) {
        err += 1;
    }

    free(p);
    free(base);
    free(used);
    free(q);
    free(lca_mark);
    free(blossom_mark);
    free(in_a);
    free(vis);

    VerifyResult vr;
    vr.dual_a = dual_a;
    vr.odd_comps = odd_comps;
    vr.verify_err = err;
    return vr;
}

static void solve_instance(int64_t inst_idx, BenchSummary *sum) {
    Graph g = gen_graph(inst_idx);
    BlossomResult br = run_edmonds_blossom(&g);
    VerifyResult vr = verify_tutte_berge(&g, &br);

    U64 h = sum->h;
    h = fnv_i64(h, g.n);
    h = fnv_i64(h, g.m);
    h = fnv_i64(h, br.matched_pairs);
    h = fnv_i64(h, br.blossoms);
    h = fnv_i64(h, br.contracted);
    h = fnv_i64(h, br.aug_edges);
    h = fnv_i64(h, vr.dual_a);
    h = fnv_i64(h, vr.odd_comps);
    for (int64_t u = 0; u < g.n; ++u) {
        h = fnv_i64(h, br.match_v[u] + 1);
    }

    sum->total_verts += g.n;
    sum->total_edges += g.m;
    sum->total_matched += br.matched_pairs;
    sum->total_blossoms += br.blossoms;
    sum->total_contracted += br.contracted;
    sum->total_aug_edges += br.aug_edges;
    sum->total_dual_a += vr.dual_a;
    sum->total_odd_comps += vr.odd_comps;
    sum->verify_err += vr.verify_err;
    sum->h = h;

    free(g.row_ptr);
    free(g.col_idx);
    free(br.match_v);
}

static int64_t parse_pos_int(const char *s) {
    if (!s || !s[0]) {
        return 0;
    }
    int64_t acc = 0;
    for (size_t i = 0; s[i] != '\0'; ++i) {
        if (s[i] < '0' || s[i] > '9') {
            return 0;
        }
        if (acc > 1000000) {
            return 0;
        }
        acc = acc * 10 + (int64_t)(s[i] - '0');
    }
    return (acc > 0 && acc <= 1000000) ? acc : 0;
}

static int64_t parse_scale(int argc, char **argv) {
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            int64_t v = parse_pos_int(argv[i + 1]);
            return v > 0 ? v : 1;
        }
    }
    if (argc > 1) {
        int64_t v = parse_pos_int(argv[1]);
        if (v > 0) {
            return v;
        }
    }
    return 1;
}

int main(int argc, char **argv) {
    int64_t scale = parse_scale(argc, argv);
    int64_t total_instances = (int64_t)BASE_INSTANCES * scale;

    BenchSummary sum;
    memset(&sum, 0, sizeof(sum));
    sum.h = fnv_init();

    for (int64_t i = 0; i < total_instances; ++i) {
        solve_instance(i, &sum);
    }

    U64 hf = sum.h;
    hf = fnv_i64(hf, total_instances);
    hf = fnv_i64(hf, sum.total_verts);
    hf = fnv_i64(hf, sum.total_edges);
    hf = fnv_i64(hf, sum.total_matched);
    hf = fnv_i64(hf, sum.total_blossoms);
    hf = fnv_i64(hf, sum.total_contracted);
    hf = fnv_i64(hf, sum.total_aug_edges);
    hf = fnv_i64(hf, sum.total_dual_a);
    hf = fnv_i64(hf, sum.total_odd_comps);

    int64_t ok = (sum.verify_err == 0 && sum.total_matched > 0 && sum.total_blossoms > 0) ? 1 : 0;

    printf(
        "graph_edmonds_blossom_match scale=%" PRId64 " instances=%" PRId64
        " verts=%" PRId64 " edges=%" PRId64 " matched=%" PRId64
        " blossoms=%" PRId64 " contracted=%" PRId64 " aug_edges=%" PRId64
        " dual_a=%" PRId64 " odd_comps=%" PRId64 " ok=%" PRId64
        " checksum=%08" PRIx32 "%08" PRIx32 "\n",
        scale,
        total_instances,
        sum.total_verts,
        sum.total_edges,
        sum.total_matched,
        sum.total_blossoms,
        sum.total_contracted,
        sum.total_aug_edges,
        sum.total_dual_a,
        sum.total_odd_comps,
        ok,
        (uint32_t)hf.hi,
        (uint32_t)hf.lo
    );

    return ok ? 0 : 1;
}
