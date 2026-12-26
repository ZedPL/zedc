/*
 * GraphBLAS Algebraic Sparse-Matrix CSR Semiring Benchmark:
 * Direction-Optimizing Push/Pull BFS over Boolean (OR, AND) Semiring +
 * Masked Triangle Counting C = (U * U^T) .* U over (+, *) Semiring (C99).
 *
 * Inspired by Breandan Considine's algebraic graph-computation paradigm and the
 * GraphBLAS C API / LAGraph algorithms. Builds deterministic R-MAT power-law
 * CSR graphs (~32k nodes, ~250k undirected edges per scale instance), runs:
 *   1. Multi-root level-synchronous push/pull BFS over the Boolean (OR, AND)
 *      semiring with complement-mask visited filtering and Beamer direction
 *      switching (sparse push vxm vs. dense short-circuiting pull mxv), plus
 *      exact BFS distance-metric edge verification.
 *   2. Degree-ordered upper-triangular DAG orientation U (Chiba-Nishizeki /
 *      Sandia DODG) and masked triangle counting C = (U * U^T) .* U over the
 *      arithmetic (+, *) semiring via sorted two-pointer merge intersection,
 *      cross-checked against Gustavson marker-array masked accumulation.
 *
 * Bit-exact parity with Pure Zed (`graph_graphblas_semiring_bfs_tc.zed`).
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define RMAT_BITS 15
#define BASE_NODES 32768
#define RAW_EDGES 307200
#define BFS_ROOTS 4
#define PULL_ALPHA 14
#define VERIFY_ROWS 512

#define LCG_MASK 2147483647LL
#define U32_MASK 4294967295ULL

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

typedef struct {
    int64_t n;
    int64_t m_undir;
    int64_t m_dir;
    int64_t max_deg;
    int64_t *row_ptr;
    int64_t *col_idx;
    int64_t *deg;
} CsrGraph;

typedef struct {
    int64_t n;
    int64_t m_dir;
    int64_t max_udeg;
    int64_t *u_ptr;
    int64_t *u_idx;
} UpperCsr;

typedef struct {
    int64_t visited;
    int64_t max_depth;
    int64_t push_steps;
    int64_t pull_steps;
    int64_t edges_scanned;
    int64_t inv_ok;
    Hash64 h;
} BfsRes;

typedef struct {
    int64_t tri_total;
    int64_t tri_edges;
    int64_t max_edge_tri;
    int64_t merge_steps;
    int64_t wedges;
    int64_t cc_ppm;
    int64_t verify_ok;
    Hash64 h;
} TcRes;

static int64_t lcg_next(int64_t s) {
    return ((s & LCG_MASK) * 1103515245LL + 12345LL) & LCG_MASK;
}

static Hash64 fnv_init(void) {
    Hash64 h;
    h.hi = 3421674724U;
    h.lo = 2216829733U;
    return h;
}

static Hash64 fnv_step(Hash64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    uint64_t xlo = (uint64_t)(h.lo ^ (uint32_t)(uv & U32_MASK));
    uint64_t xhi = (uint64_t)(h.hi ^ (uint32_t)((uv >> 32) & U32_MASK));
    uint64_t plo = xlo * 435ULL;
    Hash64 out;
    out.hi = (uint32_t)((xhi * 435ULL + xlo * 256ULL + (plo >> 32)) & U32_MASK);
    out.lo = (uint32_t)(plo & U32_MASK);
    return out;
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (s == NULL || s[0] == '\0') {
        return def_val;
    }
    int64_t acc = 0;
    for (size_t i = 0; s[i] != '\0'; ++i) {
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
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            int64_t v = parse_pos_int(argv[i + 1], 1);
            return v < 1 ? 1 : v;
        }
        if (argv[i][0] != '-') {
            int64_t v = parse_pos_int(argv[i], 1);
            return v < 1 ? 1 : v;
        }
    }
    return 1;
}

static void sort_slice(int64_t *a, int64_t lo, int64_t hi) {
    int64_t len = hi - lo;
    if (len <= 1) {
        return;
    }
    int64_t gap = 1;
    while (gap < len / 3) {
        gap = gap * 3 + 1;
    }
    while (gap >= 1) {
        for (int64_t i = lo + gap; i < hi; ++i) {
            int64_t key = a[i];
            int64_t j = i;
            while (j >= lo + gap && a[j - gap] > key) {
                a[j] = a[j - gap];
                j -= gap;
            }
            a[j] = key;
        }
        gap /= 3;
    }
}

static CsrGraph build_rmat_csr(int64_t n, int64_t raw_edges, int64_t seed0) {
    int64_t mask = n - 1;
    int64_t *eu = (int64_t *)malloc((size_t)raw_edges * sizeof(int64_t));
    int64_t *ev = (int64_t *)malloc((size_t)raw_edges * sizeof(int64_t));
    int64_t *raw_deg = (int64_t *)calloc((size_t)n, sizeof(int64_t));
    int64_t rng = seed0 & LCG_MASK;
    int64_t kept = 0;

    for (int64_t e = 0; e < raw_edges; ++e) {
        int64_t u = 0;
        int64_t v = 0;
        int64_t word = 0;
        for (int64_t bit = 0; bit < RMAT_BITS; ++bit) {
            if ((bit & 3) == 0) {
                rng = lcg_next(rng);
                word = rng;
            } else {
                word >>= 7;
            }
            int64_t p = word & 127;
            int64_t step = 1LL << bit;
            if (p < 73) {
                /* quadrant (0, 0) */
            } else if (p < 97) {
                v += step;
            } else if (p < 121) {
                u += step;
            } else {
                u += step;
                v += step;
            }
        }
        int64_t pu = (u * 1103515245LL + 12345LL) & mask;
        int64_t pv = (v * 1103515245LL + 12345LL) & mask;
        if (pu != pv) {
            eu[kept] = pu;
            ev[kept] = pv;
            raw_deg[pu] += 1;
            raw_deg[pv] += 1;
            kept += 1;
        }
    }

    int64_t *raw_ptr = (int64_t *)malloc((size_t)(n + 1) * sizeof(int64_t));
    int64_t *cursor = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t total_raw = 0;
    for (int64_t i = 0; i < n; ++i) {
        raw_ptr[i] = total_raw;
        cursor[i] = total_raw;
        total_raw += raw_deg[i];
    }
    raw_ptr[n] = total_raw;

    int64_t *raw_col = (int64_t *)malloc((size_t)(total_raw > 0 ? total_raw : 1) * sizeof(int64_t));
    for (int64_t e = 0; e < kept; ++e) {
        int64_t u = eu[e];
        int64_t v = ev[e];
        raw_col[cursor[u]++] = v;
        raw_col[cursor[v]++] = u;
    }
    free(eu);
    free(ev);
    free(raw_deg);
    free(cursor);

    int64_t *row_ptr = (int64_t *)malloc((size_t)(n + 1) * sizeof(int64_t));
    int64_t *deg = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t m_dir = 0;
    int64_t max_deg = 0;

    for (int64_t u = 0; u < n; ++u) {
        int64_t lo = raw_ptr[u];
        int64_t hi = raw_ptr[u + 1];
        sort_slice(raw_col, lo, hi);
        row_ptr[u] = m_dir;
        int64_t prev = -1;
        int64_t d = 0;
        for (int64_t k = lo; k < hi; ++k) {
            int64_t w = raw_col[k];
            if (w != prev) {
                raw_col[m_dir] = w;
                m_dir += 1;
                d += 1;
                prev = w;
            }
        }
        deg[u] = d;
        if (d > max_deg) {
            max_deg = d;
        }
    }
    row_ptr[n] = m_dir;
    free(raw_ptr);

    int64_t *col_idx = (int64_t *)malloc((size_t)(m_dir > 0 ? m_dir : 1) * sizeof(int64_t));
    if (m_dir > 0) {
        memcpy(col_idx, raw_col, (size_t)m_dir * sizeof(int64_t));
    }
    free(raw_col);

    CsrGraph g;
    g.n = n;
    g.m_undir = m_dir / 2;
    g.m_dir = m_dir;
    g.max_deg = max_deg;
    g.row_ptr = row_ptr;
    g.col_idx = col_idx;
    g.deg = deg;
    return g;
}

static void free_csr_graph(CsrGraph *g) {
    free(g->row_ptr);
    free(g->col_idx);
    free(g->deg);
}

static BfsRes run_semiring_bfs_root(const CsrGraph *g, int64_t root, Hash64 h0) {
    int64_t n = g->n;
    int64_t *level = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *in_front = (int64_t *)calloc((size_t)n, sizeof(int64_t));
    int64_t *in_next = (int64_t *)calloc((size_t)n, sizeof(int64_t));
    int64_t *frontier = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *next_front = (int64_t *)malloc((size_t)n * sizeof(int64_t));

    for (int64_t i = 0; i < n; ++i) {
        level[i] = -1;
    }

    level[root] = 0;
    in_front[root] = 1;
    frontier[0] = root;
    int64_t f_len = 1;
    int64_t mf = g->deg[root];
    int64_t mu = g->m_dir - mf;
    int64_t visited = 1;
    int64_t depth = 0;
    int64_t push_steps = 0;
    int64_t pull_steps = 0;
    int64_t edges_scanned = 0;

    while (f_len > 0) {
        int64_t nf_len = 0;
        int64_t next_mf = 0;

        if (mf * PULL_ALPHA > mu) {
            /* Dense masked pull mxv over Boolean (OR, AND) semiring */
            pull_steps += 1;
            for (int64_t w = 0; w < n; ++w) {
                if (level[w] == -1) {
                    int64_t lo = g->row_ptr[w];
                    int64_t hi = g->row_ptr[w + 1];
                    for (int64_t k = lo; k < hi; ++k) {
                        edges_scanned += 1;
                        int64_t u = g->col_idx[k];
                        if (in_front[u] != 0) {
                            level[w] = depth + 1;
                            in_next[w] = 1;
                            next_front[nf_len++] = w;
                            next_mf += g->deg[w];
                            break;
                        }
                    }
                }
            }
        } else {
            /* Sparse masked push vxm over Boolean (OR, AND) semiring */
            push_steps += 1;
            for (int64_t fi = 0; fi < f_len; ++fi) {
                int64_t u = frontier[fi];
                int64_t lo = g->row_ptr[u];
                int64_t hi = g->row_ptr[u + 1];
                for (int64_t k = lo; k < hi; ++k) {
                    edges_scanned += 1;
                    int64_t w = g->col_idx[k];
                    if (level[w] == -1) {
                        level[w] = depth + 1;
                        in_next[w] = 1;
                        next_front[nf_len++] = w;
                        next_mf += g->deg[w];
                    }
                }
            }
        }

        /* Clear old frontier bitmap */
        for (int64_t fi = 0; fi < f_len; ++fi) {
            in_front[frontier[fi]] = 0;
        }
        /* Swap frontier buffers */
        int64_t *tmp_f = frontier;
        frontier = next_front;
        next_front = tmp_f;

        int64_t *tmp_in = in_front;
        in_front = in_next;
        in_next = tmp_in;

        f_len = nf_len;
        mf = next_mf;
        mu -= next_mf;
        if (f_len > 0) {
            visited += f_len;
            depth += 1;
        }
    }

    /* Verify exact BFS shortest-path level invariants across all edges */
    int64_t inv_ok = (level[root] == 0) ? 1 : 0;
    for (int64_t u = 0; u < n && inv_ok == 1; ++u) {
        int64_t lu = level[u];
        if (lu >= 0) {
            int64_t lo = g->row_ptr[u];
            int64_t hi = g->row_ptr[u + 1];
            for (int64_t k = lo; k < hi; ++k) {
                int64_t lw = level[g->col_idx[k]];
                int64_t diff = lu - lw;
                if (lw < 0 || diff < -1 || diff > 1) {
                    inv_ok = 0;
                    break;
                }
            }
        }
    }

    Hash64 h = h0;
    h = fnv_step(h, root);
    h = fnv_step(h, visited);
    h = fnv_step(h, depth);
    h = fnv_step(h, push_steps);
    h = fnv_step(h, pull_steps);
    for (int64_t i = 0; i < n; i += 16) {
        h = fnv_step(h, level[i]);
    }

    free(level);
    free(in_front);
    free(in_next);
    free(frontier);
    free(next_front);

    BfsRes res;
    res.visited = visited;
    res.max_depth = depth;
    res.push_steps = push_steps;
    res.pull_steps = pull_steps;
    res.edges_scanned = edges_scanned;
    res.inv_ok = inv_ok;
    res.h = h;
    return res;
}

static UpperCsr build_upper_dodg(const CsrGraph *g) {
    int64_t n = g->n;
    int64_t *u_ptr = (int64_t *)malloc((size_t)(n + 1) * sizeof(int64_t));
    int64_t *u_idx = (int64_t *)malloc((size_t)(g->m_undir > 0 ? g->m_undir : 1) * sizeof(int64_t));
    int64_t pos = 0;
    int64_t max_udeg = 0;

    for (int64_t u = 0; u < n; ++u) {
        u_ptr[u] = pos;
        int64_t du = g->deg[u];
        int64_t lo = g->row_ptr[u];
        int64_t hi = g->row_ptr[u + 1];
        for (int64_t k = lo; k < hi; ++k) {
            int64_t v = g->col_idx[k];
            int64_t dv = g->deg[v];
            if (du < dv || (du == dv && u < v)) {
                u_idx[pos++] = v;
            }
        }
        int64_t ud = pos - u_ptr[u];
        if (ud > max_udeg) {
            max_udeg = ud;
        }
    }
    u_ptr[n] = pos;

    UpperCsr uc;
    uc.n = n;
    uc.m_dir = pos;
    uc.max_udeg = max_udeg;
    uc.u_ptr = u_ptr;
    uc.u_idx = u_idx;
    return uc;
}

static void free_upper_csr(UpperCsr *uc) {
    free(uc->u_ptr);
    free(uc->u_idx);
}

static TcRes run_masked_triangle_count(const CsrGraph *g, const UpperCsr *uc, Hash64 h0) {
    int64_t n = uc->n;
    int64_t tri_total = 0;
    int64_t tri_edges = 0;
    int64_t max_edge_tri = 0;
    int64_t merge_steps = 0;
    int64_t *row_tri = (int64_t *)calloc((size_t)VERIFY_ROWS, sizeof(int64_t));
    Hash64 h = h0;

    /* Masked C = (U * U^T) .* U over (+, *) semiring via sorted two-pointer merge */
    for (int64_t u = 0; u < n; ++u) {
        int64_t u_lo = uc->u_ptr[u];
        int64_t u_hi = uc->u_ptr[u + 1];
        int64_t u_tri = 0;
        for (int64_t e = u_lo; e < u_hi; ++e) {
            int64_t v = uc->u_idx[e];
            int64_t v_lo = uc->u_ptr[v];
            int64_t v_hi = uc->u_ptr[v + 1];
            int64_t i = u_lo;
            int64_t j = v_lo;
            int64_t c = 0;
            while (i < u_hi && j < v_hi) {
                merge_steps += 1;
                int64_t wu = uc->u_idx[i];
                int64_t wv = uc->u_idx[j];
                if (wu == wv) {
                    c += 1;
                    i += 1;
                    j += 1;
                } else if (wu < wv) {
                    i += 1;
                } else {
                    j += 1;
                }
            }
            if (c > 0) {
                tri_edges += 1;
                u_tri += c;
                if (c > max_edge_tri) {
                    max_edge_tri = c;
                }
            }
        }
        tri_total += u_tri;
        if (u < VERIFY_ROWS) {
            row_tri[u] = u_tri;
        }
        if ((u & 15) == 0) {
            h = fnv_step(h, u_tri);
        }
    }

    /* Cross-verify first VERIFY_ROWS via Gustavson marker-array masked dot product */
    int64_t *mark = (int64_t *)calloc((size_t)n, sizeof(int64_t));
    int64_t verify_ok = 1;
    int64_t v_rows = n < VERIFY_ROWS ? n : VERIFY_ROWS;
    for (int64_t u = 0; u < v_rows; ++u) {
        int64_t u_lo = uc->u_ptr[u];
        int64_t u_hi = uc->u_ptr[u + 1];
        int64_t stamp = u + 1;
        for (int64_t k = u_lo; k < u_hi; ++k) {
            mark[uc->u_idx[k]] = stamp;
        }
        int64_t check_tri = 0;
        for (int64_t e = u_lo; e < u_hi; ++e) {
            int64_t v = uc->u_idx[e];
            int64_t v_lo = uc->u_ptr[v];
            int64_t v_hi = uc->u_ptr[v + 1];
            for (int64_t k = v_lo; k < v_hi; ++k) {
                if (mark[uc->u_idx[k]] == stamp) {
                    check_tri += 1;
                }
            }
        }
        if (check_tri != row_tri[u]) {
            verify_ok = 0;
        }
    }
    free(mark);
    free(row_tri);

    int64_t wedges = 0;
    for (int64_t u = 0; u < n; ++u) {
        int64_t d = g->deg[u];
        wedges += (d * (d - 1)) / 2;
    }
    int64_t cc_ppm = wedges > 0 ? (3 * tri_total * 1000000LL) / wedges : 0;

    h = fnv_step(h, tri_total);
    h = fnv_step(h, tri_edges);
    h = fnv_step(h, max_edge_tri);
    h = fnv_step(h, cc_ppm);
    h = fnv_step(h, verify_ok);

    TcRes res;
    res.tri_total = tri_total;
    res.tri_edges = tri_edges;
    res.max_edge_tri = max_edge_tri;
    res.merge_steps = merge_steps;
    res.wedges = wedges;
    res.cc_ppm = cc_ppm;
    res.verify_ok = verify_ok;
    res.h = h;
    return res;
}

static int64_t pick_root(const CsrGraph *g, int64_t seed) {
    int64_t mask = g->n - 1;
    int64_t r = seed & mask;
    for (int64_t step = 0; step < g->n; ++step) {
        int64_t cand = (r + step) & mask;
        if (g->deg[cand] > 0) {
            return cand;
        }
    }
    return 0;
}

int main(int argc, char **argv) {
    int64_t scale = parse_cli_scale(argc, argv);
    int64_t tot_nodes = 0;
    int64_t tot_edges = 0;
    int64_t tot_visited = 0;
    int64_t tot_push = 0;
    int64_t tot_pull = 0;
    int64_t tot_bfs_edges = 0;
    int64_t tot_bfs_ok = 0;
    int64_t tot_tri = 0;
    int64_t tot_tri_edges = 0;
    int64_t max_edge_tri = 0;
    int64_t tot_merge = 0;
    int64_t tot_tc_ok = 0;
    int64_t last_max_deg = 0;
    int64_t last_max_udeg = 0;
    int64_t last_cc_ppm = 0;
    Hash64 h = fnv_init();

    for (int64_t inst = 0; inst < scale; ++inst) {
        int64_t seed0 = (135792468LL + inst * 2654435761LL) & LCG_MASK;
        CsrGraph g = build_rmat_csr(BASE_NODES, RAW_EDGES, seed0);
        tot_nodes += g.n;
        tot_edges += g.m_undir;
        last_max_deg = g.max_deg;

        /* Find highest-degree hub as root 0, then 3 deterministic non-isolated roots */
        int64_t hub = 0;
        for (int64_t u = 1; u < g.n; ++u) {
            if (g.deg[u] > g.deg[hub]) {
                hub = u;
            }
        }
        int64_t rng = lcg_next(seed0);
        for (int64_t r = 0; r < BFS_ROOTS; ++r) {
            int64_t root = (r == 0) ? hub : pick_root(&g, rng);
            rng = lcg_next(rng);
            BfsRes br = run_semiring_bfs_root(&g, root, h);
            tot_visited += br.visited;
            tot_push += br.push_steps;
            tot_pull += br.pull_steps;
            tot_bfs_edges += br.edges_scanned;
            tot_bfs_ok += br.inv_ok;
            h = br.h;
        }

        UpperCsr uc = build_upper_dodg(&g);
        last_max_udeg = uc.max_udeg;
        TcRes tr = run_masked_triangle_count(&g, &uc, h);
        tot_tri += tr.tri_total;
        tot_tri_edges += tr.tri_edges;
        if (tr.max_edge_tri > max_edge_tri) {
            max_edge_tri = tr.max_edge_tri;
        }
        tot_merge += tr.merge_steps;
        tot_tc_ok += tr.verify_ok;
        last_cc_ppm = tr.cc_ppm;
        h = tr.h;

        free_upper_csr(&uc);
        free_csr_graph(&g);
    }

    int64_t total_roots = scale * BFS_ROOTS;
    printf(
        "graph_graphblas_semiring_bfs_tc scale=%" PRId64 " nodes=%" PRId64 " undir_edges=%" PRId64
        " max_deg=%" PRId64 " max_udeg=%" PRId64 " bfs_roots=%" PRId64 " bfs_visited=%" PRId64
        " bfs_push=%" PRId64 " bfs_pull=%" PRId64 " bfs_edges=%" PRId64
        " bfs_check=%" PRId64 "/%" PRId64 " triangles=%" PRId64 " tri_edges=%" PRId64
        " max_edge_tri=%" PRId64 " merge_steps=%" PRId64 " cc_ppm=%" PRId64
        " tc_check=%" PRId64 "/%" PRId64 " fnv64=%08" PRIx32 "%08" PRIx32 "\n",
        scale,
        tot_nodes,
        tot_edges,
        last_max_deg,
        last_max_udeg,
        total_roots,
        tot_visited,
        tot_push,
        tot_pull,
        tot_bfs_edges,
        tot_bfs_ok,
        total_roots,
        tot_tri,
        tot_tri_edges,
        max_edge_tri,
        tot_merge,
        last_cc_ppm,
        tot_tc_ok,
        scale,
        h.hi,
        h.lo
    );
    return (tot_bfs_ok == total_roots && tot_tc_ok == scale) ? 0 : 1;
}
