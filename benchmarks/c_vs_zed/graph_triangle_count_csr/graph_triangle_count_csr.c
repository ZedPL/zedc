/*
 * Exact Graph Triangle Counting via Sandia Masked CSR SpGEMM Benchmark (C99 Reference).
 *
 * Constructs two deterministic graphs at scale=1..8:
 *   1. Watts-Strogatz small-world ring lattice (n = 8192 * scale, k = 16, 15% rewiring).
 *   2. Barabasi-Albert preferential attachment scale-free graph (n = 8192 * scale, m0 = 8, m = 8).
 *
 * For each graph:
 *   - Builds canonical simple undirected CSR (histogram -> prefix sum -> scatter ->
 *     in-place Shell sort -> deduplication).
 *   - Builds degree-ordered lower-triangular CSR L (Sandia DODG orientation: keep u -> w
 *     iff deg[w] < deg[u] or (deg[w] == deg[u] and w < u), preserving sorted neighbor order).
 *   - Runs exact Sandia masked CSR SpGEMM (`sum(L .* (L * L))`) via sorted-neighbor
 *     two-pointer intersection with per-vertex triangle participation accounting and
 *     exact algebraic invariant check (`sum(tri_node) == 3 * tri_total`).
 *   - Computes exact integer global clustering coefficient (ppm) and split-32 64-bit
 *     FNV-1a checksum over CSR offsets and per-vertex triangle counts.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BASE_NODES = 8192,
    WS_K_HALF = 8,
    WS_REWIRE_PCT = 15,
    BA_M0 = 8,
    BA_M = 8,
    M31 = 2147483647
};

static const int64_t M32 = 4294967295LL;

typedef struct {
    int64_t hi;
    int64_t lo;
} Hash64;

typedef struct {
    int64_t n;
    int64_t m;
    int64_t *eu;
    int64_t *ev;
} EdgeList;

typedef struct {
    int64_t n;
    int64_t m_undir;
    int64_t *row_ptr;
    int64_t *col_idx;
    int64_t *deg;
} UndirCsr;

typedef struct {
    int64_t n;
    int64_t m_dir;
    int64_t max_ldeg;
    int64_t *l_ptr;
    int64_t *l_idx;
} LowerCsr;

typedef struct {
    int64_t n;
    int64_t m_undir;
    int64_t max_ldeg;
    int64_t tri_total;
    int64_t cmp_steps;
    int64_t cc_ppm;
    int64_t max_node;
    int64_t max_tri;
    int64_t inv_ok;
    Hash64 digest;
} GraphStats;

static inline int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) & (int64_t)M31;
}

static inline int64_t mix31(int64_t x) {
    int64_t x0 = x & (int64_t)M31;
    int64_t a = ((x0 ^ (x0 >> 7)) * 668265263LL) & (int64_t)M31;
    int64_t b = ((a ^ (a >> 13)) * 374761393LL) & (int64_t)M31;
    return b ^ (b >> 16);
}

static inline Hash64 hash64_init(void) {
    Hash64 h;
    h.hi = 3421674724LL;
    h.lo = 2216829733LL;
    return h;
}

static inline Hash64 fnv64_i64(Hash64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    int64_t hi = h.hi;
    int64_t lo = h.lo;
    for (int k = 0; k < 8; k++) {
        int64_t byte_v = (int64_t)((uv >> (k * 8)) & 255ULL);
        int64_t x = lo ^ byte_v;
        int64_t p = x * 435LL;
        int64_t nhi = (hi * 435LL + (p >> 32) + (x & 16777215LL) * 256LL) & M32;
        hi = nhi;
        lo = p & M32;
    }
    h.hi = hi;
    h.lo = lo;
    return h;
}

static int64_t *xcalloc_i64(size_t n) {
    int64_t *p = (int64_t *)calloc(n > 0 ? n : 1, sizeof(int64_t));
    if (!p) {
        fprintf(stderr, "oom\n");
        exit(1);
    }
    return p;
}

static EdgeList build_ws_edges(int64_t n, int64_t scale) {
    int64_t m_raw = n * WS_K_HALF;
    int64_t *eu = xcalloc_i64((size_t)m_raw);
    int64_t *ev = xcalloc_i64((size_t)m_raw);
    int64_t rng = mix31(114007148LL + scale * 104729LL);
    int64_t idx = 0;

    for (int64_t u = 0; u < n; u++) {
        for (int64_t d = 1; d <= WS_K_HALF; d++) {
            int64_t r1 = lcg_next(rng);
            int64_t dst;
            if ((r1 % 100LL) < WS_REWIRE_PCT) {
                int64_t r2 = lcg_next(r1);
                int64_t cand = r2 % n;
                dst = (cand == u) ? ((u + d) % n) : cand;
                rng = r2;
            } else {
                dst = (u + d) % n;
                rng = r1;
            }
            eu[idx] = u;
            ev[idx] = dst;
            idx++;
        }
    }

    EdgeList el = {n, m_raw, eu, ev};
    return el;
}

static EdgeList build_ba_edges(int64_t n, int64_t scale) {
    int64_t clique_m = (int64_t)(BA_M0 * (BA_M0 - 1)) / 2LL;
    int64_t m_raw = clique_m + (n - BA_M0) * BA_M;
    int64_t *eu = xcalloc_i64((size_t)m_raw);
    int64_t *ev = xcalloc_i64((size_t)m_raw);
    int64_t *stubs = xcalloc_i64((size_t)(2LL * m_raw));
    int64_t e = 0;

    for (int64_t a = 0; a < BA_M0; a++) {
        for (int64_t b = a + 1; b < BA_M0; b++) {
            eu[e] = a;
            ev[e] = b;
            stubs[2LL * e] = a;
            stubs[2LL * e + 1LL] = b;
            e++;
        }
    }

    int64_t rng = mix31(265443576LL + scale * 1299709LL);
    for (int64_t u = BA_M0; u < n; u++) {
        int64_t stub_end = 2LL * e;
        for (int64_t j = 0; j < BA_M; j++) {
            int64_t r1 = lcg_next(rng);
            int64_t target = stubs[r1 % stub_end];
            eu[e] = u;
            ev[e] = target;
            stubs[2LL * e] = u;
            stubs[2LL * e + 1LL] = target;
            e++;
            rng = r1;
        }
    }

    free(stubs);
    EdgeList el = {n, m_raw, eu, ev};
    return el;
}

static void shell_sort_slice(int64_t *arr, int64_t lo, int64_t hi) {
    int64_t len = hi - lo;
    if (len <= 1) {
        return;
    }
    int64_t gap = len / 2LL;
    while (gap > 0) {
        for (int64_t i = lo + gap; i < hi; i++) {
            int64_t key = arr[i];
            int64_t j = i;
            while (j >= lo + gap && arr[j - gap] > key) {
                arr[j] = arr[j - gap];
                j -= gap;
            }
            arr[j] = key;
        }
        gap /= 2LL;
    }
}

static UndirCsr build_undirected_csr(const EdgeList *el) {
    int64_t n = el->n;
    int64_t m = el->m;
    int64_t *raw_deg = xcalloc_i64((size_t)n);

    for (int64_t k = 0; k < m; k++) {
        int64_t u = el->eu[k];
        int64_t v = el->ev[k];
        if (u != v) {
            raw_deg[u]++;
            raw_deg[v]++;
        }
    }

    int64_t *raw_ptr = xcalloc_i64((size_t)(n + 1));
    int64_t *cur = xcalloc_i64((size_t)n);
    int64_t acc = 0;
    for (int64_t u = 0; u < n; u++) {
        raw_ptr[u] = acc;
        cur[u] = acc;
        acc += raw_deg[u];
    }
    raw_ptr[n] = acc;

    int64_t *raw_idx = xcalloc_i64((size_t)acc);
    for (int64_t k = 0; k < m; k++) {
        int64_t u = el->eu[k];
        int64_t v = el->ev[k];
        if (u != v) {
            raw_idx[cur[u]++] = v;
            raw_idx[cur[v]++] = u;
        }
    }
    free(cur);
    free(raw_deg);

    int64_t *row_ptr = xcalloc_i64((size_t)(n + 1));
    int64_t *deg = xcalloc_i64((size_t)n);
    int64_t write_pos = 0;

    for (int64_t u = 0; u < n; u++) {
        int64_t beg = raw_ptr[u];
        int64_t end = raw_ptr[u + 1];
        shell_sort_slice(raw_idx, beg, end);
        row_ptr[u] = write_pos;
        int64_t prev = -1;
        for (int64_t p = beg; p < end; p++) {
            int64_t w = raw_idx[p];
            if (w != prev) {
                raw_idx[write_pos++] = w;
                prev = w;
            }
        }
        deg[u] = write_pos - row_ptr[u];
    }
    row_ptr[n] = write_pos;
    free(raw_ptr);

    UndirCsr csr = {n, write_pos / 2LL, row_ptr, raw_idx, deg};
    return csr;
}

static LowerCsr build_sandia_lower_csr(const UndirCsr *csr) {
    int64_t n = csr->n;
    const int64_t *row_ptr = csr->row_ptr;
    const int64_t *col_idx = csr->col_idx;
    const int64_t *deg = csr->deg;

    int64_t *l_ptr = xcalloc_i64((size_t)(n + 1));
    int64_t acc = 0;
    int64_t max_ldeg = 0;

    for (int64_t u = 0; u < n; u++) {
        int64_t du = deg[u];
        int64_t beg = row_ptr[u];
        int64_t end = row_ptr[u + 1];
        int64_t cnt = 0;
        for (int64_t p = beg; p < end; p++) {
            int64_t w = col_idx[p];
            int64_t dw = deg[w];
            if (dw < du || (dw == du && w < u)) {
                cnt++;
            }
        }
        l_ptr[u] = acc;
        acc += cnt;
        if (cnt > max_ldeg) {
            max_ldeg = cnt;
        }
    }
    l_ptr[n] = acc;

    int64_t *l_idx = xcalloc_i64((size_t)acc);
    int64_t pos = 0;
    for (int64_t u = 0; u < n; u++) {
        int64_t du = deg[u];
        int64_t beg = row_ptr[u];
        int64_t end = row_ptr[u + 1];
        for (int64_t p = beg; p < end; p++) {
            int64_t w = col_idx[p];
            int64_t dw = deg[w];
            if (dw < du || (dw == du && w < u)) {
                l_idx[pos++] = w;
            }
        }
    }

    LowerCsr lower = {n, acc, max_ldeg, l_ptr, l_idx};
    return lower;
}

static GraphStats count_triangles_sandia(const UndirCsr *csr, const LowerCsr *lower) {
    int64_t n = lower->n;
    const int64_t *l_ptr = lower->l_ptr;
    const int64_t *l_idx = lower->l_idx;
    const int64_t *deg = csr->deg;

    int64_t *tri_node = xcalloc_i64((size_t)n);
    int64_t tri_total = 0;
    int64_t cmp_steps = 0;

    for (int64_t u = 0; u < n; u++) {
        int64_t u_beg = l_ptr[u];
        int64_t u_end = l_ptr[u + 1];
        if (u_end - u_beg < 2) {
            continue;
        }
        int64_t u_min = l_idx[u_beg];
        int64_t u_max = l_idx[u_end - 1];

        for (int64_t p = u_beg; p < u_end; p++) {
            int64_t v = l_idx[p];
            int64_t v_beg = l_ptr[v];
            int64_t v_end = l_ptr[v + 1];
            if (v_beg >= v_end) {
                continue;
            }
            if (u_max < l_idx[v_beg] || l_idx[v_end - 1] < u_min) {
                continue;
            }

            int64_t i = u_beg;
            int64_t j = v_beg;
            int64_t matched = 0;
            while (i < u_end && j < v_end) {
                int64_t a = l_idx[i];
                int64_t b = l_idx[j];
                cmp_steps++;
                if (a == b) {
                    matched++;
                    tri_node[a]++;
                    i++;
                    j++;
                } else if (a < b) {
                    i++;
                } else {
                    j++;
                }
            }
            if (matched > 0) {
                tri_total += matched;
                tri_node[u] += matched;
                tri_node[v] += matched;
            }
        }
    }

    int64_t total_wedges = 0;
    int64_t tri_node_sum = 0;
    int64_t max_tri = -1;
    int64_t max_node = 0;
    for (int64_t u = 0; u < n; u++) {
        int64_t d = deg[u];
        total_wedges += (d * (d - 1LL)) / 2LL;
        int64_t t = tri_node[u];
        tri_node_sum += t;
        if (t > max_tri) {
            max_tri = t;
            max_node = u;
        }
    }

    int64_t cc_ppm = (total_wedges > 0) ? ((3LL * tri_total * 1000000LL) / total_wedges) : 0LL;
    int64_t inv_ok = (tri_node_sum == 3LL * tri_total) ? 1LL : 0LL;

    Hash64 dig = hash64_init();
    dig = fnv64_i64(dig, n);
    dig = fnv64_i64(dig, csr->m_undir);
    dig = fnv64_i64(dig, lower->max_ldeg);
    dig = fnv64_i64(dig, tri_total);
    dig = fnv64_i64(dig, cmp_steps);
    dig = fnv64_i64(dig, cc_ppm);
    dig = fnv64_i64(dig, max_node);
    dig = fnv64_i64(dig, max_tri);
    for (int64_t u = 0; u <= n; u++) {
        dig = fnv64_i64(dig, l_ptr[u]);
    }
    for (int64_t u = 0; u < n; u++) {
        dig = fnv64_i64(dig, tri_node[u]);
    }

    free(tri_node);

    GraphStats st;
    st.n = n;
    st.m_undir = csr->m_undir;
    st.max_ldeg = lower->max_ldeg;
    st.tri_total = tri_total;
    st.cmp_steps = cmp_steps;
    st.cc_ppm = cc_ppm;
    st.max_node = max_node;
    st.max_tri = max_tri;
    st.inv_ok = inv_ok;
    st.digest = dig;
    return st;
}

static GraphStats run_graph(const EdgeList *el) {
    UndirCsr csr = build_undirected_csr(el);
    LowerCsr lower = build_sandia_lower_csr(&csr);
    GraphStats st = count_triangles_sandia(&csr, &lower);
    free(lower.l_idx);
    free(lower.l_ptr);
    free(csr.deg);
    free(csr.col_idx);
    free(csr.row_ptr);
    return st;
}

static int64_t parse_pos_int(const char *s) {
    if (!s || !*s) {
        return 0;
    }
    int64_t a = 0;
    for (const unsigned char *p = (const unsigned char *)s; *p; p++) {
        int b = (int)(*p) - 48;
        if (b < 0 || b > 9 || a > 1000000LL) {
            return 0;
        }
        a = a * 10LL + (int64_t)b;
    }
    return (a > 0 && a <= 8) ? a : 0;
}

static int64_t parse_scale(int argc, char **argv) {
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            int64_t v = parse_pos_int(argv[i + 1]);
            return v > 0 ? v : 1;
        }
    }
    if (argc > 1) {
        int64_t v = parse_pos_int(argv[1]);
        return v > 0 ? v : 1;
    }
    return 1;
}

int main(int argc, char **argv) {
    int64_t scale = parse_scale(argc, argv);
    int64_t n = BASE_NODES * scale;

    EdgeList ws_el = build_ws_edges(n, scale);
    GraphStats ws = run_graph(&ws_el);
    free(ws_el.ev);
    free(ws_el.eu);

    EdgeList ba_el = build_ba_edges(n, scale);
    GraphStats ba = run_graph(&ba_el);
    free(ba_el.ev);
    free(ba_el.eu);

    int64_t inv_all = (ws.inv_ok == 1 && ba.inv_ok == 1) ? 1LL : 0LL;

    Hash64 grand = hash64_init();
    grand = fnv64_i64(grand, scale);
    grand = fnv64_i64(grand, ws.digest.hi);
    grand = fnv64_i64(grand, ws.digest.lo);
    grand = fnv64_i64(grand, ba.digest.hi);
    grand = fnv64_i64(grand, ba.digest.lo);
    grand = fnv64_i64(grand, inv_all);

    printf(
        "graph_triangle_count_csr scale=%lld ws_n=%lld ws_m=%lld ws_tri=%lld"
        " ws_cc_ppm=%lld ws_cmp=%lld ba_n=%lld ba_m=%lld ba_tri=%lld"
        " ba_cc_ppm=%lld ba_cmp=%lld inv=%lld fnv64=%08llx%08llx\n",
        (long long)scale,
        (long long)ws.n,
        (long long)ws.m_undir,
        (long long)ws.tri_total,
        (long long)ws.cc_ppm,
        (long long)ws.cmp_steps,
        (long long)ba.n,
        (long long)ba.m_undir,
        (long long)ba.tri_total,
        (long long)ba.cc_ppm,
        (long long)ba.cmp_steps,
        (long long)inv_all,
        (unsigned long long)grand.hi,
        (unsigned long long)grand.lo
    );
    return 0;
}
