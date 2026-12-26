/*
 * Algebraic Graph All-Pairs Shortest Paths via Sparse CSR Tropical Min-Plus SpGEMM
 * (GraphBLAS-style semiring repeated matrix squaring over 64x64 / 128x128 directed graphs).
 *
 * Bit-exact C99 baseline paired with `graph_semiring_spgemm_apsp.zed`.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define N_SMALL 64
#define N_LARGE 128
#define INSTS_PER_SCALE 3
#define M31 2147483647LL
#define LCG_A 1103515245LL
#define LCG_C 12345LL
#define FNV_OFFSET 14695981039346656037ULL
#define FNV_PRIME 1099511628211ULL

typedef struct {
    int n;
    int nnz;
    int cap;
    int *row_ptr;
    int *col_idx;
    int64_t *val;
} Csr;

typedef struct {
    int64_t acc[N_LARGE];
    int64_t mark[N_LARGE];
    int64_t gen;
} Scratch;

typedef struct {
    int64_t squarings;
    int64_t total_nnz;
    int64_t total_ops;
    int64_t total_imp;
    int64_t sum_dist;
    int64_t max_dist;
    int64_t tri_bad;
    uint64_t fnv;
} Stats;

static int64_t lcg_next(int64_t s) {
    return ((s & M31) * LCG_A + LCG_C) & M31;
}

static uint64_t fnv_i64(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h ^= (u >> (k * 8)) & 0xffULL;
        h *= FNV_PRIME;
    }
    return h;
}

static Csr csr_alloc(int n, int cap) {
    Csr c;
    c.n = n;
    c.nnz = 0;
    c.cap = cap > 0 ? cap : 1;
    c.row_ptr = (int *)malloc((size_t)(n + 1) * sizeof(int));
    c.col_idx = (int *)malloc((size_t)c.cap * sizeof(int));
    c.val = (int64_t *)malloc((size_t)c.cap * sizeof(int64_t));
    if (!c.row_ptr || !c.col_idx || !c.val) {
        fprintf(stderr, "oom\n");
        exit(1);
    }
    c.row_ptr[0] = 0;
    return c;
}

static void csr_free(Csr *c) {
    free(c->row_ptr);
    free(c->col_idx);
    free(c->val);
    c->row_ptr = NULL;
    c->col_idx = NULL;
    c->val = NULL;
}

static void csr_push(Csr *c, int col, int64_t v) {
    if (c->nnz >= c->cap) {
        int ncap = c->cap * 2;
        int *nc = (int *)realloc(c->col_idx, (size_t)ncap * sizeof(int));
        int64_t *nv = (int64_t *)realloc(c->val, (size_t)ncap * sizeof(int64_t));
        if (!nc || !nv) {
            fprintf(stderr, "oom\n");
            exit(1);
        }
        c->col_idx = nc;
        c->val = nv;
        c->cap = ncap;
    }
    c->col_idx[c->nnz] = col;
    c->val[c->nnz] = v;
    c->nnz++;
}

static Csr build_graph_csr(int n, int inst, Scratch *sc) {
    Csr g = csr_alloc(n, n * 8);
    int64_t seed = (int64_t)(inst + 1) * 2654435761LL + (int64_t)n * 97LL;
    seed &= M31;
    int has_gap = (inst % 6) == 5;

    for (int i = 0; i < n; i++) {
        sc->gen++;
        int64_t gcur = sc->gen;
        sc->mark[i] = gcur;
        sc->acc[i] = 0;

        seed = lcg_next(seed);
        int skip_ring = has_gap && (i == n / 3 || i == (2 * n) / 3);
        if (!skip_ring) {
            int nxt = (i + 1) % n;
            int64_t rw = 1 + ((seed >> 12) % 60);
            if (sc->mark[nxt] != gcur || rw < sc->acc[nxt]) {
                sc->mark[nxt] = gcur;
                sc->acc[nxt] = rw;
            }
        }

        seed = lcg_next(seed);
        int deg = 3 + (int)((seed >> 16) % 4);
        for (int e = 0; e < deg; e++) {
            seed = lcg_next(seed);
            int dst = (int)((seed >> 10) % n);
            seed = lcg_next(seed);
            int64_t w = 1 + ((seed >> 14) % 240);
            if (has_gap && i < n / 2 && dst >= n / 2) {
                dst = dst - n / 2;
            }
            if (sc->mark[dst] != gcur || w < sc->acc[dst]) {
                sc->mark[dst] = gcur;
                sc->acc[dst] = w;
            }
        }

        for (int j = 0; j < n; j++) {
            if (sc->mark[j] == gcur) {
                csr_push(&g, j, sc->acc[j]);
            }
        }
        g.row_ptr[i + 1] = g.nnz;
    }
    return g;
}

static Csr spgemm_min_plus(const Csr *a, const Csr *b, Scratch *sc, int64_t *ops_out, int64_t *imp_out) {
    int n = a->n;
    Csr c = csr_alloc(n, a->nnz * 2 + n);
    int64_t ops = 0;
    int64_t imp = 0;

    for (int i = 0; i < n; i++) {
        sc->gen++;
        int64_t gcur = sc->gen;
        int ap0 = a->row_ptr[i];
        int ap1 = a->row_ptr[i + 1];
        for (int p = ap0; p < ap1; p++) {
            int k = a->col_idx[p];
            int64_t aik = a->val[p];
            int bp0 = b->row_ptr[k];
            int bp1 = b->row_ptr[k + 1];
            for (int q = bp0; q < bp1; q++) {
                int j = b->col_idx[q];
                int64_t cand = aik + b->val[q];
                ops++;
                if (sc->mark[j] != gcur) {
                    sc->mark[j] = gcur;
                    sc->acc[j] = cand;
                } else if (cand < sc->acc[j]) {
                    sc->acc[j] = cand;
                    imp++;
                }
            }
        }
        for (int j = 0; j < n; j++) {
            if (sc->mark[j] == gcur) {
                csr_push(&c, j, sc->acc[j]);
            }
        }
        c.row_ptr[i + 1] = c.nnz;
    }

    *ops_out += ops;
    *imp_out += imp;
    return c;
}

static int csr_equal(const Csr *a, const Csr *b) {
    if (a->n != b->n || a->nnz != b->nnz) {
        return 0;
    }
    for (int i = 0; i <= a->n; i++) {
        if (a->row_ptr[i] != b->row_ptr[i]) {
            return 0;
        }
    }
    for (int p = 0; p < a->nnz; p++) {
        if (a->col_idx[p] != b->col_idx[p] || a->val[p] != b->val[p]) {
            return 0;
        }
    }
    return 1;
}

static void verify_and_hash(const Csr *a0, const Csr *ds, Scratch *sc, Stats *st) {
    int n = ds->n;
    st->total_nnz += ds->nnz;

    for (int s = 0; s < n; s++) {
        sc->gen++;
        int64_t gcur = sc->gen;
        int dp0 = ds->row_ptr[s];
        int dp1 = ds->row_ptr[s + 1];
        for (int p = dp0; p < dp1; p++) {
            int col = ds->col_idx[p];
            int64_t d = ds->val[p];
            sc->mark[col] = gcur;
            sc->acc[col] = d;
            st->sum_dist += d;
            if (d > st->max_dist) {
                st->max_dist = d;
            }
            st->fnv = fnv_i64(st->fnv, (int64_t)s);
            st->fnv = fnv_i64(st->fnv, (int64_t)col);
            st->fnv = fnv_i64(st->fnv, d);
        }

        if (sc->mark[s] != gcur || sc->acc[s] != 0) {
            st->tri_bad++;
        }

        for (int p = dp0; p < dp1; p++) {
            int u = ds->col_idx[p];
            int64_t dsu = ds->val[p];
            int ep0 = a0->row_ptr[u];
            int ep1 = a0->row_ptr[u + 1];
            for (int q = ep0; q < ep1; q++) {
                int v = a0->col_idx[q];
                int64_t w = a0->val[q];
                if (sc->mark[v] != gcur || sc->acc[v] > dsu + w) {
                    st->tri_bad++;
                }
            }
        }
    }
}

static void run_instance(int inst, Scratch *sc, Stats *st) {
    int n = (inst % 3) == 2 ? N_LARGE : N_SMALL;
    int max_steps = n <= N_SMALL ? 6 : 7;
    Csr a0 = build_graph_csr(n, inst, sc);
    Csr cur = csr_alloc(n, a0.nnz);
    for (int i = 0; i <= n; i++) {
        cur.row_ptr[i] = a0.row_ptr[i];
    }
    for (int p = 0; p < a0.nnz; p++) {
        cur.col_idx[p] = a0.col_idx[p];
        cur.val[p] = a0.val[p];
    }
    cur.nnz = a0.nnz;

    for (int step = 0; step < max_steps; step++) {
        Csr nxt = spgemm_min_plus(&cur, &cur, sc, &st->total_ops, &st->total_imp);
        st->squarings++;
        int eq = csr_equal(&cur, &nxt);
        csr_free(&cur);
        cur = nxt;
        if (eq) {
            break;
        }
    }

    verify_and_hash(&a0, &cur, sc, st);
    csr_free(&cur);
    csr_free(&a0);
}

static int parse_pos_int(const char *s) {
    if (!s || !s[0]) {
        return 0;
    }
    int64_t acc = 0;
    for (int i = 0; s[i]; i++) {
        int d = (int)(unsigned char)s[i] - 48;
        if (d < 0 || d > 9 || acc > 1000000) {
            return 0;
        }
        acc = acc * 10 + d;
    }
    if (acc > 0 && acc <= 1000000) {
        return (int)acc;
    }
    return 0;
}

static int parse_scale(int argc, char **argv) {
    for (int i = 1; i + 1 < argc; i++) {
        const char *a = argv[i];
        if (a[0] == '-' && a[1] == '-' && a[2] == 's' && a[3] == 'c' && a[4] == 'a'
            && a[5] == 'l' && a[6] == 'e' && a[7] == '\0') {
            int v = parse_pos_int(argv[i + 1]);
            return v > 0 ? v : 1;
        }
    }
    if (argc > 1) {
        int v = parse_pos_int(argv[1]);
        return v > 0 ? v : 1;
    }
    return 1;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    int n_inst = scale * INSTS_PER_SCALE;
    Scratch sc;
    for (int i = 0; i < N_LARGE; i++) {
        sc.acc[i] = 0;
        sc.mark[i] = 0;
    }
    sc.gen = 0;

    Stats st;
    st.squarings = 0;
    st.total_nnz = 0;
    st.total_ops = 0;
    st.total_imp = 0;
    st.sum_dist = 0;
    st.max_dist = 0;
    st.tri_bad = 0;
    st.fnv = FNV_OFFSET;

    for (int inst = 0; inst < n_inst; inst++) {
        run_instance(inst, &sc, &st);
    }

    uint64_t hf = st.fnv;
    hf = fnv_i64(hf, st.squarings);
    hf = fnv_i64(hf, st.total_nnz);
    hf = fnv_i64(hf, st.total_ops);
    hf = fnv_i64(hf, st.total_imp);
    hf = fnv_i64(hf, st.sum_dist);
    hf = fnv_i64(hf, st.max_dist);
    hf = fnv_i64(hf, st.tri_bad);

    printf(
        "graph_semiring_spgemm_apsp scale=%d instances=%d squarings=%lld nnz=%lld ops=%lld "
        "imp=%lld sum_dist=%lld max_dist=%lld tri_bad=%lld fnv64=%016llx\n",
        scale,
        n_inst,
        (long long)st.squarings,
        (long long)st.total_nnz,
        (long long)st.total_ops,
        (long long)st.total_imp,
        (long long)st.sum_dist,
        (long long)st.max_dist,
        (long long)st.tri_bad,
        (unsigned long long)hf);
    return 0;
}
