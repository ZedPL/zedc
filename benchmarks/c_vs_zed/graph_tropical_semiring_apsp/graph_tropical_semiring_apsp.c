/*
 * Closed-Semiring Tropical (min, +) & Bottleneck (max, min) All-Pairs Shortest-Path
 * Fixed-Point Matrix Squaring Benchmark (C99 Reference).
 *
 * Inspired by algebraic path problems over closed semirings (Kleene star A* = (I (+) A)^(2^k)).
 * Builds deterministic 128-node strongly connected weighted directed graphs with ring spines,
 * 8-node clusters, and LCG-generated long-range bridges, computes exact all-pairs closures
 * via repeated semiring matrix squaring until fixed point for both:
 *   1. Tropical shortest-path semiring: (min, +, +INF, 0)
 *   2. Bottleneck widest-path semiring: (max, min, 0, +INF)
 * Cross-verifies both closures element-by-element against Kleene-Roy-Floyd-Warshall and
 * checks algebraic fixed-point optimality laws across all edges.
 *
 * Bit-exact parity with Pure Zed (`graph_tropical_semiring_apsp.zed`).
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    N_NODES = 128,
    CLUSTER_SIZE = 8,
    MAX_SQUARINGS = 8
};

static const int64_t TROP_INF = 1000000000000LL;
static const int64_t CAP_INF = 1000000000LL;
static const int64_t LCG_MASK = 2147483647LL;
static const int64_t LCG_MUL = 1103515245LL;
static const int64_t LCG_ADD = 12345LL;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

typedef struct {
    int64_t *trop;
    int64_t *bot;
    int64_t edges;
} AdjMatrices;

typedef struct {
    int64_t *dist;
    int64_t rounds;
    int64_t ops;
} ClosureRes;

typedef struct {
    int64_t trop_sum;
    int64_t bot_sum;
    int64_t trop_diam;
    int64_t bot_min;
    int64_t ok;
} VerifyRes;

static int64_t lcg_next(int64_t s) {
    return ((s & LCG_MASK) * LCG_MUL + LCG_ADD) & LCG_MASK;
}

static Hash64 fnv_init(void) {
    Hash64 h;
    h.hi = 3421674724U;
    h.lo = 2216829733U;
    return h;
}

static Hash64 fnv_step(Hash64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    uint64_t xlo = (uint64_t)h.lo ^ (uv & 0xFFFFFFFFULL);
    uint64_t xhi = (uint64_t)h.hi ^ ((uv >> 32) & 0xFFFFFFFFULL);
    uint64_t plo = xlo * 435ULL;
    uint64_t phi = xhi * 435ULL + xlo * 256ULL + (plo >> 32);
    Hash64 out;
    out.hi = (uint32_t)(phi & 0xFFFFFFFFULL);
    out.lo = (uint32_t)(plo & 0xFFFFFFFFULL);
    return out;
}

static Hash64 fold_arr(Hash64 h, const int64_t *a, int64_t len) {
    for (int64_t i = 0; i < len; i++) {
        h = fnv_step(h, a[i]);
    }
    return h;
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || s[0] == '\0') {
        return def_val;
    }
    int64_t acc = 0;
    for (int64_t i = 0; s[i] != '\0'; i++) {
        unsigned char b = (unsigned char)s[i];
        if (b < '0' || b > '9') {
            return def_val;
        }
        int64_t next = acc * 10 + (int64_t)(b - '0');
        if (next > 1000000LL) {
            return def_val;
        }
        acc = next;
    }
    return acc > 0 ? acc : def_val;
}

static int64_t parse_cli_scale(int argc, char **argv) {
    int64_t i = 1;
    while (i < argc) {
        const char *a = argv[i];
        if (a[0] == '-' && a[1] == '-' && a[2] == 's' && a[3] == 'c' &&
            a[4] == 'a' && a[5] == 'l' && a[6] == 'e' && a[7] == '\0' && i + 1 < argc) {
            return parse_pos_int(argv[i + 1], 1);
        }
        if (a[0] != '-') {
            return parse_pos_int(a, 1);
        }
        i++;
    }
    return 1;
}

static void add_edge(int64_t *trop, int64_t *bot, int64_t n, int64_t u, int64_t v,
                     int64_t w, int64_t c) {
    if (u == v) {
        return;
    }
    int64_t idx = u * n + v;
    if (w < trop[idx]) {
        trop[idx] = w;
    }
    if (c > bot[idx]) {
        bot[idx] = c;
    }
}

static AdjMatrices build_graph_matrices(int64_t n, int64_t seed0) {
    int64_t nn = n * n;
    int64_t *trop = (int64_t *)malloc((size_t)nn * sizeof(int64_t));
    int64_t *bot = (int64_t *)malloc((size_t)nn * sizeof(int64_t));
    for (int64_t i = 0; i < nn; i++) {
        trop[i] = TROP_INF;
        bot[i] = 0;
    }
    for (int64_t i = 0; i < n; i++) {
        trop[i * n + i] = 0;
        bot[i * n + i] = CAP_INF;
    }

    int64_t rng = seed0;
    for (int64_t u = 0; u < n; u++) {
        rng = lcg_next(rng);
        int64_t w1 = 1 + (rng % 29);
        int64_t c1 = 120 + ((rng / 29) % 480);
        add_edge(trop, bot, n, u, (u + 1) % n, w1, c1);

        rng = lcg_next(rng);
        int64_t w2 = 3 + (rng % 41);
        int64_t c2 = 80 + ((rng / 41) % 620);
        add_edge(trop, bot, n, u, (u + 3) % n, w2, c2);

        rng = lcg_next(rng);
        int64_t w3 = 5 + (rng % 53);
        int64_t c3 = 40 + ((rng / 53) % 760);
        add_edge(trop, bot, n, u, (u + 7) % n, w3, c3);

        int64_t cbase = (u / CLUSTER_SIZE) * CLUSTER_SIZE;
        int64_t local_off = u % CLUSTER_SIZE;
        int64_t v_cl = cbase + ((local_off + 2) % CLUSTER_SIZE);
        rng = lcg_next(rng);
        int64_t w4 = 2 + (rng % 19);
        int64_t c4 = 200 + ((rng / 19) % 700);
        add_edge(trop, bot, n, u, v_cl, w4, c4);

        for (int64_t b = 0; b < 3; b++) {
            rng = lcg_next(rng);
            int64_t v_long = rng % n;
            rng = lcg_next(rng);
            int64_t wb = 4 + (rng % 94);
            int64_t cb = 10 + ((rng / 97) % 991);
            add_edge(trop, bot, n, u, v_long, wb, cb);
        }
    }

    int64_t edges = 0;
    for (int64_t i = 0; i < n; i++) {
        for (int64_t j = 0; j < n; j++) {
            if (i != j && trop[i * n + j] < TROP_INF) {
                edges++;
            }
        }
    }

    AdjMatrices out;
    out.trop = trop;
    out.bot = bot;
    out.edges = edges;
    return out;
}

static ClosureRes tropical_apsp_squaring(const int64_t *adj, int64_t n) {
    int64_t nn = n * n;
    int64_t *cur = (int64_t *)malloc((size_t)nn * sizeof(int64_t));
    int64_t *nxt = (int64_t *)malloc((size_t)nn * sizeof(int64_t));
    for (int64_t i = 0; i < nn; i++) {
        cur[i] = adj[i];
    }

    int64_t rounds = 0;
    int64_t ops = 0;
    for (int64_t r = 0; r < MAX_SQUARINGS; r++) {
        int64_t changed = 0;
        for (int64_t i = 0; i < nn; i++) {
            nxt[i] = cur[i];
        }
        for (int64_t i = 0; i < n; i++) {
            int64_t ioff = i * n;
            for (int64_t k = 0; k < n; k++) {
                int64_t dik = cur[ioff + k];
                if (dik >= TROP_INF) {
                    continue;
                }
                int64_t koff = k * n;
                for (int64_t j = 0; j < n; j++) {
                    int64_t dkj = cur[koff + j];
                    if (dkj < TROP_INF) {
                        int64_t cand = dik + dkj;
                        ops++;
                        if (cand < nxt[ioff + j]) {
                            nxt[ioff + j] = cand;
                            changed = 1;
                        }
                    }
                }
            }
        }
        rounds++;
        int64_t *tmp = cur;
        cur = nxt;
        nxt = tmp;
        if (!changed) {
            break;
        }
    }
    free(nxt);

    ClosureRes res;
    res.dist = cur;
    res.rounds = rounds;
    res.ops = ops;
    return res;
}

static ClosureRes bottleneck_apsp_squaring(const int64_t *adj, int64_t n) {
    int64_t nn = n * n;
    int64_t *cur = (int64_t *)malloc((size_t)nn * sizeof(int64_t));
    int64_t *nxt = (int64_t *)malloc((size_t)nn * sizeof(int64_t));
    for (int64_t i = 0; i < nn; i++) {
        cur[i] = adj[i];
    }

    int64_t rounds = 0;
    int64_t ops = 0;
    for (int64_t r = 0; r < MAX_SQUARINGS; r++) {
        int64_t changed = 0;
        for (int64_t i = 0; i < nn; i++) {
            nxt[i] = cur[i];
        }
        for (int64_t i = 0; i < n; i++) {
            int64_t ioff = i * n;
            for (int64_t k = 0; k < n; k++) {
                int64_t bik = cur[ioff + k];
                if (bik <= 0) {
                    continue;
                }
                int64_t koff = k * n;
                for (int64_t j = 0; j < n; j++) {
                    int64_t bkj = cur[koff + j];
                    if (bkj > 0) {
                        int64_t cand = bik < bkj ? bik : bkj;
                        ops++;
                        if (cand > nxt[ioff + j]) {
                            nxt[ioff + j] = cand;
                            changed = 1;
                        }
                    }
                }
            }
        }
        rounds++;
        int64_t *tmp = cur;
        cur = nxt;
        nxt = tmp;
        if (!changed) {
            break;
        }
    }
    free(nxt);

    ClosureRes res;
    res.dist = cur;
    res.rounds = rounds;
    res.ops = ops;
    return res;
}

static int64_t *floyd_warshall_tropical(const int64_t *adj, int64_t n) {
    int64_t nn = n * n;
    int64_t *d = (int64_t *)malloc((size_t)nn * sizeof(int64_t));
    for (int64_t i = 0; i < nn; i++) {
        d[i] = adj[i];
    }
    for (int64_t k = 0; k < n; k++) {
        int64_t koff = k * n;
        for (int64_t i = 0; i < n; i++) {
            int64_t ioff = i * n;
            int64_t dik = d[ioff + k];
            if (dik >= TROP_INF) {
                continue;
            }
            for (int64_t j = 0; j < n; j++) {
                int64_t dkj = d[koff + j];
                if (dkj < TROP_INF) {
                    int64_t cand = dik + dkj;
                    if (cand < d[ioff + j]) {
                        d[ioff + j] = cand;
                    }
                }
            }
        }
    }
    return d;
}

static int64_t *floyd_warshall_bottleneck(const int64_t *adj, int64_t n) {
    int64_t nn = n * n;
    int64_t *b = (int64_t *)malloc((size_t)nn * sizeof(int64_t));
    for (int64_t i = 0; i < nn; i++) {
        b[i] = adj[i];
    }
    for (int64_t k = 0; k < n; k++) {
        int64_t koff = k * n;
        for (int64_t i = 0; i < n; i++) {
            int64_t ioff = i * n;
            int64_t bik = b[ioff + k];
            if (bik <= 0) {
                continue;
            }
            for (int64_t j = 0; j < n; j++) {
                int64_t bkj = b[koff + j];
                if (bkj > 0) {
                    int64_t cand = bik < bkj ? bik : bkj;
                    if (cand > b[ioff + j]) {
                        b[ioff + j] = cand;
                    }
                }
            }
        }
    }
    return b;
}

static VerifyRes verify_closures(const AdjMatrices *adj, const int64_t *dt, const int64_t *db,
                                 const int64_t *ft, const int64_t *fb, int64_t n) {
    int64_t trop_sum = 0;
    int64_t bot_sum = 0;
    int64_t trop_diam = 0;
    int64_t bot_min = CAP_INF;
    int64_t ok = 1;

    for (int64_t i = 0; i < n; i++) {
        int64_t ioff = i * n;
        if (dt[ioff + i] != 0 || db[ioff + i] != CAP_INF) {
            ok = 0;
        }
        for (int64_t j = 0; j < n; j++) {
            int64_t idx = ioff + j;
            int64_t tv = dt[idx];
            int64_t bv = db[idx];
            if (tv != ft[idx] || bv != fb[idx]) {
                ok = 0;
            }
            if (tv >= TROP_INF || bv <= 0) {
                ok = 0;
            } else {
                trop_sum += tv;
                if (tv > trop_diam) {
                    trop_diam = tv;
                }
                if (i != j) {
                    bot_sum += bv;
                    if (bv < bot_min) {
                        bot_min = bv;
                    }
                }
            }
        }
    }

    for (int64_t u = 0; u < n; u++) {
        int64_t uoff = u * n;
        for (int64_t v = 0; v < n; v++) {
            if (u == v) {
                continue;
            }
            int64_t w = adj->trop[uoff + v];
            int64_t c = adj->bot[uoff + v];
            if (w >= TROP_INF) {
                continue;
            }
            int64_t voff = v * n;
            for (int64_t j = 0; j < n; j++) {
                if (dt[uoff + j] > w + dt[voff + j]) {
                    ok = 0;
                }
                int64_t b_cand = c < db[voff + j] ? c : db[voff + j];
                if (db[uoff + j] < b_cand) {
                    ok = 0;
                }
            }
        }
    }

    VerifyRes res;
    res.trop_sum = trop_sum;
    res.bot_sum = bot_sum;
    res.trop_diam = trop_diam;
    res.bot_min = bot_min;
    res.ok = ok;
    return res;
}

int main(int argc, char **argv) {
    int64_t scale = parse_cli_scale(argc, argv);
    int64_t nn = (int64_t)N_NODES * (int64_t)N_NODES;

    int64_t tot_nodes = 0;
    int64_t tot_edges = 0;
    int64_t tot_trop_sq = 0;
    int64_t tot_bot_sq = 0;
    int64_t tot_ops = 0;
    int64_t tot_trop_sum = 0;
    int64_t tot_bot_sum = 0;
    int64_t max_trop_diam = 0;
    int64_t min_bot_cap = CAP_INF;
    int64_t all_ok = 1;
    Hash64 h = fnv_init();

    for (int64_t iter = 0; iter < scale; iter++) {
        int64_t seed = 1337 + iter * 7919;
        AdjMatrices adj = build_graph_matrices(N_NODES, seed);
        ClosureRes ct = tropical_apsp_squaring(adj.trop, N_NODES);
        ClosureRes cb = bottleneck_apsp_squaring(adj.bot, N_NODES);
        int64_t *ft = floyd_warshall_tropical(adj.trop, N_NODES);
        int64_t *fb = floyd_warshall_bottleneck(adj.bot, N_NODES);
        VerifyRes vr = verify_closures(&adj, ct.dist, cb.dist, ft, fb, N_NODES);

        tot_nodes += N_NODES;
        tot_edges += adj.edges;
        tot_trop_sq += ct.rounds;
        tot_bot_sq += cb.rounds;
        tot_ops += ct.ops + cb.ops;
        tot_trop_sum += vr.trop_sum;
        tot_bot_sum += vr.bot_sum;
        if (vr.trop_diam > max_trop_diam) {
            max_trop_diam = vr.trop_diam;
        }
        if (vr.bot_min < min_bot_cap) {
            min_bot_cap = vr.bot_min;
        }
        if (vr.ok == 0) {
            all_ok = 0;
        }

        h = fnv_step(h, adj.edges);
        h = fnv_step(h, ct.rounds);
        h = fnv_step(h, cb.rounds);
        h = fnv_step(h, ct.ops);
        h = fnv_step(h, cb.ops);
        h = fnv_step(h, vr.ok);
        h = fold_arr(h, ct.dist, nn);
        h = fold_arr(h, cb.dist, nn);

        free(fb);
        free(ft);
        free(cb.dist);
        free(ct.dist);
        free(adj.bot);
        free(adj.trop);
    }

    printf(
        "graph_tropical_semiring_apsp scale=%" PRId64 " nodes=%" PRId64 " edges=%" PRId64
        " trop_sq=%" PRId64 " bot_sq=%" PRId64 " ops=%" PRId64 " trop_sum=%" PRId64
        " bot_sum=%" PRId64 " trop_diam=%" PRId64 " bot_min=%" PRId64 " ok=%" PRId64
        " checksum=%08x%08x\n",
        scale, tot_nodes, tot_edges, tot_trop_sq, tot_bot_sq, tot_ops, tot_trop_sum,
        tot_bot_sum, max_trop_diam, min_bot_cap, all_ok, h.hi, h.lo);
    return all_ok == 1 ? 0 : 1;
}
