/* Deterministic OSPF/IS-IS Link-State SPF + ECMP Compressed Prefix-Trie FIB Simulator (C99). */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    N_ROUTERS = 64,
    MAX_DEG = 8,
    N_PFX_PER_RTR = 4,
    N_PFX = N_ROUTERS * N_PFX_PER_RTR,
    MAX_ECMP = 4,
    INF_DIST = 1000000000,
    N_EPOCHS = 16,
    PKTS_PER_EPOCH = 4096,
    TRIE_MAX_NODES = 1024,
    HEAP_CAP = 1024
};

static const int64_t U32_MASK = 4294967295LL;
static const int64_t FNV_INIT_HI = 3421674724LL;
static const int64_t FNV_INIT_LO = 2216829733LL;

typedef struct {
    int64_t adj[N_ROUTERS * MAX_DEG * 3];
    int64_t deg[N_ROUTERS];
    int64_t lsa_seq[N_ROUTERS];
    int64_t pfx[N_PFX * 3];
    int64_t dist[N_ROUTERS];
    int64_t ecmp_cnt[N_ROUTERS];
    int64_t ecmp_nh[N_ROUTERS * MAX_ECMP];
    int64_t trie[TRIE_MAX_NODES * 5];
    int64_t fib[N_PFX * 6];
    int64_t tsz;
    int64_t tsplits;
    int64_t heap[HEAP_CAP * 2];
    int64_t hsz;
    int64_t pops;
    int64_t relaxes;
} RoutingSim;

static int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) & 2147483647LL;
}

static void fnv_u32(int64_t *hi, int64_t *lo, int64_t v) {
    int64_t h = *hi;
    int64_t l = *lo;
    for (int k = 0; k < 4; k++) {
        int64_t x = l ^ ((v >> (k * 8)) & 255LL);
        int64_t p = x * 435LL;
        h = (h * 435LL + (p >> 32) + (x & 16777215LL) * 256LL) & U32_MASK;
        l = p & U32_MASK;
    }
    *hi = h;
    *lo = l;
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    int64_t acc = 0;
    int ok = (s != NULL && s[0] != '\0');
    for (int i = 0; ok && s[i] != '\0'; i++) {
        unsigned char b = (unsigned char)s[i];
        if (b >= '0' && b <= '9' && acc <= 100000LL) {
            acc = acc * 10LL + (int64_t)(b - '0');
        } else {
            ok = 0;
        }
    }
    return (ok && acc > 0 && acc <= 1000000LL) ? acc : def_val;
}

static int64_t extract_bits(int64_t ip, int64_t start, int64_t len) {
    int64_t shift = 32LL - start - len;
    int64_t mask = (len == 32LL) ? U32_MASK : ((1LL << len) - 1LL);
    return (ip >> shift) & mask;
}

static void add_edge(RoutingSim *s, int64_t u, int64_t v, int64_t cost) {
    int64_t d = s->deg[u];
    if (d < MAX_DEG) {
        int64_t idx = (u * MAX_DEG + d) * 3;
        s->adj[idx] = v;
        s->adj[idx + 1] = cost;
        s->adj[idx + 2] = 1;
        s->deg[u] = d + 1;
    }
}

static void build_topology(RoutingSim *s, int64_t r) {
    memset(s->deg, 0, sizeof(s->deg));
    for (int64_t i = 0; i < N_ROUTERS * MAX_DEG * 3; i++) {
        s->adj[i] = -1;
    }
    for (int64_t u = 0; u < N_ROUTERS; u++) {
        s->lsa_seq[u] = 1;
        int64_t x = u & 7LL;
        int64_t y = u >> 3;
        int64_t e = y * 8 + ((x + 1) & 7LL);
        int64_t w = y * 8 + ((x + 7) & 7LL);
        int64_t so = ((y + 1) & 7LL) * 8 + x;
        int64_t no = ((y + 7) & 7LL) * 8 + x;
        int64_t ch = (((x + y + r) % 3) + 1) * 10;
        int64_t cv = (((x * 2 + y + r) % 3) + 1) * 10;
        add_edge(s, u, e, ch);
        add_edge(s, u, w, ch);
        add_edge(s, u, so, cv);
        add_edge(s, u, no, cv);
        int64_t d1 = (((y + 1) & 7LL) * 8) + ((x + 1) & 7LL);
        int64_t d2 = (((y + 2) & 7LL) * 8) + ((x + 3) & 7LL);
        int64_t c1 = 15 + (((u + r) % 3) * 10);
        int64_t c2 = 20 + (((u * 3 + r) % 3) * 10);
        add_edge(s, u, d1, c1);
        add_edge(s, u, d2, c2);
    }
}

static void build_prefixes(RoutingSim *s, int64_t r) {
    for (int64_t u = 0; u < N_ROUTERS; u++) {
        int64_t b0 = (10LL << 24) | (u << 16);
        int64_t b1 = (10LL << 24) | ((u & 31LL) << 16) | (((u >> 1) & 15LL) << 12);
        int64_t oct2 = (u * 7 + r) & 63LL;
        int64_t oct3 = (u * 13 + 5 + r * 3) & 255LL;
        int64_t b2 = (10LL << 24) | (oct2 << 16) | (oct3 << 8);
        int64_t b3 = b2 | ((u & 7LL) << 5);
        int64_t idx = u * N_PFX_PER_RTR * 3;
        s->pfx[idx + 0] = b0;
        s->pfx[idx + 1] = 16;
        s->pfx[idx + 2] = u;
        s->pfx[idx + 3] = b1;
        s->pfx[idx + 4] = 20;
        s->pfx[idx + 5] = u;
        s->pfx[idx + 6] = b2;
        s->pfx[idx + 7] = 24;
        s->pfx[idx + 8] = u;
        s->pfx[idx + 9] = b3;
        s->pfx[idx + 10] = 27;
        s->pfx[idx + 11] = u;
    }
}

static int64_t ecmp_insert_one(int64_t *nh, int64_t *cnt, int64_t v, int64_t c) {
    int64_t base = v * MAX_ECMP;
    int64_t n = cnt[v];
    for (int64_t i = 0; i < n; i++) {
        if (nh[base + i] == c) {
            return 0;
        }
    }
    if (n < MAX_ECMP) {
        int64_t pos = n;
        while (pos > 0 && nh[base + pos - 1] > c) {
            nh[base + pos] = nh[base + pos - 1];
            pos--;
        }
        nh[base + pos] = c;
        cnt[v] = n + 1;
        return 1;
    }
    if (c < nh[base + MAX_ECMP - 1]) {
        int64_t pos = MAX_ECMP - 1;
        while (pos > 0 && nh[base + pos - 1] > c) {
            nh[base + pos] = nh[base + pos - 1];
            pos--;
        }
        nh[base + pos] = c;
        return 1;
    }
    return 0;
}

static int64_t ecmp_merge(RoutingSim *s, int64_t u, int64_t v, int64_t replace) {
    if (replace) {
        s->ecmp_cnt[v] = 0;
    }
    if (u == 0) {
        return ecmp_insert_one(s->ecmp_nh, s->ecmp_cnt, v, v);
    }
    int64_t changed = 0;
    int64_t cn = s->ecmp_cnt[u];
    for (int64_t i = 0; i < cn; i++) {
        if (ecmp_insert_one(s->ecmp_nh, s->ecmp_cnt, v, s->ecmp_nh[u * MAX_ECMP + i])) {
            changed = 1;
        }
    }
    return changed;
}

static int64_t heap_less(const int64_t *h, int64_t a, int64_t b) {
    int64_t da = h[a * 2];
    int64_t db = h[b * 2];
    if (da != db) {
        return da < db;
    }
    return h[a * 2 + 1] < h[b * 2 + 1];
}

static void heap_push(RoutingSim *s, int64_t d, int64_t u) {
    if (s->hsz >= HEAP_CAP) {
        return;
    }
    int64_t i = s->hsz++;
    s->heap[i * 2] = d;
    s->heap[i * 2 + 1] = u;
    while (i > 0) {
        int64_t p = (i - 1) >> 1;
        if (heap_less(s->heap, i, p)) {
            int64_t td = s->heap[p * 2];
            int64_t tu = s->heap[p * 2 + 1];
            s->heap[p * 2] = s->heap[i * 2];
            s->heap[p * 2 + 1] = s->heap[i * 2 + 1];
            s->heap[i * 2] = td;
            s->heap[i * 2 + 1] = tu;
            i = p;
        } else {
            break;
        }
    }
}

static void heap_pop(RoutingSim *s, int64_t *out_d, int64_t *out_u) {
    *out_d = s->heap[0];
    *out_u = s->heap[1];
    s->hsz--;
    if (s->hsz > 0) {
        s->heap[0] = s->heap[s->hsz * 2];
        s->heap[1] = s->heap[s->hsz * 2 + 1];
        int64_t i = 0;
        for (;;) {
            int64_t l = i * 2 + 1;
            int64_t r = i * 2 + 2;
            int64_t best = i;
            if (l < s->hsz && heap_less(s->heap, l, best)) {
                best = l;
            }
            if (r < s->hsz && heap_less(s->heap, r, best)) {
                best = r;
            }
            if (best == i) {
                break;
            }
            int64_t td = s->heap[i * 2];
            int64_t tu = s->heap[i * 2 + 1];
            s->heap[i * 2] = s->heap[best * 2];
            s->heap[i * 2 + 1] = s->heap[best * 2 + 1];
            s->heap[best * 2] = td;
            s->heap[best * 2 + 1] = tu;
            i = best;
        }
    }
}

static void relax_edge(RoutingSim *s, int64_t u, int64_t d, int64_t v, int64_t c) {
    int64_t nd = d + c;
    s->relaxes++;
    if (nd < s->dist[v]) {
        s->dist[v] = nd;
        ecmp_merge(s, u, v, 1);
        heap_push(s, nd, v);
    } else if (nd == s->dist[v]) {
        if (ecmp_merge(s, u, v, 0)) {
            heap_push(s, nd, v);
        }
    }
}

static void dijkstra_run(RoutingSim *s) {
    while (s->hsz > 0) {
        int64_t d = 0;
        int64_t u = 0;
        heap_pop(s, &d, &u);
        s->pops++;
        if (d > s->dist[u]) {
            continue;
        }
        int64_t du = s->deg[u];
        for (int64_t k = 0; k < du; k++) {
            int64_t idx = (u * MAX_DEG + k) * 3;
            if (s->adj[idx + 2] != 0) {
                relax_edge(s, u, d, s->adj[idx], s->adj[idx + 1]);
            }
        }
    }
}

static void spf_full(RoutingSim *s) {
    for (int64_t i = 0; i < N_ROUTERS; i++) {
        s->dist[i] = INF_DIST;
        s->ecmp_cnt[i] = 0;
    }
    s->dist[0] = 0;
    s->ecmp_cnt[0] = 1;
    s->ecmp_nh[0] = 0;
    s->hsz = 0;
    heap_push(s, 0, 0);
    dijkstra_run(s);
}

static int64_t spf_inc_improve(RoutingSim *s, int64_t u, int64_t v, int64_t new_c) {
    s->hsz = 0;
    relax_edge(s, u, s->dist[u], v, new_c);
    if (s->hsz > 0) {
        dijkstra_run(s);
        return 1;
    }
    return 0;
}

static void spf_inc_degrade(RoutingSim *s, int64_t v) {
    int64_t dirty[N_ROUTERS];
    memset(dirty, 0, sizeof(dirty));
    if (v != 0) {
        dirty[v] = 1;
    }
    int64_t changed = 1;
    while (changed) {
        changed = 0;
        for (int64_t u = 0; u < N_ROUTERS; u++) {
            if (!dirty[u] || s->dist[u] >= INF_DIST) {
                continue;
            }
            int64_t du = s->deg[u];
            for (int64_t k = 0; k < du; k++) {
                int64_t idx = (u * MAX_DEG + k) * 3;
                if (s->adj[idx + 2] == 0) {
                    continue;
                }
                int64_t w = s->adj[idx];
                if (w != 0 && !dirty[w] && s->dist[u] + s->adj[idx + 1] == s->dist[w]) {
                    dirty[w] = 1;
                    changed = 1;
                }
            }
        }
    }
    for (int64_t x = 1; x < N_ROUTERS; x++) {
        if (dirty[x]) {
            s->dist[x] = INF_DIST;
            s->ecmp_cnt[x] = 0;
        }
    }
    s->hsz = 0;
    for (int64_t a = 0; a < N_ROUTERS; a++) {
        if (dirty[a] || s->dist[a] >= INF_DIST) {
            continue;
        }
        int64_t da = s->deg[a];
        for (int64_t k = 0; k < da; k++) {
            int64_t idx = (a * MAX_DEG + k) * 3;
            if (s->adj[idx + 2] != 0 && dirty[s->adj[idx]]) {
                relax_edge(s, a, s->dist[a], s->adj[idx], s->adj[idx + 1]);
            }
        }
    }
    dijkstra_run(s);
}

static int64_t trie_alloc(RoutingSim *s, int64_t sl, int64_t sv, int64_t fib_id) {
    int64_t id = s->tsz++;
    int64_t base = id * 5;
    s->trie[base + 0] = -1;
    s->trie[base + 1] = -1;
    s->trie[base + 2] = sl;
    s->trie[base + 3] = sv;
    s->trie[base + 4] = fib_id;
    return id;
}

static void trie_insert(RoutingSim *s, int64_t pfx, int64_t plen, int64_t fib_id) {
    if (plen == 0) {
        s->trie[4] = fib_id;
        return;
    }
    int64_t cur = 0;
    int64_t depth = 0;
    while (depth < plen) {
        int64_t b = (pfx >> (31 - depth)) & 1LL;
        int64_t nxt = s->trie[cur * 5 + b];
        if (nxt < 0) {
            int64_t rem = plen - depth - 1;
            int64_t sv = (rem > 0) ? extract_bits(pfx, depth + 1, rem) : 0;
            int64_t nn = trie_alloc(s, rem, sv, fib_id);
            s->trie[cur * 5 + b] = nn;
            return;
        }
        int64_t d1 = depth + 1;
        int64_t sl = s->trie[nxt * 5 + 2];
        int64_t sv = s->trie[nxt * 5 + 3];
        int64_t rem_p = plen - d1;
        int64_t cmp_len = (rem_p < sl) ? rem_p : sl;
        int64_t m = 0;
        while (m < cmp_len) {
            int64_t bp = (pfx >> (31 - (d1 + m))) & 1LL;
            int64_t bs = (sv >> (sl - 1 - m)) & 1LL;
            if (bp != bs) {
                break;
            }
            m++;
        }
        if (m < sl) {
            s->tsplits++;
            int64_t mid_sv = (m > 0) ? (sv >> (sl - m)) : 0;
            int64_t old_b = (sv >> (sl - 1 - m)) & 1LL;
            int64_t old_rem = sl - m - 1;
            int64_t old_sv = (old_rem > 0) ? (sv & ((1LL << old_rem) - 1LL)) : 0;
            s->trie[nxt * 5 + 2] = old_rem;
            s->trie[nxt * 5 + 3] = old_sv;
            int64_t mid_fib = (m == rem_p) ? fib_id : -1;
            int64_t mid = trie_alloc(s, m, mid_sv, mid_fib);
            s->trie[cur * 5 + b] = mid;
            s->trie[mid * 5 + old_b] = nxt;
            if (m < rem_p) {
                int64_t new_b = 1 - old_b;
                int64_t new_rem = rem_p - m - 1;
                int64_t new_sv = (new_rem > 0) ? extract_bits(pfx, d1 + m + 1, new_rem) : 0;
                int64_t nn = trie_alloc(s, new_rem, new_sv, fib_id);
                s->trie[mid * 5 + new_b] = nn;
            }
            return;
        }
        int64_t d2 = d1 + sl;
        if (d2 == plen) {
            s->trie[nxt * 5 + 4] = fib_id;
            return;
        }
        cur = nxt;
        depth = d2;
    }
}

static int64_t build_fib_trie(RoutingSim *s) {
    s->tsz = 0;
    s->tsplits = 0;
    trie_alloc(s, 0, 0, -1);
    int64_t ecmp_routes = 0;
    for (int64_t p = 0; p < N_PFX; p++) {
        int64_t orig = s->pfx[p * 3 + 2];
        int64_t d = s->dist[orig];
        if (d >= INF_DIST || s->ecmp_cnt[orig] <= 0) {
            continue;
        }
        int64_t fb = p * 6;
        int64_t nc = s->ecmp_cnt[orig];
        s->fib[fb + 0] = d;
        s->fib[fb + 1] = nc;
        for (int64_t k = 0; k < MAX_ECMP; k++) {
            s->fib[fb + 2 + k] = (k < nc) ? s->ecmp_nh[orig * MAX_ECMP + k] : 0;
        }
        if (nc > 1) {
            ecmp_routes++;
        }
        trie_insert(s, s->pfx[p * 3], s->pfx[p * 3 + 1], p);
    }
    return ecmp_routes;
}

static int64_t trie_lookup(const RoutingSim *s, int64_t ip) {
    int64_t cur = 0;
    int64_t depth = 0;
    int64_t best = s->trie[4];
    while (depth < 32) {
        int64_t b = (ip >> (31 - depth)) & 1LL;
        int64_t nxt = s->trie[cur * 5 + b];
        if (nxt < 0) {
            break;
        }
        depth++;
        int64_t sl = s->trie[nxt * 5 + 2];
        if (sl > 0) {
            if (depth + sl > 32) {
                break;
            }
            if (extract_bits(ip, depth, sl) != s->trie[nxt * 5 + 3]) {
                break;
            }
            depth += sl;
        }
        cur = nxt;
        if (s->trie[cur * 5 + 4] >= 0) {
            best = s->trie[cur * 5 + 4];
        }
    }
    return best;
}

static void sim_packets(const RoutingSim *s, int64_t *seed, int64_t *tot) {
    int64_t sd = *seed;
    int64_t hi = tot[10];
    int64_t lo = tot[11];
    int64_t fwd = 0;
    int64_t ecmp = 0;
    int64_t drop = 0;
    for (int64_t i = 0; i < PKTS_PER_EPOCH; i++) {
        sd = lcg_next(sd);
        int64_t r1 = sd;
        sd = lcg_next(sd);
        int64_t r2 = sd;
        sd = lcg_next(sd);
        int64_t r3 = sd;
        int64_t src_ip = ((172LL << 24) | ((r2 & 255LL) << 16) | (((r2 >> 8) & 65535LL))) & U32_MASK;
        int64_t dst_ip = 0;
        if ((r1 & 7LL) != 0) {
            int64_t p = (r1 >> 3) & (N_PFX - 1);
            int64_t bp = s->pfx[p * 3];
            int64_t plen = s->pfx[p * 3 + 1];
            int64_t hmask = (1LL << (32 - plen)) - 1LL;
            dst_ip = (bp | (r3 & hmask)) & U32_MASK;
        } else {
            int64_t top = ((r1 & 16LL) != 0) ? 10LL : 192LL;
            dst_ip = ((top << 24) | (r3 & 16777215LL)) & U32_MASK;
        }
        int64_t fid = trie_lookup(s, dst_ip);
        if (fid >= 0) {
            int64_t fb = fid * 6;
            int64_t nc = s->fib[fb + 1];
            int64_t fh = (((src_ip * 1103515245LL) & U32_MASK) ^ ((dst_ip * 1664525LL) & U32_MASK) ^ r3) & U32_MASK;
            int64_t nh = s->fib[fb + 2 + (fh % nc)];
            int64_t met = s->fib[fb + 0];
            fwd++;
            if (nc > 1) {
                ecmp++;
            }
            fnv_u32(&hi, &lo, ((nh << 16) | (met & 65535LL)) & U32_MASK);
        } else {
            drop++;
            fnv_u32(&hi, &lo, (dst_ip ^ 1437226410LL) & U32_MASK);
        }
    }
    *seed = sd;
    tot[6] += fwd;
    tot[7] += ecmp;
    tot[8] += drop;
    tot[10] = hi;
    tot[11] = lo;
}

static void run_round(int64_t r, int64_t *tot) {
    RoutingSim sim;
    memset(&sim, 0, sizeof(sim));
    build_topology(&sim, r);
    build_prefixes(&sim, r);
    int64_t seed = (246813579LL + r * 1103515245LL) & 2147483647LL;
    int64_t ecmp_routes = 0;

    for (int64_t ep = 0; ep < N_EPOCHS; ep++) {
        int64_t rebuild = 0;
        if (ep == 0) {
            spf_full(&sim);
            tot[0]++;
            rebuild = 1;
        } else {
            seed = lcg_next(seed);
            int64_t u = (seed >> 4) & (N_ROUTERS - 1);
            int64_t k = (seed >> 10) % sim.deg[u];
            int64_t kind = seed & 3LL;
            int64_t idx = (u * MAX_DEG + k) * 3;
            int64_t v = sim.adj[idx];
            int64_t old_c = sim.adj[idx + 1];
            int64_t old_up = sim.adj[idx + 2];
            int64_t new_c = old_c;
            int64_t new_up = old_up;
            if (kind == 0) {
                new_up = 0;
            } else if (kind == 1) {
                new_up = 1;
                new_c = 10 + ((seed >> 14) % 3) * 5;
            } else if (kind == 2) {
                new_up = 1;
                new_c = (old_c > 10) ? (old_c - 5) : 5;
            } else {
                new_up = 1;
                new_c = old_c + 15;
            }
            sim.adj[idx + 1] = new_c;
            sim.adj[idx + 2] = new_up;
            sim.lsa_seq[u]++;
            tot[9]++;

            int64_t du = sim.dist[u];
            int64_t dv = sim.dist[v];
            if (du >= INF_DIST) {
                tot[2]++;
            } else if (new_up == 1 && (old_up == 0 || new_c < old_c) && du + new_c <= dv) {
                if (spf_inc_improve(&sim, u, v, new_c)) {
                    tot[1]++;
                    rebuild = 1;
                } else {
                    tot[2]++;
                }
            } else if (old_up == 1 && (new_up == 0 || new_c > old_c) && du + old_c == dv) {
                spf_inc_degrade(&sim, v);
                tot[1]++;
                rebuild = 1;
            } else {
                tot[2]++;
            }
        }
        if (rebuild) {
            ecmp_routes = build_fib_trie(&sim);
            tot[3] += ecmp_routes;
            tot[4] += sim.tsz;
            tot[5] += sim.tsplits;
        }
        sim_packets(&sim, &seed, tot);
    }
    tot[12] += sim.pops;
    tot[13] += sim.relaxes;
}

int main(int argc, char **argv) {
    int64_t scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int64_t tot[14];
    memset(tot, 0, sizeof(tot));
    tot[10] = FNV_INIT_HI;
    tot[11] = FNV_INIT_LO;

    for (int64_t r = 0; r < scale; r++) {
        run_round(r, tot);
    }

    printf("bgp_spf_routing_sim scale=%lld routers=%d prefixes=%d epochs=%lld\n",
           (long long)scale, N_ROUTERS, N_PFX, (long long)(scale * N_EPOCHS));
    printf("spf full=%lld inc=%lld noop=%lld lsa_events=%lld heap_pops=%lld relaxes=%lld\n",
           (long long)tot[0], (long long)tot[1], (long long)tot[2], (long long)tot[9],
           (long long)tot[12], (long long)tot[13]);
    printf("fib ecmp_routes=%lld trie_nodes=%lld trie_splits=%lld\n",
           (long long)tot[3], (long long)tot[4], (long long)tot[5]);
    printf("packets fwd=%lld ecmp=%lld drop=%lld fnv64=%08llx%08llx\n",
           (long long)tot[6], (long long)tot[7], (long long)tot[8],
           (unsigned long long)tot[10], (unsigned long long)tot[11]);
    return 0;
}
