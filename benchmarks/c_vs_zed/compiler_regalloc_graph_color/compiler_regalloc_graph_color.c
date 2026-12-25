/* Chaitin-Briggs Iterated Register Coalescing (IRC) Graph-Coloring Register Allocator Benchmark.
 * Deterministic synthetic CFGs -> iterative liveness -> interference + move graph ->
 * simplify / Briggs+George coalescing / freeze / spill-cost heuristic / biased optimistic select ->
 * independent graph-coloring verifier + FNV-1a-64 checksum.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    V = 56,
    PRE = 4,
    K = 10,
    NB = 20,
    IPB = 6,
    NI = NB * IPB,
    MAX_MV = 48,
    OP_ALU = 0,
    OP_MOV = 1,
    OP_LOAD = 2,
    OP_CALL = 3
};

static const uint64_t M56 = ((uint64_t)1 << 56) - 1;
static const uint64_t PRE_MASK = ((uint64_t)1 << PRE) - 1;
static const uint64_t M32 = 0xffffffffULL;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} U64;

typedef struct {
    int succ0[NB];
    int succ1[NB];
    int depth[NB];
    int op[NI];
    int dst[NI];
    int s1[NI];
    int s2[NI];
    int mv_u[MAX_MV];
    int mv_v[MAX_MV];
    int mv_w[MAX_MV];
    int nm;
} Cfg;

typedef struct {
    uint64_t adj[V];
    int64_t sc[V];
    int mv_u[MAX_MV];
    int mv_v[MAX_MV];
    int nm;
} Graph;

typedef struct {
    int color[V];
    int coalesced;
    int frozen;
    int pot_spills;
    int actual_spills;
    int rescued;
    int biased;
    int moves_elim;
    int64_t spill_cost;
} AllocRes;

static inline int64_t lcg(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static inline int pop56(uint64_t x) {
    x = x - ((x >> 1) & 0x0055555555555555ULL);
    x = (x & 0x0033333333333333ULL) + ((x >> 2) & 0x0033333333333333ULL);
    x = (x + (x >> 4)) & 0x000f0f0f0f0f0f0fULL;
    x = x + (x >> 8);
    x = x + (x >> 16);
    return (int)((x + (x >> 32)) & 63ULL);
}

static inline U64 fnv_b(U64 h, int64_t b) {
    uint64_t lo = ((uint64_t)h.lo ^ (uint64_t)(b & 255)) & M32;
    uint64_t lp = lo * 435ULL;
    uint64_t hi = ((uint64_t)h.hi * 435ULL + lo * 256ULL + (lp >> 32)) & M32;
    U64 r;
    r.hi = (uint32_t)hi;
    r.lo = (uint32_t)(lp & M32);
    return r;
}

static inline U64 fnv_u32(U64 h, int64_t v) {
    h = fnv_b(h, v);
    h = fnv_b(h, v >> 8);
    h = fnv_b(h, v >> 16);
    return fnv_b(h, v >> 24);
}

static inline U64 fnv_i64(U64 h, int64_t v) {
    h = fnv_u32(h, v & (int64_t)M32);
    return fnv_u32(h, (v >> 32) & (int64_t)M32);
}

static int parse_pos_int(const char *s, int defv) {
    if (!s || !s[0]) return defv;
    int64_t a = 0;
    for (int i = 0; s[i] != '\0'; ++i) {
        int c = (unsigned char)s[i];
        if (c < '0' || c > '9' || a > 1000000) return defv;
        a = a * 10 + (c - '0');
    }
    return (a > 0 && a <= 1000000) ? (int)a : defv;
}

static void gen_cfg(int64_t seed0, Cfg *cfg) {
    int64_t s = seed0;
    for (int b = 0; b < NB; ++b) {
        cfg->succ0[b] = (b + 1 < NB) ? (b + 1) : -1;
        cfg->succ1[b] = -1;
        cfg->depth[b] = 0;
    }
    for (int b = 1; b < NB - 1; ++b) {
        s = lcg(s);
        int r = (int)((s >> 16) & 7);
        if (r < 3 && b + 2 < NB) {
            cfg->succ1[b] = b + 2;
        } else if (r == 3 && b >= 3) {
            int hd = b - (int)(((s >> 8) & 3) + 1);
            if (hd < 1) hd = 1;
            cfg->succ1[b] = hd;
            for (int k = hd; k <= b; ++k) {
                if (cfg->depth[k] < 2) cfg->depth[k] += 1;
            }
        }
    }
    cfg->nm = 0;
    for (int b = 0; b < NB; ++b) {
        int w = (cfg->depth[b] == 2) ? 100 : ((cfg->depth[b] == 1) ? 10 : 1);
        int base_reg = (b * 2) % (V - PRE);
        for (int j = 0; j < IPB; ++j) {
            int idx = b * IPB + j;
            s = lcg(s);
            int kind = (int)((s >> 16) % 10);
            int op = (kind < 5) ? OP_ALU : ((kind < 8) ? OP_MOV : ((kind == 8) ? OP_LOAD : OP_CALL));
            s = lcg(s);
            int dst = PRE + (int)((base_reg + (((s >> 12) + j) % 18)) % (V - PRE));
            if (op == OP_MOV && ((s >> 20) & 3) == 0) {
                dst = (int)((s >> 22) % PRE);
            }
            s = lcg(s);
            int s1 = PRE + (int)((base_reg + ((s >> 12) % 18)) % (V - PRE));
            if (op == OP_MOV && dst >= PRE && ((s >> 20) & 3) == 0) {
                s1 = (int)((s >> 22) % PRE);
            }
            s = lcg(s);
            int s2 = (op == OP_ALU || op == OP_CALL)
                         ? (PRE + (int)((base_reg + (((s >> 12) + 5) % 18)) % (V - PRE)))
                         : -1;
            if (op == OP_MOV && dst == s1) {
                s1 = PRE + ((s1 - PRE + 1) % (V - PRE));
            }
            cfg->op[idx] = op;
            cfg->dst[idx] = dst;
            cfg->s1[idx] = s1;
            cfg->s2[idx] = s2;
            if (op == OP_MOV && cfg->nm < MAX_MV && dst != s1) {
                cfg->mv_u[cfg->nm] = dst;
                cfg->mv_v[cfg->nm] = s1;
                cfg->mv_w[cfg->nm] = w;
                cfg->nm += 1;
            }
        }
    }
}

static void build_graph(const Cfg *cfg, Graph *g) {
    uint64_t use_b[NB], def_b[NB], live_in[NB], live_out[NB];
    int64_t uses_w[V], defs_w[V];
    int non_remat[V];
    for (int v = 0; v < V; ++v) {
        g->adj[v] = 0;
        uses_w[v] = 0;
        defs_w[v] = 0;
        non_remat[v] = 0;
    }
    for (int b = 0; b < NB; ++b) {
        uint64_t ub = 0, db = 0;
        int w = (cfg->depth[b] == 2) ? 100 : ((cfg->depth[b] == 1) ? 10 : 1);
        for (int j = 0; j < IPB; ++j) {
            int idx = b * IPB + j;
            int op = cfg->op[idx];
            int d = cfg->dst[idx];
            int s1 = cfg->s1[idx];
            int s2 = cfg->s2[idx];
            if (s1 >= 0) {
                uint64_t m1 = (uint64_t)1 << s1;
                if ((db & m1) == 0) ub |= m1;
                uses_w[s1] += w;
            }
            if (s2 >= 0) {
                uint64_t m2 = (uint64_t)1 << s2;
                if ((db & m2) == 0) ub |= m2;
                uses_w[s2] += w;
            }
            if (d >= 0) {
                db |= (uint64_t)1 << d;
                defs_w[d] += w;
                if (op != OP_LOAD) non_remat[d] = 1;
            }
        }
        use_b[b] = ub;
        def_b[b] = db;
        live_in[b] = 0;
        live_out[b] = 0;
    }
    int changed = 1;
    int iter = 0;
    while (changed && iter < 32) {
        changed = 0;
        iter += 1;
        for (int b = NB - 1; b >= 0; --b) {
            uint64_t out = 0;
            if (cfg->succ0[b] >= 0) out |= live_in[cfg->succ0[b]];
            if (cfg->succ1[b] >= 0) out |= live_in[cfg->succ1[b]];
            uint64_t in = use_b[b] | (out & (M56 ^ def_b[b]));
            if (out != live_out[b] || in != live_in[b]) {
                live_out[b] = out;
                live_in[b] = in;
                changed = 1;
            }
        }
    }
    /* Precolored registers mutually interfere */
    for (int r = 0; r < PRE; ++r) {
        g->adj[r] |= PRE_MASK ^ ((uint64_t)1 << r);
    }
    for (int b = 0; b < NB; ++b) {
        uint64_t live = live_out[b];
        for (int j = IPB - 1; j >= 0; --j) {
            int idx = b * IPB + j;
            int op = cfg->op[idx];
            int d = cfg->dst[idx];
            int s1 = cfg->s1[idx];
            int s2 = cfg->s2[idx];
            uint64_t interf = live;
            if (op == OP_MOV && s1 >= 0) {
                interf &= M56 ^ ((uint64_t)1 << s1);
            }
            if (d >= 0) {
                uint64_t dm = (uint64_t)1 << d;
                uint64_t m = interf & (M56 ^ dm);
                g->adj[d] |= m;
                uint64_t tmp = m;
                while (tmp != 0) {
                    int u = __builtin_ctzll(tmp);
                    g->adj[u] |= dm;
                    tmp &= tmp - 1;
                }
                live &= M56 ^ dm;
            }
            if (op == OP_CALL) {
                uint64_t across = live & (M56 ^ PRE_MASK);
                for (int r = 0; r < PRE; ++r) {
                    g->adj[r] |= across;
                }
                uint64_t tmp = across;
                while (tmp != 0) {
                    int u = __builtin_ctzll(tmp);
                    g->adj[u] |= PRE_MASK;
                    tmp &= tmp - 1;
                }
            }
            if (s1 >= 0) live |= (uint64_t)1 << s1;
            if (s2 >= 0) live |= (uint64_t)1 << s2;
        }
    }
    for (int v = 0; v < V; ++v) {
        if (v < PRE) {
            g->sc[v] = 1000000000LL;
        } else {
            int64_t raw = uses_w[v] * 2 + defs_w[v] * 3;
            int64_t adj_c = non_remat[v] ? raw : ((raw * 3) / 4);
            g->sc[v] = (adj_c > 0) ? adj_c : 1;
        }
    }
    g->nm = cfg->nm;
    for (int i = 0; i < cfg->nm; ++i) {
        g->mv_u[i] = cfg->mv_u[i];
        g->mv_v[i] = cfg->mv_v[i];
    }
}

static int find_alias(const int *alias, int u) {
    int x = u;
    while (alias[x] != x) x = alias[x];
    return x;
}

static void run_irc(const Graph *g, AllocRes *res) {
    uint64_t adj[V];
    int64_t sc[V];
    int deg[V], alias[V], mv_deg[V], stack[V], is_pot[V];
    int mv_u[MAX_MV], mv_v[MAX_MV], mv_st[MAX_MV];
    uint64_t active = M56 ^ PRE_MASK;
    for (int v = 0; v < V; ++v) {
        adj[v] = g->adj[v];
        sc[v] = g->sc[v];
        deg[v] = pop56(adj[v]);
        alias[v] = v;
        mv_deg[v] = 0;
        is_pot[v] = 0;
    }
    int nm = g->nm;
    for (int i = 0; i < nm; ++i) {
        int u = g->mv_u[i];
        int v = g->mv_v[i];
        mv_u[i] = u;
        mv_v[i] = v;
        if (u == v || ((adj[u] >> v) & 1ULL) != 0ULL) {
            mv_st[i] = 2; /* constrained */
        } else {
            mv_st[i] = 0; /* active */
            mv_deg[u] += 1;
            mv_deg[v] += 1;
        }
    }
    int sp = 0;
    int coalesced = 0, frozen = 0, pot_spills = 0;

    while (active != 0) {
        /* 1. Simplify: lowest-id active non-move-related node with deg < K */
        int simp = -1;
        for (int v = PRE; v < V; ++v) {
            if (((active >> v) & 1ULL) != 0ULL && mv_deg[v] == 0 && deg[v] < K) {
                simp = v;
                break;
            }
        }
        if (simp >= 0) {
            uint64_t sm = (uint64_t)1 << simp;
            active &= M56 ^ sm;
            stack[sp++] = simp;
            uint64_t nb = adj[simp] & active;
            for (int u = PRE; u < V; ++u) {
                if (((nb >> u) & 1ULL) != 0ULL) deg[u] -= 1;
            }
            continue;
        }

        /* 2. Coalesce: Briggs (temp-temp) or George (precolored-temp) */
        int did_coal = 0;
        for (int i = 0; i < nm; ++i) {
            if (mv_st[i] != 0) continue;
            int u = find_alias(alias, mv_u[i]);
            int v = find_alias(alias, mv_v[i]);
            if (v < PRE && u >= PRE) {
                int t = u; u = v; v = t;
            }
            if (u == v || (u < PRE && v < PRE) || ((adj[u] >> v) & 1ULL) != 0ULL ||
                (v >= PRE && ((active >> v) & 1ULL) == 0ULL) ||
                (u >= PRE && ((active >> u) & 1ULL) == 0ULL)) {
                mv_st[i] = 2;
                mv_deg[u] -= 1;
                mv_deg[v] -= 1;
                did_coal = 1;
                break;
            }
            int safe = 0;
            if (u < PRE) {
                /* George criterion: every active neighbor t of v either interferes with u or has deg[t] < K */
                safe = 1;
                uint64_t nb = adj[v] & (active | PRE_MASK);
                for (int t = 0; t < V; ++t) {
                    if (((nb >> t) & 1ULL) != 0ULL && t != u) {
                        if (t >= PRE && ((adj[u] >> t) & 1ULL) == 0ULL && deg[t] >= K) {
                            safe = 0;
                            break;
                        }
                    }
                }
            } else {
                /* Briggs criterion: combined active+pre neighbors with resulting deg >= K is < K */
                uint64_t nb_u = adj[u] & (active | PRE_MASK);
                uint64_t nb_v = adj[v] & (active | PRE_MASK);
                uint64_t both = nb_u & nb_v;
                uint64_t uni = (nb_u | nb_v) & (M56 ^ (((uint64_t)1 << u) | ((uint64_t)1 << v)));
                int hi = 0;
                for (int t = 0; t < V; ++t) {
                    if (((uni >> t) & 1ULL) != 0ULL) {
                        if (t < PRE) {
                            hi += 1;
                        } else {
                            int eff_d = deg[t] - (((both >> t) & 1ULL) != 0ULL ? 1 : 0);
                            if (eff_d >= K) hi += 1;
                        }
                    }
                }
                safe = (hi < K);
            }
            if (safe) {
                /* Merge v into u */
                uint64_t vm = (uint64_t)1 << v;
                uint64_t um = (uint64_t)1 << u;
                active &= M56 ^ vm;
                alias[v] = u;
                mv_st[i] = 1;
                mv_deg[u] += mv_deg[v] - 2;
                mv_deg[v] = 0;
                if (u >= PRE) sc[u] += sc[v];
                uint64_t v_nb = adj[v] & (active | PRE_MASK);
                for (int t = 0; t < V; ++t) {
                    if (((v_nb >> t) & 1ULL) != 0ULL && t != u) {
                        if (((adj[u] >> t) & 1ULL) != 0ULL) {
                            /* Shared neighbor: degree drops by 1 */
                            if (t >= PRE) deg[t] -= 1;
                        } else {
                            /* New edge (u, t) replaces (v, t) */
                            adj[u] |= (uint64_t)1 << t;
                            adj[t] |= um;
                            if (u >= PRE) deg[u] += 1;
                        }
                        adj[t] &= M56 ^ vm;
                    }
                }
                adj[u] &= M56 ^ vm;
                adj[v] = 0;
                coalesced += 1;
                did_coal = 1;
                break;
            }
        }
        if (did_coal) continue;

        /* 3. Freeze: lowest-deg active move-related node with deg < K */
        int frz = -1;
        for (int v = PRE; v < V; ++v) {
            if (((active >> v) & 1ULL) != 0ULL && mv_deg[v] > 0 && deg[v] < K) {
                if (frz < 0 || deg[v] < deg[frz] || (deg[v] == deg[frz] && sc[v] < sc[frz])) {
                    frz = v;
                }
            }
        }
        if (frz >= 0) {
            for (int i = 0; i < nm; ++i) {
                if (mv_st[i] != 0) continue;
                int u = find_alias(alias, mv_u[i]);
                int v = find_alias(alias, mv_v[i]);
                if (u == frz || v == frz) {
                    mv_st[i] = 3; /* frozen */
                    mv_deg[u] -= 1;
                    mv_deg[v] -= 1;
                }
            }
            frozen += 1;
            continue;
        }

        /* 4. Potential spill: minimize spill_cost * 1024 / (deg + 1) */
        int vic = -1;
        int64_t best_metric = 0;
        for (int v = PRE; v < V; ++v) {
            if (((active >> v) & 1ULL) != 0ULL) {
                int64_t metric = (sc[v] * 1024LL) / (int64_t)(deg[v] + 1);
                if (vic < 0 || metric < best_metric ||
                    (metric == best_metric && deg[v] > deg[vic])) {
                    vic = v;
                    best_metric = metric;
                }
            }
        }
        uint64_t vm = (uint64_t)1 << vic;
        active &= M56 ^ vm;
        stack[sp++] = vic;
        is_pot[vic] = 1;
        pot_spills += 1;
        /* Freeze moves incident to vic so neighbors don't keep stale mv_deg */
        for (int i = 0; i < nm; ++i) {
            if (mv_st[i] != 0) continue;
            int u = find_alias(alias, mv_u[i]);
            int v = find_alias(alias, mv_v[i]);
            if (u == vic || v == vic) {
                mv_st[i] = 3;
                mv_deg[u] -= 1;
                mv_deg[v] -= 1;
            }
        }
        uint64_t nb = adj[vic] & active;
        for (int u = PRE; u < V; ++u) {
            if (((nb >> u) & 1ULL) != 0ULL) deg[u] -= 1;
        }
    }

    /* 5. Select: biased + optimistic coloring */
    for (int v = 0; v < V; ++v) {
        res->color[v] = (v < PRE) ? v : -1;
    }
    int actual_spills = 0, rescued = 0, biased = 0;
    int64_t spill_cost = 0;
    for (int k = sp - 1; k >= 0; --k) {
        int v = stack[k];
        int used = 0;
        uint64_t nb = adj[v];
        for (int u = 0; u < V; ++u) {
            if (((nb >> u) & 1ULL) != 0ULL) {
                int cu = res->color[find_alias(alias, u)];
                if (cu >= 0) used |= (1 << cu);
            }
        }
        /* Try biased color from a move partner */
        int chosen = -1;
        for (int i = 0; i < nm; ++i) {
            int a = find_alias(alias, mv_u[i]);
            int b = find_alias(alias, mv_v[i]);
            int p = (a == v) ? b : ((b == v) ? a : -1);
            if (p >= 0 && p != v) {
                int cp = res->color[p];
                if (cp >= 0 && ((used >> cp) & 1) == 0) {
                    chosen = cp;
                    biased += 1;
                    break;
                }
            }
        }
        if (chosen < 0) {
            for (int c = 0; c < K; ++c) {
                if (((used >> c) & 1) == 0) {
                    chosen = c;
                    break;
                }
            }
        }
        if (chosen >= 0) {
            res->color[v] = chosen;
            if (is_pot[v]) rescued += 1;
        } else {
            res->color[v] = -2;
            actual_spills += 1;
            spill_cost += sc[v];
        }
    }
    for (int v = PRE; v < V; ++v) {
        int root = find_alias(alias, v);
        if (root != v) res->color[v] = res->color[root];
    }
    int moves_elim = 0;
    for (int i = 0; i < nm; ++i) {
        int cu = res->color[g->mv_u[i]];
        int cv = res->color[g->mv_v[i]];
        if (cu >= 0 && cu == cv) moves_elim += 1;
    }
    res->coalesced = coalesced;
    res->frozen = frozen;
    res->pot_spills = pot_spills;
    res->actual_spills = actual_spills;
    res->rescued = rescued;
    res->biased = biased;
    res->moves_elim = moves_elim;
    res->spill_cost = spill_cost;
}

static int verify_coloring(const Graph *g, const AllocRes *res) {
    int err = 0;
    for (int r = 0; r < PRE; ++r) {
        if (res->color[r] != r) err += 1;
    }
    for (int u = 0; u < V; ++u) {
        int cu = res->color[u];
        if (cu < 0) continue;
        if (cu >= K) { err += 1; continue; }
        uint64_t nb = g->adj[u];
        for (int v = u + 1; v < V; ++v) {
            if (((nb >> v) & 1ULL) != 0ULL && res->color[v] == cu) {
                err += 1;
            }
        }
    }
    return err;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int nf = scale * 128;
    int64_t tot_coal = 0, tot_frz = 0, tot_pot = 0, tot_sp = 0;
    int64_t tot_res = 0, tot_bias = 0, tot_melim = 0, tot_cost = 0, tot_err = 0;
    U64 h;
    h.hi = 3421674724U;
    h.lo = 2216829733U;

    Cfg cfg;
    Graph g;
    AllocRes res;
    for (int f = 0; f < nf; ++f) {
        int64_t seed = (271828183LL + (int64_t)f * 2654435LL) & 2147483647LL;
        gen_cfg(seed, &cfg);
        build_graph(&cfg, &g);
        run_irc(&g, &res);
        int ev = verify_coloring(&g, &res);
        tot_coal += res.coalesced;
        tot_frz += res.frozen;
        tot_pot += res.pot_spills;
        tot_sp += res.actual_spills;
        tot_res += res.rescued;
        tot_bias += res.biased;
        tot_melim += res.moves_elim;
        tot_cost += res.spill_cost;
        tot_err += ev;

        h = fnv_u32(h, res.coalesced);
        h = fnv_u32(h, res.frozen);
        h = fnv_u32(h, res.pot_spills);
        h = fnv_u32(h, res.actual_spills);
        h = fnv_u32(h, res.rescued);
        h = fnv_u32(h, res.biased);
        h = fnv_u32(h, res.moves_elim);
        h = fnv_i64(h, res.spill_cost);
        h = fnv_u32(h, ev);
        for (int v = 0; v < V; ++v) {
            h = fnv_b(h, res.color[v] + 4);
        }
    }
    static const char HEX[] = "0123456789abcdef";
    char hex[17];
    for (int i = 0; i < 16; ++i) {
        uint32_t w = (i < 8) ? h.hi : h.lo;
        hex[i] = HEX[(w >> ((7 - (i & 7)) * 4)) & 15U];
    }
    hex[16] = '\0';
    printf("compiler_regalloc_graph_color scale=%d funcs=%d blocks=%d vregs=%d kregs=%d\n",
           scale, nf, NB, V, K);
    printf("result coalesced=%lld frozen=%lld pot_spills=%lld actual_spills=%lld rescued=%lld "
           "biased=%lld moves_elim=%lld spill_cost=%lld verify_err=%lld fnv64=%s\n",
           (long long)tot_coal, (long long)tot_frz, (long long)tot_pot, (long long)tot_sp,
           (long long)tot_res, (long long)tot_bias, (long long)tot_melim, (long long)tot_cost,
           (long long)tot_err, hex);
    return 0;
}
