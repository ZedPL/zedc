/*
 * Dinic's Blocking-Flow Max-Flow Benchmark (C99 Reference).
 *
 * Solves maximum s-t flow over 32 deterministic layered capacity networks
 * (256 nodes, 1,536 directed edges each) using BFS level graphs and iterative
 * blocking-flow DFS with current-arc pointers and dead-end pruning.
 * Verifies max-flow == min-cut on every network and prints exact aggregates.
 */

#include <stdint.h>
#include <stdio.h>

enum {
    N_NETS = 32,
    N_NODES = 256,
    N_EDGES = 1536,
    HALF_EDGES = 3072,
    SRC_NODE = 0,
    SINK_NODE = 255,
    SRC_DEG = 12,
    INT_DEG = 6,
    INT_LAST = 240,
    LAYER_WIDTH = 16,
    LAST_LAYER_START = 241,
    LAST_LAYER_END = 254,
    LAST_LAYER_WIDTH = 14,
    INF_FLOW = 1000000000
};

static const int64_t M31 = 2147483647LL;
static const int64_t LCG_MUL = 1103515245LL;
static const int64_t LCG_INC = 12345LL;
static const int64_t SEED_BASE = 246353424LL;
static const int64_t SEED_STRIDE = 104729LL;

static int64_t lcg_next(int64_t s) {
    return ((s & M31) * LCG_MUL + LCG_INC) & M31;
}

static void add_edge(
    int64_t *head,
    int64_t *to,
    int64_t *cap,
    int64_t *nxt,
    int64_t *ec,
    int64_t u,
    int64_t v,
    int64_t c
) {
    int64_t fe = (*ec) * 2;
    int64_t re = fe + 1;
    to[fe] = v;
    cap[fe] = c;
    nxt[fe] = head[u];
    head[u] = fe;
    to[re] = u;
    cap[re] = 0;
    nxt[re] = head[v];
    head[v] = re;
    *ec = (*ec) + 1;
}

static void build_network(
    int64_t net_idx,
    int64_t *head,
    int64_t *to,
    int64_t *cap,
    int64_t *nxt
) {
    for (int64_t i = 0; i < N_NODES; ++i) {
        head[i] = -1;
    }
    int64_t rng = (SEED_BASE + net_idx * SEED_STRIDE) & M31;
    int64_t ec = 0;

    for (int64_t k = 0; k < SRC_DEG; ++k) {
        int64_t s1 = lcg_next(rng);
        int64_t s2 = lcg_next(s1);
        rng = s2;
        int64_t v = 1 + (((s1 >> 7) + k) & 15);
        int64_t c = 120 + ((s2 >> 7) % 301);
        add_edge(head, to, cap, nxt, &ec, SRC_NODE, v, c);
    }

    for (int64_t u = 1; u <= INT_LAST; ++u) {
        int64_t layer = (u - 1) / LAYER_WIDTH;
        int64_t pos = (u - 1) % LAYER_WIDTH;
        for (int64_t k = 0; k < INT_DEG; ++k) {
            int64_t s1 = lcg_next(rng);
            int64_t s2 = lcg_next(s1);
            rng = s2;
            int64_t r1 = s1 >> 7;
            int64_t r2 = s2 >> 7;
            int64_t v = 0;
            int64_t c = 0;
            if (k < 4) {
                if (layer < 14) {
                    v = 1 + (layer + 1) * LAYER_WIDTH + ((r1 + k * 3) % LAYER_WIDTH);
                } else {
                    v = LAST_LAYER_START + ((r1 + k * 3) % LAST_LAYER_WIDTH);
                }
                c = 10 + (r2 % 101);
            } else if (k == 4) {
                if (layer < 13) {
                    v = 1 + (layer + 2) * LAYER_WIDTH + (r1 % LAYER_WIDTH);
                } else if (layer == 13) {
                    v = LAST_LAYER_START + (r1 % LAST_LAYER_WIDTH);
                } else {
                    v = SINK_NODE;
                }
                c = 5 + (r2 % 56);
            } else {
                v = 1 + layer * LAYER_WIDTH + ((pos + 1 + (r1 % 15)) % LAYER_WIDTH);
                c = 10 + (r2 % 71);
            }
            add_edge(head, to, cap, nxt, &ec, u, v, c);
        }
    }

    for (int64_t u = LAST_LAYER_START; u <= LAST_LAYER_END; ++u) {
        int64_t pos = u - LAST_LAYER_START;
        for (int64_t k = 0; k < INT_DEG; ++k) {
            int64_t s1 = lcg_next(rng);
            int64_t s2 = lcg_next(s1);
            rng = s2;
            int64_t r1 = s1 >> 7;
            int64_t r2 = s2 >> 7;
            int64_t v = 0;
            int64_t c = 0;
            if (k < 2) {
                v = SINK_NODE;
                c = 60 + (r2 % 181);
            } else {
                v = LAST_LAYER_START + ((pos + 1 + ((r1 + k) % 13)) % LAST_LAYER_WIDTH);
                c = 10 + (r2 % 71);
            }
            add_edge(head, to, cap, nxt, &ec, u, v, c);
        }
    }
}

static int64_t bfs_level_graph(
    const int64_t *head,
    const int64_t *to,
    const int64_t *cap,
    const int64_t *nxt,
    int64_t *level,
    int64_t *queue
) {
    for (int64_t i = 0; i < N_NODES; ++i) {
        level[i] = -1;
    }
    level[SRC_NODE] = 0;
    queue[0] = SRC_NODE;
    int64_t qh = 0;
    int64_t qt = 1;
    while (qh < qt) {
        int64_t u = queue[qh];
        qh += 1;
        int64_t next_lvl = level[u] + 1;
        int64_t e = head[u];
        while (e != -1) {
            int64_t v = to[e];
            if (cap[e] > 0 && level[v] < 0) {
                level[v] = next_lvl;
                queue[qt] = v;
                qt += 1;
            }
            e = nxt[e];
        }
    }
    return level[SINK_NODE] >= 0 ? 1 : 0;
}

typedef struct {
    int64_t pushed;
    int64_t augments;
} PhaseRes;

static PhaseRes dfs_blocking_flow(
    const int64_t *head,
    const int64_t *to,
    int64_t *cap,
    const int64_t *nxt,
    int64_t *level,
    int64_t *cur,
    int64_t *st_u,
    int64_t *st_pe
) {
    for (int64_t i = 0; i < N_NODES; ++i) {
        cur[i] = head[i];
    }
    int64_t top = 0;
    st_u[0] = SRC_NODE;
    st_pe[0] = -1;
    int64_t pushed = 0;
    int64_t augments = 0;

    while (top >= 0) {
        int64_t u = st_u[top];
        if (u == SINK_NODE) {
            int64_t bn = INF_FLOW;
            int64_t back_top = top;
            for (int64_t k = 1; k <= top; ++k) {
                int64_t c = cap[st_pe[k]];
                if (c < bn) {
                    bn = c;
                    back_top = k;
                }
            }
            for (int64_t k = 1; k <= top; ++k) {
                int64_t e = st_pe[k];
                cap[e] -= bn;
                cap[e ^ 1] += bn;
            }
            pushed += bn;
            augments += 1;
            top = back_top - 1;
        } else {
            int64_t need_lvl = level[u] + 1;
            int64_t e = cur[u];
            while (e != -1 && (cap[e] <= 0 || level[to[e]] != need_lvl)) {
                e = nxt[e];
            }
            cur[u] = e;
            if (e != -1) {
                top += 1;
                st_u[top] = to[e];
                st_pe[top] = e;
            } else {
                level[u] = -1;
                top -= 1;
                if (top >= 0) {
                    int64_t pu = st_u[top];
                    int64_t pe = cur[pu];
                    if (pe != -1) {
                        cur[pu] = nxt[pe];
                    }
                }
            }
        }
    }

    PhaseRes res;
    res.pushed = pushed;
    res.augments = augments;
    return res;
}

static int64_t verify_min_cut(
    const int64_t *to,
    const int64_t *cap,
    const int64_t *level
) {
    int64_t cut_cap = 0;
    for (int64_t e = 0; e < N_EDGES; ++e) {
        int64_t fe = e * 2;
        int64_t re = fe + 1;
        int64_t u = to[re];
        int64_t v = to[fe];
        if (level[u] >= 0 && level[v] < 0) {
            cut_cap += cap[fe] + cap[re];
        }
    }
    return cut_cap;
}

int main(void) {
    int64_t head[N_NODES];
    int64_t to[HALF_EDGES];
    int64_t cap[HALF_EDGES];
    int64_t nxt[HALF_EDGES];
    int64_t level[N_NODES];
    int64_t queue[N_NODES];
    int64_t cur[N_NODES];
    int64_t st_u[N_NODES];
    int64_t st_pe[N_NODES];

    int64_t total_flow = 0;
    int64_t total_phases = 0;
    int64_t total_augments = 0;
    int64_t cut_ok = 0;

    for (int64_t net = 0; net < N_NETS; ++net) {
        build_network(net, head, to, cap, nxt);
        int64_t net_flow = 0;
        int64_t phases = 0;
        int64_t augments = 0;
        while (bfs_level_graph(head, to, cap, nxt, level, queue)) {
            phases += 1;
            PhaseRes pr = dfs_blocking_flow(head, to, cap, nxt, level, cur, st_u, st_pe);
            net_flow += pr.pushed;
            augments += pr.augments;
        }
        int64_t cut_cap = verify_min_cut(to, cap, level);
        if (cut_cap == net_flow) {
            cut_ok += 1;
        }
        total_flow += net_flow;
        total_phases += phases;
        total_augments += augments;
    }

    printf(
        "w96_dinic_maxflow nets=%d nodes=%d edges=%d "
        "total_flow=%lld total_phases=%lld total_augments=%lld cut_ok=%lld\n",
        N_NETS,
        N_NODES,
        N_EDGES,
        (long long)total_flow,
        (long long)total_phases,
        (long long)total_augments,
        (long long)cut_ok
    );
    return cut_ok == N_NETS ? 0 : 1;
}
