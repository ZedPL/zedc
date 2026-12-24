/*
 * Deterministic Monte Carlo Tree Search (MCTS) Connect-4 AI Benchmark (C99 Reference).
 *
 * Runs N * 16 self-play Connect-4 positions (6x7 Pascal Pons 49-bit bitboard) with 256
 * UCB1 MCTS playouts per position, tactical 1-ply win detection in deterministic xorshift32
 * rollouts, range-reduced polynomial natural logarithm (zero libm transcendental drift),
 * hardware sqrt, and 64-bit FNV-1a checksums over every move decision.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static const int POSITIONS_PER_SCALE = 16;
static const int PLAYOUTS = 256;
static const int MAX_NODES = 264;
static const uint64_t FULL_MASK = 279258638311359ULL;
static const double UCB_C = 1.4142135623730951;
static const int COL_ORDER[7] = {3, 2, 4, 1, 5, 0, 6};
static const uint32_t RNG_INIT = 2463534242U;

static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

static inline uint64_t fnv64_byte(uint64_t h, uint32_t b) {
    return (h ^ (uint64_t)(b & 0xFFu)) * FNV64_PRIME;
}

static inline uint64_t fnv64_u32(uint64_t h, uint32_t u) {
    h = fnv64_byte(h, u & 0xFFu);
    h = fnv64_byte(h, (u >> 8) & 0xFFu);
    h = fnv64_byte(h, (u >> 16) & 0xFFu);
    h = fnv64_byte(h, (u >> 24) & 0xFFu);
    return h;
}

static inline uint32_t xorshift32(uint32_t s) {
    s ^= s << 13;
    s ^= s >> 17;
    s ^= s << 5;
    return s;
}

/* Deterministic range-reduced natural logarithm with zero libm drift. */
static double det_ln(double x) {
    int k = 0;
    double m = x;
    while (m >= 1.4142135623730951) {
        m = m * 0.5;
        k += 1;
    }
    while (m < 0.7071067811865476) {
        m = m * 2.0;
        k -= 1;
    }
    double s = (m - 1.0) / (m + 1.0);
    double s2 = s * s;
    double p = 1.0 / 15.0;
    p = 1.0 / 13.0 + s2 * p;
    p = 1.0 / 11.0 + s2 * p;
    p = 1.0 / 9.0 + s2 * p;
    p = 1.0 / 7.0 + s2 * p;
    p = 1.0 / 5.0 + s2 * p;
    p = 1.0 / 3.0 + s2 * p;
    p = 1.0 + s2 * p;
    return 2.0 * s * p + (double)k * 0.6931471805599453;
}

static inline uint64_t col_bottom(int c) { return 1ULL << (c * 7); }
static inline uint64_t col_top(int c) { return 1ULL << (c * 7 + 5); }
static inline int can_play(uint64_t mask, int c) { return (mask & col_top(c)) == 0ULL; }
static inline uint64_t play_col_mask(uint64_t mask, int c) { return mask | (mask + col_bottom(c)); }

static inline int has_won(uint64_t pos) {
    uint64_t m = pos & (pos >> 1);
    if ((m & (m >> 2)) != 0ULL) return 1;
    m = pos & (pos >> 7);
    if ((m & (m >> 14)) != 0ULL) return 1;
    m = pos & (pos >> 8);
    if ((m & (m >> 16)) != 0ULL) return 1;
    m = pos & (pos >> 6);
    if ((m & (m >> 12)) != 0ULL) return 1;
    return 0;
}

static inline int legal_mask(uint64_t mask) {
    int lm = 0;
    for (int c = 0; c < 7; c++) {
        if (can_play(mask, c)) lm |= (1 << c);
    }
    return lm;
}

typedef struct {
    uint64_t n_cur[264];
    uint64_t n_mask[264];
    int n_parent[264];
    int n_visits[264];
    int n_wins2[264];
    int n_term[264];
    int n_untried[264];
    int n_child[264 * 7];
    int node_cnt;
} MctsTree;

static void init_node(MctsTree *t, int idx, uint64_t cur, uint64_t mask, int parent, int term) {
    t->n_cur[idx] = cur;
    t->n_mask[idx] = mask;
    t->n_parent[idx] = parent;
    t->n_visits[idx] = 0;
    t->n_wins2[idx] = 0;
    t->n_term[idx] = term;
    t->n_untried[idx] = (term == 0) ? legal_mask(mask) : 0;
    int base = idx * 7;
    for (int c = 0; c < 7; c++) {
        t->n_child[base + c] = -1;
    }
}

static int best_ucb_child(const MctsTree *t, int u) {
    double ln_p = det_ln((double)t->n_visits[u]);
    int base = u * 7;
    int best_ch = -1;
    double best_sc = -1.0;
    for (int k = 0; k < 7; k++) {
        int c = COL_ORDER[k];
        int ch = t->n_child[base + c];
        if (ch >= 0) {
            double vis = (double)t->n_visits[ch];
            double q = (double)t->n_wins2[ch] / (2.0 * vis);
            double sc = q + UCB_C * sqrt(ln_p / vis);
            if (best_ch < 0 || sc > best_sc) {
                best_ch = ch;
                best_sc = sc;
            }
        }
    }
    return best_ch;
}

static int pick_first_untried(int untried) {
    for (int k = 0; k < 7; k++) {
        int c = COL_ORDER[k];
        if ((untried & (1 << c)) != 0) return c;
    }
    return -1;
}

static int rollout(uint64_t cur, uint64_t mask, uint32_t *rng_io, int64_t *plies_io) {
    uint32_t r = *rng_io;
    int64_t plies = 0;
    int turn = 0;
    for (;;) {
        int win_col = -1;
        int cnt = 0;
        for (int k = 0; k < 7; k++) {
            int c = COL_ORDER[k];
            if (can_play(mask, c)) {
                uint64_t nm = play_col_mask(mask, c);
                if (has_won(cur | (nm ^ mask))) {
                    win_col = c;
                    break;
                }
                cnt++;
            }
        }
        if (win_col >= 0) {
            *rng_io = r;
            *plies_io += plies + 1;
            return (turn == 1) ? 2 : 0;
        }
        if (cnt == 0) {
            *rng_io = r;
            *plies_io += plies;
            return 1;
        }
        r = xorshift32(r);
        int pick = (int)(r % (uint32_t)cnt);
        int chosen = 0;
        int seen = 0;
        for (int k = 0; k < 7; k++) {
            int c = COL_ORDER[k];
            if (can_play(mask, c)) {
                if (seen == pick) {
                    chosen = c;
                    break;
                }
                seen++;
            }
        }
        uint64_t nm = play_col_mask(mask, chosen);
        plies += 1;
        if (nm == FULL_MASK) {
            *rng_io = r;
            *plies_io += plies;
            return 1;
        }
        cur = cur ^ mask;
        mask = nm;
        turn = 1 - turn;
    }
}

typedef struct {
    int best_col;
    int best_vis;
    int best_w2;
    int nodes;
    int64_t rollout_plies;
} SearchResult;

static SearchResult mcts_search(MctsTree *t, uint64_t root_cur, uint64_t root_mask,
                                int playouts, uint32_t *rng_io) {
    init_node(t, 0, root_cur, root_mask, -1, 0);
    t->node_cnt = 1;
    int64_t total_plies = 0;

    for (int it = 0; it < playouts; it++) {
        int u = 0;
        while (t->n_term[u] == 0 && t->n_untried[u] == 0) {
            u = best_ucb_child(t, u);
        }
        if (t->n_term[u] == 0 && t->n_untried[u] != 0 && t->node_cnt < MAX_NODES) {
            int c = pick_first_untried(t->n_untried[u]);
            t->n_untried[u] &= ~(1 << c);
            uint64_t p_cur = t->n_cur[u];
            uint64_t p_mask = t->n_mask[u];
            uint64_t nm = play_col_mask(p_mask, c);
            int won = has_won(p_cur | (nm ^ p_mask));
            int term = won ? 1 : ((nm == FULL_MASK) ? 2 : 0);
            int nid = t->node_cnt++;
            init_node(t, nid, p_cur ^ p_mask, nm, u, term);
            t->n_child[u * 7 + c] = nid;
            u = nid;
        }
        int val;
        if (t->n_term[u] == 1) {
            val = 2;
        } else if (t->n_term[u] == 2) {
            val = 1;
        } else {
            val = rollout(t->n_cur[u], t->n_mask[u], rng_io, &total_plies);
        }
        int node = u;
        while (node >= 0) {
            t->n_visits[node] += 1;
            t->n_wins2[node] += val;
            val = 2 - val;
            node = t->n_parent[node];
        }
    }

    int best_col = 3;
    int best_vis = -1;
    int best_w2 = -1;
    for (int k = 0; k < 7; k++) {
        int c = COL_ORDER[k];
        int ch = t->n_child[c];
        if (ch >= 0) {
            int vis = t->n_visits[ch];
            int w2 = t->n_wins2[ch];
            if (vis > best_vis || (vis == best_vis && w2 > best_w2)) {
                best_col = c;
                best_vis = vis;
                best_w2 = w2;
            }
        }
    }

    SearchResult res;
    res.best_col = best_col;
    res.best_vis = best_vis;
    res.best_w2 = best_w2;
    res.nodes = t->node_cnt;
    res.rollout_plies = total_plies;
    return res;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !*s) return def_val;
    int acc = 0;
    for (const char *p = s; *p; p++) {
        if (*p < '0' || *p > '9') return def_val;
        int next = acc * 10 + (*p - '0');
        if (next > 1000000) return def_val;
        acc = next;
    }
    return (acc > 0) ? acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int total_pos = scale * POSITIONS_PER_SCALE;

    MctsTree *tree = (MctsTree *)malloc(sizeof(MctsTree));
    if (!tree) return 1;

    uint64_t cur = 0ULL;
    uint64_t mask = 0ULL;
    int side = 0;
    uint32_t rng = RNG_INIT;

    int64_t total_nodes = 0;
    int64_t total_plies = 0;
    int p1_wins = 0;
    int p2_wins = 0;
    int draws = 0;
    uint64_t chk = FNV64_OFFSET;

    for (int p = 0; p < total_pos; p++) {
        SearchResult sr = mcts_search(tree, cur, mask, PLAYOUTS, &rng);
        total_nodes += sr.nodes;
        total_plies += sr.rollout_plies;
        chk = fnv64_u32(chk, (uint32_t)p);
        chk = fnv64_u32(chk, (uint32_t)sr.best_col);
        chk = fnv64_u32(chk, (uint32_t)sr.best_vis);
        chk = fnv64_u32(chk, (uint32_t)sr.best_w2);
        chk = fnv64_u32(chk, (uint32_t)sr.nodes);

        uint64_t nmask = play_col_mask(mask, sr.best_col);
        int won = has_won(cur | (nmask ^ mask));
        if (won) {
            if (side == 0) p1_wins++;
            else p2_wins++;
            cur = 0ULL;
            mask = 0ULL;
            side = 0;
        } else if (nmask == FULL_MASK) {
            draws++;
            cur = 0ULL;
            mask = 0ULL;
            side = 0;
        } else {
            cur = cur ^ mask;
            mask = nmask;
            side = 1 - side;
        }
    }

    free(tree);

    printf("mcts_connect4 scale=%d positions=%d playouts=%d\n",
           scale, total_pos, PLAYOUTS);
    printf("result total_nodes=%lld rollout_plies=%lld p1_wins=%d p2_wins=%d draws=%d fnv64=%016llx\n",
           (long long)total_nodes,
           (long long)total_plies,
           p1_wins,
           p2_wins,
           draws,
           (unsigned long long)chk);
    return 0;
}
