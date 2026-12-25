/* Deterministic Monte Carlo Tree Search (MCTS) with UCB1/UCT Selection,
 * Tree Expansion, Tactical Board Evaluation Rollouts, and Backpropagation
 * on 6x6 Los Alamos Tactical Chess-Grid Positions.
 */

#include <inttypes.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define BOARD_N 36
#define SUITES 8
#define SIMS_PER_POS 768
#define ROLLOUT_DEPTH 14
#define MAX_NODES 800
#define MAX_EDGES 49152
#define MAX_MOVES 128

static const double UCB_C = 1.4142135623730951;
static const uint32_t RNG_INIT = 2463534242u;

static const int PIECE_VAL[6] = {0, 100, 320, 500, 900, 20000};

static const int PST_CENTER[36] = {
    0,  4,  8,  8,  4,  0,
    4, 14, 22, 22, 14,  4,
    8, 22, 32, 32, 22,  8,
    8, 22, 32, 32, 22,  8,
    4, 14, 22, 22, 14,  4,
    0,  4,  8,  8,  4,  0
};

static const int KN_DR[8] = {-2, -2, -1, -1, 1, 1, 2, 2};
static const int KN_DC[8] = {-1, 1, -2, 2, -2, 2, -1, 1};
static const int DIR_DR[8] = {-1, 1, 0, 0, -1, -1, 1, 1};
static const int DIR_DC[8] = {0, 0, -1, 1, -1, 1, -1, 1};

/* 8 curated 6x6 Los Alamos tactical chess positions (row 0 = White back rank). */
static const int SUITE_BOARDS[SUITES][BOARD_N] = {
    /* 0: Standard 6x6 opening */
    {
        3,  2,  4,  5,  2,  3,
        1,  1,  1,  1,  1,  1,
        0,  0,  0,  0,  0,  0,
        0,  0,  0,  0,  0,  0,
       -1, -1, -1, -1, -1, -1,
       -3, -2, -4, -5, -2, -3
    },
    /* 1: Center tactical clash */
    {
        3,  0,  4,  5,  0,  3,
        1,  1,  0,  0,  1,  1,
        0,  2,  1,  1,  2,  0,
        0, -2, -1, -1, -2,  0,
       -1, -1,  0,  0, -1, -1,
       -3,  0, -4, -5,  0, -3
    },
    /* 2: Knight fork & outpost */
    {
        3,  0,  0,  5,  0,  3,
        1,  1,  4,  0,  1,  1,
        0,  0,  2,  1,  0,  0,
        0, -1, -2,  2, -1,  0,
       -1,  0, -4, -1,  0, -1,
       -3,  0,  0, -5,  0, -3
    },
    /* 3: Open rook file battle */
    {
        0,  3,  0,  5,  3,  0,
        1,  0,  1,  4,  0,  1,
        0,  1,  2,  0,  1,  0,
        0, -1,  0, -2, -1,  0,
       -1,  0, -4, -1,  0, -1,
        0, -3,  0, -5, -3,  0
    },
    /* 4: Passed pawn race */
    {
        3,  0,  0,  5,  0,  0,
        0,  1,  0,  0,  1,  0,
        0,  0,  1,  0,  0,  1,
       -1,  0,  0, -1,  0,  0,
        0, -1,  0,  0, -1,  0,
        0,  0, -5,  0,  0, -3
    },
    /* 5: Queen & knight king hunt */
    {
        3,  0,  0,  0,  5,  0,
        1,  1,  0,  1,  1,  1,
        0,  2,  4,  0,  2,  0,
        0, -1, -2, -4,  0,  0,
       -1,  0, -1,  0, -1, -1,
       -3,  0,  0,  0, -5,  0
    },
    /* 6: Rook + knight tactical endgame */
    {
        0,  0,  3,  0,  5,  0,
        1,  0,  0,  1,  0,  1,
        0,  2,  1,  0,  0,  0,
        0,  0, -1, -2,  0,  0,
       -1,  0,  0,  0, -1, -1,
        0, -3,  0,  0, -5,  0
    },
    /* 7: Asymmetric Q vs R+N+P imbalance */
    {
        0,  0,  4,  5,  0,  0,
        1,  1,  0,  1,  1,  0,
        0,  0,  1,  0,  0,  1,
        0, -1, -2, -1,  0,  0,
       -1,  0, -3,  0, -1, -1,
        0,  0, -3, -5,  0,  0
    }
};

static inline uint32_t xorshift32(uint32_t s) {
    s ^= s << 13;
    s ^= s >> 17;
    s ^= s << 5;
    return s;
}

static inline uint64_t fnv64_byte(uint64_t h, uint32_t b) {
    h ^= (uint64_t)(b & 255u);
    return h * 1099511628211ULL;
}

static inline uint64_t fnv64_u32(uint64_t h, uint32_t v) {
    h = fnv64_byte(h, v & 255u);
    h = fnv64_byte(h, (v >> 8) & 255u);
    h = fnv64_byte(h, (v >> 16) & 255u);
    h = fnv64_byte(h, (v >> 24) & 255u);
    return h;
}

/* Deterministic range-reduced natural logarithm (zero libm drift). */
static double det_ln(double x) {
    double m = x;
    int k = 0;
    while (m >= 1.4142135623730951) {
        m *= 0.5;
        k += 1;
    }
    while (m < 0.7071067811865476) {
        m *= 2.0;
        k -= 1;
    }
    double s = (m - 1.0) / (m + 1.0);
    double s2 = s * s;
    double p = 1.0 + s2 * (1.0 / 3.0 + s2 * (1.0 / 5.0 + s2 * (1.0 / 7.0 +
        s2 * (1.0 / 9.0 + s2 * (1.0 / 11.0 + s2 * (1.0 / 13.0 + s2 * (1.0 / 15.0)))))));
    return 2.0 * s * p + (double)k * 0.6931471805599453;
}

static inline int abs_i(int x) { return x < 0 ? -x : x; }

static int score_move(const int *bd, int from, int to, int side) {
    int p = abs_i(bd[from]);
    int vic = abs_i(bd[to]);
    int sc = PST_CENTER[to] - PST_CENTER[from];
    if (vic > 0) {
        sc += PIECE_VAL[vic] * 10 - PIECE_VAL[p];
    }
    if (p == 1) {
        int tr = to / 6;
        if ((side == 1 && tr == 5) || (side == -1 && tr == 0)) {
            sc += 800;
        }
    }
    return sc;
}

static int gen_moves(const int *bd, int side, int *mvs, int *scs, int sort_moves) {
    int cnt = 0;
    for (int sq = 0; sq < BOARD_N; sq++) {
        int pc = bd[sq];
        if (pc * side <= 0) {
            continue;
        }
        int pt = abs_i(pc);
        int r = sq / 6;
        int c = sq % 6;
        if (pt == 1) {
            int nr = r + side;
            if (nr >= 0 && nr < 6) {
                int to = nr * 6 + c;
                if (bd[to] == 0 && cnt < MAX_MOVES) {
                    mvs[cnt] = sq * 64 + to;
                    scs[cnt] = score_move(bd, sq, to, side);
                    cnt++;
                }
                if (c > 0) {
                    int tc = nr * 6 + (c - 1);
                    if (bd[tc] * side < 0 && cnt < MAX_MOVES) {
                        mvs[cnt] = sq * 64 + tc;
                        scs[cnt] = score_move(bd, sq, tc, side);
                        cnt++;
                    }
                }
                if (c < 5) {
                    int tc = nr * 6 + (c + 1);
                    if (bd[tc] * side < 0 && cnt < MAX_MOVES) {
                        mvs[cnt] = sq * 64 + tc;
                        scs[cnt] = score_move(bd, sq, tc, side);
                        cnt++;
                    }
                }
            }
        } else if (pt == 2) {
            for (int d = 0; d < 8; d++) {
                int nr = r + KN_DR[d];
                int nc = c + KN_DC[d];
                if (nr >= 0 && nr < 6 && nc >= 0 && nc < 6) {
                    int to = nr * 6 + nc;
                    if (bd[to] * side <= 0 && cnt < MAX_MOVES) {
                        mvs[cnt] = sq * 64 + to;
                        scs[cnt] = score_move(bd, sq, to, side);
                        cnt++;
                    }
                }
            }
        } else if (pt == 3 || pt == 4) {
            int dmax = (pt == 3) ? 4 : 8;
            for (int d = 0; d < dmax; d++) {
                int nr = r + DIR_DR[d];
                int nc = c + DIR_DC[d];
                while (nr >= 0 && nr < 6 && nc >= 0 && nc < 6) {
                    int to = nr * 6 + nc;
                    int dst = bd[to];
                    if (dst * side > 0) {
                        break;
                    }
                    if (cnt < MAX_MOVES) {
                        mvs[cnt] = sq * 64 + to;
                        scs[cnt] = score_move(bd, sq, to, side);
                        cnt++;
                    }
                    if (dst != 0) {
                        break;
                    }
                    nr += DIR_DR[d];
                    nc += DIR_DC[d];
                }
            }
        } else if (pt == 5) {
            for (int d = 0; d < 8; d++) {
                int nr = r + DIR_DR[d];
                int nc = c + DIR_DC[d];
                if (nr >= 0 && nr < 6 && nc >= 0 && nc < 6) {
                    int to = nr * 6 + nc;
                    if (bd[to] * side <= 0 && cnt < MAX_MOVES) {
                        mvs[cnt] = sq * 64 + to;
                        scs[cnt] = score_move(bd, sq, to, side);
                        cnt++;
                    }
                }
            }
        }
    }
    if (sort_moves && cnt > 1) {
        for (int i = 1; i < cnt; i++) {
            int km = mvs[i];
            int ks = scs[i];
            int j = i - 1;
            while (j >= 0 && (scs[j] < ks || (scs[j] == ks && mvs[j] > km))) {
                mvs[j + 1] = mvs[j];
                scs[j + 1] = scs[j];
                j--;
            }
            mvs[j + 1] = km;
            scs[j + 1] = ks;
        }
    }
    return cnt;
}

/* Applies move on board and returns captured piece type (0..5). */
static int apply_move(int *bd, int mv, int side) {
    int from = mv / 64;
    int to = mv % 64;
    int pc = bd[from];
    int cap = abs_i(bd[to]);
    int pt = abs_i(pc);
    int tr = to / 6;
    if (pt == 1 && ((side == 1 && tr == 5) || (side == -1 && tr == 0))) {
        pc = side * 4;
    }
    bd[to] = pc;
    bd[from] = 0;
    return cap;
}

static double eval_board(const int *bd, int perspective) {
    int score = 0;
    for (int sq = 0; sq < BOARD_N; sq++) {
        int pc = bd[sq];
        if (pc == 0) {
            continue;
        }
        int sgn = (pc > 0) ? 1 : -1;
        int pt = abs_i(pc);
        int r = sq / 6;
        int adv = (sgn == 1) ? r : (5 - r);
        int v = PIECE_VAL[pt];
        if (pt == 1) {
            v += adv * 18 + PST_CENTER[sq] / 2;
        } else if (pt == 2 || pt == 4) {
            v += PST_CENTER[sq];
        } else if (pt == 3) {
            v += PST_CENTER[sq] / 2 + adv * 4;
        } else if (pt == 5) {
            v += (5 - adv) * 8;
        }
        score += sgn * v;
    }
    double cp = (double)(score * perspective);
    double acp = cp < 0.0 ? -cp : cp;
    return 0.5 + 0.5 * (cp / (acp + 400.0));
}

typedef struct {
    int n_parent[MAX_NODES];
    int n_move[MAX_NODES];
    int n_visits[MAX_NODES];
    double n_val[MAX_NODES];
    int n_first[MAX_NODES];
    int n_ecnt[MAX_NODES];
    int n_exp[MAX_NODES];
    int n_term[MAX_NODES];
    int e_move[MAX_EDGES];
    int e_child[MAX_EDGES];
    int node_cnt;
    int edge_cnt;
} MctsTree;

static int alloc_node(MctsTree *t, const int *bd, int side, int parent, int mv, int term,
                      int *mvs, int *scs) {
    int u = t->node_cnt;
    t->node_cnt = u + 1;
    t->n_parent[u] = parent;
    t->n_move[u] = mv;
    t->n_visits[u] = 0;
    t->n_val[u] = 0.0;
    t->n_exp[u] = 0;
    t->n_term[u] = term;
    if (term != 0) {
        t->n_first[u] = t->edge_cnt;
        t->n_ecnt[u] = 0;
        return u;
    }
    int cnt = gen_moves(bd, side, mvs, scs, 1);
    if (cnt == 0) {
        t->n_term[u] = 2;
        t->n_first[u] = t->edge_cnt;
        t->n_ecnt[u] = 0;
        return u;
    }
    int avail = MAX_EDGES - t->edge_cnt;
    if (cnt > avail) {
        cnt = avail;
    }
    int base = t->edge_cnt;
    t->n_first[u] = base;
    t->n_ecnt[u] = cnt;
    for (int i = 0; i < cnt; i++) {
        t->e_move[base + i] = mvs[i];
        t->e_child[base + i] = -1;
    }
    t->edge_cnt = base + cnt;
    return u;
}

static int best_ucb_edge(const MctsTree *t, int u) {
    double ln_p = det_ln((double)t->n_visits[u]);
    int base = t->n_first[u];
    int exp_n = t->n_exp[u];
    int best_e = base;
    double best_sc = -1.0;
    for (int i = 0; i < exp_n; i++) {
        int ch = t->e_child[base + i];
        double vis = (double)t->n_visits[ch];
        double q = t->n_val[ch] / vis;
        double sc = q + UCB_C * sqrt(ln_p / vis);
        if (i == 0 || sc > best_sc) {
            best_sc = sc;
            best_e = base + i;
        }
    }
    return best_e;
}

typedef struct {
    double val;
    int plies;
    int caps;
    int mate;
    uint32_t rng;
} RolloutRes;

/* Runs tactical rollout from (bd, side_to_move); returns value for (-side_to_move). */
static RolloutRes run_rollout(int *bd, int side0, uint32_t rng0, int *mvs, int *scs) {
    int side = side0;
    int mover_persp = -side0;
    uint32_t rng = rng0;
    int plies = 0;
    int caps = 0;
    int mate = 0;
    for (int d = 0; d < ROLLOUT_DEPTH; d++) {
        int cnt = gen_moves(bd, side, mvs, scs, 0);
        if (cnt == 0) {
            return (RolloutRes){0.5, plies, caps, mate, rng};
        }
        int best_i = 0;
        int best_s = scs[0];
        for (int i = 1; i < cnt; i++) {
            if (scs[i] > best_s) {
                best_s = scs[i];
                best_i = i;
            }
        }
        int pick = best_i;
        if (best_s < 100000) {
            rng = xorshift32(rng);
            if ((rng & 3u) == 0u || best_s < 100) {
                rng = xorshift32(rng);
                pick = (int)(rng % (uint32_t)cnt);
            }
        }
        int cap = apply_move(bd, mvs[pick], side);
        plies++;
        if (cap > 0) {
            caps++;
        }
        if (cap == 5) {
            mate = 1;
            double v = (side == mover_persp) ? 1.0 : 0.0;
            return (RolloutRes){v, plies, caps, mate, rng};
        }
        side = -side;
    }
    double ev = eval_board(bd, mover_persp);
    return (RolloutRes){ev, plies, caps, mate, rng};
}

typedef struct {
    int best_mv;
    int best_vis;
    int best_q_bp;
    int root_vis;
    int nodes;
    int rollout_plies;
    int captures;
    int mates;
    uint32_t rng;
} SearchRes;

static SearchRes mcts_search(MctsTree *t, const int *root_bd, int root_side, int sims,
                             uint32_t rng0, int *work_bd, int *mvs, int *scs) {
    t->node_cnt = 0;
    t->edge_cnt = 0;
    alloc_node(t, root_bd, root_side, -1, 0, 0, mvs, scs);

    uint32_t rng = rng0;
    int tot_plies = 0;
    int tot_caps = 0;
    int tot_mates = 0;

    for (int sim = 0; sim < sims; sim++) {
        for (int i = 0; i < BOARD_N; i++) {
            work_bd[i] = root_bd[i];
        }
        int u = 0;
        int side = root_side;

        /* 1. Selection via UCB1/UCT */
        while (t->n_term[u] == 0 && t->n_exp[u] == t->n_ecnt[u] && t->n_ecnt[u] > 0) {
            int e = best_ucb_edge(t, u);
            apply_move(work_bd, t->e_move[e], side);
            u = t->e_child[e];
            side = -side;
        }

        /* 2. Expansion */
        if (t->n_term[u] == 0 && t->n_exp[u] < t->n_ecnt[u] && t->node_cnt < MAX_NODES) {
            int ei = t->n_first[u] + t->n_exp[u];
            int mv = t->e_move[ei];
            int cap = apply_move(work_bd, mv, side);
            int term = (cap == 5) ? 1 : 0;
            int ch = alloc_node(t, work_bd, -side, u, mv, term, mvs, scs);
            t->e_child[ei] = ch;
            t->n_exp[u] = t->n_exp[u] + 1;
            u = ch;
            side = -side;
        }

        /* 3. Tactical Evaluation / Rollout */
        double val = 0.5;
        if (t->n_term[u] == 1) {
            val = 1.0;
            tot_mates++;
        } else if (t->n_term[u] == 2) {
            val = 0.5;
        } else {
            RolloutRes rr = run_rollout(work_bd, side, rng, mvs, scs);
            val = rr.val;
            tot_plies += rr.plies;
            tot_caps += rr.caps;
            tot_mates += rr.mate;
            rng = rr.rng;
        }

        /* 4. Backpropagation */
        int cur = u;
        double bv = val;
        while (cur >= 0) {
            t->n_visits[cur] += 1;
            t->n_val[cur] += bv;
            cur = t->n_parent[cur];
            bv = 1.0 - bv;
        }
    }

    int base = t->n_first[0];
    int exp_n = t->n_exp[0];
    int best_mv = 0;
    int best_vis = -1;
    double best_q = -1.0;
    for (int i = 0; i < exp_n; i++) {
        int ch = t->e_child[base + i];
        int vis = t->n_visits[ch];
        double q = t->n_val[ch] / (double)vis;
        if (vis > best_vis || (vis == best_vis && q > best_q)) {
            best_vis = vis;
            best_q = q;
            best_mv = t->e_move[base + i];
        }
    }
    int best_q_bp = (best_vis > 0) ? (int)(best_q * 10000.0 + 0.5) : 5000;
    return (SearchRes){best_mv, best_vis, best_q_bp, t->n_visits[0], t->node_cnt,
                       tot_plies, tot_caps, tot_mates, rng};
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i]; i++) {
        if (s[i] < '0' || s[i] > '9') {
            return def_val;
        }
        acc = acc * 10 + (s[i] - '0');
        if (acc > 1000000) {
            return def_val;
        }
    }
    return acc > 0 ? (int)acc : def_val;
}

static void move_to_str(int mv, char out[5]) {
    int from = mv / 64;
    int to = mv % 64;
    out[0] = (char)('a' + (from % 6));
    out[1] = (char)('1' + (from / 6));
    out[2] = (char)('a' + (to % 6));
    out[3] = (char)('1' + (to / 6));
    out[4] = '\0';
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    MctsTree *tree = (MctsTree *)malloc(sizeof(MctsTree));
    int root_bd[BOARD_N];
    int work_bd[BOARD_N];
    int mvs[MAX_MOVES];
    int scs[MAX_MOVES];

    uint32_t rng = RNG_INIT;
    uint64_t chk = 14695981039346656037ULL;
    int64_t tot_nodes = 0;
    int64_t tot_plies = 0;
    int64_t tot_caps = 0;
    int64_t tot_mates = 0;
    int64_t tot_best_vis = 0;
    int64_t tot_root_vis = 0;
    int last_mv = 0;
    int last_vis = 0;

    for (int s = 0; s < SUITES; s++) {
        for (int i = 0; i < BOARD_N; i++) {
            root_bd[i] = SUITE_BOARDS[s][i];
        }
        int side = 1;
        for (int r = 0; r < scale; r++) {
            SearchRes sr = mcts_search(tree, root_bd, side, SIMS_PER_POS, rng, work_bd, mvs, scs);
            rng = sr.rng;
            tot_nodes += sr.nodes;
            tot_plies += sr.rollout_plies;
            tot_caps += sr.captures;
            tot_mates += sr.mates;
            tot_best_vis += sr.best_vis;
            tot_root_vis += sr.root_vis;
            last_mv = sr.best_mv;
            last_vis = sr.best_vis;

            chk = fnv64_u32(chk, (uint32_t)(s * 1024 + r));
            chk = fnv64_u32(chk, (uint32_t)sr.best_mv);
            chk = fnv64_u32(chk, (uint32_t)sr.best_vis);
            chk = fnv64_u32(chk, (uint32_t)sr.best_q_bp);
            chk = fnv64_u32(chk, (uint32_t)sr.nodes);

            if (sr.best_vis <= 0) {
                for (int i = 0; i < BOARD_N; i++) {
                    root_bd[i] = SUITE_BOARDS[s][i];
                }
                side = 1;
            } else {
                int cap = apply_move(root_bd, sr.best_mv, side);
                if (cap == 5) {
                    for (int i = 0; i < BOARD_N; i++) {
                        root_bd[i] = SUITE_BOARDS[s][i];
                    }
                    side = 1;
                } else {
                    side = -side;
                }
            }
        }
    }

    char mv_str[5];
    move_to_str(last_mv, mv_str);
    printf("mcts_uct_search scale=%d positions=%d sims=%d\n", scale, scale * SUITES, SIMS_PER_POS);
    printf("result best_move=%s best_visits=%d total_best_visits=%" PRId64
           " total_root_visits=%" PRId64 " total_nodes=%" PRId64
           " rollout_plies=%" PRId64 " captures=%" PRId64 " mates=%" PRId64
           " fnv64=%016" PRIx64 "\n",
           mv_str, last_vis, tot_best_vis, tot_root_vis, tot_nodes,
           tot_plies, tot_caps, tot_mates, chk);

    free(tree);
    return 0;
}
