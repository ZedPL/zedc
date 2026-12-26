#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define COLS 7
#define ROWS 6
#define CELLS 42
#define BASE_SIMS 1200
#define NODE_STRIDE 6
#define C_UCT 1.4142135623730951

/* Node state: 0 = unexpanded/ongoing, 1 = player 1 won, 2 = player 2 won, 3 = draw */
static const int COL_ORDER[7] = {3, 2, 4, 1, 5, 0, 6};

typedef struct {
    uint32_t hi;
    uint32_t lo;
} U64;

static U64 u64_make(uint32_t hi, uint32_t lo) {
    U64 v;
    v.hi = hi;
    v.lo = lo;
    return v;
}

static U64 fnv1a_init(void) {
    return u64_make(0xcbf29ce4u, 0x84222325u);
}

static U64 u64_mul_fnv_prime(U64 h) {
    /* FNV-1a 64-bit prime = 0x00000100_000001b3 = (1 << 40) + 0x1b3 */
    uint64_t lo = (uint64_t)h.lo;
    uint64_t hi = (uint64_t)h.hi;
    uint64_t p_lo = lo * 0x1b3ull;
    uint64_t carry = p_lo >> 32;
    uint64_t p_hi = hi * 0x1b3ull + carry + ((lo & 0xffffffull) << 8);
    return u64_make((uint32_t)(p_hi & 0xffffffffull), (uint32_t)(p_lo & 0xffffffffull));
}

static U64 fnv1a_byte(U64 h, uint32_t b) {
    U64 x = u64_make(h.hi, h.lo ^ (b & 0xffu));
    return u64_mul_fnv_prime(x);
}

static U64 fnv1a_i32(U64 h, int64_t v) {
    uint32_t u = (uint32_t)(v & 0xffffffffll);
    h = fnv1a_byte(h, u & 0xffu);
    h = fnv1a_byte(h, (u >> 8) & 0xffu);
    h = fnv1a_byte(h, (u >> 16) & 0xffu);
    h = fnv1a_byte(h, (u >> 24) & 0xffu);
    return h;
}

static double f64_sqrt(double x) {
    if (x <= 0.0) {
        return 0.0;
    }
    double g = x > 1.0 ? x * 0.5 : 1.0;
    for (int i = 0; i < 16; i++) {
        g = 0.5 * (g + x / g);
    }
    return g;
}

static double f64_ln(double x) {
    if (x <= 0.0) {
        return 0.0;
    }
    double k = 0.0;
    double m = x;
    while (m >= 2.0) {
        m *= 0.5;
        k += 1.0;
    }
    while (m < 1.0) {
        m *= 2.0;
        k -= 1.0;
    }
    double t = (m - 1.0) / (m + 1.0);
    double t2 = t * t;
    double term = t;
    double acc = term;
    for (int i = 1; i <= 7; i++) {
        term *= t2;
        acc += term / (double)(2 * i + 1);
    }
    return k * 0.6931471805599453 + 2.0 * acc;
}

static int64_t next_rng(int64_t s) {
    return (s * 1103515245ll + 12345ll) & 2147483647ll;
}

static int count_dir(const int *cells, int c, int r, int dc, int dr, int player) {
    int cnt = 0;
    int cc = c + dc;
    int rr = r + dr;
    while (cc >= 0 && cc < COLS && rr >= 0 && rr < ROWS) {
        if (cells[rr * COLS + cc] != player) {
            break;
        }
        cnt++;
        cc += dc;
        rr += dr;
    }
    return cnt;
}

static int check_win_at(const int *cells, int c, int r, int player) {
    if (1 + count_dir(cells, c, r, 1, 0, player) + count_dir(cells, c, r, -1, 0, player) >= 4) {
        return 1;
    }
    if (1 + count_dir(cells, c, r, 0, 1, player) + count_dir(cells, c, r, 0, -1, player) >= 4) {
        return 1;
    }
    if (1 + count_dir(cells, c, r, 1, 1, player) + count_dir(cells, c, r, -1, -1, player) >= 4) {
        return 1;
    }
    if (1 + count_dir(cells, c, r, 1, -1, player) + count_dir(cells, c, r, -1, 1, player) >= 4) {
        return 1;
    }
    return 0;
}

static int can_win_move(int *cells, const int *heights, int col, int player) {
    int r = heights[col];
    if (r >= ROWS) {
        return 0;
    }
    int idx = r * COLS + col;
    cells[idx] = player;
    int won = check_win_at(cells, col, r, player);
    cells[idx] = 0;
    return won;
}

static int apply_move(int *cells, int *heights, int col, int player) {
    int r = heights[col];
    cells[r * COLS + col] = player;
    heights[col] = r + 1;
    return r;
}

static int is_board_full(const int *heights) {
    for (int c = 0; c < COLS; c++) {
        if (heights[c] < ROWS) {
            return 0;
        }
    }
    return 1;
}

typedef struct {
    int winner;
    int plies;
    int64_t rng;
} PlayoutResult;

static PlayoutResult run_playout(int *cells, int *heights, int turn, int64_t rng) {
    PlayoutResult res;
    int cur = turn;
    int plies = 0;
    while (1) {
        int chosen = -1;
        int opp = 3 - cur;

        /* 1. Immediate winning move */
        for (int i = 0; i < COLS; i++) {
            int col = COL_ORDER[i];
            if (heights[col] < ROWS && can_win_move(cells, heights, col, cur)) {
                chosen = col;
                break;
            }
        }
        /* 2. Immediate blocking move */
        if (chosen < 0) {
            for (int i = 0; i < COLS; i++) {
                int col = COL_ORDER[i];
                if (heights[col] < ROWS && can_win_move(cells, heights, col, opp)) {
                    chosen = col;
                    break;
                }
            }
        }
        /* 3. Deterministic random legal move */
        if (chosen < 0) {
            int legal[COLS];
            int n_legal = 0;
            for (int i = 0; i < COLS; i++) {
                int col = COL_ORDER[i];
                if (heights[col] < ROWS) {
                    legal[n_legal++] = col;
                }
            }
            if (n_legal == 0) {
                res.winner = 0;
                res.plies = plies;
                res.rng = rng;
                return res;
            }
            rng = next_rng(rng);
            int pick = (int)((rng >> 8) % n_legal);
            chosen = legal[pick];
        }

        int r = apply_move(cells, heights, chosen, cur);
        plies++;
        if (check_win_at(cells, chosen, r, cur)) {
            res.winner = cur;
            res.plies = plies;
            res.rng = rng;
            return res;
        }
        if (is_board_full(heights)) {
            res.winner = 0;
            res.plies = plies;
            res.rng = rng;
            return res;
        }
        cur = opp;
    }
}

typedef struct {
    int best_col;
    int root_visits;
    int best_visits;
    double win_rate;
    int nodes;
    int playout_plies;
} SearchResult;

static SearchResult run_mcts(const int *init_cells, const int *init_heights, int init_turn,
                             int sims, int64_t seed) {
    int max_nodes = sims * COLS + 16;
    int *meta = (int *)calloc((size_t)max_nodes * NODE_STRIDE, sizeof(int));
    double *wins = (double *)calloc((size_t)max_nodes, sizeof(double));
    if (!meta || !wins) {
        fprintf(stderr, "oom\n");
        exit(1);
    }

    /* Node 0 = root: parent=-1, move_col=-1, visits=0, first_child=-1, num_children=0, state=0 */
    meta[0] = -1;
    meta[1] = -1;
    meta[2] = 0;
    meta[3] = -1;
    meta[4] = 0;
    meta[5] = 0;
    int node_count = 1;
    int total_plies = 0;
    int64_t rng = seed;

    int cells[CELLS];
    int heights[COLS];
    int path[64];

    for (int sim = 0; sim < sims; sim++) {
        memcpy(cells, init_cells, sizeof(cells));
        memcpy(heights, init_heights, sizeof(heights));
        int turn = init_turn;
        int cur = 0;
        int path_len = 0;
        path[path_len++] = 0;

        /* 1. Selection */
        while (1) {
            int base = cur * NODE_STRIDE;
            int n_ch = meta[base + 4];
            int st = meta[base + 5];
            if (n_ch == 0 || st != 0) {
                break;
            }
            int first_ch = meta[base + 3];
            int parent_visits = meta[base + 2];
            double ln_p = f64_ln((double)(parent_visits > 0 ? parent_visits : 1));
            int best_ch = first_ch;
            double best_score = -1.0e30;
            for (int i = 0; i < n_ch; i++) {
                int ch = first_ch + i;
                int ch_visits = meta[ch * NODE_STRIDE + 2];
                double score;
                if (ch_visits == 0) {
                    score = 1.0e20 - (double)i;
                } else {
                    double q = wins[ch] / (double)ch_visits;
                    double u = C_UCT * f64_sqrt(ln_p / (double)ch_visits);
                    score = q + u;
                }
                if (score > best_score) {
                    best_score = score;
                    best_ch = ch;
                }
            }
            int mv = meta[best_ch * NODE_STRIDE + 1];
            apply_move(cells, heights, mv, turn);
            turn = 3 - turn;
            cur = best_ch;
            path[path_len++] = cur;
        }

        /* 2. Expansion */
        int cur_base = cur * NODE_STRIDE;
        int leaf_state = meta[cur_base + 5];
        if (leaf_state == 0 && meta[cur_base + 2] > 0) {
            int first_ch = node_count;
            int added = 0;
            for (int i = 0; i < COLS; i++) {
                int col = COL_ORDER[i];
                if (heights[col] < ROWS) {
                    int r = heights[col];
                    cells[r * COLS + col] = turn;
                    heights[col] = r + 1;
                    int st = 0;
                    if (check_win_at(cells, col, r, turn)) {
                        st = turn;
                    } else if (is_board_full(heights)) {
                        st = 3;
                    }
                    cells[r * COLS + col] = 0;
                    heights[col] = r;

                    int ch_base = node_count * NODE_STRIDE;
                    meta[ch_base + 0] = cur;
                    meta[ch_base + 1] = col;
                    meta[ch_base + 2] = 0;
                    meta[ch_base + 3] = -1;
                    meta[ch_base + 4] = 0;
                    meta[ch_base + 5] = st;
                    wins[node_count] = 0.0;
                    node_count++;
                    added++;
                }
            }
            if (added > 0) {
                meta[cur_base + 3] = first_ch;
                meta[cur_base + 4] = added;
                int mv = meta[first_ch * NODE_STRIDE + 1];
                apply_move(cells, heights, mv, turn);
                turn = 3 - turn;
                cur = first_ch;
                path[path_len++] = cur;
                leaf_state = meta[cur * NODE_STRIDE + 5];
            }
        }

        /* 3. Simulation */
        int winner = 0;
        if (leaf_state == 1) {
            winner = 1;
        } else if (leaf_state == 2) {
            winner = 2;
        } else if (leaf_state == 3) {
            winner = 0;
        } else {
            PlayoutResult pr = run_playout(cells, heights, turn, rng);
            winner = pr.winner;
            total_plies += pr.plies;
            rng = pr.rng;
        }

        /* 4. Backpropagation */
        /* Node at path[k] was reached by player who moved into it:
           path[0] (root) = reached by (3 - init_turn)
           path[1] = reached by init_turn, etc. */
        for (int k = 0; k < path_len; k++) {
            int nid = path[k];
            meta[nid * NODE_STRIDE + 2] += 1;
            int mover = (k % 2 == 1) ? init_turn : (3 - init_turn);
            double reward = 0.0;
            if (winner == mover) {
                reward = 1.0;
            } else if (winner != 0) {
                reward = -1.0;
            }
            wins[nid] += reward;
        }
    }

    int root_first = meta[3];
    int root_n = meta[4];
    int best_col = 0;
    int best_visits = -1;
    double best_wr = 0.0;
    for (int i = 0; i < root_n; i++) {
        int ch = root_first + i;
        int v = meta[ch * NODE_STRIDE + 2];
        if (v > best_visits) {
            best_visits = v;
            best_col = meta[ch * NODE_STRIDE + 1];
            best_wr = v > 0 ? wins[ch] / (double)v : 0.0;
        }
    }

    SearchResult sr;
    sr.best_col = best_col;
    sr.root_visits = meta[2];
    sr.best_visits = best_visits;
    sr.win_rate = best_wr;
    sr.nodes = node_count;
    sr.playout_plies = total_plies;

    free(meta);
    free(wins);
    return sr;
}

static void setup_position(int pos_id, int *cells, int *heights, int *turn_out) {
    memset(cells, 0, CELLS * sizeof(int));
    memset(heights, 0, COLS * sizeof(int));
    static const int p0[] = {3, 3};
    static const int p1[] = {3, 2, 3, 4, 2};
    static const int p2[] = {3, 3, 2, 4, 4, 2, 3, 1};
    static const int p3[] = {3, 2, 4, 3, 2, 2, 4, 4, 1, 5};
    static const int p4[] = {3, 3, 3, 2, 4, 4, 2, 5, 1, 1, 2};
    static const int p5[] = {3, 0, 2, 0, 4, 6, 3, 6, 2, 5, 1, 5};
    static const int p6[] = {3, 2, 3, 2, 3, 4, 1, 1, 2, 4, 4, 5, 0, 0};
    static const int p7[] = {3, 3, 2, 2, 4, 4, 1, 5, 3, 2, 4, 1, 5, 0, 6};

    const int *seq = p0;
    int len = 2;
    switch (pos_id) {
        case 0: seq = p0; len = 2; break;
        case 1: seq = p1; len = 5; break;
        case 2: seq = p2; len = 8; break;
        case 3: seq = p3; len = 10; break;
        case 4: seq = p4; len = 11; break;
        case 5: seq = p5; len = 12; break;
        case 6: seq = p6; len = 14; break;
        default: seq = p7; len = 15; break;
    }
    int turn = 1;
    for (int i = 0; i < len; i++) {
        apply_move(cells, heights, seq[i], turn);
        turn = 3 - turn;
    }
    *turn_out = turn;
}

static void format_fixed4(double val, char *buf, size_t buf_sz) {
    int neg = 0;
    double a = val;
    if (a < 0.0) {
        neg = 1;
        a = -a;
    }
    int64_t scaled = (int64_t)(a * 10000.0 + 0.5);
    int64_t whole = scaled / 10000;
    int64_t frac = scaled % 10000;
    if (scaled == 0) {
        neg = 0;
    }
    snprintf(buf, buf_sz, "%s%lld.%04lld", neg ? "-" : "", (long long)whole, (long long)frac);
}

static int parse_scale(int argc, char **argv) {
    int scale = 1;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            int v = atoi(argv[i + 1]);
            if (v >= 1 && v <= 1000) {
                scale = v;
            }
            i++;
        } else if (strncmp(argv[i], "--scale=", 8) == 0) {
            int v = atoi(argv[i] + 8);
            if (v >= 1 && v <= 1000) {
                scale = v;
            }
        } else if (argv[i][0] >= '0' && argv[i][0] <= '9') {
            int v = atoi(argv[i]);
            if (v >= 1 && v <= 1000) {
                scale = v;
            }
        }
    }
    return scale;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    int sims = BASE_SIMS * scale;
    int positions = 8;

    char c_buf[32];
    format_fixed4(C_UCT, c_buf, sizeof(c_buf));
    printf("chess_mcts_uct_connect4 scale=%d positions=%d sims=%d c_uct=%s\n",
           scale, positions, sims, c_buf);

    U64 h = fnv1a_init();
    int64_t sum_visits = 0;
    int64_t sum_nodes = 0;
    int64_t sum_plies = 0;

    int cells[CELLS];
    int heights[COLS];
    for (int p = 0; p < positions; p++) {
        int turn = 1;
        setup_position(p, cells, heights, &turn);
        int64_t seed = 135792468ll + (int64_t)p * 9876543ll + (int64_t)scale * 31337ll;
        SearchResult sr = run_mcts(cells, heights, turn, sims, seed);

        int64_t wr_q = (int64_t)(sr.win_rate >= 0.0 ? (sr.win_rate * 10000.0 + 0.5)
                                                    : (sr.win_rate * 10000.0 - 0.5));
        h = fnv1a_i32(h, sr.best_col);
        h = fnv1a_i32(h, sr.root_visits);
        h = fnv1a_i32(h, sr.best_visits);
        h = fnv1a_i32(h, wr_q);
        h = fnv1a_i32(h, sr.nodes);
        h = fnv1a_i32(h, sr.playout_plies);

        sum_visits += sr.root_visits;
        sum_nodes += sr.nodes;
        sum_plies += sr.playout_plies;

        char wr_buf[32];
        format_fixed4(sr.win_rate, wr_buf, sizeof(wr_buf));
        printf("pos%d best_col=%d root_visits=%d best_visits=%d win_rate=%s nodes=%d playout_plies=%d\n",
               p, sr.best_col, sr.root_visits, sr.best_visits, wr_buf, sr.nodes, sr.playout_plies);
    }

    printf("summary root_visits=%lld nodes=%lld playout_plies=%lld fnv64=%08x%08x\n",
           (long long)sum_visits, (long long)sum_nodes, (long long)sum_plies, h.hi, h.lo);
    return 0;
}
