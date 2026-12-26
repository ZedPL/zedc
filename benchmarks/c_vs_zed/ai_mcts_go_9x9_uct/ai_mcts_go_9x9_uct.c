/*
 * Monte Carlo Tree Search (UCT with deterministic xorshift64* playouts,
 * capture/ko rules, and Chinese area/territory scoring) on a 9x9 Go board (C99).
 *
 * Bit-exact C99 counterpart to `ai_mcts_go_9x9_uct.zed`.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BOARD_N = 9,
    BOARD_SZ = 81,
    PASS_MOVE = 81,
    EMPTY = 0,
    BLACK = 1,
    WHITE = 2,
    KOMI_2 = 11,
    BASE_POSITIONS = 4,
    SIMS_PER_POS = 400,
    MAX_NODES = 16384,
    MAX_PLAYOUT_STEPS = 128
};

static const uint64_t M32 = 4294967295ULL;
static const uint64_t FNV_INIT_HI = 3421674724ULL;
static const uint64_t FNV_INIT_LO = 2216829733ULL;
static const uint64_t XS_MUL = 0x2545F4914F6CDD1DULL;
static const double C_UCT = 1.4142135623730951;

typedef struct {
    uint64_t hi;
    uint64_t lo;
} U64;

typedef struct {
    int64_t nbr_idx[BOARD_SZ * 4];
    int64_t nbr_cnt[BOARD_SZ];
    int64_t diag_idx[BOARD_SZ * 4];
    int64_t diag_cnt[BOARD_SZ];
} Neighbors;

typedef struct {
    int64_t cells[BOARD_SZ];
    int64_t ko;
    int64_t turn;
    int64_t passes;
    int64_t captures;
    int64_t ko_blocks;
} GoBoard;

typedef struct {
    int64_t mark[BOARD_SZ];
    int64_t queue[BOARD_SZ];
    int64_t stamp;
} Scratch;

typedef struct {
    int64_t size;
    int64_t libs;
    int64_t first_lib;
} GroupScan;

typedef struct {
    int64_t parent[MAX_NODES];
    int64_t mv[MAX_NODES];
    int64_t player[MAX_NODES];
    int64_t first_child[MAX_NODES];
    int64_t num_children[MAX_NODES];
    int64_t visits[MAX_NODES];
    int64_t wins[MAX_NODES];
    int64_t count;
} MctsTree;

typedef struct {
    int64_t total_sims;
    int64_t total_nodes;
    int64_t total_playout_moves;
    int64_t total_captures;
    int64_t total_ko_blocks;
    int64_t black_wins;
    int64_t white_wins;
    int64_t best_sum;
    U64 h;
} BenchSummary;

static U64 fnv_init(void) {
    U64 h;
    h.hi = FNV_INIT_HI;
    h.lo = FNV_INIT_LO;
    return h;
}

static U64 fnv_i64(U64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; ++k) {
        uint64_t byte = (uv >> (k * 8)) & 255ULL;
        uint64_t x = h.lo ^ byte;
        uint64_t prod = x * 435ULL;
        uint64_t nh = (h.hi * 435ULL + (prod >> 32) + (x & 16777215ULL) * 256ULL) & M32;
        h.hi = nh;
        h.lo = prod & M32;
    }
    return h;
}

static uint32_t xs64_next(uint64_t *state) {
    uint64_t x = *state;
    x ^= x >> 12;
    x ^= x << 25;
    x ^= x >> 27;
    *state = x;
    return (uint32_t)((x * XS_MUL) >> 32);
}

static double f64_sqrt(double x) {
    if (x <= 0.0) {
        return 0.0;
    }
    double g = (x > 1.0) ? (x * 0.5) : 1.0;
    for (int i = 0; i < 16; ++i) {
        g = 0.5 * (g + x / g);
    }
    return g;
}

static double f64_ln(double x) {
    if (x <= 0.0) {
        return 0.0;
    }
    double m = x;
    double k = 0.0;
    while (m >= 2.0) {
        m = m * 0.5;
        k = k + 1.0;
    }
    while (m < 1.0) {
        m = m * 2.0;
        k = k - 1.0;
    }
    double t = (m - 1.0) / (m + 1.0);
    double t2 = t * t;
    double term = t;
    double s = t;
    for (int i = 0; i < 7; ++i) {
        term = term * t2;
        s = s + term / (double)(2 * (i + 1) + 1);
    }
    return k * 0.6931471805599453 + 2.0 * s;
}

static void init_neighbors(Neighbors *nbrs) {
    memset(nbrs, 0, sizeof(*nbrs));
    for (int64_t i = 0; i < BOARD_SZ; ++i) {
        int64_t r = i / BOARD_N;
        int64_t c = i % BOARD_N;
        int64_t nc = 0;
        if (r > 0) {
            nbrs->nbr_idx[i * 4 + nc++] = (r - 1) * BOARD_N + c;
        }
        if (r + 1 < BOARD_N) {
            nbrs->nbr_idx[i * 4 + nc++] = (r + 1) * BOARD_N + c;
        }
        if (c > 0) {
            nbrs->nbr_idx[i * 4 + nc++] = r * BOARD_N + (c - 1);
        }
        if (c + 1 < BOARD_N) {
            nbrs->nbr_idx[i * 4 + nc++] = r * BOARD_N + (c + 1);
        }
        nbrs->nbr_cnt[i] = nc;

        int64_t dc = 0;
        if (r > 0 && c > 0) {
            nbrs->diag_idx[i * 4 + dc++] = (r - 1) * BOARD_N + (c - 1);
        }
        if (r > 0 && c + 1 < BOARD_N) {
            nbrs->diag_idx[i * 4 + dc++] = (r - 1) * BOARD_N + (c + 1);
        }
        if (r + 1 < BOARD_N && c > 0) {
            nbrs->diag_idx[i * 4 + dc++] = (r + 1) * BOARD_N + (c - 1);
        }
        if (r + 1 < BOARD_N && c + 1 < BOARD_N) {
            nbrs->diag_idx[i * 4 + dc++] = (r + 1) * BOARD_N + (c + 1);
        }
        nbrs->diag_cnt[i] = dc;
    }
}

static GroupScan group_scan(
    const int64_t *cells,
    const Neighbors *nbrs,
    int64_t start,
    int64_t color,
    Scratch *sc
) {
    int64_t st = sc->stamp + 1;
    sc->stamp = st;
    sc->mark[start] = st;
    sc->queue[0] = start;
    int64_t head = 0;
    int64_t tail = 1;
    int64_t libs = 0;
    int64_t first_lib = -1;
    while (head < tail) {
        int64_t u = sc->queue[head++];
        int64_t nc = nbrs->nbr_cnt[u];
        int64_t base = u * 4;
        for (int64_t k = 0; k < nc; ++k) {
            int64_t v = nbrs->nbr_idx[base + k];
            int64_t cv = cells[v];
            if (cv == EMPTY) {
                if (sc->mark[v] != st) {
                    sc->mark[v] = st;
                    libs += 1;
                    if (first_lib < 0) {
                        first_lib = v;
                    }
                }
            } else if (cv == color && sc->mark[v] != st) {
                sc->mark[v] = st;
                sc->queue[tail++] = v;
            }
        }
    }
    GroupScan res;
    res.size = tail;
    res.libs = libs;
    res.first_lib = first_lib;
    return res;
}

static int is_true_eye(const int64_t *cells, const Neighbors *nbrs, int64_t pos, int64_t color) {
    int64_t nc = nbrs->nbr_cnt[pos];
    int64_t base = pos * 4;
    for (int64_t k = 0; k < nc; ++k) {
        if (cells[nbrs->nbr_idx[base + k]] != color) {
            return 0;
        }
    }
    int64_t dc = nbrs->diag_cnt[pos];
    int64_t own_d = 0;
    for (int64_t k = 0; k < dc; ++k) {
        if (cells[nbrs->diag_idx[base + k]] == color) {
            own_d += 1;
        }
    }
    int64_t req = (dc == 4) ? 3 : dc;
    return own_d >= req;
}

static int try_play(GoBoard *b, Scratch *sc, const Neighbors *nbrs, int64_t mv) {
    if (mv == PASS_MOVE) {
        b->ko = -1;
        b->turn = 3 - b->turn;
        b->passes += 1;
        return 1;
    }
    if (mv < 0 || mv >= BOARD_SZ || b->cells[mv] != EMPTY) {
        return 0;
    }
    if (mv == b->ko) {
        b->ko_blocks += 1;
        return 0;
    }
    int64_t color = b->turn;
    int64_t opp = 3 - color;
    b->cells[mv] = color;

    int64_t captured = 0;
    int64_t last_cap = -1;
    int64_t nc = nbrs->nbr_cnt[mv];
    int64_t base = mv * 4;
    for (int64_t k = 0; k < nc; ++k) {
        int64_t nb = nbrs->nbr_idx[base + k];
        if (b->cells[nb] == opp) {
            GroupScan gs = group_scan(b->cells, nbrs, nb, opp, sc);
            if (gs.libs == 0) {
                for (int64_t j = 0; j < gs.size; ++j) {
                    b->cells[sc->queue[j]] = EMPTY;
                }
                captured += gs.size;
                last_cap = sc->queue[0];
            }
        }
    }

    GroupScan own = group_scan(b->cells, nbrs, mv, color, sc);
    if (own.libs == 0) {
        b->cells[mv] = EMPTY;
        return 0;
    }

    b->ko = (captured == 1 && own.size == 1 && own.libs == 1) ? last_cap : -1;
    b->captures += captured;
    b->passes = 0;
    b->turn = opp;
    return 1;
}

static int is_legal_move(GoBoard *b, Scratch *sc, const Neighbors *nbrs, int64_t pos) {
    if (b->cells[pos] != EMPTY || pos == b->ko) {
        return 0;
    }
    int64_t nc = nbrs->nbr_cnt[pos];
    int64_t base = pos * 4;
    for (int64_t k = 0; k < nc; ++k) {
        if (b->cells[nbrs->nbr_idx[base + k]] == EMPTY) {
            return 1;
        }
    }
    int64_t color = b->turn;
    int64_t opp = 3 - color;
    b->cells[pos] = color;
    int ok = 0;
    for (int64_t k = 0; k < nc && !ok; ++k) {
        int64_t nb = nbrs->nbr_idx[base + k];
        if (b->cells[nb] == opp) {
            GroupScan gs = group_scan(b->cells, nbrs, nb, opp, sc);
            if (gs.libs == 0) {
                ok = 1;
            }
        }
    }
    if (!ok) {
        GroupScan own = group_scan(b->cells, nbrs, pos, color, sc);
        ok = (own.libs > 0) ? 1 : 0;
    }
    b->cells[pos] = EMPTY;
    return ok;
}

static int64_t score_board(const int64_t *cells, Scratch *sc, const Neighbors *nbrs) {
    int64_t st = sc->stamp + 1;
    sc->stamp = st;
    int64_t b_area = 0;
    int64_t w_area = 0;
    for (int64_t p = 0; p < BOARD_SZ; ++p) {
        int64_t c = cells[p];
        if (c == BLACK) {
            b_area += 1;
        } else if (c == WHITE) {
            w_area += 1;
        } else if (sc->mark[p] != st) {
            sc->mark[p] = st;
            sc->queue[0] = p;
            int64_t head = 0;
            int64_t tail = 1;
            int touch_b = 0;
            int touch_w = 0;
            while (head < tail) {
                int64_t u = sc->queue[head++];
                int64_t nc = nbrs->nbr_cnt[u];
                int64_t base = u * 4;
                for (int64_t k = 0; k < nc; ++k) {
                    int64_t v = nbrs->nbr_idx[base + k];
                    int64_t cv = cells[v];
                    if (cv == EMPTY) {
                        if (sc->mark[v] != st) {
                            sc->mark[v] = st;
                            sc->queue[tail++] = v;
                        }
                    } else if (cv == BLACK) {
                        touch_b = 1;
                    } else {
                        touch_w = 1;
                    }
                }
            }
            if (touch_b && !touch_w) {
                b_area += tail;
            } else if (touch_w && !touch_b) {
                w_area += tail;
            }
        }
    }
    return (2 * b_area > 2 * w_area + KOMI_2) ? BLACK : WHITE;
}

static int64_t run_playout(
    GoBoard *b,
    Scratch *sc,
    const Neighbors *nbrs,
    uint64_t *rng,
    int64_t *out_moves
) {
    int64_t moves = 0;
    for (int64_t step = 0; step < MAX_PLAYOUT_STEPS && b->passes < 2; ++step) {
        int64_t start = (int64_t)(xs64_next(rng) % BOARD_SZ);
        int played = 0;
        for (int64_t k = 0; k < BOARD_SZ && !played; ++k) {
            int64_t pos = start + k;
            if (pos >= BOARD_SZ) {
                pos -= BOARD_SZ;
            }
            if (b->cells[pos] == EMPTY && !is_true_eye(b->cells, nbrs, pos, b->turn)) {
                if (try_play(b, sc, nbrs, pos)) {
                    played = 1;
                }
            }
        }
        if (!played) {
            try_play(b, sc, nbrs, PASS_MOVE);
        }
        moves += 1;
    }
    *out_moves = moves;
    return score_board(b->cells, sc, nbrs);
}

static int64_t select_child(const MctsTree *t, int64_t node) {
    int64_t fc = t->first_child[node];
    int64_t nc = t->num_children[node];
    for (int64_t i = 0; i < nc; ++i) {
        int64_t ch = fc + i;
        if (t->visits[ch] == 0) {
            return ch;
        }
    }
    double ln_p = f64_ln((double)(t->visits[node] > 0 ? t->visits[node] : 1));
    int64_t best_ch = fc;
    double best_sc = -1.0e30;
    for (int64_t i = 0; i < nc; ++i) {
        int64_t ch = fc + i;
        double cv = (double)t->visits[ch];
        double sc = (double)t->wins[ch] / cv + C_UCT * f64_sqrt(ln_p / cv);
        if (sc > best_sc) {
            best_sc = sc;
            best_ch = ch;
        }
    }
    return best_ch;
}

static void generate_opening(GoBoard *b, Scratch *sc, const Neighbors *nbrs, int64_t pos_idx, uint64_t *rng) {
    memset(b, 0, sizeof(*b));
    b->ko = -1;
    b->turn = BLACK;
    b->passes = 0;
    int64_t plies = 10 + (pos_idx % 4) * 6;
    for (int64_t p = 0; p < plies && b->passes < 2; ++p) {
        int64_t start = (int64_t)(xs64_next(rng) % BOARD_SZ);
        int played = 0;
        for (int64_t k = 0; k < BOARD_SZ && !played; ++k) {
            int64_t pos = start + k;
            if (pos >= BOARD_SZ) {
                pos -= BOARD_SZ;
            }
            if (b->cells[pos] == EMPTY && !is_true_eye(b->cells, nbrs, pos, b->turn)) {
                if (try_play(b, sc, nbrs, pos)) {
                    played = 1;
                }
            }
        }
        if (!played) {
            try_play(b, sc, nbrs, PASS_MOVE);
        }
    }
    b->captures = 0;
    b->ko_blocks = 0;
}

static void run_position(
    int64_t pos_idx,
    const Neighbors *nbrs,
    MctsTree *tree,
    Scratch *sc,
    BenchSummary *sum
) {
    uint64_t hi = (0x9E3779B9ULL ^ ((uint64_t)(pos_idx + 1) * 0x85EBCA6BULL)) & M32;
    uint64_t lo = (0x7F4A7C15ULL + ((uint64_t)(pos_idx + 1) * 0x27D4EB2DULL)) & M32;
    if (hi == 0 && lo == 0) {
        lo = 1;
    }
    uint64_t rng = (hi << 32) | lo;

    GoBoard root;
    generate_opening(&root, sc, nbrs, pos_idx, &rng);

    tree->parent[0] = -1;
    tree->mv[0] = PASS_MOVE;
    tree->player[0] = 3 - root.turn;
    tree->first_child[0] = -1;
    tree->num_children[0] = 0;
    tree->visits[0] = 0;
    tree->wins[0] = 0;
    tree->count = 1;

    int64_t pos_playout_moves = 0;
    int64_t pos_captures = 0;
    int64_t pos_ko_blocks = 0;
    int64_t pos_bw = 0;
    int64_t pos_ww = 0;

    for (int64_t sim = 0; sim < SIMS_PER_POS; ++sim) {
        GoBoard cur = root;
        int64_t node = 0;

        /* 1. Selection */
        while (tree->num_children[node] > 0 && cur.passes < 2) {
            int64_t ch = select_child(tree, node);
            try_play(&cur, sc, nbrs, tree->mv[ch]);
            node = ch;
        }

        /* 2. Expansion */
        if (cur.passes < 2 && (tree->visits[node] > 0 || node == 0) &&
            tree->count + BOARD_SZ + 1 <= MAX_NODES) {
            int64_t fc = tree->count;
            int64_t added = 0;
            for (int64_t pos = 0; pos < BOARD_SZ; ++pos) {
                if (!is_true_eye(cur.cells, nbrs, pos, cur.turn) &&
                    is_legal_move(&cur, sc, nbrs, pos)) {
                    int64_t idx = fc + added;
                    tree->parent[idx] = node;
                    tree->mv[idx] = pos;
                    tree->player[idx] = cur.turn;
                    tree->first_child[idx] = -1;
                    tree->num_children[idx] = 0;
                    tree->visits[idx] = 0;
                    tree->wins[idx] = 0;
                    added += 1;
                }
            }
            if (added < 12) {
                int64_t idx = fc + added;
                tree->parent[idx] = node;
                tree->mv[idx] = PASS_MOVE;
                tree->player[idx] = cur.turn;
                tree->first_child[idx] = -1;
                tree->num_children[idx] = 0;
                tree->visits[idx] = 0;
                tree->wins[idx] = 0;
                added += 1;
            }
            tree->first_child[node] = fc;
            tree->num_children[node] = added;
            tree->count = fc + added;

            int64_t ch = fc;
            try_play(&cur, sc, nbrs, tree->mv[ch]);
            node = ch;
        }

        /* 3. Simulation */
        int64_t pm = 0;
        int64_t winner = run_playout(&cur, sc, nbrs, &rng, &pm);
        pos_playout_moves += pm;
        pos_captures += cur.captures;
        pos_ko_blocks += cur.ko_blocks;
        if (winner == BLACK) {
            pos_bw += 1;
        } else {
            pos_ww += 1;
        }

        /* 4. Backpropagation */
        int64_t u = node;
        while (u >= 0) {
            tree->visits[u] += 1;
            if (tree->player[u] == winner) {
                tree->wins[u] += 1;
            }
            u = tree->parent[u];
        }
    }

    int64_t best_mv = PASS_MOVE;
    int64_t best_v = -1;
    int64_t best_w = -1;
    int64_t rfc = tree->first_child[0];
    int64_t rnc = tree->num_children[0];
    for (int64_t i = 0; i < rnc; ++i) {
        int64_t ch = rfc + i;
        int64_t v = tree->visits[ch];
        int64_t w = tree->wins[ch];
        if (v > best_v || (v == best_v && w > best_w)) {
            best_v = v;
            best_w = w;
            best_mv = tree->mv[ch];
        }
    }

    sum->total_sims += SIMS_PER_POS;
    sum->total_nodes += tree->count;
    sum->total_playout_moves += pos_playout_moves;
    sum->total_captures += pos_captures;
    sum->total_ko_blocks += pos_ko_blocks;
    sum->black_wins += pos_bw;
    sum->white_wins += pos_ww;
    sum->best_sum += best_mv;

    U64 h = sum->h;
    h = fnv_i64(h, pos_idx);
    h = fnv_i64(h, best_mv);
    h = fnv_i64(h, best_v);
    h = fnv_i64(h, best_w);
    h = fnv_i64(h, tree->count);
    h = fnv_i64(h, pos_captures);
    h = fnv_i64(h, pos_ko_blocks);
    h = fnv_i64(h, pos_playout_moves);
    sum->h = h;
}

static int64_t parse_pos_int(const char *s) {
    if (s == NULL || s[0] == '\0') {
        return 0;
    }
    int64_t a = 0;
    for (size_t i = 0; s[i] != '\0'; ++i) {
        int64_t b = (int64_t)(unsigned char)s[i] - 48;
        if (b < 0 || b > 9 || a > 1000000) {
            return 0;
        }
        a = a * 10 + b;
    }
    return (a > 0 && a <= 1000000) ? a : 0;
}

static int64_t parse_scale(int argc, char **argv) {
    for (int i = 1; i + 1 < argc; ++i) {
        if (strcmp(argv[i], "--scale") == 0) {
            int64_t v = parse_pos_int(argv[i + 1]);
            return v > 0 ? v : 1;
        }
    }
    if (argc > 1) {
        int64_t v = parse_pos_int(argv[1]);
        if (v > 0) {
            return v;
        }
    }
    return 1;
}

int main(int argc, char **argv) {
    int64_t scale = parse_scale(argc, argv);
    int64_t total_positions = (int64_t)BASE_POSITIONS * scale;

    Neighbors nbrs;
    init_neighbors(&nbrs);

    MctsTree *tree = (MctsTree *)calloc(1, sizeof(MctsTree));
    if (tree == NULL) {
        return 1;
    }

    Scratch sc;
    memset(&sc, 0, sizeof(sc));

    BenchSummary sum;
    memset(&sum, 0, sizeof(sum));
    sum.h = fnv_init();

    for (int64_t p = 0; p < total_positions; ++p) {
        run_position(p, &nbrs, tree, &sc, &sum);
    }

    U64 hf = sum.h;
    hf = fnv_i64(hf, total_positions);
    hf = fnv_i64(hf, sum.total_sims);
    hf = fnv_i64(hf, sum.total_nodes);
    hf = fnv_i64(hf, sum.total_playout_moves);
    hf = fnv_i64(hf, sum.total_captures);
    hf = fnv_i64(hf, sum.total_ko_blocks);
    hf = fnv_i64(hf, sum.black_wins);
    hf = fnv_i64(hf, sum.white_wins);
    hf = fnv_i64(hf, sum.best_sum);

    int64_t ok = (sum.total_sims == total_positions * SIMS_PER_POS &&
                  sum.black_wins + sum.white_wins == sum.total_sims &&
                  sum.total_nodes > total_positions &&
                  sum.total_captures > 0)
                     ? 1
                     : 0;

    printf(
        "ai_mcts_go_9x9_uct scale=%" PRId64 " positions=%" PRId64
        " sims=%" PRId64 " nodes=%" PRId64 " playout_moves=%" PRId64
        " captures=%" PRId64 " ko_blocks=%" PRId64 " black_wins=%" PRId64
        " white_wins=%" PRId64 " best_sum=%" PRId64
        " ok=%" PRId64 " checksum=%08" PRIx32 "%08" PRIx32 "\n",
        scale,
        total_positions,
        sum.total_sims,
        sum.total_nodes,
        sum.total_playout_moves,
        sum.total_captures,
        sum.total_ko_blocks,
        sum.black_wins,
        sum.white_wins,
        sum.best_sum,
        ok,
        (uint32_t)hf.hi,
        (uint32_t)hf.lo
    );

    free(tree);
    return ok ? 0 : 1;
}
