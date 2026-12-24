/* Deterministic 9x9 Go MCTS + RAVE Engine (Zobrist ko, flood-fill, Tromp-Taylor). */
#include <inttypes.h>
#include <math.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

enum {
    BOARD_N = 9,
    BOARD_SZ = 81,
    PASS_MV = 81,
    MAX_NODES = 16384,
    MAX_PLAYOUT_PLIES = 160
};

typedef struct {
    int8_t bd[BOARD_SZ];
    int to_move;
    int ko_sq;
    int passes;
    uint64_t zhash;
} Board;

typedef struct {
    int parent;
    int move;
    int player;
    int first_child;
    int next_sib;
    int visits;
    int wins;
    int rave_visits;
    int rave_wins;
    int expanded;
} Node;

typedef struct {
    uint64_t zob[164];
    int vis[BOARD_SZ];
    int stk[BOARD_SZ];
    int amaf[162];
    Node nodes[MAX_NODES];
    int node_cnt;
    int stamp;
    uint32_t rng;
    int64_t total_captures;
    int64_t ko_rejects;
} Engine;

static uint32_t xs32(uint32_t s) {
    s ^= s << 13;
    s ^= s >> 17;
    s ^= s << 5;
    return s;
}

static double ln_f64(double x) {
    double m = x;
    int e = 0;
    while (m >= 2.0 || m < 1.0) {
        if (m >= 2.0) {
            m *= 0.5;
            e += 1;
        } else {
            m *= 2.0;
            e -= 1;
        }
    }
    double y = (m - 1.0) / (m + 1.0);
    double term = y;
    double sum = 0.0;
    for (int i = 0; i < 9; ++i) {
        sum += term / (double)(2 * i + 1);
        term = term * y * y;
    }
    return 2.0 * sum + (double)e * 0.693147180559945309417;
}

static void zobrist_init(uint64_t zob[164]) {
    uint32_t s = 2654435769u;
    for (int i = 0; i < 164; ++i) {
        uint32_t s1 = xs32(s);
        uint32_t s2 = xs32(s1);
        zob[i] = ((uint64_t)(s1 & 0x7fffffffu) << 32) | (uint64_t)s2;
        s = s2;
    }
}

static int nb_at(int sq, int d) {
    if (d == 0) return sq >= 9 ? sq - 9 : -1;
    if (d == 1) return sq < 72 ? sq + 9 : -1;
    if (d == 2) return (sq % 9) > 0 ? sq - 1 : -1;
    return (sq % 9) < 8 ? sq + 1 : -1;
}

static bool is_true_eye(const int8_t bd[BOARD_SZ], int sq, int c) {
    int r = sq / 9;
    int col = sq - r * 9;
    if ((r > 0 && bd[sq - 9] != c) || (r < 8 && bd[sq + 9] != c) ||
        (col > 0 && bd[sq - 1] != c) || (col < 8 && bd[sq + 1] != c)) {
        return false;
    }
    int opp = 3 - c;
    int bad = 0;
    if (r > 0 && col > 0 && bd[sq - 10] == opp) bad += 1;
    if (r > 0 && col < 8 && bd[sq - 8] == opp) bad += 1;
    if (r < 8 && col > 0 && bd[sq + 8] == opp) bad += 1;
    if (r < 8 && col < 8 && bd[sq + 10] == opp) bad += 1;
    if (r == 0 || r == 8 || col == 0 || col == 8) return bad == 0;
    return bad <= 1;
}

static int flood_group(Engine *e, const int8_t bd[BOARD_SZ], int start, int *out_libs) {
    int c = bd[start];
    int st = e->stamp;
    int lst = st + 1;
    e->stamp += 2;
    e->vis[start] = st;
    e->stk[0] = start;
    int tail = 1;
    int libs = 0;
    for (int head = 0; head < tail; ++head) {
        int u = e->stk[head];
        for (int d = 0; d < 4; ++d) {
            int nb = nb_at(u, d);
            if (nb < 0) continue;
            int bv = bd[nb];
            if (bv == 0) {
                if (e->vis[nb] != lst) {
                    e->vis[nb] = lst;
                    libs += 1;
                }
            } else if (bv == c && e->vis[nb] != st) {
                e->vis[nb] = st;
                e->stk[tail++] = nb;
            }
        }
    }
    *out_libs = libs;
    return tail;
}

static bool try_play(Engine *e, Board *b, int mv) {
    int c = b->to_move;
    int opp = 3 - c;
    if (mv == PASS_MV) {
        b->to_move = opp;
        b->ko_sq = -1;
        b->passes += 1;
        b->zhash ^= e->zob[162];
        return true;
    }
    if (b->bd[mv] != 0) return false;
    if (mv == b->ko_sq) {
        e->ko_rejects += 1;
        return false;
    }
    b->bd[mv] = (int8_t)c;
    uint64_t zh = b->zhash ^ e->zob[mv * 2 + (c - 1)] ^ e->zob[162];
    int tcap = 0;
    int lcap = -1;
    for (int d = 0; d < 4; ++d) {
        int nb = nb_at(mv, d);
        if (nb >= 0 && b->bd[nb] == opp) {
            int libs = 0;
            int glen = flood_group(e, b->bd, nb, &libs);
            if (libs == 0) {
                for (int i = 0; i < glen; ++i) {
                    int sq = e->stk[i];
                    b->bd[sq] = 0;
                    zh ^= e->zob[sq * 2 + (opp - 1)];
                    lcap = sq;
                }
                tcap += glen;
            }
        }
    }
    int olibs = 0;
    int olen = flood_group(e, b->bd, mv, &olibs);
    if (olibs == 0) {
        b->bd[mv] = 0;
        return false;
    }
    b->to_move = opp;
    b->ko_sq = (tcap == 1 && olen == 1 && olibs == 1) ? lcap : -1;
    b->passes = 0;
    b->zhash = zh;
    e->total_captures += tcap;
    return true;
}

static int tromp_taylor_score2(Engine *e, const int8_t bd[BOARD_SZ]) {
    int st = e->stamp;
    e->stamp += 1;
    int ba = 0;
    int wa = 0;
    for (int sq = 0; sq < BOARD_SZ; ++sq) {
        int v = bd[sq];
        if (v == 1) {
            ba += 1;
        } else if (v == 2) {
            wa += 1;
        } else if (e->vis[sq] != st) {
            e->vis[sq] = st;
            e->stk[0] = sq;
            int tail = 1;
            bool rb = false;
            bool rw = false;
            for (int head = 0; head < tail; ++head) {
                int u = e->stk[head];
                for (int d = 0; d < 4; ++d) {
                    int nb = nb_at(u, d);
                    if (nb < 0) continue;
                    int bv = bd[nb];
                    if (bv == 0) {
                        if (e->vis[nb] != st) {
                            e->vis[nb] = st;
                            e->stk[tail++] = nb;
                        }
                    } else if (bv == 1) {
                        rb = true;
                    } else {
                        rw = true;
                    }
                }
            }
            if (rb && !rw) ba += tail;
            if (rw && !rb) wa += tail;
        }
    }
    return 2 * (ba - wa) - 13;
}

static bool is_legal_non_eye(Engine *e, const Board *b, int sq) {
    int c = b->to_move;
    if (b->bd[sq] != 0 || sq == b->ko_sq || is_true_eye(b->bd, sq, c)) return false;
    int opp = 3 - c;
    for (int d = 0; d < 4; ++d) {
        int nb = nb_at(sq, d);
        if (nb < 0) continue;
        int bv = b->bd[nb];
        if (bv == 0) return true;
        int libs = 0;
        (void)flood_group(e, b->bd, nb, &libs);
        if ((bv == opp && libs == 1) || (bv == c && libs >= 2)) return true;
    }
    return false;
}

static void add_child(Engine *e, int u, int mv, int pl) {
    int id = e->node_cnt++;
    Node *n = &e->nodes[id];
    n->parent = u;
    n->move = mv;
    n->player = pl;
    n->first_child = -1;
    n->next_sib = e->nodes[u].first_child;
    n->visits = 0;
    n->wins = 0;
    n->rave_visits = 0;
    n->rave_wins = 0;
    n->expanded = 0;
    e->nodes[u].first_child = id;
}

static void expand_node(Engine *e, const Board *b, int u) {
    e->nodes[u].expanded = 1;
    int added = 0;
    for (int sq = BOARD_SZ - 1; sq >= 0; --sq) {
        if (is_legal_non_eye(e, b, sq)) {
            add_child(e, u, sq, b->to_move);
            added += 1;
        }
    }
    if (added == 0 || b->passes == 1) {
        add_child(e, u, PASS_MV, b->to_move);
    }
}

static int select_child(const Engine *e, int u) {
    int pv = e->nodes[u].visits;
    double ln_p = ln_f64((double)(pv > 1 ? pv : 1));
    int best = -1;
    double best_sc = -1.0e30;
    for (int ch = e->nodes[u].first_child; ch != -1; ch = e->nodes[ch].next_sib) {
        const Node *n = &e->nodes[ch];
        double sc;
        if (n->visits == 0) {
            double rq = n->rave_visits > 0 ? (double)n->rave_wins / (double)n->rave_visits : 0.5;
            sc = 1000.0 + rq + 1.0e-5 * (double)(82 - n->move);
        } else {
            double nv = (double)n->visits;
            double q = (double)n->wins / nv;
            double rn = (double)n->rave_visits;
            double rq = n->rave_visits > 0 ? (double)n->rave_wins / rn : q;
            double beta = n->rave_visits > 0 ? rn / (nv + rn + 0.0025 * nv * rn) : 0.0;
            sc = (1.0 - beta) * q + beta * rq + 0.70 * sqrt(ln_p / nv);
        }
        if (sc > best_sc) {
            best_sc = sc;
            best = ch;
        }
    }
    return best;
}

static int run_playout(Engine *e, Board b, int tag) {
    for (int ply = 0; ply < MAX_PLAYOUT_PLIES && b.passes < 2; ++ply) {
        e->rng = xs32(e->rng);
        int start = (int)(e->rng % (uint32_t)BOARD_SZ);
        int c = b.to_move;
        bool played = false;
        for (int k = 0; k < BOARD_SZ; ++k) {
            int sq = start + k;
            if (sq >= BOARD_SZ) sq -= BOARD_SZ;
            if (b.bd[sq] == 0 && !is_true_eye(b.bd, sq, c)) {
                if (try_play(e, &b, sq)) {
                    e->amaf[sq * 2 + (c - 1)] = tag;
                    played = true;
                    break;
                }
            }
        }
        if (!played) {
            (void)try_play(e, &b, PASS_MV);
        }
    }
    return tromp_taylor_score2(e, b.bd) > 0 ? 1 : 2;
}

static void backprop(Engine *e, int leaf, int winner, int tag) {
    for (int u = leaf; u != -1; u = e->nodes[u].parent) {
        Node *nu = &e->nodes[u];
        nu->visits += 1;
        if (nu->player == winner) nu->wins += 1;
        if (nu->expanded) {
            int to_m = 3 - nu->player;
            for (int ch = nu->first_child; ch != -1; ch = e->nodes[ch].next_sib) {
                Node *nc = &e->nodes[ch];
                if (nc->move < BOARD_SZ && e->amaf[nc->move * 2 + (to_m - 1)] == tag) {
                    nc->rave_visits += 1;
                    if (to_m == winner) nc->rave_wins += 1;
                }
            }
        }
        if (nu->move < BOARD_SZ) {
            e->amaf[nu->move * 2 + (nu->player - 1)] = tag;
        }
    }
}

typedef struct {
    int best_move;
    int best_visits;
    int best_wins;
    int best_rave_visits;
    int nodes_used;
    int black_wins;
} SearchResult;

static SearchResult mcts_search(Engine *e, const Board *rb, int pp, int tb) {
    e->node_cnt = 1;
    Node *root = &e->nodes[0];
    root->parent = -1;
    root->move = PASS_MV;
    root->player = 3 - rb->to_move;
    root->first_child = -1;
    root->next_sib = -1;
    root->visits = 0;
    root->wins = 0;
    root->rave_visits = 0;
    root->rave_wins = 0;
    root->expanded = 0;

    int bw = 0;
    for (int p = 0; p < pp; ++p) {
        Board b = *rb;
        int cur = 0;
        while (e->nodes[cur].expanded && e->nodes[cur].first_child != -1) {
            int ch = select_child(e, cur);
            (void)try_play(e, &b, e->nodes[ch].move);
            cur = ch;
        }
        if (b.passes < 2 && !e->nodes[cur].expanded &&
            (cur == 0 || e->nodes[cur].visits >= 2) && e->node_cnt + 82 <= MAX_NODES) {
            expand_node(e, &b, cur);
            if (e->nodes[cur].first_child != -1) {
                int ch = select_child(e, cur);
                (void)try_play(e, &b, e->nodes[ch].move);
                cur = ch;
            }
        }
        int tag = tb + p + 1;
        int winner = run_playout(e, b, tag);
        backprop(e, cur, winner, tag);
        if (winner == 1) bw += 1;
    }

    int bv = -1;
    int bwn = -1;
    int bm = PASS_MV;
    int brv = 0;
    for (int ch = e->nodes[0].first_child; ch != -1; ch = e->nodes[ch].next_sib) {
        const Node *n = &e->nodes[ch];
        if (n->visits > bv || (n->visits == bv && n->wins > bwn) ||
            (n->visits == bv && n->wins == bwn && n->move < bm)) {
            bv = n->visits;
            bwn = n->wins;
            bm = n->move;
            brv = n->rave_visits;
        }
    }
    SearchResult res;
    res.best_move = bm;
    res.best_visits = bv < 0 ? 0 : bv;
    res.best_wins = bwn < 0 ? 0 : bwn;
    res.best_rave_visits = brv;
    res.nodes_used = e->node_cnt;
    res.black_wins = bw;
    return res;
}

static Board build_pos(const uint64_t zob[164], int idx) {
    static const char *const POS[4] = {
        "....................B...W...............................W...B....................",
        "....................B...W.....BW.......WBB......WWB.....B...W....................",
        "....................B...W......BW......BWBW......WB.....W...B....................",
        "..........BBBWWW...B.BW.W...BBBWW.....BBWW.....BBWW.....BBWW......BW............."
    };
    Board b;
    memset(&b, 0, sizeof(b));
    b.to_move = 1;
    b.ko_sq = -1;
    const char *s = POS[idx];
    for (int i = 0; i < BOARD_SZ; ++i) {
        int c = (s[i] == 'B') ? 1 : ((s[i] == 'W') ? 2 : 0);
        if (c > 0) {
            b.bd[i] = (int8_t)c;
            b.zhash ^= zob[i * 2 + (c - 1)];
        }
    }
    return b;
}

static uint64_t fnv_u32(uint64_t h, uint32_t v) {
    for (int i = 0; i < 4; ++i) {
        h ^= (uint64_t)((v >> (i * 8)) & 0xffu);
        h *= 1099511628211ULL;
    }
    return h;
}

static int parse_scale(int argc, char **argv) {
    if (argc <= 1 || argv[1][0] == '\0') return 1;
    int64_t acc = 0;
    for (const char *p = argv[1]; *p != '\0'; ++p) {
        int d = *p - '0';
        if (d < 0 || d > 9 || acc * 10 + d > 1000000) return 1;
        acc = acc * 10 + d;
    }
    return acc > 0 ? (int)acc : 1;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    static Engine eng;
    memset(&eng, 0, sizeof(eng));
    zobrist_init(eng.zob);
    eng.stamp = 1;
    eng.rng = 305419896u;

    int pp = 128 * scale;
    int64_t total_nodes = 0;
    int64_t total_black_wins = 0;
    int64_t move_sum = 0;
    int64_t score2_sum = 0;
    uint64_t zhash_xor = 0;
    uint64_t fnv = 14695981039346656037ULL;

    for (int pos = 0; pos < 4; ++pos) {
        Board b = build_pos(eng.zob, pos);
        SearchResult sr = mcts_search(&eng, &b, pp, pos * pp);
        (void)try_play(&eng, &b, sr.best_move);
        int sc2 = tromp_taylor_score2(&eng, b.bd);
        fnv = fnv_u32(fnv, (uint32_t)pos);
        fnv = fnv_u32(fnv, (uint32_t)sr.best_move);
        fnv = fnv_u32(fnv, (uint32_t)sr.best_visits);
        fnv = fnv_u32(fnv, (uint32_t)sr.best_wins);
        fnv = fnv_u32(fnv, (uint32_t)sr.best_rave_visits);
        fnv = fnv_u32(fnv, (uint32_t)(sc2 + 1000));
        fnv = fnv_u32(fnv, (uint32_t)(b.zhash & 0xffffffffu));
        fnv = fnv_u32(fnv, (uint32_t)(b.zhash >> 32));
        total_nodes += sr.nodes_used;
        total_black_wins += sr.black_wins;
        move_sum += sr.best_move;
        score2_sum += sc2;
        zhash_xor ^= b.zhash;
    }

    printf("go_mcts_rave_9x9 scale=%d positions=4 playouts_per_pos=%d\n", scale, pp);
    printf("result total_playouts=%d total_nodes=%" PRId64 " total_captures=%" PRId64
           " ko_rejects=%" PRId64 " black_wins=%" PRId64 " move_sum=%" PRId64
           " tt_score2_sum=%" PRId64 " zhash_xor=%016" PRIx64 " fnv64=%016" PRIx64 "\n",
           pp * 4, total_nodes, eng.total_captures, eng.ko_rejects, total_black_wins,
           move_sum, score2_sum, zhash_xor, fnv);
    return 0;
}
