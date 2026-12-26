/* Deterministic 9x9 Go MCTS + RAVE Benchmark (UCT+RAVE, BFS capture flood-fill, ko, Tromp-Taylor). */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    BOARD_N = 9,
    BOARD_SZ = 81,
    PASS_MV = 81,
    ACT_CNT = 82,
    EMPTY = 0,
    BLACK = 1,
    WHITE = 2,
    KOMI_HALF = 11,
    NODE_STRIDE = 10,
    MAX_NODES = 4096,
    MAX_PLAYOUT = 140,
    DEFAULT_PLIES = 16,
    SIMS_PER_PLY = 96
};

static const uint64_t M32 = 0xFFFFFFFFULL;
static const uint64_t M31 = 0x7FFFFFFFULL;
static const double UCT_C = 0.7;
static const double RAVE_BIAS = 0.002;

typedef struct {
    int64_t bd[BOARD_SZ];
    int64_t turn;
    int64_t ko;
    int64_t passes;
    int64_t zh;
} Board;

typedef struct {
    int64_t zob[164];
    int64_t vis[BOARD_SZ];
    int64_t stk[BOARD_SZ];
    int64_t amaf[ACT_CNT];
    int64_t tree[MAX_NODES * NODE_STRIDE];
    int64_t path[256];
    int64_t node_cnt;
    int64_t stamp;
    int64_t sim_stamp;
    int64_t rng;
    int64_t caps;
    int64_t ko_rej;
    int64_t playout_plies;
} Engine;

typedef struct {
    int64_t sz;
    int64_t aux;
} ScanInfo;

static int64_t xs32(int64_t s) {
    uint64_t u = (uint64_t)s & M32;
    u = (u ^ (u << 13)) & M32;
    u = u ^ (u >> 17);
    return (int64_t)((u ^ (u << 5)) & M32);
}

static int64_t fnv_mix(int64_t h, int64_t v) {
    return (int64_t)(((((uint64_t)h & M32) ^ ((uint64_t)v & M32)) * 16777619ULL) & M32);
}

static double ln_f64(double x) {
    double m = x;
    int64_t e = 0;
    while (m >= 2.0 || m < 1.0) {
        if (m >= 2.0) { m *= 0.5; e += 1; } else { m *= 2.0; e -= 1; }
    }
    double y = (m - 1.0) / (m + 1.0);
    double term = y, sum = 0.0;
    for (int64_t i = 0; i < 9; i++) {
        sum += term / (double)(2 * i + 1);
        term *= y * y;
    }
    return 2.0 * sum + (double)e * 0.693147180559945309417;
}

static double sqrt_f64(double x) {
    if (x <= 0.0) return 0.0;
    double m = x, scale = 1.0;
    while (m >= 4.0 || m < 1.0) {
        if (m >= 4.0) { m *= 0.25; scale *= 2.0; } else { m *= 4.0; scale *= 0.5; }
    }
    double g = 0.5 * (m + 1.0);
    for (int64_t i = 0; i < 6; i++) g = 0.5 * (g + m / g);
    return g * scale;
}

static int64_t nb_at(int64_t sq, int64_t d) {
    if (d == 0) return sq >= BOARD_N ? sq - BOARD_N : -1;
    if (d == 1) return sq < BOARD_SZ - BOARD_N ? sq + BOARD_N : -1;
    if (d == 2) return (sq % BOARD_N) > 0 ? sq - 1 : -1;
    return (sq % BOARD_N) < (BOARD_N - 1) ? sq + 1 : -1;
}

static int64_t is_true_eye(const int64_t *bd, int64_t sq, int64_t c) {
    int64_t r = sq / BOARD_N, col = sq - r * BOARD_N;
    if ((r > 0 && bd[sq - BOARD_N] != c) || (r < 8 && bd[sq + BOARD_N] != c)
        || (col > 0 && bd[sq - 1] != c) || (col < 8 && bd[sq + 1] != c)) {
        return 0;
    }
    int64_t opp = 3 - c;
    int64_t bad = (r > 0 && col > 0 && bd[sq - 10] == opp)
        + (r > 0 && col < 8 && bd[sq - 8] == opp)
        + (r < 8 && col > 0 && bd[sq + 8] == opp)
        + (r < 8 && col < 8 && bd[sq + 10] == opp);
    return (r == 0 || r == 8 || col == 0 || col == 8) ? (bad == 0) : (bad <= 1);
}

static void init_zobrist(Engine *e) {
    int64_t s = 2654435769LL;
    for (int64_t i = 0; i < 164; i++) {
        int64_t s1 = xs32(s), s2 = xs32(s1);
        e->zob[i] = (int64_t)((((uint64_t)s1 & M31) << 32) | ((uint64_t)s2 & M32));
        s = s2;
    }
}

/* Unified BFS flood-fill: fills e->stk[0..sz-1]; emp=0 returns (sz, libs), emp=1 returns (sz, mask). */
static ScanInfo flood_scan(Engine *e, const int64_t *bd, int64_t start, int64_t st, int64_t emp) {
    int64_t c = emp ? EMPTY : bd[start];
    int64_t lst = st + 1;
    e->vis[start] = st;
    e->stk[0] = start;
    int64_t q = 0, tail = 1, aux = 0;
    while (q < tail) {
        int64_t cur = e->stk[q++];
        for (int64_t d = 0; d < 4; d++) {
            int64_t nb = nb_at(cur, d);
            if (nb < 0) continue;
            int64_t nc = bd[nb];
            if (!emp && nc == EMPTY) {
                if (e->vis[nb] != lst) { e->vis[nb] = lst; aux += 1; }
            } else if (nc == c && e->vis[nb] != st) {
                e->vis[nb] = st;
                e->stk[tail++] = nb;
            } else if (emp) {
                if (nc == BLACK) aux |= 1; else if (nc == WHITE) aux |= 2;
            }
        }
    }
    ScanInfo si = { tail, aux };
    return si;
}

static int64_t is_legal_move(Engine *e, const Board *b, int64_t sq) {
    if (sq < 0 || sq >= BOARD_SZ || b->bd[sq] != EMPTY || sq == b->ko) return 0;
    int64_t c = b->turn, opp = 3 - c;
    for (int64_t d = 0; d < 4; d++) {
        int64_t nb = nb_at(sq, d);
        if (nb < 0) continue;
        int64_t nc = b->bd[nb];
        if (nc == EMPTY) return 1;
        int64_t st = e->stamp + 2;
        e->stamp = st + 1;
        ScanInfo g = flood_scan(e, b->bd, nb, st, 0);
        if ((nc == opp && g.aux == 1) || (nc == c && g.aux > 1)) return 1;
    }
    return 0;
}

static int64_t try_play(Engine *e, Board *b, int64_t mv, int64_t count_stats) {
    if (mv == PASS_MV) {
        b->turn = 3 - b->turn;
        b->ko = -1;
        b->passes += 1;
        b->zh = (int64_t)((uint64_t)b->zh ^ (uint64_t)e->zob[162]);
        return 1;
    }
    if (mv < 0 || mv >= BOARD_SZ || b->bd[mv] != EMPTY) return 0;
    if (mv == b->ko) {
        if (count_stats) e->ko_rej += 1;
        return 0;
    }
    int64_t c = b->turn, opp = 3 - c, old_zh = b->zh;
    b->bd[mv] = c;
    b->zh = (int64_t)((uint64_t)b->zh ^ (uint64_t)e->zob[mv * 2 + (c - 1)]);
    int64_t total_caps = 0, last_cap = -1;
    for (int64_t d = 0; d < 4; d++) {
        int64_t nb = nb_at(mv, d);
        if (nb >= 0 && b->bd[nb] == opp) {
            int64_t st = e->stamp + 2;
            e->stamp = st + 1;
            ScanInfo og = flood_scan(e, b->bd, nb, st, 0);
            if (og.aux == 0) {
                for (int64_t i = 0; i < og.sz; i++) {
                    int64_t sq = e->stk[i];
                    b->bd[sq] = EMPTY;
                    b->zh = (int64_t)((uint64_t)b->zh ^ (uint64_t)e->zob[sq * 2 + (opp - 1)]);
                }
                total_caps += og.sz;
                last_cap = e->stk[og.sz - 1];
            }
        }
    }
    int64_t ost = e->stamp + 2;
    e->stamp = ost + 1;
    ScanInfo own = flood_scan(e, b->bd, mv, ost, 0);
    if (own.aux == 0) {
        b->bd[mv] = EMPTY;
        b->zh = old_zh;
        return 0;
    }
    if (count_stats) e->caps += total_caps;
    b->ko = (total_caps == 1 && own.sz == 1 && own.aux == 1) ? last_cap : -1;
    b->turn = opp;
    b->passes = 0;
    b->zh = (int64_t)((uint64_t)b->zh ^ (uint64_t)e->zob[162]);
    return 1;
}

static int64_t tromp_taylor_diff2(Engine *e, const int64_t *bd) {
    int64_t st = e->stamp + 1;
    e->stamp = st;
    int64_t b_area = 0, w_area = 0;
    for (int64_t sq = 0; sq < BOARD_SZ; sq++) {
        int64_t c = bd[sq];
        if (c == BLACK) { b_area += 1; }
        else if (c == WHITE) { w_area += 1; }
        else if (e->vis[sq] != st) {
            ScanInfo reg = flood_scan(e, bd, sq, st, 1);
            if (reg.aux == 1) b_area += reg.sz;
            else if (reg.aux == 2) w_area += reg.sz;
        }
    }
    return 2 * (b_area - w_area) - KOMI_HALF;
}

static int64_t add_node(Engine *e, int64_t mv, int64_t parent, int64_t turn) {
    int64_t id = e->node_cnt++;
    int64_t off = id * NODE_STRIDE;
    e->tree[off + 0] = mv;
    e->tree[off + 1] = parent;
    e->tree[off + 2] = -1;
    e->tree[off + 3] = -1;
    e->tree[off + 4] = 0;
    e->tree[off + 5] = 0;
    e->tree[off + 6] = 0;
    e->tree[off + 7] = 0;
    e->tree[off + 8] = turn;
    e->tree[off + 9] = 0;
    return id;
}

static void expand_node(Engine *e, const Board *b, int64_t nid) {
    if (e->node_cnt + ACT_CNT > MAX_NODES) return;
    int64_t off = nid * NODE_STRIDE;
    e->tree[off + 9] = 1;
    int64_t head = -1, tail = -1, added = 0, next_turn = 3 - b->turn;
    for (int64_t sq = 0; sq < BOARD_SZ; sq++) {
        if (b->bd[sq] == EMPTY && sq != b->ko && !is_true_eye(b->bd, sq, b->turn)
            && is_legal_move(e, b, sq)) {
            int64_t cid = add_node(e, sq, nid, next_turn);
            if (head < 0) head = cid; else e->tree[tail * NODE_STRIDE + 3] = cid;
            tail = cid;
            added += 1;
        }
    }
    if (added == 0 || b->passes > 0) {
        int64_t pid = add_node(e, PASS_MV, nid, next_turn);
        if (head < 0) head = pid; else e->tree[tail * NODE_STRIDE + 3] = pid;
    }
    e->tree[off + 2] = head;
}

static int64_t select_child(const Engine *e, int64_t nid) {
    int64_t p_off = nid * NODE_STRIDE;
    int64_t p_vis = e->tree[p_off + 4];
    double ln_p = p_vis > 1 ? ln_f64((double)p_vis) : 0.0;
    int64_t ch = e->tree[p_off + 2], best = ch;
    double best_sc = -1.0e18;
    while (ch >= 0) {
        int64_t co = ch * NODE_STRIDE;
        int64_t nc = e->tree[co + 4], na = e->tree[co + 6];
        double q_amaf = na > 0 ? (double)e->tree[co + 7] / (double)na : 0.5;
        double sc;
        if (nc == 0) {
            sc = 1.0e9 + 1.0e4 * q_amaf - (double)e->tree[co];
        } else {
            double fnc = (double)nc, fna = (double)na;
            double denom = fnc + fna + RAVE_BIAS * fnc * fna;
            double beta = denom > 0.0 ? fna / denom : 0.0;
            sc = (1.0 - beta) * ((double)e->tree[co + 5] / fnc) + beta * q_amaf
                + UCT_C * sqrt_f64(ln_p / fnc);
        }
        if (sc > best_sc) { best_sc = sc; best = ch; }
        ch = e->tree[co + 3];
    }
    return best;
}

static void record_amaf(Engine *e, int64_t mv, int64_t mover, int64_t sbase) {
    if (mv >= 0 && mv < BOARD_SZ && e->amaf[mv] < sbase) e->amaf[mv] = sbase + (mover - 1);
}

static int64_t playout_move(Engine *e, Board *b, int64_t last_mv) {
    e->rng = xs32(e->rng);
    if (last_mv >= 0 && last_mv < BOARD_SZ && (e->rng & 1) == 0) {
        int64_t d0 = (e->rng >> 1) & 3;
        for (int64_t k = 0; k < 4; k++) {
            int64_t nb = nb_at(last_mv, (d0 + k) & 3);
            if (nb >= 0 && b->bd[nb] == EMPTY && !is_true_eye(b->bd, nb, b->turn)
                && try_play(e, b, nb, 1)) {
                return nb;
            }
        }
    }
    e->rng = xs32(e->rng);
    int64_t start = e->rng % BOARD_SZ;
    for (int64_t k = 0; k < BOARD_SZ; k++) {
        int64_t sq = start + k;
        if (sq >= BOARD_SZ) sq -= BOARD_SZ;
        if (b->bd[sq] == EMPTY && !is_true_eye(b->bd, sq, b->turn) && try_play(e, b, sq, 1)) {
            return sq;
        }
    }
    try_play(e, b, PASS_MV, 1);
    return PASS_MV;
}

static int64_t run_playout(Engine *e, Board *b, int64_t last_mv, int64_t sbase) {
    int64_t lmv = last_mv, plies = 0;
    while (plies < MAX_PLAYOUT && b->passes < 2) {
        int64_t mover = b->turn;
        int64_t mv = playout_move(e, b, lmv);
        record_amaf(e, mv, mover, sbase);
        lmv = mv;
        plies += 1;
    }
    e->playout_plies += plies;
    return tromp_taylor_diff2(e, b->bd) > 0 ? 1 : 0;
}

static void backprop_rave(Engine *e, int64_t depth, int64_t bwin, int64_t sbase) {
    for (int64_t i = depth - 1; i >= 0; i--) {
        int64_t uo = e->path[i] * NODE_STRIDE;
        int64_t u_turn = e->tree[uo + 8];
        e->tree[uo + 4] += 1;
        e->tree[uo + 5] += (3 - u_turn == BLACK) ? bwin : (1 - bwin);
        int64_t tag = sbase + (u_turn - 1);
        int64_t w_ch = (u_turn == BLACK) ? bwin : (1 - bwin);
        int64_t ch = e->tree[uo + 2];
        while (ch >= 0) {
            int64_t co = ch * NODE_STRIDE;
            int64_t cmv = e->tree[co];
            if (cmv >= 0 && cmv < BOARD_SZ && e->amaf[cmv] == tag) {
                e->tree[co + 6] += 1;
                e->tree[co + 7] += w_ch;
            }
            ch = e->tree[co + 3];
        }
    }
}

static int64_t search_best_move(Engine *e, const Board *root_b, int64_t sims) {
    e->node_cnt = 0;
    int64_t root = add_node(e, -1, -1, root_b->turn);
    expand_node(e, root_b, root);
    for (int64_t s = 0; s < sims; s++) {
        e->sim_stamp += 2;
        int64_t sbase = e->sim_stamp;
        Board b = *root_b;
        int64_t cur = root, depth = 1, last_mv = -1;
        e->path[0] = root;
        while (e->tree[cur * NODE_STRIDE + 2] >= 0 && b.passes < 2 && depth < 255) {
            int64_t ch = select_child(e, cur);
            int64_t mv = e->tree[ch * NODE_STRIDE];
            int64_t mover = b.turn;
            try_play(e, &b, mv, 1);
            record_amaf(e, mv, mover, sbase);
            cur = ch;
            e->path[depth++] = cur;
            last_mv = mv;
        }
        if (b.passes < 2 && e->tree[cur * NODE_STRIDE + 9] == 0
            && e->tree[cur * NODE_STRIDE + 4] > 0) {
            expand_node(e, &b, cur);
            int64_t fch = e->tree[cur * NODE_STRIDE + 2];
            if (fch >= 0 && depth < 255) {
                int64_t mv = e->tree[fch * NODE_STRIDE];
                int64_t mover = b.turn;
                try_play(e, &b, mv, 1);
                record_amaf(e, mv, mover, sbase);
                cur = fch;
                e->path[depth++] = cur;
                last_mv = mv;
            }
        }
        int64_t bwin = run_playout(e, &b, last_mv, sbase);
        backprop_rave(e, depth, bwin, sbase);
    }
    int64_t best_mv = PASS_MV, best_vis = -1, best_win = -1;
    int64_t ch = e->tree[root * NODE_STRIDE + 2];
    while (ch >= 0) {
        int64_t co = ch * NODE_STRIDE;
        int64_t mv = e->tree[co], nv = e->tree[co + 4], nw = e->tree[co + 5];
        if (nv > best_vis || (nv == best_vis && nw > best_win)
            || (nv == best_vis && nw == best_win && mv < best_mv)) {
            best_vis = nv; best_win = nw; best_mv = mv;
        }
        ch = e->tree[co + 3];
    }
    return best_mv;
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || s[0] == '\0') return def_val;
    int64_t acc = 0;
    for (int64_t i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9' || acc > 100000) return def_val;
        acc = acc * 10 + (int64_t)(s[i] - '0');
    }
    return (acc > 0 && acc <= 1000000) ? acc : def_val;
}

int main(int argc, char **argv) {
    int64_t scale = argc > 1 ? parse_pos_int(argv[1], 1) : 1;
    int64_t total_plies = DEFAULT_PLIES * scale;
    Engine *e = (Engine *)calloc(1, sizeof(Engine));
    if (!e) return 1;
    init_zobrist(e);
    e->rng = 2463534242LL;
    Board game = { { 0 }, BLACK, -1, 0, 0 };
    int64_t total_nodes = 0, mv_hash = 2166136261LL, black_wins = 0, played = 0;
    for (int64_t ply = 0; ply < total_plies && game.passes < 2; ply++) {
        int64_t mv = search_best_move(e, &game, SIMS_PER_PLY);
        total_nodes += e->node_cnt;
        int64_t rvis = e->tree[4], rwin = e->tree[5];
        try_play(e, &game, mv, 1);
        int64_t diff2 = tromp_taylor_diff2(e, game.bd);
        if (diff2 > 0) black_wins += 1;
        mv_hash = fnv_mix(fnv_mix(fnv_mix(fnv_mix(mv_hash, mv), rvis), rwin), diff2 + 512);
        played += 1;
    }
    int64_t final_diff2 = tromp_taylor_diff2(e, game.bd);
    int64_t zh_hi = (int64_t)(((uint64_t)game.zh >> 32) & M32);
    int64_t zh_lo = (int64_t)((uint64_t)game.zh & M32);
    printf("game_go_mcts_rave_9x9 scale=%lld plies=%lld sims=%lld nodes=%lld\n",
        (long long)scale, (long long)played, (long long)(played * SIMS_PER_PLY),
        (long long)total_nodes);
    printf("stats caps=%lld ko_rej=%lld po_plies=%lld bwin=%lld diff2=%lld mv_hash=%lld zh=%lld:%lld\n",
        (long long)e->caps, (long long)e->ko_rej, (long long)e->playout_plies,
        (long long)black_wins, (long long)final_diff2, (long long)mv_hash,
        (long long)zh_hi, (long long)zh_lo);
    free(e);
    return 0;
}
