// 64-Bit Bitboard Chess Search Benchmark: Perft + Iterative-Deepening Negamax Alpha-Beta
// with Zobrist Hashing, Transposition Table, MVV-LVA Move Ordering, and Quiescence Search.
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    TT_SIZE = 16384,
    TT_MASK = 16383,
    MAX_PLY = 32,
    MAX_MOVES = 128,
    PERFT_DEPTH = 3,
    SEARCH_DEPTH = 4,
    Q_MAX_DEPTH = 3,
    INF_SCORE = 32000,
    MATE_SCORE = 30000
};

static const int32_t MAT[7] = {0, 100, 320, 330, 500, 900, 20000};
static const int32_t RAY_DR[8] = {1, 1, 0, 1, -1, -1, 0, -1};
static const int32_t RAY_DF[8] = {0, 1, 1, -1, 0, -1, -1, 1};
static const int32_t KN_DR[8] = {-2, -2, -1, -1, 1, 1, 2, 2};
static const int32_t KN_DF[8] = {-1, 1, -2, 2, -2, 2, -1, 1};
static const int32_t KG_DR[8] = {-1, -1, -1, 0, 0, 1, 1, 1};
static const int32_t KG_DF[8] = {-1, 0, 1, -1, 1, -1, 0, 1};

static const char *FENS[4] = {
    "r3k2r/p1ppqpb1/bn2pnp1/3PN3/1p2P3/2N2Q1p/PPPBBPPP/R3K2R w KQkq - 0 1",
    "8/2p5/3p4/KP5r/1R3p1k/8/4P1P1/8 w - - 0 1",
    "rnbq1k1r/pp1Pbppp/2p5/8/2B5/8/PPP1NnPP/RNBQK2R w KQ - 1 8",
    "r1b2rk1/pp1nqppp/2pbpn2/3p4/2PP4/2NBPN2/PPQ2PPP/R1B2RK1 w - - 0 1"
};

typedef struct {
    uint64_t ray[8][64];
    uint64_t kn[64];
    uint64_t kg[64];
    uint64_t pw[64];
    uint64_t pb[64];
    uint64_t zob[851];
} Tables;

typedef struct {
    uint64_t bb[12];
    uint64_t occ[2];
    int32_t sq[64];
    int32_t side;
    int32_t castle;
    int32_t ep;
    uint64_t zkey;
    int64_t nodes;
    int64_t tt_hits;
} Board;

typedef struct {
    int32_t cap;
    int32_t castle;
    int32_t ep;
    uint64_t zkey;
} Undo;

typedef struct {
    uint64_t key;
    int32_t packed;
    int32_t mv;
} TTEntry;

typedef struct {
    Board bd;
    TTEntry tt[TT_SIZE];
    int32_t mb[MAX_PLY * MAX_MOVES];
    int32_t ms[MAX_PLY * MAX_MOVES];
} Search;

static inline int32_t b_lsb(uint64_t x) {
    return (int32_t)__builtin_ctzll(x);
}

static inline int32_t b_msb(uint64_t x) {
    return 63 - (int32_t)__builtin_clzll(x);
}

static inline int32_t b_popcnt(uint64_t x) {
    return (int32_t)__builtin_popcountll(x);
}

static inline int32_t emv(int32_t fr, int32_t to, int32_t pr, int32_t fl) {
    return fr | (to << 6) | (pr << 12) | (fl << 15);
}

static inline int32_t cmask(int32_t q) {
    if (q == 0) return 13;
    if (q == 4) return 12;
    if (q == 7) return 14;
    if (q == 56) return 7;
    if (q == 60) return 3;
    if (q == 63) return 11;
    return 15;
}

static uint32_t xs32(uint32_t *st) {
    uint32_t x = *st;
    x ^= (x << 13);
    x ^= (x >> 17);
    x ^= (x << 5);
    *st = x;
    return x;
}

static uint64_t fnv_u32(uint64_t h, uint32_t v) {
    for (int k = 0; k < 4; k++) {
        h ^= (uint64_t)((v >> (k * 8)) & 255u);
        h *= 1099511628211ULL;
    }
    return h;
}

static uint64_t fnv_i64(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    h = fnv_u32(h, (uint32_t)(u & 0xFFFFFFFFu));
    h = fnv_u32(h, (uint32_t)((u >> 32) & 0xFFFFFFFFu));
    return h;
}

static void init_tables(Tables *t) {
    memset(t, 0, sizeof(*t));
    for (int sq = 0; sq < 64; sq++) {
        int r = sq >> 3;
        int f = sq & 7;
        for (int d = 0; d < 8; d++) {
            uint64_t mask = 0;
            int nr = r + RAY_DR[d];
            int nf = f + RAY_DF[d];
            while (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
                mask |= (1ULL << (nr * 8 + nf));
                nr += RAY_DR[d];
                nf += RAY_DF[d];
            }
            t->ray[d][sq] = mask;
        }
        uint64_t km = 0, kgm = 0;
        for (int i = 0; i < 8; i++) {
            int nr = r + KN_DR[i], nf = f + KN_DF[i];
            if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
                km |= (1ULL << (nr * 8 + nf));
            }
            int kr = r + KG_DR[i], kf = f + KG_DF[i];
            if (kr >= 0 && kr < 8 && kf >= 0 && kf < 8) {
                kgm |= (1ULL << (kr * 8 + kf));
            }
        }
        t->kn[sq] = km;
        t->kg[sq] = kgm;
        uint64_t wm = 0, bm = 0;
        if (r < 7) {
            if (f > 0) wm |= (1ULL << ((r + 1) * 8 + (f - 1)));
            if (f < 7) wm |= (1ULL << ((r + 1) * 8 + (f + 1)));
        }
        if (r > 0) {
            if (f > 0) bm |= (1ULL << ((r - 1) * 8 + (f - 1)));
            if (f < 7) bm |= (1ULL << ((r - 1) * 8 + (f + 1)));
        }
        t->pw[sq] = wm;
        t->pb[sq] = bm;
    }
    uint32_t st = 2654435769u;
    for (int i = 0; i < 851; i++) {
        uint32_t lo = xs32(&st);
        uint32_t hi = xs32(&st);
        t->zob[i] = ((uint64_t)hi << 32) | (uint64_t)lo;
    }
}

static inline uint64_t ray_attack(const Tables *t, int dir, int sq, uint64_t occ) {
    uint64_t atk = t->ray[dir][sq];
    uint64_t blk = atk & occ;
    if (blk) {
        int bsq = (dir < 4) ? b_lsb(blk) : b_msb(blk);
        atk ^= t->ray[dir][bsq];
    }
    return atk;
}

static inline uint64_t bishop_atk(const Tables *t, int sq, uint64_t occ) {
    return ray_attack(t, 1, sq, occ) | ray_attack(t, 3, sq, occ) |
           ray_attack(t, 5, sq, occ) | ray_attack(t, 7, sq, occ);
}

static inline uint64_t rook_atk(const Tables *t, int sq, uint64_t occ) {
    return ray_attack(t, 0, sq, occ) | ray_attack(t, 2, sq, occ) |
           ray_attack(t, 4, sq, occ) | ray_attack(t, 6, sq, occ);
}

static int is_attacked(const Board *b, const Tables *t, int sq, int by) {
    uint64_t occ = b->occ[0] | b->occ[1];
    int base = by * 6;
    uint64_t pmask = (by == 0) ? t->pb[sq] : t->pw[sq];
    if (pmask & b->bb[base + 0]) return 1;
    if (t->kn[sq] & b->bb[base + 1]) return 1;
    if (t->kg[sq] & b->bb[base + 5]) return 1;
    uint64_t bq = b->bb[base + 2] | b->bb[base + 4];
    if (bishop_atk(t, sq, occ) & bq) return 1;
    uint64_t rq = b->bb[base + 3] | b->bb[base + 4];
    if (rook_atk(t, sq, occ) & rq) return 1;
    return 0;
}

static int piece_from_char(char c) {
    switch (c) {
        case 'P': return 1;
        case 'N': return 2;
        case 'B': return 3;
        case 'R': return 4;
        case 'Q': return 5;
        case 'K': return 6;
        case 'p': return 7;
        case 'n': return 8;
        case 'b': return 9;
        case 'r': return 10;
        case 'q': return 11;
        case 'k': return 12;
        default: return 0;
    }
}

static void parse_fen(const char *fen, Board *b, const Tables *t) {
    memset(b, 0, sizeof(*b));
    b->ep = -1;
    int r = 7, f = 0;
    const char *p = fen;
    while (*p && *p != ' ') {
        if (*p == '/') {
            r--;
            f = 0;
        } else if (*p >= '1' && *p <= '8') {
            f += (*p - '0');
        } else {
            int pc = piece_from_char(*p);
            if (pc > 0) {
                int sq = r * 8 + f;
                uint64_t bit = 1ULL << sq;
                b->sq[sq] = pc;
                b->bb[pc - 1] |= bit;
                b->occ[(pc > 6) ? 1 : 0] |= bit;
                b->zkey ^= t->zob[(pc - 1) * 64 + sq];
                f++;
            }
        }
        p++;
    }
    if (*p == ' ') p++;
    b->side = (*p == 'b') ? 1 : 0;
    if (b->side) b->zkey ^= t->zob[768];
    while (*p && *p != ' ') p++;
    if (*p == ' ') p++;
    int castle = 0;
    while (*p && *p != ' ') {
        if (*p == 'K') castle |= 1;
        else if (*p == 'Q') castle |= 2;
        else if (*p == 'k') castle |= 4;
        else if (*p == 'q') castle |= 8;
        p++;
    }
    b->castle = castle;
    b->zkey ^= t->zob[769 + castle];
    if (*p == ' ') p++;
    if (*p >= 'a' && *p <= 'h' && p[1] >= '1' && p[1] <= '8') {
        b->ep = (p[1] - '1') * 8 + (p[0] - 'a');
    }
    b->zkey ^= t->zob[785 + b->ep + 1];
}

static void make_move(Board *b, const Tables *t, int32_t mv, Undo *u) {
    int fr = mv & 63;
    int to = (mv >> 6) & 63;
    int pr = (mv >> 12) & 7;
    int fl = (mv >> 15) & 7;
    int sd = b->side;
    int op = 1 - sd;
    int pc = b->sq[fr];
    int cap = (fl == 3) ? ((sd == 0) ? 7 : 1) : b->sq[to];

    u->cap = cap;
    u->castle = b->castle;
    u->ep = b->ep;
    u->zkey = b->zkey;

    b->zkey ^= t->zob[769 + b->castle];
    b->zkey ^= t->zob[785 + b->ep + 1];

    uint64_t fbit = 1ULL << fr;
    uint64_t tbit = 1ULL << to;

    b->sq[fr] = 0;
    b->bb[pc - 1] ^= fbit;
    b->occ[sd] ^= fbit;
    b->zkey ^= t->zob[(pc - 1) * 64 + fr];

    if (fl == 3) {
        int csq = (sd == 0) ? (to - 8) : (to + 8);
        uint64_t cbit = 1ULL << csq;
        b->sq[csq] = 0;
        b->bb[cap - 1] ^= cbit;
        b->occ[op] ^= cbit;
        b->zkey ^= t->zob[(cap - 1) * 64 + csq];
    } else if (cap > 0) {
        b->bb[cap - 1] ^= tbit;
        b->occ[op] ^= tbit;
        b->zkey ^= t->zob[(cap - 1) * 64 + to];
    }

    int npc = (pr > 0) ? (sd * 6 + pr) : pc;
    b->sq[to] = npc;
    b->bb[npc - 1] |= tbit;
    b->occ[sd] |= tbit;
    b->zkey ^= t->zob[(npc - 1) * 64 + to];

    if (fl == 4) {
        int rfr, rto;
        if (to == 6) { rfr = 7; rto = 5; }
        else if (to == 2) { rfr = 0; rto = 3; }
        else if (to == 62) { rfr = 63; rto = 61; }
        else { rfr = 56; rto = 59; }
        int rpc = sd * 6 + 4;
        uint64_t rbits = (1ULL << rfr) | (1ULL << rto);
        b->sq[rfr] = 0;
        b->sq[rto] = rpc;
        b->bb[rpc - 1] ^= rbits;
        b->occ[sd] ^= rbits;
        b->zkey ^= t->zob[(rpc - 1) * 64 + rfr];
        b->zkey ^= t->zob[(rpc - 1) * 64 + rto];
    }

    b->castle &= cmask(fr) & cmask(to);
    b->ep = (fl == 2) ? ((fr + to) >> 1) : -1;
    b->side = op;
    b->zkey ^= t->zob[768];
    b->zkey ^= t->zob[769 + b->castle];
    b->zkey ^= t->zob[785 + b->ep + 1];
}

static void unmake_move(Board *b, int32_t mv, const Undo *u) {
    int fr = mv & 63;
    int to = (mv >> 6) & 63;
    int pr = (mv >> 12) & 7;
    int fl = (mv >> 15) & 7;
    int op = b->side;
    int sd = 1 - op;
    int npc = b->sq[to];
    int pc = (pr > 0) ? (sd * 6 + 1) : npc;

    uint64_t fbit = 1ULL << fr;
    uint64_t tbit = 1ULL << to;

    b->bb[npc - 1] ^= tbit;
    b->occ[sd] ^= tbit;
    b->sq[to] = 0;

    b->bb[pc - 1] |= fbit;
    b->occ[sd] |= fbit;
    b->sq[fr] = pc;

    if (fl == 3) {
        int csq = (sd == 0) ? (to - 8) : (to + 8);
        uint64_t cbit = 1ULL << csq;
        b->sq[csq] = u->cap;
        b->bb[u->cap - 1] |= cbit;
        b->occ[op] |= cbit;
    } else if (u->cap > 0) {
        b->sq[to] = u->cap;
        b->bb[u->cap - 1] |= tbit;
        b->occ[op] |= tbit;
    }

    if (fl == 4) {
        int rfr, rto;
        if (to == 6) { rfr = 7; rto = 5; }
        else if (to == 2) { rfr = 0; rto = 3; }
        else if (to == 62) { rfr = 63; rto = 61; }
        else { rfr = 56; rto = 59; }
        int rpc = sd * 6 + 4;
        uint64_t rbits = (1ULL << rfr) | (1ULL << rto);
        b->sq[rto] = 0;
        b->sq[rfr] = rpc;
        b->bb[rpc - 1] ^= rbits;
        b->occ[sd] ^= rbits;
    }

    b->side = sd;
    b->castle = u->castle;
    b->ep = u->ep;
    b->zkey = u->zkey;
}

static int gen_moves(const Board *b, const Tables *t, int32_t *out, int caps_only) {
    int n = 0;
    int sd = b->side;
    int op = 1 - sd;
    int base = sd * 6;
    uint64_t own = b->occ[sd];
    uint64_t enemy = b->occ[op];
    uint64_t occ = own | enemy;

    // 1. Pawns
    uint64_t pawns = b->bb[base + 0];
    int step = (sd == 0) ? 8 : -8;
    int start_r = (sd == 0) ? 1 : 6;
    int promo_r = (sd == 0) ? 7 : 0;
    while (pawns) {
        int fr = b_lsb(pawns);
        pawns &= pawns - 1;
        int to = fr + step;
        int tr = to >> 3;
        if (((occ >> to) & 1ULL) == 0) {
            if (tr == promo_r) {
                out[n++] = emv(fr, to, 5, 0);
                out[n++] = emv(fr, to, 4, 0);
                out[n++] = emv(fr, to, 3, 0);
                out[n++] = emv(fr, to, 2, 0);
            } else if (!caps_only) {
                out[n++] = emv(fr, to, 0, 0);
                if ((fr >> 3) == start_r) {
                    int to2 = to + step;
                    if (((occ >> to2) & 1ULL) == 0) {
                        out[n++] = emv(fr, to2, 0, 2);
                    }
                }
            }
        }
        uint64_t patk = (sd == 0) ? t->pw[fr] : t->pb[fr];
        uint64_t caps = patk & enemy;
        while (caps) {
            int cto = b_lsb(caps);
            caps &= caps - 1;
            if ((cto >> 3) == promo_r) {
                out[n++] = emv(fr, cto, 5, 1);
                out[n++] = emv(fr, cto, 4, 1);
                out[n++] = emv(fr, cto, 3, 1);
                out[n++] = emv(fr, cto, 2, 1);
            } else {
                out[n++] = emv(fr, cto, 0, 1);
            }
        }
        if (b->ep >= 0 && ((patk >> b->ep) & 1ULL)) {
            out[n++] = emv(fr, b->ep, 0, 3);
        }
    }

    uint64_t target = caps_only ? enemy : ~own;

    // 2. Knights
    uint64_t bb = b->bb[base + 1];
    while (bb) {
        int fr = b_lsb(bb);
        bb &= bb - 1;
        uint64_t atk = t->kn[fr] & target;
        while (atk) {
            int to = b_lsb(atk);
            atk &= atk - 1;
            out[n++] = emv(fr, to, 0, ((enemy >> to) & 1ULL) ? 1 : 0);
        }
    }

    // 3. Bishops
    bb = b->bb[base + 2];
    while (bb) {
        int fr = b_lsb(bb);
        bb &= bb - 1;
        uint64_t atk = bishop_atk(t, fr, occ) & target;
        while (atk) {
            int to = b_lsb(atk);
            atk &= atk - 1;
            out[n++] = emv(fr, to, 0, ((enemy >> to) & 1ULL) ? 1 : 0);
        }
    }

    // 4. Rooks
    bb = b->bb[base + 3];
    while (bb) {
        int fr = b_lsb(bb);
        bb &= bb - 1;
        uint64_t atk = rook_atk(t, fr, occ) & target;
        while (atk) {
            int to = b_lsb(atk);
            atk &= atk - 1;
            out[n++] = emv(fr, to, 0, ((enemy >> to) & 1ULL) ? 1 : 0);
        }
    }

    // 5. Queens
    bb = b->bb[base + 4];
    while (bb) {
        int fr = b_lsb(bb);
        bb &= bb - 1;
        uint64_t atk = (bishop_atk(t, fr, occ) | rook_atk(t, fr, occ)) & target;
        while (atk) {
            int to = b_lsb(atk);
            atk &= atk - 1;
            out[n++] = emv(fr, to, 0, ((enemy >> to) & 1ULL) ? 1 : 0);
        }
    }

    // 6. King
    bb = b->bb[base + 5];
    if (bb) {
        int fr = b_lsb(bb);
        uint64_t atk = t->kg[fr] & target;
        while (atk) {
            int to = b_lsb(atk);
            atk &= atk - 1;
            out[n++] = emv(fr, to, 0, ((enemy >> to) & 1ULL) ? 1 : 0);
        }
        if (!caps_only) {
            if (sd == 0 && fr == 4) {
                if ((b->castle & 1) && (occ & ((1ULL << 5) | (1ULL << 6))) == 0 &&
                    !is_attacked(b, t, 4, 1) && !is_attacked(b, t, 5, 1)) {
                    out[n++] = emv(4, 6, 0, 4);
                }
                if ((b->castle & 2) && (occ & ((1ULL << 1) | (1ULL << 2) | (1ULL << 3))) == 0 &&
                    !is_attacked(b, t, 4, 1) && !is_attacked(b, t, 3, 1)) {
                    out[n++] = emv(4, 2, 0, 4);
                }
            } else if (sd == 1 && fr == 60) {
                if ((b->castle & 4) && (occ & ((1ULL << 61) | (1ULL << 62))) == 0 &&
                    !is_attacked(b, t, 60, 0) && !is_attacked(b, t, 61, 0)) {
                    out[n++] = emv(60, 62, 0, 4);
                }
                if ((b->castle & 8) && (occ & ((1ULL << 57) | (1ULL << 58) | (1ULL << 59))) == 0 &&
                    !is_attacked(b, t, 60, 0) && !is_attacked(b, t, 59, 0)) {
                    out[n++] = emv(60, 58, 0, 4);
                }
            }
        }
    }
    return n;
}

static int64_t perft(Search *s, const Tables *t, int depth, int ply) {
    if (depth <= 0) return 1;
    int32_t *moves = &s->mb[ply * MAX_MOVES];
    int n = gen_moves(&s->bd, t, moves, 0);
    int64_t nodes = 0;
    int sd = s->bd.side;
    for (int i = 0; i < n; i++) {
        Undo u;
        make_move(&s->bd, t, moves[i], &u);
        int ksq = b_lsb(s->bd.bb[sd * 6 + 5]);
        if (!is_attacked(&s->bd, t, ksq, 1 - sd)) {
            nodes += (depth == 1) ? 1 : perft(s, t, depth - 1, ply + 1);
        }
        unmake_move(&s->bd, moves[i], &u);
    }
    return nodes;
}

static int32_t eval_board(const Board *b, const Tables *t) {
    int32_t sc = 0;
    for (int pc = 1; pc <= 12; pc++) {
        int col = (pc > 6) ? 1 : 0;
        int pt = (pc > 6) ? (pc - 6) : pc;
        int sgn = (col == 0) ? 1 : -1;
        uint64_t bb = b->bb[pc - 1];
        while (bb) {
            int sq = b_lsb(bb);
            bb &= bb - 1;
            int r = sq >> 3;
            int f = sq & 7;
            int rw = (col == 0) ? r : (7 - r);
            int cf = (f < 7 - f) ? f : (7 - f);
            int cr = (r < 7 - r) ? r : (7 - r);
            int ctr = cf + cr;
            int32_t pst = 0;
            if (pt == 1) pst = rw * 8 + cf * 4;
            else if (pt == 2) pst = ctr * 7;
            else if (pt == 3) pst = ctr * 4 + ((rw >= 1 && rw <= 5) ? 6 : 0);
            else if (pt == 4) pst = ((rw == 6) ? 20 : 0) + cf * 2;
            else if (pt == 5) pst = ctr * 2;
            else pst = ((rw == 0) ? 15 : -rw * 5) + ((f <= 2 || f >= 6) ? 12 : -cf * 6);
            sc += sgn * (MAT[pt] + pst);
        }
    }
    if (b->bb[5]) {
        int wk = b_lsb(b->bb[5]);
        sc += b_popcnt(t->kg[wk] & b->bb[0]) * 8;
    }
    if (b->bb[11]) {
        int bk = b_lsb(b->bb[11]);
        sc -= b_popcnt(t->kg[bk] & b->bb[6]) * 8;
    }
    return (b->side == 0) ? sc : -sc;
}

static int32_t score_move(const Board *b, int32_t mv, int32_t tt_mv) {
    if (mv == tt_mv) return 1000000;
    int fr = mv & 63;
    int to = (mv >> 6) & 63;
    int pr = (mv >> 12) & 7;
    int fl = (mv >> 15) & 7;
    if (fl == 1 || fl == 3) {
        int vpc = (fl == 3) ? 1 : b->sq[to];
        int vpt = (vpc > 6) ? (vpc - 6) : vpc;
        int apc = b->sq[fr];
        int apt = (apc > 6) ? (apc - 6) : apc;
        return 100000 + MAT[vpt] * 16 - MAT[apt] + ((pr > 0) ? MAT[pr] : 0);
    }
    if (pr > 0) return 50000 + MAT[pr];
    return (fl == 4) ? 1000 : 0;
}

static int32_t quiesce(Search *s, const Tables *t, int32_t alpha, int32_t beta, int ply, int qd) {
    s->bd.nodes++;
    int32_t stand = eval_board(&s->bd, t);
    if (stand >= beta) return beta;
    if (stand > alpha) alpha = stand;
    if (qd >= Q_MAX_DEPTH || ply >= MAX_PLY - 1) return alpha;

    int32_t *moves = &s->mb[ply * MAX_MOVES];
    int32_t *scores = &s->ms[ply * MAX_MOVES];
    int n = gen_moves(&s->bd, t, moves, 1);
    for (int i = 0; i < n; i++) {
        scores[i] = score_move(&s->bd, moves[i], 0);
    }
    int sd = s->bd.side;
    for (int i = 0; i < n; i++) {
        int bi = i;
        for (int j = i + 1; j < n; j++) {
            if (scores[j] > scores[bi]) bi = j;
        }
        if (bi != i) {
            int32_t tm = moves[i]; moves[i] = moves[bi]; moves[bi] = tm;
            int32_t ts = scores[i]; scores[i] = scores[bi]; scores[bi] = ts;
        }
        Undo u;
        make_move(&s->bd, t, moves[i], &u);
        int ksq = b_lsb(s->bd.bb[sd * 6 + 5]);
        if (!is_attacked(&s->bd, t, ksq, 1 - sd)) {
            int32_t sc = -quiesce(s, t, -beta, -alpha, ply + 1, qd + 1);
            unmake_move(&s->bd, moves[i], &u);
            if (sc >= beta) return beta;
            if (sc > alpha) alpha = sc;
        } else {
            unmake_move(&s->bd, moves[i], &u);
        }
    }
    return alpha;
}

static int32_t alphabeta(Search *s, const Tables *t, int depth, int32_t alpha, int32_t beta,
                         int ply, int32_t *best_out) {
    s->bd.nodes++;
    int32_t orig_alpha = alpha;
    int32_t tt_mv = 0;
    uint32_t idx = (uint32_t)(s->bd.zkey & TT_MASK);
    TTEntry *te = &s->tt[idx];
    if (te->key == s->bd.zkey && (te->packed & 3) != 0) {
        tt_mv = te->mv;
        int tt_fl = te->packed & 3;
        int tt_dp = (te->packed >> 2) & 255;
        int32_t tt_sc = (te->packed >> 10) - 65536;
        if (ply > 0 && tt_dp >= depth) {
            s->bd.tt_hits++;
            if (tt_fl == 1) return tt_sc;
            if (tt_fl == 2 && tt_sc > alpha) alpha = tt_sc;
            else if (tt_fl == 3 && tt_sc < beta) beta = tt_sc;
            if (alpha >= beta) return tt_sc;
        }
    }

    if (depth <= 0 || ply >= MAX_PLY - 1) {
        return quiesce(s, t, alpha, beta, ply, 0);
    }

    int32_t *moves = &s->mb[ply * MAX_MOVES];
    int32_t *scores = &s->ms[ply * MAX_MOVES];
    int n = gen_moves(&s->bd, t, moves, 0);
    for (int i = 0; i < n; i++) {
        scores[i] = score_move(&s->bd, moves[i], tt_mv);
    }

    int sd = s->bd.side;
    int legal = 0;
    int32_t best_sc = -INF_SCORE;
    int32_t best_mv = 0;

    for (int i = 0; i < n; i++) {
        int bi = i;
        for (int j = i + 1; j < n; j++) {
            if (scores[j] > scores[bi]) bi = j;
        }
        if (bi != i) {
            int32_t tm = moves[i]; moves[i] = moves[bi]; moves[bi] = tm;
            int32_t ts = scores[i]; scores[i] = scores[bi]; scores[bi] = ts;
        }
        int32_t mv = moves[i];
        Undo u;
        make_move(&s->bd, t, mv, &u);
        int ksq = b_lsb(s->bd.bb[sd * 6 + 5]);
        if (!is_attacked(&s->bd, t, ksq, 1 - sd)) {
            legal++;
            int32_t dummy = 0;
            int32_t sc = -alphabeta(s, t, depth - 1, -beta, -alpha, ply + 1, &dummy);
            unmake_move(&s->bd, mv, &u);
            if (sc > best_sc) {
                best_sc = sc;
                best_mv = mv;
            }
            if (sc > alpha) alpha = sc;
            if (alpha >= beta) break;
        } else {
            unmake_move(&s->bd, mv, &u);
        }
    }

    if (legal == 0) {
        int ksq = b_lsb(s->bd.bb[sd * 6 + 5]);
        if (best_out) *best_out = 0;
        return is_attacked(&s->bd, t, ksq, 1 - sd) ? (-MATE_SCORE + ply) : 0;
    }

    int fl = (best_sc <= orig_alpha) ? 3 : ((best_sc >= beta) ? 2 : 1);
    te->key = s->bd.zkey;
    te->packed = fl | (depth << 2) | ((best_sc + 65536) << 10);
    te->mv = best_mv;
    if (best_out) *best_out = best_mv;
    return best_sc;
}

static void fmt_uci(int32_t mv, char out[8]) {
    if (mv == 0) {
        strcpy(out, "0000");
        return;
    }
    int fr = mv & 63;
    int to = (mv >> 6) & 63;
    int pr = (mv >> 12) & 7;
    out[0] = (char)('a' + (fr & 7));
    out[1] = (char)('1' + (fr >> 3));
    out[2] = (char)('a' + (to & 7));
    out[3] = (char)('1' + (to >> 3));
    if (pr >= 2 && pr <= 5) {
        const char pchars[6] = {' ', ' ', 'n', 'b', 'r', 'q'};
        out[4] = pchars[pr];
        out[5] = '\0';
    } else {
        out[4] = '\0';
    }
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9' || acc > 1000000) return def_val;
        acc = acc * 10 + (s[i] - '0');
    }
    return (acc > 0 && acc <= 1000000) ? acc : def_val;
}

int main(int argc, char **argv) {
    int64_t scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    static Tables tbl;
    static Search s;
    init_tables(&tbl);

    int64_t tot_perft = 0, tot_nodes = 0, tot_hits = 0;
    int64_t last_pf[4] = {0}, last_mv[4] = {0}, last_sc[4] = {0};
    int64_t last_nd[4] = {0}, last_ht[4] = {0};
    uint64_t mv_hash = 0xcbf29ce484222325ULL;
    uint64_t chk = 0xcbf29ce484222325ULL;

    for (int64_t r = 0; r < scale; r++) {
        for (int p = 0; p < 4; p++) {
            parse_fen(FENS[p], &s.bd, &tbl);
            int64_t pf = perft(&s, &tbl, PERFT_DEPTH, 0);
            memset(s.tt, 0, sizeof(s.tt));
            s.bd.nodes = 0;
            s.bd.tt_hits = 0;
            int32_t best_mv = 0, best_sc = 0;
            for (int d = 1; d <= SEARCH_DEPTH; d++) {
                best_sc = alphabeta(&s, &tbl, d, -INF_SCORE, INF_SCORE, 0, &best_mv);
            }
            int64_t nd = s.bd.nodes;
            int64_t ht = s.bd.tt_hits;
            tot_perft += pf;
            tot_nodes += nd;
            tot_hits += ht;
            last_pf[p] = pf;
            last_mv[p] = best_mv;
            last_sc[p] = best_sc;
            last_nd[p] = nd;
            last_ht[p] = ht;
            mv_hash = fnv_i64(fnv_i64(fnv_i64(mv_hash, p), best_mv), best_sc);
            chk = fnv_i64(fnv_i64(fnv_i64(fnv_i64(fnv_i64(chk, pf), nd), ht), best_mv), best_sc);
        }
    }
    chk = fnv_i64(fnv_i64(fnv_i64(fnv_i64(chk, tot_perft), tot_nodes), tot_hits), (int64_t)mv_hash);

    printf("chess_alphabeta_tt scale=%" PRId64 " rounds=%" PRId64
           " positions=4 perft_depth=%d search_depth=%d\n",
           scale, scale, PERFT_DEPTH, SEARCH_DEPTH);
    for (int p = 0; p < 4; p++) {
        char uci[8];
        fmt_uci((int32_t)last_mv[p], uci);
        printf("pos%d perft=%" PRId64 " best=%s score=%" PRId64
               " nodes=%" PRId64 " tt_hits=%" PRId64 "\n",
               p, last_pf[p], uci, last_sc[p], last_nd[p], last_ht[p]);
    }
    printf("summary perft_nodes=%" PRId64 " search_nodes=%" PRId64 " tt_hits=%" PRId64
           " best_move_hash=%016" PRIx64 " checksum=%016" PRIx64 "\n",
           tot_perft, tot_nodes, tot_hits, mv_hash, chk);
    return 0;
}
