/* Bitboard Chess Alpha-Beta + Quiescence + Zobrist TT Benchmark (C99).
 *
 * 64-bit bitboard chess engine with legal move generation, piece-square
 * evaluation, Zobrist transposition table, killer + MVV-LVA move ordering,
 * and iterative-deepening negamax alpha-beta + quiescence search across
 * 4 tactical middlegame positions.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define NUM_POS 4
#define TARGET_DEPTH 6
#define MAX_PLY 32
#define MAX_MOVES 256
#define TT_SIZE 32768
#define TT_MASK 32767

#define WHITE 0
#define BLACK 1

#define PT_P 0
#define PT_N 1
#define PT_B 2
#define PT_R 3
#define PT_Q 4
#define PT_K 5
#define NO_PIECE (-1)

#define FL_QUIET 0
#define FL_CAP 1
#define FL_DBL 2
#define FL_EP 3
#define FL_KC 4
#define FL_QC 5

#define TT_NONE 0
#define TT_EXACT 1
#define TT_LOWER 2
#define TT_UPPER 3

#define INF_SCORE 50000
#define MATE_SCORE 30000
#define MATE_BOUND 29000

#define FNV64_OFF 14695981039346656037ULL
#define FNV64_PRIME 1099511628211ULL

static const int PVAL[6] = {100, 320, 330, 500, 900, 20000};

/* Piece-square tables from White's perspective (sq = rank*8 + file, a1=0..h8=63). */
static const int PST[6][64] = {
    /* Pawn */
    {
        0,   0,   0,   0,   0,   0,   0,   0,
        5,  10,  10, -20, -20,  10,  10,   5,
        5,  -5, -10,   0,   0, -10,  -5,   5,
        0,   0,   0,  20,  20,   0,   0,   0,
        5,   5,  10,  25,  25,  10,   5,   5,
        10, 10,  20,  30,  30,  20,  10,  10,
        50, 50,  50,  50,  50,  50,  50,  50,
        0,   0,   0,   0,   0,   0,   0,   0
    },
    /* Knight */
    {
        -50, -40, -30, -30, -30, -30, -40, -50,
        -40, -20,   0,   5,   5,   0, -20, -40,
        -30,   5,  10,  15,  15,  10,   5, -30,
        -30,   0,  15,  20,  20,  15,   0, -30,
        -30,   5,  15,  20,  20,  15,   5, -30,
        -30,   0,  10,  15,  15,  10,   0, -30,
        -40, -20,   0,   0,   0,   0, -20, -40,
        -50, -40, -30, -30, -30, -30, -40, -50
    },
    /* Bishop */
    {
        -20, -10, -10, -10, -10, -10, -10, -20,
        -10,   5,   0,   0,   0,   0,   5, -10,
        -10,  10,  10,  10,  10,  10,  10, -10,
        -10,   0,  10,  10,  10,  10,   0, -10,
        -10,   5,   5,  10,  10,   5,   5, -10,
        -10,   0,   5,  10,  10,   5,   0, -10,
        -10,   0,   0,   0,   0,   0,   0, -10,
        -20, -10, -10, -10, -10, -10, -10, -20
    },
    /* Rook */
    {
        0,   0,   0,   5,   5,   0,   0,   0,
        -5,  0,   0,   0,   0,   0,   0,  -5,
        -5,  0,   0,   0,   0,   0,   0,  -5,
        -5,  0,   0,   0,   0,   0,   0,  -5,
        -5,  0,   0,   0,   0,   0,   0,  -5,
        -5,  0,   0,   0,   0,   0,   0,  -5,
        5,  10,  10,  10,  10,  10,  10,   5,
        0,   0,   0,   0,   0,   0,   0,   0
    },
    /* Queen */
    {
        -20, -10, -10,  -5,  -5, -10, -10, -20,
        -10,   0,   5,   0,   0,   0,   0, -10,
        -10,   5,   5,   5,   5,   5,   0, -10,
         0,    0,   5,   5,   5,   5,   0,  -5,
        -5,    0,   5,   5,   5,   5,   0,  -5,
        -10,   0,   5,   5,   5,   5,   0, -10,
        -10,   0,   0,   0,   0,   0,   0, -10,
        -20, -10, -10,  -5,  -5, -10, -10, -20
    },
    /* King */
    {
        20,  30,  10,   0,   0,  10,  30,  20,
        20,  20,   0,   0,   0,   0,  20,  20,
        -10, -20, -20, -20, -20, -20, -20, -10,
        -20, -30, -30, -40, -40, -30, -30, -20,
        -30, -40, -40, -50, -50, -40, -40, -30,
        -30, -40, -40, -50, -50, -40, -40, -30,
        -30, -40, -40, -50, -50, -40, -40, -30,
        -30, -40, -40, -50, -50, -40, -40, -30
    }
};

/* Castling mask table: bit 0=WK, 1=WQ, 2=BK, 3=BQ. */
static const int CASTLE_MASK[64] = {
    13, 15, 15, 15, 12, 15, 15, 14,
    15, 15, 15, 15, 15, 15, 15, 15,
    15, 15, 15, 15, 15, 15, 15, 15,
    15, 15, 15, 15, 15, 15, 15, 15,
    15, 15, 15, 15, 15, 15, 15, 15,
    15, 15, 15, 15, 15, 15, 15, 15,
    15, 15, 15, 15, 15, 15, 15, 15,
     7, 15, 15, 15,  3, 15, 15, 11
};

/* 4 curated tactical middlegame positions (FENs):
 * 0: r3k2r/p1ppqpb1/bn2pnp1/3PN3/1p2P3/2N2Q1p/PPPBBPPP/R3K2R w KQkq - (Kiwipete)
 * 1: r3k2r/Pppp1ppp/1b3nbN/nP6/BBP1P3/q4N2/Pp1P2PP/R2Q1RK1 w kq -
 * 2: r2q1rk1/ppp2ppp/2n1bn2/2bpp3/4P3/2NP1NP1/PPP1QPBP/R1B2RK1 w - -
 * 3: 1k1r3q/1ppn3p/p4b2/4p3/8/P2N2P1/1PP1R1BP/2K1Q3 w - -
 */
static const char *POS_FENS[NUM_POS] = {
    "r3k2r/p1ppqpb1/bn2pnp1/3PN3/1p2P3/2N2Q1p/PPPBBPPP/R3K2R w KQkq -",
    "r3k2r/Pppp1ppp/1b3nbN/nP6/BBP1P3/q4N2/Pp1P2PP/R2Q1RK1 w kq -",
    "r2q1rk1/ppp2ppp/2n1bn2/2bpp3/4P3/2NP1NP1/PPP1QPBP/R1B2RK1 w - -",
    "1k1r3q/1ppn3p/p4b2/4p3/8/P2N2P1/1PP1R1BP/2K1Q3 w - -"
};

static const int RAY_DR[8] = {1, 0, 1, 1, -1, 0, -1, -1};
static const int RAY_DF[8] = {0, 1, 1, -1, 0, -1, 1, -1};
static const int KN_DR[8] = {-2, -2, -1, -1, 1, 1, 2, 2};
static const int KN_DF[8] = {-1, 1, -2, 2, -2, 2, -1, 1};
static const int KG_DR[8] = {-1, -1, -1, 0, 0, 1, 1, 1};
static const int KG_DF[8] = {-1, 0, 1, -1, 1, -1, 0, 1};

typedef struct {
    uint64_t tbl[12 * 64]; /* 0..7 rays, 8 knight, 9 king, 10 wpawn, 11 bpawn */
    uint64_t zob[794];     /* 0..767 piece*64+sq, 768..783 castle, 784..792 ep, 793 stm */
} Tables;

typedef struct {
    int cap;
    int castle;
    int ep;
    uint64_t hash;
} Undo;

typedef struct {
    uint64_t bb[12];
    uint64_t occ[2];
    int board[64];
    int stm;
    int castle;
    int ep;
    uint64_t hash;

    int mv_buf[MAX_PLY * MAX_MOVES];
    int sc_buf[MAX_PLY * MAX_MOVES];
    int killer0[MAX_PLY];
    int killer1[MAX_PLY];

    uint64_t tt_key[TT_SIZE];
    int tt_depth[TT_SIZE];
    int tt_flag[TT_SIZE];
    int tt_score[TT_SIZE];
    int tt_move[TT_SIZE];

    int64_t nodes;
    int64_t qnodes;
    int64_t tt_hits;
    int64_t cutoffs;
} Engine;

static inline int enc_mv(int fr, int to, int pr, int fl) {
    return fr | (to << 6) | (pr << 12) | (fl << 15);
}

static inline int mv_from(int m) { return m & 63; }
static inline int mv_to(int m) { return (m >> 6) & 63; }
static inline int mv_promo(int m) { return (m >> 12) & 7; }
static inline int mv_flags(int m) { return (m >> 15) & 7; }

static inline int lsb_sq(uint64_t b) {
    return __builtin_ctzll(b);
}

static inline int msb_sq(uint64_t b) {
    return 63 - __builtin_clzll(b);
}

static inline int popcnt64(uint64_t b) {
    return __builtin_popcountll(b);
}

static uint32_t xorshift32(uint32_t *st) {
    uint32_t x = *st;
    x ^= x << 13;
    x ^= x >> 17;
    x ^= x << 5;
    *st = x;
    return x;
}

static void init_tables(Tables *t) {
    for (int i = 0; i < 12 * 64; i++) {
        t->tbl[i] = 0ULL;
    }
    for (int sq = 0; sq < 64; sq++) {
        int r = sq >> 3;
        int f = sq & 7;
        for (int d = 0; d < 8; d++) {
            uint64_t ray = 0ULL;
            int nr = r + RAY_DR[d];
            int nf = f + RAY_DF[d];
            while (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
                ray |= 1ULL << (nr * 8 + nf);
                nr += RAY_DR[d];
                nf += RAY_DF[d];
            }
            t->tbl[d * 64 + sq] = ray;
        }
        uint64_t kn = 0ULL;
        for (int i = 0; i < 8; i++) {
            int nr = r + KN_DR[i];
            int nf = f + KN_DF[i];
            if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
                kn |= 1ULL << (nr * 8 + nf);
            }
        }
        t->tbl[8 * 64 + sq] = kn;

        uint64_t kg = 0ULL;
        for (int i = 0; i < 8; i++) {
            int nr = r + KG_DR[i];
            int nf = f + KG_DF[i];
            if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
                kg |= 1ULL << (nr * 8 + nf);
            }
        }
        t->tbl[9 * 64 + sq] = kg;

        uint64_t wp = 0ULL;
        if (r < 7 && f > 0) wp |= 1ULL << ((r + 1) * 8 + (f - 1));
        if (r < 7 && f < 7) wp |= 1ULL << ((r + 1) * 8 + (f + 1));
        t->tbl[10 * 64 + sq] = wp;

        uint64_t bp = 0ULL;
        if (r > 0 && f > 0) bp |= 1ULL << ((r - 1) * 8 + (f - 1));
        if (r > 0 && f < 7) bp |= 1ULL << ((r - 1) * 8 + (f + 1));
        t->tbl[11 * 64 + sq] = bp;
    }

    uint32_t rng = 0x9E3779B9u;
    for (int i = 0; i < 794; i++) {
        uint32_t lo = xorshift32(&rng);
        uint32_t hi = xorshift32(&rng);
        t->zob[i] = ((uint64_t)hi << 32) | (uint64_t)lo;
    }
}

static inline uint64_t pos_ray_atk(const Tables *t, int d, int sq, uint64_t all_occ) {
    uint64_t ray = t->tbl[d * 64 + sq];
    uint64_t blk = ray & all_occ;
    if (blk) {
        int bsq = lsb_sq(blk);
        ray ^= t->tbl[d * 64 + bsq];
    }
    return ray;
}

static inline uint64_t neg_ray_atk(const Tables *t, int d, int sq, uint64_t all_occ) {
    uint64_t ray = t->tbl[d * 64 + sq];
    uint64_t blk = ray & all_occ;
    if (blk) {
        int bsq = msb_sq(blk);
        ray ^= t->tbl[d * 64 + bsq];
    }
    return ray;
}

static inline uint64_t rook_atk(const Tables *t, int sq, uint64_t all_occ) {
    return pos_ray_atk(t, 0, sq, all_occ) | pos_ray_atk(t, 1, sq, all_occ) |
           neg_ray_atk(t, 4, sq, all_occ) | neg_ray_atk(t, 5, sq, all_occ);
}

static inline uint64_t bishop_atk(const Tables *t, int sq, uint64_t all_occ) {
    return pos_ray_atk(t, 2, sq, all_occ) | pos_ray_atk(t, 3, sq, all_occ) |
           neg_ray_atk(t, 6, sq, all_occ) | neg_ray_atk(t, 7, sq, all_occ);
}

static int is_sq_attacked(const Engine *e, const Tables *t, int sq, int by) {
    int base = by * 6;
    int pslot = (by == WHITE) ? 11 : 10;
    if (t->tbl[pslot * 64 + sq] & e->bb[base + PT_P]) return 1;
    if (t->tbl[8 * 64 + sq] & e->bb[base + PT_N]) return 1;
    if (t->tbl[9 * 64 + sq] & e->bb[base + PT_K]) return 1;
    uint64_t all_occ = e->occ[0] | e->occ[1];
    uint64_t diag = e->bb[base + PT_B] | e->bb[base + PT_Q];
    if (diag && (bishop_atk(t, sq, all_occ) & diag)) return 1;
    uint64_t orth = e->bb[base + PT_R] | e->bb[base + PT_Q];
    if (orth && (rook_atk(t, sq, all_occ) & orth)) return 1;
    return 0;
}

static int in_check(const Engine *e, const Tables *t, int color) {
    uint64_t kbb = e->bb[color * 6 + PT_K];
    if (!kbb) return 1;
    return is_sq_attacked(e, t, lsb_sq(kbb), 1 - color);
}

static int char_to_piece(char c) {
    switch (c) {
        case 'P': return 0;
        case 'N': return 1;
        case 'B': return 2;
        case 'R': return 3;
        case 'Q': return 4;
        case 'K': return 5;
        case 'p': return 6;
        case 'n': return 7;
        case 'b': return 8;
        case 'r': return 9;
        case 'q': return 10;
        case 'k': return 11;
        default: return NO_PIECE;
    }
}

static uint64_t compute_hash(const Engine *e, const Tables *t) {
    uint64_t h = 0ULL;
    for (int sq = 0; sq < 64; sq++) {
        int p = e->board[sq];
        if (p != NO_PIECE) {
            h ^= t->zob[p * 64 + sq];
        }
    }
    h ^= t->zob[768 + e->castle];
    h ^= t->zob[784 + ((e->ep >= 0) ? (e->ep & 7) : 8)];
    if (e->stm == BLACK) h ^= t->zob[793];
    return h;
}

static void load_fen(Engine *e, const Tables *t, const char *fen) {
    for (int i = 0; i < 12; i++) e->bb[i] = 0ULL;
    e->occ[0] = 0ULL;
    e->occ[1] = 0ULL;
    for (int i = 0; i < 64; i++) e->board[i] = NO_PIECE;

    int r = 7;
    int f = 0;
    const char *s = fen;
    while (*s && *s != ' ') {
        if (*s == '/') {
            r--;
            f = 0;
        } else if (*s >= '1' && *s <= '8') {
            f += (*s - '0');
        } else {
            int p = char_to_piece(*s);
            if (p != NO_PIECE && r >= 0 && r < 8 && f >= 0 && f < 8) {
                int sq = r * 8 + f;
                uint64_t bit = 1ULL << sq;
                e->board[sq] = p;
                e->bb[p] |= bit;
                e->occ[p >= 6 ? BLACK : WHITE] |= bit;
            }
            f++;
        }
        s++;
    }
    if (*s == ' ') s++;
    e->stm = (*s == 'b') ? BLACK : WHITE;
    while (*s && *s != ' ') s++;
    if (*s == ' ') s++;
    e->castle = 0;
    while (*s && *s != ' ') {
        if (*s == 'K') e->castle |= 1;
        else if (*s == 'Q') e->castle |= 2;
        else if (*s == 'k') e->castle |= 4;
        else if (*s == 'q') e->castle |= 8;
        s++;
    }
    if (*s == ' ') s++;
    e->ep = -1;
    if (*s >= 'a' && *s <= 'h' && s[1] >= '1' && s[1] <= '8') {
        e->ep = (s[1] - '1') * 8 + (*s - 'a');
    }
    e->hash = compute_hash(e, t);
}

static void reset_search_tables(Engine *e) {
    for (int i = 0; i < TT_SIZE; i++) {
        e->tt_key[i] = 0ULL;
        e->tt_depth[i] = 0;
        e->tt_flag[i] = TT_NONE;
        e->tt_score[i] = 0;
        e->tt_move[i] = 0;
    }
    for (int i = 0; i < MAX_PLY; i++) {
        e->killer0[i] = 0;
        e->killer1[i] = 0;
    }
}

static inline int pst_val(int piece, int sq) {
    int pt = (piece >= 6) ? (piece - 6) : piece;
    int idx = (piece >= 6) ? (sq ^ 56) : sq;
    return PST[pt][idx];
}

static int evaluate(const Engine *e) {
    int wscore = 0;
    int bscore = 0;
    for (int pt = 0; pt < 6; pt++) {
        uint64_t wb = e->bb[pt];
        while (wb) {
            int sq = lsb_sq(wb);
            wb &= wb - 1ULL;
            wscore += PVAL[pt] + PST[pt][sq];
        }
        uint64_t bb = e->bb[6 + pt];
        while (bb) {
            int sq = lsb_sq(bb);
            bb &= bb - 1ULL;
            bscore += PVAL[pt] + PST[pt][sq ^ 56];
        }
    }
    if (popcnt64(e->bb[PT_B]) >= 2) wscore += 30;
    if (popcnt64(e->bb[6 + PT_B]) >= 2) bscore += 30;
    int diff = wscore - bscore;
    return (e->stm == WHITE) ? (diff + 10) : (-diff + 10);
}

static Undo make_move(Engine *e, const Tables *t, int mv) {
    Undo u;
    u.castle = e->castle;
    u.ep = e->ep;
    u.hash = e->hash;

    int fr = mv_from(mv);
    int to = mv_to(mv);
    int pr = mv_promo(mv);
    int fl = mv_flags(mv);
    int us = e->stm;
    int them = 1 - us;
    int p = e->board[fr];
    uint64_t fbit = 1ULL << fr;
    uint64_t tbit = 1ULL << to;
    uint64_t h = e->hash;

    h ^= t->zob[768 + e->castle];
    h ^= t->zob[784 + ((e->ep >= 0) ? (e->ep & 7) : 8)];
    e->ep = -1;

    if (fl == FL_EP) {
        int csq = (us == WHITE) ? (to - 8) : (to + 8);
        int cp = them * 6 + PT_P;
        uint64_t cbit = 1ULL << csq;
        u.cap = cp;
        e->board[csq] = NO_PIECE;
        e->bb[cp] ^= cbit;
        e->occ[them] ^= cbit;
        h ^= t->zob[cp * 64 + csq];
    } else if (fl == FL_CAP) {
        int cp = e->board[to];
        u.cap = cp;
        if (cp != NO_PIECE) {
            e->bb[cp] ^= tbit;
            e->occ[them] ^= tbit;
            h ^= t->zob[cp * 64 + to];
        }
    } else {
        u.cap = NO_PIECE;
    }

    int placed = (pr > 0) ? (us * 6 + pr) : p;
    e->board[fr] = NO_PIECE;
    e->board[to] = placed;
    e->bb[p] ^= fbit;
    e->bb[placed] ^= tbit;
    e->occ[us] ^= (fbit | tbit);
    h ^= t->zob[p * 64 + fr];
    h ^= t->zob[placed * 64 + to];

    if (fl == FL_DBL) {
        e->ep = (us == WHITE) ? (fr + 8) : (fr - 8);
    } else if (fl == FL_KC) {
        int rfr = (us == WHITE) ? 7 : 63;
        int rto = (us == WHITE) ? 5 : 61;
        int rp = us * 6 + PT_R;
        uint64_t rmask = (1ULL << rfr) | (1ULL << rto);
        e->board[rfr] = NO_PIECE;
        e->board[rto] = rp;
        e->bb[rp] ^= rmask;
        e->occ[us] ^= rmask;
        h ^= t->zob[rp * 64 + rfr];
        h ^= t->zob[rp * 64 + rto];
    } else if (fl == FL_QC) {
        int rfr = (us == WHITE) ? 0 : 56;
        int rto = (us == WHITE) ? 3 : 59;
        int rp = us * 6 + PT_R;
        uint64_t rmask = (1ULL << rfr) | (1ULL << rto);
        e->board[rfr] = NO_PIECE;
        e->board[rto] = rp;
        e->bb[rp] ^= rmask;
        e->occ[us] ^= rmask;
        h ^= t->zob[rp * 64 + rfr];
        h ^= t->zob[rp * 64 + rto];
    }

    e->castle &= CASTLE_MASK[fr] & CASTLE_MASK[to];
    e->stm = them;
    h ^= t->zob[768 + e->castle];
    h ^= t->zob[784 + ((e->ep >= 0) ? (e->ep & 7) : 8)];
    h ^= t->zob[793];
    e->hash = h;
    return u;
}

static void unmake_move(Engine *e, int mv, Undo u) {
    int fr = mv_from(mv);
    int to = mv_to(mv);
    int pr = mv_promo(mv);
    int fl = mv_flags(mv);
    int them = e->stm;
    int us = 1 - them;
    int placed = e->board[to];
    int orig = (pr > 0) ? (us * 6 + PT_P) : placed;
    uint64_t fbit = 1ULL << fr;
    uint64_t tbit = 1ULL << to;

    e->stm = us;
    e->castle = u.castle;
    e->ep = u.ep;
    e->hash = u.hash;

    if (fl == FL_KC) {
        int rfr = (us == WHITE) ? 7 : 63;
        int rto = (us == WHITE) ? 5 : 61;
        int rp = us * 6 + PT_R;
        uint64_t rmask = (1ULL << rfr) | (1ULL << rto);
        e->board[rto] = NO_PIECE;
        e->board[rfr] = rp;
        e->bb[rp] ^= rmask;
        e->occ[us] ^= rmask;
    } else if (fl == FL_QC) {
        int rfr = (us == WHITE) ? 0 : 56;
        int rto = (us == WHITE) ? 3 : 59;
        int rp = us * 6 + PT_R;
        uint64_t rmask = (1ULL << rfr) | (1ULL << rto);
        e->board[rto] = NO_PIECE;
        e->board[rfr] = rp;
        e->bb[rp] ^= rmask;
        e->occ[us] ^= rmask;
    }

    e->board[to] = NO_PIECE;
    e->board[fr] = orig;
    e->bb[placed] ^= tbit;
    e->bb[orig] ^= fbit;
    e->occ[us] ^= (fbit | tbit);

    if (fl == FL_EP) {
        int csq = (us == WHITE) ? (to - 8) : (to + 8);
        int cp = them * 6 + PT_P;
        uint64_t cbit = 1ULL << csq;
        e->board[csq] = cp;
        e->bb[cp] ^= cbit;
        e->occ[them] ^= cbit;
    } else if (u.cap != NO_PIECE) {
        e->board[to] = u.cap;
        e->bb[u.cap] ^= tbit;
        e->occ[them] ^= tbit;
    }
}

static inline int score_move(const Engine *e, int mv, int tt_mv, int k0, int k1) {
    if (mv == tt_mv) return 1000000;
    int fl = mv_flags(mv);
    int pr = mv_promo(mv);
    int fr = mv_from(mv);
    int to = mv_to(mv);
    int p = e->board[fr];
    int apt = (p >= 6) ? (p - 6) : p;
    if (fl == FL_CAP || fl == FL_EP || pr > 0) {
        int sc = 100000;
        if (fl == FL_EP) {
            sc += PVAL[PT_P] * 16 - PVAL[PT_P];
        } else if (fl == FL_CAP) {
            int vic = e->board[to];
            int vpt = (vic >= 6) ? (vic - 6) : vic;
            sc += PVAL[vpt] * 16 - PVAL[apt];
        }
        if (pr > 0) {
            sc += PVAL[pr] * 16;
        }
        return sc;
    }
    if (mv == k0) return 90000;
    if (mv == k1) return 80000;
    return pst_val(p, to) - pst_val(p, fr);
}

static inline void add_mv(Engine *e, int base, int *cnt, int mv, int tt_mv, int k0, int k1) {
    if (*cnt < MAX_MOVES) {
        int idx = base + *cnt;
        e->mv_buf[idx] = mv;
        e->sc_buf[idx] = score_move(e, mv, tt_mv, k0, k1);
        (*cnt)++;
    }
}

static void add_pawn_mvs(Engine *e, int base, int *cnt, int fr, int to, int fl, int promo_rank,
                         int tt_mv, int k0, int k1) {
    if ((to >> 3) == promo_rank) {
        add_mv(e, base, cnt, enc_mv(fr, to, PT_Q, fl), tt_mv, k0, k1);
        add_mv(e, base, cnt, enc_mv(fr, to, PT_R, fl), tt_mv, k0, k1);
        add_mv(e, base, cnt, enc_mv(fr, to, PT_B, fl), tt_mv, k0, k1);
        add_mv(e, base, cnt, enc_mv(fr, to, PT_N, fl), tt_mv, k0, k1);
    } else {
        add_mv(e, base, cnt, enc_mv(fr, to, 0, fl), tt_mv, k0, k1);
    }
}

static int gen_moves(Engine *e, const Tables *t, int ply, int caps_only, int tt_mv) {
    int base = ply * MAX_MOVES;
    int cnt = 0;
    int us = e->stm;
    int them = 1 - us;
    int k0 = caps_only ? 0 : e->killer0[ply];
    int k1 = caps_only ? 0 : e->killer1[ply];
    uint64_t own_occ = e->occ[us];
    uint64_t opp_occ = e->occ[them];
    uint64_t all_occ = own_occ | opp_occ;
    int pbase = us * 6;
    int promo_rank = (us == WHITE) ? 7 : 0;
    int start_rank = (us == WHITE) ? 1 : 6;
    int pstep = (us == WHITE) ? 8 : -8;
    int pslot = (us == WHITE) ? 10 : 11;

    /* Pawns */
    uint64_t pawns = e->bb[pbase + PT_P];
    while (pawns) {
        int sq = lsb_sq(pawns);
        pawns &= pawns - 1ULL;
        int to1 = sq + pstep;
        if (to1 >= 0 && to1 < 64 && e->board[to1] == NO_PIECE) {
            if ((to1 >> 3) == promo_rank) {
                add_pawn_mvs(e, base, &cnt, sq, to1, FL_QUIET, promo_rank, tt_mv, k0, k1);
            } else if (!caps_only) {
                add_mv(e, base, &cnt, enc_mv(sq, to1, 0, FL_QUIET), tt_mv, k0, k1);
                if ((sq >> 3) == start_rank) {
                    int to2 = to1 + pstep;
                    if (e->board[to2] == NO_PIECE) {
                        add_mv(e, base, &cnt, enc_mv(sq, to2, 0, FL_DBL), tt_mv, k0, k1);
                    }
                }
            }
        }
        uint64_t cap_bb = t->tbl[pslot * 64 + sq] & opp_occ;
        while (cap_bb) {
            int tsq = lsb_sq(cap_bb);
            cap_bb &= cap_bb - 1ULL;
            add_pawn_mvs(e, base, &cnt, sq, tsq, FL_CAP, promo_rank, tt_mv, k0, k1);
        }
        if (e->ep >= 0 && (t->tbl[pslot * 64 + sq] & (1ULL << e->ep))) {
            add_mv(e, base, &cnt, enc_mv(sq, e->ep, 0, FL_EP), tt_mv, k0, k1);
        }
    }

    /* Knights */
    uint64_t knights = e->bb[pbase + PT_N];
    while (knights) {
        int sq = lsb_sq(knights);
        knights &= knights - 1ULL;
        uint64_t atk = t->tbl[8 * 64 + sq] & ~own_occ;
        if (caps_only) atk &= opp_occ;
        while (atk) {
            int tsq = lsb_sq(atk);
            atk &= atk - 1ULL;
            int fl = (opp_occ & (1ULL << tsq)) ? FL_CAP : FL_QUIET;
            add_mv(e, base, &cnt, enc_mv(sq, tsq, 0, fl), tt_mv, k0, k1);
        }
    }

    /* Bishops */
    uint64_t bishops = e->bb[pbase + PT_B];
    while (bishops) {
        int sq = lsb_sq(bishops);
        bishops &= bishops - 1ULL;
        uint64_t atk = bishop_atk(t, sq, all_occ) & ~own_occ;
        if (caps_only) atk &= opp_occ;
        while (atk) {
            int tsq = lsb_sq(atk);
            atk &= atk - 1ULL;
            int fl = (opp_occ & (1ULL << tsq)) ? FL_CAP : FL_QUIET;
            add_mv(e, base, &cnt, enc_mv(sq, tsq, 0, fl), tt_mv, k0, k1);
        }
    }

    /* Rooks */
    uint64_t rooks = e->bb[pbase + PT_R];
    while (rooks) {
        int sq = lsb_sq(rooks);
        rooks &= rooks - 1ULL;
        uint64_t atk = rook_atk(t, sq, all_occ) & ~own_occ;
        if (caps_only) atk &= opp_occ;
        while (atk) {
            int tsq = lsb_sq(atk);
            atk &= atk - 1ULL;
            int fl = (opp_occ & (1ULL << tsq)) ? FL_CAP : FL_QUIET;
            add_mv(e, base, &cnt, enc_mv(sq, tsq, 0, fl), tt_mv, k0, k1);
        }
    }

    /* Queens */
    uint64_t queens = e->bb[pbase + PT_Q];
    while (queens) {
        int sq = lsb_sq(queens);
        queens &= queens - 1ULL;
        uint64_t atk = (bishop_atk(t, sq, all_occ) | rook_atk(t, sq, all_occ)) & ~own_occ;
        if (caps_only) atk &= opp_occ;
        while (atk) {
            int tsq = lsb_sq(atk);
            atk &= atk - 1ULL;
            int fl = (opp_occ & (1ULL << tsq)) ? FL_CAP : FL_QUIET;
            add_mv(e, base, &cnt, enc_mv(sq, tsq, 0, fl), tt_mv, k0, k1);
        }
    }

    /* King */
    uint64_t king = e->bb[pbase + PT_K];
    if (king) {
        int sq = lsb_sq(king);
        uint64_t atk = t->tbl[9 * 64 + sq] & ~own_occ;
        if (caps_only) atk &= opp_occ;
        while (atk) {
            int tsq = lsb_sq(atk);
            atk &= atk - 1ULL;
            int fl = (opp_occ & (1ULL << tsq)) ? FL_CAP : FL_QUIET;
            add_mv(e, base, &cnt, enc_mv(sq, tsq, 0, fl), tt_mv, k0, k1);
        }
        if (!caps_only) {
            if (us == WHITE) {
                if ((e->castle & 1) && e->board[5] == NO_PIECE && e->board[6] == NO_PIECE &&
                    !is_sq_attacked(e, t, 4, BLACK) && !is_sq_attacked(e, t, 5, BLACK) &&
                    !is_sq_attacked(e, t, 6, BLACK)) {
                    add_mv(e, base, &cnt, enc_mv(4, 6, 0, FL_KC), tt_mv, k0, k1);
                }
                if ((e->castle & 2) && e->board[1] == NO_PIECE && e->board[2] == NO_PIECE &&
                    e->board[3] == NO_PIECE && !is_sq_attacked(e, t, 4, BLACK) &&
                    !is_sq_attacked(e, t, 3, BLACK) && !is_sq_attacked(e, t, 2, BLACK)) {
                    add_mv(e, base, &cnt, enc_mv(4, 2, 0, FL_QC), tt_mv, k0, k1);
                }
            } else {
                if ((e->castle & 4) && e->board[61] == NO_PIECE && e->board[62] == NO_PIECE &&
                    !is_sq_attacked(e, t, 60, WHITE) && !is_sq_attacked(e, t, 61, WHITE) &&
                    !is_sq_attacked(e, t, 62, WHITE)) {
                    add_mv(e, base, &cnt, enc_mv(60, 62, 0, FL_KC), tt_mv, k0, k1);
                }
                if ((e->castle & 8) && e->board[57] == NO_PIECE && e->board[58] == NO_PIECE &&
                    e->board[59] == NO_PIECE && !is_sq_attacked(e, t, 60, WHITE) &&
                    !is_sq_attacked(e, t, 59, WHITE) && !is_sq_attacked(e, t, 58, WHITE)) {
                    add_mv(e, base, &cnt, enc_mv(60, 58, 0, FL_QC), tt_mv, k0, k1);
                }
            }
        }
    }
    return cnt;
}

static inline int pick_next_move(Engine *e, int base, int i, int cnt) {
    int best = i;
    int bsc = e->sc_buf[base + i];
    for (int j = i + 1; j < cnt; j++) {
        int s = e->sc_buf[base + j];
        if (s > bsc) {
            bsc = s;
            best = j;
        }
    }
    if (best != i) {
        int tm = e->mv_buf[base + i];
        int ts = e->sc_buf[base + i];
        e->mv_buf[base + i] = e->mv_buf[base + best];
        e->sc_buf[base + i] = e->sc_buf[base + best];
        e->mv_buf[base + best] = tm;
        e->sc_buf[base + best] = ts;
    }
    return e->mv_buf[base + i];
}

static int quiesce(Engine *e, const Tables *t, int alpha, int beta, int ply) {
    e->qnodes++;
    int stand_pat = evaluate(e);
    if (ply >= MAX_PLY - 1) return stand_pat;
    if (stand_pat >= beta) {
        e->cutoffs++;
        return beta;
    }
    if (stand_pat > alpha) {
        alpha = stand_pat;
    }

    int base = ply * MAX_MOVES;
    int cnt = gen_moves(e, t, ply, 1, 0);
    int us = e->stm;
    for (int i = 0; i < cnt; i++) {
        int mv = pick_next_move(e, base, i, cnt);
        Undo u = make_move(e, t, mv);
        if (in_check(e, t, us)) {
            unmake_move(e, mv, u);
            continue;
        }
        int sc = -quiesce(e, t, -beta, -alpha, ply + 1);
        unmake_move(e, mv, u);
        if (sc >= beta) {
            e->cutoffs++;
            return beta;
        }
        if (sc > alpha) {
            alpha = sc;
        }
    }
    return alpha;
}

static int alphabeta(Engine *e, const Tables *t, int depth, int alpha, int beta, int ply,
                     int *out_best_mv) {
    if (depth <= 0) {
        return quiesce(e, t, alpha, beta, ply);
    }
    e->nodes++;
    if (ply >= MAX_PLY - 1) {
        return evaluate(e);
    }

    int orig_alpha = alpha;
    int tt_mv = 0;
    int tidx = (int)(e->hash & (uint64_t)TT_MASK);
    if (e->tt_flag[tidx] != TT_NONE && e->tt_key[tidx] == e->hash) {
        tt_mv = e->tt_move[tidx];
        if (e->tt_depth[tidx] >= depth && ply > 0) {
            e->tt_hits++;
            int tsc = e->tt_score[tidx];
            if (tsc > MATE_BOUND) tsc -= ply;
            else if (tsc < -MATE_BOUND) tsc += ply;
            int fl = e->tt_flag[tidx];
            if (fl == TT_EXACT) return tsc;
            if (fl == TT_LOWER && tsc >= beta) {
                e->cutoffs++;
                return tsc;
            }
            if (fl == TT_UPPER && tsc <= alpha) {
                e->cutoffs++;
                return tsc;
            }
        }
    }

    int base = ply * MAX_MOVES;
    int cnt = gen_moves(e, t, ply, 0, tt_mv);
    int us = e->stm;
    int best_sc = -INF_SCORE;
    int best_mv = 0;
    int legal = 0;

    for (int i = 0; i < cnt; i++) {
        int mv = pick_next_move(e, base, i, cnt);
        Undo u = make_move(e, t, mv);
        if (in_check(e, t, us)) {
            unmake_move(e, mv, u);
            continue;
        }
        legal++;
        int sc = -alphabeta(e, t, depth - 1, -beta, -alpha, ply + 1, NULL);
        unmake_move(e, mv, u);

        if (sc > best_sc) {
            best_sc = sc;
            best_mv = mv;
            if (sc > alpha) {
                alpha = sc;
                if (alpha >= beta) {
                    e->cutoffs++;
                    if (mv_flags(mv) == FL_QUIET && mv_promo(mv) == 0) {
                        if (e->killer0[ply] != mv) {
                            e->killer1[ply] = e->killer0[ply];
                            e->killer0[ply] = mv;
                        }
                    }
                    break;
                }
            }
        }
    }

    if (legal == 0) {
        if (in_check(e, t, us)) return -MATE_SCORE + ply;
        return 0;
    }

    if (out_best_mv != NULL) {
        *out_best_mv = best_mv;
    }

    if (e->tt_flag[tidx] == TT_NONE || depth >= e->tt_depth[tidx]) {
        int store_sc = best_sc;
        if (store_sc > MATE_BOUND) store_sc += ply;
        else if (store_sc < -MATE_BOUND) store_sc -= ply;
        e->tt_key[tidx] = e->hash;
        e->tt_depth[tidx] = depth;
        e->tt_score[tidx] = store_sc;
        e->tt_move[tidx] = best_mv;
        if (best_sc <= orig_alpha) e->tt_flag[tidx] = TT_UPPER;
        else if (best_sc >= beta) e->tt_flag[tidx] = TT_LOWER;
        else e->tt_flag[tidx] = TT_EXACT;
    }

    return best_sc;
}

static void move_to_uci(int mv, char out[6]) {
    if (mv == 0) {
        out[0] = '0'; out[1] = '0'; out[2] = '0'; out[3] = '0'; out[4] = '\0';
        return;
    }
    int fr = mv_from(mv);
    int to = mv_to(mv);
    int pr = mv_promo(mv);
    out[0] = (char)('a' + (fr & 7));
    out[1] = (char)('1' + (fr >> 3));
    out[2] = (char)('a' + (to & 7));
    out[3] = (char)('1' + (to >> 3));
    if (pr == PT_N) { out[4] = 'n'; out[5] = '\0'; }
    else if (pr == PT_B) { out[4] = 'b'; out[5] = '\0'; }
    else if (pr == PT_R) { out[4] = 'r'; out[5] = '\0'; }
    else if (pr == PT_Q) { out[4] = 'q'; out[5] = '\0'; }
    else { out[4] = '\0'; }
}

static uint64_t fnv64_u32(uint64_t h, uint32_t v) {
    for (int k = 0; k < 4; k++) {
        h ^= (uint64_t)((v >> (k * 8)) & 0xFFu);
        h *= FNV64_PRIME;
    }
    return h;
}

static int parse_pos_int(const char *s, int def) {
    if (!s || !*s) return def;
    int v = 0;
    for (const char *p = s; *p; p++) {
        if (*p < '0' || *p > '9') return def;
        v = v * 10 + (*p - '0');
        if (v > 1000000) return 1000000;
    }
    return (v > 0) ? v : def;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;

    Tables *tbl = (Tables *)malloc(sizeof(Tables));
    Engine *eng = (Engine *)malloc(sizeof(Engine));
    if (!tbl || !eng) {
        free(tbl);
        free(eng);
        return 1;
    }
    init_tables(tbl);

    int64_t tot_nodes = 0;
    int64_t tot_qnodes = 0;
    int64_t tot_tt_hits = 0;
    int64_t tot_cutoffs = 0;
    uint64_t chk = FNV64_OFF;

    int pos_mv[NUM_POS] = {0, 0, 0, 0};
    int pos_sc[NUM_POS] = {0, 0, 0, 0};
    int64_t pos_nd[NUM_POS] = {0, 0, 0, 0};
    int64_t pos_qnd[NUM_POS] = {0, 0, 0, 0};
    int64_t pos_tt[NUM_POS] = {0, 0, 0, 0};

    for (int r = 0; r < scale; r++) {
        for (int p = 0; p < NUM_POS; p++) {
            reset_search_tables(eng);
            load_fen(eng, tbl, POS_FENS[p]);
            eng->nodes = 0;
            eng->qnodes = 0;
            eng->tt_hits = 0;
            eng->cutoffs = 0;

            int best_mv = 0;
            int best_sc = 0;
            for (int d = 1; d <= TARGET_DEPTH; d++) {
                int iter_mv = 0;
                best_sc = alphabeta(eng, tbl, d, -INF_SCORE, INF_SCORE, 0, &iter_mv);
                if (iter_mv != 0) best_mv = iter_mv;
                chk = fnv64_u32(chk, (uint32_t)(r * 64 + p * 8 + d));
                chk = fnv64_u32(chk, (uint32_t)best_mv);
                chk = fnv64_u32(chk, (uint32_t)(best_sc + 65536));
                chk = fnv64_u32(chk, (uint32_t)(eng->nodes & 0xFFFFFFFFLL));
                chk = fnv64_u32(chk, (uint32_t)(eng->qnodes & 0xFFFFFFFFLL));
            }

            tot_nodes += eng->nodes;
            tot_qnodes += eng->qnodes;
            tot_tt_hits += eng->tt_hits;
            tot_cutoffs += eng->cutoffs;
            if (r == 0) {
                pos_mv[p] = best_mv;
                pos_sc[p] = best_sc;
                pos_nd[p] = eng->nodes;
                pos_qnd[p] = eng->qnodes;
                pos_tt[p] = eng->tt_hits;
            }
        }
    }

    for (int p = 0; p < NUM_POS; p++) {
        char uci[6];
        move_to_uci(pos_mv[p], uci);
        printf("pos=%d depth=%d best_move=%s score=%d nodes=%" PRId64
               " qnodes=%" PRId64 " tt_hits=%" PRId64 "\n",
               p, TARGET_DEPTH, uci, pos_sc[p], pos_nd[p], pos_qnd[p], pos_tt[p]);
    }
    printf("bitboard_ab_quiesce scale=%d positions=%d depth=%d total_nodes=%" PRId64
           " total_qnodes=%" PRId64 " total_tt_hits=%" PRId64
           " total_cutoffs=%" PRId64 " fnv64=%016" PRIx64 "\n",
           scale, scale * NUM_POS, TARGET_DEPTH, tot_nodes, tot_qnodes,
           tot_tt_hits, tot_cutoffs, chk);

    free(eng);
    free(tbl);
    return 0;
}
