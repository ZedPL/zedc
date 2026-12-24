#define _POSIX_C_SOURCE 200809L
/*
 * ZedPL C-vs-Zed Benchmark Suite (Track 2) — Chess Engine (C99 Reference)
 *
 * Implements:
 *   1. Complete legal move generator (mailbox + attack tables, pins, checks,
 *      castling, en passant, promotions, copy-make).
 *   2. Exact Perft verification on Startpos (depths 1..4) and Kiwipete (depths 1..3).
 *   3. Iterative-deepening Negamax Alpha-Beta search with MVV-LVA move ordering,
 *      quiescence search, piece-square evaluation, and 56-bit Zobrist TT.
 *   4. Deterministic MCTS / UCB1 game-tree search benchmark mode.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* --- Constants --- */
enum {
    EMPTY = 0,
    WP = 1, WN = 2, WB = 3, WR = 4, WQ = 5, WK = 6,
    BP = 7, BN = 8, BB = 9, BR = 10, BQ = 11, BK = 12
};

enum { WHITE = 0, BLACK = 1 };

enum {
    CASTLE_WK = 1, CASTLE_WQ = 2, CASTLE_BK = 4, CASTLE_BQ = 8
};

enum {
    MV_QUIET = 0, MV_DBL_PAWN = 1, MV_KCASTLE = 2, MV_QCASTLE = 3,
    MV_CAPTURE = 4, MV_EP = 5,
    MV_PROMO_N = 8, MV_PROMO_B = 9, MV_PROMO_R = 10, MV_PROMO_Q = 11,
    MV_PCAP_N = 12, MV_PCAP_B = 13, MV_PCAP_R = 14, MV_PCAP_Q = 15
};

enum {
    TT_SIZE = 65536,
    TT_MASK = 65535,
    TT_NONE = 0,
    TT_EXACT = 1,
    TT_LOWER = 2,
    TT_UPPER = 3,
    INF_SCORE = 30000,
    MATE_SCORE = 29000,
    MAX_MOVES = 256
};

static const int64_t MASK56 = 72057594037927935LL;
static const int64_t MASK43 = 8796093022207LL;
static const int64_t MASK39 = 549755813887LL;

/* --- 56-bit deterministic XorShift PRNG (identical to pure-Zed int arithmetic) --- */
static int64_t rng_next(int64_t s) {
    int64_t x1 = (s ^ ((s & MASK43) << 13)) & MASK56;
    int64_t x2 = x1 ^ (x1 >> 7);
    int64_t x3 = (x2 ^ ((x2 & MASK39) << 17)) & MASK56;
    return x3;
}

static inline int pack_move(int from, int to, int flags) {
    return from | (to << 6) | (flags << 12);
}
static inline int mv_from(int mv) { return mv & 63; }
static inline int mv_to(int mv) { return (mv >> 6) & 63; }
static inline int mv_flags(int mv) { return (mv >> 12) & 15; }
static inline int piece_color(int p) { return p <= 6 ? WHITE : BLACK; }
static inline int piece_type(int p) { return p <= 6 ? p : p - 6; }

/* --- Zobrist tables --- */
typedef struct {
    int64_t piece_keys[13 * 64];
    int64_t castle_keys[16];
    int64_t ep_keys[9];
    int64_t side_key;
} Zobrist;

static void zobrist_init(Zobrist *z) {
    int64_t s = 123456789012345LL;
    for (int i = 0; i < 13 * 64; i++) {
        s = rng_next(s);
        z->piece_keys[i] = s;
    }
    for (int i = 0; i < 16; i++) {
        s = rng_next(s);
        z->castle_keys[i] = s;
    }
    for (int i = 0; i < 9; i++) {
        s = rng_next(s);
        z->ep_keys[i] = s;
    }
    s = rng_next(s);
    z->side_key = s;
}

/* --- Board position --- */
typedef struct {
    int sq[64];
    int side;
    int castle;
    int ep;
    int wk_sq;
    int bk_sq;
    int halfmove;
    int64_t hash;
} Pos;

static int64_t compute_hash(const Pos *p, const Zobrist *z) {
    int64_t h = 0;
    for (int s = 0; s < 64; s++) {
        int pc = p->sq[s];
        if (pc != EMPTY) {
            h ^= z->piece_keys[pc * 64 + s];
        }
    }
    h ^= z->castle_keys[p->castle & 15];
    int ep_idx = (p->ep >= 0) ? (p->ep & 7) + 1 : 0;
    h ^= z->ep_keys[ep_idx];
    if (p->side == BLACK) {
        h ^= z->side_key;
    }
    return h;
}

static int char_to_piece(char c) {
    switch (c) {
        case 'P': return WP; case 'N': return WN; case 'B': return WB;
        case 'R': return WR; case 'Q': return WQ; case 'K': return WK;
        case 'p': return BP; case 'n': return BN; case 'b': return BB;
        case 'r': return BR; case 'q': return BQ; case 'k': return BK;
        default: return EMPTY;
    }
}

static Pos parse_fen(const char *fen, const Zobrist *z) {
    Pos p;
    memset(&p, 0, sizeof(p));
    p.ep = -1;
    p.wk_sq = 4;
    p.bk_sq = 60;

    int r = 7, f = 0;
    const char *c = fen;
    while (*c && *c != ' ') {
        if (*c == '/') {
            r--;
            f = 0;
        } else if (*c >= '1' && *c <= '8') {
            f += (*c - '0');
        } else {
            int pc = char_to_piece(*c);
            int sq = r * 8 + f;
            p.sq[sq] = pc;
            if (pc == WK) p.wk_sq = sq;
            if (pc == BK) p.bk_sq = sq;
            f++;
        }
        c++;
    }
    if (*c == ' ') c++;
    p.side = (*c == 'b') ? BLACK : WHITE;
    while (*c && *c != ' ') c++;
    if (*c == ' ') c++;
    while (*c && *c != ' ') {
        if (*c == 'K') p.castle |= CASTLE_WK;
        else if (*c == 'Q') p.castle |= CASTLE_WQ;
        else if (*c == 'k') p.castle |= CASTLE_BK;
        else if (*c == 'q') p.castle |= CASTLE_BQ;
        c++;
    }
    if (*c == ' ') c++;
    if (*c >= 'a' && *c <= 'h' && c[1] >= '1' && c[1] <= '8') {
        p.ep = (c[1] - '1') * 8 + (c[0] - 'a');
    }
    p.hash = compute_hash(&p, z);
    return p;
}

/* --- Attack detection --- */
static const int KNIGHT_DR[8] = {-2, -2, -1, -1, 1, 1, 2, 2};
static const int KNIGHT_DF[8] = {-1, 1, -2, 2, -2, 2, -1, 1};
static const int KING_DR[8]   = {-1, -1, -1, 0, 0, 1, 1, 1};
static const int KING_DF[8]   = {-1, 0, 1, -1, 1, -1, 0, 1};
static const int BISH_DR[4]   = {-1, -1, 1, 1};
static const int BISH_DF[4]   = {-1, 1, -1, 1};
static const int ROOK_DR[4]   = {-1, 1, 0, 0};
static const int ROOK_DF[4]   = {0, 0, -1, 1};

static int is_sq_attacked(const Pos *p, int sq, int by_side) {
    int r = sq >> 3;
    int f = sq & 7;
    int pawn = (by_side == WHITE) ? WP : BP;
    int pr = (by_side == WHITE) ? (r - 1) : (r + 1);
    if (pr >= 0 && pr <= 7) {
        if (f > 0 && p->sq[pr * 8 + (f - 1)] == pawn) return 1;
        if (f < 7 && p->sq[pr * 8 + (f + 1)] == pawn) return 1;
    }

    int knight = (by_side == WHITE) ? WN : BN;
    for (int i = 0; i < 8; i++) {
        int nr = r + KNIGHT_DR[i], nf = f + KNIGHT_DF[i];
        if ((unsigned)nr < 8u && (unsigned)nf < 8u) {
            if (p->sq[nr * 8 + nf] == knight) return 1;
        }
    }

    int king = (by_side == WHITE) ? WK : BK;
    for (int i = 0; i < 8; i++) {
        int kr = r + KING_DR[i], kf = f + KING_DF[i];
        if ((unsigned)kr < 8u && (unsigned)kf < 8u) {
            if (p->sq[kr * 8 + kf] == king) return 1;
        }
    }

    int bishop = (by_side == WHITE) ? WB : BB;
    int queen  = (by_side == WHITE) ? WQ : BQ;
    for (int d = 0; d < 4; d++) {
        int cr = r + BISH_DR[d], cf = f + BISH_DF[d];
        while ((unsigned)cr < 8u && (unsigned)cf < 8u) {
            int pc = p->sq[cr * 8 + cf];
            if (pc != EMPTY) {
                if (pc == bishop || pc == queen) return 1;
                break;
            }
            cr += BISH_DR[d];
            cf += BISH_DF[d];
        }
    }

    int rook = (by_side == WHITE) ? WR : BR;
    for (int d = 0; d < 4; d++) {
        int cr = r + ROOK_DR[d], cf = f + ROOK_DF[d];
        while ((unsigned)cr < 8u && (unsigned)cf < 8u) {
            int pc = p->sq[cr * 8 + cf];
            if (pc != EMPTY) {
                if (pc == rook || pc == queen) return 1;
                break;
            }
            cr += ROOK_DR[d];
            cf += ROOK_DF[d];
        }
    }
    return 0;
}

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

static Pos make_move(const Pos *p, int mv, const Zobrist *z) {
    Pos np = *p;
    int from = mv_from(mv);
    int to = mv_to(mv);
    int fl = mv_flags(mv);
    int pc = np.sq[from];
    int cap = np.sq[to];
    int64_t h = np.hash;

    /* Remove old castle and ep from hash */
    h ^= z->castle_keys[np.castle & 15];
    h ^= z->ep_keys[(np.ep >= 0) ? (np.ep & 7) + 1 : 0];

    /* Move piece */
    h ^= z->piece_keys[pc * 64 + from];
    if (cap != EMPTY) {
        h ^= z->piece_keys[cap * 64 + to];
    }
    np.sq[from] = EMPTY;

    int placed = pc;
    if (fl & 8) {
        int pt = (fl & 3) + 2;
        placed = (np.side == WHITE) ? pt : (pt + 6);
    }
    np.sq[to] = placed;
    h ^= z->piece_keys[placed * 64 + to];

    if (fl == MV_EP) {
        int cap_sq = (np.side == WHITE) ? (to - 8) : (to + 8);
        int ep_pc = np.sq[cap_sq];
        np.sq[cap_sq] = EMPTY;
        h ^= z->piece_keys[ep_pc * 64 + cap_sq];
    } else if (fl == MV_KCASTLE) {
        int r_from = (np.side == WHITE) ? 7 : 63;
        int r_to = (np.side == WHITE) ? 5 : 61;
        int rk = np.sq[r_from];
        np.sq[r_from] = EMPTY;
        np.sq[r_to] = rk;
        h ^= z->piece_keys[rk * 64 + r_from];
        h ^= z->piece_keys[rk * 64 + r_to];
    } else if (fl == MV_QCASTLE) {
        int r_from = (np.side == WHITE) ? 0 : 56;
        int r_to = (np.side == WHITE) ? 3 : 59;
        int rk = np.sq[r_from];
        np.sq[r_from] = EMPTY;
        np.sq[r_to] = rk;
        h ^= z->piece_keys[rk * 64 + r_from];
        h ^= z->piece_keys[rk * 64 + r_to];
    }

    if (pc == WK) np.wk_sq = to;
    if (pc == BK) np.bk_sq = to;

    np.castle = np.castle & CASTLE_MASK[from] & CASTLE_MASK[to];
    if (fl == MV_DBL_PAWN) {
        np.ep = (np.side == WHITE) ? (from + 8) : (from - 8);
    } else {
        np.ep = -1;
    }
    np.halfmove = (piece_type(pc) == 1 || (fl & 4)) ? 0 : (np.halfmove + 1);
    np.side = 1 - np.side;

    h ^= z->castle_keys[np.castle & 15];
    h ^= z->ep_keys[(np.ep >= 0) ? (np.ep & 7) + 1 : 0];
    h ^= z->side_key;
    np.hash = h;
    return np;
}

static int is_legal_after(const Pos *p, int mv, const Zobrist *z) {
    int mover = p->side;
    Pos np = make_move(p, mv, z);
    int ksq = (mover == WHITE) ? np.wk_sq : np.bk_sq;
    return !is_sq_attacked(&np, ksq, 1 - mover);
}

static int gen_moves(const Pos *p, const Zobrist *z, int *out, int captures_only) {
    int n = 0;
    int side = p->side;
    int opp = 1 - side;

    for (int sq = 0; sq < 64; sq++) {
        int pc = p->sq[sq];
        if (pc == EMPTY || piece_color(pc) != side) continue;
        int pt = piece_type(pc);
        int r = sq >> 3, f = sq & 7;

        if (pt == 1) {
            int dir = (side == WHITE) ? 1 : -1;
            int start_r = (side == WHITE) ? 1 : 6;
            int promo_r = (side == WHITE) ? 6 : 1;
            int nr = r + dir;
            if (!captures_only && (unsigned)nr < 8u) {
                int to = nr * 8 + f;
                if (p->sq[to] == EMPTY) {
                    if (r == promo_r) {
                        int mvs[4] = {MV_PROMO_Q, MV_PROMO_R, MV_PROMO_B, MV_PROMO_N};
                        for (int k = 0; k < 4; k++) {
                            int mv = pack_move(sq, to, mvs[k]);
                            if (is_legal_after(p, mv, z)) out[n++] = mv;
                        }
                    } else {
                        int mv = pack_move(sq, to, MV_QUIET);
                        if (is_legal_after(p, mv, z)) out[n++] = mv;
                        if (r == start_r) {
                            int to2 = (r + 2 * dir) * 8 + f;
                            if (p->sq[to2] == EMPTY) {
                                int mv2 = pack_move(sq, to2, MV_DBL_PAWN);
                                if (is_legal_after(p, mv2, z)) out[n++] = mv2;
                            }
                        }
                    }
                }
            }
            if ((unsigned)nr < 8u) {
                for (int df = -1; df <= 1; df += 2) {
                    int nf = f + df;
                    if ((unsigned)nf >= 8u) continue;
                    int to = nr * 8 + nf;
                    int target = p->sq[to];
                    if (target != EMPTY && piece_color(target) == opp) {
                        if (r == promo_r) {
                            int mvs[4] = {MV_PCAP_Q, MV_PCAP_R, MV_PCAP_B, MV_PCAP_N};
                            for (int k = 0; k < 4; k++) {
                                int mv = pack_move(sq, to, mvs[k]);
                                if (is_legal_after(p, mv, z)) out[n++] = mv;
                            }
                        } else {
                            int mv = pack_move(sq, to, MV_CAPTURE);
                            if (is_legal_after(p, mv, z)) out[n++] = mv;
                        }
                    } else if (to == p->ep) {
                        int mv = pack_move(sq, to, MV_EP);
                        if (is_legal_after(p, mv, z)) out[n++] = mv;
                    }
                }
            }
        } else if (pt == 2) {
            for (int i = 0; i < 8; i++) {
                int nr = r + KNIGHT_DR[i], nf = f + KNIGHT_DF[i];
                if ((unsigned)nr >= 8u || (unsigned)nf >= 8u) continue;
                int to = nr * 8 + nf;
                int target = p->sq[to];
                if (target == EMPTY) {
                    if (!captures_only) {
                        int mv = pack_move(sq, to, MV_QUIET);
                        if (is_legal_after(p, mv, z)) out[n++] = mv;
                    }
                } else if (piece_color(target) == opp) {
                    int mv = pack_move(sq, to, MV_CAPTURE);
                    if (is_legal_after(p, mv, z)) out[n++] = mv;
                }
            }
        } else if (pt == 3 || pt == 4 || pt == 5) {
            if (pt == 3 || pt == 5) {
                for (int d = 0; d < 4; d++) {
                    int cr = r + BISH_DR[d], cf = f + BISH_DF[d];
                    while ((unsigned)cr < 8u && (unsigned)cf < 8u) {
                        int to = cr * 8 + cf;
                        int target = p->sq[to];
                        if (target == EMPTY) {
                            if (!captures_only) {
                                int mv = pack_move(sq, to, MV_QUIET);
                                if (is_legal_after(p, mv, z)) out[n++] = mv;
                            }
                        } else {
                            if (piece_color(target) == opp) {
                                int mv = pack_move(sq, to, MV_CAPTURE);
                                if (is_legal_after(p, mv, z)) out[n++] = mv;
                            }
                            break;
                        }
                        cr += BISH_DR[d];
                        cf += BISH_DF[d];
                    }
                }
            }
            if (pt == 4 || pt == 5) {
                for (int d = 0; d < 4; d++) {
                    int cr = r + ROOK_DR[d], cf = f + ROOK_DF[d];
                    while ((unsigned)cr < 8u && (unsigned)cf < 8u) {
                        int to = cr * 8 + cf;
                        int target = p->sq[to];
                        if (target == EMPTY) {
                            if (!captures_only) {
                                int mv = pack_move(sq, to, MV_QUIET);
                                if (is_legal_after(p, mv, z)) out[n++] = mv;
                            }
                        } else {
                            if (piece_color(target) == opp) {
                                int mv = pack_move(sq, to, MV_CAPTURE);
                                if (is_legal_after(p, mv, z)) out[n++] = mv;
                            }
                            break;
                        }
                        cr += ROOK_DR[d];
                        cf += ROOK_DF[d];
                    }
                }
            }
        } else if (pt == 6) {
            for (int i = 0; i < 8; i++) {
                int nr = r + KING_DR[i], nf = f + KING_DF[i];
                if ((unsigned)nr >= 8u || (unsigned)nf >= 8u) continue;
                int to = nr * 8 + nf;
                int target = p->sq[to];
                if (target == EMPTY) {
                    if (!captures_only) {
                        int mv = pack_move(sq, to, MV_QUIET);
                        if (is_legal_after(p, mv, z)) out[n++] = mv;
                    }
                } else if (piece_color(target) == opp) {
                    int mv = pack_move(sq, to, MV_CAPTURE);
                    if (is_legal_after(p, mv, z)) out[n++] = mv;
                }
            }
            if (!captures_only) {
                if (side == WHITE && sq == 4) {
                    if ((p->castle & CASTLE_WK) && p->sq[5] == EMPTY && p->sq[6] == EMPTY &&
                        !is_sq_attacked(p, 4, BLACK) && !is_sq_attacked(p, 5, BLACK) &&
                        !is_sq_attacked(p, 6, BLACK)) {
                        out[n++] = pack_move(4, 6, MV_KCASTLE);
                    }
                    if ((p->castle & CASTLE_WQ) && p->sq[3] == EMPTY && p->sq[2] == EMPTY &&
                        p->sq[1] == EMPTY && !is_sq_attacked(p, 4, BLACK) &&
                        !is_sq_attacked(p, 3, BLACK) && !is_sq_attacked(p, 2, BLACK)) {
                        out[n++] = pack_move(4, 2, MV_QCASTLE);
                    }
                } else if (side == BLACK && sq == 60) {
                    if ((p->castle & CASTLE_BK) && p->sq[61] == EMPTY && p->sq[62] == EMPTY &&
                        !is_sq_attacked(p, 60, WHITE) && !is_sq_attacked(p, 61, WHITE) &&
                        !is_sq_attacked(p, 62, WHITE)) {
                        out[n++] = pack_move(60, 62, MV_KCASTLE);
                    }
                    if ((p->castle & CASTLE_BQ) && p->sq[59] == EMPTY && p->sq[58] == EMPTY &&
                        p->sq[57] == EMPTY && !is_sq_attacked(p, 60, WHITE) &&
                        !is_sq_attacked(p, 59, WHITE) && !is_sq_attacked(p, 58, WHITE)) {
                        out[n++] = pack_move(60, 58, MV_QCASTLE);
                    }
                }
            }
        }
    }
    return n;
}

static int64_t perft(const Pos *p, int depth, const Zobrist *z) {
    if (depth == 0) return 1;
    int moves[MAX_MOVES];
    int n = gen_moves(p, z, moves, 0);
    if (depth == 1) return n;
    int64_t total = 0;
    for (int i = 0; i < n; i++) {
        Pos np = make_move(p, moves[i], z);
        total += perft(&np, depth - 1, z);
    }
    return total;
}

/* --- Piece-Square Evaluation (centipawns, rank 0 = rank 1) --- */
static const int MAT_VAL[7] = {0, 100, 320, 330, 500, 900, 20000};

static const int PST_PAWN[64] = {
     0,  0,  0,  0,  0,  0,  0,  0,
     5, 10, 10,-20,-20, 10, 10,  5,
     5, -5,-10,  0,  0,-10, -5,  5,
     0,  0,  0, 20, 20,  0,  0,  0,
     5,  5, 10, 25, 25, 10,  5,  5,
    10, 10, 20, 30, 30, 20, 10, 10,
    50, 50, 50, 50, 50, 50, 50, 50,
     0,  0,  0,  0,  0,  0,  0,  0
};

static const int PST_KNIGHT[64] = {
    -50,-40,-30,-30,-30,-30,-40,-50,
    -40,-20,  0,  5,  5,  0,-20,-40,
    -30,  5, 10, 15, 15, 10,  5,-30,
    -30,  0, 15, 20, 20, 15,  0,-30,
    -30,  5, 15, 20, 20, 15,  5,-30,
    -30,  0, 10, 15, 15, 10,  0,-30,
    -40,-20,  0,  0,  0,  0,-20,-40,
    -50,-40,-30,-30,-30,-30,-40,-50
};

static const int PST_BISHOP[64] = {
    -20,-10,-10,-10,-10,-10,-10,-20,
    -10,  5,  0,  0,  0,  0,  5,-10,
    -10, 10, 10, 10, 10, 10, 10,-10,
    -10,  0, 10, 10, 10, 10,  0,-10,
    -10,  5,  5, 10, 10,  5,  5,-10,
    -10,  0,  5, 10, 10,  5,  0,-10,
    -10,  0,  0,  0,  0,  0,  0,-10,
    -20,-10,-10,-10,-10,-10,-10,-20
};

static const int PST_ROOK[64] = {
      0,  0,  0,  5,  5,  0,  0,  0,
     -5,  0,  0,  0,  0,  0,  0, -5,
     -5,  0,  0,  0,  0,  0,  0, -5,
     -5,  0,  0,  0,  0,  0,  0, -5,
     -5,  0,  0,  0,  0,  0,  0, -5,
     -5,  0,  0,  0,  0,  0,  0, -5,
      5, 10, 10, 10, 10, 10, 10,  5,
      0,  0,  0,  0,  0,  0,  0,  0
};

static const int PST_QUEEN[64] = {
    -20,-10,-10, -5, -5,-10,-10,-20,
    -10,  0,  5,  0,  0,  0,  0,-10,
    -10,  5,  5,  5,  5,  5,  0,-10,
      0,  0,  5,  5,  5,  5,  0, -5,
     -5,  0,  5,  5,  5,  5,  0, -5,
    -10,  0,  5,  5,  5,  5,  0,-10,
    -10,  0,  0,  0,  0,  0,  0,-10,
    -20,-10,-10, -5, -5,-10,-10,-20
};

static const int PST_KING[64] = {
     20, 30, 10,  0,  0, 10, 30, 20,
     20, 20,  0,  0,  0,  0, 20, 20,
    -10,-20,-20,-20,-20,-20,-20,-10,
    -20,-30,-30,-40,-40,-30,-30,-20,
    -30,-40,-40,-50,-50,-40,-40,-30,
    -30,-40,-40,-50,-50,-40,-40,-30,
    -30,-40,-40,-50,-50,-40,-40,-30,
    -30,-40,-40,-50,-50,-40,-40,-30
};

static int pst_bonus(int pt, int sq) {
    switch (pt) {
        case 1: return PST_PAWN[sq];
        case 2: return PST_KNIGHT[sq];
        case 3: return PST_BISHOP[sq];
        case 4: return PST_ROOK[sq];
        case 5: return PST_QUEEN[sq];
        case 6: return PST_KING[sq];
        default: return 0;
    }
}

static int eval_pos(const Pos *p) {
    int score = 0;
    for (int sq = 0; sq < 64; sq++) {
        int pc = p->sq[sq];
        if (pc == EMPTY) continue;
        int pt = piece_type(pc);
        if (piece_color(pc) == WHITE) {
            score += MAT_VAL[pt] + pst_bonus(pt, sq);
        } else {
            int mirror = (7 - (sq >> 3)) * 8 + (sq & 7);
            score -= MAT_VAL[pt] + pst_bonus(pt, mirror);
        }
    }
    return (p->side == WHITE) ? score : -score;
}

static int score_move(const Pos *p, int mv, int tt_move) {
    if (mv == tt_move && tt_move != 0) return 1000000;
    int fl = mv_flags(mv);
    int s = 0;
    if (fl & 4) {
        int attacker = piece_type(p->sq[mv_from(mv)]);
        int victim = (fl == MV_EP) ? 1 : piece_type(p->sq[mv_to(mv)]);
        s += 10000 + victim * 100 - attacker;
    }
    if (fl & 8) {
        s += 5000 + ((fl & 3) + 2) * 100;
    }
    return s;
}

static void sort_moves(const Pos *p, int *moves, int n, int tt_move) {
    int scores[MAX_MOVES];
    for (int i = 0; i < n; i++) scores[i] = score_move(p, moves[i], tt_move);
    for (int i = 1; i < n; i++) {
        int mv = moves[i], sc = scores[i];
        int j = i - 1;
        while (j >= 0 && scores[j] < sc) {
            moves[j + 1] = moves[j];
            scores[j + 1] = scores[j];
            j--;
        }
        moves[j + 1] = mv;
        scores[j + 1] = sc;
    }
}

/* --- Alpha-Beta Search + Quiescence + Zobrist TT --- */
typedef struct {
    int64_t tt_key[TT_SIZE];
    int tt_depth[TT_SIZE];
    int tt_flag[TT_SIZE];
    int tt_score[TT_SIZE];
    int tt_move[TT_SIZE];
    int64_t nodes;
    int64_t tt_hits;
    const Zobrist *z;
} Searcher;

static void searcher_reset(Searcher *sr, const Zobrist *z) {
    memset(sr, 0, sizeof(*sr));
    sr->z = z;
}

static int qsearch(Searcher *sr, const Pos *p, int alpha, int beta, int qply) {
    sr->nodes++;
    int stand_pat = eval_pos(p);
    if (stand_pat >= beta) return beta;
    if (stand_pat > alpha) alpha = stand_pat;
    if (qply >= 6) return alpha;

    int moves[MAX_MOVES];
    int n = gen_moves(p, sr->z, moves, 1);
    sort_moves(p, moves, n, 0);

    for (int i = 0; i < n; i++) {
        Pos np = make_move(p, moves[i], sr->z);
        int sc = -qsearch(sr, &np, -beta, -alpha, qply + 1);
        if (sc >= beta) return beta;
        if (sc > alpha) alpha = sc;
    }
    return alpha;
}

static int negamax(Searcher *sr, const Pos *p, int depth, int alpha, int beta, int ply) {
    int orig_alpha = alpha;
    int idx = (int)(p->hash & TT_MASK);
    int tt_mv = 0;

    if (sr->tt_flag[idx] != TT_NONE && sr->tt_key[idx] == p->hash) {
        tt_mv = sr->tt_move[idx];
        if (sr->tt_depth[idx] >= depth && ply > 0) {
            sr->tt_hits++;
            int tsc = sr->tt_score[idx];
            if (sr->tt_flag[idx] == TT_EXACT) return tsc;
            if (sr->tt_flag[idx] == TT_LOWER && tsc > alpha) alpha = tsc;
            else if (sr->tt_flag[idx] == TT_UPPER && tsc < beta) beta = tsc;
            if (alpha >= beta) return tsc;
        }
    }

    if (depth == 0) {
        return qsearch(sr, p, alpha, beta, 0);
    }

    sr->nodes++;
    int moves[MAX_MOVES];
    int n = gen_moves(p, sr->z, moves, 0);
    if (n == 0) {
        int ksq = (p->side == WHITE) ? p->wk_sq : p->bk_sq;
        if (is_sq_attacked(p, ksq, 1 - p->side)) {
            return -MATE_SCORE + ply;
        }
        return 0;
    }

    sort_moves(p, moves, n, tt_mv);
    int best_score = -INF_SCORE;
    int best_mv = moves[0];

    for (int i = 0; i < n; i++) {
        Pos np = make_move(p, moves[i], sr->z);
        int sc = -negamax(sr, &np, depth - 1, -beta, -alpha, ply + 1);
        if (sc > best_score) {
            best_score = sc;
            best_mv = moves[i];
        }
        if (sc > alpha) alpha = sc;
        if (alpha >= beta) break;
    }

    sr->tt_key[idx] = p->hash;
    sr->tt_depth[idx] = depth;
    sr->tt_score[idx] = best_score;
    sr->tt_move[idx] = best_mv;
    if (best_score <= orig_alpha) sr->tt_flag[idx] = TT_UPPER;
    else if (best_score >= beta) sr->tt_flag[idx] = TT_LOWER;
    else sr->tt_flag[idx] = TT_EXACT;

    return best_score;
}

typedef struct {
    int best_move;
    int best_score;
    int64_t nodes;
    int64_t tt_hits;
} SearchResult;

static SearchResult iterative_deepening(Searcher *sr, const Pos *p, int max_depth) {
    searcher_reset(sr, sr->z);
    SearchResult res = {0, 0, 0, 0};
    for (int d = 1; d <= max_depth; d++) {
        int sc = negamax(sr, p, d, -INF_SCORE, INF_SCORE, 0);
        int idx = (int)(p->hash & TT_MASK);
        res.best_move = sr->tt_move[idx];
        res.best_score = sc;
    }
    res.nodes = sr->nodes;
    res.tt_hits = sr->tt_hits;
    return res;
}

/* --- Deterministic MCTS / UCB1 Benchmark --- */
/* Integer-only UCB1 approximation (scaled by 1000) using exact integer log2 & isqrt
 * so C and pure-Zed produce 100% bit-for-bit identical tree expansion & checksums! */
static int64_t isqrt_i64(int64_t x) {
    if (x <= 0) return 0;
    int64_t r = x;
    int64_t y = (r + 1) >> 1;
    while (y < r) {
        r = y;
        y = (r + x / r) >> 1;
    }
    return r;
}

static int64_t ln_scaled_1000(int64_t n) {
    /* ln(n) * 1000 via bit length + linear interpolation in [2^k, 2^(k+1)) */
    if (n <= 1) return 0;
    int64_t k = 0;
    int64_t t = n;
    while (t > 1) {
        t >>= 1;
        k++;
    }
    int64_t base = 1LL << k;
    int64_t rem = ((n - base) * 1000LL) / base;
    /* ln(2) * 1000 = 693 */
    return k * 693LL + (rem * 693LL) / 1000LL;
}

static int eval_to_win_milli(int cp) {
    if (cp > 1000) return 1000;
    if (cp < -1000) return 0;
    return (cp + 1000) / 2;
}

typedef struct {
    int parent;
    int mv;
    int first_child;
    int child_count;
    int visits;
    int64_t value_sum;
} MctsNode;

typedef struct {
    int best_move;
    int root_visits;
    int tree_nodes;
    int64_t checksum;
} MctsResult;

static MctsResult run_mcts(const Pos *root_pos, const Zobrist *z, int iters, int rollout_plies) {
    int cap = 32768;
    MctsNode *nodes = (MctsNode *)calloc((size_t)cap, sizeof(MctsNode));
    int count = 1;
    nodes[0].parent = -1;
    nodes[0].mv = 0;
    nodes[0].first_child = -1;
    nodes[0].child_count = 0;
    nodes[0].visits = 0;
    nodes[0].value_sum = 0;

    int64_t rng = 987654321012345LL;

    for (int it = 0; it < iters; it++) {
        int cur = 0;
        Pos pos = *root_pos;

        /* 1. Selection via UCB1 */
        while (nodes[cur].first_child >= 0 && nodes[cur].child_count > 0) {
            int fc = nodes[cur].first_child;
            int cc = nodes[cur].child_count;
            int64_t ln_p = ln_scaled_1000(nodes[cur].visits + 1);
            int best_c = fc;
            int64_t best_ucb = -1;

            for (int i = 0; i < cc; i++) {
                int cid = fc + i;
                int v = nodes[cid].visits;
                int64_t ucb;
                if (v == 0) {
                    ucb = 1000000000LL;
                } else {
                    int64_t avg = nodes[cid].value_sum / v;
                    int64_t explore = (1414LL * isqrt_i64((ln_p * 1000LL) / v)) / 1000LL;
                    ucb = avg + explore;
                }
                if (ucb > best_ucb) {
                    best_ucb = ucb;
                    best_c = cid;
                }
            }
            cur = best_c;
            pos = make_move(&pos, nodes[cur].mv, z);
        }

        /* 2. Expansion */
        if (nodes[cur].visits > 0 || cur == 0) {
            int moves[MAX_MOVES];
            int n = gen_moves(&pos, z, moves, 0);
            if (n > 0 && count + n < cap) {
                nodes[cur].first_child = count;
                nodes[cur].child_count = n;
                for (int i = 0; i < n; i++) {
                    int cid = count++;
                    nodes[cid].parent = cur;
                    nodes[cid].mv = moves[i];
                    nodes[cid].first_child = -1;
                    nodes[cid].child_count = 0;
                    nodes[cid].visits = 0;
                    nodes[cid].value_sum = 0;
                }
                cur = nodes[cur].first_child;
                pos = make_move(&pos, nodes[cur].mv, z);
            }
        }

        /* 3. Deterministic Rollout */
        Pos rpos = pos;
        int leaf_mover_side = 1 - pos.side;
        int terminal_val = -1;
        for (int p = 0; p < rollout_plies; p++) {
            int moves[MAX_MOVES];
            int n = gen_moves(&rpos, z, moves, 0);
            if (n == 0) {
                int ksq = (rpos.side == WHITE) ? rpos.wk_sq : rpos.bk_sq;
                if (is_sq_attacked(&rpos, ksq, 1 - rpos.side)) {
                    terminal_val = (rpos.side == leaf_mover_side) ? 0 : 1000;
                } else {
                    terminal_val = 500;
                }
                break;
            }
            /* Prefer capture if PRNG parity says so, else random legal move */
            rng = rng_next(rng);
            int pick = (int)(rng % n);
            for (int i = 0; i < n; i++) {
                if (mv_flags(moves[i]) & 4) {
                    if ((rng & 3) != 0) {
                        pick = i;
                        break;
                    }
                }
            }
            rpos = make_move(&rpos, moves[pick], z);
        }

        int val;
        if (terminal_val >= 0) {
            val = terminal_val;
        } else {
            int cp = eval_pos(&rpos);
            int cp_for_leaf_mover = (rpos.side == leaf_mover_side) ? cp : -cp;
            val = eval_to_win_milli(cp_for_leaf_mover);
        }

        /* 4. Backpropagation */
        int bp = cur;
        int cur_val = val;
        while (bp >= 0) {
            nodes[bp].visits++;
            nodes[bp].value_sum += cur_val;
            cur_val = 1000 - cur_val;
            bp = nodes[bp].parent;
        }
    }

    int best_mv = 0;
    int best_vis = -1;
    int fc = nodes[0].first_child;
    int cc = nodes[0].child_count;
    for (int i = 0; i < cc; i++) {
        int cid = fc + i;
        if (nodes[cid].visits > best_vis) {
            best_vis = nodes[cid].visits;
            best_mv = nodes[cid].mv;
        }
    }

    int64_t chk = 0;
    for (int i = 0; i < count; i++) {
        chk = (chk * 31LL + (int64_t)nodes[i].visits * 17LL + nodes[i].value_sum) & MASK56;
    }

    MctsResult res;
    res.best_move = best_mv;
    res.root_visits = nodes[0].visits;
    res.tree_nodes = count;
    res.checksum = chk;
    free(nodes);
    return res;
}

static void format_uci(int mv, char *buf) {
    int from = mv_from(mv);
    int to = mv_to(mv);
    int fl = mv_flags(mv);
    buf[0] = (char)('a' + (from & 7));
    buf[1] = (char)('1' + (from >> 3));
    buf[2] = (char)('a' + (to & 7));
    buf[3] = (char)('1' + (to >> 3));
    if (fl & 8) {
        const char pchars[4] = {'n', 'b', 'r', 'q'};
        buf[4] = pchars[fl & 3];
        buf[5] = '\0';
    } else {
        buf[4] = '\0';
    }
}

static int64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (int64_t)ts.tv_sec * 1000000000LL + (int64_t)ts.tv_nsec;
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        int v = atoi(argv[1]);
        if (v > 0) scale = v;
    }
    int mcts_iters = 250 * scale;
    Zobrist z;
    zobrist_init(&z);

    const char *STARTPOS = "rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR w KQkq - 0 1";
    const char *KIWIPETE = "r3k2r/p1ppqpb1/bn2pnp1/3PN3/1p2P3/2N2Q1p/PPPBBPPP/R3K2R w KQkq - 0 1";

    Pos sp = parse_fen(STARTPOS, &z);
    Pos kp = parse_fen(KIWIPETE, &z);

    int64_t t0 = now_ns();
    int64_t sp1 = perft(&sp, 1, &z);
    int64_t sp2 = perft(&sp, 2, &z);
    int64_t sp3 = perft(&sp, 3, &z);
    int64_t sp4 = perft(&sp, 4, &z);
    int64_t t1 = now_ns();

    int64_t kp1 = perft(&kp, 1, &z);
    int64_t kp2 = perft(&kp, 2, &z);
    int64_t kp3 = perft(&kp, 3, &z);
    int64_t t2 = now_ns();

    int ok_perft = (sp1 == 20 && sp2 == 400 && sp3 == 8902 && sp4 == 197281 &&
                    kp1 == 48 && kp2 == 2039 && kp3 == 97862);

    printf("perft_startpos: d1=%lld d2=%lld d3=%lld d4=%lld\n",
           (long long)sp1, (long long)sp2, (long long)sp3, (long long)sp4);
    fprintf(stderr, "perft_startpos_ms=%lld\n", (long long)((t1 - t0) / 1000000LL));
    printf("perft_kiwipete: d1=%lld d2=%lld d3=%lld\n",
           (long long)kp1, (long long)kp2, (long long)kp3);
    fprintf(stderr, "perft_kiwipete_ms=%lld\n", (long long)((t2 - t1) / 1000000LL));

    Searcher *sr = (Searcher *)calloc(1, sizeof(Searcher));
    sr->z = &z;

    int64_t t3 = now_ns();
    SearchResult ab_sp = iterative_deepening(sr, &sp, 4);
    int64_t t4 = now_ns();
    SearchResult ab_kp = iterative_deepening(sr, &kp, 4);
    int64_t t5 = now_ns();

    char uci_sp[8], uci_kp[8], uci_mcts[8];
    format_uci(ab_sp.best_move, uci_sp);
    format_uci(ab_kp.best_move, uci_kp);

    printf("ab_startpos_d4: best=%s score=%d nodes=%lld tt_hits=%lld\n",
           uci_sp, ab_sp.best_score, (long long)ab_sp.nodes, (long long)ab_sp.tt_hits);
    fprintf(stderr, "ab_startpos_d4_ms=%lld\n", (long long)((t4 - t3) / 1000000LL));
    printf("ab_kiwipete_d4: best=%s score=%d nodes=%lld tt_hits=%lld\n",
           uci_kp, ab_kp.best_score, (long long)ab_kp.nodes, (long long)ab_kp.tt_hits);
    fprintf(stderr, "ab_kiwipete_d4_ms=%lld\n", (long long)((t5 - t4) / 1000000LL));

    int64_t t6 = now_ns();
    MctsResult mres = run_mcts(&kp, &z, mcts_iters, 12);
    int64_t t7 = now_ns();
    format_uci(mres.best_move, uci_mcts);

    printf("mcts_kiwipete_%d: best=%s visits=%d tree_nodes=%d checksum=%lld\n",
           mcts_iters, uci_mcts, mres.root_visits, mres.tree_nodes, (long long)mres.checksum);
    fprintf(stderr, "mcts_kiwipete_ms=%lld\n", (long long)((t7 - t6) / 1000000LL));
    printf("status: %s\n", ok_perft ? "PASS" : "FAIL");

    free(sr);
    return ok_perft ? 0 : 1;
}
