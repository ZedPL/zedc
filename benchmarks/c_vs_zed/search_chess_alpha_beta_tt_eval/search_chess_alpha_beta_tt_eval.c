/*
 * 64-Bit Bitboard Chess Engine Stress Benchmark (C99).
 *
 * Implements 64-bit bitboard representation, classical ray-blocking sliding
 * piece attacks, full legal move generation (including castling, en passant,
 * and promotions), MVV-LVA + TT move ordering, 64-bit Zobrist-hashed
 * transposition table, material + piece-square + mobility evaluation, and
 * iterative-deepening alpha-beta + quiescence search across 12 tactical
 * positions.
 *
 * Bit-exact parity with Pure Zed (`search_chess_alpha_beta_tt_eval.zed`).
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define TT_BITS 14
#define TT_SIZE (1 << TT_BITS)
#define TT_MASK (TT_SIZE - 1)
#define MAX_PLY 24
#define MOVES_PER_PLY 128
#define Q_MAX_PLY 6
#define BASE_DEPTH 4
#define INF_SCORE 32000
#define MATE_SCORE 30000
#define TT_NONE 0
#define TT_EXACT 1
#define TT_LOWER 2
#define TT_UPPER 3
#define NUM_POSITIONS 12

#define FLAG_NORMAL 0
#define FLAG_CAPTURE 1
#define FLAG_EP 2
#define FLAG_CASTLE 3
#define FLAG_DPUSH 4

#define PC_NONE 12

static const int PIECE_VAL[6] = {100, 320, 330, 500, 900, 20000};

static const int RAY_DR[8] = {1, 0, 1, 1, -1, 0, -1, -1};
static const int RAY_DF[8] = {0, 1, 1, -1, 0, -1, 1, -1};

static const int KN_DR[8] = {-2, -2, -1, -1, 1, 1, 2, 2};
static const int KN_DF[8] = {-1, 1, -2, 2, -2, 2, -1, 1};

static const int KG_DR[8] = {-1, -1, -1, 0, 0, 1, 1, 1};
static const int KG_DF[8] = {-1, 0, 1, -1, 1, -1, 0, 1};

static const char *TACTICAL_FENS[NUM_POSITIONS] = {
    "r1bqk2r/pppp1ppp/2n2n2/2b1p3/2B1P3/3P1N2/PPP2PPP/RNBQK2R w KQkq - 0 1",
    "r3k2r/p1ppqpb1/bn2pnp1/3PN3/1p2P3/2N2Q1p/PPPBBPPP/R3K2R w KQkq - 0 1",
    "8/2p5/3p4/KP5r/1R3p1k/8/4P1P1/8 w - - 0 1",
    "r3k2r/Pppp1ppp/1b3nbN/nP6/BBP1P3/q4N2/Pp1P2PP/R2Q1RK1 w kq - 0 1",
    "rnbq1k1r/pp1Pbppp/2p5/8/2B5/8/PPP1NnPP/RNBQK2R w KQ - 1 8",
    "1k1r3q/1ppn3p/p4b2/4p3/8/P2N2P1/1PP1R1BP/2K1Q3 w - - 0 1",
    "r2q1rk1/ppp2ppp/2n1bn2/2bpp3/4P3/2NP1NP1/PPP1QPBP/R1B2RK1 w - - 0 1",
    "4r1k1/1p1q1pp1/p1nb1n1p/3p4/3P4/1PN1PN2/PBQ2PPP/3R1RK1 w - - 0 1",
    "r1bq1rk1/ppp2ppp/2np1n2/2b1p3/2B1P3/2NP1N2/PPP2PPP/R1BQ1RK1 w - - 0 1",
    "r1b1kb1r/pppp1ppp/2n2n2/4p2Q/2B1P3/8/PPPP1PPP/RNB1K1NR w KQkq - 4 4",
    "1K1k4/1P6/8/8/8/8/r7/2R5 w - - 0 1",
    "2kr3r/ppp2ppp/2n1b3/3qP3/3p1B2/5N2/PPP1QPPP/R3K2R w KQ - 0 1",
};

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

typedef struct {
    uint64_t ray[8][64];
    uint64_t kn[64];
    uint64_t kg[64];
    uint64_t pa[2][64];
    uint64_t z_piece[12][64];
    uint64_t z_side;
    uint64_t z_castle[16];
    uint64_t z_ep[65];
    int pst[6][64];
} Tables;

typedef struct {
    uint64_t bb[14];
    int board[64];
    int side;
    int castle;
    int ep;
    uint64_t zhash;
    uint32_t tt_khi[TT_SIZE];
    uint32_t tt_klo[TT_SIZE];
    int64_t tt_val[TT_SIZE];
    int tt_mv[TT_SIZE];
    int mv_buf[MAX_PLY * MOVES_PER_PLY];
    int sc_buf[MAX_PLY * MOVES_PER_PLY];
    int64_t nodes;
    int64_t qnodes;
    int64_t tt_hits;
    int64_t tt_cuts;
} Engine;

typedef struct {
    int castle;
    int ep;
    uint64_t zhash;
} Undo;

static uint32_t lcg_next(uint32_t s) {
    return (uint32_t)(((uint64_t)(s & 0x7fffffffU) * 1103515245ULL + 12345ULL) & 0x7fffffffU);
}

static Hash64 fnv_step(Hash64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    uint64_t xlo = (uint64_t)h.lo ^ (uv & 0xffffffffULL);
    uint64_t xhi = (uint64_t)h.hi ^ ((uv >> 32) & 0xffffffffULL);
    uint64_t plo = xlo * 435ULL;
    Hash64 out;
    out.hi = (uint32_t)((xhi * 435ULL + xlo * 256ULL + (plo >> 32)) & 0xffffffffULL);
    out.lo = (uint32_t)(plo & 0xffffffffULL);
    return out;
}

static int lsb64(uint64_t x) {
    uint32_t lo = (uint32_t)(x & 0xffffffffULL);
    uint32_t v = lo != 0U ? lo : (uint32_t)(x >> 32);
    int n = lo != 0U ? 0 : 32;
    if ((v & 0xffffU) == 0U) { n += 16; v >>= 16; }
    if ((v & 0xffU) == 0U) { n += 8; v >>= 8; }
    if ((v & 0xfU) == 0U) { n += 4; v >>= 4; }
    if ((v & 0x3U) == 0U) { n += 2; v >>= 2; }
    if ((v & 0x1U) == 0U) { n += 1; }
    return n;
}

static int msb64(uint64_t x) {
    uint32_t hi = (uint32_t)(x >> 32);
    uint32_t v = hi != 0U ? hi : (uint32_t)(x & 0xffffffffULL);
    int n = hi != 0U ? 32 : 0;
    if ((v & 0xffff0000U) != 0U) { n += 16; v >>= 16; }
    if ((v & 0xff00U) != 0U) { n += 8; v >>= 8; }
    if ((v & 0xf0U) != 0U) { n += 4; v >>= 4; }
    if ((v & 0xcU) != 0U) { n += 2; v >>= 2; }
    if ((v & 0x2U) != 0U) { n += 1; }
    return n;
}

static int popcnt32(uint32_t x) {
    x = x - ((x >> 1) & 0x55555555U);
    x = (x & 0x33333333U) + ((x >> 2) & 0x33333333U);
    x = (x + (x >> 4)) & 0x0f0f0f0fU;
    return (int)((x * 0x01010101U) >> 24);
}

static int popcnt64(uint64_t x) {
    return popcnt32((uint32_t)(x & 0xffffffffULL)) + popcnt32((uint32_t)(x >> 32));
}

static int enc_mv(int fr, int to, int pr, int fl, int mpc, int cpc) {
    return fr | (to << 6) | (pr << 12) | (fl << 15) | (mpc << 18) | (cpc << 22);
}

static int mv_from(int m) { return m & 63; }
static int mv_to(int m) { return (m >> 6) & 63; }
static int mv_promo(int m) { return (m >> 12) & 7; }
static int mv_flag(int m) { return (m >> 15) & 7; }
static int mv_mpc(int m) { return (m >> 18) & 15; }
static int mv_cpc(int m) { return (m >> 22) & 15; }

static uint64_t next_zkey(uint32_t *rng) {
    uint32_t r1 = lcg_next(*rng);
    uint32_t r2 = lcg_next(r1);
    uint32_t r3 = lcg_next(r2);
    uint32_t r4 = lcg_next(r3);
    *rng = r4;
    uint32_t lo = ((r1 & 0xffffU) << 16) | (r2 & 0xffffU);
    uint32_t hi = ((r3 & 0xffffU) << 16) | (r4 & 0xffffU);
    return ((uint64_t)hi << 32) | (uint64_t)lo;
}

static int abs_i(int x) { return x < 0 ? -x : x; }

static void init_tables(Tables *t) {
    memset(t, 0, sizeof(*t));
    for (int sq = 0; sq < 64; sq++) {
        int r = sq >> 3;
        int f = sq & 7;
        for (int d = 0; d < 8; d++) {
            uint64_t mask = 0ULL;
            int nr = r + RAY_DR[d];
            int nf = f + RAY_DF[d];
            while (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
                mask |= (1ULL << (nr * 8 + nf));
                nr += RAY_DR[d];
                nf += RAY_DF[d];
            }
            t->ray[d][sq] = mask;
        }
        uint64_t km = 0ULL;
        for (int k = 0; k < 8; k++) {
            int nr = r + KN_DR[k];
            int nf = f + KN_DF[k];
            if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
                km |= (1ULL << (nr * 8 + nf));
            }
        }
        t->kn[sq] = km;

        uint64_t gm = 0ULL;
        for (int k = 0; k < 8; k++) {
            int nr = r + KG_DR[k];
            int nf = f + KG_DF[k];
            if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
                gm |= (1ULL << (nr * 8 + nf));
            }
        }
        t->kg[sq] = gm;

        uint64_t pw = 0ULL;
        if (r + 1 < 8) {
            if (f > 0) pw |= (1ULL << ((r + 1) * 8 + (f - 1)));
            if (f < 7) pw |= (1ULL << ((r + 1) * 8 + (f + 1)));
        }
        t->pa[0][sq] = pw;

        uint64_t pb = 0ULL;
        if (r > 0) {
            if (f > 0) pb |= (1ULL << ((r - 1) * 8 + (f - 1)));
            if (f < 7) pb |= (1ULL << ((r - 1) * 8 + (f + 1)));
        }
        t->pa[1][sq] = pb;

        int cf = abs_i(2 * f - 7);
        int cr = abs_i(2 * r - 7);
        int center = 14 - (cf + cr);
        t->pst[0][sq] = r * 8 + (7 - cf) * 2 - (r == 0 || r == 7 ? 20 : 0);
        t->pst[1][sq] = center * 4 - 20;
        t->pst[2][sq] = center * 3 - 10 + (r == 0 ? -8 : 0);
        t->pst[3][sq] = (r == 6 ? 20 : 0) + (7 - cf) * 2;
        t->pst[4][sq] = center * 2 - 8;
        t->pst[5][sq] = (r == 0 ? 12 : -r * 6) + cf * 3 - 10;
    }

    uint32_t rng = 1357924681U;
    for (int p = 0; p < 12; p++) {
        for (int sq = 0; sq < 64; sq++) {
            t->z_piece[p][sq] = next_zkey(&rng);
        }
    }
    t->z_side = next_zkey(&rng);
    for (int c = 0; c < 16; c++) {
        t->z_castle[c] = next_zkey(&rng);
    }
    for (int e = 0; e < 65; e++) {
        t->z_ep[e] = next_zkey(&rng);
    }
}

static uint64_t ray_attacks(const Tables *t, int d, int sq, uint64_t occ) {
    uint64_t att = t->ray[d][sq];
    uint64_t blk = att & occ;
    if (blk != 0ULL) {
        int bsq = d < 4 ? lsb64(blk) : msb64(blk);
        att ^= t->ray[d][bsq];
    }
    return att;
}

static uint64_t rook_attacks(const Tables *t, int sq, uint64_t occ) {
    return ray_attacks(t, 0, sq, occ) | ray_attacks(t, 1, sq, occ) |
           ray_attacks(t, 4, sq, occ) | ray_attacks(t, 5, sq, occ);
}

static uint64_t bishop_attacks(const Tables *t, int sq, uint64_t occ) {
    return ray_attacks(t, 2, sq, occ) | ray_attacks(t, 3, sq, occ) |
           ray_attacks(t, 6, sq, occ) | ray_attacks(t, 7, sq, occ);
}

static int is_sq_attacked(const Engine *e, const Tables *t, int sq, int by_side) {
    int base = by_side * 6;
    uint64_t occ = e->bb[12] | e->bb[13];
    if ((t->pa[by_side ^ 1][sq] & e->bb[base + 0]) != 0ULL) return 1;
    if ((t->kn[sq] & e->bb[base + 1]) != 0ULL) return 1;
    if ((t->kg[sq] & e->bb[base + 5]) != 0ULL) return 1;
    uint64_t bq = e->bb[base + 2] | e->bb[base + 4];
    if ((bishop_attacks(t, sq, occ) & bq) != 0ULL) return 1;
    uint64_t rq = e->bb[base + 3] | e->bb[base + 4];
    if ((rook_attacks(t, sq, occ) & rq) != 0ULL) return 1;
    return 0;
}

static int castle_mask(int sq) {
    if (sq == 0) return 13;
    if (sq == 4) return 12;
    if (sq == 7) return 14;
    if (sq == 56) return 7;
    if (sq == 60) return 3;
    if (sq == 63) return 11;
    return 15;
}

static void clear_tt(Engine *e) {
    memset(e->tt_khi, 0, sizeof(e->tt_khi));
    memset(e->tt_klo, 0, sizeof(e->tt_klo));
    memset(e->tt_val, 0, sizeof(e->tt_val));
    memset(e->tt_mv, 0, sizeof(e->tt_mv));
}

static void load_fen(Engine *e, const Tables *t, const char *fen) {
    memset(e->bb, 0, sizeof(e->bb));
    for (int i = 0; i < 64; i++) e->board[i] = PC_NONE;
    e->side = 0;
    e->castle = 0;
    e->ep = -1;

    int r = 7;
    int f = 0;
    int i = 0;
    while (fen[i] != '\0' && fen[i] != ' ') {
        char c = fen[i];
        if (c == '/') {
            r--;
            f = 0;
        } else if (c >= '1' && c <= '8') {
            f += (c - '0');
        } else {
            int pc = PC_NONE;
            if (c == 'P') pc = 0;
            else if (c == 'N') pc = 1;
            else if (c == 'B') pc = 2;
            else if (c == 'R') pc = 3;
            else if (c == 'Q') pc = 4;
            else if (c == 'K') pc = 5;
            else if (c == 'p') pc = 6;
            else if (c == 'n') pc = 7;
            else if (c == 'b') pc = 8;
            else if (c == 'r') pc = 9;
            else if (c == 'q') pc = 10;
            else if (c == 'k') pc = 11;
            if (pc != PC_NONE && r >= 0 && r < 8 && f >= 0 && f < 8) {
                int sq = r * 8 + f;
                e->board[sq] = pc;
                e->bb[pc] |= (1ULL << sq);
                e->bb[12 + (pc >= 6 ? 1 : 0)] |= (1ULL << sq);
                f++;
            }
        }
        i++;
    }
    if (fen[i] == ' ') i++;
    if (fen[i] == 'b') e->side = 1;
    while (fen[i] != '\0' && fen[i] != ' ') i++;
    if (fen[i] == ' ') i++;
    while (fen[i] != '\0' && fen[i] != ' ') {
        if (fen[i] == 'K') e->castle |= 1;
        else if (fen[i] == 'Q') e->castle |= 2;
        else if (fen[i] == 'k') e->castle |= 4;
        else if (fen[i] == 'q') e->castle |= 8;
        i++;
    }
    if (fen[i] == ' ') i++;
    if (fen[i] >= 'a' && fen[i] <= 'h' && fen[i + 1] >= '1' && fen[i + 1] <= '8') {
        e->ep = (fen[i + 1] - '1') * 8 + (fen[i] - 'a');
    }

    uint64_t h = 0ULL;
    for (int sq = 0; sq < 64; sq++) {
        if (e->board[sq] != PC_NONE) {
            h ^= t->z_piece[e->board[sq]][sq];
        }
    }
    if (e->side == 1) h ^= t->z_side;
    h ^= t->z_castle[e->castle];
    h ^= t->z_ep[e->ep + 1];
    e->zhash = h;
}

static Undo make_move(Engine *e, const Tables *t, int mv) {
    Undo u;
    u.castle = e->castle;
    u.ep = e->ep;
    u.zhash = e->zhash;

    int fr = mv_from(mv);
    int to = mv_to(mv);
    int pr = mv_promo(mv);
    int fl = mv_flag(mv);
    int mpc = mv_mpc(mv);
    int cpc = mv_cpc(mv);
    int us = e->side;
    int them = us ^ 1;
    uint64_t h = e->zhash;

    h ^= t->z_castle[e->castle];
    h ^= t->z_ep[e->ep + 1];

    uint64_t fr_b = 1ULL << fr;
    uint64_t to_b = 1ULL << to;

    e->bb[mpc] ^= fr_b;
    e->bb[12 + us] ^= fr_b;
    e->board[fr] = PC_NONE;
    h ^= t->z_piece[mpc][fr];

    if (fl == FLAG_EP) {
        int cap_sq = us == 0 ? to - 8 : to + 8;
        uint64_t cb = 1ULL << cap_sq;
        int ep_pc = them * 6;
        e->bb[ep_pc] ^= cb;
        e->bb[12 + them] ^= cb;
        e->board[cap_sq] = PC_NONE;
        h ^= t->z_piece[ep_pc][cap_sq];
    } else if (cpc != PC_NONE) {
        e->bb[cpc] ^= to_b;
        e->bb[12 + them] ^= to_b;
        h ^= t->z_piece[cpc][to];
    }

    int placed = pr != 0 ? (us * 6 + pr) : mpc;
    e->bb[placed] |= to_b;
    e->bb[12 + us] |= to_b;
    e->board[to] = placed;
    h ^= t->z_piece[placed][to];

    if (fl == FLAG_CASTLE) {
        int rfr = 0;
        int rto = 0;
        if (to == 6) { rfr = 7; rto = 5; }
        else if (to == 2) { rfr = 0; rto = 3; }
        else if (to == 62) { rfr = 63; rto = 61; }
        else { rfr = 56; rto = 59; }
        int rpc = us * 6 + 3;
        uint64_t rb = (1ULL << rfr) | (1ULL << rto);
        e->bb[rpc] ^= rb;
        e->bb[12 + us] ^= rb;
        e->board[rfr] = PC_NONE;
        e->board[rto] = rpc;
        h ^= t->z_piece[rpc][rfr] ^ t->z_piece[rpc][rto];
    }

    e->castle = e->castle & castle_mask(fr) & castle_mask(to);
    e->ep = (fl == FLAG_DPUSH) ? (us == 0 ? fr + 8 : fr - 8) : -1;
    e->side = them;

    h ^= t->z_side;
    h ^= t->z_castle[e->castle];
    h ^= t->z_ep[e->ep + 1];
    e->zhash = h;
    return u;
}

static void unmake_move(Engine *e, int mv, Undo u) {
    int fr = mv_from(mv);
    int to = mv_to(mv);
    int pr = mv_promo(mv);
    int fl = mv_flag(mv);
    int mpc = mv_mpc(mv);
    int cpc = mv_cpc(mv);
    int them = e->side;
    int us = them ^ 1;

    e->side = us;
    e->castle = u.castle;
    e->ep = u.ep;
    e->zhash = u.zhash;

    uint64_t fr_b = 1ULL << fr;
    uint64_t to_b = 1ULL << to;
    int placed = pr != 0 ? (us * 6 + pr) : mpc;

    e->bb[placed] ^= to_b;
    e->bb[12 + us] ^= to_b;
    e->board[to] = PC_NONE;

    e->bb[mpc] |= fr_b;
    e->bb[12 + us] |= fr_b;
    e->board[fr] = mpc;

    if (fl == FLAG_EP) {
        int cap_sq = us == 0 ? to - 8 : to + 8;
        uint64_t cb = 1ULL << cap_sq;
        int ep_pc = them * 6;
        e->bb[ep_pc] |= cb;
        e->bb[12 + them] |= cb;
        e->board[cap_sq] = ep_pc;
    } else if (cpc != PC_NONE) {
        e->bb[cpc] |= to_b;
        e->bb[12 + them] |= to_b;
        e->board[to] = cpc;
    }

    if (fl == FLAG_CASTLE) {
        int rfr = 0;
        int rto = 0;
        if (to == 6) { rfr = 7; rto = 5; }
        else if (to == 2) { rfr = 0; rto = 3; }
        else if (to == 62) { rfr = 63; rto = 61; }
        else { rfr = 56; rto = 59; }
        int rpc = us * 6 + 3;
        uint64_t rb = (1ULL << rfr) | (1ULL << rto);
        e->bb[rpc] ^= rb;
        e->bb[12 + us] ^= rb;
        e->board[rto] = PC_NONE;
        e->board[rfr] = rpc;
    }
}

static int score_move(const Tables *t, int mv, int tt_mv, int us) {
    if (mv == tt_mv && tt_mv != 0) return 1000000;
    int pr = mv_promo(mv);
    if (pr != 0) return 900000 + PIECE_VAL[pr];
    int cpc = mv_cpc(mv);
    int fl = mv_flag(mv);
    int mpc = mv_mpc(mv);
    int mtype = mpc >= 6 ? mpc - 6 : mpc;
    if (fl == FLAG_EP) return 100000 + 16 * 100 - 100;
    if (cpc != PC_NONE) {
        int ctype = cpc >= 6 ? cpc - 6 : cpc;
        return 100000 + 16 * PIECE_VAL[ctype] - PIECE_VAL[mtype];
    }
    int fr = mv_from(mv);
    int to = mv_to(mv);
    int pfr = us == 0 ? fr : (fr ^ 56);
    int pto = us == 0 ? to : (to ^ 56);
    return 1000 + (t->pst[mtype][pto] - t->pst[mtype][pfr]);
}

static int push_mv(Engine *e, const Tables *t, int base, int cnt, int mv, int tt_mv) {
    if (cnt < MOVES_PER_PLY) {
        e->mv_buf[base + cnt] = mv;
        e->sc_buf[base + cnt] = score_move(t, mv, tt_mv, e->side);
        return cnt + 1;
    }
    return cnt;
}

static int gen_moves(Engine *e, const Tables *t, int ply, int caps_only, int tt_mv) {
    int base = ply * MOVES_PER_PLY;
    int cnt = 0;
    int us = e->side;
    int them = us ^ 1;
    int pbase = us * 6;
    uint64_t own = e->bb[12 + us];
    uint64_t opp = e->bb[12 + them];
    uint64_t occ = own | opp;

    /* Pawns */
    uint64_t pawns = e->bb[pbase + 0];
    while (pawns != 0ULL) {
        int fr = lsb64(pawns);
        pawns &= (pawns - 1ULL);
        int r = fr >> 3;
        int to1 = us == 0 ? fr + 8 : fr - 8;
        int promo_rank = us == 0 ? 6 : 1;
        int start_rank = us == 0 ? 1 : 6;

        if ((occ & (1ULL << to1)) == 0ULL) {
            if (r == promo_rank) {
                cnt = push_mv(e, t, base, cnt, enc_mv(fr, to1, 4, FLAG_NORMAL, pbase, PC_NONE), tt_mv);
                cnt = push_mv(e, t, base, cnt, enc_mv(fr, to1, 3, FLAG_NORMAL, pbase, PC_NONE), tt_mv);
                cnt = push_mv(e, t, base, cnt, enc_mv(fr, to1, 2, FLAG_NORMAL, pbase, PC_NONE), tt_mv);
                cnt = push_mv(e, t, base, cnt, enc_mv(fr, to1, 1, FLAG_NORMAL, pbase, PC_NONE), tt_mv);
            } else if (!caps_only) {
                cnt = push_mv(e, t, base, cnt, enc_mv(fr, to1, 0, FLAG_NORMAL, pbase, PC_NONE), tt_mv);
                if (r == start_rank) {
                    int to2 = us == 0 ? fr + 16 : fr - 16;
                    if ((occ & (1ULL << to2)) == 0ULL) {
                        cnt = push_mv(e, t, base, cnt, enc_mv(fr, to2, 0, FLAG_DPUSH, pbase, PC_NONE), tt_mv);
                    }
                }
            }
        }

        uint64_t caps = t->pa[us][fr] & opp;
        while (caps != 0ULL) {
            int to = lsb64(caps);
            caps &= (caps - 1ULL);
            int cpc = e->board[to];
            if (r == promo_rank) {
                cnt = push_mv(e, t, base, cnt, enc_mv(fr, to, 4, FLAG_CAPTURE, pbase, cpc), tt_mv);
                cnt = push_mv(e, t, base, cnt, enc_mv(fr, to, 3, FLAG_CAPTURE, pbase, cpc), tt_mv);
                cnt = push_mv(e, t, base, cnt, enc_mv(fr, to, 2, FLAG_CAPTURE, pbase, cpc), tt_mv);
                cnt = push_mv(e, t, base, cnt, enc_mv(fr, to, 1, FLAG_CAPTURE, pbase, cpc), tt_mv);
            } else {
                cnt = push_mv(e, t, base, cnt, enc_mv(fr, to, 0, FLAG_CAPTURE, pbase, cpc), tt_mv);
            }
        }

        if (e->ep >= 0 && ((t->pa[us][fr] & (1ULL << e->ep)) != 0ULL)) {
            cnt = push_mv(e, t, base, cnt, enc_mv(fr, e->ep, 0, FLAG_EP, pbase, PC_NONE), tt_mv);
        }
    }

    /* Knights, Bishops, Rooks, Queens, King */
    for (int pt = 1; pt <= 5; pt++) {
        int mpc = pbase + pt;
        uint64_t pcs = e->bb[mpc];
        while (pcs != 0ULL) {
            int fr = lsb64(pcs);
            pcs &= (pcs - 1ULL);
            uint64_t att = 0ULL;
            if (pt == 1) att = t->kn[fr];
            else if (pt == 2) att = bishop_attacks(t, fr, occ);
            else if (pt == 3) att = rook_attacks(t, fr, occ);
            else if (pt == 4) att = bishop_attacks(t, fr, occ) | rook_attacks(t, fr, occ);
            else att = t->kg[fr];

            uint64_t targets = caps_only ? (att & opp) : (att & ~own);
            while (targets != 0ULL) {
                int to = lsb64(targets);
                targets &= (targets - 1ULL);
                int cpc = e->board[to];
                int fl = cpc != PC_NONE ? FLAG_CAPTURE : FLAG_NORMAL;
                cnt = push_mv(e, t, base, cnt, enc_mv(fr, to, 0, fl, mpc, cpc), tt_mv);
            }
        }
    }

    /* Castling */
    if (!caps_only) {
        if (us == 0) {
            if ((e->castle & 1) != 0 && (occ & ((1ULL << 5) | (1ULL << 6))) == 0ULL &&
                !is_sq_attacked(e, t, 4, 1) && !is_sq_attacked(e, t, 5, 1) &&
                !is_sq_attacked(e, t, 6, 1)) {
                cnt = push_mv(e, t, base, cnt, enc_mv(4, 6, 0, FLAG_CASTLE, 5, PC_NONE), tt_mv);
            }
            if ((e->castle & 2) != 0 && (occ & ((1ULL << 1) | (1ULL << 2) | (1ULL << 3))) == 0ULL &&
                !is_sq_attacked(e, t, 4, 1) && !is_sq_attacked(e, t, 3, 1) &&
                !is_sq_attacked(e, t, 2, 1)) {
                cnt = push_mv(e, t, base, cnt, enc_mv(4, 2, 0, FLAG_CASTLE, 5, PC_NONE), tt_mv);
            }
        } else {
            if ((e->castle & 4) != 0 && (occ & ((1ULL << 61) | (1ULL << 62))) == 0ULL &&
                !is_sq_attacked(e, t, 60, 0) && !is_sq_attacked(e, t, 61, 0) &&
                !is_sq_attacked(e, t, 62, 0)) {
                cnt = push_mv(e, t, base, cnt, enc_mv(60, 62, 0, FLAG_CASTLE, 11, PC_NONE), tt_mv);
            }
            if ((e->castle & 8) != 0 && (occ & ((1ULL << 57) | (1ULL << 58) | (1ULL << 59))) == 0ULL &&
                !is_sq_attacked(e, t, 60, 0) && !is_sq_attacked(e, t, 59, 0) &&
                !is_sq_attacked(e, t, 58, 0)) {
                cnt = push_mv(e, t, base, cnt, enc_mv(60, 58, 0, FLAG_CASTLE, 11, PC_NONE), tt_mv);
            }
        }
    }

    return cnt;
}

static void pick_best(Engine *e, int base, int start, int cnt) {
    int best_i = start;
    int best_s = e->sc_buf[base + start];
    for (int j = start + 1; j < cnt; j++) {
        if (e->sc_buf[base + j] > best_s) {
            best_s = e->sc_buf[base + j];
            best_i = j;
        }
    }
    if (best_i != start) {
        int tm = e->mv_buf[base + start];
        int ts = e->sc_buf[base + start];
        e->mv_buf[base + start] = e->mv_buf[base + best_i];
        e->sc_buf[base + start] = e->sc_buf[base + best_i];
        e->mv_buf[base + best_i] = tm;
        e->sc_buf[base + best_i] = ts;
    }
}

static int evaluate(const Engine *e, const Tables *t) {
    int score = 0;
    uint64_t occ = e->bb[12] | e->bb[13];
    for (int pt = 0; pt < 6; pt++) {
        uint64_t w = e->bb[pt];
        while (w != 0ULL) {
            int sq = lsb64(w);
            w &= (w - 1ULL);
            score += PIECE_VAL[pt] + t->pst[pt][sq];
            if (pt == 1) score += popcnt64(t->kn[sq] & ~e->bb[12]) * 3;
            else if (pt == 2) score += popcnt64(bishop_attacks(t, sq, occ) & ~e->bb[12]) * 4;
            else if (pt == 3) score += popcnt64(rook_attacks(t, sq, occ) & ~e->bb[12]) * 2;
        }
        uint64_t b = e->bb[6 + pt];
        while (b != 0ULL) {
            int sq = lsb64(b);
            b &= (b - 1ULL);
            score -= PIECE_VAL[pt] + t->pst[pt][sq ^ 56];
            if (pt == 1) score -= popcnt64(t->kn[sq] & ~e->bb[13]) * 3;
            else if (pt == 2) score -= popcnt64(bishop_attacks(t, sq, occ) & ~e->bb[13]) * 4;
            else if (pt == 3) score -= popcnt64(rook_attacks(t, sq, occ) & ~e->bb[13]) * 2;
        }
    }
    if (popcnt64(e->bb[2]) >= 2) score += 30;
    if (popcnt64(e->bb[8]) >= 2) score -= 30;
    return e->side == 0 ? score : -score;
}

static int quiesce(Engine *e, const Tables *t, int alpha, int beta, int ply, int qply) {
    e->qnodes++;
    int stand = evaluate(e, t);
    if (stand >= beta) return beta;
    if (stand > alpha) alpha = stand;
    if (ply >= MAX_PLY - 1 || qply >= Q_MAX_PLY) return alpha;

    int cnt = gen_moves(e, t, ply, 1, 0);
    int base = ply * MOVES_PER_PLY;
    int us = e->side;
    for (int i = 0; i < cnt; i++) {
        pick_best(e, base, i, cnt);
        int mv = e->mv_buf[base + i];
        Undo u = make_move(e, t, mv);
        uint64_t kbb = e->bb[us * 6 + 5];
        int legal = (kbb != 0ULL) && !is_sq_attacked(e, t, lsb64(kbb), us ^ 1);
        int sc = -INF_SCORE;
        if (legal) {
            sc = -quiesce(e, t, -beta, -alpha, ply + 1, qply + 1);
        }
        unmake_move(e, mv, u);
        if (legal) {
            if (sc >= beta) return beta;
            if (sc > alpha) alpha = sc;
        }
    }
    return alpha;
}

static int alpha_beta(Engine *e, const Tables *t, int depth, int alpha, int beta, int ply, int *out_mv) {
    e->nodes++;
    if (depth <= 0 || ply >= MAX_PLY - 1) {
        if (out_mv != NULL) *out_mv = 0;
        return quiesce(e, t, alpha, beta, ply, 0);
    }

    int alpha_orig = alpha;
    int idx = (int)(e->zhash & TT_MASK);
    uint32_t khi = (uint32_t)(e->zhash >> 32);
    uint32_t klo = (uint32_t)(e->zhash & 0xffffffffULL);
    int tt_mv = 0;

    if (e->tt_val[idx] != 0 && e->tt_khi[idx] == khi && e->tt_klo[idx] == klo) {
        e->tt_hits++;
        int64_t packed = e->tt_val[idx];
        int flag = (int)(packed & 3);
        int tdepth = (int)((packed >> 2) & 63);
        int tscore = (int)(packed >> 8) - 40000;
        tt_mv = e->tt_mv[idx];
        if (tdepth >= depth && ply > 0) {
            if (flag == TT_EXACT) {
                e->tt_cuts++;
                if (out_mv != NULL) *out_mv = tt_mv;
                return tscore;
            }
            if (flag == TT_LOWER && tscore > alpha) alpha = tscore;
            else if (flag == TT_UPPER && tscore < beta) beta = tscore;
            if (alpha >= beta) {
                e->tt_cuts++;
                if (out_mv != NULL) *out_mv = tt_mv;
                return tscore;
            }
        }
    }

    int cnt = gen_moves(e, t, ply, 0, tt_mv);
    int base = ply * MOVES_PER_PLY;
    int us = e->side;
    int legal_cnt = 0;
    int best_score = -INF_SCORE;
    int best_mv = 0;

    for (int i = 0; i < cnt; i++) {
        pick_best(e, base, i, cnt);
        int mv = e->mv_buf[base + i];
        Undo u = make_move(e, t, mv);
        uint64_t kbb = e->bb[us * 6 + 5];
        int legal = (kbb != 0ULL) && !is_sq_attacked(e, t, lsb64(kbb), us ^ 1);
        int sc = -INF_SCORE;
        if (legal) {
            legal_cnt++;
            sc = -alpha_beta(e, t, depth - 1, -beta, -alpha, ply + 1, NULL);
        }
        unmake_move(e, mv, u);
        if (legal) {
            if (sc > best_score) {
                best_score = sc;
                best_mv = mv;
            }
            if (sc > alpha) alpha = sc;
            if (alpha >= beta) break;
        }
    }

    if (legal_cnt == 0) {
        uint64_t kbb = e->bb[us * 6 + 5];
        int in_chk = (kbb != 0ULL) && is_sq_attacked(e, t, lsb64(kbb), us ^ 1);
        if (out_mv != NULL) *out_mv = 0;
        return in_chk ? (-MATE_SCORE + ply) : 0;
    }

    int flag = TT_EXACT;
    if (best_score <= alpha_orig) flag = TT_UPPER;
    else if (best_score >= beta) flag = TT_LOWER;

    e->tt_khi[idx] = khi;
    e->tt_klo[idx] = klo;
    e->tt_val[idx] = ((int64_t)(best_score + 40000) << 8) | ((int64_t)(depth & 63) << 2) | (int64_t)flag;
    e->tt_mv[idx] = best_mv;

    if (out_mv != NULL) *out_mv = best_mv;
    return best_score;
}

static int count_legal_root(Engine *e, const Tables *t) {
    int cnt = gen_moves(e, t, 0, 0, 0);
    int us = e->side;
    int legal = 0;
    for (int i = 0; i < cnt; i++) {
        int mv = e->mv_buf[i];
        Undo u = make_move(e, t, mv);
        uint64_t kbb = e->bb[us * 6 + 5];
        if (kbb != 0ULL && !is_sq_attacked(e, t, lsb64(kbb), us ^ 1)) {
            legal++;
        }
        unmake_move(e, mv, u);
    }
    return legal;
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (s == NULL || s[0] == '\0') return def_val;
    int64_t acc = 0;
    for (size_t i = 0; s[i] != '\0'; i++) {
        unsigned char c = (unsigned char)s[i];
        if (c < '0' || c > '9') return def_val;
        int64_t next = acc * 10 + (int64_t)(c - '0');
        if (next > 1000000) return def_val;
        acc = next;
    }
    return acc > 0 ? acc : def_val;
}

static int64_t parse_cli_scale(int argc, char **argv) {
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            return parse_pos_int(argv[i + 1], 1);
        }
        if (argv[i][0] != '-') {
            return parse_pos_int(argv[i], 1);
        }
    }
    return 1;
}

int main(int argc, char **argv) {
    int64_t scale = parse_cli_scale(argc, argv);
    Tables *tables = (Tables *)malloc(sizeof(Tables));
    Engine *eng = (Engine *)malloc(sizeof(Engine));
    if (tables == NULL || eng == NULL) {
        free(tables);
        free(eng);
        return 1;
    }
    init_tables(tables);

    Hash64 h = {3421674724U, 2216829733U};
    int64_t tot_nodes = 0;
    int64_t tot_qnodes = 0;
    int64_t tot_tt_hits = 0;
    int64_t tot_tt_cuts = 0;
    int64_t tot_legal = 0;
    int64_t tot_score = 0;
    int64_t tot_ok = 0;
    int64_t total_pos = scale * NUM_POSITIONS;

    for (int64_t rep = 0; rep < scale; rep++) {
        for (int p = 0; p < NUM_POSITIONS; p++) {
            clear_tt(eng);
            load_fen(eng, tables, TACTICAL_FENS[p]);
            eng->nodes = 0;
            eng->qnodes = 0;
            eng->tt_hits = 0;
            eng->tt_cuts = 0;

            int legal = count_legal_root(eng, tables);
            uint64_t z0 = eng->zhash;
            int best_mv = 0;
            int best_sc = 0;
            for (int d = 1; d <= BASE_DEPTH; d++) {
                best_sc = alpha_beta(eng, tables, d, -INF_SCORE, INF_SCORE, 0, &best_mv);
            }

            int ok = (legal > 0 && best_mv != 0 && eng->zhash == z0) ? 1 : 0;
            tot_ok += ok;
            tot_nodes += eng->nodes;
            tot_qnodes += eng->qnodes;
            tot_tt_hits += eng->tt_hits;
            tot_tt_cuts += eng->tt_cuts;
            tot_legal += legal;
            tot_score += best_sc;

            h = fnv_step(h, legal);
            h = fnv_step(h, best_mv);
            h = fnv_step(h, best_sc);
            h = fnv_step(h, eng->nodes);
            h = fnv_step(h, eng->qnodes);
            h = fnv_step(h, eng->tt_hits);
            h = fnv_step(h, eng->tt_cuts);
            h = fnv_step(h, (int64_t)(z0 & 0xffffffffULL));
            h = fnv_step(h, (int64_t)(z0 >> 32));
        }
    }

    printf(
        "search_chess_alpha_beta_tt_eval scale=%" PRId64 " positions=%" PRId64
        " depth=%d legal_moves=%" PRId64 " nodes=%" PRId64 " qnodes=%" PRId64
        " tt_hits=%" PRId64 " tt_cuts=%" PRId64 " score_sum=%" PRId64
        " verify_ok=%" PRId64 "/%" PRId64 " checksum=%08" PRIx32 "%08" PRIx32 "\n",
        scale,
        total_pos,
        BASE_DEPTH,
        tot_legal,
        tot_nodes,
        tot_qnodes,
        tot_tt_hits,
        tot_tt_cuts,
        tot_score,
        tot_ok,
        total_pos,
        h.hi,
        h.lo
    );

    free(eng);
    free(tables);
    return tot_ok == total_pos ? 0 : 1;
}
