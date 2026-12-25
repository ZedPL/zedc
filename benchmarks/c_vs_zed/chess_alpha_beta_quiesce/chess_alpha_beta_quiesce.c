/*
 * Deterministic 64-square chess alpha-beta pruning + quiescence search +
 * MVV-LVA move ordering + Zobrist transposition table across 6 standard
 * tactical positions (1x and 8x node budgets).
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    MAX_PLY = 32,
    MAX_QDEPTH = 12,
    MAX_DEPTH = 14,
    BUF_STRIDE = 256,
    BASE_BUDGET = 25000,
    TT_SIZE = 16384,
    TT_MASK = 16383,
    TT_NONE = 0,
    TT_EXACT = 1,
    TT_LOWER = 2,
    TT_UPPER = 3,
    INF_SCORE = 35000,
    MATE_SCORE = 30000,
    MATE_THRESH = 29000,
    ZOB_LEN = 858,
    NUM_POS = 6
};

static const int64_t M32 = 4294967295LL;

static const int PVAL[7] = {0, 100, 320, 330, 500, 900, 20000};
static const int MVV_VAL[7] = {0, 10, 30, 32, 50, 90, 100};

static const int KN_DR[8] = {-2, -2, -1, -1, 1, 1, 2, 2};
static const int KN_DF[8] = {-1, 1, -2, 2, -2, 2, -1, 1};
static const int KG_DR[8] = {-1, -1, -1, 0, 0, 1, 1, 1};
static const int KG_DF[8] = {-1, 0, 1, -1, 1, -1, 0, 1};
static const int BI_DR[4] = {-1, -1, 1, 1};
static const int BI_DF[4] = {-1, 1, -1, 1};
static const int RK_DR[4] = {-1, 1, 0, 0};
static const int RK_DF[4] = {0, 0, -1, 1};
static const int PROMOS[4] = {5, 4, 3, 2};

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

/* Piece-square tables indexed by (ptype - 1) * 64 + sq (a1=0..h8=63, White perspective) */
static const int PST[384] = {
    /* Pawn */
     0,  0,  0,  0,  0,  0,  0,  0,
     5, 10, 10,-20,-20, 10, 10,  5,
     5, -5,-10,  0,  0,-10, -5,  5,
     0,  0,  0, 20, 20,  0,  0,  0,
     5,  5, 10, 25, 25, 10,  5,  5,
    10, 10, 20, 30, 30, 20, 10, 10,
    50, 50, 50, 50, 50, 50, 50, 50,
     0,  0,  0,  0,  0,  0,  0,  0,
    /* Knight */
   -50,-40,-30,-30,-30,-30,-40,-50,
   -40,-20,  0,  5,  5,  0,-20,-40,
   -30,  5, 10, 15, 15, 10,  5,-30,
   -30,  0, 15, 20, 20, 15,  0,-30,
   -30,  5, 15, 20, 20, 15,  5,-30,
   -30,  0, 10, 15, 15, 10,  0,-30,
   -40,-20,  0,  0,  0,  0,-20,-40,
   -50,-40,-30,-30,-30,-30,-40,-50,
    /* Bishop */
   -20,-10,-10,-10,-10,-10,-10,-20,
   -10,  5,  0,  0,  0,  0,  5,-10,
   -10, 10, 10, 10, 10, 10, 10,-10,
   -10,  0, 10, 10, 10, 10,  0,-10,
   -10,  5,  5, 10, 10,  5,  5,-10,
   -10,  0,  5, 10, 10,  5,  0,-10,
   -10,  0,  0,  0,  0,  0,  0,-10,
   -20,-10,-10,-10,-10,-10,-10,-20,
    /* Rook */
     0,  0,  0,  5,  5,  0,  0,  0,
    -5,  0,  0,  0,  0,  0,  0, -5,
    -5,  0,  0,  0,  0,  0,  0, -5,
    -5,  0,  0,  0,  0,  0,  0, -5,
    -5,  0,  0,  0,  0,  0,  0, -5,
    -5,  0,  0,  0,  0,  0,  0, -5,
     5, 10, 10, 10, 10, 10, 10,  5,
     0,  0,  0,  0,  0,  0,  0,  0,
    /* Queen */
   -20,-10,-10, -5, -5,-10,-10,-20,
   -10,  0,  5,  0,  0,  0,  0,-10,
   -10,  5,  5,  5,  5,  5,  0,-10,
     0,  0,  5,  5,  5,  5,  0, -5,
    -5,  0,  5,  5,  5,  5,  0, -5,
   -10,  0,  5,  5,  5,  5,  0,-10,
   -10,  0,  0,  0,  0,  0,  0,-10,
   -20,-10,-10, -5, -5,-10,-10,-20,
    /* King */
    20, 30, 10,  0,  0, 10, 30, 20,
    20, 20,  0,  0,  0,  0, 20, 20,
   -10,-20,-20,-20,-20,-20,-20,-10,
   -20,-30,-30,-40,-40,-30,-30,-20,
   -30,-40,-40,-50,-50,-40,-40,-30,
   -30,-40,-40,-50,-50,-40,-40,-30,
   -30,-40,-40,-50,-50,-40,-40,-30,
   -30,-40,-40,-50,-50,-40,-40,-30
};

static const char *FENS[NUM_POS] = {
    "r3k2r/p1ppqpb1/bn2pnp1/3PN3/1p2P3/2N2Q1p/PPPBBPPP/R3K2R w KQkq - 0 1",
    "2rr3k/pp3pp1/1nnqbN1p/3pN3/2pP4/2P3Q1/PPB4P/R4RK1 w - - 0 1",
    "8/7p/5k2/5p2/p1p2P2/Pr1pPK2/1P1R3P/8 b - - 0 1",
    "r1bq2rk/pp3pbp/2p1p1pQ/7P/3P4/2PB1N2/PP3PPR/2KR4 w - - 0 1",
    "r2q1rk1/ppp2ppp/2n1bn2/2b1p3/3pP3/3P1NP1/PPP1NPBP/R1BQ1RK1 b - - 0 1",
    "8/2p5/3p4/KP5r/1R3p1k/8/4P1P1/8 w - - 0 1"
};

typedef struct {
    int64_t hi;
    int64_t lo;
} U64;

typedef struct {
    int64_t sq[64];
    int64_t side;
    int64_t castle;
    int64_t ep;
    int64_t wk_sq;
    int64_t bk_sq;
    int64_t hash_hi;
    int64_t hash_lo;
} Board;

typedef struct {
    int64_t mv;
    int64_t moved;
    int64_t captured;
    int64_t castle;
    int64_t ep;
    int64_t wk_sq;
    int64_t bk_sq;
    int64_t hash_hi;
    int64_t hash_lo;
} Undo;

typedef struct {
    Board bd;
    int64_t zob_hi[ZOB_LEN];
    int64_t zob_lo[ZOB_LEN];
    int64_t mb[MAX_PLY * BUF_STRIDE];
    int64_t sb[MAX_PLY * BUF_STRIDE];
    int64_t tt_key_hi[TT_SIZE];
    int64_t tt_key_lo[TT_SIZE];
    int64_t tt_depth[TT_SIZE];
    int64_t tt_flag[TT_SIZE];
    int64_t tt_score[TT_SIZE];
    int64_t tt_move[TT_SIZE];
    int64_t nodes;
    int64_t qnodes;
    int64_t tt_probes;
    int64_t tt_hits;
    int64_t tt_cutoffs;
    int64_t pos_nodes;
    int64_t budget;
    int64_t aborted;
    int64_t root_best;
} State;

static U64 u64_shl(U64 x, int k) {
    int64_t hi0 = x.hi & M32;
    int64_t lo0 = x.lo & M32;
    U64 r;
    r.hi = ((hi0 << k) | (lo0 >> (32 - k))) & M32;
    r.lo = (lo0 << k) & M32;
    return r;
}

static U64 u64_shr(U64 x, int k) {
    int64_t hi0 = x.hi & M32;
    int64_t lo0 = x.lo & M32;
    U64 r;
    r.hi = hi0 >> k;
    r.lo = ((lo0 >> k) | (hi0 << (32 - k))) & M32;
    return r;
}

static U64 u64_xor(U64 a, U64 b) {
    U64 r;
    r.hi = a.hi ^ b.hi;
    r.lo = a.lo ^ b.lo;
    return r;
}

static U64 xorshift64(U64 x) {
    U64 x1 = u64_xor(x, u64_shl(x, 13));
    U64 x2 = u64_xor(x1, u64_shr(x1, 7));
    return u64_xor(x2, u64_shl(x2, 17));
}

static U64 fnv_byte(U64 h, int64_t b) {
    int64_t lo = (h.lo & M32) ^ (b & 255LL);
    int64_t hi = h.hi & M32;
    int64_t lo_p = lo * 435LL;
    int64_t nlo = lo_p & M32;
    int64_t carry = lo_p >> 32;
    int64_t nhi = (hi * 435LL + lo * 256LL + carry) & M32;
    U64 r = {nhi, nlo};
    return r;
}

static U64 fnv_i64(U64 h, int64_t v) {
    for (int i = 0; i < 8; i++) {
        h = fnv_byte(h, (v >> (i * 8)) & 255LL);
    }
    return h;
}

static void fnv_hex(U64 h, char out[17]) {
    static const char HEX[] = "0123456789abcdef";
    for (int i = 0; i < 8; i++) {
        out[i] = HEX[(h.hi >> (28 - i * 4)) & 15];
        out[8 + i] = HEX[(h.lo >> (28 - i * 4)) & 15];
    }
    out[16] = '\0';
}

static void init_zobrist(State *st) {
    U64 rng = {2654435769LL, 2135587861LL};
    for (int i = 0; i < ZOB_LEN; i++) {
        rng = xorshift64(rng);
        st->zob_hi[i] = rng.hi;
        st->zob_lo[i] = rng.lo;
    }
}

static void clear_tt(State *st) {
    for (int i = 0; i < TT_SIZE; i++) {
        st->tt_key_hi[i] = 0;
        st->tt_key_lo[i] = 0;
        st->tt_depth[i] = -1;
        st->tt_flag[i] = TT_NONE;
        st->tt_score[i] = 0;
        st->tt_move[i] = 0;
    }
}

static int64_t ptype_of(int64_t p) {
    return p > 6 ? p - 6 : p;
}

static int64_t is_color(int64_t p, int64_t side) {
    if (side == 0) return p >= 1 && p <= 6;
    return p >= 7 && p <= 12;
}

static int64_t enc_move(int64_t f, int64_t t, int64_t pr, int64_t fl, int64_t cap) {
    return f | (t << 6) | (pr << 12) | (fl << 16) | (cap << 20);
}

static int64_t pst_val(int64_t p, int64_t sq) {
    if (p == 0) return 0;
    if (p <= 6) return PST[(p - 1) * 64 + sq];
    return PST[(p - 7) * 64 + (sq ^ 56)];
}

static void compute_hash(State *st) {
    int64_t hi = 0;
    int64_t lo = 0;
    for (int s = 0; s < 64; s++) {
        int64_t p = st->bd.sq[s];
        if (p != 0) {
            int64_t idx = p * 64 + s;
            hi ^= st->zob_hi[idx];
            lo ^= st->zob_lo[idx];
        }
    }
    hi ^= st->zob_hi[832 + st->bd.castle];
    lo ^= st->zob_lo[832 + st->bd.castle];
    int64_t epf = st->bd.ep >= 0 ? (st->bd.ep & 7) : 8;
    hi ^= st->zob_hi[848 + epf];
    lo ^= st->zob_lo[848 + epf];
    if (st->bd.side == 1) {
        hi ^= st->zob_hi[857];
        lo ^= st->zob_lo[857];
    }
    st->bd.hash_hi = hi;
    st->bd.hash_lo = lo;
}

static int64_t fen_piece(char c) {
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

static void load_fen(State *st, const char *fen) {
    for (int i = 0; i < 64; i++) st->bd.sq[i] = 0;
    st->bd.side = 0;
    st->bd.castle = 0;
    st->bd.ep = -1;
    st->bd.wk_sq = 4;
    st->bd.bk_sq = 60;
    int rank = 7;
    int file = 0;
    int idx = 0;
    int n = (int)strlen(fen);
    while (idx < n && fen[idx] != ' ') {
        char c = fen[idx++];
        if (c == '/') {
            rank--;
            file = 0;
        } else if (c >= '1' && c <= '8') {
            file += (c - '0');
        } else {
            int64_t p = fen_piece(c);
            int s = rank * 8 + file;
            st->bd.sq[s] = p;
            if (p == 6) st->bd.wk_sq = s;
            if (p == 12) st->bd.bk_sq = s;
            file++;
        }
    }
    if (idx < n && fen[idx] == ' ') idx++;
    if (idx < n) {
        st->bd.side = (fen[idx] == 'b') ? 1 : 0;
        idx++;
    }
    if (idx < n && fen[idx] == ' ') idx++;
    while (idx < n && fen[idx] != ' ') {
        char c = fen[idx++];
        if (c == 'K') st->bd.castle |= 1;
        else if (c == 'Q') st->bd.castle |= 2;
        else if (c == 'k') st->bd.castle |= 4;
        else if (c == 'q') st->bd.castle |= 8;
    }
    if (idx < n && fen[idx] == ' ') idx++;
    if (idx + 1 < n && fen[idx] >= 'a' && fen[idx] <= 'h' &&
        fen[idx + 1] >= '1' && fen[idx + 1] <= '8') {
        st->bd.ep = (fen[idx + 1] - '1') * 8 + (fen[idx] - 'a');
    }
    compute_hash(st);
}

static int is_attacked(const Board *bd, int64_t sq, int64_t by_side) {
    int64_t r = sq >> 3;
    int64_t f = sq & 7;
    int64_t base = by_side * 6;
    int64_t pr = (by_side == 0) ? (r - 1) : (r + 1);
    if (pr >= 0 && pr < 8) {
        if (f > 0 && bd->sq[pr * 8 + f - 1] == base + 1) return 1;
        if (f < 7 && bd->sq[pr * 8 + f + 1] == base + 1) return 1;
    }
    for (int k = 0; k < 8; k++) {
        int64_t nr = r + KN_DR[k];
        int64_t nf = f + KN_DF[k];
        if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8 && bd->sq[nr * 8 + nf] == base + 2) {
            return 1;
        }
    }
    for (int k = 0; k < 8; k++) {
        int64_t nr = r + KG_DR[k];
        int64_t nf = f + KG_DF[k];
        if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8 && bd->sq[nr * 8 + nf] == base + 6) {
            return 1;
        }
    }
    for (int d = 0; d < 4; d++) {
        int64_t nr = r + BI_DR[d];
        int64_t nf = f + BI_DF[d];
        while (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
            int64_t p = bd->sq[nr * 8 + nf];
            if (p != 0) {
                if (p == base + 3 || p == base + 5) return 1;
                break;
            }
            nr += BI_DR[d];
            nf += BI_DF[d];
        }
    }
    for (int d = 0; d < 4; d++) {
        int64_t nr = r + RK_DR[d];
        int64_t nf = f + RK_DF[d];
        while (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
            int64_t p = bd->sq[nr * 8 + nf];
            if (p != 0) {
                if (p == base + 4 || p == base + 5) return 1;
                break;
            }
            nr += RK_DR[d];
            nf += RK_DF[d];
        }
    }
    return 0;
}

static int64_t evaluate(const Board *bd) {
    int64_t sc = 0;
    int64_t wb = 0;
    int64_t bb = 0;
    for (int s = 0; s < 64; s++) {
        int64_t p = bd->sq[s];
        if (p != 0) {
            if (p <= 6) {
                sc += PVAL[p] + PST[(p - 1) * 64 + s];
                if (p == 3) wb++;
            } else {
                sc -= PVAL[p - 6] + PST[(p - 7) * 64 + (s ^ 56)];
                if (p == 9) bb++;
            }
        }
    }
    if (wb >= 2) sc += 30;
    if (bb >= 2) sc -= 30;
    return bd->side == 0 ? sc : -sc;
}

static Undo make_move(State *st, int64_t mv) {
    Board *bd = &st->bd;
    int64_t f = mv & 63;
    int64_t t = (mv >> 6) & 63;
    int64_t pr = (mv >> 12) & 15;
    int64_t fl = (mv >> 16) & 15;
    int64_t cap = (mv >> 20) & 15;
    int64_t moved = bd->sq[f];

    Undo u;
    u.mv = mv;
    u.moved = moved;
    u.captured = cap;
    u.castle = bd->castle;
    u.ep = bd->ep;
    u.wk_sq = bd->wk_sq;
    u.bk_sq = bd->bk_sq;
    u.hash_hi = bd->hash_hi;
    u.hash_lo = bd->hash_lo;

    int64_t hi = bd->hash_hi;
    int64_t lo = bd->hash_lo;
    hi ^= st->zob_hi[832 + bd->castle];
    lo ^= st->zob_lo[832 + bd->castle];
    int64_t old_epf = bd->ep >= 0 ? (bd->ep & 7) : 8;
    hi ^= st->zob_hi[848 + old_epf];
    lo ^= st->zob_lo[848 + old_epf];
    hi ^= st->zob_hi[857];
    lo ^= st->zob_lo[857];

    int64_t placed = pr != 0 ? (bd->side == 0 ? pr : pr + 6) : moved;
    hi ^= st->zob_hi[moved * 64 + f];
    lo ^= st->zob_lo[moved * 64 + f];
    if ((fl & 2) != 0) {
        int64_t ep_sq = bd->side == 0 ? (t - 8) : (t + 8);
        int64_t ep_p = bd->sq[ep_sq];
        bd->sq[ep_sq] = 0;
        hi ^= st->zob_hi[ep_p * 64 + ep_sq];
        lo ^= st->zob_lo[ep_p * 64 + ep_sq];
    } else if (cap != 0) {
        hi ^= st->zob_hi[cap * 64 + t];
        lo ^= st->zob_lo[cap * 64 + t];
    }
    bd->sq[f] = 0;
    bd->sq[t] = placed;
    hi ^= st->zob_hi[placed * 64 + t];
    lo ^= st->zob_lo[placed * 64 + t];

    if ((fl & 4) != 0) {
        int64_t rf = 0, rt = 0, rp = 0;
        if (t == 6) { rf = 7; rt = 5; rp = 4; }
        else if (t == 2) { rf = 0; rt = 3; rp = 4; }
        else if (t == 62) { rf = 63; rt = 61; rp = 10; }
        else { rf = 56; rt = 59; rp = 10; }
        bd->sq[rf] = 0;
        bd->sq[rt] = rp;
        hi ^= st->zob_hi[rp * 64 + rf] ^ st->zob_hi[rp * 64 + rt];
        lo ^= st->zob_lo[rp * 64 + rf] ^ st->zob_lo[rp * 64 + rt];
    }

    if (moved == 6) bd->wk_sq = t;
    else if (moved == 12) bd->bk_sq = t;

    bd->castle = bd->castle & CASTLE_MASK[f] & CASTLE_MASK[t];
    bd->ep = ((fl & 8) != 0) ? ((f + t) >> 1) : -1;
    bd->side = 1 - bd->side;

    hi ^= st->zob_hi[832 + bd->castle];
    lo ^= st->zob_lo[832 + bd->castle];
    int64_t new_epf = bd->ep >= 0 ? (bd->ep & 7) : 8;
    hi ^= st->zob_hi[848 + new_epf];
    lo ^= st->zob_lo[848 + new_epf];
    bd->hash_hi = hi;
    bd->hash_lo = lo;
    return u;
}

static void unmake_move(State *st, Undo u) {
    Board *bd = &st->bd;
    int64_t f = u.mv & 63;
    int64_t t = (u.mv >> 6) & 63;
    int64_t fl = (u.mv >> 16) & 15;
    bd->side = 1 - bd->side;
    bd->castle = u.castle;
    bd->ep = u.ep;
    bd->wk_sq = u.wk_sq;
    bd->bk_sq = u.bk_sq;
    bd->hash_hi = u.hash_hi;
    bd->hash_lo = u.hash_lo;
    bd->sq[f] = u.moved;
    if ((fl & 2) != 0) {
        int64_t ep_sq = bd->side == 0 ? (t - 8) : (t + 8);
        bd->sq[t] = 0;
        bd->sq[ep_sq] = u.captured;
    } else {
        bd->sq[t] = u.captured;
    }
    if ((fl & 4) != 0) {
        if (t == 6) { bd->sq[7] = 4; bd->sq[5] = 0; }
        else if (t == 2) { bd->sq[0] = 4; bd->sq[3] = 0; }
        else if (t == 62) { bd->sq[63] = 10; bd->sq[61] = 0; }
        else { bd->sq[56] = 10; bd->sq[59] = 0; }
    }
}

static int64_t add_pawn_moves(
    State *st, int64_t base, int64_t cnt, int64_t s, int64_t caps_only
) {
    const Board *bd = &st->bd;
    int64_t side = bd->side;
    int64_t opp = 1 - side;
    int64_t r = s >> 3;
    int64_t f = s & 7;
    int64_t dir = side == 0 ? 1 : -1;
    int64_t start_r = side == 0 ? 1 : 6;
    int64_t promo_r = side == 0 ? 6 : 1;
    int64_t nr = r + dir;
    if (nr < 0 || nr >= 8) return cnt;

    /* Forward pushes */
    int64_t fwd = nr * 8 + f;
    if (bd->sq[fwd] == 0) {
        if (r == promo_r) {
            if (caps_only) {
                st->mb[base + cnt++] = enc_move(s, fwd, 5, 0, 0);
            } else {
                for (int pi = 0; pi < 4; pi++) {
                    st->mb[base + cnt++] = enc_move(s, fwd, PROMOS[pi], 0, 0);
                }
            }
        } else if (!caps_only) {
            st->mb[base + cnt++] = enc_move(s, fwd, 0, 0, 0);
            if (r == start_r) {
                int64_t fwd2 = (r + dir * 2) * 8 + f;
                if (bd->sq[fwd2] == 0) {
                    st->mb[base + cnt++] = enc_move(s, fwd2, 0, 8, 0);
                }
            }
        }
    }
    /* Diagonal captures + en passant */
    for (int df = -1; df <= 1; df += 2) {
        int64_t nf = f + df;
        if (nf >= 0 && nf < 8) {
            int64_t t = nr * 8 + nf;
            int64_t tp = bd->sq[t];
            if (is_color(tp, opp)) {
                if (r == promo_r) {
                    if (caps_only) {
                        st->mb[base + cnt++] = enc_move(s, t, 5, 1, tp);
                    } else {
                        for (int pi = 0; pi < 4; pi++) {
                            st->mb[base + cnt++] = enc_move(s, t, PROMOS[pi], 1, tp);
                        }
                    }
                } else {
                    st->mb[base + cnt++] = enc_move(s, t, 0, 1, tp);
                }
            } else if (t == bd->ep) {
                int64_t ep_cap = side == 0 ? 7 : 1;
                st->mb[base + cnt++] = enc_move(s, t, 0, 3, ep_cap);
            }
        }
    }
    return cnt;
}

static int64_t add_step_moves(
    State *st, int64_t base, int64_t cnt, int64_t s,
    const int *drs, const int *dfs, int64_t caps_only
) {
    const Board *bd = &st->bd;
    int64_t side = bd->side;
    int64_t opp = 1 - side;
    int64_t r = s >> 3;
    int64_t f = s & 7;
    for (int k = 0; k < 8; k++) {
        int64_t nr = r + drs[k];
        int64_t nf = f + dfs[k];
        if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
            int64_t t = nr * 8 + nf;
            int64_t tp = bd->sq[t];
            if (tp == 0) {
                if (!caps_only) st->mb[base + cnt++] = enc_move(s, t, 0, 0, 0);
            } else if (is_color(tp, opp)) {
                st->mb[base + cnt++] = enc_move(s, t, 0, 1, tp);
            }
        }
    }
    return cnt;
}

static int64_t add_slide_moves(
    State *st, int64_t base, int64_t cnt, int64_t s,
    const int *drs, const int *dfs, int64_t caps_only
) {
    const Board *bd = &st->bd;
    int64_t opp = 1 - bd->side;
    int64_t r = s >> 3;
    int64_t f = s & 7;
    for (int d = 0; d < 4; d++) {
        int64_t nr = r + drs[d];
        int64_t nf = f + dfs[d];
        while (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
            int64_t t = nr * 8 + nf;
            int64_t tp = bd->sq[t];
            if (tp == 0) {
                if (!caps_only) st->mb[base + cnt++] = enc_move(s, t, 0, 0, 0);
                nr += drs[d];
                nf += dfs[d];
            } else {
                if (is_color(tp, opp)) {
                    st->mb[base + cnt++] = enc_move(s, t, 0, 1, tp);
                }
                break;
            }
        }
    }
    return cnt;
}

static int64_t gen_moves(State *st, int64_t ply, int64_t caps_only) {
    const Board *bd = &st->bd;
    int64_t side = bd->side;
    int64_t opp = 1 - side;
    int64_t base = ply * BUF_STRIDE;
    int64_t cnt = 0;
    for (int s = 0; s < 64; s++) {
        int64_t p = bd->sq[s];
        if (is_color(p, side)) {
            int64_t pt = ptype_of(p);
            if (pt == 1) cnt = add_pawn_moves(st, base, cnt, s, caps_only);
            else if (pt == 2) cnt = add_step_moves(st, base, cnt, s, KN_DR, KN_DF, caps_only);
            else if (pt == 3) cnt = add_slide_moves(st, base, cnt, s, BI_DR, BI_DF, caps_only);
            else if (pt == 4) cnt = add_slide_moves(st, base, cnt, s, RK_DR, RK_DF, caps_only);
            else if (pt == 5) {
                cnt = add_slide_moves(st, base, cnt, s, BI_DR, BI_DF, caps_only);
                cnt = add_slide_moves(st, base, cnt, s, RK_DR, RK_DF, caps_only);
            } else {
                cnt = add_step_moves(st, base, cnt, s, KG_DR, KG_DF, caps_only);
            }
        }
    }
    if (!caps_only) {
        if (side == 0) {
            if ((bd->castle & 1) != 0 && bd->sq[5] == 0 && bd->sq[6] == 0 &&
                !is_attacked(bd, 4, opp) && !is_attacked(bd, 5, opp) && !is_attacked(bd, 6, opp)) {
                st->mb[base + cnt++] = enc_move(4, 6, 0, 4, 0);
            }
            if ((bd->castle & 2) != 0 && bd->sq[1] == 0 && bd->sq[2] == 0 && bd->sq[3] == 0 &&
                !is_attacked(bd, 4, opp) && !is_attacked(bd, 3, opp) && !is_attacked(bd, 2, opp)) {
                st->mb[base + cnt++] = enc_move(4, 2, 0, 4, 0);
            }
        } else {
            if ((bd->castle & 4) != 0 && bd->sq[61] == 0 && bd->sq[62] == 0 &&
                !is_attacked(bd, 60, opp) && !is_attacked(bd, 61, opp) && !is_attacked(bd, 62, opp)) {
                st->mb[base + cnt++] = enc_move(60, 62, 0, 4, 0);
            }
            if ((bd->castle & 8) != 0 && bd->sq[57] == 0 && bd->sq[58] == 0 && bd->sq[59] == 0 &&
                !is_attacked(bd, 60, opp) && !is_attacked(bd, 59, opp) && !is_attacked(bd, 58, opp)) {
                st->mb[base + cnt++] = enc_move(60, 58, 0, 4, 0);
            }
        }
    }
    return cnt;
}

static void score_moves(State *st, int64_t ply, int64_t cnt, int64_t tt_mv) {
    int64_t base = ply * BUF_STRIDE;
    for (int64_t i = 0; i < cnt; i++) {
        int64_t mv = st->mb[base + i];
        if (mv == tt_mv && tt_mv != 0) {
            st->sb[base + i] = 1000000;
        } else {
            int64_t f = mv & 63;
            int64_t t = (mv >> 6) & 63;
            int64_t pr = (mv >> 12) & 15;
            int64_t cap = (mv >> 20) & 15;
            int64_t ap = st->bd.sq[f];
            if (cap != 0 || pr != 0) {
                int64_t vt = ptype_of(cap);
                int64_t at = ptype_of(ap);
                int64_t sc = 100000 + MVV_VAL[vt] * 10 - MVV_VAL[at];
                if (pr != 0) sc += MVV_VAL[pr] * 10;
                st->sb[base + i] = sc;
            } else {
                st->sb[base + i] = pst_val(ap, t) - pst_val(ap, f) + 500;
            }
        }
    }
}

static void pick_move(State *st, int64_t base, int64_t i, int64_t cnt) {
    int64_t best = i;
    int64_t best_sc = st->sb[base + i];
    for (int64_t j = i + 1; j < cnt; j++) {
        int64_t sc = st->sb[base + j];
        if (sc > best_sc) {
            best_sc = sc;
            best = j;
        }
    }
    if (best != i) {
        int64_t tm = st->mb[base + i];
        int64_t ts = st->sb[base + i];
        st->mb[base + i] = st->mb[base + best];
        st->sb[base + i] = st->sb[base + best];
        st->mb[base + best] = tm;
        st->sb[base + best] = ts;
    }
}

static int64_t quiesce(State *st, int64_t alpha, int64_t beta, int64_t ply, int64_t qd) {
    st->nodes++;
    st->qnodes++;
    st->pos_nodes++;
    if (st->pos_nodes >= st->budget) {
        st->aborted = 1;
        return 0;
    }
    int64_t stand = evaluate(&st->bd);
    if (stand >= beta) return beta;
    if (stand > alpha) alpha = stand;
    if (ply >= MAX_PLY - 1 || qd >= MAX_QDEPTH) return alpha;

    int64_t cnt = gen_moves(st, ply, 1);
    score_moves(st, ply, cnt, 0);
    int64_t base = ply * BUF_STRIDE;
    for (int64_t i = 0; i < cnt; i++) {
        pick_move(st, base, i, cnt);
        int64_t mv = st->mb[base + i];
        int64_t pr = (mv >> 12) & 15;
        int64_t cap = (mv >> 20) & 15;
        /* Delta pruning for non-promotion captures */
        if (pr == 0 && stand + PVAL[ptype_of(cap)] + 200 < alpha) {
            continue;
        }
        int64_t us = st->bd.side;
        Undo u = make_move(st, mv);
        int64_t ksq = (us == 0) ? st->bd.wk_sq : st->bd.bk_sq;
        int illegal = is_attacked(&st->bd, ksq, st->bd.side);
        if (illegal) {
            unmake_move(st, u);
            continue;
        }
        int64_t sc = -quiesce(st, -beta, -alpha, ply + 1, qd + 1);
        unmake_move(st, u);
        if (st->aborted) return 0;
        if (sc >= beta) return beta;
        if (sc > alpha) alpha = sc;
    }
    return alpha;
}

static int64_t tt_score_to_store(int64_t sc, int64_t ply) {
    if (sc > MATE_THRESH) return sc + ply;
    if (sc < -MATE_THRESH) return sc - ply;
    return sc;
}

static int64_t tt_score_from_store(int64_t sc, int64_t ply) {
    if (sc > MATE_THRESH) return sc - ply;
    if (sc < -MATE_THRESH) return sc + ply;
    return sc;
}

static int64_t alphabeta(
    State *st, int64_t depth, int64_t alpha, int64_t beta, int64_t ply, int64_t pv_hint
) {
    st->nodes++;
    st->pos_nodes++;
    if (st->pos_nodes >= st->budget) {
        st->aborted = 1;
        return 0;
    }
    int64_t orig_alpha = alpha;
    int64_t tt_idx = st->bd.hash_lo & TT_MASK;
    int64_t tt_mv = (ply == 0) ? pv_hint : 0;

    st->tt_probes++;
    if (st->tt_flag[tt_idx] != TT_NONE &&
        st->tt_key_hi[tt_idx] == st->bd.hash_hi &&
        st->tt_key_lo[tt_idx] == st->bd.hash_lo) {
        st->tt_hits++;
        if (st->tt_move[tt_idx] != 0) tt_mv = st->tt_move[tt_idx];
        if (ply > 0 && st->tt_depth[tt_idx] >= depth) {
            int64_t tsc = tt_score_from_store(st->tt_score[tt_idx], ply);
            int64_t tfl = st->tt_flag[tt_idx];
            if (tfl == TT_EXACT) {
                st->tt_cutoffs++;
                return tsc;
            }
            if (tfl == TT_LOWER && tsc >= beta) {
                st->tt_cutoffs++;
                return tsc;
            }
            if (tfl == TT_UPPER && tsc <= alpha) {
                st->tt_cutoffs++;
                return tsc;
            }
        }
    }

    if (depth <= 0) return quiesce(st, alpha, beta, ply, 0);
    if (ply >= MAX_PLY - 1) return evaluate(&st->bd);

    int64_t cnt = gen_moves(st, ply, 0);
    score_moves(st, ply, cnt, tt_mv);
    int64_t base = ply * BUF_STRIDE;
    int64_t best_sc = -INF_SCORE;
    int64_t best_mv = 0;
    int64_t legal_cnt = 0;

    for (int64_t i = 0; i < cnt; i++) {
        pick_move(st, base, i, cnt);
        int64_t mv = st->mb[base + i];
        int64_t us = st->bd.side;
        Undo u = make_move(st, mv);
        int64_t ksq = (us == 0) ? st->bd.wk_sq : st->bd.bk_sq;
        int illegal = is_attacked(&st->bd, ksq, st->bd.side);
        if (illegal) {
            unmake_move(st, u);
            continue;
        }
        legal_cnt++;
        int64_t sc = -alphabeta(st, depth - 1, -beta, -alpha, ply + 1, 0);
        unmake_move(st, u);
        if (st->aborted) return 0;
        if (sc > best_sc) {
            best_sc = sc;
            best_mv = mv;
        }
        if (sc > alpha) {
            alpha = sc;
            if (alpha >= beta) break;
        }
    }

    if (legal_cnt == 0) {
        int64_t ksq = (st->bd.side == 0) ? st->bd.wk_sq : st->bd.bk_sq;
        if (is_attacked(&st->bd, ksq, 1 - st->bd.side)) {
            return -MATE_SCORE + ply;
        }
        return 0;
    }

    int64_t flag = TT_EXACT;
    if (best_sc <= orig_alpha) flag = TT_UPPER;
    else if (best_sc >= beta) flag = TT_LOWER;

    if (st->tt_flag[tt_idx] == TT_NONE || depth >= st->tt_depth[tt_idx]) {
        st->tt_key_hi[tt_idx] = st->bd.hash_hi;
        st->tt_key_lo[tt_idx] = st->bd.hash_lo;
        st->tt_depth[tt_idx] = depth;
        st->tt_flag[tt_idx] = flag;
        st->tt_score[tt_idx] = tt_score_to_store(best_sc, ply);
        st->tt_move[tt_idx] = best_mv;
    }
    if (ply == 0) st->root_best = best_mv;
    return best_sc;
}

static int64_t parse_scale(int argc, char **argv) {
    if (argc < 2) return 1;
    const char *s = argv[1];
    int64_t acc = 0;
    int ok = s[0] != '\0';
    for (int i = 0; s[i] != '\0' && ok; i++) {
        int d = s[i] - '0';
        if (d >= 0 && d <= 9 && acc <= 1000000) {
            acc = acc * 10 + d;
        } else {
            ok = 0;
        }
    }
    return (ok && acc > 0 && acc <= 1000000) ? acc : 1;
}

int main(int argc, char **argv) {
    int64_t scale = parse_scale(argc, argv);
    State *st = (State *)calloc(1, sizeof(State));
    if (!st) return 1;
    init_zobrist(st);
    st->budget = scale * BASE_BUDGET;

    U64 chk = {3421674724LL, 2216829733LL};
    int64_t best_moves[NUM_POS] = {0, 0, 0, 0, 0, 0};
    int64_t score_sum = 0;

    for (int pi = 0; pi < NUM_POS; pi++) {
        clear_tt(st);
        load_fen(st, FENS[pi]);
        st->pos_nodes = 0;
        st->aborted = 0;
        st->root_best = 0;
        int64_t cb = 0;
        int64_t cs = 0;
        for (int d = 1; d <= MAX_DEPTH; d++) {
            int64_t sc = alphabeta(st, d, -INF_SCORE, INF_SCORE, 0, cb);
            if (st->aborted) break;
            cb = st->root_best;
            cs = sc;
            chk = fnv_i64(fnv_i64(fnv_i64(fnv_i64(chk, pi), d), cb), cs);
            if (st->pos_nodes >= st->budget) break;
        }
        best_moves[pi] = cb;
        score_sum += cs;
    }

    chk = fnv_i64(fnv_i64(fnv_i64(chk, st->nodes), st->qnodes), st->tt_probes);
    chk = fnv_i64(fnv_i64(fnv_i64(chk, st->tt_hits), st->tt_cutoffs), score_sum);
    char hex[17];
    fnv_hex(chk, hex);

    printf(
        "chess_alpha_beta_quiesce scale=%lld nodes=%lld qnodes=%lld tt_probes=%lld"
        " tt_hits=%lld tt_cutoffs=%lld best_moves=%lld,%lld,%lld,%lld,%lld,%lld"
        " score_sum=%lld checksum=%s\n",
        (long long)scale,
        (long long)st->nodes,
        (long long)st->qnodes,
        (long long)st->tt_probes,
        (long long)st->tt_hits,
        (long long)st->tt_cutoffs,
        (long long)best_moves[0],
        (long long)best_moves[1],
        (long long)best_moves[2],
        (long long)best_moves[3],
        (long long)best_moves[4],
        (long long)best_moves[5],
        (long long)score_sum,
        hex
    );
    free(st);
    return 0;
}
