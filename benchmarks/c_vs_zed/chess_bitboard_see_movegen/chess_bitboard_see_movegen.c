/*
 * Deterministic 64-Bit Bitboard Chess Move Generator & Static Exchange Evaluation (SEE)
 * C99 Reference Implementation.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    WP = 0, WN = 1, WB = 2, WR = 3, WQ = 4, WK = 5,
    BP = 6, BN = 7, BB = 8, BR = 9, BQ = 10, BK = 11
};

enum {
    DIR_N = 0, DIR_E = 1, DIR_NE = 2, DIR_NW = 3,
    DIR_S = 4, DIR_W = 5, DIR_SE = 6, DIR_SW = 7
};

enum {
    FL_QUIET = 0, FL_CAP = 1, FL_EP = 2, FL_CKS = 3, FL_CQS = 4, FL_DPUSH = 5
};

static const int64_t M32 = 4294967295LL;
static const int PIECE_VAL[6] = {100, 320, 330, 500, 900, 20000};

static const char *BASE_FENS[8] = {
    "rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR w KQkq - 0 1",
    "r3k2r/p1ppqpb1/bn2pnp1/3PN3/1p2P3/2N2Q1p/PPPBBPPP/R3K2R w KQkq - 0 1",
    "8/2p5/3p4/KP5r/1R3p1k/8/4P1P1/8 w - - 0 1",
    "r3k2r/Pppp1ppp/1b3nbN/nP6/BBP1P3/q4N2/Pp1P2PP/R2Q1RK1 w kq - 0 1",
    "rnbq1k1r/pp1Pbppp/2p5/8/2B5/8/PPP1NnPP/RNBQK2R w KQ - 1 8",
    "1k1r3q/1ppn3p/p4b2/4p3/8/P2N2P1/1PP1R1BP/2K1Q3 w - - 0 1",
    "r2q1rk1/ppp2ppp/2n1bn2/2bpp3/4P3/2NP1NP1/PPP1QPBP/R1B2RK1 w - - 0 1",
    "4r1k1/1p1q1pp1/p1nb1n1p/3p4/3P4/1PN1PN2/PBQ2PPP/3R1RK1 w - - 0 1"
};

typedef struct {
    uint64_t kn[64];
    uint64_t kg[64];
    uint64_t pw[64];
    uint64_t pb[64];
    uint64_t ray[8][64];
    int lsb8[256];
    int msb8[256];
} Tables;

typedef struct {
    uint64_t bb[12];
    int8_t sq[64];
    int side;
    int castle;
    int ep;
} Board;

typedef struct {
    int64_t hi;
    int64_t lo;
} Fnv64;

typedef struct {
    int64_t nodes;
    int64_t caps;
    int64_t promos;
    int64_t castles;
    int64_t ep;
    int64_t checks;
    int64_t see_evals;
    int64_t see_pos;
    int64_t see_zero;
    int64_t see_neg;
    int64_t see_sum;
    int64_t see_min;
    int64_t see_max;
    Fnv64 chk;
} Stats;

static inline int enc_mv(int fr, int to, int pr, int fl) {
    return fr | (to << 6) | (pr << 12) | (fl << 15);
}

static inline int mv_fr(int mv) { return mv & 63; }
static inline int mv_to(int mv) { return (mv >> 6) & 63; }
static inline int mv_pr(int mv) { return (mv >> 12) & 7; }
static inline int mv_fl(int mv) { return (mv >> 15) & 7; }

static inline int castle_mask(int sq) {
    if (sq == 0) return 13;
    if (sq == 4) return 12;
    if (sq == 7) return 14;
    if (sq == 56) return 7;
    if (sq == 60) return 3;
    if (sq == 63) return 11;
    return 15;
}

static inline Fnv64 fnv_i64(Fnv64 h, int64_t v) {
    for (int k = 0; k < 8; k++) {
        int64_t b = (int64_t)(((uint64_t)v >> (k * 8)) & 255ULL);
        int64_t x = h.lo ^ b;
        int64_t p = x * 435LL;
        h.hi = (h.hi * 435LL + (p >> 32) + ((x & 16777215LL) * 256LL)) & M32;
        h.lo = p & M32;
    }
    return h;
}

static inline int lsb64(uint64_t x, const Tables *t) {
    uint32_t lo = (uint32_t)(x & 0xFFFFFFFFULL);
    if (lo != 0U) {
        if ((lo & 255U) != 0U) return t->lsb8[lo & 255U];
        if (((lo >> 8) & 255U) != 0U) return 8 + t->lsb8[(lo >> 8) & 255U];
        if (((lo >> 16) & 255U) != 0U) return 16 + t->lsb8[(lo >> 16) & 255U];
        return 24 + t->lsb8[(lo >> 24) & 255U];
    }
    uint32_t hi = (uint32_t)(x >> 32);
    if (hi != 0U) {
        if ((hi & 255U) != 0U) return 32 + t->lsb8[hi & 255U];
        if (((hi >> 8) & 255U) != 0U) return 40 + t->lsb8[(hi >> 8) & 255U];
        if (((hi >> 16) & 255U) != 0U) return 48 + t->lsb8[(hi >> 16) & 255U];
        return 56 + t->lsb8[(hi >> 24) & 255U];
    }
    return -1;
}

static inline int msb64(uint64_t x, const Tables *t) {
    uint32_t hi = (uint32_t)(x >> 32);
    if (hi != 0U) {
        if (((hi >> 24) & 255U) != 0U) return 56 + t->msb8[(hi >> 24) & 255U];
        if (((hi >> 16) & 255U) != 0U) return 48 + t->msb8[(hi >> 16) & 255U];
        if (((hi >> 8) & 255U) != 0U) return 40 + t->msb8[(hi >> 8) & 255U];
        return 32 + t->msb8[hi & 255U];
    }
    uint32_t lo = (uint32_t)(x & 0xFFFFFFFFULL);
    if (lo != 0U) {
        if (((lo >> 24) & 255U) != 0U) return 24 + t->msb8[(lo >> 24) & 255U];
        if (((lo >> 16) & 255U) != 0U) return 16 + t->msb8[(lo >> 16) & 255U];
        if (((lo >> 8) & 255U) != 0U) return 8 + t->msb8[(lo >> 8) & 255U];
        return t->msb8[lo & 255U];
    }
    return -1;
}

static void init_tables(Tables *t) {
    memset(t, 0, sizeof(*t));
    for (int v = 1; v < 256; v++) {
        int lb = 0;
        while (((v >> lb) & 1) == 0) lb++;
        t->lsb8[v] = lb;
        int mb = 7;
        while (((v >> mb) & 1) == 0) mb--;
        t->msb8[v] = mb;
    }
    static const int kdr[8] = {-2, -2, -1, -1, 1, 1, 2, 2};
    static const int kdf[8] = {-1, 1, -2, 2, -2, 2, -1, 1};
    static const int dr[8] = {1, 0, 1, 1, -1, 0, -1, -1};
    static const int df[8] = {0, 1, 1, -1, 0, -1, 1, -1};
    for (int s = 0; s < 64; s++) {
        int r = s >> 3;
        int f = s & 7;
        uint64_t km = 0ULL;
        for (int i = 0; i < 8; i++) {
            int nr = r + kdr[i];
            int nf = f + kdf[i];
            if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) km |= 1ULL << (nr * 8 + nf);
        }
        t->kn[s] = km;
        uint64_t gm = 0ULL;
        for (int i = 0; i < 8; i++) {
            int nr = r + dr[i];
            int nf = f + df[i];
            if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) gm |= 1ULL << (nr * 8 + nf);
        }
        t->kg[s] = gm;
        uint64_t wm = 0ULL;
        if (r < 7 && f > 0) wm |= 1ULL << ((r + 1) * 8 + (f - 1));
        if (r < 7 && f < 7) wm |= 1ULL << ((r + 1) * 8 + (f + 1));
        t->pw[s] = wm;
        uint64_t bm = 0ULL;
        if (r > 0 && f > 0) bm |= 1ULL << ((r - 1) * 8 + (f - 1));
        if (r > 0 && f < 7) bm |= 1ULL << ((r - 1) * 8 + (f + 1));
        t->pb[s] = bm;
        for (int d = 0; d < 8; d++) {
            uint64_t rm = 0ULL;
            int nr = r + dr[d];
            int nf = f + df[d];
            while (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
                rm |= 1ULL << (nr * 8 + nf);
                nr += dr[d];
                nf += df[d];
            }
            t->ray[d][s] = rm;
        }
    }
}

static inline uint64_t ray_pos(const Tables *t, int d, int sq, uint64_t occ) {
    uint64_t atk = t->ray[d][sq];
    uint64_t blk = atk & occ;
    if (blk != 0ULL) atk ^= t->ray[d][lsb64(blk, t)];
    return atk;
}

static inline uint64_t ray_neg(const Tables *t, int d, int sq, uint64_t occ) {
    uint64_t atk = t->ray[d][sq];
    uint64_t blk = atk & occ;
    if (blk != 0ULL) atk ^= t->ray[d][msb64(blk, t)];
    return atk;
}

static inline uint64_t bishop_atk(const Tables *t, int sq, uint64_t occ) {
    return ray_pos(t, DIR_NE, sq, occ) | ray_pos(t, DIR_NW, sq, occ)
         | ray_neg(t, DIR_SE, sq, occ) | ray_neg(t, DIR_SW, sq, occ);
}

static inline uint64_t rook_atk(const Tables *t, int sq, uint64_t occ) {
    return ray_pos(t, DIR_N, sq, occ) | ray_pos(t, DIR_E, sq, occ)
         | ray_neg(t, DIR_S, sq, occ) | ray_neg(t, DIR_W, sq, occ);
}

static inline uint64_t occ_side(const Board *b, int sd) {
    int o = sd * 6;
    return b->bb[o] | b->bb[o + 1] | b->bb[o + 2] | b->bb[o + 3] | b->bb[o + 4] | b->bb[o + 5];
}

static inline uint64_t attackers_to(const Board *b, const Tables *t, int sq, uint64_t occ) {
    uint64_t diag = bishop_atk(t, sq, occ);
    uint64_t orth = rook_atk(t, sq, occ);
    return (t->pb[sq] & b->bb[WP])
         | (t->pw[sq] & b->bb[BP])
         | (t->kn[sq] & (b->bb[WN] | b->bb[BN]))
         | (t->kg[sq] & (b->bb[WK] | b->bb[BK]))
         | (diag & (b->bb[WB] | b->bb[WQ] | b->bb[BB] | b->bb[BQ]))
         | (orth & (b->bb[WR] | b->bb[WQ] | b->bb[BR] | b->bb[BQ]));
}

static inline int is_sq_attacked(const Board *b, const Tables *t, int sq, int by_side) {
    uint64_t occ = occ_side(b, 0) | occ_side(b, 1);
    int o = by_side * 6;
    uint64_t p_atk = (by_side == 0) ? t->pb[sq] : t->pw[sq];
    if ((p_atk & b->bb[o]) != 0ULL) return 1;
    if ((t->kn[sq] & b->bb[o + 1]) != 0ULL) return 1;
    if ((t->kg[sq] & b->bb[o + 5]) != 0ULL) return 1;
    if ((bishop_atk(t, sq, occ) & (b->bb[o + 2] | b->bb[o + 4])) != 0ULL) return 1;
    if ((rook_atk(t, sq, occ) & (b->bb[o + 3] | b->bb[o + 4])) != 0ULL) return 1;
    return 0;
}

static int char_to_pc(int ch) {
    if (ch == 'P') return WP;
    if (ch == 'N') return WN;
    if (ch == 'B') return WB;
    if (ch == 'R') return WR;
    if (ch == 'Q') return WQ;
    if (ch == 'K') return WK;
    if (ch == 'p') return BP;
    if (ch == 'n') return BN;
    if (ch == 'b') return BB;
    if (ch == 'r') return BR;
    if (ch == 'q') return BQ;
    if (ch == 'k') return BK;
    return -1;
}

static void load_fen(Board *b, const char *fen) {
    memset(b, 0, sizeof(*b));
    for (int i = 0; i < 64; i++) b->sq[i] = -1;
    b->ep = -1;
    int rk = 7, fl = 0, ph = 0;
    for (size_t i = 0; fen[i] != '\0'; i++) {
        int ch = (unsigned char)fen[i];
        if (ch == ' ') { ph++; continue; }
        if (ph == 0) {
            if (ch == '/') { rk--; fl = 0; }
            else if (ch >= '1' && ch <= '8') { fl += ch - '0'; }
            else {
                int p = char_to_pc(ch);
                if (p >= 0) {
                    int s = rk * 8 + fl;
                    b->sq[s] = (int8_t)p;
                    b->bb[p] |= 1ULL << s;
                    fl++;
                }
            }
        } else if (ph == 1) {
            b->side = (ch == 'b') ? 1 : 0;
        } else if (ph == 2) {
            if (ch == 'K') b->castle |= 1;
            else if (ch == 'Q') b->castle |= 2;
            else if (ch == 'k') b->castle |= 4;
            else if (ch == 'q') b->castle |= 8;
        } else if (ph == 3) {
            if (ch >= 'a' && ch <= 'h') b->ep = ch - 'a';
            else if (ch >= '1' && ch <= '8' && b->ep >= 0) b->ep += (ch - '1') * 8;
        }
    }
}

static inline void put_pc(Board *b, int sq, int p) {
    b->sq[sq] = (int8_t)p;
    b->bb[p] |= 1ULL << sq;
}

static inline void rem_pc(Board *b, int sq, int p) {
    b->sq[sq] = -1;
    b->bb[p] &= ~(1ULL << sq);
}

static int make_move(Board *b, int mv) {
    int fr = mv_fr(mv), to = mv_to(mv), pr = mv_pr(mv), fl = mv_fl(mv);
    int sd = b->side;
    int p = b->sq[fr];
    int cap_sq = (fl == FL_EP) ? (sd == 0 ? to - 8 : to + 8) : to;
    int cap_p = (fl == FL_CAP || fl == FL_EP) ? (int)b->sq[cap_sq] : -1;
    int undo = (cap_p + 1) | (cap_sq << 4) | (b->castle << 10) | ((b->ep + 1) << 14);
    rem_pc(b, fr, p);
    if (cap_p >= 0) rem_pc(b, cap_sq, cap_p);
    int put_p = (pr != 0) ? (sd * 6 + pr) : p;
    put_pc(b, to, put_p);
    if (fl == FL_CKS) {
        int rf = sd == 0 ? 7 : 63;
        int rt = sd == 0 ? 5 : 61;
        rem_pc(b, rf, sd * 6 + 3);
        put_pc(b, rt, sd * 6 + 3);
    } else if (fl == FL_CQS) {
        int rf = sd == 0 ? 0 : 56;
        int rt = sd == 0 ? 3 : 59;
        rem_pc(b, rf, sd * 6 + 3);
        put_pc(b, rt, sd * 6 + 3);
    }
    b->castle &= castle_mask(fr) & castle_mask(to);
    b->ep = (fl == FL_DPUSH) ? (sd == 0 ? fr + 8 : fr - 8) : -1;
    b->side = 1 - sd;
    return undo;
}

static void unmake_move(Board *b, int mv, int undo) {
    int fr = mv_fr(mv), to = mv_to(mv), pr = mv_pr(mv), fl = mv_fl(mv);
    int sd = 1 - b->side;
    b->side = sd;
    int cap_p = (undo & 15) - 1;
    int cap_sq = (undo >> 4) & 63;
    b->castle = (undo >> 10) & 15;
    b->ep = ((undo >> 14) & 127) - 1;
    int moved_p = (pr != 0) ? (sd * 6) : (int)b->sq[to];
    rem_pc(b, to, b->sq[to]);
    put_pc(b, fr, moved_p);
    if (cap_p >= 0) put_pc(b, cap_sq, cap_p);
    if (fl == FL_CKS) {
        int rf = sd == 0 ? 7 : 63;
        int rt = sd == 0 ? 5 : 61;
        rem_pc(b, rt, sd * 6 + 3);
        put_pc(b, rf, sd * 6 + 3);
    } else if (fl == FL_CQS) {
        int rf = sd == 0 ? 0 : 56;
        int rt = sd == 0 ? 3 : 59;
        rem_pc(b, rt, sd * 6 + 3);
        put_pc(b, rf, sd * 6 + 3);
    }
}

static int gen_pseudo(const Board *b, const Tables *t, int *out) {
    int n = 0;
    int sd = b->side;
    int o = sd * 6;
    uint64_t own = occ_side(b, sd);
    uint64_t opp = occ_side(b, 1 - sd);
    uint64_t occ = own | opp;

    /* Pawns */
    uint64_t pb = b->bb[o];
    while (pb != 0ULL) {
        int fr = lsb64(pb, t);
        pb &= pb - 1ULL;
        int rk = fr >> 3;
        int to1 = (sd == 0) ? (fr + 8) : (fr - 8);
        int promo_rk = (sd == 0) ? 6 : 1;
        int start_rk = (sd == 0) ? 1 : 6;
        if ((occ & (1ULL << to1)) == 0ULL) {
            if (rk == promo_rk) {
                for (int pr = 4; pr >= 1; pr--) out[n++] = enc_mv(fr, to1, pr, FL_QUIET);
            } else {
                out[n++] = enc_mv(fr, to1, 0, FL_QUIET);
                int to2 = (sd == 0) ? (fr + 16) : (fr - 16);
                if (rk == start_rk && (occ & (1ULL << to2)) == 0ULL) {
                    out[n++] = enc_mv(fr, to2, 0, FL_DPUSH);
                }
            }
        }
        uint64_t caps = ((sd == 0) ? t->pw[fr] : t->pb[fr]) & opp;
        while (caps != 0ULL) {
            int to = lsb64(caps, t);
            caps &= caps - 1ULL;
            if (rk == promo_rk) {
                for (int pr = 4; pr >= 1; pr--) out[n++] = enc_mv(fr, to, pr, FL_CAP);
            } else {
                out[n++] = enc_mv(fr, to, 0, FL_CAP);
            }
        }
        if (b->ep >= 0 && ((((sd == 0) ? t->pw[fr] : t->pb[fr]) & (1ULL << b->ep)) != 0ULL)) {
            out[n++] = enc_mv(fr, b->ep, 0, FL_EP);
        }
    }

    /* Knights, Bishops, Rooks, Queens, Kings */
    for (int pt = 1; pt <= 5; pt++) {
        uint64_t bb = b->bb[o + pt];
        while (bb != 0ULL) {
            int fr = lsb64(bb, t);
            bb &= bb - 1ULL;
            uint64_t atk = 0ULL;
            if (pt == 1) atk = t->kn[fr];
            else if (pt == 2) atk = bishop_atk(t, fr, occ);
            else if (pt == 3) atk = rook_atk(t, fr, occ);
            else if (pt == 4) atk = bishop_atk(t, fr, occ) | rook_atk(t, fr, occ);
            else atk = t->kg[fr];
            atk &= ~own;
            while (atk != 0ULL) {
                int to = lsb64(atk, t);
                atk &= atk - 1ULL;
                int fl = ((opp & (1ULL << to)) != 0ULL) ? FL_CAP : FL_QUIET;
                out[n++] = enc_mv(fr, to, 0, fl);
            }
        }
    }

    /* Castling */
    if (sd == 0) {
        if ((b->castle & 1) != 0 && (occ & ((1ULL << 5) | (1ULL << 6))) == 0ULL
            && !is_sq_attacked(b, t, 4, 1) && !is_sq_attacked(b, t, 5, 1)
            && !is_sq_attacked(b, t, 6, 1)) {
            out[n++] = enc_mv(4, 6, 0, FL_CKS);
        }
        if ((b->castle & 2) != 0 && (occ & ((1ULL << 1) | (1ULL << 2) | (1ULL << 3))) == 0ULL
            && !is_sq_attacked(b, t, 4, 1) && !is_sq_attacked(b, t, 3, 1)
            && !is_sq_attacked(b, t, 2, 1)) {
            out[n++] = enc_mv(4, 2, 0, FL_CQS);
        }
    } else {
        if ((b->castle & 4) != 0 && (occ & ((1ULL << 61) | (1ULL << 62))) == 0ULL
            && !is_sq_attacked(b, t, 60, 0) && !is_sq_attacked(b, t, 61, 0)
            && !is_sq_attacked(b, t, 62, 0)) {
            out[n++] = enc_mv(60, 62, 0, FL_CKS);
        }
        if ((b->castle & 8) != 0 && (occ & ((1ULL << 57) | (1ULL << 58) | (1ULL << 59))) == 0ULL
            && !is_sq_attacked(b, t, 60, 0) && !is_sq_attacked(b, t, 59, 0)
            && !is_sq_attacked(b, t, 58, 0)) {
            out[n++] = enc_mv(60, 58, 0, FL_CQS);
        }
    }
    return n;
}

static int gen_legal(Board *b, const Tables *t, int *legal) {
    int pseudo[256];
    int np = gen_pseudo(b, t, pseudo);
    int nl = 0;
    int sd = b->side;
    for (int i = 0; i < np; i++) {
        int mv = pseudo[i];
        int undo = make_move(b, mv);
        int ksq = lsb64(b->bb[sd * 6 + 5], t);
        if (ksq >= 0 && !is_sq_attacked(b, t, ksq, 1 - sd)) {
            legal[nl++] = mv;
        }
        unmake_move(b, mv, undo);
    }
    return nl;
}

static int see_move(const Board *b, const Tables *t, int mv) {
    int fr = mv_fr(mv), to = mv_to(mv), pr = mv_pr(mv), fl = mv_fl(mv);
    int sd = b->side;
    int gain[32];
    int base_val = 0;
    if (fl == FL_EP) {
        base_val = PIECE_VAL[0];
    } else if (fl == FL_CAP) {
        int cp = b->sq[to];
        base_val = (cp >= 0) ? PIECE_VAL[cp % 6] : 0;
    }
    int att_pt = b->sq[fr] % 6;
    if (pr != 0) {
        base_val += PIECE_VAL[pr] - PIECE_VAL[0];
        att_pt = pr;
    }
    gain[0] = base_val;

    uint64_t occ = occ_side(b, 0) | occ_side(b, 1);
    occ ^= 1ULL << fr;
    if (fl == FL_EP) {
        int ep_cap = (sd == 0) ? (to - 8) : (to + 8);
        occ ^= 1ULL << ep_cap;
    }
    uint64_t diag_sl = b->bb[WB] | b->bb[WQ] | b->bb[BB] | b->bb[BQ];
    uint64_t orth_sl = b->bb[WR] | b->bb[WQ] | b->bb[BR] | b->bb[BQ];
    uint64_t atks = attackers_to(b, t, to, occ) & occ;

    int stm = 1 - sd;
    int last_val = PIECE_VAL[att_pt];
    int d = 1;
    while (d < 32) {
        int o = stm * 6;
        int lva_pt = -1;
        uint64_t lva_bb = 0ULL;
        for (int pt = 0; pt < 6; pt++) {
            uint64_t cand = atks & b->bb[o + pt];
            if (cand != 0ULL) {
                lva_pt = pt;
                lva_bb = cand;
                break;
            }
        }
        if (lva_pt < 0) break;
        gain[d] = last_val - gain[d - 1];
        int lva_sq = lsb64(lva_bb, t);
        occ ^= 1ULL << lva_sq;
        if (lva_pt == 0 || lva_pt == 2 || lva_pt == 4) {
            atks |= bishop_atk(t, to, occ) & diag_sl;
        }
        if (lva_pt == 3 || lva_pt == 4) {
            atks |= rook_atk(t, to, occ) & orth_sl;
        }
        atks &= occ;
        last_val = PIECE_VAL[lva_pt];
        stm = 1 - stm;
        d++;
    }
    while (d > 1) {
        d--;
        int neg_prev = -gain[d - 1];
        int mx = (neg_prev > gain[d]) ? neg_prev : gain[d];
        gain[d - 1] = -mx;
    }
    return gain[0];
}

static void record_see(Stats *st, int mv, int sc) {
    st->see_evals++;
    if (sc > 0) st->see_pos++;
    else if (sc == 0) st->see_zero++;
    else st->see_neg++;
    st->see_sum += sc;
    if (sc < st->see_min) st->see_min = sc;
    if (sc > st->see_max) st->see_max = sc;
    st->chk = fnv_i64(st->chk, ((int64_t)mv << 16) ^ (int64_t)(sc + 32768));
}

static void eval_ply2(Board *b, const Tables *t, Stats *st, int *best_mv_out) {
    int mvs0[256];
    int n0 = gen_legal(b, t, mvs0);
    int best_mv = -1;
    int64_t best_sc = -1000000000LL;
    for (int i = 0; i < n0; i++) {
        int mv = mvs0[i];
        int fl = mv_fl(mv), pr = mv_pr(mv);
        int64_t ord = -5000LL + (int64_t)(((uint64_t)mv * 2654435761ULL) & 4095ULL);
        if (fl == FL_CAP || fl == FL_EP || pr != 0) {
            int sc = see_move(b, t, mv);
            record_see(st, mv, sc);
            ord = (int64_t)sc + 10000LL;
        }
        if (ord > best_sc) {
            best_sc = ord;
            best_mv = mv;
        }
        int undo = make_move(b, mv);
        int mvs1[256];
        int n1 = gen_legal(b, t, mvs1);
        st->nodes += n1;
        int opp_k = lsb64(b->bb[b->side * 6 + 5], t);
        if (opp_k >= 0 && is_sq_attacked(b, t, opp_k, 1 - b->side)) st->checks++;
        for (int j = 0; j < n1; j++) {
            int m1 = mvs1[j];
            int f1 = mv_fl(m1), p1 = mv_pr(m1);
            if (f1 == FL_CAP || f1 == FL_EP) st->caps++;
            if (p1 != 0) st->promos++;
            if (f1 == FL_CKS || f1 == FL_CQS) st->castles++;
            if (f1 == FL_EP) st->ep++;
            if (f1 == FL_CAP || f1 == FL_EP || p1 != 0) {
                int s1 = see_move(b, t, m1);
                record_see(st, m1, s1);
            }
        }
        unmake_move(b, mv, undo);
    }
    st->chk = fnv_i64(st->chk, n0);
    *best_mv_out = best_mv;
}

static int parse_scale(const char *s) {
    int64_t acc = 0;
    int ok = (s != NULL && s[0] != '\0');
    for (size_t i = 0; ok && s[i] != '\0'; i++) {
        int b = (unsigned char)s[i] - 48;
        if (b >= 0 && b <= 9 && acc <= 1000000) acc = acc * 10 + b;
        else ok = 0;
    }
    return (ok && acc > 0 && acc <= 1000000) ? (int)acc : 1;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_scale(argv[1]) : 1;
    int rounds = 16 * scale;
    Tables tbl;
    init_tables(&tbl);
    Stats st;
    memset(&st, 0, sizeof(st));
    st.see_min = 1000000;
    st.see_max = -1000000;
    st.chk.hi = 3421674724LL;
    st.chk.lo = 2216829733LL;

    for (int pi = 0; pi < 8; pi++) {
        Board b;
        load_fen(&b, BASE_FENS[pi]);
        for (int r = 0; r < rounds; r++) {
            int best_mv = -1;
            eval_ply2(&b, &tbl, &st, &best_mv);
            if (best_mv < 0 || ((r + 1) % 6 == 0)) {
                load_fen(&b, BASE_FENS[pi]);
                int mvs[256];
                int nm = gen_legal(&b, &tbl, mvs);
                if (nm > 0) (void)make_move(&b, mvs[(r + pi) % nm]);
            } else {
                (void)make_move(&b, best_mv);
            }
        }
    }

    st.chk = fnv_i64(st.chk, st.nodes);
    st.chk = fnv_i64(st.chk, st.see_sum);
    printf("chess_bitboard_see_movegen scale=%d positions=8 rounds=%d\n", scale, rounds);
    printf("movegen nodes=%lld captures=%lld promos=%lld castles=%lld ep=%lld checks=%lld\n",
           (long long)st.nodes, (long long)st.caps, (long long)st.promos,
           (long long)st.castles, (long long)st.ep, (long long)st.checks);
    printf("see evals=%lld pos=%lld zero=%lld neg=%lld sum=%lld min=%lld max=%lld fnv64=%08x%08x\n",
           (long long)st.see_evals, (long long)st.see_pos, (long long)st.see_zero,
           (long long)st.see_neg, (long long)st.see_sum, (long long)st.see_min,
           (long long)st.see_max, (unsigned int)st.chk.hi, (unsigned int)st.chk.lo);
    return 0;
}
