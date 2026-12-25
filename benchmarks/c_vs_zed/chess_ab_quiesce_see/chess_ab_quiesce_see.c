#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define MAX_PLY 32
#define BUF_STRIDE 256
#define BASE_BUDGET 30000
#define M32 0xffffffffU

static const int PVAL[7] = {0, 100, 320, 330, 500, 900, 20000};

/* Piece-square tables indexed by square (a1=0 .. h8=63) for White;
 * Black mirrors with sq ^ 56. */
static const int PST_P[64] = {
     0,  0,  0,  0,  0,  0,  0,  0,
     5, 10, 10,-20,-20, 10, 10,  5,
     5, -5,-10,  0,  0,-10, -5,  5,
     0,  0,  0, 20, 20,  0,  0,  0,
     5,  5, 10, 25, 25, 10,  5,  5,
    10, 10, 20, 30, 30, 20, 10, 10,
    50, 50, 50, 50, 50, 50, 50, 50,
     0,  0,  0,  0,  0,  0,  0,  0
};

static const int PST_N[64] = {
   -50,-40,-30,-30,-30,-30,-40,-50,
   -40,-20,  0,  5,  5,  0,-20,-40,
   -30,  5, 10, 15, 15, 10,  5,-30,
   -30,  0, 15, 20, 20, 15,  0,-30,
   -30,  5, 15, 20, 20, 15,  5,-30,
   -30,  0, 10, 15, 15, 10,  0,-30,
   -40,-20,  0,  0,  0,  0,-20,-40,
   -50,-40,-30,-30,-30,-30,-40,-50
};

static const int PST_B[64] = {
   -20,-10,-10,-10,-10,-10,-10,-20,
   -10,  5,  0,  0,  0,  0,  5,-10,
   -10, 10, 10, 10, 10, 10, 10,-10,
   -10,  0, 10, 10, 10, 10,  0,-10,
   -10,  5,  5, 10, 10,  5,  5,-10,
   -10,  0,  5, 10, 10,  5,  0,-10,
   -10,  0,  0,  0,  0,  0,  0,-10,
   -20,-10,-10,-10,-10,-10,-10,-20
};

static const int PST_R[64] = {
     0,  0,  0,  5,  5,  0,  0,  0,
    -5,  0,  0,  0,  0,  0,  0, -5,
    -5,  0,  0,  0,  0,  0,  0, -5,
    -5,  0,  0,  0,  0,  0,  0, -5,
    -5,  0,  0,  0,  0,  0,  0, -5,
    -5,  0,  0,  0,  0,  0,  0, -5,
     5, 10, 10, 10, 10, 10, 10,  5,
     0,  0,  0,  0,  0,  0,  0,  0
};

static const int PST_Q[64] = {
   -20,-10,-10, -5, -5,-10,-10,-20,
   -10,  0,  5,  0,  0,  0,  0,-10,
   -10,  5,  5,  5,  5,  5,  0,-10,
     0,  0,  5,  5,  5,  5,  0, -5,
    -5,  0,  5,  5,  5,  5,  0, -5,
   -10,  0,  5,  5,  5,  5,  0,-10,
   -10,  0,  0,  0,  0,  0,  0,-10,
   -20,-10,-10, -5, -5,-10,-10,-20
};

static const int PST_K[64] = {
    20, 30, 10,  0,  0, 10, 30, 20,
    20, 20,  0,  0,  0,  0, 20, 20,
   -10,-20,-20,-20,-20,-20,-20,-10,
   -20,-30,-30,-40,-40,-30,-30,-20,
   -30,-40,-40,-50,-50,-40,-40,-30,
   -30,-40,-40,-50,-50,-40,-40,-30,
   -30,-40,-40,-50,-50,-40,-40,-30,
   -30,-40,-40,-50,-50,-40,-40,-30
};

static const int KN_DR[8] = {-2, -2, -1, -1, 1, 1, 2, 2};
static const int KN_DF[8] = {-1,  1, -2,  2,-2, 2,-1, 1};
static const int KG_DR[8] = {-1, -1, -1,  0, 0, 1, 1, 1};
static const int KG_DF[8] = {-1,  0,  1, -1, 1,-1, 0, 1};
static const int BI_DR[4] = {-1, -1,  1,  1};
static const int BI_DF[4] = {-1,  1, -1,  1};
static const int RK_DR[4] = {-1,  1,  0,  0};
static const int RK_DF[4] = { 0,  0, -1,  1};

static const char *FENS[4] = {
    "r3k2r/p1ppqpb1/bn2pnp1/3PN3/1p2P3/2N2Q1p/PPPBBPPP/R3K2R w KQkq - 0 1",
    "r2q1rk1/ppp2ppp/2n1bn2/2bpp3/4P3/2NP1NP1/PPP1QPBP/R1B2RK1 w - - 0 1",
    "1k1r3q/1ppn3p/p4b2/4p3/8/P2N2P1/1PP1R1BP/2K1Q3 w - - 0 1",
    "r1bq1rk1/pp2bppp/2n1pn2/2pp4/3P4/2PBPN2/PP1N1PPP/R1BQ1RK1 w - - 0 1"
};

typedef struct {
    uint32_t hi;
    uint32_t lo;
} U64;

static U64 fnv_i64(U64 h, int64_t v) {
    uint32_t hi = h.hi;
    uint32_t lo = h.lo;
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        uint64_t x = (uint64_t)(lo ^ (uint32_t)((uv >> (k * 8)) & 255ULL));
        uint64_t p = x * 435ULL;
        hi = (uint32_t)(((uint64_t)hi * 435ULL + (p >> 32) + ((x & 0xffffffULL) * 256ULL)) & M32);
        lo = (uint32_t)(p & M32);
    }
    U64 out = {hi, lo};
    return out;
}

static inline int ptype(int p) {
    return (p <= 0) ? 0 : (p <= 6 ? p : p - 6);
}

static inline int pside(int p) {
    return (p >= 7) ? 1 : 0;
}

static inline int emv(int fr, int to, int pr, int fl) {
    return fr | (to << 6) | (pr << 12) | (fl << 15);
}

static inline int cmask(int sq) {
    if (sq == 0) return 13;
    if (sq == 4) return 12;
    if (sq == 7) return 14;
    if (sq == 56) return 7;
    if (sq == 60) return 3;
    if (sq == 63) return 11;
    return 15;
}

static void load_fen(int *bd, const char *fen) {
    for (int i = 0; i < 69; i++) bd[i] = 0;
    bd[66] = -1;
    int r = 7, f = 0, i = 0;
    while (fen[i] && fen[i] != ' ') {
        char c = fen[i++];
        if (c == '/') {
            r--;
            f = 0;
        } else if (c >= '1' && c <= '8') {
            f += c - '0';
        } else {
            int p = 0;
            if (c == 'P') p = 1;
            else if (c == 'N') p = 2;
            else if (c == 'B') p = 3;
            else if (c == 'R') p = 4;
            else if (c == 'Q') p = 5;
            else if (c == 'K') p = 6;
            else if (c == 'p') p = 7;
            else if (c == 'n') p = 8;
            else if (c == 'b') p = 9;
            else if (c == 'r') p = 10;
            else if (c == 'q') p = 11;
            else if (c == 'k') p = 12;
            int sq = r * 8 + f;
            bd[sq] = p;
            if (p == 6) bd[67] = sq;
            if (p == 12) bd[68] = sq;
            f++;
        }
    }
    if (fen[i] == ' ') i++;
    bd[64] = (fen[i] == 'b') ? 1 : 0;
    while (fen[i] && fen[i] != ' ') i++;
    if (fen[i] == ' ') i++;
    int cr = 0;
    while (fen[i] && fen[i] != ' ') {
        char c = fen[i++];
        if (c == 'K') cr |= 1;
        else if (c == 'Q') cr |= 2;
        else if (c == 'k') cr |= 4;
        else if (c == 'q') cr |= 8;
    }
    bd[65] = cr;
    if (fen[i] == ' ') i++;
    if (fen[i] >= 'a' && fen[i] <= 'h' && fen[i + 1] >= '1' && fen[i + 1] <= '8') {
        bd[66] = (fen[i + 1] - '1') * 8 + (fen[i] - 'a');
    }
}

static int is_attacked(const int *bd, int sq, int by_side) {
    int r = sq >> 3;
    int f = sq & 7;
    int base = by_side * 6;
    /* Pawns */
    int pr = (by_side == 0) ? (r - 1) : (r + 1);
    if (pr >= 0 && pr < 8) {
        if (f > 0 && bd[pr * 8 + f - 1] == base + 1) return 1;
        if (f < 7 && bd[pr * 8 + f + 1] == base + 1) return 1;
    }
    /* Knights */
    for (int k = 0; k < 8; k++) {
        int nr = r + KN_DR[k];
        int nf = f + KN_DF[k];
        if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
            if (bd[nr * 8 + nf] == base + 2) return 1;
        }
    }
    /* King */
    for (int k = 0; k < 8; k++) {
        int nr = r + KG_DR[k];
        int nf = f + KG_DF[k];
        if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
            if (bd[nr * 8 + nf] == base + 6) return 1;
        }
    }
    /* Bishop / Queen diagonals */
    for (int d = 0; d < 4; d++) {
        int nr = r + BI_DR[d];
        int nf = f + BI_DF[d];
        while (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
            int p = bd[nr * 8 + nf];
            if (p != 0) {
                if (p == base + 3 || p == base + 5) return 1;
                break;
            }
            nr += BI_DR[d];
            nf += BI_DF[d];
        }
    }
    /* Rook / Queen orthogonals */
    for (int d = 0; d < 4; d++) {
        int nr = r + RK_DR[d];
        int nf = f + RK_DF[d];
        while (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
            int p = bd[nr * 8 + nf];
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

static inline int is_rem(uint32_t rlo, uint32_t rhi, int sq) {
    if (sq < 32) return (int)((rlo >> sq) & 1U);
    return (int)((rhi >> (sq - 32)) & 1U);
}

static int least_val_attacker(const int *bd, int sq, int side, uint32_t rlo, uint32_t rhi, int *out_pt) {
    int r = sq >> 3;
    int f = sq & 7;
    int base = side * 6;
    /* 1. Pawn */
    int pr = (side == 0) ? (r - 1) : (r + 1);
    if (pr >= 0 && pr < 8) {
        if (f > 0) {
            int s = pr * 8 + f - 1;
            if (!is_rem(rlo, rhi, s) && bd[s] == base + 1) { *out_pt = 1; return s; }
        }
        if (f < 7) {
            int s = pr * 8 + f + 1;
            if (!is_rem(rlo, rhi, s) && bd[s] == base + 1) { *out_pt = 1; return s; }
        }
    }
    /* 2. Knight */
    for (int k = 0; k < 8; k++) {
        int nr = r + KN_DR[k];
        int nf = f + KN_DF[k];
        if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
            int s = nr * 8 + nf;
            if (!is_rem(rlo, rhi, s) && bd[s] == base + 2) { *out_pt = 2; return s; }
        }
    }
    /* 3. Bishop */
    for (int d = 0; d < 4; d++) {
        int nr = r + BI_DR[d];
        int nf = f + BI_DF[d];
        while (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
            int s = nr * 8 + nf;
            if (!is_rem(rlo, rhi, s) && bd[s] != 0) {
                if (bd[s] == base + 3) { *out_pt = 3; return s; }
                break;
            }
            nr += BI_DR[d];
            nf += BI_DF[d];
        }
    }
    /* 4. Rook */
    for (int d = 0; d < 4; d++) {
        int nr = r + RK_DR[d];
        int nf = f + RK_DF[d];
        while (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
            int s = nr * 8 + nf;
            if (!is_rem(rlo, rhi, s) && bd[s] != 0) {
                if (bd[s] == base + 4) { *out_pt = 4; return s; }
                break;
            }
            nr += RK_DR[d];
            nf += RK_DF[d];
        }
    }
    /* 5. Queen (diagonals then orthogonals) */
    for (int d = 0; d < 4; d++) {
        int nr = r + BI_DR[d];
        int nf = f + BI_DF[d];
        while (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
            int s = nr * 8 + nf;
            if (!is_rem(rlo, rhi, s) && bd[s] != 0) {
                if (bd[s] == base + 5) { *out_pt = 5; return s; }
                break;
            }
            nr += BI_DR[d];
            nf += BI_DF[d];
        }
    }
    for (int d = 0; d < 4; d++) {
        int nr = r + RK_DR[d];
        int nf = f + RK_DF[d];
        while (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
            int s = nr * 8 + nf;
            if (!is_rem(rlo, rhi, s) && bd[s] != 0) {
                if (bd[s] == base + 5) { *out_pt = 5; return s; }
                break;
            }
            nr += RK_DR[d];
            nf += RK_DF[d];
        }
    }
    /* 6. King */
    for (int k = 0; k < 8; k++) {
        int nr = r + KG_DR[k];
        int nf = f + KG_DF[k];
        if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
            int s = nr * 8 + nf;
            if (!is_rem(rlo, rhi, s) && bd[s] == base + 6) { *out_pt = 6; return s; }
        }
    }
    *out_pt = 0;
    return -1;
}

static int see_eval(const int *bd, int mv) {
    int fr = mv & 63;
    int to = (mv >> 6) & 63;
    int pr = (mv >> 12) & 7;
    int fl = (mv >> 15) & 7;
    int att_pt = (pr != 0) ? pr : ptype(bd[fr]);
    int cap_pt = (fl == 2) ? 1 : ptype(bd[to]);
    int gain[32];
    int d = 0;
    gain[0] = PVAL[cap_pt] + ((pr != 0) ? (PVAL[pr] - PVAL[1]) : 0);
    uint32_t rlo = 0, rhi = 0;
    if (fr < 32) rlo |= (1U << fr); else rhi |= (1U << (fr - 32));
    if (fl == 2) {
        int ep_sq = (bd[64] == 0) ? (to - 8) : (to + 8);
        if (ep_sq < 32) rlo |= (1U << ep_sq); else rhi |= (1U << (ep_sq - 32));
    }
    int side = bd[64] ^ 1;
    int cur_val = PVAL[att_pt];
    while (d < 31) {
        int npt = 0;
        int asq = least_val_attacker(bd, to, side, rlo, rhi, &npt);
        if (asq < 0) break;
        d++;
        gain[d] = cur_val - gain[d - 1];
        if (-gain[d - 1] < 0 && gain[d] < 0) break;
        if (asq < 32) rlo |= (1U << asq); else rhi |= (1U << (asq - 32));
        cur_val = PVAL[npt];
        side ^= 1;
    }
    while (d > 0) {
        int neg_prev = -gain[d - 1];
        gain[d - 1] = -(neg_prev > gain[d] ? neg_prev : gain[d]);
        d--;
    }
    return gain[0];
}

static int eval_pos(const int *bd) {
    int sc = 0;
    int wb = 0, bb = 0;
    for (int sq = 0; sq < 64; sq++) {
        int p = bd[sq];
        if (p == 0) continue;
        int pt = ptype(p);
        int ps = pside(p);
        int msq = (ps == 0) ? sq : (sq ^ 56);
        int v = PVAL[pt];
        if (pt == 1) v += PST_P[msq];
        else if (pt == 2) v += PST_N[msq];
        else if (pt == 3) { v += PST_B[msq]; if (ps == 0) wb++; else bb++; }
        else if (pt == 4) v += PST_R[msq];
        else if (pt == 5) v += PST_Q[msq];
        else if (pt == 6) v = PST_K[msq];
        if (ps == 0) sc += v; else sc -= v;
    }
    if (wb >= 2) sc += 30;
    if (bb >= 2) sc -= 30;
    return (bd[64] == 0) ? (sc + 10) : (-sc + 10);
}

static int make_move(int *bd, int mv) {
    int fr = mv & 63;
    int to = (mv >> 6) & 63;
    int pr = (mv >> 12) & 7;
    int fl = (mv >> 15) & 7;
    int us = bd[64];
    int p = bd[fr];
    int cap = bd[to];
    int old_cr = bd[65];
    int old_ep = bd[66];
    int undo = cap | (old_cr << 4) | ((old_ep + 1) << 8);
    bd[fr] = 0;
    bd[to] = (pr != 0) ? (us * 6 + pr) : p;
    if (fl == 2) {
        int ep_cap = (us == 0) ? (to - 8) : (to + 8);
        bd[ep_cap] = 0;
    } else if (fl == 3) {
        if (to == 6) { bd[7] = 0; bd[5] = 4; }
        else if (to == 2) { bd[0] = 0; bd[3] = 4; }
        else if (to == 62) { bd[63] = 0; bd[61] = 10; }
        else if (to == 58) { bd[56] = 0; bd[59] = 10; }
    }
    if (p == 6) bd[67] = to;
    else if (p == 12) bd[68] = to;
    bd[65] = old_cr & cmask(fr) & cmask(to);
    bd[66] = (fl == 4) ? ((us == 0) ? (fr + 8) : (fr - 8)) : -1;
    bd[64] = us ^ 1;
    return undo;
}

static void unmake_move(int *bd, int mv, int undo) {
    int fr = mv & 63;
    int to = (mv >> 6) & 63;
    int pr = (mv >> 12) & 7;
    int fl = (mv >> 15) & 7;
    int us = bd[64] ^ 1;
    int cap = undo & 15;
    int old_cr = (undo >> 4) & 15;
    int old_ep = ((undo >> 8) & 127) - 1;
    int p = (pr != 0) ? (us * 6 + 1) : bd[to];
    bd[fr] = p;
    bd[to] = cap;
    if (fl == 2) {
        int ep_cap = (us == 0) ? (to - 8) : (to + 8);
        bd[ep_cap] = (us == 0) ? 7 : 1;
    } else if (fl == 3) {
        if (to == 6) { bd[5] = 0; bd[7] = 4; }
        else if (to == 2) { bd[3] = 0; bd[0] = 4; }
        else if (to == 62) { bd[61] = 0; bd[63] = 10; }
        else if (to == 58) { bd[59] = 0; bd[56] = 10; }
    }
    if (p == 6) bd[67] = fr;
    else if (p == 12) bd[68] = fr;
    bd[65] = old_cr;
    bd[66] = old_ep;
    bd[64] = us;
}

static int gen_moves(const int *bd, int *mb, int base, int caps_only) {
    int us = bd[64];
    int opp = us ^ 1;
    int n = 0;
    for (int sq = 0; sq < 64; sq++) {
        int p = bd[sq];
        if (p == 0 || pside(p) != us) continue;
        int pt = ptype(p);
        int r = sq >> 3;
        int f = sq & 7;
        if (pt == 1) {
            int dir = (us == 0) ? 1 : -1;
            int start_r = (us == 0) ? 1 : 6;
            int promo_r = (us == 0) ? 6 : 1;
            int nr = r + dir;
            if (nr >= 0 && nr < 8) {
                int to = nr * 8 + f;
                if (bd[to] == 0) {
                    if (r == promo_r) {
                        mb[base + n++] = emv(sq, to, 5, 0);
                        if (!caps_only) {
                            mb[base + n++] = emv(sq, to, 4, 0);
                            mb[base + n++] = emv(sq, to, 3, 0);
                            mb[base + n++] = emv(sq, to, 2, 0);
                        }
                    } else if (!caps_only) {
                        mb[base + n++] = emv(sq, to, 0, 0);
                        if (r == start_r) {
                            int to2 = (r + 2 * dir) * 8 + f;
                            if (bd[to2] == 0) mb[base + n++] = emv(sq, to2, 0, 4);
                        }
                    }
                }
                for (int df = -1; df <= 1; df += 2) {
                    int nf = f + df;
                    if (nf >= 0 && nf < 8) {
                        int cto = nr * 8 + nf;
                        int tp = bd[cto];
                        if (tp != 0 && pside(tp) == opp) {
                            if (r == promo_r) {
                                mb[base + n++] = emv(sq, cto, 5, 1);
                                if (!caps_only) {
                                    mb[base + n++] = emv(sq, cto, 4, 1);
                                    mb[base + n++] = emv(sq, cto, 3, 1);
                                    mb[base + n++] = emv(sq, cto, 2, 1);
                                }
                            } else {
                                mb[base + n++] = emv(sq, cto, 0, 1);
                            }
                        } else if (cto == bd[66]) {
                            mb[base + n++] = emv(sq, cto, 0, 2);
                        }
                    }
                }
            }
        } else if (pt == 2) {
            for (int k = 0; k < 8; k++) {
                int nr = r + KN_DR[k], nf = f + KN_DF[k];
                if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
                    int to = nr * 8 + nf, tp = bd[to];
                    if (tp == 0) { if (!caps_only) mb[base + n++] = emv(sq, to, 0, 0); }
                    else if (pside(tp) == opp) mb[base + n++] = emv(sq, to, 0, 1);
                }
            }
        } else if (pt == 6) {
            for (int k = 0; k < 8; k++) {
                int nr = r + KG_DR[k], nf = f + KG_DF[k];
                if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
                    int to = nr * 8 + nf, tp = bd[to];
                    if (tp == 0) { if (!caps_only) mb[base + n++] = emv(sq, to, 0, 0); }
                    else if (pside(tp) == opp) mb[base + n++] = emv(sq, to, 0, 1);
                }
            }
            if (!caps_only) {
                int cr = bd[65];
                if (us == 0 && sq == 4) {
                    if ((cr & 1) && bd[5] == 0 && bd[6] == 0 && bd[7] == 4
                        && !is_attacked(bd, 4, 1) && !is_attacked(bd, 5, 1) && !is_attacked(bd, 6, 1)) {
                        mb[base + n++] = emv(4, 6, 0, 3);
                    }
                    if ((cr & 2) && bd[3] == 0 && bd[2] == 0 && bd[1] == 0 && bd[0] == 4
                        && !is_attacked(bd, 4, 1) && !is_attacked(bd, 3, 1) && !is_attacked(bd, 2, 1)) {
                        mb[base + n++] = emv(4, 2, 0, 3);
                    }
                } else if (us == 1 && sq == 60) {
                    if ((cr & 4) && bd[61] == 0 && bd[62] == 0 && bd[63] == 10
                        && !is_attacked(bd, 60, 0) && !is_attacked(bd, 61, 0) && !is_attacked(bd, 62, 0)) {
                        mb[base + n++] = emv(60, 62, 0, 3);
                    }
                    if ((cr & 8) && bd[59] == 0 && bd[58] == 0 && bd[57] == 0 && bd[56] == 10
                        && !is_attacked(bd, 60, 0) && !is_attacked(bd, 59, 0) && !is_attacked(bd, 58, 0)) {
                        mb[base + n++] = emv(60, 58, 0, 3);
                    }
                }
            }
        } else {
            if (pt == 3 || pt == 5) {
                for (int d = 0; d < 4; d++) {
                    int nr = r + BI_DR[d], nf = f + BI_DF[d];
                    while (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
                        int to = nr * 8 + nf, tp = bd[to];
                        if (tp == 0) { if (!caps_only) mb[base + n++] = emv(sq, to, 0, 0); }
                        else {
                            if (pside(tp) == opp) mb[base + n++] = emv(sq, to, 0, 1);
                            break;
                        }
                        nr += BI_DR[d]; nf += BI_DF[d];
                    }
                }
            }
            if (pt == 4 || pt == 5) {
                for (int d = 0; d < 4; d++) {
                    int nr = r + RK_DR[d], nf = f + RK_DF[d];
                    while (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
                        int to = nr * 8 + nf, tp = bd[to];
                        if (tp == 0) { if (!caps_only) mb[base + n++] = emv(sq, to, 0, 0); }
                        else {
                            if (pside(tp) == opp) mb[base + n++] = emv(sq, to, 0, 1);
                            break;
                        }
                        nr += RK_DR[d]; nf += RK_DF[d];
                    }
                }
            }
        }
    }
    return n;
}

typedef struct {
    int bd[69];
    int mb[MAX_PLY * BUF_STRIDE];
    int sb[MAX_PLY * BUF_STRIDE];
    int killers[MAX_PLY * 2];
    int history[13 * 64];
    int64_t nodes;
    int64_t qnodes;
    int64_t see_evals;
    int64_t pos_nodes;
    int64_t budget;
    int aborted;
    int root_best;
} SearchState;

static int pick_next(int *mb, int *sb, int base, int i, int n) {
    int bi = i;
    int bs = sb[base + i];
    for (int j = i + 1; j < n; j++) {
        int s = sb[base + j];
        if (s > bs) { bs = s; bi = j; }
    }
    if (bi != i) {
        int tm = mb[base + i]; mb[base + i] = mb[base + bi]; mb[base + bi] = tm;
        int ts = sb[base + i]; sb[base + i] = sb[base + bi]; sb[base + bi] = ts;
    }
    return mb[base + i];
}

static int quiesce(SearchState *st, int alpha, int beta, int ply) {
    st->nodes++;
    st->qnodes++;
    st->pos_nodes++;
    if (st->pos_nodes >= st->budget) { st->aborted = 1; return 0; }
    int sp = eval_pos(st->bd);
    if (sp >= beta) return beta;
    if (sp > alpha) alpha = sp;
    if (ply >= MAX_PLY - 1) return sp;
    int base = ply * BUF_STRIDE;
    int n = gen_moves(st->bd, st->mb, base, 1);
    for (int i = 0; i < n; i++) {
        int mv = st->mb[base + i];
        int fr = mv & 63, to = (mv >> 6) & 63, fl = (mv >> 15) & 7;
        int vic = (fl == 2) ? 1 : ptype(st->bd[to]);
        int att = ptype(st->bd[fr]);
        int see = see_eval(st->bd, mv);
        st->see_evals++;
        st->sb[base + i] = (see < 0) ? -1000000 : (PVAL[vic] * 16 - PVAL[att] + see);
    }
    int us = st->bd[64];
    int opp = us ^ 1;
    for (int i = 0; i < n; i++) {
        int mv = pick_next(st->mb, st->sb, base, i, n);
        if (st->sb[base + i] < -500000) break; /* SEE pruning in quiescence */
        int undo = make_move(st->bd, mv);
        int ksq = (us == 0) ? st->bd[67] : st->bd[68];
        if (is_attacked(st->bd, ksq, opp)) {
            unmake_move(st->bd, mv, undo);
            continue;
        }
        int sc = -quiesce(st, -beta, -alpha, ply + 1);
        unmake_move(st->bd, mv, undo);
        if (st->aborted) return 0;
        if (sc >= beta) return beta;
        if (sc > alpha) alpha = sc;
    }
    return alpha;
}

static int alphabeta(SearchState *st, int depth, int alpha, int beta, int ply, int pv_hint) {
    if (depth <= 0) return quiesce(st, alpha, beta, ply);
    st->nodes++;
    st->pos_nodes++;
    if (st->pos_nodes >= st->budget) { st->aborted = 1; return 0; }
    if (ply >= MAX_PLY - 1) return eval_pos(st->bd);
    int base = ply * BUF_STRIDE;
    int n = gen_moves(st->bd, st->mb, base, 0);
    int k1 = st->killers[ply * 2];
    int k2 = st->killers[ply * 2 + 1];
    for (int i = 0; i < n; i++) {
        int mv = st->mb[base + i];
        int fr = mv & 63, to = (mv >> 6) & 63, pr = (mv >> 12) & 7, fl = (mv >> 15) & 7;
        if (mv == pv_hint && pv_hint != 0) {
            st->sb[base + i] = 2000000;
        } else if (fl == 1 || fl == 2 || pr != 0) {
            int vic = (fl == 2) ? 1 : ptype(st->bd[to]);
            int att = ptype(st->bd[fr]);
            int see = see_eval(st->bd, mv);
            st->see_evals++;
            int mvv = PVAL[vic] * 16 - PVAL[att];
            st->sb[base + i] = (see >= 0) ? (1000000 + mvv + see) : (-100000 + see);
        } else if (mv == k1) {
            st->sb[base + i] = 900000;
        } else if (mv == k2) {
            st->sb[base + i] = 800000;
        } else {
            int p = st->bd[fr];
            st->sb[base + i] = st->history[p * 64 + to];
        }
    }
    int us = st->bd[64];
    int opp = us ^ 1;
    int legal = 0;
    int best_sc = -35000;
    int best_mv = 0;
    for (int i = 0; i < n; i++) {
        int mv = pick_next(st->mb, st->sb, base, i, n);
        int fr = mv & 63, to = (mv >> 6) & 63, pr = (mv >> 12) & 7, fl = (mv >> 15) & 7;
        int moved_p = st->bd[fr];
        int undo = make_move(st->bd, mv);
        int ksq = (us == 0) ? st->bd[67] : st->bd[68];
        if (is_attacked(st->bd, ksq, opp)) {
            unmake_move(st->bd, mv, undo);
            continue;
        }
        legal++;
        int sc = -alphabeta(st, depth - 1, -beta, -alpha, ply + 1, 0);
        unmake_move(st->bd, mv, undo);
        if (st->aborted) return 0;
        if (sc > best_sc) {
            best_sc = sc;
            best_mv = mv;
        }
        if (sc > alpha) alpha = sc;
        if (alpha >= beta) {
            if (fl != 1 && fl != 2 && pr == 0) {
                if (mv != st->killers[ply * 2]) {
                    st->killers[ply * 2 + 1] = st->killers[ply * 2];
                    st->killers[ply * 2] = mv;
                }
                int hidx = moved_p * 64 + to;
                int nh = st->history[hidx] + depth * depth;
                st->history[hidx] = (nh > 600000) ? 600000 : nh;
            }
            break;
        }
    }
    if (legal == 0) {
        int ksq = (us == 0) ? st->bd[67] : st->bd[68];
        return is_attacked(st->bd, ksq, opp) ? (-30000 + ply) : 0;
    }
    if (ply == 0) st->root_best = best_mv;
    return best_sc;
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        int v = atoi(argv[1]);
        if (v > 0 && v <= 1000000) scale = v;
    }
    SearchState *st = (SearchState *)calloc(1, sizeof(SearchState));
    if (!st) return 1;
    st->budget = (int64_t)BASE_BUDGET * (int64_t)scale;
    U64 chk = {3421674724U, 2216829733U};
    int best_moves[4] = {0, 0, 0, 0};
    int64_t score_sum = 0;

    for (int pi = 0; pi < 4; pi++) {
        load_fen(st->bd, FENS[pi]);
        for (int i = 0; i < MAX_PLY * 2; i++) st->killers[i] = 0;
        for (int i = 0; i < 13 * 64; i++) st->history[i] = 0;
        st->pos_nodes = 0;
        st->aborted = 0;
        st->root_best = 0;
        int cur_best = 0;
        int cur_score = 0;
        for (int d = 1; d <= 12; d++) {
            int sc = alphabeta(st, d, -35000, 35000, 0, cur_best);
            if (st->aborted) break;
            cur_best = st->root_best;
            cur_score = sc;
            chk = fnv_i64(chk, (int64_t)pi);
            chk = fnv_i64(chk, (int64_t)d);
            chk = fnv_i64(chk, (int64_t)cur_best);
            chk = fnv_i64(chk, (int64_t)cur_score);
            if (st->pos_nodes >= st->budget) break;
        }
        best_moves[pi] = cur_best;
        score_sum += (int64_t)cur_score;
    }
    chk = fnv_i64(chk, st->nodes);
    chk = fnv_i64(chk, st->qnodes);
    chk = fnv_i64(chk, st->see_evals);
    chk = fnv_i64(chk, score_sum);

    printf("chess_ab_quiesce_see scale=%d nodes=%lld qnodes=%lld see_evals=%lld best_moves=%d,%d,%d,%d score_sum=%lld checksum=%08x%08x\n",
           scale, (long long)st->nodes, (long long)st->qnodes, (long long)st->see_evals,
           best_moves[0], best_moves[1], best_moves[2], best_moves[3],
           (long long)score_sum, chk.hi, chk.lo);
    free(st);
    return 0;
}
