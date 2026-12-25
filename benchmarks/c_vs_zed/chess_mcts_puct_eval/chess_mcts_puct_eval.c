/*
 * AlphaZero-Style PUCT Monte Carlo Tree Search over Tactical Chess Positions
 * C99 reference implementation (bit-identical to chess_mcts_puct_eval.zed).
 *
 * Implements incremental 8x8 chess make/unmake, legal move generation (including
 * castling, en-passant, and promotions), a static dual-head neural-like evaluator
 * (8->6->1 ReLU MLP + residual skip + Pade-[3/3] tanh value head, and tactical
 * Pade-[0/3] Boltzmann policy prior head), flat-arena PUCT tree search, and
 * 64-bit FNV-1a checksum verification across 4 deterministic tactical positions.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    BD_LEN = 69,
    BD_SIDE = 64,
    BD_CASTLE = 65,
    BD_EP = 66,
    BD_WK = 67,
    BD_BK = 68,
    MAX_MOVES = 128,
    MAX_DEPTH = 48,
    NUM_POS = 4,
    BASE_SIMS = 128
};

static const int64_t MAT[7] = {0, 100, 320, 330, 500, 900, 20000};

static const int64_t DR[16] = {
    -1, -1, 1, 1, -1, 1, 0, 0, -2, -2, -1, -1, 1, 1, 2, 2
};

static const int64_t DF[16] = {
    -1, 1, -1, 1, 0, 0, -1, 1, -1, 1, -2, 2, -2, 2, -1, 1
};

static const char *const FENS[NUM_POS] = {
    "r3k2r/p1ppqpb1/bn2pnp1/3PN3/1p2P3/2N2Q1p/PPPBBPPP/R3K2R w KQkq - 0 1",
    "r1bq1rk1/ppp2ppp/2n1pn2/3p4/1bPP4/2NBPN2/PP3PPP/R1BQK2R w KQ - 0 1",
    "4r1k1/p4ppp/1p6/2pP4/2P5/1P3N2/P4PPP/4R1K1 w - - 0 1",
    "r2q1rk1/pp1bbppp/2n1pn2/2pp4/3P4/2PBPN2/PP1N1PPP/R1BQ1RK1 b - - 0 1"
};

/* 6x8 hidden-layer weights (row-major) for static neural-like value head. */
static const double W1[48] = {
     0.65,  0.40,  0.25,  0.30,  0.20,  0.15,  0.10,  0.12,
    -0.55, -0.35, -0.20, -0.25, -0.15, -0.10, -0.12, -0.08,
     0.30,  0.55,  0.45,  0.15,  0.35,  0.25,  0.20,  0.10,
    -0.25, -0.50, -0.40, -0.20, -0.30, -0.20, -0.18, -0.05,
     0.20,  0.15,  0.35,  0.60,  0.15,  0.40,  0.25,  0.15,
    -0.20, -0.15, -0.30, -0.55, -0.10, -0.35, -0.22, -0.10
};

static const double B1[6] = {0.05, 0.05, 0.02, 0.02, 0.03, 0.03};
static const double W2[6] = {0.55, -0.55, 0.35, -0.35, 0.30, -0.30};

typedef struct {
    int64_t hi;
    int64_t lo;
} U64;

typedef struct {
    int64_t cap;
    int64_t castle;
    int64_t ep;
} Undo;

typedef struct {
    int64_t *nd;  /* [cap_n * 3]: first_edge, num_edges, visits */
    int64_t *ei;  /* [cap_e * 3]: mv, child, visits */
    double *ef;   /* [cap_e * 2]: w_sum, prior */
    int64_t n_cnt;
    int64_t e_cnt;
    int64_t cap_n;
    int64_t cap_e;
} Tree;

static int64_t emv(int64_t fr, int64_t to, int64_t pr, int64_t fl) {
    return fr + (to << 6) + (pr << 12) + (fl << 15);
}

static int64_t cmask(int64_t q) {
    if (q == 0) return 13;
    if (q == 4) return 12;
    if (q == 7) return 14;
    if (q == 56) return 7;
    if (q == 60) return 3;
    if (q == 63) return 11;
    return 15;
}

static int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5);
}

static double sqrt_f64(double x) {
    if (x <= 0.0) return 0.0;
    double g = (x >= 1.0) ? x * 0.5 : 1.0;
    for (int k = 0; k < 24; k++) {
        g = 0.5 * (g + x / g);
    }
    return g;
}

static U64 fnv_u32(U64 h, int64_t v) {
    int64_t hi = h.hi;
    int64_t lo = h.lo;
    for (int k = 0; k < 4; k++) {
        int64_t x = lo ^ ((v >> (k * 8)) & 255);
        int64_t p = x * 435;
        hi = (hi * 435 + (p >> 32) + (x & 16777215) * 256) & 4294967295LL;
        lo = p & 4294967295LL;
    }
    U64 out = {hi, lo};
    return out;
}

static U64 fnv_i64(U64 h, int64_t v) {
    h = fnv_u32(h, v & 4294967295LL);
    return fnv_u32(h, (v >> 32) & 4294967295LL);
}

static void fnv_hex(U64 h, char out[17]) {
    static const char HEX[] = "0123456789abcdef";
    for (int i = 0; i < 16; i++) {
        int64_t w = (i < 8) ? h.hi : h.lo;
        int64_t d = (w >> ((7 - (i & 7)) * 4)) & 15;
        out[i] = HEX[d];
    }
    out[16] = '\0';
}

static void fmt_uci(int64_t mv, char out[6]) {
    static const char PRCH[] = "  nbrq";
    out[0] = (char)('a' + (mv & 7));
    out[1] = (char)('1' + ((mv >> 3) & 7));
    out[2] = (char)('a' + ((mv >> 6) & 7));
    out[3] = (char)('1' + ((mv >> 9) & 7));
    int64_t pr = (mv >> 12) & 7;
    if (pr >= 2 && pr <= 5) {
        out[4] = PRCH[pr];
        out[5] = '\0';
    } else {
        out[4] = '\0';
    }
}

static void fmt_f4(int64_t v_e4, char out[24]) {
    int64_t neg = (v_e4 < 0) ? 1 : 0;
    int64_t a = neg ? -v_e4 : v_e4;
    int64_t ip = a / 10000;
    int64_t fp = a % 10000;
    if (neg) {
        snprintf(out, 24, "-%lld.%04lld", (long long)ip, (long long)fp);
    } else {
        snprintf(out, 24, "%lld.%04lld", (long long)ip, (long long)fp);
    }
}

static int64_t b2p(int64_t b) {
    if (b == 80) return 1;
    if (b == 78) return 2;
    if (b == 66) return 3;
    if (b == 82) return 4;
    if (b == 81) return 5;
    if (b == 75) return 6;
    if (b == 112) return 9;
    if (b == 110) return 10;
    if (b == 98) return 11;
    if (b == 114) return 12;
    if (b == 113) return 13;
    if (b == 107) return 14;
    return 0;
}

static void parse_fen(const char *fen, int64_t bd[BD_LEN]) {
    for (int i = 0; i < BD_LEN; i++) bd[i] = 0;
    bd[BD_EP] = -1;
    int64_t sec = 0;
    int64_t rf = 56;
    for (int i = 0; fen[i] != '\0' && sec < 4; i++) {
        int64_t b = (unsigned char)fen[i];
        if (b == 32) {
            sec++;
        } else if (sec == 0) {
            if (b == 47) {
                rf -= 16;
            } else if (b >= 49 && b <= 56) {
                rf += b - 48;
            } else {
                int64_t p = b2p(b);
                if (p != 0) {
                    bd[rf] = p;
                    if (p == 6) bd[BD_WK] = rf;
                    else if (p == 14) bd[BD_BK] = rf;
                }
                rf++;
            }
        } else if (sec == 1) {
            bd[BD_SIDE] = (b == 98) ? 1 : 0;
        } else if (sec == 2) {
            if (b == 75) bd[BD_CASTLE] |= 1;
            else if (b == 81) bd[BD_CASTLE] |= 2;
            else if (b == 107) bd[BD_CASTLE] |= 4;
            else if (b == 113) bd[BD_CASTLE] |= 8;
        } else if (b >= 97 && b <= 104 && fen[i + 1] >= '1' && fen[i + 1] <= '8') {
            bd[BD_EP] = ((int64_t)fen[i + 1] - 49) * 8 + (b - 97);
        }
    }
}

static int is_attacked(const int64_t bd[BD_LEN], int64_t sq, int64_t by) {
    int64_t r = sq >> 3;
    int64_t f = sq & 7;
    int64_t pr = (by == 0) ? r - 1 : r + 1;
    int64_t pw = 1 + by * 8;
    if (pr >= 0 && pr < 8) {
        if (f > 0 && bd[pr * 8 + f - 1] == pw) return 1;
        if (f < 7 && bd[pr * 8 + f + 1] == pw) return 1;
    }
    for (int d = 0; d < 8; d++) {
        int64_t kr = r + DR[8 + d];
        int64_t kf = f + DF[8 + d];
        if (kr >= 0 && kr < 8 && kf >= 0 && kf < 8 && bd[kr * 8 + kf] == 2 + by * 8) {
            return 1;
        }
        int64_t dr = DR[d];
        int64_t df = DF[d];
        int64_t nr = r + dr;
        int64_t nf = f + df;
        if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8 && bd[nr * 8 + nf] == 6 + by * 8) {
            return 1;
        }
        int64_t sl = (d < 4 ? 3 : 4) + by * 8;
        int64_t qn = 5 + by * 8;
        while (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
            int64_t p = bd[nr * 8 + nf];
            if (p != 0) {
                if (p == qn || p == sl) return 1;
                break;
            }
            nr += dr;
            nf += df;
        }
    }
    return 0;
}

static Undo make_mv(int64_t bd[BD_LEN], int64_t mv) {
    int64_t fr = mv & 63;
    int64_t to = (mv >> 6) & 63;
    int64_t pr = (mv >> 12) & 7;
    int64_t fl = (mv >> 15) & 7;
    int64_t sd = bd[BD_SIDE];
    Undo u = {bd[to], bd[BD_CASTLE], bd[BD_EP]};
    int64_t pc = bd[fr];
    bd[fr] = 0;
    if (fl == 2) {
        int64_t csq = (sd == 0) ? to - 8 : to + 8;
        u.cap = bd[csq];
        bd[csq] = 0;
    }
    int64_t pl = (pr != 0) ? (pr + sd * 8) : pc;
    bd[to] = pl;
    if (fl == 3) {
        if (to == 6) { bd[7] = 0; bd[5] = 4; }
        else if (to == 2) { bd[0] = 0; bd[3] = 4; }
        else if (to == 62) { bd[63] = 0; bd[61] = 12; }
        else { bd[56] = 0; bd[59] = 12; }
    }
    if ((pc & 7) == 6) {
        if (sd == 0) bd[BD_WK] = to;
        else bd[BD_BK] = to;
    }
    bd[BD_CASTLE] &= cmask(fr) & cmask(to);
    bd[BD_EP] = (fl == 4) ? ((fr + to) >> 1) : -1;
    bd[BD_SIDE] = 1 - sd;
    return u;
}

static void unmake_mv(int64_t bd[BD_LEN], int64_t mv, Undo u) {
    int64_t fr = mv & 63;
    int64_t to = (mv >> 6) & 63;
    int64_t pr = (mv >> 12) & 7;
    int64_t fl = (mv >> 15) & 7;
    int64_t sd = 1 - bd[BD_SIDE];
    bd[BD_SIDE] = sd;
    bd[BD_CASTLE] = u.castle;
    bd[BD_EP] = u.ep;
    int64_t pc = (pr != 0) ? (1 + sd * 8) : bd[to];
    bd[fr] = pc;
    if (fl == 2) {
        bd[to] = 0;
        int64_t csq = (sd == 0) ? to - 8 : to + 8;
        bd[csq] = u.cap;
    } else {
        bd[to] = u.cap;
    }
    if (fl == 3) {
        if (to == 6) { bd[5] = 0; bd[7] = 4; }
        else if (to == 2) { bd[3] = 0; bd[0] = 4; }
        else if (to == 62) { bd[61] = 0; bd[63] = 12; }
        else { bd[59] = 0; bd[56] = 12; }
    }
    if ((pc & 7) == 6) {
        if (sd == 0) bd[BD_WK] = fr;
        else bd[BD_BK] = fr;
    }
}

static int64_t push_mv(int64_t mvs[MAX_MOVES], int64_t cnt, int64_t mv) {
    if (cnt < MAX_MOVES) {
        mvs[cnt] = mv;
        return cnt + 1;
    }
    return cnt;
}

static int64_t gen_pawn(const int64_t bd[BD_LEN], int64_t mvs[MAX_MOVES], int64_t cnt, int64_t sq) {
    int64_t sd = bd[BD_SIDE];
    int64_t r = sq >> 3;
    int64_t f = sq & 7;
    int64_t dr = (sd == 0) ? 1 : -1;
    int64_t pr = (sd == 0) ? 7 : 0;
    int64_t sr = (sd == 0) ? 1 : 6;
    int64_t nr = r + dr;
    if (nr < 0 || nr >= 8) return cnt;
    int64_t to = nr * 8 + f;
    if (bd[to] == 0) {
        if (nr == pr) {
            cnt = push_mv(mvs, cnt, emv(sq, to, 5, 0));
            cnt = push_mv(mvs, cnt, emv(sq, to, 2, 0));
        } else {
            cnt = push_mv(mvs, cnt, emv(sq, to, 0, 0));
            int64_t to2 = (r + dr * 2) * 8 + f;
            if (r == sr && bd[to2] == 0) {
                cnt = push_mv(mvs, cnt, emv(sq, to2, 0, 4));
            }
        }
    }
    for (int k = 0; k < 2; k++) {
        int64_t nf = f + (k == 0 ? -1 : 1);
        if (nf < 0 || nf >= 8) continue;
        int64_t ct = nr * 8 + nf;
        int64_t tp = bd[ct];
        if (tp != 0 && (tp >> 3) != sd) {
            if (nr == pr) {
                cnt = push_mv(mvs, cnt, emv(sq, ct, 5, 1));
                cnt = push_mv(mvs, cnt, emv(sq, ct, 2, 1));
            } else {
                cnt = push_mv(mvs, cnt, emv(sq, ct, 0, 1));
            }
        } else if (ct == bd[BD_EP]) {
            cnt = push_mv(mvs, cnt, emv(sq, ct, 0, 2));
        }
    }
    return cnt;
}

static int64_t gen_piece(
    const int64_t bd[BD_LEN], int64_t mvs[MAX_MOVES], int64_t cnt, int64_t sq, int64_t pt
) {
    int64_t sd = bd[BD_SIDE];
    int64_t r = sq >> 3;
    int64_t f = sq & 7;
    int64_t d0 = (pt == 2) ? 8 : ((pt == 4) ? 4 : 0);
    int64_t d1 = (pt == 2) ? 16 : ((pt == 3) ? 4 : 8);
    int slider = (pt >= 3 && pt <= 5);
    for (int64_t d = d0; d < d1; d++) {
        int64_t dr = DR[d];
        int64_t df = DF[d];
        int64_t nr = r + dr;
        int64_t nf = f + df;
        while (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
            int64_t to = nr * 8 + nf;
            int64_t tp = bd[to];
            if (tp == 0) {
                cnt = push_mv(mvs, cnt, emv(sq, to, 0, 0));
            } else {
                if ((tp >> 3) != sd) {
                    cnt = push_mv(mvs, cnt, emv(sq, to, 0, 1));
                }
                break;
            }
            if (!slider) break;
            nr += dr;
            nf += df;
        }
    }
    return cnt;
}

static int64_t gen_legal(int64_t bd[BD_LEN], int64_t out[MAX_MOVES]) {
    int64_t pseudo[MAX_MOVES];
    int64_t cnt = 0;
    int64_t sd = bd[BD_SIDE];
    int64_t c = bd[BD_CASTLE];
    int64_t opp = 1 - sd;
    for (int64_t sq = 0; sq < 64; sq++) {
        int64_t p = bd[sq];
        if (p != 0 && (p >> 3) == sd) {
            int64_t pt = p & 7;
            if (pt == 1) cnt = gen_pawn(bd, pseudo, cnt, sq);
            else cnt = gen_piece(bd, pseudo, cnt, sq, pt);
        }
    }
    int64_t ks = (sd == 0) ? 4 : 60;
    int64_t kb = (sd == 0) ? 1 : 4;
    int64_t qb = (sd == 0) ? 2 : 8;
    if ((c & kb) != 0 && bd[ks + 1] == 0 && bd[ks + 2] == 0
        && !is_attacked(bd, ks, opp)
        && !is_attacked(bd, ks + 1, opp)
        && !is_attacked(bd, ks + 2, opp)) {
        cnt = push_mv(pseudo, cnt, emv(ks, ks + 2, 0, 3));
    }
    if ((c & qb) != 0 && bd[ks - 1] == 0 && bd[ks - 2] == 0 && bd[ks - 3] == 0
        && !is_attacked(bd, ks, opp)
        && !is_attacked(bd, ks - 1, opp)
        && !is_attacked(bd, ks - 2, opp)) {
        cnt = push_mv(pseudo, cnt, emv(ks, ks - 2, 0, 3));
    }
    int64_t legal = 0;
    for (int64_t i = 0; i < cnt; i++) {
        int64_t mv = pseudo[i];
        Undo u = make_mv(bd, mv);
        int64_t ksq = (sd == 0) ? bd[BD_WK] : bd[BD_BK];
        if (!is_attacked(bd, ksq, opp)) {
            out[legal++] = mv;
        }
        unmake_mv(bd, mv, u);
    }
    return legal;
}

static int64_t pst_val(int64_t pt, int64_t sq, int64_t c) {
    int64_t r = (c == 0) ? (sq >> 3) : (7 - (sq >> 3));
    int64_t f = sq & 7;
    int64_t cf = (f <= 3) ? f : (7 - f);
    int64_t cr = (r <= 3) ? r : (7 - r);
    if (pt == 1) {
        return r * 6 + (r >= 5 ? (r - 4) * 20 : 0)
            + ((r >= 2 && r <= 5) ? (cf >= 2 ? 14 : cf * 3) : 0);
    }
    if (pt == 2) return (cf + cr) * 10 - 20;
    if (pt == 3) return (cf + cr) * 5 - 10 + (r == 0 ? -10 : 0);
    if (pt == 4) return (r == 6 ? 25 : 0) + cf * 4;
    if (pt == 5) return (cf + cr) * 3 - 6;
    if (r == 0) return (f <= 2 || f >= 6) ? 24 : -12;
    return -20 - r * 8;
}

static int64_t king_safety(const int64_t bd[BD_LEN], int64_t c, int64_t ksq) {
    int64_t kr = ksq >> 3;
    int64_t kf = ksq & 7;
    int64_t dir = (c == 0) ? 1 : -1;
    int64_t fp = 1 + c * 8;
    int64_t sc = 0;
    for (int d = 0; d < 8; d++) {
        int64_t sh = 0;
        if (d < 3 && kf + d - 1 >= 0 && kf + d - 1 < 8) {
            int64_t nf = kf + d - 1;
            int64_t r1 = kr + dir;
            int64_t r2 = kr + dir * 2;
            if (r1 >= 0 && r1 < 8 && bd[r1 * 8 + nf] == fp) sh = 18;
            else if (r2 >= 0 && r2 < 8 && bd[r2 * 8 + nf] == fp) sh = 9;
            else sh = -14;
        }
        int64_t nr = kr + DR[d];
        int64_t nf = kf + DF[d];
        int64_t p = (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) ? bd[nr * 8 + nf] : 0;
        int64_t pt = p & 7;
        int64_t aw = 0;
        if (p != 0 && (p >> 3) == 1 - c) {
            if (pt == 2 || pt == 3) aw = 12;
            else if (pt == 4) aw = 18;
            else if (pt == 5) aw = 30;
        }
        sc += sh - aw;
    }
    return sc;
}

static double nn_eval(const int64_t bd[BD_LEN]) {
    int64_t mat_d = 0, pst_d = 0, pawn_d = 0, ctr_d = 0, dev_d = 0, r7_d = 0;
    int64_t wb = 0, bb = 0;
    for (int64_t sq = 0; sq < 64; sq++) {
        int64_t p = bd[sq];
        if (p == 0) continue;
        int64_t c = p >> 3;
        int64_t pt = p & 7;
        int64_t sg = (c == 0) ? 1 : -1;
        int64_t r = (c == 0) ? (sq >> 3) : (7 - (sq >> 3));
        int64_t f = sq & 7;
        mat_d += sg * MAT[pt];
        pst_d += sg * pst_val(pt, sq, c);
        if (pt == 1) pawn_d += sg * (r * 8 + ((f >= 2 && f <= 5) ? 6 : 0));
        if (pt == 3) {
            if (c == 0) wb++;
            else bb++;
        }
        if (pt == 4 && r == 6) r7_d += sg * 30;
        if ((pt == 2 || pt == 3) && r > 0) dev_d += sg;
        if (r >= 2 && r <= 5 && f >= 2 && f <= 5) {
            ctr_d += sg * ((r >= 3 && r <= 4 && f >= 3 && f <= 4) ? 2 : 1);
        }
    }
    int64_t ks_d = king_safety(bd, 0, bd[BD_WK]) - king_safety(bd, 1, bd[BD_BK]);
    int64_t bp_d = (wb >= 2 ? 35 : 0) - (bb >= 2 ? 35 : 0) + r7_d;
    double sg_sd = (bd[BD_SIDE] == 0) ? 1.0 : -1.0;
    double feat[8];
    feat[0] = sg_sd * (double)mat_d / 1000.0;
    feat[1] = sg_sd * (double)pst_d / 400.0;
    feat[2] = sg_sd * (double)pawn_d / 200.0;
    feat[3] = sg_sd * (double)ks_d / 200.0;
    feat[4] = sg_sd * (double)ctr_d / 12.0;
    feat[5] = sg_sd * (double)bp_d / 80.0;
    feat[6] = sg_sd * (double)dev_d / 12.0;
    feat[7] = 0.15;

    double z = 0.85 * feat[0] + 0.35 * feat[1] + 0.25 * feat[3];
    for (int j = 0; j < 6; j++) {
        double acc = B1[j];
        for (int i = 0; i < 8; i++) {
            acc += W1[j * 8 + i] * feat[i];
        }
        if (acc > 0.0) z += W2[j] * acc;
    }
    if (z > 2.95) z = 2.95;
    else if (z < -2.95) z = -2.95;
    double z2 = z * z;
    return z * (27.0 + z2) / (27.0 + 9.0 * z2);
}

static double move_logit(const int64_t bd[BD_LEN], int64_t mv) {
    int64_t fr = mv & 63;
    int64_t to = (mv >> 6) & 63;
    int64_t pr = (mv >> 12) & 7;
    int64_t fl = (mv >> 15) & 7;
    int64_t sd = bd[BD_SIDE];
    int64_t pc = bd[fr];
    int64_t pt = pc & 7;
    double sc = (double)(pst_val(pt, to, sd) - pst_val(pt, fr, sd)) / 80.0;
    if (fl == 1 || fl == 2) {
        int64_t vic = (fl == 2) ? 1 : (bd[to] & 7);
        sc += 1.4 + (double)(MAT[vic] * 10 - MAT[pt]) / 1200.0;
    }
    if (pr != 0) sc += (pr == 5) ? 2.2 : 0.8;
    if (fl == 3) sc += 0.9;
    int64_t tr = to >> 3;
    int64_t tf = to & 7;
    if (tr >= 3 && tr <= 4 && tf >= 3 && tf <= 4) sc += 0.25;
    else if (tr >= 2 && tr <= 5 && tf >= 2 && tf <= 5) sc += 0.10;
    int64_t oksq = (sd == 0) ? bd[BD_BK] : bd[BD_WK];
    int64_t dr = tr - (oksq >> 3);
    int64_t df = tf - (oksq & 7);
    int64_t dist = (dr < 0 ? -dr : dr) + (df < 0 ? -df : df);
    sc += 0.30 / (1.0 + (double)dist);
    return sc;
}

static double expand_node(Tree *t, int64_t u, int64_t bd[BD_LEN]) {
    int64_t mvs[MAX_MOVES];
    int64_t n = gen_legal(bd, mvs);
    int64_t sd = bd[BD_SIDE];
    if (n == 0) {
        t->nd[u * 3] = t->e_cnt;
        t->nd[u * 3 + 1] = 0;
        int64_t ksq = (sd == 0) ? bd[BD_WK] : bd[BD_BK];
        return is_attacked(bd, ksq, 1 - sd) ? -1.0 : 0.0;
    }
    double logits[MAX_MOVES];
    double max_l = -1e9;
    for (int64_t i = 0; i < n; i++) {
        double l = move_logit(bd, mvs[i]);
        logits[i] = l;
        if (l > max_l) max_l = l;
    }
    double ws[MAX_MOVES];
    double sum_w = 0.0;
    for (int64_t i = 0; i < n; i++) {
        double d = (max_l - logits[i]) * 0.75;
        double w = 1.0 / (1.0 + d + 0.5 * d * d + (1.0 / 6.0) * d * d * d);
        ws[i] = w;
        sum_w += w;
    }
    int64_t fe = t->e_cnt;
    int64_t lim = (fe + n <= t->cap_e) ? n : (t->cap_e - fe);
    t->nd[u * 3] = fe;
    t->nd[u * 3 + 1] = lim;
    for (int64_t i = 0; i < lim; i++) {
        int64_t e = fe + i;
        t->ei[e * 3] = mvs[i];
        t->ei[e * 3 + 1] = -1;
        t->ei[e * 3 + 2] = 0;
        t->ef[e * 2] = 0.0;
        t->ef[e * 2 + 1] = ws[i] / sum_w;
    }
    t->e_cnt = fe + lim;
    return nn_eval(bd);
}

static int64_t select_puct(const Tree *t, int64_t u) {
    int64_t fe = t->nd[u * 3];
    int64_t ne = t->nd[u * 3 + 1];
    int64_t un = t->nd[u * 3 + 2];
    double sq_n = sqrt_f64((double)(un > 0 ? un : 1));
    int64_t best_e = fe;
    double best_s = -1e9;
    for (int64_t i = 0; i < ne; i++) {
        int64_t e = fe + i;
        int64_t en = t->ei[e * 3 + 2];
        double q = (en > 0) ? (t->ef[e * 2] / (double)en) : 0.0;
        double p = t->ef[e * 2 + 1];
        double sc = q + 1.5 * p * sq_n / (double)(1 + en);
        if (sc > best_s) {
            best_s = sc;
            best_e = e;
        }
    }
    return best_e;
}

static void mcts_sim(Tree *t, int64_t bd[BD_LEN]) {
    int64_t path_u[MAX_DEPTH];
    int64_t path_e[MAX_DEPTH];
    Undo undos[MAX_DEPTH];
    int64_t u = 0;
    int64_t depth = 0;
    while (depth < MAX_DEPTH) {
        int64_t fe = t->nd[u * 3];
        int64_t ne = t->nd[u * 3 + 1];
        if (fe < 0 || ne == 0) break;
        int64_t e = select_puct(t, u);
        int64_t mv = t->ei[e * 3];
        path_u[depth] = u;
        path_e[depth] = e;
        undos[depth] = make_mv(bd, mv);
        depth++;
        int64_t ch = t->ei[e * 3 + 1];
        if (ch < 0) {
            if (t->n_cnt < t->cap_n) {
                ch = t->n_cnt++;
                t->nd[ch * 3] = -1;
                t->nd[ch * 3 + 1] = 0;
                t->nd[ch * 3 + 2] = 0;
                t->ei[e * 3 + 1] = ch;
                u = ch;
            }
            break;
        }
        u = ch;
    }
    double val = 0.0;
    if (t->nd[u * 3] < 0) {
        val = expand_node(t, u, bd);
    } else if (t->nd[u * 3 + 1] == 0) {
        int64_t sd = bd[BD_SIDE];
        int64_t ksq = (sd == 0) ? bd[BD_WK] : bd[BD_BK];
        val = is_attacked(bd, ksq, 1 - sd) ? -1.0 : 0.0;
    } else {
        val = nn_eval(bd);
    }
    t->nd[u * 3 + 2]++;
    for (int64_t k = depth - 1; k >= 0; k--) {
        int64_t e = path_e[k];
        int64_t pu = path_u[k];
        unmake_mv(bd, t->ei[e * 3], undos[k]);
        val = -val;
        t->ei[e * 3 + 2]++;
        t->ef[e * 2] += val;
        t->nd[pu * 3 + 2]++;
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
    int64_t sims = BASE_SIMS * scale;
    int64_t cap_n = sims + 4;
    int64_t cap_e = cap_n * 64;
    Tree t;
    t.nd = (int64_t *)calloc((size_t)(cap_n * 3), sizeof(int64_t));
    t.ei = (int64_t *)calloc((size_t)(cap_e * 3), sizeof(int64_t));
    t.ef = (double *)calloc((size_t)(cap_e * 2), sizeof(double));
    t.cap_n = cap_n;
    t.cap_e = cap_e;

    U64 chk = {3421674724LL, 2216829733LL};
    int64_t tot_nodes = 0;
    int64_t tot_edges = 0;
    int64_t tot_visits = 0;

    printf("chess_mcts_puct_eval scale=%lld positions=%d sims=%lld cpuct=1.50\n",
           (long long)scale, NUM_POS, (long long)sims);

    for (int64_t p = 0; p < NUM_POS; p++) {
        int64_t bd[BD_LEN];
        parse_fen(FENS[p], bd);
        t.n_cnt = 1;
        t.e_cnt = 0;
        t.nd[0] = -1;
        t.nd[1] = 0;
        t.nd[2] = 0;
        for (int64_t s = 0; s < sims; s++) {
            mcts_sim(&t, bd);
        }
        int64_t fe = t.nd[0];
        int64_t ne = t.nd[1];
        int64_t rv = t.nd[2];
        int64_t best_e = fe;
        int64_t best_n = -1;
        double best_q = -2.0;
        for (int64_t i = 0; i < ne; i++) {
            int64_t e = fe + i;
            int64_t en = t.ei[e * 3 + 2];
            double q = (en > 0) ? (t.ef[e * 2] / (double)en) : 0.0;
            if (en > best_n || (en == best_n && q > best_q)) {
                best_n = en;
                best_q = q;
                best_e = e;
            }
            chk = fnv_i64(chk, t.ei[e * 3]);
            chk = fnv_i64(chk, en);
            chk = fnv_i64(chk, round_i64(q * 1000000.0));
        }
        int64_t bmv = (ne > 0) ? t.ei[best_e * 3] : 0;
        int64_t val_e4 = round_i64(best_q * 10000.0);
        tot_nodes += t.n_cnt;
        tot_edges += t.e_cnt;
        tot_visits += rv;
        chk = fnv_i64(chk, p);
        chk = fnv_i64(chk, bmv);
        chk = fnv_i64(chk, rv);
        chk = fnv_i64(chk, val_e4);
        chk = fnv_i64(chk, t.n_cnt);
        chk = fnv_i64(chk, t.e_cnt);

        char uci[6];
        char vbuf[24];
        fmt_uci(bmv, uci);
        fmt_f4(val_e4, vbuf);
        printf("pos%lld move=%s root_visits=%lld move_visits=%lld value=%s nodes=%lld edges=%lld\n",
               (long long)p, uci, (long long)rv, (long long)best_n, vbuf,
               (long long)t.n_cnt, (long long)t.e_cnt);
    }

    chk = fnv_i64(chk, tot_visits);
    chk = fnv_i64(chk, tot_nodes);
    chk = fnv_i64(chk, tot_edges);
    char hex[17];
    fnv_hex(chk, hex);
    printf("summary root_visits=%lld nodes=%lld edges=%lld fnv64=%s\n",
           (long long)tot_visits, (long long)tot_nodes, (long long)tot_edges, hex);

    free(t.nd);
    free(t.ei);
    free(t.ef);
    return 0;
}
