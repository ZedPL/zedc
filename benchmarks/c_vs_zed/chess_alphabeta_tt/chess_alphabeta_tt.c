// Deterministic Alpha-Beta Chess Search Engine with Zobrist TT, Quiescence, MVV-LVA, and King-Safety Eval.
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BD_SIDE = 64,
    BD_CASTLE = 65,
    BD_EP = 66,
    BD_ZH = 67,
    BD_ZL = 68,
    BD_WK = 69,
    BD_BK = 70,
    BD_NODES = 71,
    BD_HITS = 72,
    BD_LEN = 73,
    TT_SIZE = 8192,
    TT_MASK = 8191,
    MAX_PLY = 24,
    MAX_MOVES = 128,
    SEARCH_DEPTH = 4,
    Q_MAX_DEPTH = 3
};

static const int64_t M32 = 4294967295LL;
static const int64_t MAT[7] = {0, 100, 320, 330, 500, 900, 20000};
static const int64_t ATK_W[7] = {0, 0, 12, 12, 18, 30, 0};
static const int64_t DR[16] = {-1, -1, 1, 1, -1, 1, 0, 0, -2, -2, -1, -1, 1, 1, 2, 2};
static const int64_t DF[16] = {-1, 1, -1, 1, 0, 0, -1, 1, -1, 1, -2, 2, -2, 2, -1, 1};

static const char *FENS[4] = {
    "r3k2r/p1ppqpb1/bn2pnp1/3PN3/1p2P3/2N2Q1p/PPPBBPPP/R3K2R w KQkq - 0 1",
    "r1b2rk1/pp1nqppp/2pbpn2/3p4/2PP4/2NBPN2/PPQ2PPP/R1B2RK1 w - - 0 1",
    "r2q1rk1/ppp2ppp/2n1bn2/2bpp3/4P3/1BP2N2/PP1P1PPP/RNBQR1K1 w - - 0 1",
    "r1bq1rk1/pp3ppp/2n1pn2/2pp4/1bPP4/2NBPN2/PP3PPP/R1BQK2R w KQ - 0 1"
};

typedef struct {
    int64_t hi;
    int64_t lo;
} U64;

typedef struct {
    int64_t bd[BD_LEN];
    int64_t tt[TT_SIZE * 4];
    int64_t mb[MAX_PLY * MAX_MOVES];
} Search;

static U64 fnv_u32(U64 h, int64_t v) {
    int64_t hi = h.hi, lo = h.lo;
    for (int k = 0; k < 4; k++) {
        int64_t x = lo ^ ((v >> (k * 8)) & 255LL);
        int64_t p = x * 435LL;
        hi = (hi * 435LL + (p >> 32) + ((x & 16777215LL) * 256LL)) & M32;
        lo = p & M32;
    }
    U64 out = {hi, lo};
    return out;
}

static U64 fnv_i64(U64 h, int64_t v) {
    U64 h1 = fnv_u32(h, v & M32);
    return fnv_u32(h1, (int64_t)(((uint64_t)v >> 32) & (uint64_t)M32));
}

static int64_t enc_mv(int64_t fr, int64_t to, int64_t pr, int64_t fl) {
    return fr + (to << 6) + (pr << 12) + (fl << 15);
}

static int64_t castle_mask(int64_t sq) {
    if (sq == 0) return 13;
    if (sq == 4) return 12;
    if (sq == 7) return 14;
    if (sq == 56) return 7;
    if (sq == 60) return 3;
    if (sq == 63) return 11;
    return 15;
}

static void init_zobrist(int64_t *zob) {
    int64_t s = 2654435769LL;
    for (int i = 0; i < 2098; i++) {
        s = (s ^ ((s << 13) & M32)) & M32;
        s = (s ^ (s >> 17)) & M32;
        s = (s ^ ((s << 5) & M32)) & M32;
        zob[i] = s;
    }
}

static void xor_z(int64_t *bd, const int64_t *zob, int64_t idx) {
    bd[BD_ZH] ^= zob[idx * 2];
    bd[BD_ZL] ^= zob[idx * 2 + 1];
}

static void compute_hash(int64_t *bd, const int64_t *zob) {
    bd[BD_ZH] = 0;
    bd[BD_ZL] = 0;
    for (int sq = 0; sq < 64; sq++) {
        int64_t p = bd[sq];
        if (p != 0) xor_z(bd, zob, p * 64 + sq);
    }
    if (bd[BD_SIDE] != 0) xor_z(bd, zob, 1024);
    xor_z(bd, zob, 1025 + bd[BD_CASTLE]);
    if (bd[BD_EP] >= 0) xor_z(bd, zob, 1041 + (bd[BD_EP] & 7));
}

static int64_t char_to_piece(char ch) {
    if (ch == 'P') return 1;
    if (ch == 'N') return 2;
    if (ch == 'B') return 3;
    if (ch == 'R') return 4;
    if (ch == 'Q') return 5;
    if (ch == 'K') return 6;
    if (ch == 'p') return 9;
    if (ch == 'n') return 10;
    if (ch == 'b') return 11;
    if (ch == 'r') return 12;
    if (ch == 'q') return 13;
    if (ch == 'k') return 14;
    return 0;
}

static void parse_fen(const char *fen, int64_t *bd, const int64_t *zob) {
    for (int i = 0; i < BD_LEN; i++) bd[i] = 0;
    bd[BD_EP] = -1;
    int r = 7, f = 0, i = 0;
    while (fen[i] != '\0' && fen[i] != ' ') {
        char ch = fen[i++];
        if (ch == '/') {
            r--;
            f = 0;
        } else if (ch >= '1' && ch <= '8') {
            f += ch - '0';
        } else {
            int64_t p = char_to_piece(ch);
            int sq = r * 8 + f;
            bd[sq] = p;
            if (p == 6) bd[BD_WK] = sq;
            if (p == 14) bd[BD_BK] = sq;
            f++;
        }
    }
    if (fen[i] == ' ') i++;
    bd[BD_SIDE] = (fen[i] == 'b') ? 1 : 0;
    while (fen[i] != '\0' && fen[i] != ' ') i++;
    if (fen[i] == ' ') i++;
    int64_t castle = 0;
    while (fen[i] != '\0' && fen[i] != ' ') {
        char ch = fen[i++];
        if (ch == 'K') castle |= 1;
        if (ch == 'Q') castle |= 2;
        if (ch == 'k') castle |= 4;
        if (ch == 'q') castle |= 8;
    }
    bd[BD_CASTLE] = castle;
    if (fen[i] == ' ') i++;
    if (fen[i] >= 'a' && fen[i] <= 'h' && fen[i + 1] >= '1' && fen[i + 1] <= '8') {
        bd[BD_EP] = (fen[i + 1] - '1') * 8 + (fen[i] - 'a');
    }
    compute_hash(bd, zob);
}

static int64_t is_attacked(const int64_t *bd, int64_t sq, int64_t by) {
    int64_t r = sq >> 3, f = sq & 7;
    int64_t pr = (by == 0) ? (r - 1) : (r + 1);
    int64_t pawn = 1 + by * 8;
    if (pr >= 0 && pr < 8) {
        if (f > 0 && bd[pr * 8 + f - 1] == pawn) return 1;
        if (f < 7 && bd[pr * 8 + f + 1] == pawn) return 1;
    }
    int64_t kn = 2 + by * 8;
    for (int d = 8; d < 16; d++) {
        int64_t nr = r + DR[d], nf = f + DF[d];
        if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8 && bd[nr * 8 + nf] == kn) return 1;
    }
    int64_t kg = 6 + by * 8, bish = 3 + by * 8, rook = 4 + by * 8, queen = 5 + by * 8;
    for (int d = 0; d < 8; d++) {
        int64_t nr = r + DR[d], nf = f + DF[d];
        if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8 && bd[nr * 8 + nf] == kg) return 1;
        while (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
            int64_t p = bd[nr * 8 + nf];
            if (p != 0) {
                if (p == queen || (d < 4 ? (p == bish) : (p == rook))) return 1;
                break;
            }
            nr += DR[d];
            nf += DF[d];
        }
    }
    return 0;
}

static int64_t pst_val(int64_t pt, int64_t sq, int64_t c) {
    int64_t r = (c == 0) ? (sq >> 3) : (7 - (sq >> 3));
    int64_t f = sq & 7;
    int64_t cf = (f <= 3) ? f : (7 - f);
    int64_t cr = (r <= 3) ? r : (7 - r);
    if (pt == 1) {
        int64_t adv = r * 6 + ((r >= 5) ? ((r - 4) * 20) : 0);
        int64_t ctr = (r >= 2 && r <= 5) ? ((cf >= 2) ? 14 : cf * 3) : 0;
        return adv + ctr;
    }
    if (pt == 2) return (cf + cr) * 10 - 20;
    if (pt == 3) return (cf + cr) * 5 - 10 + ((r == 0) ? -10 : 0);
    if (pt == 4) return ((r == 6) ? 25 : 0) + cf * 4;
    if (pt == 5) return (cf + cr) * 3 - 6;
    if (r == 0) return (f <= 2 || f >= 6) ? 24 : -12;
    return -20 - r * 8;
}

static int64_t king_safety(const int64_t *bd, int64_t c, int64_t ksq) {
    int64_t kr = ksq >> 3, kf = ksq & 7;
    int64_t dir = (c == 0) ? 1 : -1;
    int64_t fp = 1 + c * 8, sc = 0;
    for (int64_t df = -1; df <= 1; df++) {
        int64_t nf = kf + df;
        if (nf >= 0 && nf < 8) {
            int64_t r1 = kr + dir, r2 = kr + dir * 2;
            int64_t p1 = (r1 >= 0 && r1 < 8 && bd[r1 * 8 + nf] == fp) ? 1 : 0;
            int64_t p2 = (r2 >= 0 && r2 < 8 && bd[r2 * 8 + nf] == fp) ? 1 : 0;
            sc += p1 ? 18 : (p2 ? 9 : -14);
        }
    }
    int64_t opp = 1 - c;
    for (int d = 0; d < 8; d++) {
        int64_t nr = kr + DR[d], nf = kf + DF[d];
        if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
            int64_t p = bd[nr * 8 + nf];
            if (p != 0 && (p >> 3) == opp) sc -= ATK_W[p & 7];
        }
    }
    return sc;
}

static int64_t evaluate(const int64_t *bd) {
    int64_t sc = 0;
    for (int sq = 0; sq < 64; sq++) {
        int64_t p = bd[sq];
        if (p != 0) {
            int64_t c = p >> 3, pt = p & 7;
            int64_t v = MAT[pt] + pst_val(pt, sq, c);
            sc += (c == 0) ? v : -v;
        }
    }
    sc += king_safety(bd, 0, bd[BD_WK]) - king_safety(bd, 1, bd[BD_BK]);
    return (bd[BD_SIDE] == 0) ? sc : -sc;
}

static int64_t score_mv(const int64_t *bd, int64_t mv, int64_t tt_mv) {
    if (mv == tt_mv && tt_mv != 0) return 1000000;
    int64_t fl = (mv >> 15) & 7, pr = (mv >> 12) & 7;
    if (fl == 1 || fl == 2) {
        int64_t att = bd[mv & 63] & 7;
        int64_t vic = (fl == 2) ? 1 : (bd[(mv >> 6) & 63] & 7);
        return 10000 + MAT[vic] * 10 - MAT[att] + pr * 100;
    }
    if (pr != 0) return 8000 + pr * 100;
    return 0;
}

static int64_t add_mv(Search *s, int64_t base, int64_t cnt, int64_t mv, int64_t tt_mv) {
    if (cnt < MAX_MOVES) {
        s->mb[base + cnt] = ((score_mv(s->bd, mv, tt_mv) + 20000) << 18) + mv;
        return cnt + 1;
    }
    return cnt;
}

static int64_t gen_pawn(Search *s, int64_t base, int64_t cnt, int64_t sq, int64_t side,
                        int64_t cap_only, int64_t tt_mv) {
    int64_t r = sq >> 3, f = sq & 7;
    int64_t dir = (side == 0) ? 1 : -1;
    int64_t promo_r = (side == 0) ? 7 : 0;
    int64_t start_r = (side == 0) ? 1 : 6;
    int64_t nr = r + dir;
    if (nr < 0 || nr >= 8) return cnt;
    int64_t to = nr * 8 + f;
    if (s->bd[to] == 0) {
        if (nr == promo_r) {
            cnt = add_mv(s, base, cnt, enc_mv(sq, to, 5, 0), tt_mv);
            if (!cap_only) cnt = add_mv(s, base, cnt, enc_mv(sq, to, 2, 0), tt_mv);
        } else if (!cap_only) {
            cnt = add_mv(s, base, cnt, enc_mv(sq, to, 0, 0), tt_mv);
            int64_t to2 = (r + dir * 2) * 8 + f;
            if (r == start_r && s->bd[to2] == 0) {
                cnt = add_mv(s, base, cnt, enc_mv(sq, to2, 0, 4), tt_mv);
            }
        }
    }
    for (int64_t df = -1; df <= 1; df += 2) {
        int64_t nf = f + df;
        if (nf >= 0 && nf < 8) {
            int64_t cto = nr * 8 + nf, tp = s->bd[cto];
            if (tp != 0 && (tp >> 3) != side) {
                if (nr == promo_r) {
                    cnt = add_mv(s, base, cnt, enc_mv(sq, cto, 5, 1), tt_mv);
                    if (!cap_only) cnt = add_mv(s, base, cnt, enc_mv(sq, cto, 2, 1), tt_mv);
                } else {
                    cnt = add_mv(s, base, cnt, enc_mv(sq, cto, 0, 1), tt_mv);
                }
            } else if (cto == s->bd[BD_EP]) {
                cnt = add_mv(s, base, cnt, enc_mv(sq, cto, 0, 2), tt_mv);
            }
        }
    }
    return cnt;
}

static int64_t gen_piece(Search *s, int64_t base, int64_t cnt, int64_t sq, int64_t pt,
                         int64_t side, int64_t cap_only, int64_t tt_mv) {
    int64_t r = sq >> 3, f = sq & 7;
    int64_t d0 = (pt == 2) ? 8 : (pt == 4 ? 4 : 0);
    int64_t d1 = (pt == 2) ? 16 : (pt == 3 ? 4 : 8);
    int64_t slide = (pt >= 3 && pt <= 5) ? 1 : 0;
    for (int64_t d = d0; d < d1; d++) {
        int64_t nr = r + DR[d], nf = f + DF[d];
        while (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
            int64_t to = nr * 8 + nf, tp = s->bd[to];
            if (tp == 0) {
                if (!cap_only) cnt = add_mv(s, base, cnt, enc_mv(sq, to, 0, 0), tt_mv);
            } else {
                if ((tp >> 3) != side) cnt = add_mv(s, base, cnt, enc_mv(sq, to, 0, 1), tt_mv);
                break;
            }
            if (!slide) break;
            nr += DR[d];
            nf += DF[d];
        }
    }
    return cnt;
}

static int64_t gen_castles(Search *s, int64_t base, int64_t cnt, int64_t side, int64_t tt_mv) {
    int64_t c = s->bd[BD_CASTLE], opp = 1 - side;
    int64_t ks = (side == 0) ? 4 : 60, kb = (side == 0) ? 1 : 4, qb = (side == 0) ? 2 : 8;
    if ((c & kb) && s->bd[ks + 1] == 0 && s->bd[ks + 2] == 0 && !is_attacked(s->bd, ks, opp) &&
        !is_attacked(s->bd, ks + 1, opp) && !is_attacked(s->bd, ks + 2, opp)) {
        cnt = add_mv(s, base, cnt, enc_mv(ks, ks + 2, 0, 3), tt_mv);
    }
    if ((c & qb) && s->bd[ks - 1] == 0 && s->bd[ks - 2] == 0 && s->bd[ks - 3] == 0 &&
        !is_attacked(s->bd, ks, opp) && !is_attacked(s->bd, ks - 1, opp) &&
        !is_attacked(s->bd, ks - 2, opp)) {
        cnt = add_mv(s, base, cnt, enc_mv(ks, ks - 2, 0, 3), tt_mv);
    }
    return cnt;
}

static int64_t gen_moves(Search *s, int64_t base, int64_t cap_only, int64_t tt_mv) {
    int64_t side = s->bd[BD_SIDE], cnt = 0;
    for (int64_t sq = 0; sq < 64; sq++) {
        int64_t p = s->bd[sq];
        if (p != 0 && (p >> 3) == side) {
            int64_t pt = p & 7;
            if (pt == 1) cnt = gen_pawn(s, base, cnt, sq, side, cap_only, tt_mv);
            else cnt = gen_piece(s, base, cnt, sq, pt, side, cap_only, tt_mv);
        }
    }
    if (!cap_only) cnt = gen_castles(s, base, cnt, side, tt_mv);
    return cnt;
}

typedef struct {
    int64_t cap, st, zh, zl;
} Undo;

static Undo make_move(int64_t *bd, const int64_t *zob, int64_t mv) {
    int64_t fr = mv & 63, to = (mv >> 6) & 63, pr = (mv >> 12) & 7, fl = (mv >> 15) & 7;
    int64_t side = bd[BD_SIDE], p = bd[fr], cap = bd[to];
    int64_t oc = bd[BD_CASTLE], oep = bd[BD_EP], owk = bd[BD_WK], obk = bd[BD_BK];
    int64_t st = oc + ((oep + 1) << 4) + (owk << 11) + (obk << 17);
    Undo u = {cap, st, bd[BD_ZH], bd[BD_ZL]};
    if (oep >= 0) xor_z(bd, zob, 1041 + (oep & 7));
    xor_z(bd, zob, 1025 + oc);
    xor_z(bd, zob, p * 64 + fr);
    bd[fr] = 0;
    if (cap != 0) xor_z(bd, zob, cap * 64 + to);
    int64_t np = (pr != 0) ? (pr + side * 8) : p;
    bd[to] = np;
    xor_z(bd, zob, np * 64 + to);
    if (fl == 2) {
        int64_t epsq = (side == 0) ? (to - 8) : (to + 8);
        xor_z(bd, zob, bd[epsq] * 64 + epsq);
        bd[epsq] = 0;
    } else if (fl == 3) {
        int64_t rfr = (to > fr) ? (fr + 3) : (fr - 4);
        int64_t rto = (to > fr) ? (fr + 1) : (fr - 1);
        int64_t rk = bd[rfr];
        xor_z(bd, zob, rk * 64 + rfr);
        bd[rfr] = 0;
        bd[rto] = rk;
        xor_z(bd, zob, rk * 64 + rto);
    }
    if (p == 6) bd[BD_WK] = to;
    if (p == 14) bd[BD_BK] = to;
    bd[BD_CASTLE] = oc & castle_mask(fr) & castle_mask(to);
    xor_z(bd, zob, 1025 + bd[BD_CASTLE]);
    bd[BD_EP] = (fl == 4) ? ((fr + to) >> 1) : -1;
    if (bd[BD_EP] >= 0) xor_z(bd, zob, 1041 + (bd[BD_EP] & 7));
    bd[BD_SIDE] = 1 - side;
    xor_z(bd, zob, 1024);
    return u;
}

static void unmake_move(int64_t *bd, int64_t mv, Undo u) {
    int64_t fr = mv & 63, to = (mv >> 6) & 63, pr = (mv >> 12) & 7, fl = (mv >> 15) & 7;
    int64_t side = 1 - bd[BD_SIDE];
    bd[fr] = (pr != 0) ? (1 + side * 8) : bd[to];
    bd[to] = u.cap;
    if (fl == 2) {
        bd[(side == 0) ? (to - 8) : (to + 8)] = 1 + (1 - side) * 8;
    } else if (fl == 3) {
        int64_t rfr = (to > fr) ? (fr + 3) : (fr - 4);
        int64_t rto = (to > fr) ? (fr + 1) : (fr - 1);
        bd[rfr] = bd[rto];
        bd[rto] = 0;
    }
    bd[BD_SIDE] = side;
    bd[BD_CASTLE] = u.st & 15;
    bd[BD_EP] = ((u.st >> 4) & 127) - 1;
    bd[BD_WK] = (u.st >> 11) & 63;
    bd[BD_BK] = (u.st >> 17) & 63;
    bd[BD_ZH] = u.zh;
    bd[BD_ZL] = u.zl;
}

static int64_t pick_best(Search *s, int64_t base, int64_t i, int64_t cnt) {
    int64_t best = i, bval = s->mb[base + i];
    for (int64_t j = i + 1; j < cnt; j++) {
        int64_t v = s->mb[base + j];
        if (v > bval) {
            bval = v;
            best = j;
        }
    }
    s->mb[base + best] = s->mb[base + i];
    s->mb[base + i] = bval;
    return bval & 262143;
}

static int64_t qsearch(Search *s, const int64_t *zob, int64_t alpha, int64_t beta,
                       int64_t ply, int64_t qd) {
    s->bd[BD_NODES]++;
    int64_t sp = evaluate(s->bd);
    if (sp >= beta) return beta;
    if (sp > alpha) alpha = sp;
    if (qd <= 0 || ply >= MAX_PLY - 1) return alpha;
    int64_t base = ply * MAX_MOVES;
    int64_t cnt = gen_moves(s, base, 1, 0);
    int64_t side = s->bd[BD_SIDE];
    for (int64_t i = 0; i < cnt; i++) {
        int64_t mv = pick_best(s, base, i, cnt);
        Undo u = make_move(s->bd, zob, mv);
        int64_t ksq = (side == 0) ? s->bd[BD_WK] : s->bd[BD_BK];
        if (!is_attacked(s->bd, ksq, 1 - side)) {
            int64_t sc = -qsearch(s, zob, -beta, -alpha, ply + 1, qd - 1);
            unmake_move(s->bd, mv, u);
            if (sc >= beta) return beta;
            if (sc > alpha) alpha = sc;
        } else {
            unmake_move(s->bd, mv, u);
        }
    }
    return alpha;
}

static int64_t alphabeta(Search *s, const int64_t *zob, int64_t depth, int64_t alpha,
                         int64_t beta, int64_t ply, int64_t *out_mv) {
    if (depth <= 0 || ply >= MAX_PLY - 1) {
        return qsearch(s, zob, alpha, beta, ply, Q_MAX_DEPTH);
    }
    s->bd[BD_NODES]++;
    int64_t orig_alpha = alpha;
    int64_t zh = s->bd[BD_ZH], zl = s->bd[BD_ZL];
    int64_t ti = (zl & TT_MASK) * 4;
    int64_t tt_mv = 0;
    if (s->tt[ti] == zh && s->tt[ti + 1] == zl && s->tt[ti + 2] != 0) {
        int64_t pk = s->tt[ti + 2];
        int64_t fl = (pk >> 25) & 7, td = (pk >> 18) & 127;
        int64_t tsc = (pk & 262143) - 65536;
        if (tsc > 28000) tsc -= ply;
        else if (tsc < -28000) tsc += ply;
        tt_mv = s->tt[ti + 3];
        if (td >= depth) {
            s->bd[BD_HITS]++;
            if (fl == 1) {
                if (ply == 0) *out_mv = tt_mv;
                return tsc;
            }
            if (fl == 2 && tsc > alpha) alpha = tsc;
            if (fl == 3 && tsc < beta) beta = tsc;
            if (alpha >= beta) {
                if (ply == 0) *out_mv = tt_mv;
                return tsc;
            }
        }
    }
    int64_t base = ply * MAX_MOVES;
    int64_t cnt = gen_moves(s, base, 0, tt_mv);
    int64_t side = s->bd[BD_SIDE];
    int64_t best_sc = -40000, best_mv = 0, legal = 0;
    for (int64_t i = 0; i < cnt; i++) {
        int64_t mv = pick_best(s, base, i, cnt);
        Undo u = make_move(s->bd, zob, mv);
        int64_t ksq = (side == 0) ? s->bd[BD_WK] : s->bd[BD_BK];
        if (!is_attacked(s->bd, ksq, 1 - side)) {
            legal++;
            int64_t dummy = 0;
            int64_t sc = -alphabeta(s, zob, depth - 1, -beta, -alpha, ply + 1, &dummy);
            unmake_move(s->bd, mv, u);
            if (sc > best_sc) {
                best_sc = sc;
                best_mv = mv;
            }
            if (sc > alpha) alpha = sc;
            if (alpha >= beta) break;
        } else {
            unmake_move(s->bd, mv, u);
        }
    }
    if (legal == 0) {
        int64_t ksq = (side == 0) ? s->bd[BD_WK] : s->bd[BD_BK];
        return is_attacked(s->bd, ksq, 1 - side) ? (-30000 + ply) : 0;
    }
    int64_t flag = (best_sc <= orig_alpha) ? 3 : ((best_sc >= beta) ? 2 : 1);
    int64_t ssc = best_sc;
    if (ssc > 28000) ssc += ply;
    else if (ssc < -28000) ssc -= ply;
    s->tt[ti] = zh;
    s->tt[ti + 1] = zl;
    s->tt[ti + 2] = (ssc + 65536) + (depth << 18) + (flag << 25);
    s->tt[ti + 3] = best_mv;
    if (ply == 0) *out_mv = best_mv;
    return best_sc;
}

static void fmt_uci(int64_t mv, char *out) {
    static const char *prch = "  nbrq";
    out[0] = (char)('a' + (mv & 7));
    out[1] = (char)('1' + ((mv >> 3) & 7));
    out[2] = (char)('a' + ((mv >> 6) & 7));
    out[3] = (char)('1' + ((mv >> 9) & 7));
    int64_t pr = (mv >> 12) & 7;
    if (pr >= 2 && pr <= 5) {
        out[4] = prch[pr];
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
    int64_t zob[2098];
    init_zobrist(zob);
    static Search s;

    int64_t tot_nodes = 0, tot_hits = 0;
    int64_t last_mv[4] = {0}, last_sc[4] = {0}, last_nd[4] = {0}, last_ht[4] = {0};
    U64 mv_hash = {3421674724LL, 2216829733LL};
    U64 chk = {3421674724LL, 2216829733LL};

    for (int64_t r = 0; r < scale; r++) {
        for (int p = 0; p < 4; p++) {
            memset(s.tt, 0, sizeof(s.tt));
            parse_fen(FENS[p], s.bd, zob);
            int64_t best_mv = 0, best_sc = 0;
            for (int64_t d = 1; d <= SEARCH_DEPTH; d++) {
                best_sc = alphabeta(&s, zob, d, -35000, 35000, 0, &best_mv);
            }
            int64_t nd = s.bd[BD_NODES], ht = s.bd[BD_HITS];
            tot_nodes += nd;
            tot_hits += ht;
            last_mv[p] = best_mv;
            last_sc[p] = best_sc;
            last_nd[p] = nd;
            last_ht[p] = ht;
            mv_hash = fnv_i64(fnv_i64(fnv_i64(mv_hash, p), best_mv), best_sc);
            chk = fnv_i64(fnv_i64(fnv_i64(fnv_i64(chk, nd), ht), best_mv), best_sc);
        }
    }
    chk = fnv_u32(fnv_u32(fnv_i64(fnv_i64(chk, tot_nodes), tot_hits), mv_hash.hi), mv_hash.lo);

    printf("chess_alphabeta_tt scale=%" PRId64 " rounds=%" PRId64 " positions=4 depth=%d\n",
           scale, scale, SEARCH_DEPTH);
    for (int p = 0; p < 4; p++) {
        char uci[8];
        fmt_uci(last_mv[p], uci);
        printf("pos%d best=%s score=%" PRId64 " nodes=%" PRId64 " tt_hits=%" PRId64 "\n",
               p, uci, last_sc[p], last_nd[p], last_ht[p]);
    }
    printf("summary nodes=%" PRId64 " tt_hits=%" PRId64 " best_move_hash=%08" PRIx64 "%08" PRIx64
           " checksum=%08" PRIx64 "%08" PRIx64 "\n",
           tot_nodes, tot_hits, mv_hash.hi, mv_hash.lo, chk.hi, chk.lo);
    return 0;
}
