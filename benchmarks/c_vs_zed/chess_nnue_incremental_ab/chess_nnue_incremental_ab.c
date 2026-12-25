/*
 * Chess Alpha-Beta Search with Incremental NNUE Accumulator Updates
 * C99 reference implementation (bit-identical to chess_nnue_incremental_ab.zed).
 *
 * Implements full 8x8 chess make/unmake (castling, en-passant, promotions),
 * dual-perspective 768->2x16 CReLU->1 NNUE with incremental add/sub column
 * updates on make/unmake, MVV-LVA move ordering, 2-slot killer heuristic,
 * and 64-bit FNV-1a checksum verification over deterministic tactical positions.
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
    NNUE_H = 16,
    FEAT_N = 768,
    MAX_MOVES = 128,
    MAX_PLY = 16,
    NUM_FENS = 4,
    BASE_POS = 4,
    SEARCH_DEPTH = 4
};

static const int64_t MAT[7] = {0, 100, 320, 330, 500, 900, 0};

static const int64_t DR[16] = {
    -1, -1, 1, 1, -1, 1, 0, 0, -2, -2, -1, -1, 1, 1, 2, 2
};

static const int64_t DF[16] = {
    -1, 1, -1, 1, 0, 0, -1, 1, -1, 1, -2, 2, -2, 2, -1, 1
};

static const char *const FENS[NUM_FENS] = {
    "r3k2r/p1ppqpb1/bn2pnp1/3PN3/1p2P3/2N2Q1p/PPPBBPPP/R3K2R w KQkq - 0 1",
    "r1bq1rk1/ppp2ppp/2n1pn2/3p4/1bPP4/2NBPN2/PP3PPP/R1BQK2R w KQ - 0 1",
    "4r1k1/p4ppp/1p6/2pP4/2P5/1P3N2/P4PPP/4R1K1 w - - 0 1",
    "r2q1rk1/pp1bbppp/2n1pn2/2pp4/3P4/2PBPN2/PP1N1PPP/R1BQ1RK1 b - - 0 1"
};

typedef struct {
    int64_t hi;
    int64_t lo;
} U64;

typedef struct {
    int64_t bd[BD_LEN];
    int64_t acc[NNUE_H * 2];
    int64_t ft_w[FEAT_N * NNUE_H];
    int64_t out_w[NNUE_H * 2];
    int64_t killers[MAX_PLY * 2];
    int64_t mv_buf[MAX_PLY * MAX_MOVES];
    int64_t root_best;
    int64_t nodes;
    int64_t beta_cuts;
    int64_t killer_hits;
    int64_t nnue_upd;
} Engine;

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

static U64 fnv_i64(U64 h, int64_t v) {
    int64_t hi = h.hi;
    int64_t lo = h.lo;
    for (int k = 0; k < 8; k++) {
        int64_t x = lo ^ ((v >> (k * 8)) & 255);
        int64_t p = x * 435;
        hi = (hi * 435 + (p >> 32) + (x & 16777215) * 256) & 4294967295LL;
        lo = p & 4294967295LL;
    }
    U64 out = {hi, lo};
    return out;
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

static void init_weights(Engine *st) {
    int64_t s = 987654321;
    for (int64_t f = 0; f < FEAT_N; f++) {
        int64_t pc_i = f >> 6;
        int64_t is_w = (pc_i < 6) ? 1 : 0;
        int64_t pt = (pc_i % 6) + 1;
        int64_t sq = f & 63;
        int64_t rk = sq >> 3;
        int64_t fl = sq & 7;
        int64_t dr = (rk * 2 >= 7) ? (rk * 2 - 7) : (7 - rk * 2);
        int64_t df = (fl * 2 >= 7) ? (fl * 2 - 7) : (7 - fl * 2);
        int64_t d = dr + df;
        int64_t adv = (pt == 1) ? (is_w ? rk * 6 : (7 - rk) * 6) : 0;
        int64_t sg = is_w ? 1 : -1;
        int64_t base = sg * ((MAT[pt] >> 3) + (((14 - d) * 2 + adv) >> 2));
        for (int64_t h = 0; h < NNUE_H; h++) {
            s = (s * 1664525 + 1013904223) & 4294967295LL;
            st->ft_w[f * NNUE_H + h] = (h < 8 ? base : -base) + ((s >> 16) & 15) - 8;
        }
    }
    for (int64_t i = 0; i < NNUE_H * 2; i++) {
        int64_t h = i & 15;
        int64_t sg = (i < NNUE_H) ? 1 : -1;
        int64_t mag = (h < 8) ? (16 + h * 2) : -(16 + (h - 8) * 2);
        st->out_w[i] = sg * mag;
    }
}

static void nnue_delta(Engine *st, int64_t p, int64_t sq, int64_t d) {
    int64_t c = p >> 3;
    int64_t pt = (p & 7) - 1;
    int64_t fw = ((c * 6 + pt) * 64 + sq) * NNUE_H;
    int64_t fb = (((1 - c) * 6 + pt) * 64 + (sq ^ 56)) * NNUE_H;
    for (int64_t h = 0; h < NNUE_H; h++) {
        st->acc[h] += st->ft_w[fw + h] * d;
        st->acc[NNUE_H + h] += st->ft_w[fb + h] * d;
    }
    st->nnue_upd++;
}

static int64_t nnue_eval(const Engine *st) {
    int64_t sd = st->bd[BD_SIDE];
    int64_t o0 = (sd == 0) ? 0 : NNUE_H;
    int64_t o1 = NNUE_H - o0;
    int64_t sum = 0;
    for (int64_t h = 0; h < NNUE_H; h++) {
        int64_t x0 = st->acc[o0 + h];
        int64_t x1 = st->acc[o1 + h];
        int64_t c0 = (x0 < 0) ? 0 : (x0 > 255 ? 255 : x0);
        int64_t c1 = (x1 < 0) ? 0 : (x1 > 255 ? 255 : x1);
        sum += c0 * st->out_w[h] + c1 * st->out_w[NNUE_H + h];
    }
    return (sum >= 0) ? (sum >> 4) : -((-sum) >> 4);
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

static void load_fen(Engine *st, const char *fen, int64_t flip_c) {
    for (int i = 0; i < BD_LEN; i++) st->bd[i] = 0;
    st->bd[BD_EP] = -1;
    for (int i = 0; i < NNUE_H * 2; i++) st->acc[i] = 128;
    for (int i = 0; i < MAX_PLY * 2; i++) st->killers[i] = 0;
    st->root_best = 0;
    st->nodes = 0;
    st->beta_cuts = 0;
    st->killer_hits = 0;
    st->nnue_upd = 0;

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
                int64_t p0 = b2p(b);
                if (p0 != 0) {
                    int64_t sq = flip_c ? (rf ^ 56) : rf;
                    int64_t p = flip_c ? (p0 ^ 8) : p0;
                    st->bd[sq] = p;
                    if (p == 6) st->bd[BD_WK] = sq;
                    else if (p == 14) st->bd[BD_BK] = sq;
                    nnue_delta(st, p, sq, 1);
                }
                rf++;
            }
        } else if (sec == 1) {
            int64_t sd = (b == 98) ? 1 : 0;
            st->bd[BD_SIDE] = flip_c ? (1 - sd) : sd;
        } else if (sec == 2) {
            int64_t cb = 0;
            if (b == 75) cb = flip_c ? 4 : 1;
            else if (b == 81) cb = flip_c ? 8 : 2;
            else if (b == 107) cb = flip_c ? 1 : 4;
            else if (b == 113) cb = flip_c ? 2 : 8;
            st->bd[BD_CASTLE] |= cb;
        } else if (b >= 97 && b <= 104 && fen[i + 1] >= '1' && fen[i + 1] <= '8') {
            int64_t ep = ((int64_t)fen[i + 1] - 49) * 8 + (b - 97);
            st->bd[BD_EP] = flip_c ? (ep ^ 56) : ep;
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

static int64_t make_mv(Engine *st, int64_t mv) {
    int64_t fr = mv & 63;
    int64_t to = (mv >> 6) & 63;
    int64_t pr = (mv >> 12) & 7;
    int64_t fl = (mv >> 15) & 7;
    int64_t sd = st->bd[BD_SIDE];
    int64_t pc = st->bd[fr];
    int64_t cs = st->bd[BD_CASTLE];
    int64_t ep = st->bd[BD_EP];
    int64_t cap = 0;
    nnue_delta(st, pc, fr, -1);
    st->bd[fr] = 0;
    if (fl == 2) {
        int64_t csq = (sd == 0) ? to - 8 : to + 8;
        cap = st->bd[csq];
        nnue_delta(st, cap, csq, -1);
        st->bd[csq] = 0;
    } else {
        cap = st->bd[to];
        if (cap != 0) nnue_delta(st, cap, to, -1);
    }
    int64_t pl = (pr != 0) ? (pr + sd * 8) : pc;
    st->bd[to] = pl;
    nnue_delta(st, pl, to, 1);
    if (fl == 3) {
        int64_t rf = (to == 6) ? 7 : ((to == 2) ? 0 : ((to == 62) ? 63 : 56));
        int64_t rt = (to == 6) ? 5 : ((to == 2) ? 3 : ((to == 62) ? 61 : 59));
        int64_t rkp = (to < 8) ? 4 : 12;
        nnue_delta(st, rkp, rf, -1);
        nnue_delta(st, rkp, rt, 1);
        st->bd[rf] = 0;
        st->bd[rt] = rkp;
    }
    if ((pc & 7) == 6) st->bd[BD_WK + sd] = to;
    st->bd[BD_CASTLE] = cs & cmask(fr) & cmask(to);
    st->bd[BD_EP] = (fl == 4) ? ((fr + to) >> 1) : -1;
    st->bd[BD_SIDE] = 1 - sd;
    return cap + (cs << 5) + ((ep + 1) << 9);
}

static void unmake_mv(Engine *st, int64_t mv, int64_t upk) {
    int64_t fr = mv & 63;
    int64_t to = (mv >> 6) & 63;
    int64_t pr = (mv >> 12) & 7;
    int64_t fl = (mv >> 15) & 7;
    int64_t cap = upk & 31;
    int64_t cs = (upk >> 5) & 15;
    int64_t ep = (upk >> 9) - 1;
    int64_t sd = 1 - st->bd[BD_SIDE];
    int64_t pl = st->bd[to];
    int64_t pc = (pr != 0) ? (1 + sd * 8) : pl;
    nnue_delta(st, pl, to, -1);
    nnue_delta(st, pc, fr, 1);
    st->bd[BD_SIDE] = sd;
    st->bd[BD_CASTLE] = cs;
    st->bd[BD_EP] = ep;
    st->bd[fr] = pc;
    if (fl == 2) {
        st->bd[to] = 0;
        int64_t csq = (sd == 0) ? to - 8 : to + 8;
        st->bd[csq] = cap;
        nnue_delta(st, cap, csq, 1);
    } else {
        st->bd[to] = cap;
        if (cap != 0) nnue_delta(st, cap, to, 1);
    }
    if (fl == 3) {
        int64_t rf = (to == 6) ? 7 : ((to == 2) ? 0 : ((to == 62) ? 63 : 56));
        int64_t rt = (to == 6) ? 5 : ((to == 2) ? 3 : ((to == 62) ? 61 : 59));
        int64_t rkp = (to < 8) ? 4 : 12;
        nnue_delta(st, rkp, rt, -1);
        nnue_delta(st, rkp, rf, 1);
        st->bd[rt] = 0;
        st->bd[rf] = rkp;
    }
    if ((pc & 7) == 6) st->bd[BD_WK + sd] = fr;
}

static int64_t push_mv(Engine *st, int64_t base, int64_t k0, int64_t k1, int64_t cnt, int64_t mv) {
    if (cnt >= MAX_MOVES) return cnt;
    int64_t fr = mv & 63;
    int64_t to = (mv >> 6) & 63;
    int64_t pr = (mv >> 12) & 7;
    int64_t fl = (mv >> 15) & 7;
    int64_t pt = st->bd[fr] & 7;
    int64_t sc = 0;
    if (fl == 1 || fl == 2) {
        int64_t vic = (fl == 2) ? 1 : (st->bd[to] & 7);
        sc = 100000 + vic * 16 - pt + pr * 100;
    } else if (pr != 0) {
        sc = 90000 + pr * 100;
    } else if (mv == k0 && k0 != 0) {
        sc = 80000;
    } else if (mv == k1 && k1 != 0) {
        sc = 70000;
    } else if (fl == 3) {
        sc = 50000;
    }
    st->mv_buf[base + cnt] = (sc << 18) + mv;
    return cnt + 1;
}

static int64_t add_pm(
    Engine *st, int64_t base, int64_t k0, int64_t k1, int64_t cnt,
    int64_t sq, int64_t to, int64_t fl, int promo
) {
    if (promo) {
        cnt = push_mv(st, base, k0, k1, cnt, emv(sq, to, 5, fl));
        return push_mv(st, base, k0, k1, cnt, emv(sq, to, 2, fl));
    }
    return push_mv(st, base, k0, k1, cnt, emv(sq, to, 0, fl));
}

static int64_t gen_pawn(Engine *st, int64_t base, int64_t k0, int64_t k1, int64_t cnt, int64_t sq) {
    int64_t sd = st->bd[BD_SIDE];
    int64_t r = sq >> 3;
    int64_t f = sq & 7;
    int64_t dr = (sd == 0) ? 1 : -1;
    int64_t pr = (sd == 0) ? 7 : 0;
    int64_t sr = (sd == 0) ? 1 : 6;
    int64_t nr = r + dr;
    if (nr < 0 || nr >= 8) return cnt;
    int64_t to = nr * 8 + f;
    if (st->bd[to] == 0) {
        cnt = add_pm(st, base, k0, k1, cnt, sq, to, 0, nr == pr);
        int64_t t2 = (r + dr * 2) * 8 + f;
        if (nr != pr && r == sr && st->bd[t2] == 0) {
            cnt = push_mv(st, base, k0, k1, cnt, emv(sq, t2, 0, 4));
        }
    }
    for (int k = 0; k < 2; k++) {
        int64_t nf = f + (k == 0 ? -1 : 1);
        if (nf < 0 || nf >= 8) continue;
        int64_t ct = nr * 8 + nf;
        int64_t tp = st->bd[ct];
        if (tp != 0 && (tp >> 3) != sd) {
            cnt = add_pm(st, base, k0, k1, cnt, sq, ct, 1, nr == pr);
        } else if (ct == st->bd[BD_EP]) {
            cnt = push_mv(st, base, k0, k1, cnt, emv(sq, ct, 0, 2));
        }
    }
    return cnt;
}

static int64_t gen_piece(
    Engine *st, int64_t base, int64_t k0, int64_t k1, int64_t cnt, int64_t sq, int64_t pt
) {
    int64_t sd = st->bd[BD_SIDE];
    int64_t r = sq >> 3;
    int64_t f = sq & 7;
    int64_t d0 = (pt == 2) ? 8 : ((pt == 4) ? 4 : 0);
    int64_t dn = (pt == 3 || pt == 4) ? 4 : 8;
    int slider = (pt >= 3 && pt <= 5);
    for (int64_t d = 0; d < dn; d++) {
        int64_t dr = DR[d0 + d];
        int64_t df = DF[d0 + d];
        for (int64_t s = 0; s < 7; s++) {
            int64_t nr = r + dr * (s + 1);
            int64_t nf = f + df * (s + 1);
            if (nr < 0 || nr >= 8 || nf < 0 || nf >= 8) break;
            int64_t to = nr * 8 + nf;
            int64_t tp = st->bd[to];
            if (tp == 0) {
                cnt = push_mv(st, base, k0, k1, cnt, emv(sq, to, 0, 0));
                if (!slider) break;
            } else {
                if ((tp >> 3) != sd) {
                    cnt = push_mv(st, base, k0, k1, cnt, emv(sq, to, 0, 1));
                }
                break;
            }
        }
    }
    return cnt;
}

static int64_t gen_moves(Engine *st, int64_t ply) {
    int64_t base = ply * MAX_MOVES;
    int64_t k0 = st->killers[ply * 2];
    int64_t k1 = st->killers[ply * 2 + 1];
    int64_t sd = st->bd[BD_SIDE];
    int64_t c = st->bd[BD_CASTLE];
    int64_t opp = 1 - sd;
    int64_t cnt = 0;
    for (int64_t sq = 0; sq < 64; sq++) {
        int64_t p = st->bd[sq];
        if (p != 0 && (p >> 3) == sd) {
            int64_t pt = p & 7;
            if (pt == 1) cnt = gen_pawn(st, base, k0, k1, cnt, sq);
            else cnt = gen_piece(st, base, k0, k1, cnt, sq, pt);
        }
    }
    int64_t ks = (sd == 0) ? 4 : 60;
    int64_t kb = (sd == 0) ? 1 : 4;
    int64_t qb = (sd == 0) ? 2 : 8;
    for (int k = 0; k < 2; k++) {
        int64_t bit = (k == 0) ? kb : qb;
        int64_t stp = (k == 0) ? 1 : -1;
        int ex = (k == 0) ? 1 : (st->bd[ks - 3] == 0);
        if ((c & bit) != 0 && st->bd[ks + stp] == 0 && st->bd[ks + stp * 2] == 0 && ex
            && !is_attacked(st->bd, ks, opp)
            && !is_attacked(st->bd, ks + stp, opp)
            && !is_attacked(st->bd, ks + stp * 2, opp)) {
            cnt = push_mv(st, base, k0, k1, cnt, emv(ks, ks + stp * 2, 0, 3));
        }
    }
    return cnt;
}

static int64_t pick_best(Engine *st, int64_t base, int64_t i, int64_t cnt) {
    int64_t bi = i;
    int64_t be = st->mv_buf[base + i];
    for (int64_t j = i + 1; j < cnt; j++) {
        int64_t e = st->mv_buf[base + j];
        if (e > be) {
            bi = j;
            be = e;
        }
    }
    if (bi != i) {
        st->mv_buf[base + bi] = st->mv_buf[base + i];
        st->mv_buf[base + i] = be;
    }
    return be & 262143;
}

static int64_t ab_search(Engine *st, int64_t dep, int64_t alpha, int64_t beta, int64_t ply) {
    st->nodes++;
    if (dep <= 0 || ply >= MAX_PLY - 1) {
        return nnue_eval(st);
    }
    int64_t sd = st->bd[BD_SIDE];
    int64_t opp = 1 - sd;
    int64_t k0 = st->killers[ply * 2];
    int64_t k1 = st->killers[ply * 2 + 1];
    int64_t cnt = gen_moves(st, ply);
    int64_t base = ply * MAX_MOVES;
    int64_t best_sc = -30000;
    int64_t best_mv = 0;
    int64_t legal_cnt = 0;
    int64_t a = alpha;
    for (int64_t i = 0; i < cnt; i++) {
        int64_t mv = pick_best(st, base, i, cnt);
        int64_t upk = make_mv(st, mv);
        if (is_attacked(st->bd, st->bd[BD_WK + sd], opp)) {
            unmake_mv(st, mv, upk);
            continue;
        }
        legal_cnt++;
        int64_t pr = (mv >> 12) & 7;
        int64_t fl = (mv >> 15) & 7;
        int is_quiet = (fl != 1 && fl != 2 && pr == 0);
        if (is_quiet && (mv == k0 || mv == k1)) {
            st->killer_hits++;
        }
        int64_t sc = -ab_search(st, dep - 1, -beta, -a, ply + 1);
        unmake_mv(st, mv, upk);
        if (sc > best_sc) {
            best_sc = sc;
            best_mv = mv;
        }
        if (sc > a) a = sc;
        if (a >= beta) {
            st->beta_cuts++;
            if (is_quiet && mv != st->killers[ply * 2]) {
                st->killers[ply * 2 + 1] = st->killers[ply * 2];
                st->killers[ply * 2] = mv;
            }
            break;
        }
    }
    if (legal_cnt == 0) {
        return is_attacked(st->bd, st->bd[BD_WK + sd], opp) ? (-29000 + ply) : 0;
    }
    if (ply == 0) st->root_best = best_mv;
    return best_sc;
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
    int64_t npos = BASE_POS * scale;
    Engine *st = (Engine *)calloc(1, sizeof(Engine));
    init_weights(st);

    U64 chk = {3421674724LL, 2216829733LL};
    int64_t tot_nodes = 0;
    int64_t tot_cuts = 0;
    int64_t tot_kh = 0;
    int64_t tot_upd = 0;
    int64_t tot_drift = 0;
    int64_t eval_sum = 0;
    int64_t last_mv = 0;

    printf("chess_nnue_incremental_ab scale=%lld positions=%lld depth=%d nnue_h=%d\n",
           (long long)scale, (long long)npos, SEARCH_DEPTH, NNUE_H);

    for (int64_t p = 0; p < npos; p++) {
        int64_t fid = p & 3;
        int64_t flip_c = (p >> 2) & 1;
        load_fen(st, FENS[fid], flip_c);
        int64_t init_acc[NNUE_H * 2];
        for (int i = 0; i < NNUE_H * 2; i++) init_acc[i] = st->acc[i];

        int64_t ev = ab_search(st, SEARCH_DEPTH, -30000, 30000, 0);
        int64_t drift = 0;
        for (int i = 0; i < NNUE_H * 2; i++) {
            int64_t df = st->acc[i] - init_acc[i];
            drift += (df < 0) ? -df : df;
        }
        last_mv = st->root_best;
        tot_nodes += st->nodes;
        tot_cuts += st->beta_cuts;
        tot_kh += st->killer_hits;
        tot_upd += st->nnue_upd;
        tot_drift += drift;
        eval_sum += ev;

        chk = fnv_i64(chk, p);
        chk = fnv_i64(chk, st->root_best);
        chk = fnv_i64(chk, ev);
        chk = fnv_i64(chk, st->nodes);
        chk = fnv_i64(chk, st->beta_cuts);
        chk = fnv_i64(chk, st->killer_hits);
        chk = fnv_i64(chk, st->nnue_upd);

        if (p < BASE_POS) {
            char uci[6];
            fmt_uci(st->root_best, uci);
            printf("pos%lld move=%s eval=%lld nodes=%lld beta_cuts=%lld killer_hits=%lld nnue_upd=%lld\n",
                   (long long)p, uci, (long long)ev, (long long)st->nodes,
                   (long long)st->beta_cuts, (long long)st->killer_hits, (long long)st->nnue_upd);
        }
    }

    chk = fnv_i64(chk, tot_nodes);
    chk = fnv_i64(chk, eval_sum);
    chk = fnv_i64(chk, tot_cuts);
    chk = fnv_i64(chk, tot_kh);
    chk = fnv_i64(chk, tot_upd);
    chk = fnv_i64(chk, tot_drift);
    char hex[17];
    char last_uci[6];
    fnv_hex(chk, hex);
    fmt_uci(last_mv, last_uci);
    printf("summary last_move=%s nodes=%lld eval_sum=%lld beta_cuts=%lld killer_hits=%lld nnue_upd=%lld acc_drift=%lld fnv64=%s\n",
           last_uci, (long long)tot_nodes, (long long)eval_sum, (long long)tot_cuts,
           (long long)tot_kh, (long long)tot_upd, (long long)tot_drift, hex);

    free(st);
    return 0;
}
