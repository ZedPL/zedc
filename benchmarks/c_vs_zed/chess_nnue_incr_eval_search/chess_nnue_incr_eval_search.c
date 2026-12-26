/*
 * Chess Incremental NNUE Clipped-ReLU Accumulator Evaluation inside Alpha-Beta PVS
 * + Killer & History Heuristics + Quiescence Search (C99 Reference).
 *
 * Bit-exact counterpart to chess_nnue_incr_eval_search.zed.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    H_DIM = 32,
    ACC_STRIDE = 64,
    MAX_PLY = 24,
    QS_MAX_PLY = 7,
    MV_STRIDE = 128,
    INF_SCORE = 30000,
    MATE_SCORE = 29000,
    MAX_DEPTH = 5,
    N_POSITIONS = 6
};

static const int MAT[7] = {0, 100, 320, 330, 500, 900, 0};
static const int DR[16] = {-1, -1, 1, 1, -1, 1, 0, 0, -2, -2, -1, -1, 1, 1, 2, 2};
static const int DF[16] = {-1, 1, -1, 1, 0, 0, -1, 1, -1, 1, -2, 2, -2, 2, -1, 1};

static const char *FENS[N_POSITIONS] = {
    "r3k2r/p1ppqpb1/bn2pnp1/3PN3/1p2P3/2N2Q1p/PPPBBPPP/R3K2R w KQkq - 0 1",
    "r1bq1rk1/ppp2ppp/2n1pn2/3p4/1bPP4/2NBPN2/PP3PPP/R1BQK2R w KQ - 0 1",
    "r2q1rk1/pp1bbppp/2n1pn2/2pp4/3P4/2PBPN2/PP1N1PPP/R1BQ1RK1 b - - 0 1",
    "4r1k1/p4ppp/1p6/2pP4/2P5/1P3N2/P4PPP/4R1K1 w - - 0 1",
    "r1b2rk1/2q1bppp/p2p1n2/np2p3/3PP3/2N1BN1P/PPB2PP1/R2Q1RK1 w - - 0 1",
    "r4rk1/1pp1qppp/p1np1n2/2b1p1B1/2B1P1b1/P1NP1N2/1PP1QPPP/R4RK1 w - - 0 1"
};

typedef struct {
    int bd[69];
    int acc[MAX_PLY * ACC_STRIDE];
    int ft_b[H_DIM];
    int ft_w[768 * H_DIM];
    int out_w[ACC_STRIDE];
    int out_b;
    int killers[MAX_PLY * 2];
    int pv_move[MAX_PLY];
    int history[2 * 4096];
    int mv_buf[MAX_PLY * MV_STRIDE];
    int sc_buf[MAX_PLY * MV_STRIDE];
    int u_cap[MAX_PLY];
    int u_castle[MAX_PLY];
    int u_ep[MAX_PLY];
    int u_moved[MAX_PLY];
    int root_best;
    int64_t nodes;
    int64_t qnodes;
    int64_t beta_cuts;
    int64_t pvs_re;
    int64_t killer_hits;
    int64_t hist_upd;
    int64_t nnue_upd;
} Engine;

static inline int emv(int fr, int to, int pr, int fl) {
    return fr + (to << 6) + (pr << 12) + (fl << 15);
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

static uint64_t fnv_u64(uint64_t h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h ^= (uv >> (k * 8)) & 0xFFULL;
        h *= 1099511628211ULL;
    }
    return h;
}

static void init_weights(Engine *e) {
    uint32_t s = 1513953767U;
    for (int h = 0; h < H_DIM; h++) {
        s = (uint32_t)((uint64_t)s * 1664525ULL + 1013904223ULL);
        e->ft_b[h] = 48 + (int)((s >> 16) & 31U) - 16;
    }
    for (int f = 0; f < 768; f++) {
        int pc_i = f >> 6;
        int sq = f & 63;
        int is_w = pc_i < 6;
        int pt = (pc_i % 6) + 1;
        int rk = sq >> 3;
        int fl = sq & 7;
        int dr = (rk * 2 >= 7) ? (rk * 2 - 7) : (7 - rk * 2);
        int df = (fl * 2 >= 7) ? (fl * 2 - 7) : (7 - fl * 2);
        int adv = (pt == 1) ? (is_w ? rk * 6 : (7 - rk) * 6) : 0;
        int base = (is_w ? 1 : -1) * ((MAT[pt] >> 3) + (((14 - dr - df) * 2 + adv) >> 2));
        for (int h = 0; h < H_DIM; h++) {
            s = (uint32_t)((uint64_t)s * 1664525ULL + 1013904223ULL);
            int noise = (int)((s >> 16) & 15U) - 8;
            int val = ((h < 16) ? base : -base) + noise;
            if (val < -127) val = -127;
            if (val > 127) val = 127;
            e->ft_w[f * H_DIM + h] = val;
        }
    }
    for (int i = 0; i < ACC_STRIDE; i++) {
        int h = i & 31;
        int sgn = (i < 32) ? 1 : -1;
        int w = (h < 16) ? (12 + h) : -(12 + (h - 16));
        e->out_w[i] = sgn * w;
    }
    e->out_b = 12;
}

static void acc_delta(Engine *e, int ply, int p, int sq, int sign) {
    int c = p >> 3;
    int pt = (p & 7) - 1;
    int fw = ((c * 6 + pt) * 64 + sq) * H_DIM;
    int fb = (((1 - c) * 6 + pt) * 64 + (sq ^ 56)) * H_DIM;
    int base = ply * ACC_STRIDE;
    for (int h = 0; h < H_DIM; h++) {
        e->acc[base + h] += e->ft_w[fw + h] * sign;
        e->acc[base + H_DIM + h] += e->ft_w[fb + h] * sign;
    }
    e->nnue_upd += 1;
}

static void acc_copy(Engine *e, int dst_ply, int src_ply) {
    int dst = dst_ply * ACC_STRIDE;
    int src = src_ply * ACC_STRIDE;
    for (int i = 0; i < ACC_STRIDE; i++) {
        e->acc[dst + i] = e->acc[src + i];
    }
}

static int nnue_eval(const Engine *e, int ply) {
    int base = ply * ACC_STRIDE;
    int o0 = (e->bd[64] == 0) ? base : (base + H_DIM);
    int o1 = (e->bd[64] == 0) ? (base + H_DIM) : base;
    int sum = e->out_b;
    for (int h = 0; h < H_DIM; h++) {
        int x0 = e->acc[o0 + h];
        int x1 = e->acc[o1 + h];
        int c0 = (x0 < 0) ? 0 : ((x0 > 127) ? 127 : x0);
        int c1 = (x1 < 0) ? 0 : ((x1 > 127) ? 127 : x1);
        sum += c0 * e->out_w[h] + c1 * e->out_w[H_DIM + h];
    }
    return (sum >= 0) ? (sum >> 6) : -((-sum) >> 6);
}

static int char_to_piece(char ch) {
    switch (ch) {
        case 'P': return 1;
        case 'N': return 2;
        case 'B': return 3;
        case 'R': return 4;
        case 'Q': return 5;
        case 'K': return 6;
        case 'p': return 9;
        case 'n': return 10;
        case 'b': return 11;
        case 'r': return 12;
        case 'q': return 13;
        case 'k': return 14;
        default: return 0;
    }
}

static void load_fen(Engine *e, const char *fen) {
    for (int i = 0; i < 69; i++) e->bd[i] = 0;
    e->bd[66] = -1;
    for (int i = 0; i < MAX_PLY * 2; i++) e->killers[i] = 0;
    for (int i = 0; i < MAX_PLY; i++) e->pv_move[i] = 0;
    for (int i = 0; i < 2 * 4096; i++) e->history[i] = 0;
    for (int h = 0; h < H_DIM; h++) {
        e->acc[h] = e->ft_b[h];
        e->acc[H_DIM + h] = e->ft_b[h];
    }
    e->root_best = 0;

    int sec = 0;
    int rk = 7;
    int fl = 0;
    int ep_f = -1;
    int len = (int)strlen(fen);
    for (int i = 0; i < len; i++) {
        char ch = fen[i];
        if (ch == ' ') {
            sec += 1;
        } else if (sec == 0) {
            if (ch == '/') {
                rk -= 1;
                fl = 0;
            } else if (ch >= '1' && ch <= '8') {
                fl += (int)(ch - '0');
            } else {
                int p = char_to_piece(ch);
                int sq = rk * 8 + fl;
                if (p != 0) {
                    e->bd[sq] = p;
                    if (p == 6) e->bd[67] = sq;
                    if (p == 14) e->bd[68] = sq;
                    acc_delta(e, 0, p, sq, 1);
                }
                fl += 1;
            }
        } else if (sec == 1) {
            if (ch == 'b') e->bd[64] = 1;
        } else if (sec == 2) {
            if (ch == 'K') e->bd[65] |= 1;
            else if (ch == 'Q') e->bd[65] |= 2;
            else if (ch == 'k') e->bd[65] |= 4;
            else if (ch == 'q') e->bd[65] |= 8;
        } else if (sec == 3) {
            if (ch >= 'a' && ch <= 'h') ep_f = (int)(ch - 'a');
            else if (ch >= '1' && ch <= '8' && ep_f >= 0) {
                e->bd[66] = (int)(ch - '1') * 8 + ep_f;
            }
        }
    }
}

static int is_sq_attacked(const Engine *e, int sq, int by_side) {
    int rk = sq >> 3;
    int fl = sq & 7;
    int pawn_rk = (by_side == 0) ? (rk - 1) : (rk + 1);
    int pawn_p = (by_side << 3) | 1;
    if (pawn_rk >= 0 && pawn_rk < 8) {
        if (fl > 0 && e->bd[pawn_rk * 8 + fl - 1] == pawn_p) return 1;
        if (fl < 7 && e->bd[pawn_rk * 8 + fl + 1] == pawn_p) return 1;
    }
    int kn_p = (by_side << 3) | 2;
    for (int d = 8; d < 16; d++) {
        int r = rk + DR[d];
        int f = fl + DF[d];
        if (r >= 0 && r < 8 && f >= 0 && f < 8) {
            if (e->bd[r * 8 + f] == kn_p) return 1;
        }
    }
    int ki_p = (by_side << 3) | 6;
    for (int d = 0; d < 8; d++) {
        int r = rk + DR[d];
        int f = fl + DF[d];
        if (r >= 0 && r < 8 && f >= 0 && f < 8) {
            if (e->bd[r * 8 + f] == ki_p) return 1;
        }
    }
    int bi_p = (by_side << 3) | 3;
    int ro_p = (by_side << 3) | 4;
    int qu_p = (by_side << 3) | 5;
    for (int d = 0; d < 8; d++) {
        int dr = DR[d];
        int df = DF[d];
        int r = rk + dr;
        int f = fl + df;
        while (r >= 0 && r < 8 && f >= 0 && f < 8) {
            int p = e->bd[r * 8 + f];
            if (p != 0) {
                if (d < 4) {
                    if (p == bi_p || p == qu_p) return 1;
                } else {
                    if (p == ro_p || p == qu_p) return 1;
                }
                break;
            }
            r += dr;
            f += df;
        }
    }
    return 0;
}

static int gen_moves(Engine *e, int ply, int caps_only) {
    int side = e->bd[64];
    int castle = e->bd[65];
    int ep = e->bd[66];
    int opp = 1 - side;
    int base = ply * MV_STRIDE;
    int cnt = 0;

    for (int sq = 0; sq < 64; sq++) {
        int p = e->bd[sq];
        if (p == 0 || (p >> 3) != side) continue;
        int pt = p & 7;
        int rk = sq >> 3;
        int fl = sq & 7;
        if (pt == 1) {
            int dir = (side == 0) ? 8 : -8;
            int start_r = (side == 0) ? 1 : 6;
            int promo_r = (side == 0) ? 7 : 0;
            int t1 = sq + dir;
            if (e->bd[t1] == 0) {
                if ((t1 >> 3) == promo_r) {
                    if (caps_only) {
                        e->mv_buf[base + cnt++] = emv(sq, t1, 5, 0);
                    } else {
                        e->mv_buf[base + cnt++] = emv(sq, t1, 5, 0);
                        e->mv_buf[base + cnt++] = emv(sq, t1, 4, 0);
                        e->mv_buf[base + cnt++] = emv(sq, t1, 3, 0);
                        e->mv_buf[base + cnt++] = emv(sq, t1, 2, 0);
                    }
                } else if (!caps_only) {
                    e->mv_buf[base + cnt++] = emv(sq, t1, 0, 0);
                    if (rk == start_r && e->bd[t1 + dir] == 0) {
                        e->mv_buf[base + cnt++] = emv(sq, t1 + dir, 0, 4);
                    }
                }
            }
            for (int ci = 0; ci < 2; ci++) {
                int df = (ci == 0) ? -1 : 1;
                int nf = fl + df;
                if (nf < 0 || nf > 7) continue;
                int tc = sq + dir + df;
                int tp = e->bd[tc];
                if (tp != 0 && (tp >> 3) == opp) {
                    if ((tc >> 3) == promo_r) {
                        if (caps_only) {
                            e->mv_buf[base + cnt++] = emv(sq, tc, 5, 1);
                        } else {
                            e->mv_buf[base + cnt++] = emv(sq, tc, 5, 1);
                            e->mv_buf[base + cnt++] = emv(sq, tc, 4, 1);
                            e->mv_buf[base + cnt++] = emv(sq, tc, 3, 1);
                            e->mv_buf[base + cnt++] = emv(sq, tc, 2, 1);
                        }
                    } else {
                        e->mv_buf[base + cnt++] = emv(sq, tc, 0, 1);
                    }
                } else if (tc == ep) {
                    e->mv_buf[base + cnt++] = emv(sq, tc, 0, 2);
                }
            }
        } else if (pt == 2) {
            for (int d = 8; d < 16; d++) {
                int r = rk + DR[d];
                int f = fl + DF[d];
                if (r < 0 || r > 7 || f < 0 || f > 7) continue;
                int to = r * 8 + f;
                int tp = e->bd[to];
                if (tp == 0) {
                    if (!caps_only) e->mv_buf[base + cnt++] = emv(sq, to, 0, 0);
                } else if ((tp >> 3) == opp) {
                    e->mv_buf[base + cnt++] = emv(sq, to, 0, 1);
                }
            }
        } else if (pt == 6) {
            for (int d = 0; d < 8; d++) {
                int r = rk + DR[d];
                int f = fl + DF[d];
                if (r < 0 || r > 7 || f < 0 || f > 7) continue;
                int to = r * 8 + f;
                int tp = e->bd[to];
                if (tp == 0) {
                    if (!caps_only) e->mv_buf[base + cnt++] = emv(sq, to, 0, 0);
                } else if ((tp >> 3) == opp) {
                    e->mv_buf[base + cnt++] = emv(sq, to, 0, 1);
                }
            }
            if (!caps_only) {
                if (side == 0 && sq == 4) {
                    if ((castle & 1) && e->bd[5] == 0 && e->bd[6] == 0 && e->bd[7] == 4
                        && !is_sq_attacked(e, 4, 1) && !is_sq_attacked(e, 5, 1)
                        && !is_sq_attacked(e, 6, 1)) {
                        e->mv_buf[base + cnt++] = emv(4, 6, 0, 3);
                    }
                    if ((castle & 2) && e->bd[3] == 0 && e->bd[2] == 0 && e->bd[1] == 0
                        && e->bd[0] == 4 && !is_sq_attacked(e, 4, 1)
                        && !is_sq_attacked(e, 3, 1) && !is_sq_attacked(e, 2, 1)) {
                        e->mv_buf[base + cnt++] = emv(4, 2, 0, 3);
                    }
                } else if (side == 1 && sq == 60) {
                    if ((castle & 4) && e->bd[61] == 0 && e->bd[62] == 0 && e->bd[63] == 12
                        && !is_sq_attacked(e, 60, 0) && !is_sq_attacked(e, 61, 0)
                        && !is_sq_attacked(e, 62, 0)) {
                        e->mv_buf[base + cnt++] = emv(60, 62, 0, 3);
                    }
                    if ((castle & 8) && e->bd[59] == 0 && e->bd[58] == 0 && e->bd[57] == 0
                        && e->bd[56] == 12 && !is_sq_attacked(e, 60, 0)
                        && !is_sq_attacked(e, 59, 0) && !is_sq_attacked(e, 58, 0)) {
                        e->mv_buf[base + cnt++] = emv(60, 58, 0, 3);
                    }
                }
            }
        } else {
            int d0 = (pt == 4) ? 4 : 0;
            int d1 = (pt == 3) ? 4 : 8;
            for (int d = d0; d < d1; d++) {
                int dr = DR[d];
                int df = DF[d];
                int r = rk + dr;
                int f = fl + df;
                while (r >= 0 && r < 8 && f >= 0 && f < 8) {
                    int to = r * 8 + f;
                    int tp = e->bd[to];
                    if (tp == 0) {
                        if (!caps_only) e->mv_buf[base + cnt++] = emv(sq, to, 0, 0);
                    } else {
                        if ((tp >> 3) == opp) {
                            e->mv_buf[base + cnt++] = emv(sq, to, 0, 1);
                        }
                        break;
                    }
                    r += dr;
                    f += df;
                }
            }
        }
    }
    return cnt;
}

static void make_move(Engine *e, int ply, int mv) {
    int fr = mv & 63;
    int to = (mv >> 6) & 63;
    int pr = (mv >> 12) & 7;
    int fl = (mv >> 15) & 7;
    int side = e->bd[64];
    int moved = e->bd[fr];
    int cap = (fl == 2) ? e->bd[(side == 0) ? (to - 8) : (to + 8)] : e->bd[to];
    int placed = (pr != 0) ? ((side << 3) | pr) : moved;

    e->u_cap[ply] = cap;
    e->u_castle[ply] = e->bd[65];
    e->u_ep[ply] = e->bd[66];
    e->u_moved[ply] = moved;

    acc_copy(e, ply + 1, ply);
    acc_delta(e, ply + 1, moved, fr, -1);
    if (cap != 0) {
        int csq = (fl == 2) ? ((side == 0) ? (to - 8) : (to + 8)) : to;
        acc_delta(e, ply + 1, cap, csq, -1);
        if (fl == 2) e->bd[csq] = 0;
    }
    acc_delta(e, ply + 1, placed, to, 1);

    e->bd[fr] = 0;
    e->bd[to] = placed;
    if ((moved & 7) == 6) {
        e->bd[67 + side] = to;
    }

    if (fl == 3) {
        int rfr = 0, rto = 0;
        if (to == 6) { rfr = 7; rto = 5; }
        else if (to == 2) { rfr = 0; rto = 3; }
        else if (to == 62) { rfr = 63; rto = 61; }
        else { rfr = 56; rto = 59; }
        int rp = e->bd[rfr];
        acc_delta(e, ply + 1, rp, rfr, -1);
        acc_delta(e, ply + 1, rp, rto, 1);
        e->bd[rfr] = 0;
        e->bd[rto] = rp;
    }

    e->bd[65] = e->bd[65] & cmask(fr) & cmask(to);
    e->bd[66] = (fl == 4) ? ((fr + to) >> 1) : -1;
    e->bd[64] = 1 - side;
}

static void unmake_move(Engine *e, int ply, int mv) {
    int fr = mv & 63;
    int to = (mv >> 6) & 63;
    int fl = (mv >> 15) & 7;
    int side = 1 - e->bd[64];
    int moved = e->u_moved[ply];
    int cap = e->u_cap[ply];

    e->bd[64] = side;
    e->bd[65] = e->u_castle[ply];
    e->bd[66] = e->u_ep[ply];
    e->bd[fr] = moved;
    if ((moved & 7) == 6) {
        e->bd[67 + side] = fr;
    }
    if (fl == 2) {
        e->bd[to] = 0;
        e->bd[(side == 0) ? (to - 8) : (to + 8)] = cap;
    } else {
        e->bd[to] = cap;
    }
    if (fl == 3) {
        int rfr = 0, rto = 0;
        if (to == 6) { rfr = 7; rto = 5; }
        else if (to == 2) { rfr = 0; rto = 3; }
        else if (to == 62) { rfr = 63; rto = 61; }
        else { rfr = 56; rto = 59; }
        e->bd[rfr] = e->bd[rto];
        e->bd[rto] = 0;
    }
}

static void score_moves(Engine *e, int ply, int cnt, int caps_only) {
    int base = ply * MV_STRIDE;
    int side = e->bd[64];
    int pv = e->pv_move[ply];
    int k0 = e->killers[ply * 2];
    int k1 = e->killers[ply * 2 + 1];
    for (int i = 0; i < cnt; i++) {
        int mv = e->mv_buf[base + i];
        int fr = mv & 63;
        int to = (mv >> 6) & 63;
        int pr = (mv >> 12) & 7;
        int fl = (mv >> 15) & 7;
        int sc = 0;
        if (!caps_only && mv == pv) {
            sc = 1000000;
        } else if (fl == 1 || fl == 2 || pr != 0) {
            int vic = (fl == 2) ? 1 : (e->bd[to] & 7);
            int att = e->bd[fr] & 7;
            sc = 100000 + MAT[vic] * 16 - MAT[att] + MAT[pr] * 8;
        } else if (!caps_only && mv == k0) {
            sc = 90000;
        } else if (!caps_only && mv == k1) {
            sc = 80000;
        } else {
            sc = e->history[side * 4096 + fr * 64 + to];
        }
        e->sc_buf[base + i] = sc;
    }
}

static int pick_move(Engine *e, int ply, int idx, int cnt) {
    int base = ply * MV_STRIDE;
    int best_i = idx;
    int best_s = e->sc_buf[base + idx];
    for (int j = idx + 1; j < cnt; j++) {
        int s = e->sc_buf[base + j];
        if (s > best_s) {
            best_s = s;
            best_i = j;
        }
    }
    if (best_i != idx) {
        int tm = e->mv_buf[base + idx];
        e->mv_buf[base + idx] = e->mv_buf[base + best_i];
        e->mv_buf[base + best_i] = tm;
        int ts = e->sc_buf[base + idx];
        e->sc_buf[base + idx] = e->sc_buf[base + best_i];
        e->sc_buf[base + best_i] = ts;
    }
    return e->mv_buf[base + idx];
}

static int qsearch(Engine *e, int ply, int alpha, int beta) {
    e->qnodes += 1;
    int stand_pat = nnue_eval(e, ply);
    if (stand_pat >= beta) {
        e->beta_cuts += 1;
        return beta;
    }
    if (stand_pat > alpha) {
        alpha = stand_pat;
    }
    if (ply >= QS_MAX_PLY) {
        return alpha;
    }
    int cnt = gen_moves(e, ply, 1);
    score_moves(e, ply, cnt, 1);
    int side = e->bd[64];
    for (int i = 0; i < cnt; i++) {
        int mv = pick_move(e, ply, i, cnt);
        make_move(e, ply, mv);
        if (is_sq_attacked(e, e->bd[67 + side], 1 - side)) {
            unmake_move(e, ply, mv);
            continue;
        }
        int sc = -qsearch(e, ply + 1, -beta, -alpha);
        unmake_move(e, ply, mv);
        if (sc >= beta) {
            e->beta_cuts += 1;
            return beta;
        }
        if (sc > alpha) {
            alpha = sc;
        }
    }
    return alpha;
}

static int pvs(Engine *e, int depth, int ply, int alpha, int beta) {
    if (depth <= 0) {
        return qsearch(e, ply, alpha, beta);
    }
    e->nodes += 1;
    int cnt = gen_moves(e, ply, 0);
    score_moves(e, ply, cnt, 0);
    int side = e->bd[64];
    int orig_alpha = alpha;
    int legal = 0;
    int best_mv = 0;
    int best_sc = -INF_SCORE;

    for (int i = 0; i < cnt; i++) {
        int mv = pick_move(e, ply, i, cnt);
        make_move(e, ply, mv);
        if (is_sq_attacked(e, e->bd[67 + side], 1 - side)) {
            unmake_move(e, ply, mv);
            continue;
        }
        legal += 1;
        int sc;
        if (legal == 1) {
            sc = -pvs(e, depth - 1, ply + 1, -beta, -alpha);
        } else {
            sc = -pvs(e, depth - 1, ply + 1, -alpha - 1, -alpha);
            if (sc > alpha && sc < beta) {
                e->pvs_re += 1;
                sc = -pvs(e, depth - 1, ply + 1, -beta, -alpha);
            }
        }
        unmake_move(e, ply, mv);
        if (sc > best_sc) {
            best_sc = sc;
            best_mv = mv;
        }
        if (sc > alpha) {
            alpha = sc;
            if (ply == 0) {
                e->root_best = mv;
            }
            if (alpha >= beta) {
                e->beta_cuts += 1;
                int pr = (mv >> 12) & 7;
                int fl = (mv >> 15) & 7;
                if ((fl == 0 || fl == 4) && pr == 0) {
                    int k0 = e->killers[ply * 2];
                    int k1 = e->killers[ply * 2 + 1];
                    if (mv == k0 || mv == k1) {
                        e->killer_hits += 1;
                    } else {
                        e->killers[ply * 2 + 1] = k0;
                        e->killers[ply * 2] = mv;
                    }
                    int fr = mv & 63;
                    int to = (mv >> 6) & 63;
                    int hi = side * 4096 + fr * 64 + to;
                    int nv = e->history[hi] + depth * depth;
                    e->history[hi] = (nv > 60000) ? 60000 : nv;
                    e->hist_upd += 1;
                }
                return beta;
            }
        }
    }

    if (legal == 0) {
        if (is_sq_attacked(e, e->bd[67 + side], 1 - side)) {
            return -MATE_SCORE + ply;
        }
        return 0;
    }
    if (best_sc > orig_alpha && best_mv != 0) {
        e->pv_move[ply] = best_mv;
    }
    return alpha;
}

int main(void) {
    Engine *e = (Engine *)calloc(1, sizeof(Engine));
    if (!e) return 1;
    init_weights(e);

    uint64_t chk = 14695981039346656037ULL;
    int64_t score_sum = 0;

    for (int p = 0; p < N_POSITIONS; p++) {
        load_fen(e, FENS[p]);
        int last_sc = 0;
        for (int d = 1; d <= MAX_DEPTH; d++) {
            last_sc = pvs(e, d, 0, -INF_SCORE, INF_SCORE);
            chk = fnv_u64(chk, (int64_t)last_sc);
            chk = fnv_u64(chk, (int64_t)e->root_best);
        }
        score_sum += (int64_t)last_sc;
        chk = fnv_u64(chk, e->nodes);
        chk = fnv_u64(chk, e->qnodes);
        chk = fnv_u64(chk, e->beta_cuts);
        chk = fnv_u64(chk, e->pvs_re);
        chk = fnv_u64(chk, e->killer_hits);
        chk = fnv_u64(chk, e->hist_upd);
        chk = fnv_u64(chk, e->nnue_upd);
    }

    printf("chess_nnue_incr_eval_search positions=%d depth=%d nodes=%lld qnodes=%lld "
           "beta_cuts=%lld pvs_re=%lld killer_hits=%lld hist_upd=%lld nnue_upd=%lld "
           "score_sum=%lld fnv64=%016llx\n",
           N_POSITIONS, MAX_DEPTH, (long long)e->nodes, (long long)e->qnodes,
           (long long)e->beta_cuts, (long long)e->pvs_re, (long long)e->killer_hits,
           (long long)e->hist_upd, (long long)e->nnue_upd, (long long)score_sum,
           (unsigned long long)chk);

    free(e);
    return 0;
}
