/* Chess Search Benchmark: Negamax Alpha-Beta PVS with Late Move Reductions (LMR),
 * Null-Move Pruning (NMP), Full Static Exchange Evaluation (SEE) with X-Ray Discovery,
 * Zobrist Transposition Table, Killer Moves, History Heuristic (with Malus), and Quiescence.
 * C99 Reference — Bit-exact parity with Pure-Zed counterpart.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define TT_SIZE 16384
#define TT_MASK 16383
#define MAX_PLY 64
#define MAX_MOVES 128
#define INF_SCORE 30000
#define MATE_SCORE 29000

#define FLAG_QUIET 0
#define FLAG_CAP 1
#define FLAG_DPUSH 2
#define FLAG_EP 3
#define FLAG_KCASTLE 4
#define FLAG_QCASTLE 5

#define TT_NONE 0
#define TT_EXACT 1
#define TT_LOWER 2
#define TT_UPPER 3

#define STAT_NODES 0
#define STAT_QNODES 1
#define STAT_TT_HITS 2
#define STAT_TT_CUTS 3
#define STAT_NULL_TRIES 4
#define STAT_NULL_CUTS 5
#define STAT_LMR_REDS 6
#define STAT_LMR_RESRC 7
#define STAT_SEE_CALLS 8
#define STAT_SEE_PRUNES 9
#define STAT_BETA_CUTS 10
#define STAT_COUNT 11

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Fnv64;

typedef struct {
    uint32_t zob_piece_lo[13 * 64];
    uint32_t zob_piece_hi[13 * 64];
    uint32_t zob_castle_lo[16];
    uint32_t zob_castle_hi[16];
    uint32_t zob_ep_lo[65];
    uint32_t zob_ep_hi[65];
    uint32_t zob_side_lo;
    uint32_t zob_side_hi;
    int32_t pval[7];
    int32_t pst[7 * 64];
    int32_t castle_mask[64];
    int32_t lmr_red[64 * 64];
} Tables;

typedef struct {
    int32_t bd[64];
    int32_t side;
    int32_t castle;
    int32_t ep;
    int32_t king_sq[2];
    uint32_t z_lo;
    uint32_t z_hi;

    /* TT: 4 ints per entry: key_lo, key_hi, meta (depth<<20 | flag<<18 | (score+32768)), best_mv */
    uint32_t tt_lo[TT_SIZE];
    uint32_t tt_hi[TT_SIZE];
    int32_t tt_meta[TT_SIZE];
    int32_t tt_mv[TT_SIZE];

    int32_t killers[MAX_PLY * 2];
    int32_t hist[2 * 64 * 64];
    int32_t mv_buf[MAX_PLY * MAX_MOVES];
    int32_t sc_buf[MAX_PLY * MAX_MOVES];
    int32_t see_bd[64];
    int32_t see_gain[32];

    int64_t stats[STAT_COUNT];
    int32_t best_mv;
} Search;

static Fnv64 fnv_init(void) {
    Fnv64 h;
    h.hi = 3421674724u;
    h.lo = 2216829733u;
    return h;
}

static Fnv64 fnv_step(Fnv64 h, int64_t v) {
    uint64_t u = (uint64_t)v;
    uint64_t hi = (uint64_t)h.hi;
    uint64_t lo = (uint64_t)h.lo;
    for (int k = 0; k < 8; k++) {
        uint64_t b = (u >> (k * 8)) & 255ULL;
        uint64_t x = lo ^ b;
        uint64_t p = x * 435ULL;
        uint64_t nhi = (hi * 435ULL + (x & 16777215ULL) * 256ULL + (p >> 32)) & 4294967295ULL;
        hi = nhi;
        lo = p & 4294967295ULL;
    }
    Fnv64 out;
    out.hi = (uint32_t)hi;
    out.lo = (uint32_t)lo;
    return out;
}

static uint32_t xorshift32(uint32_t *st) {
    uint32_t x = *st;
    x ^= (x << 13);
    x ^= (x >> 17);
    x ^= (x << 5);
    *st = x;
    return x;
}

static int32_t piece_type(int32_t p) {
    return (p == 0) ? 0 : ((p <= 6) ? p : (p - 6));
}

static int32_t piece_color(int32_t p) {
    return (p <= 6) ? 0 : 1;
}

static int32_t make_piece(int32_t side, int32_t pt) {
    return side * 6 + pt;
}

static int32_t pack_mv(int32_t fr, int32_t to, int32_t promo, int32_t flag) {
    return fr | (to << 6) | (promo << 12) | (flag << 15);
}

static int32_t mv_from(int32_t mv) { return mv & 63; }
static int32_t mv_to(int32_t mv) { return (mv >> 6) & 63; }
static int32_t mv_promo(int32_t mv) { return (mv >> 12) & 7; }
static int32_t mv_flag(int32_t mv) { return (mv >> 15) & 7; }

static void init_tables(Tables *t) {
    uint32_t rng = 0x9E3779B9u;
    for (int i = 0; i < 13 * 64; i++) {
        t->zob_piece_lo[i] = xorshift32(&rng);
        t->zob_piece_hi[i] = xorshift32(&rng);
    }
    for (int i = 0; i < 16; i++) {
        t->zob_castle_lo[i] = xorshift32(&rng);
        t->zob_castle_hi[i] = xorshift32(&rng);
    }
    for (int i = 0; i < 65; i++) {
        t->zob_ep_lo[i] = xorshift32(&rng);
        t->zob_ep_hi[i] = xorshift32(&rng);
    }
    t->zob_side_lo = xorshift32(&rng);
    t->zob_side_hi = xorshift32(&rng);

    t->pval[0] = 0;
    t->pval[1] = 100;
    t->pval[2] = 320;
    t->pval[3] = 330;
    t->pval[4] = 500;
    t->pval[5] = 900;
    t->pval[6] = 20000;

    for (int i = 0; i < 7 * 64; i++) t->pst[i] = 0;
    for (int sq = 0; sq < 64; sq++) {
        int r = sq >> 3;
        int f = sq & 7;
        int fd = (f < 4) ? (3 - f) : (f - 4);
        int rd = (r < 4) ? (3 - r) : (r - 4);
        int center = (3 - fd) + (3 - rd);

        int p_adv = (r == 0 || r == 7) ? 0 : (r - 1) * 8;
        int p_ctr = (3 - fd) * 6;
        if (r == 1 && (f == 3 || f == 4)) p_ctr -= 12;
        if ((r == 3 || r == 4) && (f == 3 || f == 4)) p_ctr += 16;
        t->pst[1 * 64 + sq] = p_adv + p_ctr;

        t->pst[2 * 64 + sq] = center * 10 - (fd == 3 ? 18 : 0) - (rd == 3 ? 14 : 0);
        t->pst[3 * 64 + sq] = center * 6 - (fd == 3 ? 8 : 0) + ((r == 1 && (f == 1 || f == 6)) ? 10 : 0);
        t->pst[4 * 64 + sq] = (r == 6 ? 24 : 0) + (3 - fd) * 3 + (r == 0 && (f == 3 || f == 4) ? 6 : 0);
        t->pst[5 * 64 + sq] = center * 3 - (fd == 3 ? 6 : 0);

        int k_rank = (r == 0) ? 16 : ((r == 1) ? 4 : -r * 10);
        int k_file = (f == 1 || f == 2 || f == 6) ? 14 : ((f == 3 || f == 4) ? -12 : 4);
        t->pst[6 * 64 + sq] = k_rank + k_file;
    }

    for (int sq = 0; sq < 64; sq++) t->castle_mask[sq] = 15;
    t->castle_mask[0] = 13;
    t->castle_mask[4] = 12;
    t->castle_mask[7] = 14;
    t->castle_mask[56] = 7;
    t->castle_mask[60] = 3;
    t->castle_mask[63] = 11;

    for (int d = 0; d < 64; d++) {
        for (int m = 0; m < 64; m++) {
            int red = 0;
            if (d >= 3 && m >= 3) {
                red = 1 + (d * m) / 28;
                if (red > d - 2) red = d - 2;
                if (red < 1) red = 1;
            }
            t->lmr_red[d * 64 + m] = red;
        }
    }
}

static int32_t is_attacked(const int32_t *bd, int32_t sq, int32_t by_side) {
    int r = sq >> 3;
    int f = sq & 7;
    int ep = make_piece(by_side, 1);
    int en = make_piece(by_side, 2);
    int eb = make_piece(by_side, 3);
    int er = make_piece(by_side, 4);
    int eq = make_piece(by_side, 5);
    int ek = make_piece(by_side, 6);

    int pr = (by_side == 0) ? (r - 1) : (r + 1);
    if (pr >= 0 && pr < 8) {
        if (f > 0 && bd[pr * 8 + f - 1] == ep) return 1;
        if (f < 7 && bd[pr * 8 + f + 1] == ep) return 1;
    }

    static const int8_t kn_dr[8] = {-2, -2, -1, -1, 1, 1, 2, 2};
    static const int8_t kn_df[8] = {-1, 1, -2, 2, -2, 2, -1, 1};
    for (int i = 0; i < 8; i++) {
        int nr = r + kn_dr[i];
        int nf = f + kn_df[i];
        if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
            if (bd[nr * 8 + nf] == en) return 1;
        }
    }

    for (int dr = -1; dr <= 1; dr++) {
        for (int df = -1; df <= 1; df++) {
            if (dr == 0 && df == 0) continue;
            int nr = r + dr;
            int nf = f + df;
            if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
                if (bd[nr * 8 + nf] == ek) return 1;
            }
        }
    }

    static const int8_t o_dr[4] = {-1, 1, 0, 0};
    static const int8_t o_df[4] = {0, 0, -1, 1};
    for (int d = 0; d < 4; d++) {
        int nr = r + o_dr[d];
        int nf = f + o_df[d];
        while (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
            int p = bd[nr * 8 + nf];
            if (p != 0) {
                if (p == er || p == eq) return 1;
                break;
            }
            nr += o_dr[d];
            nf += o_df[d];
        }
    }

    static const int8_t g_dr[4] = {-1, -1, 1, 1};
    static const int8_t g_df[4] = {-1, 1, -1, 1};
    for (int d = 0; d < 4; d++) {
        int nr = r + g_dr[d];
        int nf = f + g_df[d];
        while (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
            int p = bd[nr * 8 + nf];
            if (p != 0) {
                if (p == eb || p == eq) return 1;
                break;
            }
            nr += g_dr[d];
            nf += g_df[d];
        }
    }
    return 0;
}

static int32_t find_lva(const int32_t *bd, int32_t sq, int32_t side) {
    int r = sq >> 3;
    int f = sq & 7;
    int mp = make_piece(side, 1);
    int mn = make_piece(side, 2);
    int mb = make_piece(side, 3);
    int mr = make_piece(side, 4);
    int mq = make_piece(side, 5);
    int mk = make_piece(side, 6);

    int pr = (side == 0) ? (r - 1) : (r + 1);
    if (pr >= 0 && pr < 8) {
        if (f > 0 && bd[pr * 8 + f - 1] == mp) return pr * 8 + f - 1;
        if (f < 7 && bd[pr * 8 + f + 1] == mp) return pr * 8 + f + 1;
    }

    static const int8_t kn_dr[8] = {-2, -2, -1, -1, 1, 1, 2, 2};
    static const int8_t kn_df[8] = {-1, 1, -2, 2, -2, 2, -1, 1};
    for (int i = 0; i < 8; i++) {
        int nr = r + kn_dr[i];
        int nf = f + kn_df[i];
        if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
            if (bd[nr * 8 + nf] == mn) return nr * 8 + nf;
        }
    }

    int q_sq = -1;
    static const int8_t g_dr[4] = {-1, -1, 1, 1};
    static const int8_t g_df[4] = {-1, 1, -1, 1};
    for (int d = 0; d < 4; d++) {
        int nr = r + g_dr[d];
        int nf = f + g_df[d];
        while (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
            int p = bd[nr * 8 + nf];
            if (p != 0) {
                if (p == mb) return nr * 8 + nf;
                if (p == mq && q_sq < 0) q_sq = nr * 8 + nf;
                break;
            }
            nr += g_dr[d];
            nf += g_df[d];
        }
    }

    static const int8_t o_dr[4] = {-1, 1, 0, 0};
    static const int8_t o_df[4] = {0, 0, -1, 1};
    for (int d = 0; d < 4; d++) {
        int nr = r + o_dr[d];
        int nf = f + o_df[d];
        while (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
            int p = bd[nr * 8 + nf];
            if (p != 0) {
                if (p == mr) return nr * 8 + nf;
                if (p == mq && q_sq < 0) q_sq = nr * 8 + nf;
                break;
            }
            nr += o_dr[d];
            nf += o_df[d];
        }
    }

    if (q_sq >= 0) return q_sq;

    for (int dr = -1; dr <= 1; dr++) {
        for (int df = -1; df <= 1; df++) {
            if (dr == 0 && df == 0) continue;
            int nr = r + dr;
            int nf = f + df;
            if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
                if (bd[nr * 8 + nf] == mk) return nr * 8 + nf;
            }
        }
    }
    return -1;
}

static int32_t see_eval(const Tables *t, Search *s, int32_t mv) {
    s->stats[STAT_SEE_CALLS]++;
    int fr = mv_from(mv);
    int to = mv_to(mv);
    int fl = mv_flag(mv);
    int pr = mv_promo(mv);

    int att = s->bd[fr];
    int vic = (fl == FLAG_EP) ? make_piece(1 - s->side, 1) : s->bd[to];
    int att_pt = piece_type(att);
    int vic_pt = piece_type(vic);
    int cur_pt = (pr != 0) ? pr : att_pt;

    for (int i = 0; i < 64; i++) s->see_bd[i] = s->bd[i];

    int d = 0;
    s->see_gain[0] = t->pval[vic_pt] + ((pr != 0) ? (t->pval[pr] - t->pval[1]) : 0);
    s->see_bd[fr] = 0;
    if (fl == FLAG_EP) {
        int ep_cap = (s->side == 0) ? (to - 8) : (to + 8);
        s->see_bd[ep_cap] = 0;
    }
    s->see_bd[to] = make_piece(s->side, cur_pt);

    int stm = 1 - s->side;
    int on_sq_val = t->pval[cur_pt];
    while (d < 31) {
        int lva = find_lva(s->see_bd, to, stm);
        if (lva < 0) break;
        int lp = s->see_bd[lva];
        int lpt = piece_type(lp);
        d++;
        s->see_gain[d] = on_sq_val - s->see_gain[d - 1];
        s->see_bd[lva] = 0;
        s->see_bd[to] = lp;
        on_sq_val = t->pval[lpt];
        stm = 1 - stm;
        if (lpt == 6) break;
    }

    while (d > 0) {
        int neg_cur = -s->see_gain[d];
        if (neg_cur < s->see_gain[d - 1]) {
            s->see_gain[d - 1] = neg_cur;
        }
        d--;
    }
    return s->see_gain[0];
}

static int32_t eval_pos(const Tables *t, const Search *s) {
    int score = 0;
    int wb = 0;
    int bb = 0;
    for (int sq = 0; sq < 64; sq++) {
        int p = s->bd[sq];
        if (p == 0) continue;
        int pt = piece_type(p);
        if (p <= 6) {
            score += t->pval[pt] + t->pst[pt * 64 + sq];
            if (pt == 3) wb++;
        } else {
            int msq = ((7 - (sq >> 3)) << 3) | (sq & 7);
            score -= t->pval[pt] + t->pst[pt * 64 + msq];
            if (pt == 3) bb++;
        }
    }
    if (wb >= 2) score += 28;
    if (bb >= 2) score -= 28;
    return (s->side == 0) ? score : -score;
}

static int32_t has_non_pawn(const Search *s, int32_t side) {
    int lo = side * 6 + 2;
    int hi = side * 6 + 5;
    for (int sq = 0; sq < 64; sq++) {
        int p = s->bd[sq];
        if (p >= lo && p <= hi) return 1;
    }
    return 0;
}

static int32_t gen_moves(const Search *s, int32_t *out, int32_t caps_only) {
    int n = 0;
    int side = s->side;
    int opp = 1 - side;
    const int32_t *bd = s->bd;

    static const int8_t kn_dr[8] = {-2, -2, -1, -1, 1, 1, 2, 2};
    static const int8_t kn_df[8] = {-1, 1, -2, 2, -2, 2, -1, 1};
    static const int8_t b_dr[4] = {-1, -1, 1, 1};
    static const int8_t b_df[4] = {-1, 1, -1, 1};
    static const int8_t r_dr[4] = {-1, 1, 0, 0};
    static const int8_t r_df[4] = {0, 0, -1, 1};

    for (int sq = 0; sq < 64; sq++) {
        int p = bd[sq];
        if (p == 0 || piece_color(p) != side) continue;
        int pt = piece_type(p);
        int r = sq >> 3;
        int f = sq & 7;

        if (pt == 1) {
            int dir = (side == 0) ? 1 : -1;
            int start_r = (side == 0) ? 1 : 6;
            int promo_r = (side == 0) ? 7 : 0;
            int nr = r + dir;
            if (nr >= 0 && nr < 8) {
                for (int df = -1; df <= 1; df += 2) {
                    int nf = f + df;
                    if (nf < 0 || nf >= 8) continue;
                    int to = nr * 8 + nf;
                    int tp = bd[to];
                    if (tp != 0 && piece_color(tp) == opp) {
                        if (nr == promo_r) {
                            out[n++] = pack_mv(sq, to, 5, FLAG_CAP);
                            out[n++] = pack_mv(sq, to, 4, FLAG_CAP);
                            out[n++] = pack_mv(sq, to, 3, FLAG_CAP);
                            out[n++] = pack_mv(sq, to, 2, FLAG_CAP);
                        } else {
                            out[n++] = pack_mv(sq, to, 0, FLAG_CAP);
                        }
                    } else if (to == s->ep) {
                        out[n++] = pack_mv(sq, to, 0, FLAG_EP);
                    }
                }
                int to = nr * 8 + f;
                if (bd[to] == 0) {
                    if (nr == promo_r) {
                        out[n++] = pack_mv(sq, to, 5, FLAG_QUIET);
                        if (!caps_only) {
                            out[n++] = pack_mv(sq, to, 4, FLAG_QUIET);
                            out[n++] = pack_mv(sq, to, 3, FLAG_QUIET);
                            out[n++] = pack_mv(sq, to, 2, FLAG_QUIET);
                        }
                    } else if (!caps_only) {
                        out[n++] = pack_mv(sq, to, 0, FLAG_QUIET);
                        if (r == start_r) {
                            int to2 = (r + dir * 2) * 8 + f;
                            if (bd[to2] == 0) {
                                out[n++] = pack_mv(sq, to2, 0, FLAG_DPUSH);
                            }
                        }
                    }
                }
            }
        } else if (pt == 2) {
            for (int i = 0; i < 8; i++) {
                int nr = r + kn_dr[i];
                int nf = f + kn_df[i];
                if (nr < 0 || nr >= 8 || nf < 0 || nf >= 8) continue;
                int to = nr * 8 + nf;
                int tp = bd[to];
                if (tp == 0) {
                    if (!caps_only) out[n++] = pack_mv(sq, to, 0, FLAG_QUIET);
                } else if (piece_color(tp) == opp) {
                    out[n++] = pack_mv(sq, to, 0, FLAG_CAP);
                }
            }
        } else if (pt == 3 || pt == 4 || pt == 5) {
            if (pt == 3 || pt == 5) {
                for (int d = 0; d < 4; d++) {
                    int nr = r + b_dr[d];
                    int nf = f + b_df[d];
                    while (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
                        int to = nr * 8 + nf;
                        int tp = bd[to];
                        if (tp == 0) {
                            if (!caps_only) out[n++] = pack_mv(sq, to, 0, FLAG_QUIET);
                        } else {
                            if (piece_color(tp) == opp) out[n++] = pack_mv(sq, to, 0, FLAG_CAP);
                            break;
                        }
                        nr += b_dr[d];
                        nf += b_df[d];
                    }
                }
            }
            if (pt == 4 || pt == 5) {
                for (int d = 0; d < 4; d++) {
                    int nr = r + r_dr[d];
                    int nf = f + r_df[d];
                    while (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
                        int to = nr * 8 + nf;
                        int tp = bd[to];
                        if (tp == 0) {
                            if (!caps_only) out[n++] = pack_mv(sq, to, 0, FLAG_QUIET);
                        } else {
                            if (piece_color(tp) == opp) out[n++] = pack_mv(sq, to, 0, FLAG_CAP);
                            break;
                        }
                        nr += r_dr[d];
                        nf += r_df[d];
                    }
                }
            }
        } else if (pt == 6) {
            for (int dr = -1; dr <= 1; dr++) {
                for (int df = -1; df <= 1; df++) {
                    if (dr == 0 && df == 0) continue;
                    int nr = r + dr;
                    int nf = f + df;
                    if (nr < 0 || nr >= 8 || nf < 0 || nf >= 8) continue;
                    int to = nr * 8 + nf;
                    int tp = bd[to];
                    if (tp == 0) {
                        if (!caps_only) out[n++] = pack_mv(sq, to, 0, FLAG_QUIET);
                    } else if (piece_color(tp) == opp) {
                        out[n++] = pack_mv(sq, to, 0, FLAG_CAP);
                    }
                }
            }
            if (!caps_only) {
                if (side == 0 && sq == 4) {
                    if ((s->castle & 1) && bd[5] == 0 && bd[6] == 0 && bd[7] == 4
                        && !is_attacked(bd, 4, 1) && !is_attacked(bd, 5, 1) && !is_attacked(bd, 6, 1)) {
                        out[n++] = pack_mv(4, 6, 0, FLAG_KCASTLE);
                    }
                    if ((s->castle & 2) && bd[3] == 0 && bd[2] == 0 && bd[1] == 0 && bd[0] == 4
                        && !is_attacked(bd, 4, 1) && !is_attacked(bd, 3, 1) && !is_attacked(bd, 2, 1)) {
                        out[n++] = pack_mv(4, 2, 0, FLAG_QCASTLE);
                    }
                } else if (side == 1 && sq == 60) {
                    if ((s->castle & 4) && bd[61] == 0 && bd[62] == 0 && bd[63] == 10
                        && !is_attacked(bd, 60, 0) && !is_attacked(bd, 61, 0) && !is_attacked(bd, 62, 0)) {
                        out[n++] = pack_mv(60, 62, 0, FLAG_KCASTLE);
                    }
                    if ((s->castle & 8) && bd[59] == 0 && bd[58] == 0 && bd[57] == 0 && bd[56] == 10
                        && !is_attacked(bd, 60, 0) && !is_attacked(bd, 59, 0) && !is_attacked(bd, 58, 0)) {
                        out[n++] = pack_mv(60, 58, 0, FLAG_QCASTLE);
                    }
                }
            }
        }
    }
    return n;
}

typedef struct {
    int32_t cap;
    int32_t castle;
    int32_t ep;
    int32_t k0;
    int32_t k1;
    uint32_t z_lo;
    uint32_t z_hi;
} Undo;

static Undo make_move(const Tables *t, Search *s, int32_t mv) {
    Undo u;
    u.castle = s->castle;
    u.ep = s->ep;
    u.k0 = s->king_sq[0];
    u.k1 = s->king_sq[1];
    u.z_lo = s->z_lo;
    u.z_hi = s->z_hi;

    int fr = mv_from(mv);
    int to = mv_to(mv);
    int pr = mv_promo(mv);
    int fl = mv_flag(mv);
    int pc = s->bd[fr];
    int cap = s->bd[to];
    u.cap = cap;

    uint32_t zlo = s->z_lo;
    uint32_t zhi = s->z_hi;

    zlo ^= t->zob_castle_lo[s->castle];
    zhi ^= t->zob_castle_hi[s->castle];
    zlo ^= t->zob_ep_lo[s->ep + 1];
    zhi ^= t->zob_ep_hi[s->ep + 1];

    zlo ^= t->zob_piece_lo[pc * 64 + fr];
    zhi ^= t->zob_piece_hi[pc * 64 + fr];
    s->bd[fr] = 0;

    if (fl == FLAG_EP) {
        int csq = (s->side == 0) ? (to - 8) : (to + 8);
        int ep_p = s->bd[csq];
        u.cap = ep_p;
        zlo ^= t->zob_piece_lo[ep_p * 64 + csq];
        zhi ^= t->zob_piece_hi[ep_p * 64 + csq];
        s->bd[csq] = 0;
    } else if (cap != 0) {
        zlo ^= t->zob_piece_lo[cap * 64 + to];
        zhi ^= t->zob_piece_hi[cap * 64 + to];
    }

    int placed = (pr != 0) ? make_piece(s->side, pr) : pc;
    s->bd[to] = placed;
    zlo ^= t->zob_piece_lo[placed * 64 + to];
    zhi ^= t->zob_piece_hi[placed * 64 + to];

    if (piece_type(pc) == 6) {
        s->king_sq[s->side] = to;
    }

    if (fl == FLAG_KCASTLE) {
        int rfr = (s->side == 0) ? 7 : 63;
        int rto = (s->side == 0) ? 5 : 61;
        int rp = s->bd[rfr];
        zlo ^= t->zob_piece_lo[rp * 64 + rfr];
        zhi ^= t->zob_piece_hi[rp * 64 + rfr];
        s->bd[rfr] = 0;
        s->bd[rto] = rp;
        zlo ^= t->zob_piece_lo[rp * 64 + rto];
        zhi ^= t->zob_piece_hi[rp * 64 + rto];
    } else if (fl == FLAG_QCASTLE) {
        int rfr = (s->side == 0) ? 0 : 56;
        int rto = (s->side == 0) ? 3 : 59;
        int rp = s->bd[rfr];
        zlo ^= t->zob_piece_lo[rp * 64 + rfr];
        zhi ^= t->zob_piece_hi[rp * 64 + rfr];
        s->bd[rfr] = 0;
        s->bd[rto] = rp;
        zlo ^= t->zob_piece_lo[rp * 64 + rto];
        zhi ^= t->zob_piece_hi[rp * 64 + rto];
    }

    s->castle &= t->castle_mask[fr] & t->castle_mask[to];
    s->ep = (fl == FLAG_DPUSH) ? ((s->side == 0) ? (fr + 8) : (fr - 8)) : -1;
    s->side = 1 - s->side;

    zlo ^= t->zob_castle_lo[s->castle];
    zhi ^= t->zob_castle_hi[s->castle];
    zlo ^= t->zob_ep_lo[s->ep + 1];
    zhi ^= t->zob_ep_hi[s->ep + 1];
    zlo ^= t->zob_side_lo;
    zhi ^= t->zob_side_hi;
    s->z_lo = zlo;
    s->z_hi = zhi;
    return u;
}

static void unmake_move(Search *s, int32_t mv, Undo u) {
    s->side = 1 - s->side;
    int fr = mv_from(mv);
    int to = mv_to(mv);
    int pr = mv_promo(mv);
    int fl = mv_flag(mv);

    int moved = (pr != 0) ? make_piece(s->side, 1) : s->bd[to];
    s->bd[fr] = moved;

    if (fl == FLAG_EP) {
        s->bd[to] = 0;
        int csq = (s->side == 0) ? (to - 8) : (to + 8);
        s->bd[csq] = u.cap;
    } else {
        s->bd[to] = u.cap;
    }

    if (fl == FLAG_KCASTLE) {
        int rfr = (s->side == 0) ? 7 : 63;
        int rto = (s->side == 0) ? 5 : 61;
        s->bd[rfr] = s->bd[rto];
        s->bd[rto] = 0;
    } else if (fl == FLAG_QCASTLE) {
        int rfr = (s->side == 0) ? 0 : 56;
        int rto = (s->side == 0) ? 3 : 59;
        s->bd[rfr] = s->bd[rto];
        s->bd[rto] = 0;
    }

    s->castle = u.castle;
    s->ep = u.ep;
    s->king_sq[0] = u.k0;
    s->king_sq[1] = u.k1;
    s->z_lo = u.z_lo;
    s->z_hi = u.z_hi;
}

static void pick_best(int32_t *mvs, int32_t *scs, int32_t start, int32_t n) {
    int best = start;
    int bsc = scs[start];
    for (int i = start + 1; i < n; i++) {
        if (scs[i] > bsc) {
            bsc = scs[i];
            best = i;
        }
    }
    if (best != start) {
        int tm = mvs[start];
        mvs[start] = mvs[best];
        mvs[best] = tm;
        int ts = scs[start];
        scs[start] = scs[best];
        scs[best] = ts;
    }
}

static int32_t qsearch(const Tables *t, Search *s, int32_t alpha, int32_t beta, int32_t ply) {
    s->stats[STAT_QNODES]++;
    int stand = eval_pos(t, s);
    if (stand >= beta) return beta;
    if (stand > alpha) alpha = stand;
    if (ply >= MAX_PLY - 1) return stand;

    int32_t *mvs = &s->mv_buf[ply * MAX_MOVES];
    int32_t *scs = &s->sc_buf[ply * MAX_MOVES];
    int n = gen_moves(s, mvs, 1);

    for (int i = 0; i < n; i++) {
        int mv = mvs[i];
        int fl = mv_flag(mv);
        int pr = mv_promo(mv);
        int vp = (fl == FLAG_EP) ? 1 : piece_type(s->bd[mv_to(mv)]);
        int ap = piece_type(s->bd[mv_from(mv)]);
        scs[i] = t->pval[vp] * 16 - ap + ((pr != 0) ? t->pval[pr] * 8 : 0);
    }

    for (int i = 0; i < n; i++) {
        pick_best(mvs, scs, i, n);
        int mv = mvs[i];
        int fl = mv_flag(mv);
        int pr = mv_promo(mv);

        int vic_val = (fl == FLAG_EP) ? 100 : t->pval[piece_type(s->bd[mv_to(mv)])];
        int promo_val = (pr != 0) ? (t->pval[pr] - 100) : 0;
        if (stand + vic_val + promo_val + 200 < alpha) {
            s->stats[STAT_SEE_PRUNES]++;
            continue;
        }

        if (see_eval(t, s, mv) < 0) {
            s->stats[STAT_SEE_PRUNES]++;
            continue;
        }

        Undo u = make_move(t, s, mv);
        int mover = 1 - s->side;
        if (is_attacked(s->bd, s->king_sq[mover], s->side)) {
            unmake_move(s, mv, u);
            continue;
        }
        int sc = -qsearch(t, s, -beta, -alpha, ply + 1);
        unmake_move(s, mv, u);

        if (sc >= beta) {
            s->stats[STAT_BETA_CUTS]++;
            return beta;
        }
        if (sc > alpha) alpha = sc;
    }
    return alpha;
}

static int32_t negamax(
    const Tables *t,
    Search *s,
    int32_t depth,
    int32_t alpha,
    int32_t beta,
    int32_t ply,
    int32_t allow_null
) {
    if (depth <= 0 || ply >= MAX_PLY - 1) {
        return qsearch(t, s, alpha, beta, ply);
    }
    s->stats[STAT_NODES]++;

    int pv_node = (beta - alpha > 1);
    int orig_alpha = alpha;

    int tt_idx = (int)(s->z_lo & (uint32_t)TT_MASK);
    int tt_mv = 0;
    if (s->tt_lo[tt_idx] == s->z_lo && s->tt_hi[tt_idx] == s->z_hi && s->tt_meta[tt_idx] != 0) {
        s->stats[STAT_TT_HITS]++;
        int meta = s->tt_meta[tt_idx];
        int td = (meta >> 20) & 127;
        int tf = (meta >> 18) & 3;
        int ts = (meta & 65535) - 32768;
        if (ts > MATE_SCORE - 128) ts -= ply;
        else if (ts < -MATE_SCORE + 128) ts += ply;
        tt_mv = s->tt_mv[tt_idx];
        if (!pv_node && td >= depth) {
            if (tf == TT_EXACT) { s->stats[STAT_TT_CUTS]++; return ts; }
            if (tf == TT_LOWER && ts >= beta) { s->stats[STAT_TT_CUTS]++; return ts; }
            if (tf == TT_UPPER && ts <= alpha) { s->stats[STAT_TT_CUTS]++; return ts; }
        }
    }

    int in_check = is_attacked(s->bd, s->king_sq[s->side], 1 - s->side);

    if (!pv_node && !in_check && allow_null && depth >= 3 && has_non_pawn(s, s->side)) {
        s->stats[STAT_NULL_TRIES]++;
        int saved_ep = s->ep;
        uint32_t saved_zlo = s->z_lo;
        uint32_t saved_zhi = s->z_hi;

        s->z_lo ^= t->zob_ep_lo[s->ep + 1] ^ t->zob_ep_lo[0] ^ t->zob_side_lo;
        s->z_hi ^= t->zob_ep_hi[s->ep + 1] ^ t->zob_ep_hi[0] ^ t->zob_side_hi;
        s->ep = -1;
        s->side = 1 - s->side;

        int r = (depth >= 6) ? 3 : 2;
        int nsc = -negamax(t, s, depth - 1 - r, -beta, -beta + 1, ply + 1, 0);

        s->side = 1 - s->side;
        s->ep = saved_ep;
        s->z_lo = saved_zlo;
        s->z_hi = saved_zhi;

        if (nsc >= beta) {
            s->stats[STAT_NULL_CUTS]++;
            return beta;
        }
    }

    int32_t *mvs = &s->mv_buf[ply * MAX_MOVES];
    int32_t *scs = &s->sc_buf[ply * MAX_MOVES];
    int n = gen_moves(s, mvs, 0);

    int k0 = s->killers[ply * 2];
    int k1 = s->killers[ply * 2 + 1];
    int hbase = s->side * 4096;

    for (int i = 0; i < n; i++) {
        int mv = mvs[i];
        int fl = mv_flag(mv);
        int pr = mv_promo(mv);
        if (mv == tt_mv && tt_mv != 0) {
            scs[i] = 2000000;
        } else if (fl == FLAG_CAP || fl == FLAG_EP || pr != 0) {
            int sv = see_eval(t, s, mv);
            if (sv >= 0) {
                scs[i] = 1000000 + sv * 16 + ((pr != 0) ? t->pval[pr] : 0);
            } else {
                scs[i] = -100000 + sv;
            }
        } else if (mv == k0) {
            scs[i] = 900000;
        } else if (mv == k1) {
            scs[i] = 800000;
        } else {
            scs[i] = s->hist[hbase + mv_from(mv) * 64 + mv_to(mv)];
        }
    }

    int legal = 0;
    int best_sc = -INF_SCORE;
    int best_m = 0;
    int quiet_tried[64];
    int n_quiet = 0;

    for (int i = 0; i < n; i++) {
        pick_best(mvs, scs, i, n);
        int mv = mvs[i];
        int fl = mv_flag(mv);
        int pr = mv_promo(mv);
        int is_quiet = (fl != FLAG_CAP && fl != FLAG_EP && pr == 0);

        Undo u = make_move(t, s, mv);
        int mover = 1 - s->side;
        if (is_attacked(s->bd, s->king_sq[mover], s->side)) {
            unmake_move(s, mv, u);
            continue;
        }
        int gives_check = is_attacked(s->bd, s->king_sq[s->side], mover);

        int sc;
        if (legal == 0) {
            sc = -negamax(t, s, depth - 1, -beta, -alpha, ply + 1, 1);
        } else {
            int do_lmr = (depth >= 3 && legal >= 3 && is_quiet && !in_check && !gives_check
                          && mv != k0 && mv != k1);
            if (do_lmr) {
                int di = (depth < 63) ? depth : 63;
                int mi = (legal < 63) ? legal : 63;
                int red = t->lmr_red[di * 64 + mi];
                int hv = s->hist[mover * 4096 + mv_from(mv) * 64 + mv_to(mv)];
                if (hv > 2048 && red > 1) red--;
                else if (hv < -1024 && red < depth - 2) red++;
                if (red >= depth - 1) red = depth - 2;
                if (red < 1) red = 1;

                s->stats[STAT_LMR_REDS]++;
                sc = -negamax(t, s, depth - 1 - red, -alpha - 1, -alpha, ply + 1, 1);
                if (sc > alpha) {
                    s->stats[STAT_LMR_RESRC]++;
                    sc = -negamax(t, s, depth - 1, -alpha - 1, -alpha, ply + 1, 1);
                    if (sc > alpha && sc < beta) {
                        sc = -negamax(t, s, depth - 1, -beta, -alpha, ply + 1, 1);
                    }
                }
            } else {
                sc = -negamax(t, s, depth - 1, -alpha - 1, -alpha, ply + 1, 1);
                if (sc > alpha && sc < beta) {
                    sc = -negamax(t, s, depth - 1, -beta, -alpha, ply + 1, 1);
                }
            }
        }
        unmake_move(s, mv, u);
        legal++;

        if (sc > best_sc) {
            best_sc = sc;
            best_m = mv;
        }
        if (sc > alpha) {
            alpha = sc;
            if (alpha >= beta) {
                s->stats[STAT_BETA_CUTS]++;
                if (is_quiet) {
                    if (mv != s->killers[ply * 2]) {
                        s->killers[ply * 2 + 1] = s->killers[ply * 2];
                        s->killers[ply * 2] = mv;
                    }
                    int bonus = depth * depth;
                    int idx = hbase + mv_from(mv) * 64 + mv_to(mv);
                    int nh = s->hist[idx] + bonus;
                    if (nh > 16384) nh = 16384;
                    s->hist[idx] = nh;

                    int malus = bonus / 2;
                    for (int q = 0; q < n_quiet; q++) {
                        int qm = quiet_tried[q];
                        int qi = hbase + mv_from(qm) * 64 + mv_to(qm);
                        int qh = s->hist[qi] - malus;
                        if (qh < -16384) qh = -16384;
                        s->hist[qi] = qh;
                    }
                }
                break;
            }
        }
        if (is_quiet && n_quiet < 64) {
            quiet_tried[n_quiet++] = mv;
        }
    }

    if (legal == 0) {
        return in_check ? (-MATE_SCORE + ply) : 0;
    }

    int flag = TT_EXACT;
    if (best_sc <= orig_alpha) flag = TT_UPPER;
    else if (best_sc >= beta) flag = TT_LOWER;

    int store_sc = best_sc;
    if (store_sc > MATE_SCORE - 128) store_sc += ply;
    else if (store_sc < -MATE_SCORE + 128) store_sc -= ply;

    s->tt_lo[tt_idx] = s->z_lo;
    s->tt_hi[tt_idx] = s->z_hi;
    s->tt_meta[tt_idx] = ((depth & 127) << 20) | (flag << 18) | ((store_sc + 32768) & 65535);
    s->tt_mv[tt_idx] = best_m;
    if (ply == 0) s->best_mv = best_m;

    return best_sc;
}

static void load_fen(const Tables *t, Search *s, const char *fen, int32_t castle, int32_t side) {
    memset(s->bd, 0, sizeof(s->bd));
    s->side = side;
    s->castle = castle;
    s->ep = -1;
    s->king_sq[0] = 4;
    s->king_sq[1] = 60;
    int r = 7;
    int f = 0;
    for (int i = 0; fen[i] != '\0'; i++) {
        char c = fen[i];
        if (c == '/') {
            r--;
            f = 0;
        } else if (c >= '1' && c <= '8') {
            f += (c - '0');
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
            if (p != 0 && r >= 0 && r < 8 && f >= 0 && f < 8) {
                int sq = r * 8 + f;
                s->bd[sq] = p;
                if (p == 6) s->king_sq[0] = sq;
                if (p == 12) s->king_sq[1] = sq;
                f++;
            }
        }
    }

    uint32_t zlo = 0;
    uint32_t zhi = 0;
    for (int sq = 0; sq < 64; sq++) {
        int p = s->bd[sq];
        if (p != 0) {
            zlo ^= t->zob_piece_lo[p * 64 + sq];
            zhi ^= t->zob_piece_hi[p * 64 + sq];
        }
    }
    zlo ^= t->zob_castle_lo[s->castle];
    zhi ^= t->zob_castle_hi[s->castle];
    zlo ^= t->zob_ep_lo[0];
    zhi ^= t->zob_ep_hi[0];
    if (s->side == 1) {
        zlo ^= t->zob_side_lo;
        zhi ^= t->zob_side_hi;
    }
    s->z_lo = zlo;
    s->z_hi = zhi;
}

static void fmt_mv(int32_t mv, char *buf) {
    if (mv == 0) {
        strcpy(buf, "0000");
        return;
    }
    int fr = mv_from(mv);
    int to = mv_to(mv);
    int pr = mv_promo(mv);
    buf[0] = (char)('a' + (fr & 7));
    buf[1] = (char)('1' + (fr >> 3));
    buf[2] = (char)('a' + (to & 7));
    buf[3] = (char)('1' + (to >> 3));
    if (pr != 0) {
        static const char pc[] = "  nbrq";
        buf[4] = pc[pr];
        buf[5] = '\0';
    } else {
        buf[4] = '\0';
    }
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        long v = strtol(argv[1], NULL, 10);
        if (v > 0 && v <= 1000000) scale = (int)v;
    }

    Tables *t = (Tables *)calloc(1, sizeof(Tables));
    Search *s = (Search *)calloc(1, sizeof(Search));
    init_tables(t);

    static const char *fens[6] = {
        "r3k2r/p1ppqpb1/bn2pnp1/3PN3/1p2P3/2N2Q1p/PPPBBPPP/R3K2R",
        "r1bq1rk1/ppp2ppp/2np1n2/2b1p3/2B1P3/2NP1N2/PPP2PPP/R1BQ1RK1",
        "r2q1rk1/pp2ppbp/2np1np1/8/3NP3/2N1BP2/PPPQ2PP/R3KB1R",
        "r1b2rk1/2q1bppp/p2p1n2/np2p3/3PP3/2N1BN1P/PPB2PP1/R2Q1RK1",
        "8/2p5/3p4/KP5r/1R3p1k/8/4P1P1/8",
        "r3k2r/Pppp1ppp/1b3nbN/nP6/BBP1P3/q4N2/Pp1P2PP/R2Q1RK1"
    };
    static const int32_t castles[6] = {15, 0, 3, 0, 0, 12};
    static const int32_t depths[6] = {5, 6, 5, 5, 7, 5};

    Fnv64 dig = fnv_init();
    int64_t tots[STAT_COUNT];
    memset(tots, 0, sizeof(tots));
    int32_t last_sc[6] = {0, 0, 0, 0, 0, 0};
    int32_t last_mv[6] = {0, 0, 0, 0, 0, 0};

    for (int rep = 0; rep < scale; rep++) {
        for (int p = 0; p < 6; p++) {
            memset(s->tt_lo, 0, sizeof(s->tt_lo));
            memset(s->tt_hi, 0, sizeof(s->tt_hi));
            memset(s->tt_meta, 0, sizeof(s->tt_meta));
            memset(s->tt_mv, 0, sizeof(s->tt_mv));
            memset(s->killers, 0, sizeof(s->killers));
            memset(s->hist, 0, sizeof(s->hist));
            memset(s->stats, 0, sizeof(s->stats));
            s->best_mv = 0;

            load_fen(t, s, fens[p], castles[p], 0);
            int sc = 0;
            for (int d = 1; d <= depths[p]; d++) {
                sc = negamax(t, s, d, -INF_SCORE, INF_SCORE, 0, 1);
                dig = fnv_step(dig, (int64_t)sc);
                dig = fnv_step(dig, (int64_t)s->best_mv);
            }
            for (int k = 0; k < STAT_COUNT; k++) {
                dig = fnv_step(dig, s->stats[k]);
                tots[k] += s->stats[k];
            }
            last_sc[p] = sc;
            last_mv[p] = s->best_mv;
        }
    }

    printf("chess_see_lmr_nullmove scale=%d positions=6\n", scale);
    for (int p = 0; p < 6; p++) {
        char mb[8];
        fmt_mv(last_mv[p], mb);
        printf("pos%d depth=%d best=%s score=%d\n", p, depths[p], mb, last_sc[p]);
    }
    printf("stats nodes=%lld qnodes=%lld tt_hits=%lld tt_cuts=%lld null_tries=%lld null_cuts=%lld"
           " lmr_reds=%lld lmr_resrc=%lld see_calls=%lld see_prunes=%lld beta_cuts=%lld\n",
           (long long)tots[0], (long long)tots[1], (long long)tots[2], (long long)tots[3],
           (long long)tots[4], (long long)tots[5], (long long)tots[6], (long long)tots[7],
           (long long)tots[8], (long long)tots[9], (long long)tots[10]);
    printf("checksum fnv64=%08x%08x\n", dig.hi, dig.lo);

    free(t);
    free(s);
    return 0;
}
