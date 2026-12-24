/* Chess Alpha-Beta Minimax + Quiescence + 16384-Entry Zobrist TT Benchmark (C99).
 *
 * - 0x88 mailbox full legal chess move generator (pawns, double-pushes, en passant,
 *   4-piece promotions, knights, bishops, rooks, queens, kings, castling, in-check legality)
 * - Material + Piece-Square Tables + piece mobility evaluation
 * - Iterative deepening Negamax Alpha-Beta with TT-move + MVV-LVA move ordering
 * - Capture quiescence search with stand-pat and alpha-beta cutoffs
 * - Fixed-size 16384-entry Zobrist hash transposition table (56-bit deterministic keys)
 * - Clean 1x -> 8x scaling across 8 tactical chess positions (CLI arg N, default 1)
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    EMPTY = 0,
    WP = 1, WN = 2, WB = 3, WR = 4, WQ = 5, WK = 6,
    BP = 7, BN = 8, BB = 9, BR = 10, BQ = 11, BK = 12,
    WHITE = 0, BLACK = 1,
    CASTLE_WK = 1, CASTLE_WQ = 2, CASTLE_BK = 4, CASTLE_BQ = 8,
    MV_QUIET = 0, MV_DBL = 1, MV_KCASTLE = 2, MV_QCASTLE = 3,
    MV_CAP = 4, MV_EP = 5,
    MV_PROMO_N = 8, MV_PROMO_B = 9, MV_PROMO_R = 10, MV_PROMO_Q = 11,
    MV_PCAP_N = 12, MV_PCAP_B = 13, MV_PCAP_R = 14, MV_PCAP_Q = 15,
    TT_SIZE = 16384, TT_MASK = 16383,
    TT_NONE = 0, TT_EXACT = 1, TT_LOWER = 2, TT_UPPER = 3,
    INF_SC = 30000, MATE_SC = 29000, MATE_BOUND = 28000,
    MAX_PLY = 32, PLY_STRIDE = 256, Q_MAX_PLY = 8,
    SEARCH_DEPTH = 5
};

static const int64_t MASK56 = INT64_C(72057594037927935);
static const int64_t MASK43 = INT64_C(8796093022207);
static const int64_t MASK39 = INT64_C(549755813887);

static inline int64_t rng56(int64_t s) {
    int64_t x1 = (s ^ ((s & MASK43) << 13)) & MASK56;
    int64_t x2 = x1 ^ (x1 >> 7);
    return (x2 ^ ((x2 & MASK39) << 17)) & MASK56;
}

static inline int pc_type(int pc) { return (pc <= 6) ? pc : (pc - 6); }
static inline int is_own(int pc, int side) { return (side == 0) ? (pc >= 1 && pc <= 6) : (pc >= 7); }
static inline int is_opp(int pc, int side) { return (side == 0) ? (pc >= 7) : (pc >= 1 && pc <= 6); }
static inline int sq_to_64(int sq) { return (sq + (sq & 7)) >> 1; }
static inline int sq64_to_88(int s64) { return s64 + (s64 & 56); }
static inline int pack_mv(int fr, int to, int fl) { return fr | (to << 7) | (fl << 14); }
static inline int mv_from(int m) { return m & 127; }
static inline int mv_to(int m) { return (m >> 7) & 127; }
static inline int mv_fl(int m) { return (m >> 14) & 15; }

static inline int64_t pack_tt(int mv, int sc, int dep, int fl) {
    return (int64_t)mv
        | (((int64_t)(sc + 32768)) << 18)
        | (((int64_t)dep) << 34)
        | (((int64_t)fl) << 42);
}

typedef struct {
    int64_t z_pc[13 * 64];
    int64_t z_cast[16];
    int64_t z_ep[9];
    int64_t z_side;
    int psqt[13 * 64];
    int k_dirs[8];
    int s_dirs[8];
    int c_mask[128];
} Tables;

typedef struct {
    int bd[128];
    int mv_buf[MAX_PLY * PLY_STRIDE];
    int sc_buf[MAX_PLY * PLY_STRIDE];
    int64_t tt_key[TT_SIZE];
    int64_t tt_val[TT_SIZE];
    int side;
    int castle;
    int ep;
    int wk;
    int bk;
    int64_t hash;
    int64_t nodes;
    int64_t qnodes;
    int64_t tt_hits;
} State;

static int pst_bonus(int pt, int r, int f) {
    int mr = (r < 4) ? r : (7 - r);
    int mf = (f < 4) ? f : (7 - f);
    int c = mr + mf;
    if (pt == 1) {
        if (r == 0 || r == 7) return 0;
        if (r == 1) return (f == 3 || f == 4) ? -15 : 5;
        int rb = (r == 2) ? 5 : (r == 3) ? 10 : (r == 4) ? 20 : (r == 5) ? 35 : 50;
        return rb + (mf - 1) * 5;
    }
    if (pt == 2) return -50 + c * 12 + ((mr >= 2 && mf >= 2) ? 10 : 0);
    if (pt == 3) return -20 + c * 5 + ((r == f || r + f == 7) ? 8 : 0) + ((r == 0) ? -8 : 0);
    if (pt == 4) {
        int rb = (r == 6) ? 20 : ((r == 0 && mf == 3) ? 8 : 0);
        return rb + mf * 3 - 4;
    }
    if (pt == 5) return -20 + c * 4 + ((r == 0) ? -5 : 0);
    if (r == 0) return (mf <= 1) ? 25 : -5;
    if (r == 1) return (mf <= 1) ? 10 : -10;
    return -30 - r * 4 + mf * 2;
}

static int mat_val(int pt) {
    if (pt == 1) return 100;
    if (pt == 2) return 320;
    if (pt == 3) return 330;
    if (pt == 4) return 500;
    if (pt == 5) return 900;
    return 0;
}

static void init_tables(Tables *tbl) {
    int64_t s = INT64_C(123456789012345);
    for (int i = 0; i < 13 * 64; i++) { s = rng56(s); tbl->z_pc[i] = s; }
    for (int i = 0; i < 16; i++) { s = rng56(s); tbl->z_cast[i] = s; }
    for (int i = 0; i < 9; i++) { s = rng56(s); tbl->z_ep[i] = s; }
    s = rng56(s);
    tbl->z_side = s;
    for (int pc = 0; pc < 13; pc++) {
        for (int s64 = 0; s64 < 64; s64++) {
            if (pc == 0) {
                tbl->psqt[s64] = 0;
            } else {
                int pt = pc_type(pc);
                int r = (pc <= 6) ? (s64 >> 3) : (7 - (s64 >> 3));
                int f = s64 & 7;
                int v = mat_val(pt) + pst_bonus(pt, r, f);
                tbl->psqt[pc * 64 + s64] = (pc <= 6) ? v : -v;
            }
        }
    }
    static const int kd[8] = {-33, -31, -18, -14, 14, 18, 31, 33};
    static const int sd[8] = {-17, -15, 15, 17, -16, -1, 1, 16};
    for (int i = 0; i < 8; i++) { tbl->k_dirs[i] = kd[i]; tbl->s_dirs[i] = sd[i]; }
    for (int sq = 0; sq < 128; sq++) {
        if (sq == 0) tbl->c_mask[sq] = 13;
        else if (sq == 4) tbl->c_mask[sq] = 12;
        else if (sq == 7) tbl->c_mask[sq] = 14;
        else if (sq == 112) tbl->c_mask[sq] = 7;
        else if (sq == 116) tbl->c_mask[sq] = 3;
        else if (sq == 119) tbl->c_mask[sq] = 11;
        else tbl->c_mask[sq] = 15;
    }
}

static int64_t compute_hash(const State *st, const Tables *tbl) {
    int64_t h = 0;
    for (int s64 = 0; s64 < 64; s64++) {
        int pc = st->bd[sq64_to_88(s64)];
        if (pc != EMPTY) h ^= tbl->z_pc[pc * 64 + s64];
    }
    h ^= tbl->z_cast[st->castle & 15];
    h ^= tbl->z_ep[(st->ep >= 0) ? ((st->ep & 7) + 1) : 0];
    if (st->side == BLACK) h ^= tbl->z_side;
    return h;
}

static int char_to_pc(int c) {
    if (c == 'P') return WP;
    if (c == 'N') return WN;
    if (c == 'B') return WB;
    if (c == 'R') return WR;
    if (c == 'Q') return WQ;
    if (c == 'K') return WK;
    if (c == 'p') return BP;
    if (c == 'n') return BN;
    if (c == 'b') return BB;
    if (c == 'r') return BR;
    if (c == 'q') return BQ;
    if (c == 'k') return BK;
    return EMPTY;
}

static void load_fen(State *st, const char *fen, const Tables *tbl) {
    for (int i = 0; i < 128; i++) st->bd[i] = EMPTY;
    st->wk = 4;
    st->bk = 116;
    int idx = 0, r = 7, f = 0;
    while (fen[idx] && fen[idx] != ' ') {
        int c = (unsigned char)fen[idx++];
        if (c == '/') { r--; f = 0; }
        else if (c >= '1' && c <= '8') { f += c - '0'; }
        else {
            int pc = char_to_pc(c);
            int sq = (r << 4) + f;
            st->bd[sq] = pc;
            if (pc == WK) st->wk = sq;
            if (pc == BK) st->bk = sq;
            f++;
        }
    }
    if (fen[idx] == ' ') idx++;
    st->side = (fen[idx] == 'b') ? BLACK : WHITE;
    while (fen[idx] && fen[idx] != ' ') idx++;
    if (fen[idx] == ' ') idx++;
    int castle = 0;
    while (fen[idx] && fen[idx] != ' ') {
        int c = (unsigned char)fen[idx++];
        if (c == 'K') castle |= CASTLE_WK;
        else if (c == 'Q') castle |= CASTLE_WQ;
        else if (c == 'k') castle |= CASTLE_BK;
        else if (c == 'q') castle |= CASTLE_BQ;
    }
    st->castle = castle;
    if (fen[idx] == ' ') idx++;
    if (fen[idx] >= 'a' && fen[idx] <= 'h' && fen[idx + 1] >= '1' && fen[idx + 1] <= '8') {
        st->ep = ((fen[idx + 1] - '1') << 4) + (fen[idx] - 'a');
    } else {
        st->ep = -1;
    }
    st->hash = compute_hash(st, tbl);
}

static int is_attacked(const int *bd, int sq, int by_side, const Tables *tbl) {
    int pw = (by_side == WHITE) ? WP : BP;
    int p1 = (by_side == WHITE) ? (sq - 17) : (sq + 15);
    int p2 = (by_side == WHITE) ? (sq - 15) : (sq + 17);
    if (((p1 & 136) == 0 && bd[p1] == pw) || ((p2 & 136) == 0 && bd[p2] == pw)) return 1;
    int kn = (by_side == WHITE) ? WN : BN;
    int kg = (by_side == WHITE) ? WK : BK;
    for (int i = 0; i < 8; i++) {
        int t = sq + tbl->k_dirs[i];
        if ((t & 136) == 0 && bd[t] == kn) return 1;
        int tk = sq + tbl->s_dirs[i];
        if ((tk & 136) == 0 && bd[tk] == kg) return 1;
    }
    int bi = (by_side == WHITE) ? WB : BB;
    int rk = (by_side == WHITE) ? WR : BR;
    int qn = (by_side == WHITE) ? WQ : BQ;
    for (int d = 0; d < 8; d++) {
        int dir = tbl->s_dirs[d];
        int p_hit = (d < 4) ? bi : rk;
        int t = sq + dir;
        while ((t & 136) == 0) {
            int pc = bd[t];
            if (pc != EMPTY) {
                if (pc == p_hit || pc == qn) return 1;
                break;
            }
            t += dir;
        }
    }
    return 0;
}

static void make_move(State *st, int mv, const Tables *tbl) {
    int fr = mv_from(mv), to = mv_to(mv), fl = mv_fl(mv);
    int pc = st->bd[fr], cap = st->bd[to], side = st->side;
    int64_t h = st->hash ^ tbl->z_cast[st->castle & 15];
    h ^= tbl->z_ep[(st->ep >= 0) ? ((st->ep & 7) + 1) : 0];
    h ^= tbl->z_pc[pc * 64 + sq_to_64(fr)];
    if (cap != EMPTY) h ^= tbl->z_pc[cap * 64 + sq_to_64(to)];
    int placed = (fl & 8) ? (((fl & 3) + 2) + ((side == WHITE) ? 0 : 6)) : pc;
    st->bd[fr] = EMPTY;
    st->bd[to] = placed;
    h ^= tbl->z_pc[placed * 64 + sq_to_64(to)];
    if (fl == MV_EP) {
        int csq = (side == WHITE) ? (to - 16) : (to + 16);
        int ep_pc = st->bd[csq];
        st->bd[csq] = EMPTY;
        h ^= tbl->z_pc[ep_pc * 64 + sq_to_64(csq)];
    } else if (fl == MV_KCASTLE) {
        int rf = (side == WHITE) ? 7 : 119;
        int rt = (side == WHITE) ? 5 : 117;
        int rk = st->bd[rf];
        st->bd[rf] = EMPTY;
        st->bd[rt] = rk;
        h ^= tbl->z_pc[rk * 64 + sq_to_64(rf)] ^ tbl->z_pc[rk * 64 + sq_to_64(rt)];
    } else if (fl == MV_QCASTLE) {
        int rf = (side == WHITE) ? 0 : 112;
        int rt = (side == WHITE) ? 3 : 115;
        int rk = st->bd[rf];
        st->bd[rf] = EMPTY;
        st->bd[rt] = rk;
        h ^= tbl->z_pc[rk * 64 + sq_to_64(rf)] ^ tbl->z_pc[rk * 64 + sq_to_64(rt)];
    }
    if (pc == WK) st->wk = to;
    if (pc == BK) st->bk = to;
    st->castle = st->castle & tbl->c_mask[fr] & tbl->c_mask[to];
    st->ep = (fl == MV_DBL) ? ((side == WHITE) ? (fr + 16) : (fr - 16)) : -1;
    st->side = 1 - side;
    h ^= tbl->z_cast[st->castle & 15];
    h ^= tbl->z_ep[(st->ep >= 0) ? ((st->ep & 7) + 1) : 0];
    st->hash = h ^ tbl->z_side;
}

static void unmake_move(
    State *st, int mv, int cap, int oc, int oep, int owk, int obk, int64_t oh
) {
    int fr = mv_from(mv), to = mv_to(mv), fl = mv_fl(mv);
    int mover = 1 - st->side;
    int orig = (fl & 8) ? ((mover == WHITE) ? WP : BP) : st->bd[to];
    st->bd[fr] = orig;
    st->bd[to] = cap;
    if (fl == MV_EP) {
        int csq = (mover == WHITE) ? (to - 16) : (to + 16);
        st->bd[csq] = (mover == WHITE) ? BP : WP;
    } else if (fl == MV_KCASTLE) {
        int rf = (mover == WHITE) ? 7 : 119;
        int rt = (mover == WHITE) ? 5 : 117;
        st->bd[rf] = st->bd[rt];
        st->bd[rt] = EMPTY;
    } else if (fl == MV_QCASTLE) {
        int rf = (mover == WHITE) ? 0 : 112;
        int rt = (mover == WHITE) ? 3 : 115;
        st->bd[rf] = st->bd[rt];
        st->bd[rt] = EMPTY;
    }
    st->side = mover;
    st->castle = oc;
    st->ep = oep;
    st->wk = owk;
    st->bk = obk;
    st->hash = oh;
}

static int add_promos(int *mv, int base, int cnt, int fr, int to, int is_cap) {
    int bfl = is_cap ? MV_PCAP_N : MV_PROMO_N;
    mv[base + cnt] = pack_mv(fr, to, bfl + 3);
    mv[base + cnt + 1] = pack_mv(fr, to, bfl + 2);
    mv[base + cnt + 2] = pack_mv(fr, to, bfl + 1);
    mv[base + cnt + 3] = pack_mv(fr, to, bfl);
    return cnt + 4;
}

static int gen_pawn(
    const int *bd, int side, int ep, int sq, int *mv, int base, int cnt, int caps
) {
    int dir = (side == WHITE) ? 16 : -16;
    int rank = sq >> 4;
    int start_r = (side == WHITE) ? 1 : 6;
    int promo_r = (side == WHITE) ? 6 : 1;
    if (!caps) {
        int to = sq + dir;
        if (bd[to] == EMPTY) {
            if (rank == promo_r) {
                cnt = add_promos(mv, base, cnt, sq, to, 0);
            } else {
                mv[base + cnt++] = pack_mv(sq, to, MV_QUIET);
                if (rank == start_r && bd[to + dir] == EMPTY) {
                    mv[base + cnt++] = pack_mv(sq, to + dir, MV_DBL);
                }
            }
        }
    }
    for (int k = 0; k < 2; k++) {
        int to = sq + dir + ((k == 0) ? -1 : 1);
        if ((to & 136) == 0) {
            int tpc = bd[to];
            if (is_opp(tpc, side)) {
                if (rank == promo_r) cnt = add_promos(mv, base, cnt, sq, to, 1);
                else mv[base + cnt++] = pack_mv(sq, to, MV_CAP);
            } else if (to == ep) {
                mv[base + cnt++] = pack_mv(sq, to, MV_EP);
            }
        }
    }
    return cnt;
}

static int gen_rays(
    const int *bd, int side, int sq, const int *dirs, int d0, int d1, int slide,
    int caps, int *mv, int base, int cnt
) {
    for (int d = d0; d < d1; d++) {
        int dir = dirs[d];
        int to = sq + dir;
        while ((to & 136) == 0) {
            int tpc = bd[to];
            if (tpc == EMPTY) {
                if (!caps) mv[base + cnt++] = pack_mv(sq, to, MV_QUIET);
                if (!slide) break;
                to += dir;
            } else {
                if (is_opp(tpc, side)) mv[base + cnt++] = pack_mv(sq, to, MV_CAP);
                break;
            }
        }
    }
    return cnt;
}

static int gen_castle(
    const int *bd, int side, int castle, int sq, const Tables *tbl,
    int *mv, int base, int cnt
) {
    int opp = 1 - side;
    if (side == WHITE && sq == 4) {
        if ((castle & CASTLE_WK) && bd[5] == EMPTY && bd[6] == EMPTY && bd[7] == WR
            && !is_attacked(bd, 4, opp, tbl) && !is_attacked(bd, 5, opp, tbl)
            && !is_attacked(bd, 6, opp, tbl)) {
            mv[base + cnt++] = pack_mv(4, 6, MV_KCASTLE);
        }
        if ((castle & CASTLE_WQ) && bd[3] == EMPTY && bd[2] == EMPTY && bd[1] == EMPTY
            && bd[0] == WR && !is_attacked(bd, 4, opp, tbl)
            && !is_attacked(bd, 3, opp, tbl) && !is_attacked(bd, 2, opp, tbl)) {
            mv[base + cnt++] = pack_mv(4, 2, MV_QCASTLE);
        }
    } else if (side == BLACK && sq == 116) {
        if ((castle & CASTLE_BK) && bd[117] == EMPTY && bd[118] == EMPTY && bd[119] == BR
            && !is_attacked(bd, 116, opp, tbl) && !is_attacked(bd, 117, opp, tbl)
            && !is_attacked(bd, 118, opp, tbl)) {
            mv[base + cnt++] = pack_mv(116, 118, MV_KCASTLE);
        }
        if ((castle & CASTLE_BQ) && bd[115] == EMPTY && bd[114] == EMPTY && bd[113] == EMPTY
            && bd[112] == BR && !is_attacked(bd, 116, opp, tbl)
            && !is_attacked(bd, 115, opp, tbl) && !is_attacked(bd, 114, opp, tbl)) {
            mv[base + cnt++] = pack_mv(116, 114, MV_QCASTLE);
        }
    }
    return cnt;
}

static int gen_and_score(State *st, const Tables *tbl, int base, int tt_mv, int caps) {
    int cnt = 0;
    for (int s64 = 0; s64 < 64; s64++) {
        int sq = sq64_to_88(s64);
        int pc = st->bd[sq];
        if (!is_own(pc, st->side)) continue;
        int pt = pc_type(pc);
        if (pt == 1) cnt = gen_pawn(st->bd, st->side, st->ep, sq, st->mv_buf, base, cnt, caps);
        else if (pt == 2) cnt = gen_rays(st->bd, st->side, sq, tbl->k_dirs, 0, 8, 0, caps, st->mv_buf, base, cnt);
        else if (pt == 3) cnt = gen_rays(st->bd, st->side, sq, tbl->s_dirs, 0, 4, 1, caps, st->mv_buf, base, cnt);
        else if (pt == 4) cnt = gen_rays(st->bd, st->side, sq, tbl->s_dirs, 4, 8, 1, caps, st->mv_buf, base, cnt);
        else if (pt == 5) cnt = gen_rays(st->bd, st->side, sq, tbl->s_dirs, 0, 8, 1, caps, st->mv_buf, base, cnt);
        else {
            cnt = gen_rays(st->bd, st->side, sq, tbl->s_dirs, 0, 8, 0, caps, st->mv_buf, base, cnt);
            if (!caps) cnt = gen_castle(st->bd, st->side, st->castle, sq, tbl, st->mv_buf, base, cnt);
        }
    }
    for (int i = 0; i < cnt; i++) {
        int mv = st->mv_buf[base + i];
        int sc;
        if (mv == tt_mv && tt_mv != 0) {
            sc = 1000000;
        } else {
            int fl = mv_fl(mv), fr = mv_from(mv), to = mv_to(mv);
            if (fl & 4) {
                int vic = (fl == MV_EP) ? 1 : pc_type(st->bd[to]);
                int att = pc_type(st->bd[fr]);
                int pb = (fl & 8) ? (((fl & 3) + 2) * 20) : 0;
                sc = 100000 + vic * 100 - att + pb;
            } else if (fl & 8) {
                sc = 50000 + ((fl & 3) + 2) * 20;
            } else {
                int pc = st->bd[fr];
                int sgn = (pc <= 6) ? 1 : -1;
                sc = (tbl->psqt[pc * 64 + sq_to_64(to)] - tbl->psqt[pc * 64 + sq_to_64(fr)]) * sgn + 1000;
            }
        }
        st->sc_buf[base + i] = sc;
    }
    return cnt;
}

static int pick_mv(State *st, int base, int i, int cnt) {
    int best = i;
    int bsc = st->sc_buf[base + i];
    for (int j = i + 1; j < cnt; j++) {
        int s = st->sc_buf[base + j];
        if (s > bsc) { bsc = s; best = j; }
    }
    int mv = st->mv_buf[base + best];
    if (best != i) {
        st->mv_buf[base + best] = st->mv_buf[base + i];
        st->mv_buf[base + i] = mv;
        st->sc_buf[base + best] = st->sc_buf[base + i];
        st->sc_buf[base + i] = bsc;
    }
    return mv;
}

static int ray_mob(const int *bd, int sq, int p_side, const int *dirs, int d0, int d1, int slide) {
    int m = 0;
    for (int d = d0; d < d1; d++) {
        int dir = dirs[d];
        int to = sq + dir;
        while ((to & 136) == 0) {
            int tpc = bd[to];
            if (tpc == EMPTY) {
                m++;
                if (!slide) break;
                to += dir;
            } else {
                if (is_opp(tpc, p_side)) m++;
                break;
            }
        }
    }
    return m;
}

static int eval_pos(const int *bd, int side, const Tables *tbl) {
    int score = 0;
    for (int s64 = 0; s64 < 64; s64++) {
        int sq = sq64_to_88(s64);
        int pc = bd[sq];
        if (pc == EMPTY) continue;
        int pt = pc_type(pc);
        int p_side = (pc <= 6) ? WHITE : BLACK;
        int mob = 0;
        if (pt == 2) mob = ray_mob(bd, sq, p_side, tbl->k_dirs, 0, 8, 0) * 4;
        else if (pt == 3) mob = ray_mob(bd, sq, p_side, tbl->s_dirs, 0, 4, 1) * 5;
        else if (pt == 4) mob = ray_mob(bd, sq, p_side, tbl->s_dirs, 4, 8, 1) * 3;
        else if (pt == 5) mob = ray_mob(bd, sq, p_side, tbl->s_dirs, 0, 8, 1) * 2;
        score += tbl->psqt[pc * 64 + s64] + ((p_side == WHITE) ? mob : -mob);
    }
    return (side == WHITE) ? score : -score;
}

static int qsearch(State *st, const Tables *tbl, int alpha, int beta, int ply, int qply) {
    st->qnodes++;
    int stand = eval_pos(st->bd, st->side, tbl);
    if (stand >= beta) return beta;
    if (stand > alpha) alpha = stand;
    if (qply >= Q_MAX_PLY || ply >= MAX_PLY - 1) return alpha;
    int base = ply << 8;
    int cnt = gen_and_score(st, tbl, base, 0, 1);
    for (int i = 0; i < cnt; i++) {
        int mv = pick_mv(st, base, i, cnt);
        int oc = st->castle, oep = st->ep, owk = st->wk, obk = st->bk;
        int64_t oh = st->hash;
        int mover = st->side;
        int cap = st->bd[mv_to(mv)];
        make_move(st, mv, tbl);
        int ksq = (mover == WHITE) ? st->wk : st->bk;
        if (is_attacked(st->bd, ksq, st->side, tbl)) {
            unmake_move(st, mv, cap, oc, oep, owk, obk, oh);
            continue;
        }
        int sc = -qsearch(st, tbl, -beta, -alpha, ply + 1, qply + 1);
        unmake_move(st, mv, cap, oc, oep, owk, obk, oh);
        if (sc >= beta) return beta;
        if (sc > alpha) alpha = sc;
    }
    return alpha;
}

static int negamax(State *st, const Tables *tbl, int depth, int alpha, int beta, int ply) {
    if (depth <= 0) return qsearch(st, tbl, alpha, beta, ply, 0);
    st->nodes++;
    int orig_alpha = alpha;
    int idx = (int)(st->hash & TT_MASK);
    int64_t tv = st->tt_val[idx];
    int tfl = (int)((tv >> 42) & 3);
    int hit = (tfl != TT_NONE && st->tt_key[idx] == st->hash);
    int tt_mv = hit ? (int)(tv & 262143) : 0;
    if (hit && (int)((tv >> 34) & 255) >= depth && ply > 0) {
        st->tt_hits++;
        int tsc = (int)((tv >> 18) & 65535) - 32768;
        if (tsc > MATE_BOUND) tsc -= ply;
        else if (tsc < -MATE_BOUND) tsc += ply;
        if (tfl == TT_EXACT) return tsc;
        if (tfl == TT_LOWER && tsc > alpha) alpha = tsc;
        if (tfl == TT_UPPER && tsc < beta) beta = tsc;
        if (alpha >= beta) return tsc;
    }
    int base = ply << 8;
    int cnt = gen_and_score(st, tbl, base, tt_mv, 0);
    int best_sc = -INF_SC;
    int best_mv = 0;
    int legal = 0;
    for (int i = 0; i < cnt; i++) {
        int mv = pick_mv(st, base, i, cnt);
        int oc = st->castle, oep = st->ep, owk = st->wk, obk = st->bk;
        int64_t oh = st->hash;
        int mover = st->side;
        int cap = st->bd[mv_to(mv)];
        make_move(st, mv, tbl);
        int ksq = (mover == WHITE) ? st->wk : st->bk;
        if (is_attacked(st->bd, ksq, st->side, tbl)) {
            unmake_move(st, mv, cap, oc, oep, owk, obk, oh);
            continue;
        }
        legal++;
        int sc = -negamax(st, tbl, depth - 1, -beta, -alpha, ply + 1);
        unmake_move(st, mv, cap, oc, oep, owk, obk, oh);
        if (sc > best_sc) { best_sc = sc; best_mv = mv; }
        if (sc > alpha) alpha = sc;
        if (alpha >= beta) break;
    }
    if (legal == 0) {
        int ksq = (st->side == WHITE) ? st->wk : st->bk;
        return is_attacked(st->bd, ksq, 1 - st->side, tbl) ? (-MATE_SC + ply) : 0;
    }
    int fl = (best_sc <= orig_alpha) ? TT_UPPER : ((best_sc >= beta) ? TT_LOWER : TT_EXACT);
    int esc = (best_sc > MATE_BOUND) ? (best_sc + ply)
        : ((best_sc < -MATE_BOUND) ? (best_sc - ply) : best_sc);
    st->tt_key[idx] = st->hash;
    st->tt_val[idx] = pack_tt(best_mv, esc, depth, fl);
    return best_sc;
}

static void format_uci(int mv, char out[8]) {
    static const char files[9] = "abcdefgh";
    static const char ranks[9] = "12345678";
    static const char promos[5] = "nbrq";
    int fr = mv_from(mv), to = mv_to(mv), fl = mv_fl(mv);
    out[0] = files[fr & 7];
    out[1] = ranks[fr >> 4];
    out[2] = files[to & 7];
    out[3] = ranks[to >> 4];
    if (fl & 8) { out[4] = promos[fl & 3]; out[5] = '\0'; }
    else { out[4] = '\0'; }
}

static const char *bench_fen(int idx) {
    static const char *const FENS[8] = {
        "r3k2r/p1ppqpb1/bn2pnp1/3PN3/1p2P3/2N2Q1p/PPPBBPPP/R3K2R w KQkq -",
        "2rr3k/pp3pp1/1nnqbN1p/3pN3/2pP4/2P3Q1/PPB4P/R4RK1 w - -",
        "r1b1kb1r/3q1ppp/pBp1pn2/8/Np3P2/5B2/PPP3PP/R2Q1RK1 w kq -",
        "r3k2r/ppp2ppp/2n1bn2/2bpP3/3P4/2N2N2/PPP2PPP/R1BQK2R w KQkq d6",
        "3r2k1/p2r1p1p/1p2p1p1/q4n2/3P4/PQ5P/1P1RNPP1/3R2K1 b - -",
        "r2rb1k1/pp1q1p1p/2n1p1p1/2bp4/5P2/PP1BPR1Q/1BPN2PP/R5K1 w - -",
        "r4rk1/1ppqbppp/p1np1n2/4p3/2B1P1b1/2NP1N2/PPP1QPPP/R1B2RK1 b - -",
        "2r2rk1/1P3ppp/2n1b3/3p4/3P4/2N2N2/P4PPP/1R3RK1 w - -"
    };
    return FENS[idx & 7];
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (int i = 0; s[i]; i++) {
        if (s[i] < '0' || s[i] > '9') return def_val;
        acc = acc * 10 + (s[i] - '0');
    }
    return (acc > 0) ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int n_pos = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    Tables tbl;
    init_tables(&tbl);
    State *st = (State *)calloc(1, sizeof(State));
    if (!st) return 1;

    printf("bench=chess_alphabeta scale=%d positions=%d depth=%d tt_size=%d\n",
           n_pos, n_pos, SEARCH_DEPTH, TT_SIZE);

    int64_t tot_nodes = 0, tot_qnodes = 0, tot_hits = 0, score_sum = 0;
    int64_t zchk = INT64_C(52776558133247);
    int last_mv = 0, last_sc = 0;

    for (int p = 0; p < n_pos; p++) {
        for (int i = 0; i < TT_SIZE; i++) { st->tt_key[i] = 0; st->tt_val[i] = 0; }
        st->nodes = 0;
        st->qnodes = 0;
        st->tt_hits = 0;
        load_fen(st, bench_fen(p), &tbl);
        int idx = (int)(st->hash & TT_MASK);
        int best_sc = 0, best_mv = 0;
        for (int d = 1; d <= SEARCH_DEPTH; d++) {
            best_sc = negamax(st, &tbl, d, -INF_SC, INF_SC, 0);
            best_mv = (int)(st->tt_val[idx] & 262143);
        }
        make_move(st, best_mv, &tbl);
        int64_t after_h = st->hash;
        int64_t ph = rng56(after_h ^ ((int64_t)best_mv << 20) ^ ((int64_t)(best_sc + 32768)));
        for (int i = 0; i < TT_SIZE; i++) {
            if (st->tt_val[i] != 0) ph = rng56(ph ^ st->tt_key[i] ^ st->tt_val[i]);
        }
        zchk = rng56(zchk ^ ph ^ st->nodes ^ (st->qnodes << 12) ^ (st->tt_hits << 24));
        char uci[8];
        format_uci(best_mv, uci);
        printf("pos=%d best=%s score=%d nodes=%lld qnodes=%lld tt_hits=%lld hash=%014llx\n",
               p, uci, best_sc, (long long)st->nodes, (long long)st->qnodes,
               (long long)st->tt_hits, (unsigned long long)after_h);
        tot_nodes += st->nodes;
        tot_qnodes += st->qnodes;
        tot_hits += st->tt_hits;
        score_sum += best_sc;
        last_mv = best_mv;
        last_sc = best_sc;
    }

    char last_uci[8];
    format_uci(last_mv, last_uci);
    printf("result best_move=%s score=%d score_sum=%lld nodes=%lld qnodes=%lld tt_hits=%lld zobrist_chk=%014llx\n",
           last_uci, last_sc, (long long)score_sum, (long long)tot_nodes,
           (long long)tot_qnodes, (long long)tot_hits, (unsigned long long)zchk);
    free(st);
    return 0;
}
