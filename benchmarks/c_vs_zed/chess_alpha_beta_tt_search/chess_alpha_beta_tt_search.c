/*
 * Bitboard Chess Alpha-Beta Negamax Search with Zobrist Transposition Table,
 * MVV-LVA Move Ordering, and Quiescence Search — C99 Reference Benchmark.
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
    FL_QUIET = 0, FL_CAP = 1, FL_EP = 2, FL_CKS = 3, FL_CQS = 4, FL_DPUSH = 5
};

enum {
    MAX_PLY = 24,
    MAX_MOVES = 256,
    TT_SIZE = 16384,
    TT_MASK = 16383,
    INF_SC = 35000,
    MATE_SC = 30000,
    SEARCH_DEPTH = 4
};

static const int PVAL[6] = {100, 320, 330, 500, 900, 20000};
static const int PSTW[6] = {0, 8, 5, 3, 3, 0};

/* 4 deterministic tactical midgame positions (rank 8 -> rank 1, 64 chars + castling mask). */
static const char *POS_STR[4] = {
    "r...k..rp.ppqpb.bn..pnp....PN....p..P.....N..Q.pPPPBBPPPR...K..R",
    "r.b..rk.pp.nqppp..pbpn.....p......PP......NBPN..PPQ..PPPR.B..RK.",
    "r..q.rk.ppp..ppp..n.bn....bpp.......P....BP..N..PP.P.PPPRNBQR.K.",
    "r..q.rk..p.bbpppp.np.n......p.......P....NN.BP..PPPQ..PP..KR.B.R"
};
static const int POS_CAS[4] = {15, 0, 0, 0};

typedef struct {
    uint64_t ray[8][64];
    uint64_t kn[64];
    uint64_t kg[64];
    uint64_t zob[794];
} Tables;

typedef struct {
    uint64_t bb[12];
    int8_t sq[64];
    int side;
    int castle;
    int ep;
    uint64_t hash;
    int64_t nodes;
    int64_t qnodes;
    int64_t tt_hits;
    int64_t cutoffs;
} Board;

typedef struct {
    int cap;
    int castle;
    int ep;
    uint64_t hash;
} Undo;

typedef struct {
    uint32_t hi;
    uint32_t lo;
    int32_t packed;
    int32_t mv;
} TTEntry;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Fnv64;

static inline int lsb64(uint64_t b) { return __builtin_ctzll(b); }
static inline int msb64(uint64_t b) { return 63 - __builtin_clzll(b); }

static inline int enc_mv(int fr, int to, int pr, int fl) {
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

static Fnv64 fnv_u32(Fnv64 h, uint32_t v) {
    for (int k = 0; k < 4; k++) {
        uint64_t x = (uint64_t)(h.lo ^ ((v >> (k * 8)) & 255u));
        uint64_t p = x * 435ULL;
        uint64_t nhi = ((uint64_t)h.hi * 435ULL + (p >> 32) + ((x & 16777215ULL) * 256ULL)) & 0xFFFFFFFFULL;
        h.hi = (uint32_t)nhi;
        h.lo = (uint32_t)(p & 0xFFFFFFFFULL);
    }
    return h;
}

static Fnv64 fnv_i64(Fnv64 h, int64_t v) {
    uint64_t u = (uint64_t)v;
    h = fnv_u32(h, (uint32_t)(u & 0xFFFFFFFFULL));
    return fnv_u32(h, (uint32_t)(u >> 32));
}

static void init_tables(Tables *t) {
    static const int DR[8] = {1, 0, -1, 0, 1, 1, -1, -1};
    static const int DF[8] = {0, 1, 0, -1, 1, -1, 1, -1};
    static const int KDR[8] = {-2, -2, -1, -1, 1, 1, 2, 2};
    static const int KDF[8] = {-1, 1, -2, 2, -2, 2, -1, 1};
    memset(t, 0, sizeof(*t));
    for (int sq = 0; sq < 64; sq++) {
        int r = sq >> 3, f = sq & 7;
        uint64_t kn = 0, kg = 0;
        for (int d = 0; d < 8; d++) {
            uint64_t m = 0;
            int cr = r + DR[d], cf = f + DF[d];
            while (cr >= 0 && cr < 8 && cf >= 0 && cf < 8) {
                m |= 1ULL << (cr * 8 + cf);
                cr += DR[d];
                cf += DF[d];
            }
            t->ray[d][sq] = m;
            int nr = r + KDR[d], nf = f + KDF[d];
            if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) kn |= 1ULL << (nr * 8 + nf);
            int gr = r + DR[d], gf = f + DF[d];
            if (gr >= 0 && gr < 8 && gf >= 0 && gf < 8) kg |= 1ULL << (gr * 8 + gf);
        }
        t->kn[sq] = kn;
        t->kg[sq] = kg;
    }
    uint32_t s = 2654435769u;
    for (int i = 0; i < 794; i++) {
        s ^= s << 13; s ^= s >> 17; s ^= s << 5;
        uint32_t hi = s;
        s ^= s << 13; s ^= s >> 17; s ^= s << 5;
        uint32_t lo = s;
        t->zob[i] = ((uint64_t)hi << 32) | (uint64_t)lo;
    }
}

static inline uint64_t slider_att(const Tables *t, int sq, uint64_t occ, int d0) {
    uint64_t out = 0;
    for (int k = 0; k < 4; k++) {
        int d = d0 + k;
        uint64_t a = t->ray[d][sq];
        uint64_t blk = a & occ;
        if (blk) {
            int bsq = (k < 2) ? lsb64(blk) : msb64(blk);
            a ^= t->ray[d][bsq];
        }
        out |= a;
    }
    return out;
}

static inline uint64_t occ_side(const Board *b, int c) {
    int o = c * 6;
    return b->bb[o] | b->bb[o + 1] | b->bb[o + 2] | b->bb[o + 3] | b->bb[o + 4] | b->bb[o + 5];
}

static int is_sq_attacked(const Board *b, const Tables *t, int sq, int by) {
    int o = by * 6;
    int r = sq >> 3, f = sq & 7;
    int pr = (by == 0) ? (r - 1) : (r + 1);
    if (pr >= 0 && pr < 8) {
        if (f > 0 && b->sq[pr * 8 + f - 1] == o) return 1;
        if (f < 7 && b->sq[pr * 8 + f + 1] == o) return 1;
    }
    if (t->kn[sq] & b->bb[o + 1]) return 1;
    if (t->kg[sq] & b->bb[o + 5]) return 1;
    uint64_t occ = occ_side(b, 0) | occ_side(b, 1);
    if (slider_att(t, sq, occ, 4) & (b->bb[o + 2] | b->bb[o + 4])) return 1;
    if (slider_att(t, sq, occ, 0) & (b->bb[o + 3] | b->bb[o + 4])) return 1;
    return 0;
}

static void load_pos(Board *b, const Tables *t, int idx) {
    static const char *PC = "PNBRQKpnbrqk";
    memset(b, 0, sizeof(*b));
    for (int i = 0; i < 64; i++) b->sq[i] = -1;
    b->ep = -1;
    b->castle = POS_CAS[idx];
    const char *s = POS_STR[idx];
    uint64_t h = 0;
    for (int i = 0; i < 64; i++) {
        char ch = s[i];
        int p = -1;
        for (int k = 0; k < 12; k++) {
            if (PC[k] == ch) { p = k; break; }
        }
        if (p >= 0) {
            int sq = (7 - (i >> 3)) * 8 + (i & 7);
            b->sq[sq] = (int8_t)p;
            b->bb[p] |= 1ULL << sq;
            h ^= t->zob[p * 64 + sq];
        }
    }
    h ^= t->zob[769 + b->castle];
    h ^= t->zob[785 + 8];
    b->hash = h;
}

static inline void toggle_pc(Board *b, const Tables *t, int p, int sq) {
    b->bb[p] ^= 1ULL << sq;
    b->hash ^= t->zob[p * 64 + sq];
}

static Undo make_move(Board *b, const Tables *t, int mv) {
    Undo u;
    u.castle = b->castle;
    u.ep = b->ep;
    u.hash = b->hash;
    int fr = mv & 63, to = (mv >> 6) & 63, pr = (mv >> 12) & 7, fl = (mv >> 15) & 7;
    int s = b->side;
    int pc = b->sq[fr];
    int cap = b->sq[to];
    u.cap = cap;

    b->hash ^= t->zob[769 + b->castle];
    b->hash ^= t->zob[785 + (b->ep >= 0 ? (b->ep & 7) : 8)];

    toggle_pc(b, t, pc, fr);
    b->sq[fr] = -1;

    if (fl == FL_EP) {
        int csq = (s == 0) ? (to - 8) : (to + 8);
        int epc = (s == 0) ? BP : WP;
        toggle_pc(b, t, epc, csq);
        b->sq[csq] = -1;
        u.cap = epc;
    } else if (cap >= 0) {
        toggle_pc(b, t, cap, to);
    }

    int npc = (pr != 0) ? (s * 6 + pr) : pc;
    toggle_pc(b, t, npc, to);
    b->sq[to] = (int8_t)npc;

    if (fl == FL_CKS || fl == FL_CQS) {
        int b0 = (s == 0) ? 0 : 56;
        int rfr = b0 + (fl == FL_CKS ? 7 : 0), rto = b0 + (fl == FL_CKS ? 5 : 3), rp = s * 6 + 3;
        toggle_pc(b, t, rp, rfr);
        toggle_pc(b, t, rp, rto);
        b->sq[rfr] = -1;
        b->sq[rto] = (int8_t)rp;
    }

    b->castle &= cmask(fr) & cmask(to);
    b->ep = (fl == FL_DPUSH) ? ((fr + to) >> 1) : -1;
    b->side = s ^ 1;
    b->hash ^= t->zob[768];
    b->hash ^= t->zob[769 + b->castle];
    b->hash ^= t->zob[785 + (b->ep >= 0 ? (b->ep & 7) : 8)];
    return u;
}

static void unmake_move(Board *b, int mv, Undo u) {
    int fr = mv & 63, to = (mv >> 6) & 63, pr = (mv >> 12) & 7, fl = (mv >> 15) & 7;
    int s = b->side ^ 1;
    b->side = s;
    int npc = b->sq[to];
    int pc = (pr != 0) ? (s * 6) : npc;

    b->bb[npc] ^= 1ULL << to;
    b->bb[pc] ^= 1ULL << fr;
    b->sq[fr] = (int8_t)pc;

    if (fl == FL_EP) {
        int csq = (s == 0) ? (to - 8) : (to + 8);
        int epc = (s == 0) ? BP : WP;
        b->sq[to] = -1;
        b->sq[csq] = (int8_t)epc;
        b->bb[epc] ^= 1ULL << csq;
    } else if (u.cap >= 0) {
        b->sq[to] = (int8_t)u.cap;
        b->bb[u.cap] ^= 1ULL << to;
    } else {
        b->sq[to] = -1;
    }

    if (fl == FL_CKS || fl == FL_CQS) {
        int b0 = (s == 0) ? 0 : 56;
        int rfr = b0 + (fl == FL_CKS ? 7 : 0), rto = b0 + (fl == FL_CKS ? 5 : 3), rp = s * 6 + 3;
        b->bb[rp] ^= (1ULL << rto) | (1ULL << rfr);
        b->sq[rto] = -1;
        b->sq[rfr] = (int8_t)rp;
    }

    b->castle = u.castle;
    b->ep = u.ep;
    b->hash = u.hash;
}

static int gen_moves(const Board *b, const Tables *t, int *mvs, int caps_only) {
    int n = 0;
    int s = b->side, o = s * 6;
    uint64_t own = occ_side(b, s), ene = occ_side(b, s ^ 1), occ = own | ene;
    uint64_t tmask = caps_only ? ene : ~own;

    /* 1. Pawns */
    uint64_t bp = b->bb[o];
    int step = (s == 0) ? 8 : -8;
    int pr_rk = (s == 0) ? 7 : 0;
    int st_rk = (s == 0) ? 1 : 6;
    while (bp) {
        int fr = lsb64(bp);
        bp &= bp - 1;
        int to = fr + step;
        if (to >= 0 && to < 64 && !(occ & (1ULL << to))) {
            if ((to >> 3) == pr_rk) {
                int lim = caps_only ? 1 : 4;
                for (int k = 0; k < lim; k++) mvs[n++] = enc_mv(fr, to, 4 - k, FL_QUIET);
            } else if (!caps_only) {
                mvs[n++] = enc_mv(fr, to, 0, FL_QUIET);
                if ((fr >> 3) == st_rk && !(occ & (1ULL << (to + step)))) {
                    mvs[n++] = enc_mv(fr, to + step, 0, FL_DPUSH);
                }
            }
        }
        int f = fr & 7;
        for (int side = 0; side < 2; side++) {
            int ok = (side == 0) ? (f > 0) : (f < 7);
            int cto = (side == 0) ? (to - 1) : (to + 1);
            if (ok && cto >= 0 && cto < 64 && (ene & (1ULL << cto))) {
                if ((cto >> 3) == pr_rk) {
                    for (int k = 0; k < 4; k++) mvs[n++] = enc_mv(fr, cto, 4 - k, FL_CAP);
                } else {
                    mvs[n++] = enc_mv(fr, cto, 0, FL_CAP);
                }
            } else if (ok && cto == b->ep && b->ep >= 0) {
                mvs[n++] = enc_mv(fr, b->ep, 0, FL_EP);
            }
        }
    }

    /* 2..6. Knights, Bishops, Rooks, Queens, King */
    for (int pt = 1; pt <= 5; pt++) {
        uint64_t pbb = b->bb[o + pt];
        while (pbb) {
            int fr = lsb64(pbb);
            pbb &= pbb - 1;
            uint64_t att = (pt == 1) ? t->kn[fr]
                         : (pt == 5) ? t->kg[fr]
                         : (pt == 2) ? slider_att(t, fr, occ, 4)
                         : (pt == 3) ? slider_att(t, fr, occ, 0)
                                     : (slider_att(t, fr, occ, 4) | slider_att(t, fr, occ, 0));
            att &= tmask;
            while (att) {
                int to = lsb64(att);
                att &= att - 1;
                mvs[n++] = enc_mv(fr, to, 0, (ene & (1ULL << to)) ? FL_CAP : FL_QUIET);
            }
        }
    }

    if (!caps_only) {
        int b0 = (s == 0) ? 0 : 56;
        int ok0 = !is_sq_attacked(b, t, b0 + 4, s ^ 1);
        if (ok0 && (b->castle & (s == 0 ? 1 : 4)) &&
            !(occ & ((1ULL << (b0 + 5)) | (1ULL << (b0 + 6)))) &&
            !is_sq_attacked(b, t, b0 + 5, s ^ 1) && !is_sq_attacked(b, t, b0 + 6, s ^ 1)) {
            mvs[n++] = enc_mv(b0 + 4, b0 + 6, 0, FL_CKS);
        }
        if (ok0 && (b->castle & (s == 0 ? 2 : 8)) &&
            !(occ & ((1ULL << (b0 + 1)) | (1ULL << (b0 + 2)) | (1ULL << (b0 + 3)))) &&
            !is_sq_attacked(b, t, b0 + 3, s ^ 1) && !is_sq_attacked(b, t, b0 + 2, s ^ 1)) {
            mvs[n++] = enc_mv(b0 + 4, b0 + 2, 0, FL_CQS);
        }
    }
    return n;
}

static int eval_board(const Board *b) {
    int sc[2] = {0, 0};
    for (int c = 0; c < 2; c++) {
        int o = c * 6;
        for (int pt = 0; pt < 6; pt++) {
            uint64_t pbb = b->bb[o + pt];
            while (pbb) {
                int sq = lsb64(pbb);
                pbb &= pbb - 1;
                int r = (c == 0) ? (sq >> 3) : (7 - (sq >> 3));
                int f = sq & 7;
                int df = (f < 4) ? f : (7 - f);
                int dr = (r < 4) ? r : (7 - r);
                int pst = (pt == 0) ? (r * 8 + df * 4)
                        : (pt == 5) ? ((r == 0 ? 15 : -r * 8) - df * 6)
                                    : ((dr + df) * PSTW[pt]);
                sc[c] += PVAL[pt] + pst;
            }
        }
        uint64_t bish = b->bb[o + 2];
        if (bish & (bish - 1)) sc[c] += 30;
    }
    return (b->side == 0) ? (sc[0] - sc[1]) : (sc[1] - sc[0]);
}

static int mv_score(const Board *b, int mv, int tt_mv) {
    if (mv == tt_mv && tt_mv != 0) return 1000000;
    int fr = mv & 63, to = (mv >> 6) & 63, pr = (mv >> 12) & 7, fl = (mv >> 15) & 7;
    int s = 0;
    if (fl == FL_CAP) {
        int v = b->sq[to], a = b->sq[fr];
        s += 100000 + PVAL[v >= 6 ? v - 6 : v] * 16 - PVAL[a >= 6 ? a - 6 : a];
    } else if (fl == FL_EP) {
        s += 101500;
    }
    if (pr != 0) s += 50000 + PVAL[pr];
    return s;
}

static int qsearch(Board *b, const Tables *t, int alpha, int beta, int ply) {
    b->qnodes++;
    int stand = eval_board(b);
    if (stand >= beta) { b->cutoffs++; return beta; }
    if (stand > alpha) alpha = stand;
    if (ply >= MAX_PLY - 1) return alpha;

    int mvs[MAX_MOVES], scs[MAX_MOVES];
    int n = gen_moves(b, t, mvs, 1);
    for (int i = 0; i < n; i++) scs[i] = mv_score(b, mvs[i], 0);

    int us = b->side;
    for (int i = 0; i < n; i++) {
        int bi = i;
        for (int j = i + 1; j < n; j++) {
            if (scs[j] > scs[bi]) bi = j;
        }
        int mv = mvs[bi]; mvs[bi] = mvs[i]; mvs[i] = mv;
        int ms = scs[bi]; scs[bi] = scs[i]; scs[i] = ms;

        Undo u = make_move(b, t, mv);
        int ksq = lsb64(b->bb[us * 6 + 5]);
        if (is_sq_attacked(b, t, ksq, us ^ 1)) {
            unmake_move(b, mv, u);
            continue;
        }
        int sc = -qsearch(b, t, -beta, -alpha, ply + 1);
        unmake_move(b, mv, u);
        if (sc >= beta) { b->cutoffs++; return beta; }
        if (sc > alpha) alpha = sc;
    }
    return alpha;
}

static int alphabeta(Board *b, const Tables *t, TTEntry *tt, int depth, int alpha, int beta,
                     int ply, int *out_best_mv) {
    if (depth <= 0) return qsearch(b, t, alpha, beta, ply);
    b->nodes++;
    int alpha0 = alpha;
    uint32_t zh = (uint32_t)(b->hash >> 32);
    uint32_t zl = (uint32_t)(b->hash & 0xFFFFFFFFULL);
    int ti = (int)(zl & TT_MASK);
    int tt_mv = 0;

    if (tt[ti].hi == zh && tt[ti].lo == zl && tt[ti].packed != 0) {
        tt_mv = tt[ti].mv;
        int pk = tt[ti].packed;
        int tsc = (pk & 262143) - 65536;
        int tdp = (pk >> 18) & 127;
        int tfl = (pk >> 25) & 7;
        if (tsc > 28000) tsc -= ply;
        else if (tsc < -28000) tsc += ply;
        if (tdp >= depth && ply > 0) {
            b->tt_hits++;
            if (tfl == 1) return tsc;
            if (tfl == 2 && tsc > alpha) alpha = tsc;
            if (tfl == 3 && tsc < beta) beta = tsc;
            if (alpha >= beta) { b->cutoffs++; return tsc; }
        }
    }

    int mvs[MAX_MOVES], scs[MAX_MOVES];
    int n = gen_moves(b, t, mvs, 0);
    for (int i = 0; i < n; i++) scs[i] = mv_score(b, mvs[i], tt_mv);

    int us = b->side;
    int legal = 0, best_sc = -INF_SC, best_mv = 0;
    for (int i = 0; i < n; i++) {
        int bi = i;
        for (int j = i + 1; j < n; j++) {
            if (scs[j] > scs[bi]) bi = j;
        }
        int mv = mvs[bi]; mvs[bi] = mvs[i]; mvs[i] = mv;
        int ms = scs[bi]; scs[bi] = scs[i]; scs[i] = ms;

        Undo u = make_move(b, t, mv);
        int ksq = lsb64(b->bb[us * 6 + 5]);
        if (is_sq_attacked(b, t, ksq, us ^ 1)) {
            unmake_move(b, mv, u);
            continue;
        }
        legal++;
        int sc = -alphabeta(b, t, tt, depth - 1, -beta, -alpha, ply + 1, NULL);
        unmake_move(b, mv, u);

        if (sc > best_sc) { best_sc = sc; best_mv = mv; }
        if (sc > alpha) alpha = sc;
        if (alpha >= beta) { b->cutoffs++; break; }
    }

    if (legal == 0) {
        int ksq = lsb64(b->bb[us * 6 + 5]);
        int sc0 = is_sq_attacked(b, t, ksq, us ^ 1) ? (-MATE_SC + ply) : 0;
        if (out_best_mv) *out_best_mv = 0;
        return sc0;
    }

    int fl = (best_sc <= alpha0) ? 3 : (best_sc >= beta ? 2 : 1);
    int ssc = (best_sc > 28000) ? (best_sc + ply) : (best_sc < -28000 ? (best_sc - ply) : best_sc);
    tt[ti].hi = zh;
    tt[ti].lo = zl;
    tt[ti].packed = (ssc + 65536) | (depth << 18) | (fl << 25);
    tt[ti].mv = best_mv;
    if (out_best_mv) *out_best_mv = best_mv;
    return best_sc;
}

static void fmt_uci(int m, char *buf) {
    static const char *PC = " nbrq";
    buf[0] = (char)('a' + (m & 7));
    buf[1] = (char)('1' + ((m >> 3) & 7));
    buf[2] = (char)('a' + ((m >> 6) & 7));
    buf[3] = (char)('1' + ((m >> 9) & 7));
    int pr = (m >> 12) & 7;
    if (pr >= 1 && pr <= 4) { buf[4] = PC[pr]; buf[5] = '\0'; }
    else { buf[4] = '\0'; }
}

static int parse_scale(const char *s) {
    if (!s || !s[0]) return 1;
    int64_t acc = 0;
    for (int i = 0; s[i]; i++) {
        if (s[i] < '0' || s[i] > '9' || acc > 1000000) return 1;
        acc = acc * 10 + (s[i] - '0');
    }
    return (acc > 0 && acc <= 1000000) ? (int)acc : 1;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_scale(argv[1]) : 1;
    Tables tbl;
    init_tables(&tbl);
    TTEntry *tt = (TTEntry *)calloc(TT_SIZE, sizeof(TTEntry));
    if (!tt) return 1;

    int pos_mv[4] = {0}, pos_sc[4] = {0};
    int64_t pos_nd[4] = {0}, pos_qn[4] = {0}, pos_ht[4] = {0}, pos_co[4] = {0};
    int64_t tot_nd = 0, tot_qn = 0, tot_ht = 0, tot_co = 0;
    Fnv64 mvh = {3421674724u, 2216829733u};
    Fnv64 chk = {3421674724u, 2216829733u};

    for (int rp = 0; rp < scale * 4; rp++) {
        int p = rp & 3;
        Board b;
        load_pos(&b, &tbl, p);
        memset(tt, 0, TT_SIZE * sizeof(TTEntry));
        int sc = 0, mv = 0;
        for (int d = 1; d <= SEARCH_DEPTH; d++) {
            sc = alphabeta(&b, &tbl, tt, d, -INF_SC, INF_SC, 0, &mv);
        }
        pos_mv[p] = mv;
        pos_sc[p] = sc;
        pos_nd[p] = b.nodes;
        pos_qn[p] = b.qnodes;
        pos_ht[p] = b.tt_hits;
        pos_co[p] = b.cutoffs;
        tot_nd += b.nodes;
        tot_qn += b.qnodes;
        tot_ht += b.tt_hits;
        tot_co += b.cutoffs;
        mvh = fnv_i64(fnv_i64(fnv_i64(mvh, p), mv), sc);
        chk = fnv_i64(fnv_i64(fnv_i64(fnv_i64(fnv_i64(fnv_i64(chk, b.nodes), b.qnodes), b.tt_hits),
                                      b.cutoffs), mv), sc);
    }
    chk = fnv_u32(fnv_u32(fnv_i64(fnv_i64(fnv_i64(fnv_i64(chk, tot_nd), tot_qn), tot_ht), tot_co),
                          mvh.hi), mvh.lo);

    printf("chess_alpha_beta_tt_search scale=%d rounds=%d positions=4 depth=%d tt_entries=%d\n",
           scale, scale, SEARCH_DEPTH, TT_SIZE);
    for (int p = 0; p < 4; p++) {
        char uci[8];
        fmt_uci(pos_mv[p], uci);
        printf("pos%d best=%s score=%d nodes=%lld qnodes=%lld tt_hits=%lld cutoffs=%lld\n",
               p, uci, pos_sc[p], (long long)pos_nd[p], (long long)pos_qn[p],
               (long long)pos_ht[p], (long long)pos_co[p]);
    }
    printf("summary nodes=%lld qnodes=%lld tt_hits=%lld cutoffs=%lld best_move_hash=%08x%08x checksum=%08x%08x\n",
           (long long)tot_nd, (long long)tot_qn, (long long)tot_ht, (long long)tot_co,
           mvh.hi, mvh.lo, chk.hi, chk.lo);
    free(tt);
    return 0;
}
