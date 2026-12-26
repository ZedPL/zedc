#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    WP = 0, WN = 1, WB = 2, WR = 3, WQ = 4, WK = 5,
    BP = 6, BN = 7, BB = 8, BR = 9, BQ = 10, BK = 11,
    EMPTY = -1
};

enum {
    FL_QUIET = 0,
    FL_CAP = 1,
    FL_DPUSH = 2,
    FL_EP = 3,
    FL_CK = 4,
    FL_CQ = 5
};

static const int DEBRUIJN32[32] = {
    0, 1, 28, 2, 29, 14, 24, 3, 30, 22, 20, 15, 25, 17, 4, 8,
    31, 27, 13, 23, 21, 19, 16, 7, 26, 12, 18, 6, 11, 5, 10, 9
};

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

typedef struct {
    uint8_t first_rank[512];
    uint64_t a_file[512];
    uint64_t diag_mask[64];
    uint64_t anti_mask[64];
    uint64_t knight[64];
    uint64_t king[64];
    uint64_t wpawn_cap[64];
    uint64_t bpawn_cap[64];
    uint64_t table_fnv64;
    int table_ok;
} Tables;

typedef struct {
    uint64_t bb[12];
    uint64_t occ[3];
    int8_t mail[64];
    int side;
    int castle;
    int ep;
    int wk;
    int bk;
} Board;

typedef struct {
    int64_t nodes;
    int64_t captures;
    int64_t ep;
    int64_t castles;
    int64_t promos;
} Stats;

static inline uint64_t fnv_u32(uint64_t h, uint32_t v) {
    for (int k = 0; k < 4; ++k) {
        h ^= (uint64_t)((v >> (k * 8)) & 0xFFu);
        h *= 1099511628211ULL;
    }
    return h;
}

static inline uint64_t fnv_u64(uint64_t h, uint64_t v) {
    h = fnv_u32(h, (uint32_t)(v & 0xFFFFFFFFu));
    return fnv_u32(h, (uint32_t)(v >> 32));
}

static inline int lsb32(uint32_t x) {
    return DEBRUIJN32[((uint32_t)((x & (0u - x)) * 0x077CB531u)) >> 27];
}

static inline int pop_lsb(uint64_t *b) {
    uint64_t v = *b;
    uint32_t lo = (uint32_t)(v & 0xFFFFFFFFu);
    int sq = lo ? lsb32(lo) : (32 + lsb32((uint32_t)(v >> 32)));
    *b = v & (v - 1ULL);
    return sq;
}

static inline uint64_t rank_attacks(const Tables *t, int sq, uint64_t occ) {
    int r = sq >> 3;
    int f = sq & 7;
    int occ6 = (int)((occ >> (r * 8 + 1)) & 63ULL);
    return ((uint64_t)t->first_rank[f * 64 + occ6]) << (r * 8);
}

static inline uint64_t file_attacks(const Tables *t, int sq, uint64_t occ) {
    int r = sq >> 3;
    int f = sq & 7;
    uint64_t fbits = (occ >> f) & 0x0001010101010100ULL;
    int occ6 = (int)((fbits * 0x0004081020408000ULL) >> 58);
    return t->a_file[r * 64 + occ6] << f;
}

static inline uint64_t diag_attacks(const Tables *t, int sq, uint64_t occ) {
    int f = sq & 7;
    uint64_t m = t->diag_mask[sq];
    int occ6 = (int)((((occ & m) * 0x0101010101010101ULL) >> 57) & 63ULL);
    uint64_t fill = (uint64_t)t->first_rank[f * 64 + occ6] * 0x0101010101010101ULL;
    return fill & m;
}

static inline uint64_t anti_attacks(const Tables *t, int sq, uint64_t occ) {
    int f = sq & 7;
    uint64_t m = t->anti_mask[sq];
    int occ6 = (int)((((occ & m) * 0x0101010101010101ULL) >> 57) & 63ULL);
    uint64_t fill = (uint64_t)t->first_rank[f * 64 + occ6] * 0x0101010101010101ULL;
    return fill & m;
}

static inline uint64_t rook_attacks(const Tables *t, int sq, uint64_t occ) {
    return rank_attacks(t, sq, occ) | file_attacks(t, sq, occ);
}

static inline uint64_t bishop_attacks(const Tables *t, int sq, uint64_t occ) {
    return diag_attacks(t, sq, occ) | anti_attacks(t, sq, occ);
}

static uint64_t ray_slider_ref(int sq, uint64_t occ, int is_bishop) {
    static const int DR[8] = {1, -1, 0, 0, 1, 1, -1, -1};
    static const int DF[8] = {0, 0, 1, -1, 1, -1, 1, -1};
    int r0 = sq >> 3, f0 = sq & 7;
    int d0 = is_bishop ? 4 : 0;
    uint64_t atk = 0;
    for (int d = d0; d < d0 + 4; ++d) {
        int r = r0 + DR[d], f = f0 + DF[d];
        while (r >= 0 && r < 8 && f >= 0 && f < 8) {
            uint64_t bit = 1ULL << (r * 8 + f);
            atk |= bit;
            if (occ & bit) break;
            r += DR[d];
            f += DF[d];
        }
    }
    return atk;
}

static void init_tables(Tables *t) {
    for (int f = 0; f < 8; ++f) {
        for (int occ6 = 0; occ6 < 64; ++occ6) {
            int full = occ6 << 1;
            uint8_t atk = 0;
            for (int x = f + 1; x < 8; ++x) {
                atk |= (uint8_t)(1u << x);
                if (full & (1 << x)) break;
            }
            for (int x = f - 1; x >= 0; --x) {
                atk |= (uint8_t)(1u << x);
                if (full & (1 << x)) break;
            }
            t->first_rank[f * 64 + occ6] = atk;
        }
    }
    for (int r = 0; r < 8; ++r) {
        for (int occ6 = 0; occ6 < 64; ++occ6) {
            uint8_t pat = t->first_rank[r * 64 + occ6];
            uint64_t bb = 0;
            for (int k = 0; k < 8; ++k) {
                if (pat & (1u << k)) bb |= 1ULL << (k * 8);
            }
            t->a_file[r * 64 + occ6] = bb;
        }
    }
    static const int NDR[8] = {-2, -2, -1, -1, 1, 1, 2, 2};
    static const int NDF[8] = {-1, 1, -2, 2, -2, 2, -1, 1};
    static const int KDR[8] = {-1, -1, -1, 0, 0, 1, 1, 1};
    static const int KDF[8] = {-1, 0, 1, -1, 1, -1, 0, 1};
    for (int sq = 0; sq < 64; ++sq) {
        int r = sq >> 3, f = sq & 7;
        uint64_t dm = 0, am = 0, nm = 0, km = 0, wp = 0, bp = 0;
        for (int q = 0; q < 64; ++q) {
            if (q == sq) continue;
            int qr = q >> 3, qf = q & 7;
            if (qr - qf == r - f) dm |= 1ULL << q;
            if (qr + qf == r + f) am |= 1ULL << q;
        }
        for (int d = 0; d < 8; ++d) {
            int nr = r + NDR[d], nf = f + NDF[d];
            if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) nm |= 1ULL << (nr * 8 + nf);
            int kr = r + KDR[d], kf = f + KDF[d];
            if (kr >= 0 && kr < 8 && kf >= 0 && kf < 8) km |= 1ULL << (kr * 8 + kf);
        }
        if (r < 7 && f > 0) wp |= 1ULL << ((r + 1) * 8 + (f - 1));
        if (r < 7 && f < 7) wp |= 1ULL << ((r + 1) * 8 + (f + 1));
        if (r > 0 && f > 0) bp |= 1ULL << ((r - 1) * 8 + (f - 1));
        if (r > 0 && f < 7) bp |= 1ULL << ((r - 1) * 8 + (f + 1));
        t->diag_mask[sq] = dm;
        t->anti_mask[sq] = am;
        t->knight[sq] = nm;
        t->king[sq] = km;
        t->wpawn_cap[sq] = wp;
        t->bpawn_cap[sq] = bp;
    }
    int ok = 1;
    uint64_t h = 14695981039346656037ULL;
    for (int sq = 0; sq < 64; ++sq) {
        int r = sq >> 3, f = sq & 7;
        for (int s = 0; s < 64; ++s) {
            uint64_t rocc = ((uint64_t)s << (r * 8 + 1));
            for (int k = 0; k < 6; ++k) {
                if (s & (1 << k)) rocc |= 1ULL << ((k + 1) * 8 + f);
            }
            uint64_t ra = rook_attacks(t, sq, rocc);
            if (ra != ray_slider_ref(sq, rocc, 0)) ok = 0;
            uint64_t bocc = ((((uint64_t)s << 1) * 0x0101010101010101ULL) & (t->diag_mask[sq] | t->anti_mask[sq]));
            uint64_t ba = bishop_attacks(t, sq, bocc);
            if (ba != ray_slider_ref(sq, bocc, 1)) ok = 0;
            h = fnv_u64(fnv_u64(h, ra), ba);
        }
    }
    t->table_ok = ok;
    t->table_fnv64 = h;
}

static inline int is_sq_attacked(const Board *b, const Tables *t, int sq, int by_side) {
    uint64_t occ = b->occ[2];
    if (by_side == 0) {
        if (t->bpawn_cap[sq] & b->bb[WP]) return 1;
        if (t->knight[sq] & b->bb[WN]) return 1;
        if (t->king[sq] & b->bb[WK]) return 1;
        if (bishop_attacks(t, sq, occ) & (b->bb[WB] | b->bb[WQ])) return 1;
        if (rook_attacks(t, sq, occ) & (b->bb[WR] | b->bb[WQ])) return 1;
    } else {
        if (t->wpawn_cap[sq] & b->bb[BP]) return 1;
        if (t->knight[sq] & b->bb[BN]) return 1;
        if (t->king[sq] & b->bb[BK]) return 1;
        if (bishop_attacks(t, sq, occ) & (b->bb[BB] | b->bb[BQ])) return 1;
        if (rook_attacks(t, sq, occ) & (b->bb[BR] | b->bb[BQ])) return 1;
    }
    return 0;
}

static inline int enc_mv(int fr, int to, int pr, int fl, int pc) {
    return fr | (to << 6) | (pr << 12) | (fl << 15) | (pc << 18);
}

static int gen_pseudo(const Board *b, const Tables *t, int *mvs) {
    int n = 0;
    int us = b->side;
    int them = 1 - us;
    uint64_t own = b->occ[us];
    uint64_t opp = b->occ[them];
    uint64_t occ = b->occ[2];
    int p_off = us * 6;

    /* Pawns */
    uint64_t pawns = b->bb[p_off];
    while (pawns) {
        int fr = pop_lsb(&pawns);
        int r = fr >> 3;
        int to1 = us == 0 ? fr + 8 : fr - 8;
        int is_promo = (us == 0 && r == 6) || (us == 1 && r == 1);
        if (!(occ & (1ULL << to1))) {
            if (is_promo) {
                for (int pr = 4; pr >= 1; --pr) mvs[n++] = enc_mv(fr, to1, pr, FL_QUIET, p_off);
            } else {
                mvs[n++] = enc_mv(fr, to1, 0, FL_QUIET, p_off);
                if ((us == 0 && r == 1) || (us == 1 && r == 6)) {
                    int to2 = us == 0 ? fr + 16 : fr - 16;
                    if (!(occ & (1ULL << to2))) mvs[n++] = enc_mv(fr, to2, 0, FL_DPUSH, p_off);
                }
            }
        }
        uint64_t caps = (us == 0 ? t->wpawn_cap[fr] : t->bpawn_cap[fr]) & opp;
        while (caps) {
            int to = pop_lsb(&caps);
            if (is_promo) {
                for (int pr = 4; pr >= 1; --pr) mvs[n++] = enc_mv(fr, to, pr, FL_CAP, p_off);
            } else {
                mvs[n++] = enc_mv(fr, to, 0, FL_CAP, p_off);
            }
        }
        if (b->ep >= 0) {
            uint64_t ep_atk = (us == 0 ? t->wpawn_cap[fr] : t->bpawn_cap[fr]) & (1ULL << b->ep);
            if (ep_atk) mvs[n++] = enc_mv(fr, b->ep, 0, FL_EP, p_off);
        }
    }

    /* Knights */
    uint64_t kn = b->bb[p_off + 1];
    while (kn) {
        int fr = pop_lsb(&kn);
        uint64_t atk = t->knight[fr] & ~own;
        while (atk) {
            int to = pop_lsb(&atk);
            int fl = (opp & (1ULL << to)) ? FL_CAP : FL_QUIET;
            mvs[n++] = enc_mv(fr, to, 0, fl, p_off + 1);
        }
    }

    /* Bishops */
    uint64_t bi = b->bb[p_off + 2];
    while (bi) {
        int fr = pop_lsb(&bi);
        uint64_t atk = bishop_attacks(t, fr, occ) & ~own;
        while (atk) {
            int to = pop_lsb(&atk);
            int fl = (opp & (1ULL << to)) ? FL_CAP : FL_QUIET;
            mvs[n++] = enc_mv(fr, to, 0, fl, p_off + 2);
        }
    }

    /* Rooks */
    uint64_t rk = b->bb[p_off + 3];
    while (rk) {
        int fr = pop_lsb(&rk);
        uint64_t atk = rook_attacks(t, fr, occ) & ~own;
        while (atk) {
            int to = pop_lsb(&atk);
            int fl = (opp & (1ULL << to)) ? FL_CAP : FL_QUIET;
            mvs[n++] = enc_mv(fr, to, 0, fl, p_off + 3);
        }
    }

    /* Queens */
    uint64_t qn = b->bb[p_off + 4];
    while (qn) {
        int fr = pop_lsb(&qn);
        uint64_t atk = (bishop_attacks(t, fr, occ) | rook_attacks(t, fr, occ)) & ~own;
        while (atk) {
            int to = pop_lsb(&atk);
            int fl = (opp & (1ULL << to)) ? FL_CAP : FL_QUIET;
            mvs[n++] = enc_mv(fr, to, 0, fl, p_off + 4);
        }
    }

    /* King + Castling */
    int ksq = us == 0 ? b->wk : b->bk;
    uint64_t kat = t->king[ksq] & ~own;
    while (kat) {
        int to = pop_lsb(&kat);
        int fl = (opp & (1ULL << to)) ? FL_CAP : FL_QUIET;
        mvs[n++] = enc_mv(ksq, to, 0, fl, p_off + 5);
    }
    if (us == 0) {
        if ((b->castle & 1) && !(occ & ((1ULL << 5) | (1ULL << 6)))
            && !is_sq_attacked(b, t, 4, 1) && !is_sq_attacked(b, t, 5, 1) && !is_sq_attacked(b, t, 6, 1)) {
            mvs[n++] = enc_mv(4, 6, 0, FL_CK, WK);
        }
        if ((b->castle & 2) && !(occ & ((1ULL << 1) | (1ULL << 2) | (1ULL << 3)))
            && !is_sq_attacked(b, t, 4, 1) && !is_sq_attacked(b, t, 3, 1) && !is_sq_attacked(b, t, 2, 1)) {
            mvs[n++] = enc_mv(4, 2, 0, FL_CQ, WK);
        }
    } else {
        if ((b->castle & 4) && !(occ & ((1ULL << 61) | (1ULL << 62)))
            && !is_sq_attacked(b, t, 60, 0) && !is_sq_attacked(b, t, 61, 0) && !is_sq_attacked(b, t, 62, 0)) {
            mvs[n++] = enc_mv(60, 62, 0, FL_CK, BK);
        }
        if ((b->castle & 8) && !(occ & ((1ULL << 57) | (1ULL << 58) | (1ULL << 59)))
            && !is_sq_attacked(b, t, 60, 0) && !is_sq_attacked(b, t, 59, 0) && !is_sq_attacked(b, t, 58, 0)) {
            mvs[n++] = enc_mv(60, 58, 0, FL_CQ, BK);
        }
    }
    return n;
}

typedef struct {
    int cap;
    int castle;
    int ep;
    int wk;
    int bk;
} Undo;

static inline void toggle_piece(Board *b, int pc, int sq) {
    uint64_t bit = 1ULL << sq;
    int side = pc >= 6 ? 1 : 0;
    b->bb[pc] ^= bit;
    b->occ[side] ^= bit;
    b->occ[2] ^= bit;
}

static void make_move(Board *b, int mv, Undo *u) {
    int fr = mv & 63;
    int to = (mv >> 6) & 63;
    int pr = (mv >> 12) & 7;
    int fl = (mv >> 15) & 7;
    int pc = (mv >> 18) & 15;
    int us = b->side;

    u->castle = b->castle;
    u->ep = b->ep;
    u->wk = b->wk;
    u->bk = b->bk;
    u->cap = EMPTY;

    toggle_piece(b, pc, fr);
    b->mail[fr] = EMPTY;

    if (fl == FL_CAP) {
        int cap = b->mail[to];
        u->cap = cap;
        toggle_piece(b, cap, to);
    } else if (fl == FL_EP) {
        int cap_sq = us == 0 ? to - 8 : to + 8;
        int cap = b->mail[cap_sq];
        u->cap = cap;
        toggle_piece(b, cap, cap_sq);
        b->mail[cap_sq] = EMPTY;
    }

    int placed = pr ? (us * 6 + pr) : pc;
    toggle_piece(b, placed, to);
    b->mail[to] = (int8_t)placed;

    if (fl == FL_CK) {
        int rfr = us == 0 ? 7 : 63;
        int rto = us == 0 ? 5 : 61;
        int rpc = us == 0 ? WR : BR;
        toggle_piece(b, rpc, rfr);
        toggle_piece(b, rpc, rto);
        b->mail[rfr] = EMPTY;
        b->mail[rto] = (int8_t)rpc;
    } else if (fl == FL_CQ) {
        int rfr = us == 0 ? 0 : 56;
        int rto = us == 0 ? 3 : 59;
        int rpc = us == 0 ? WR : BR;
        toggle_piece(b, rpc, rfr);
        toggle_piece(b, rpc, rto);
        b->mail[rfr] = EMPTY;
        b->mail[rto] = (int8_t)rpc;
    }

    if (pc == WK) b->wk = to;
    if (pc == BK) b->bk = to;
    b->castle &= CASTLE_MASK[fr] & CASTLE_MASK[to];
    b->ep = (fl == FL_DPUSH) ? (us == 0 ? fr + 8 : fr - 8) : -1;
    b->side = 1 - us;
}

static void unmake_move(Board *b, int mv, const Undo *u) {
    int fr = mv & 63;
    int to = (mv >> 6) & 63;
    int pr = (mv >> 12) & 7;
    int fl = (mv >> 15) & 7;
    int pc = (mv >> 18) & 15;
    int us = 1 - b->side;

    b->side = us;
    b->castle = u->castle;
    b->ep = u->ep;
    b->wk = u->wk;
    b->bk = u->bk;

    int placed = pr ? (us * 6 + pr) : pc;
    toggle_piece(b, placed, to);
    toggle_piece(b, pc, fr);
    b->mail[fr] = (int8_t)pc;
    b->mail[to] = EMPTY;

    if (fl == FL_CAP) {
        toggle_piece(b, u->cap, to);
        b->mail[to] = (int8_t)u->cap;
    } else if (fl == FL_EP) {
        int cap_sq = us == 0 ? to - 8 : to + 8;
        toggle_piece(b, u->cap, cap_sq);
        b->mail[cap_sq] = (int8_t)u->cap;
    } else if (fl == FL_CK) {
        int rfr = us == 0 ? 7 : 63;
        int rto = us == 0 ? 5 : 61;
        int rpc = us == 0 ? WR : BR;
        toggle_piece(b, rpc, rto);
        toggle_piece(b, rpc, rfr);
        b->mail[rto] = EMPTY;
        b->mail[rfr] = (int8_t)rpc;
    } else if (fl == FL_CQ) {
        int rfr = us == 0 ? 0 : 56;
        int rto = us == 0 ? 3 : 59;
        int rpc = us == 0 ? WR : BR;
        toggle_piece(b, rpc, rto);
        toggle_piece(b, rpc, rfr);
        b->mail[rto] = EMPTY;
        b->mail[rfr] = (int8_t)rpc;
    }
}

static void perft(Board *b, const Tables *t, int depth, Stats *st) {
    int mvs[256];
    int n = gen_pseudo(b, t, mvs);
    int us = b->side;
    int them = 1 - us;
    for (int i = 0; i < n; ++i) {
        int mv = mvs[i];
        Undo u;
        make_move(b, mv, &u);
        int ksq = us == 0 ? b->wk : b->bk;
        if (!is_sq_attacked(b, t, ksq, them)) {
            if (depth == 1) {
                int pr = (mv >> 12) & 7;
                int fl = (mv >> 15) & 7;
                st->nodes += 1;
                if (fl == FL_CAP || fl == FL_EP) st->captures += 1;
                if (fl == FL_EP) st->ep += 1;
                if (fl == FL_CK || fl == FL_CQ) st->castles += 1;
                if (pr != 0) st->promos += 1;
            } else {
                perft(b, t, depth - 1, st);
            }
        }
        unmake_move(b, mv, &u);
    }
}

static void load_fen(Board *b, const char *fen) {
    for (int i = 0; i < 12; ++i) b->bb[i] = 0;
    b->occ[0] = b->occ[1] = b->occ[2] = 0;
    for (int i = 0; i < 64; ++i) b->mail[i] = EMPTY;
    b->side = 0;
    b->castle = 0;
    b->ep = -1;
    b->wk = 4;
    b->bk = 60;

    int r = 7, f = 0;
    const char *p = fen;
    while (*p && *p != ' ') {
        char c = *p++;
        if (c == '/') {
            r -= 1;
            f = 0;
        } else if (c >= '1' && c <= '8') {
            f += c - '0';
        } else {
            int pc = EMPTY;
            if (c == 'P') pc = WP;
            else if (c == 'N') pc = WN;
            else if (c == 'B') pc = WB;
            else if (c == 'R') pc = WR;
            else if (c == 'Q') pc = WQ;
            else if (c == 'K') pc = WK;
            else if (c == 'p') pc = BP;
            else if (c == 'n') pc = BN;
            else if (c == 'b') pc = BB;
            else if (c == 'r') pc = BR;
            else if (c == 'q') pc = BQ;
            else if (c == 'k') pc = BK;
            if (pc != EMPTY) {
                int sq = r * 8 + f;
                toggle_piece(b, pc, sq);
                b->mail[sq] = (int8_t)pc;
                if (pc == WK) b->wk = sq;
                if (pc == BK) b->bk = sq;
                f += 1;
            }
        }
    }
    if (*p == ' ') ++p;
    if (*p == 'b') b->side = 1;
    while (*p && *p != ' ') ++p;
    if (*p == ' ') ++p;
    while (*p && *p != ' ') {
        if (*p == 'K') b->castle |= 1;
        else if (*p == 'Q') b->castle |= 2;
        else if (*p == 'k') b->castle |= 4;
        else if (*p == 'q') b->castle |= 8;
        ++p;
    }
    if (*p == ' ') ++p;
    if (*p >= 'a' && *p <= 'h' && p[1] >= '1' && p[1] <= '8') {
        b->ep = (p[1] - '1') * 8 + (*p - 'a');
    }
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        int arg_idx = 1;
        if (argv[1][0] == '-' && argv[1][1] == '-' && argc > 2) arg_idx = 2;
        long v = strtol(argv[arg_idx], NULL, 10);
        if (v > 0 && v <= 1000) scale = (int)v;
    }

    static const char *FENS[2] = {
        "rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR w KQkq - 0 1",
        "r3k2r/p1ppqpb1/bn2pnp1/3PN3/1p2P3/2N2Q1p/PPPBBPPP/R3K2R w KQkq - 0 1"
    };
    static const char *NAMES[2] = {"startpos", "kiwipete"};
    static const int64_t EXPECT[2][4] = {
        {20, 400, 8902, 197281},
        {48, 2039, 97862, 4085603}
    };

    Tables t;
    init_tables(&t);

    int ok = t.table_ok;
    int64_t total_nodes = 0;
    int64_t total_caps = 0;
    int64_t total_ep = 0;
    int64_t total_castles = 0;
    int64_t total_promos = 0;
    uint64_t fnv = t.table_fnv64;
    Stats last[2][4];

    for (int it = 0; it < scale; ++it) {
        for (int p = 0; p < 2; ++p) {
            Board b;
            load_fen(&b, FENS[p]);
            for (int d = 1; d <= 4; ++d) {
                Stats st = {0, 0, 0, 0, 0};
                perft(&b, &t, d, &st);
                if (st.nodes != EXPECT[p][d - 1]) ok = 0;
                total_nodes += st.nodes;
                total_caps += st.captures;
                total_ep += st.ep;
                total_castles += st.castles;
                total_promos += st.promos;
                fnv = fnv_u64(fnv, (uint64_t)st.nodes);
                fnv = fnv_u64(fnv, (uint64_t)st.captures);
                fnv = fnv_u64(fnv, (uint64_t)st.ep);
                fnv = fnv_u64(fnv, (uint64_t)st.castles);
                fnv = fnv_u64(fnv, (uint64_t)st.promos);
                last[p][d - 1] = st;
            }
        }
    }

    printf("chess_magic_bitboard_movegen scale=%d table_ok=%d table_fnv64=%016llx\n",
           scale, t.table_ok, (unsigned long long)t.table_fnv64);
    for (int p = 0; p < 2; ++p) {
        printf("%s d1=%lld d2=%lld d3=%lld d4=%lld caps=%lld ep=%lld castles=%lld promos=%lld\n",
               NAMES[p],
               (long long)last[p][0].nodes, (long long)last[p][1].nodes,
               (long long)last[p][2].nodes, (long long)last[p][3].nodes,
               (long long)last[p][3].captures, (long long)last[p][3].ep,
               (long long)last[p][3].castles, (long long)last[p][3].promos);
    }
    printf("summary total_nodes=%lld caps=%lld ep=%lld castles=%lld promos=%lld check=%s fnv64=%016llx\n",
           (long long)total_nodes, (long long)total_caps, (long long)total_ep,
           (long long)total_castles, (long long)total_promos,
           ok ? "PASS" : "FAIL", (unsigned long long)fnv);
    return ok ? 0 : 1;
}
