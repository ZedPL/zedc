/*
 * Chess Alpha-Beta Search with Zobrist Transposition Table, Killer/History
 * Move Ordering, Quiescence Search, and Incremental Quantized NNUE Accumulator.
 *
 * Bit-exact C99 reference paired with chess_nnue_ab_transposition.zed.
 * Compiles cleanly with:
 *   gcc -std=c99 -O3 -ffp-contract=off -Wall -Wextra -Werror \
 *       chess_nnue_ab_transposition.c -lm -o chess_nnue_ab_transposition_c
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    EMPTY = 0,
    WP = 1, WN = 2, WB = 3, WR = 4, WQ = 5, WK = 6,
    BP = 7, BN = 8, BB = 9, BR = 10, BQ = 11, BK = 12
};

enum {
    SIDE_W = 0,
    SIDE_B = 1
};

enum {
    TT_SIZE = 4096,
    TT_MASK = 4095,
    TT_STRIDE = 6,
    TT_NONE = 0,
    TT_EXACT = 1,
    TT_LOWER = 2,
    TT_UPPER = 3
};

enum {
    NNUE_H = 16,
    NNUE_FEAT = 768,
    NNUE_QA = 255,
    NNUE_OUT_BIAS = 12
};

enum {
    MAX_PLY = 32,
    MOVE_STRIDE = 128,
    MAX_DEPTH = 4,
    MAX_QPLY = 4,
    INF_SCORE = 35000,
    MATE_SCORE = 30000,
    NUM_POS = 8
};

enum {
    ST_NODES = 0,
    ST_QNODES = 1,
    ST_TT_HITS = 2,
    ST_TT_CUTS = 3,
    ST_BETA_CUTS = 4,
    ST_KILLER_HITS = 5,
    ST_NNUE_UPDATES = 6,
    ST_LEN = 8
};

static const int64_t M32 = 4294967295LL;

static const int64_t PIECE_VAL[13] = {
    0, 100, 320, 330, 500, 900, 20000,
    100, 320, 330, 500, 900, 20000
};

static const int64_t KNIGHT_DR[8] = { -2, -2, -1, -1, 1, 1, 2, 2 };
static const int64_t KNIGHT_DF[8] = { -1, 1, -2, 2, -2, 2, -1, 1 };
static const int64_t KING_DR[8] = { -1, -1, -1, 0, 0, 1, 1, 1 };
static const int64_t KING_DF[8] = { -1, 0, 1, -1, 1, -1, 0, 1 };
static const int64_t BISHOP_DR[4] = { -1, -1, 1, 1 };
static const int64_t BISHOP_DF[4] = { -1, 1, -1, 1 };
static const int64_t ROOK_DR[4] = { -1, 1, 0, 0 };
static const int64_t ROOK_DF[4] = { 0, 0, -1, 1 };

typedef struct {
    int64_t hi;
    int64_t lo;
} U64;

typedef struct {
    int64_t zob_hi[769];
    int64_t zob_lo[769];
    int64_t ft_w[NNUE_FEAT * NNUE_H];
    int64_t ft_b[NNUE_H];
    int64_t out_w[NNUE_H * 2];
} Tables;

typedef struct {
    int64_t board[64];
    int64_t acc[NNUE_H * 2];
    int64_t tt[TT_SIZE * TT_STRIDE];
    int64_t killers[MAX_PLY * 2];
    int64_t history[2 * 64 * 64];
    int64_t mbuf[MAX_PLY * MOVE_STRIDE];
    int64_t sbuf[MAX_PLY * MOVE_STRIDE];
    int64_t stats[ST_LEN];
    int64_t side;
    int64_t wk_sq;
    int64_t bk_sq;
    int64_t zob_hi;
    int64_t zob_lo;
    int64_t best_mv;
} SearchState;

static int64_t div_trunc_pow2(int64_t x, int64_t sh) {
    if (x >= 0) {
        return x >> sh;
    }
    return -((-x) >> sh);
}

static int64_t clamp_i64(int64_t v, int64_t lo, int64_t hi) {
    if (v < lo) return lo;
    if (v > hi) return hi;
    return v;
}

static int64_t piece_side(int64_t p) {
    if (p >= WP && p <= WK) return SIDE_W;
    if (p >= BP && p <= BK) return SIDE_B;
    return -1;
}

static int64_t flip_piece(int64_t p) {
    if (p >= WP && p <= WK) return p + 6;
    return p - 6;
}

static int64_t enc_move(int64_t from, int64_t to, int64_t cap, int64_t promo) {
    return from + (to << 6) + (cap << 12) + (promo << 16);
}

static int64_t mv_from(int64_t mv) { return mv & 63; }
static int64_t mv_to(int64_t mv) { return (mv >> 6) & 63; }
static int64_t mv_cap(int64_t mv) { return (mv >> 12) & 15; }
static int64_t mv_promo(int64_t mv) { return (mv >> 16) & 15; }

static U64 fnv_i64(U64 h, int64_t v) {
    int64_t hi = h.hi;
    int64_t lo = h.lo;
    for (int64_t k = 0; k < 8; k++) {
        int64_t b = (v >> (k * 8)) & 255;
        int64_t x = lo ^ b;
        int64_t p = x * 435;
        int64_t n_hi = (hi * 435 + (p >> 32) + ((x & 16777215) * 256)) & M32;
        int64_t n_lo = p & M32;
        hi = n_hi;
        lo = n_lo;
    }
    U64 out;
    out.hi = hi;
    out.lo = lo;
    return out;
}

static int64_t lcg_next(int64_t s) {
    return (s * 1664525LL + 1013904223LL) & M32;
}

static int64_t pst_bonus(int64_t ptype, int64_t sq) {
    int64_t r = sq >> 3;
    int64_t f = sq & 7;
    int64_t cd_r = r < 4 ? (3 - r) : (r - 4);
    int64_t cd_f = f < 4 ? (3 - f) : (f - 4);
    int64_t center = 6 - cd_r - cd_f;
    if (ptype == 1) return r * 4 + center;
    if (ptype == 2) return center * 5;
    if (ptype == 3) return center * 3;
    if (ptype == 4) return (r == 6 ? 12 : 0) + center;
    if (ptype == 5) return center * 2;
    return -center * 3;
}

static void init_tables(Tables *t) {
    int64_t rng = 305419896LL;
    for (int64_t i = 0; i < 769; i++) {
        rng = lcg_next(rng);
        t->zob_hi[i] = rng;
        rng = lcg_next(rng);
        t->zob_lo[i] = rng;
    }
    for (int64_t h = 0; h < NNUE_H; h++) {
        t->ft_b[h] = (h == 0) ? 128 : (64 + (h & 7) * 4);
    }
    t->out_w[0] = 32;
    t->out_w[NNUE_H] = -32;
    for (int64_t h = 1; h < NNUE_H; h++) {
        rng = lcg_next(rng);
        int64_t w0 = ((rng >> 16) & 31) - 15;
        rng = lcg_next(rng);
        int64_t w1 = ((rng >> 16) & 31) - 15;
        t->out_w[h] = w0;
        t->out_w[NNUE_H + h] = w1;
    }
    for (int64_t p = 1; p <= 12; p++) {
        int64_t is_w = (p <= 6) ? 1 : 0;
        int64_t ptype = is_w ? p : (p - 6);
        int64_t base_val = (ptype == 6) ? 0 : (PIECE_VAL[ptype] >> 4);
        for (int64_t sq = 0; sq < 64; sq++) {
            int64_t feat = (p - 1) * 64 + sq;
            int64_t eff_sq = is_w ? sq : (sq ^ 56);
            int64_t pb = pst_bonus(ptype, eff_sq);
            int64_t sgn = is_w ? 1 : -1;
            t->ft_w[feat * NNUE_H + 0] = sgn * (base_val + div_trunc_pow2(pb, 2));
            for (int64_t h = 1; h < NNUE_H; h++) {
                rng = lcg_next(rng);
                int64_t d = ((rng >> 16) & 31) - 16;
                t->ft_w[feat * NNUE_H + h] = d + (sgn * div_trunc_pow2(pb, 3));
            }
        }
    }
}

static void nnue_update_piece(SearchState *st, const Tables *t, int64_t p, int64_t sq, int64_t sign) {
    if (p == EMPTY) return;
    int64_t fw = (p - 1) * 64 + sq;
    int64_t fb = (flip_piece(p) - 1) * 64 + (sq ^ 56);
    int64_t base_w = fw * NNUE_H;
    int64_t base_b = fb * NNUE_H;
    for (int64_t h = 0; h < NNUE_H; h++) {
        st->acc[h] += sign * t->ft_w[base_w + h];
        st->acc[NNUE_H + h] += sign * t->ft_w[base_b + h];
    }
    st->stats[ST_NNUE_UPDATES] += 1;
}

static void nnue_refresh(SearchState *st, const Tables *t) {
    for (int64_t h = 0; h < NNUE_H; h++) {
        st->acc[h] = t->ft_b[h];
        st->acc[NNUE_H + h] = t->ft_b[h];
    }
    for (int64_t sq = 0; sq < 64; sq++) {
        int64_t p = st->board[sq];
        if (p != EMPTY) {
            int64_t fw = (p - 1) * 64 + sq;
            int64_t fb = (flip_piece(p) - 1) * 64 + (sq ^ 56);
            for (int64_t h = 0; h < NNUE_H; h++) {
                st->acc[h] += t->ft_w[fw * NNUE_H + h];
                st->acc[NNUE_H + h] += t->ft_w[fb * NNUE_H + h];
            }
        }
    }
}

static int64_t nnue_verify_sync(const SearchState *st, const Tables *t) {
    int64_t ref[NNUE_H * 2];
    for (int64_t h = 0; h < NNUE_H; h++) {
        ref[h] = t->ft_b[h];
        ref[NNUE_H + h] = t->ft_b[h];
    }
    for (int64_t sq = 0; sq < 64; sq++) {
        int64_t p = st->board[sq];
        if (p != EMPTY) {
            int64_t fw = (p - 1) * 64 + sq;
            int64_t fb = (flip_piece(p) - 1) * 64 + (sq ^ 56);
            for (int64_t h = 0; h < NNUE_H; h++) {
                ref[h] += t->ft_w[fw * NNUE_H + h];
                ref[NNUE_H + h] += t->ft_w[fb * NNUE_H + h];
            }
        }
    }
    for (int64_t i = 0; i < NNUE_H * 2; i++) {
        if (ref[i] != st->acc[i]) return 0;
    }
    return 1;
}

static int64_t nnue_eval(const SearchState *st, const Tables *t) {
    int64_t stm_off = (st->side == SIDE_W) ? 0 : NNUE_H;
    int64_t opp_off = (st->side == SIDE_W) ? NNUE_H : 0;
    int64_t sum = 0;
    for (int64_t h = 0; h < NNUE_H; h++) {
        int64_t vs = clamp_i64(st->acc[stm_off + h], 0, NNUE_QA);
        int64_t vo = clamp_i64(st->acc[opp_off + h], 0, NNUE_QA);
        int64_t as = (vs * vs) >> 8;
        int64_t ao = (vo * vo) >> 8;
        sum += as * t->out_w[h] + ao * t->out_w[NNUE_H + h];
    }
    int64_t raw = div_trunc_pow2(sum, 4) + NNUE_OUT_BIAS;
    return clamp_i64(raw, -15000, 15000);
}

static int64_t is_sq_attacked(const int64_t *board, int64_t sq, int64_t by_side) {
    int64_t r = sq >> 3;
    int64_t f = sq & 7;
    int64_t pawn = (by_side == SIDE_W) ? WP : BP;
    int64_t pr = (by_side == SIDE_W) ? (r - 1) : (r + 1);
    if (pr >= 0 && pr < 8) {
        if (f > 0 && board[(pr << 3) + (f - 1)] == pawn) return 1;
        if (f < 7 && board[(pr << 3) + (f + 1)] == pawn) return 1;
    }
    int64_t knight = (by_side == SIDE_W) ? WN : BN;
    for (int64_t i = 0; i < 8; i++) {
        int64_t nr = r + KNIGHT_DR[i];
        int64_t nf = f + KNIGHT_DF[i];
        if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
            if (board[(nr << 3) + nf] == knight) return 1;
        }
    }
    int64_t king = (by_side == SIDE_W) ? WK : BK;
    for (int64_t i = 0; i < 8; i++) {
        int64_t kr = r + KING_DR[i];
        int64_t kf = f + KING_DF[i];
        if (kr >= 0 && kr < 8 && kf >= 0 && kf < 8) {
            if (board[(kr << 3) + kf] == king) return 1;
        }
    }
    int64_t bishop = (by_side == SIDE_W) ? WB : BB;
    int64_t queen = (by_side == SIDE_W) ? WQ : BQ;
    for (int64_t d = 0; d < 4; d++) {
        int64_t cr = r + BISHOP_DR[d];
        int64_t cf = f + BISHOP_DF[d];
        while (cr >= 0 && cr < 8 && cf >= 0 && cf < 8) {
            int64_t p = board[(cr << 3) + cf];
            if (p != EMPTY) {
                if (p == bishop || p == queen) return 1;
                break;
            }
            cr += BISHOP_DR[d];
            cf += BISHOP_DF[d];
        }
    }
    int64_t rook = (by_side == SIDE_W) ? WR : BR;
    for (int64_t d = 0; d < 4; d++) {
        int64_t cr = r + ROOK_DR[d];
        int64_t cf = f + ROOK_DF[d];
        while (cr >= 0 && cr < 8 && cf >= 0 && cf < 8) {
            int64_t p = board[(cr << 3) + cf];
            if (p != EMPTY) {
                if (p == rook || p == queen) return 1;
                break;
            }
            cr += ROOK_DR[d];
            cf += ROOK_DF[d];
        }
    }
    return 0;
}

static int64_t gen_pawn_moves(SearchState *st, int64_t base, int64_t cnt, int64_t sq, int64_t caps_only) {
    int64_t r = sq >> 3;
    int64_t f = sq & 7;
    int64_t side = st->side;
    int64_t dir = (side == SIDE_W) ? 1 : -1;
    int64_t start_r = (side == SIDE_W) ? 1 : 6;
    int64_t promo_r = (side == SIDE_W) ? 7 : 0;
    int64_t promo_p = (side == SIDE_W) ? WQ : BQ;
    int64_t nr = r + dir;
    if (nr >= 0 && nr < 8) {
        int64_t fwd = (nr << 3) + f;
        if (st->board[fwd] == EMPTY) {
            if (nr == promo_r) {
                if (cnt < MOVE_STRIDE) {
                    st->mbuf[base + cnt] = enc_move(sq, fwd, EMPTY, promo_p);
                    cnt++;
                }
            } else if (!caps_only) {
                if (cnt < MOVE_STRIDE) {
                    st->mbuf[base + cnt] = enc_move(sq, fwd, EMPTY, 0);
                    cnt++;
                }
                if (r == start_r) {
                    int64_t fwd2 = ((r + dir * 2) << 3) + f;
                    if (st->board[fwd2] == EMPTY && cnt < MOVE_STRIDE) {
                        st->mbuf[base + cnt] = enc_move(sq, fwd2, EMPTY, 0);
                        cnt++;
                    }
                }
            }
        }
        for (int64_t df = -1; df <= 1; df += 2) {
            int64_t nf = f + df;
            if (nf >= 0 && nf < 8) {
                int64_t to = (nr << 3) + nf;
                int64_t cap = st->board[to];
                if (cap != EMPTY && piece_side(cap) != side && cnt < MOVE_STRIDE) {
                    int64_t pr = (nr == promo_r) ? promo_p : 0;
                    st->mbuf[base + cnt] = enc_move(sq, to, cap, pr);
                    cnt++;
                }
            }
        }
    }
    return cnt;
}

static int64_t gen_step_moves(
    SearchState *st,
    int64_t base,
    int64_t cnt,
    int64_t sq,
    const int64_t *dr,
    const int64_t *df,
    int64_t caps_only
) {
    int64_t r = sq >> 3;
    int64_t f = sq & 7;
    int64_t side = st->side;
    for (int64_t i = 0; i < 8; i++) {
        int64_t nr = r + dr[i];
        int64_t nf = f + df[i];
        if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
            int64_t to = (nr << 3) + nf;
            int64_t cap = st->board[to];
            if (cap == EMPTY) {
                if (!caps_only && cnt < MOVE_STRIDE) {
                    st->mbuf[base + cnt] = enc_move(sq, to, EMPTY, 0);
                    cnt++;
                }
            } else if (piece_side(cap) != side && cnt < MOVE_STRIDE) {
                st->mbuf[base + cnt] = enc_move(sq, to, cap, 0);
                cnt++;
            }
        }
    }
    return cnt;
}

static int64_t gen_slide_moves(
    SearchState *st,
    int64_t base,
    int64_t cnt,
    int64_t sq,
    const int64_t *dr,
    const int64_t *df,
    int64_t caps_only
) {
    int64_t r = sq >> 3;
    int64_t f = sq & 7;
    int64_t side = st->side;
    for (int64_t d = 0; d < 4; d++) {
        int64_t cr = r + dr[d];
        int64_t cf = f + df[d];
        while (cr >= 0 && cr < 8 && cf >= 0 && cf < 8) {
            int64_t to = (cr << 3) + cf;
            int64_t cap = st->board[to];
            if (cap == EMPTY) {
                if (!caps_only && cnt < MOVE_STRIDE) {
                    st->mbuf[base + cnt] = enc_move(sq, to, EMPTY, 0);
                    cnt++;
                }
            } else {
                if (piece_side(cap) != side && cnt < MOVE_STRIDE) {
                    st->mbuf[base + cnt] = enc_move(sq, to, cap, 0);
                    cnt++;
                }
                break;
            }
            cr += dr[d];
            cf += df[d];
        }
    }
    return cnt;
}

static int64_t gen_moves(SearchState *st, int64_t ply, int64_t caps_only) {
    int64_t base = ply * MOVE_STRIDE;
    int64_t cnt = 0;
    int64_t side = st->side;
    for (int64_t sq = 0; sq < 64; sq++) {
        int64_t p = st->board[sq];
        if (p == EMPTY || piece_side(p) != side) continue;
        int64_t pt = (p <= 6) ? p : (p - 6);
        if (pt == 1) {
            cnt = gen_pawn_moves(st, base, cnt, sq, caps_only);
        } else if (pt == 2) {
            cnt = gen_step_moves(st, base, cnt, sq, KNIGHT_DR, KNIGHT_DF, caps_only);
        } else if (pt == 3) {
            cnt = gen_slide_moves(st, base, cnt, sq, BISHOP_DR, BISHOP_DF, caps_only);
        } else if (pt == 4) {
            cnt = gen_slide_moves(st, base, cnt, sq, ROOK_DR, ROOK_DF, caps_only);
        } else if (pt == 5) {
            cnt = gen_slide_moves(st, base, cnt, sq, BISHOP_DR, BISHOP_DF, caps_only);
            cnt = gen_slide_moves(st, base, cnt, sq, ROOK_DR, ROOK_DF, caps_only);
        } else {
            cnt = gen_step_moves(st, base, cnt, sq, KING_DR, KING_DF, caps_only);
        }
    }
    return cnt;
}

static int64_t make_move(SearchState *st, const Tables *t, int64_t mv) {
    int64_t from = mv_from(mv);
    int64_t to = mv_to(mv);
    int64_t cap = mv_cap(mv);
    int64_t promo = mv_promo(mv);
    int64_t p = st->board[from];
    int64_t placed = (promo != 0) ? promo : p;
    int64_t idx_from = (p - 1) * 64 + from;
    int64_t idx_to = (placed - 1) * 64 + to;

    st->zob_hi ^= t->zob_hi[idx_from] ^ t->zob_hi[idx_to] ^ t->zob_hi[768];
    st->zob_lo ^= t->zob_lo[idx_from] ^ t->zob_lo[idx_to] ^ t->zob_lo[768];
    if (cap != EMPTY) {
        int64_t idx_cap = (cap - 1) * 64 + to;
        st->zob_hi ^= t->zob_hi[idx_cap];
        st->zob_lo ^= t->zob_lo[idx_cap];
        nnue_update_piece(st, t, cap, to, -1);
    }
    nnue_update_piece(st, t, p, from, -1);
    nnue_update_piece(st, t, placed, to, 1);

    st->board[from] = EMPTY;
    st->board[to] = placed;
    if (p == WK) st->wk_sq = to;
    if (p == BK) st->bk_sq = to;

    int64_t mover = st->side;
    st->side = 1 - mover;
    int64_t own_king = (mover == SIDE_W) ? st->wk_sq : st->bk_sq;
    if (is_sq_attacked(st->board, own_king, st->side)) {
        return 0;
    }
    return 1;
}

static void unmake_move(SearchState *st, const Tables *t, int64_t mv) {
    int64_t from = mv_from(mv);
    int64_t to = mv_to(mv);
    int64_t cap = mv_cap(mv);
    int64_t promo = mv_promo(mv);
    int64_t mover = 1 - st->side;
    int64_t placed = st->board[to];
    int64_t orig = (promo != 0) ? ((mover == SIDE_W) ? WP : BP) : placed;

    int64_t idx_from = (orig - 1) * 64 + from;
    int64_t idx_to = (placed - 1) * 64 + to;
    st->zob_hi ^= t->zob_hi[idx_from] ^ t->zob_hi[idx_to] ^ t->zob_hi[768];
    st->zob_lo ^= t->zob_lo[idx_from] ^ t->zob_lo[idx_to] ^ t->zob_lo[768];

    nnue_update_piece(st, t, placed, to, -1);
    nnue_update_piece(st, t, orig, from, 1);
    if (cap != EMPTY) {
        int64_t idx_cap = (cap - 1) * 64 + to;
        st->zob_hi ^= t->zob_hi[idx_cap];
        st->zob_lo ^= t->zob_lo[idx_cap];
        nnue_update_piece(st, t, cap, to, 1);
    }

    st->board[from] = orig;
    st->board[to] = cap;
    if (orig == WK) st->wk_sq = from;
    if (orig == BK) st->bk_sq = from;
    st->side = mover;
}

static void score_moves(SearchState *st, int64_t ply, int64_t cnt, int64_t tt_mv) {
    int64_t base = ply * MOVE_STRIDE;
    int64_t k1 = st->killers[ply * 2];
    int64_t k2 = st->killers[ply * 2 + 1];
    int64_t h_base = st->side * 4096;
    for (int64_t i = 0; i < cnt; i++) {
        int64_t mv = st->mbuf[base + i];
        int64_t sc = 0;
        if (mv == tt_mv && tt_mv != 0) {
            sc = 1000000;
        } else {
            int64_t cap = mv_cap(mv);
            int64_t promo = mv_promo(mv);
            if (cap != EMPTY || promo != 0) {
                int64_t atk = st->board[mv_from(mv)];
                sc = 100000 + PIECE_VAL[cap] * 16 - PIECE_VAL[atk] + (promo != 0 ? 8000 : 0);
            } else if (mv == k1 && k1 != 0) {
                sc = 90000;
            } else if (mv == k2 && k2 != 0) {
                sc = 80000;
            } else {
                sc = st->history[h_base + mv_from(mv) * 64 + mv_to(mv)];
            }
        }
        st->sbuf[base + i] = sc;
    }
}

static void pick_best_move(SearchState *st, int64_t base, int64_t idx, int64_t cnt) {
    int64_t best_i = idx;
    int64_t best_s = st->sbuf[base + idx];
    for (int64_t j = idx + 1; j < cnt; j++) {
        int64_t s = st->sbuf[base + j];
        if (s > best_s) {
            best_s = s;
            best_i = j;
        }
    }
    if (best_i != idx) {
        int64_t tm = st->mbuf[base + idx];
        int64_t ts = st->sbuf[base + idx];
        st->mbuf[base + idx] = st->mbuf[base + best_i];
        st->sbuf[base + idx] = st->sbuf[base + best_i];
        st->mbuf[base + best_i] = tm;
        st->sbuf[base + best_i] = ts;
    }
}

static int64_t qsearch(SearchState *st, const Tables *t, int64_t alpha, int64_t beta, int64_t ply, int64_t qply) {
    st->stats[ST_QNODES] += 1;
    int64_t stand_pat = nnue_eval(st, t);
    if (stand_pat >= beta) return beta;
    if (stand_pat + 950 < alpha) return alpha;
    if (stand_pat > alpha) alpha = stand_pat;
    if (qply >= MAX_QPLY || ply >= MAX_PLY - 1) return alpha;

    int64_t cnt = gen_moves(st, ply, 1);
    score_moves(st, ply, cnt, 0);
    int64_t base = ply * MOVE_STRIDE;
    for (int64_t i = 0; i < cnt; i++) {
        pick_best_move(st, base, i, cnt);
        int64_t mv = st->mbuf[base + i];
        int64_t legal = make_move(st, t, mv);
        if (!legal) {
            unmake_move(st, t, mv);
            continue;
        }
        int64_t sc = -qsearch(st, t, -beta, -alpha, ply + 1, qply + 1);
        unmake_move(st, t, mv);
        if (sc >= beta) {
            st->stats[ST_BETA_CUTS] += 1;
            return beta;
        }
        if (sc > alpha) alpha = sc;
    }
    return alpha;
}

static int64_t alphabeta(
    SearchState *st,
    const Tables *t,
    int64_t depth,
    int64_t alpha,
    int64_t beta,
    int64_t ply
) {
    st->stats[ST_NODES] += 1;
    int64_t orig_alpha = alpha;
    int64_t tt_idx = (st->zob_lo & TT_MASK) * TT_STRIDE;
    int64_t tt_mv = 0;

    if (st->tt[tt_idx + 3] != TT_NONE
        && st->tt[tt_idx + 0] == st->zob_hi
        && st->tt[tt_idx + 1] == st->zob_lo) {
        st->stats[ST_TT_HITS] += 1;
        tt_mv = st->tt[tt_idx + 5];
        if (st->tt[tt_idx + 2] >= depth && ply > 0) {
            int64_t flag = st->tt[tt_idx + 3];
            int64_t sc = st->tt[tt_idx + 4];
            if (flag == TT_EXACT) {
                st->stats[ST_TT_CUTS] += 1;
                return sc;
            }
            if (flag == TT_LOWER && sc >= beta) {
                st->stats[ST_TT_CUTS] += 1;
                return sc;
            }
            if (flag == TT_UPPER && sc <= alpha) {
                st->stats[ST_TT_CUTS] += 1;
                return sc;
            }
        }
    }

    if (depth <= 0 || ply >= MAX_PLY - 1) {
        return qsearch(st, t, alpha, beta, ply, 0);
    }

    int64_t cnt = gen_moves(st, ply, 0);
    score_moves(st, ply, cnt, tt_mv);
    int64_t base = ply * MOVE_STRIDE;
    int64_t best_score = -INF_SCORE;
    int64_t best_mv = 0;
    int64_t legal_cnt = 0;

    for (int64_t i = 0; i < cnt; i++) {
        pick_best_move(st, base, i, cnt);
        int64_t mv = st->mbuf[base + i];
        int64_t legal = make_move(st, t, mv);
        if (!legal) {
            unmake_move(st, t, mv);
            continue;
        }
        legal_cnt++;
        int64_t sc = -alphabeta(st, t, depth - 1, -beta, -alpha, ply + 1);
        unmake_move(st, t, mv);

        if (sc > best_score) {
            best_score = sc;
            best_mv = mv;
        }
        if (sc > alpha) {
            alpha = sc;
        }
        if (alpha >= beta) {
            st->stats[ST_BETA_CUTS] += 1;
            if (mv_cap(mv) == EMPTY && mv_promo(mv) == 0) {
                if (mv == st->killers[ply * 2] || mv == st->killers[ply * 2 + 1]) {
                    st->stats[ST_KILLER_HITS] += 1;
                }
                if (mv != st->killers[ply * 2]) {
                    st->killers[ply * 2 + 1] = st->killers[ply * 2];
                    st->killers[ply * 2] = mv;
                }
                int64_t h_idx = st->side * 4096 + mv_from(mv) * 64 + mv_to(mv);
                int64_t nv = st->history[h_idx] + depth * depth;
                st->history[h_idx] = nv > 60000 ? 60000 : nv;
            }
            break;
        }
    }

    if (legal_cnt == 0) {
        int64_t own_king = (st->side == SIDE_W) ? st->wk_sq : st->bk_sq;
        if (is_sq_attacked(st->board, own_king, 1 - st->side)) {
            return -MATE_SCORE + ply;
        }
        return 0;
    }

    if (ply == 0) {
        st->best_mv = best_mv;
    }

    int64_t flag = TT_EXACT;
    if (best_score <= orig_alpha) {
        flag = TT_UPPER;
    } else if (best_score >= beta) {
        flag = TT_LOWER;
    }
    if (st->tt[tt_idx + 3] == TT_NONE || depth >= st->tt[tt_idx + 2]) {
        st->tt[tt_idx + 0] = st->zob_hi;
        st->tt[tt_idx + 1] = st->zob_lo;
        st->tt[tt_idx + 2] = depth;
        st->tt[tt_idx + 3] = flag;
        st->tt[tt_idx + 4] = best_score;
        st->tt[tt_idx + 5] = best_mv;
    }
    return best_score;
}

static void load_pos_entries(SearchState *st, const Tables *t, const int64_t *entries, int64_t n, int64_t side) {
    for (int64_t i = 0; i < 64; i++) st->board[i] = EMPTY;
    st->wk_sq = 4;
    st->bk_sq = 60;
    st->side = side;
    st->zob_hi = 0;
    st->zob_lo = 0;
    for (int64_t i = 0; i < n; i++) {
        int64_t e = entries[i];
        int64_t sq = e >> 4;
        int64_t p = e & 15;
        st->board[sq] = p;
        if (p == WK) st->wk_sq = sq;
        if (p == BK) st->bk_sq = sq;
        int64_t idx = (p - 1) * 64 + sq;
        st->zob_hi ^= t->zob_hi[idx];
        st->zob_lo ^= t->zob_lo[idx];
    }
    if (side == SIDE_B) {
        st->zob_hi ^= t->zob_hi[768];
        st->zob_lo ^= t->zob_lo[768];
    }
    nnue_refresh(st, t);
}

static void load_position(SearchState *st, const Tables *t, int64_t pos_id) {
    static const int64_t P0[] = {
        4*16+WK, 0*16+WR, 7*16+WR, 3*16+WQ, 2*16+WB, 26*16+WB, 18*16+WN, 21*16+WN,
        8*16+WP, 9*16+WP, 10*16+WP, 28*16+WP, 13*16+WP, 14*16+WP, 15*16+WP,
        60*16+BK, 56*16+BR, 63*16+BR, 59*16+BQ, 58*16+BB, 34*16+BB, 42*16+BN, 45*16+BN,
        48*16+BP, 49*16+BP, 50*16+BP, 36*16+BP, 53*16+BP, 54*16+BP, 55*16+BP
    };
    static const int64_t P1[] = {
        6*16+WK, 0*16+WR, 5*16+WR, 12*16+WQ, 18*16+WB, 21*16+WN, 27*16+WP,
        8*16+WP, 9*16+WP, 13*16+WP, 14*16+WP, 15*16+WP,
        62*16+BK, 56*16+BR, 61*16+BR, 51*16+BQ, 42*16+BB, 45*16+BN, 35*16+BP,
        48*16+BP, 49*16+BP, 53*16+BP, 54*16+BP, 55*16+BP
    };
    static const int64_t P2[] = {
        6*16+WK, 3*16+WR, 5*16+WR, 28*16+WQ, 26*16+WB, 37*16+WN,
        8*16+WP, 9*16+WP, 20*16+WP, 13*16+WP, 14*16+WP, 23*16+WP,
        62*16+BK, 59*16+BR, 61*16+BR, 50*16+BQ, 44*16+BB, 42*16+BN,
        48*16+BP, 49*16+BP, 36*16+BP, 53*16+BP, 54*16+BP, 55*16+BP
    };
    static const int64_t P3[] = {
        2*16+WK, 3*16+WR, 7*16+WR, 19*16+WQ, 29*16+WB, 21*16+WN,
        8*16+WP, 9*16+WP, 10*16+WP, 27*16+WP, 30*16+WP, 31*16+WP,
        62*16+BK, 56*16+BR, 61*16+BR, 49*16+BQ, 45*16+BN, 52*16+BB,
        48*16+BP, 42*16+BP, 35*16+BP, 53*16+BP, 54*16+BP, 55*16+BP
    };
    static const int64_t P4[] = {
        6*16+WK, 4*16+WR, 27*16+WQ, 21*16+WN, 19*16+WB,
        8*16+WP, 13*16+WP, 14*16+WP, 15*16+WP, 28*16+WP,
        62*16+BK, 60*16+BR, 51*16+BQ, 42*16+BN, 44*16+BB,
        48*16+BP, 53*16+BP, 54*16+BP, 55*16+BP, 36*16+BP
    };
    static const int64_t P5[] = {
        6*16+WK, 0*16+WR, 12*16+WR, 29*16+WB, 26*16+WN,
        8*16+WP, 9*16+WP, 28*16+WP, 14*16+WP, 15*16+WP,
        62*16+BK, 56*16+BR, 60*16+BR, 42*16+BB, 45*16+BN,
        48*16+BP, 49*16+BP, 36*16+BP, 54*16+BP, 55*16+BP
    };
    static const int64_t P6[] = {
        14*16+WK, 3*16+WR, 43*16+WP, 13*16+WP, 15*16+WP, 26*16+WN,
        54*16+BK, 59*16+BR, 18*16+BP, 53*16+BP, 55*16+BP, 44*16+BB
    };
    static const int64_t P7[] = {
        6*16+WK, 4*16+WR, 19*16+WQ, 36*16+WN, 26*16+WB,
        9*16+WP, 13*16+WP, 14*16+WP, 23*16+WP, 27*16+WP,
        61*16+BK, 58*16+BR, 50*16+BQ, 45*16+BN, 43*16+BB,
        48*16+BP, 52*16+BP, 54*16+BP, 55*16+BP, 35*16+BP
    };

    if (pos_id == 0) load_pos_entries(st, t, P0, 30, SIDE_W);
    else if (pos_id == 1) load_pos_entries(st, t, P1, 24, SIDE_B);
    else if (pos_id == 2) load_pos_entries(st, t, P2, 24, SIDE_W);
    else if (pos_id == 3) load_pos_entries(st, t, P3, 24, SIDE_B);
    else if (pos_id == 4) load_pos_entries(st, t, P4, 20, SIDE_W);
    else if (pos_id == 5) load_pos_entries(st, t, P5, 20, SIDE_B);
    else if (pos_id == 6) load_pos_entries(st, t, P6, 12, SIDE_W);
    else load_pos_entries(st, t, P7, 20, SIDE_B);
}

static void reset_search_tables(SearchState *st) {
    for (int64_t i = 0; i < TT_SIZE * TT_STRIDE; i++) st->tt[i] = 0;
    for (int64_t i = 0; i < MAX_PLY * 2; i++) st->killers[i] = 0;
    for (int64_t i = 0; i < 2 * 64 * 64; i++) st->history[i] = 0;
    st->best_mv = 0;
}

static int64_t parse_cli_scale(int argc, char **argv) {
    int64_t scale = 1;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            i++;
            long long v = atoll(argv[i]);
            if (v >= 1 && v <= 1000000) scale = (int64_t)v;
        } else {
            long long v = atoll(argv[i]);
            if (v >= 1 && v <= 1000000) scale = (int64_t)v;
        }
    }
    return scale;
}

int main(int argc, char **argv) {
    int64_t scale = parse_cli_scale(argc, argv);
    Tables *t = (Tables *)calloc(1, sizeof(Tables));
    SearchState *st = (SearchState *)calloc(1, sizeof(SearchState));
    if (!t || !st) {
        free(t);
        free(st);
        return 1;
    }

    init_tables(t);

    U64 h;
    h.hi = 3421674724LL;
    h.lo = 2216829733LL;

    int64_t total_pos = scale * NUM_POS;
    int64_t score_sum = 0;
    int64_t sync_ok = 0;

    for (int64_t rep = 0; rep < scale; rep++) {
        for (int64_t p = 0; p < NUM_POS; p++) {
            reset_search_tables(st);
            load_position(st, t, p);
            int64_t sc = 0;
            for (int64_t d = 1; d <= MAX_DEPTH; d++) {
                sc = alphabeta(st, t, d, -INF_SCORE, INF_SCORE, 0);
            }
            int64_t ok_p = nnue_verify_sync(st, t);
            sync_ok += ok_p;
            score_sum += sc;
            h = fnv_i64(h, p);
            h = fnv_i64(h, sc);
            h = fnv_i64(h, st->best_mv);
            h = fnv_i64(h, ok_p);
        }
    }

    h = fnv_i64(h, st->stats[ST_NODES]);
    h = fnv_i64(h, st->stats[ST_QNODES]);
    h = fnv_i64(h, st->stats[ST_TT_HITS]);
    h = fnv_i64(h, st->stats[ST_TT_CUTS]);
    h = fnv_i64(h, st->stats[ST_BETA_CUTS]);
    h = fnv_i64(h, st->stats[ST_KILLER_HITS]);
    h = fnv_i64(h, st->stats[ST_NNUE_UPDATES]);
    h = fnv_i64(h, score_sum);

    int64_t ok = (sync_ok == total_pos
        && st->stats[ST_NODES] > 0
        && st->stats[ST_QNODES] > 0
        && st->stats[ST_TT_HITS] > 0
        && st->stats[ST_TT_CUTS] > 0
        && st->stats[ST_BETA_CUTS] > 0
        && st->stats[ST_KILLER_HITS] > 0
        && st->stats[ST_NNUE_UPDATES] > 0) ? 1 : 0;

    printf(
        "chess_nnue_ab_transposition scale=%" PRId64 " positions=%" PRId64
        " nodes=%" PRId64 " qnodes=%" PRId64 " tt_hits=%" PRId64
        " tt_cutoffs=%" PRId64 " beta_cutoffs=%" PRId64 " killer_hits=%" PRId64
        " nnue_updates=%" PRId64 " score_sum=%" PRId64 " ok=%" PRId64
        " checksum=%08" PRIx32 "%08" PRIx32 "\n",
        scale,
        total_pos,
        st->stats[ST_NODES],
        st->stats[ST_QNODES],
        st->stats[ST_TT_HITS],
        st->stats[ST_TT_CUTS],
        st->stats[ST_BETA_CUTS],
        st->stats[ST_KILLER_HITS],
        st->stats[ST_NNUE_UPDATES],
        score_sum,
        ok,
        (uint32_t)h.hi,
        (uint32_t)h.lo
    );

    free(t);
    free(st);
    return ok ? 0 : 1;
}
