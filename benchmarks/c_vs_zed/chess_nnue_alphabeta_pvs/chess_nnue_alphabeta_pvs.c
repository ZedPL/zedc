/* Chess PVS Alpha-Beta + Quiescence Search + Zobrist Transposition Table +
 * Quantized int16 NNUE Incremental Accumulator Update Benchmark (C99).
 *
 * Bit-exact C99 reference for `chess_nnue_alphabeta_pvs.zed`.
 * Deterministic xorshift32 PRNG, 8 tactical/middlegame/endgame positions,
 * iterative deepening PVS (depth 1..4), quiescence search (max 2 plies),
 * 8192-entry Zobrist transposition table, MVV-LVA + killer + history move
 * ordering, and dual-perspective 768->32x2->1 quantized int16 SCReLU NNUE
 * with incremental make/unmake accumulator updates and post-search sync check.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    EMPTY = 0,
    WP = 1, WN = 2, WB = 3, WR = 4, WQ = 5, WK = 6,
    BP = 7, BN = 8, BB = 9, BR = 10, BQ = 11, BK = 12,
    SIDE_W = 0,
    SIDE_B = 1,
    TT_SIZE = 8192,
    TT_MASK = 8191,
    TT_STRIDE = 6,
    TT_NONE = 0,
    TT_EXACT = 1,
    TT_LOWER = 2,
    TT_UPPER = 3,
    NNUE_H = 32,
    NNUE_FEAT = 768,
    NNUE_QA = 255,
    NNUE_OUT_BIAS = 16,
    MAX_PLY = 32,
    MOVE_STRIDE = 128,
    MAX_DEPTH = 4,
    MAX_QPLY = 2,
    INF_SCORE = 35000,
    MATE_SCORE = 30000,
    MATE_THRESH = 28000,
    NUM_POS = 8,
    ST_NODES = 0,
    ST_QNODES = 1,
    ST_TT_HITS = 2,
    ST_TT_CUTS = 3,
    ST_PVS_ZW = 4,
    ST_PVS_RE = 5,
    ST_BETA_CUTS = 6,
    ST_KILLER_HITS = 7,
    ST_NNUE_UPDATES = 8,
    ST_LEN = 10
};

typedef struct {
    uint32_t zob_hi[13 * 64];
    uint32_t zob_lo[13 * 64];
    uint32_t zob_side_hi;
    uint32_t zob_side_lo;
    int16_t ft_w[NNUE_FEAT * NNUE_H];
    int16_t ft_b[NNUE_H];
    int16_t out_w[2 * NNUE_H];
} Tables;

typedef struct {
    int board[64];
    int side;
    int wk_sq;
    int bk_sq;
    int mat_w;
    int mat_b;
    uint32_t zob_hi;
    uint32_t zob_lo;
    int16_t acc_w[NNUE_H];
    int16_t acc_b[NNUE_H];
    int64_t tt[TT_SIZE * TT_STRIDE];
    int killer1[MAX_PLY];
    int killer2[MAX_PLY];
    int hist[2 * 4096];
    int moves[MAX_PLY * MOVE_STRIDE];
    int mscores[MAX_PLY * MOVE_STRIDE];
    int64_t stats[ST_LEN];
    int root_best_mv;
} SearchState;

static inline uint32_t next_u32(uint32_t s) {
    s ^= s << 13;
    s ^= s >> 17;
    s ^= s << 5;
    return s;
}

static inline uint64_t fnv64_step(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        uint64_t b = (u >> (k * 8)) & 0xFFULL;
        h = (h ^ b) * 1099511628211ULL;
    }
    return h;
}

static inline int64_t div_trunc_pow2(int64_t x, int sh) {
    if (x >= 0) return x >> sh;
    return -((-x) >> sh);
}

static inline int clamp_i(int v, int lo, int hi) {
    if (v < lo) return lo;
    if (v > hi) return hi;
    return v;
}

static inline int piece_side(int p) {
    if (p >= WP && p <= WK) return SIDE_W;
    if (p >= BP && p <= BK) return SIDE_B;
    return -1;
}

static inline int flip_piece(int p) {
    return (p >= WP && p <= WK) ? (p + 6) : (p - 6);
}

static inline int piece_val(int p) {
    int pt = (p >= BP) ? (p - 6) : p;
    if (pt == WP) return 100;
    if (pt == WN) return 320;
    if (pt == WB) return 330;
    if (pt == WR) return 500;
    if (pt == WQ) return 900;
    if (pt == WK) return 20000;
    return 0;
}

static inline int encode_mv(int from, int to, int promo, int cap) {
    return from | (to << 6) | (promo << 12) | (cap << 16);
}

static inline int mv_from(int mv) { return mv & 63; }
static inline int mv_to(int mv) { return (mv >> 6) & 63; }
static inline int mv_promo(int mv) { return (mv >> 12) & 15; }
static inline int mv_cap(int mv) { return (mv >> 16) & 15; }

static inline int feat_w(int pc, int sq) {
    return (pc - 1) * 64 + sq;
}

static inline int feat_b(int pc, int sq) {
    return (flip_piece(pc) - 1) * 64 + (sq ^ 56);
}

static void init_tables(Tables *t) {
    uint32_t rng = 2463534242U;
    memset(t->zob_hi, 0, sizeof(t->zob_hi));
    memset(t->zob_lo, 0, sizeof(t->zob_lo));
    for (int pc = 1; pc <= 12; pc++) {
        for (int sq = 0; sq < 64; sq++) {
            rng = next_u32(rng);
            t->zob_hi[pc * 64 + sq] = rng;
            rng = next_u32(rng);
            t->zob_lo[pc * 64 + sq] = rng;
        }
    }
    rng = next_u32(rng);
    t->zob_side_hi = rng;
    rng = next_u32(rng);
    t->zob_side_lo = rng;

    for (int i = 0; i < NNUE_FEAT * NNUE_H; i++) {
        rng = next_u32(rng);
        t->ft_w[i] = (int16_t)((int)(rng % 193U) - 96);
    }
    for (int i = 0; i < NNUE_H; i++) {
        rng = next_u32(rng);
        t->ft_b[i] = (int16_t)((int)(rng % 65U) - 32);
    }
    for (int i = 0; i < 2 * NNUE_H; i++) {
        rng = next_u32(rng);
        t->out_w[i] = (int16_t)((int)(rng % 129U) - 64);
    }
}

static void nnue_apply_piece(SearchState *st, const Tables *t, int pc, int sq, int sign) {
    int fw = feat_w(pc, sq) * NNUE_H;
    int fb = feat_b(pc, sq) * NNUE_H;
    if (sign > 0) {
        for (int h = 0; h < NNUE_H; h++) {
            st->acc_w[h] = (int16_t)(st->acc_w[h] + t->ft_w[fw + h]);
            st->acc_b[h] = (int16_t)(st->acc_b[h] + t->ft_w[fb + h]);
        }
    } else {
        for (int h = 0; h < NNUE_H; h++) {
            st->acc_w[h] = (int16_t)(st->acc_w[h] - t->ft_w[fw + h]);
            st->acc_b[h] = (int16_t)(st->acc_b[h] - t->ft_w[fb + h]);
        }
    }
    st->stats[ST_NNUE_UPDATES] += 1;
}

static int nnue_eval(const SearchState *st, const Tables *t) {
    const int16_t *us = (st->side == SIDE_W) ? st->acc_w : st->acc_b;
    const int16_t *them = (st->side == SIDE_W) ? st->acc_b : st->acc_w;
    int mat = (st->side == SIDE_W) ? (st->mat_w - st->mat_b) : (st->mat_b - st->mat_w);
    int64_t sum = 0;
    for (int h = 0; h < NNUE_H; h++) {
        int cu = clamp_i((int)us[h], 0, NNUE_QA);
        int ct = clamp_i((int)them[h], 0, NNUE_QA);
        sum += (int64_t)cu * (int64_t)cu * (int64_t)t->out_w[h];
        sum += (int64_t)ct * (int64_t)ct * (int64_t)t->out_w[NNUE_H + h];
    }
    int64_t nn_cp = div_trunc_pow2(div_trunc_pow2(sum, 8) + NNUE_OUT_BIAS, 6);
    return mat + (int)nn_cp;
}

static int nnue_verify_sync(const SearchState *st, const Tables *t) {
    int16_t ref_w[NNUE_H];
    int16_t ref_b[NNUE_H];
    for (int h = 0; h < NNUE_H; h++) {
        ref_w[h] = t->ft_b[h];
        ref_b[h] = t->ft_b[h];
    }
    for (int sq = 0; sq < 64; sq++) {
        int pc = st->board[sq];
        if (pc != EMPTY) {
            int fw = feat_w(pc, sq) * NNUE_H;
            int fb = feat_b(pc, sq) * NNUE_H;
            for (int h = 0; h < NNUE_H; h++) {
                ref_w[h] = (int16_t)(ref_w[h] + t->ft_w[fw + h]);
                ref_b[h] = (int16_t)(ref_b[h] + t->ft_w[fb + h]);
            }
        }
    }
    for (int h = 0; h < NNUE_H; h++) {
        if (ref_w[h] != st->acc_w[h] || ref_b[h] != st->acc_b[h]) return 0;
    }
    return 1;
}

static void place_piece(SearchState *st, int sq, int pc) {
    st->board[sq] = pc;
}

static void reset_search_tables(SearchState *st) {
    memset(st->tt, 0, sizeof(st->tt));
    memset(st->killer1, 0, sizeof(st->killer1));
    memset(st->killer2, 0, sizeof(st->killer2));
    memset(st->hist, 0, sizeof(st->hist));
    st->root_best_mv = 0;
}

static void load_position(SearchState *st, const Tables *t, int pos_id) {
    memset(st->board, 0, sizeof(st->board));
    st->side = (pos_id & 1) ? SIDE_B : SIDE_W;

    if (pos_id == 0) {
        /* Open Italian middlegame */
        place_piece(st, 6, WK);  place_piece(st, 0, WR);  place_piece(st, 5, WR);
        place_piece(st, 3, WQ);  place_piece(st, 2, WB);  place_piece(st, 26, WB);
        place_piece(st, 18, WN); place_piece(st, 21, WN);
        place_piece(st, 8, WP);  place_piece(st, 9, WP);  place_piece(st, 10, WP);
        place_piece(st, 19, WP); place_piece(st, 28, WP); place_piece(st, 13, WP);
        place_piece(st, 14, WP); place_piece(st, 15, WP);
        place_piece(st, 62, BK); place_piece(st, 56, BR); place_piece(st, 61, BR);
        place_piece(st, 59, BQ); place_piece(st, 58, BB); place_piece(st, 34, BB);
        place_piece(st, 42, BN); place_piece(st, 45, BN);
        place_piece(st, 48, BP); place_piece(st, 49, BP); place_piece(st, 50, BP);
        place_piece(st, 43, BP); place_piece(st, 36, BP); place_piece(st, 53, BP);
        place_piece(st, 54, BP); place_piece(st, 55, BP);
    } else if (pos_id == 1) {
        /* Sicilian opposite-wing attack */
        place_piece(st, 2, WK);  place_piece(st, 3, WR);  place_piece(st, 7, WR);
        place_piece(st, 11, WQ); place_piece(st, 12, WB); place_piece(st, 20, WB);
        place_piece(st, 18, WN); place_piece(st, 27, WN);
        place_piece(st, 8, WP);  place_piece(st, 9, WP);  place_piece(st, 10, WP);
        place_piece(st, 28, WP); place_piece(st, 29, WP); place_piece(st, 22, WP);
        place_piece(st, 23, WP);
        place_piece(st, 62, BK); place_piece(st, 56, BR); place_piece(st, 61, BR);
        place_piece(st, 50, BQ); place_piece(st, 51, BB); place_piece(st, 52, BB);
        place_piece(st, 42, BN); place_piece(st, 45, BN);
        place_piece(st, 40, BP); place_piece(st, 33, BP); place_piece(st, 43, BP);
        place_piece(st, 44, BP); place_piece(st, 53, BP); place_piece(st, 54, BP);
        place_piece(st, 55, BP);
    } else if (pos_id == 2) {
        /* Tactical pin & central fork motifs */
        place_piece(st, 6, WK);  place_piece(st, 3, WR);  place_piece(st, 4, WR);
        place_piece(st, 21, WQ); place_piece(st, 26, WB); place_piece(st, 35, WN);
        place_piece(st, 8, WP);  place_piece(st, 9, WP);  place_piece(st, 18, WP);
        place_piece(st, 28, WP); place_piece(st, 13, WP); place_piece(st, 14, WP);
        place_piece(st, 15, WP);
        place_piece(st, 62, BK); place_piece(st, 56, BR); place_piece(st, 60, BR);
        place_piece(st, 43, BQ); place_piece(st, 44, BB); place_piece(st, 45, BN);
        place_piece(st, 48, BP); place_piece(st, 49, BP); place_piece(st, 42, BP);
        place_piece(st, 36, BP); place_piece(st, 53, BP); place_piece(st, 54, BP);
        place_piece(st, 47, BP);
    } else if (pos_id == 3) {
        /* Knight outpost & passed d-pawn tension */
        place_piece(st, 6, WK);  place_piece(st, 4, WR);  place_piece(st, 12, WQ);
        place_piece(st, 17, WB); place_piece(st, 36, WN);
        place_piece(st, 8, WP);  place_piece(st, 18, WP); place_piece(st, 35, WP);
        place_piece(st, 13, WP); place_piece(st, 22, WP); place_piece(st, 15, WP);
        place_piece(st, 62, BK); place_piece(st, 59, BR); place_piece(st, 51, BQ);
        place_piece(st, 44, BB); place_piece(st, 34, BN);
        place_piece(st, 48, BP); place_piece(st, 49, BP); place_piece(st, 45, BP);
        place_piece(st, 53, BP); place_piece(st, 54, BP); place_piece(st, 55, BP);
    } else if (pos_id == 4) {
        /* Rook + minor piece endgame with promotion threats */
        place_piece(st, 14, WK); place_piece(st, 3, WR);  place_piece(st, 27, WB);
        place_piece(st, 42, WP); place_piece(st, 13, WP); place_piece(st, 22, WP);
        place_piece(st, 15, WP);
        place_piece(st, 54, BK); place_piece(st, 58, BR); place_piece(st, 36, BN);
        place_piece(st, 48, BP); place_piece(st, 25, BP); place_piece(st, 45, BP);
        place_piece(st, 55, BP);
    } else if (pos_id == 5) {
        /* Double-rook + queen kingside storm */
        place_piece(st, 6, WK);  place_piece(st, 0, WR);  place_piece(st, 5, WR);
        place_piece(st, 19, WQ); place_piece(st, 14, WB); place_piece(st, 21, WN);
        place_piece(st, 8, WP);  place_piece(st, 17, WP); place_piece(st, 18, WP);
        place_piece(st, 27, WP); place_piece(st, 13, WP); place_piece(st, 22, WP);
        place_piece(st, 15, WP);
        place_piece(st, 61, BK); place_piece(st, 59, BR); place_piece(st, 63, BR);
        place_piece(st, 38, BQ); place_piece(st, 34, BB); place_piece(st, 37, BN);
        place_piece(st, 48, BP); place_piece(st, 49, BP); place_piece(st, 50, BP);
        place_piece(st, 35, BP); place_piece(st, 44, BP); place_piece(st, 54, BP);
        place_piece(st, 47, BP);
    } else if (pos_id == 6) {
        /* Central tension with symmetric tactical captures */
        place_piece(st, 6, WK);  place_piece(st, 3, WR);  place_piece(st, 5, WR);
        place_piece(st, 11, WQ); place_piece(st, 19, WB); place_piece(st, 26, WB);
        place_piece(st, 21, WN);
        place_piece(st, 8, WP);  place_piece(st, 9, WP);  place_piece(st, 27, WP);
        place_piece(st, 28, WP); place_piece(st, 13, WP); place_piece(st, 14, WP);
        place_piece(st, 15, WP);
        place_piece(st, 62, BK); place_piece(st, 59, BR); place_piece(st, 61, BR);
        place_piece(st, 51, BQ); place_piece(st, 43, BB); place_piece(st, 44, BB);
        place_piece(st, 42, BN);
        place_piece(st, 48, BP); place_piece(st, 49, BP); place_piece(st, 35, BP);
        place_piece(st, 36, BP); place_piece(st, 53, BP); place_piece(st, 54, BP);
        place_piece(st, 55, BP);
    } else {
        /* Sharp pawn-promotion + queen/knight endgame */
        place_piece(st, 14, WK); place_piece(st, 28, WQ); place_piece(st, 37, WN);
        place_piece(st, 49, WP); place_piece(st, 22, WP); place_piece(st, 15, WP);
        place_piece(st, 62, BK); place_piece(st, 43, BQ); place_piece(st, 34, BN);
        place_piece(st, 10, BP); place_piece(st, 53, BP); place_piece(st, 54, BP);
    }

    st->wk_sq = 0;
    st->bk_sq = 63;
    st->mat_w = 0;
    st->mat_b = 0;
    st->zob_hi = (st->side == SIDE_B) ? t->zob_side_hi : 0U;
    st->zob_lo = (st->side == SIDE_B) ? t->zob_side_lo : 0U;
    for (int h = 0; h < NNUE_H; h++) {
        st->acc_w[h] = t->ft_b[h];
        st->acc_b[h] = t->ft_b[h];
    }
    for (int sq = 0; sq < 64; sq++) {
        int pc = st->board[sq];
        if (pc != EMPTY) {
            if (pc == WK) st->wk_sq = sq;
            if (pc == BK) st->bk_sq = sq;
            if (piece_side(pc) == SIDE_W) {
                if (pc != WK) st->mat_w += piece_val(pc);
            } else {
                if (pc != BK) st->mat_b += piece_val(pc);
            }
            st->zob_hi ^= t->zob_hi[pc * 64 + sq];
            st->zob_lo ^= t->zob_lo[pc * 64 + sq];
            nnue_apply_piece(st, t, pc, sq, 1);
        }
    }
}

static int is_square_attacked(const SearchState *st, int sq, int by_side) {
    int r = sq >> 3;
    int f = sq & 7;

    if (by_side == SIDE_W) {
        if (r > 0 && f > 0 && st->board[(r - 1) * 8 + (f - 1)] == WP) return 1;
        if (r > 0 && f < 7 && st->board[(r - 1) * 8 + (f + 1)] == WP) return 1;
    } else {
        if (r < 7 && f > 0 && st->board[(r + 1) * 8 + (f - 1)] == BP) return 1;
        if (r < 7 && f < 7 && st->board[(r + 1) * 8 + (f + 1)] == BP) return 1;
    }

    int kn = (by_side == SIDE_W) ? WN : BN;
    static const int kdr[8] = {-2, -2, -1, -1, 1, 1, 2, 2};
    static const int kdf[8] = {-1, 1, -2, 2, -2, 2, -1, 1};
    for (int i = 0; i < 8; i++) {
        int nr = r + kdr[i];
        int nf = f + kdf[i];
        if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8 && st->board[nr * 8 + nf] == kn) {
            return 1;
        }
    }

    int kg = (by_side == SIDE_W) ? WK : BK;
    static const int gdr[8] = {-1, -1, -1, 0, 0, 1, 1, 1};
    static const int gdf[8] = {-1, 0, 1, -1, 1, -1, 0, 1};
    for (int i = 0; i < 8; i++) {
        int nr = r + gdr[i];
        int nf = f + gdf[i];
        if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8 && st->board[nr * 8 + nf] == kg) {
            return 1;
        }
    }

    int bsh = (by_side == SIDE_W) ? WB : BB;
    int qn = (by_side == SIDE_W) ? WQ : BQ;
    static const int bdr[4] = {-1, -1, 1, 1};
    static const int bdf[4] = {-1, 1, -1, 1};
    for (int d = 0; d < 4; d++) {
        int nr = r + bdr[d];
        int nf = f + bdf[d];
        while (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
            int p = st->board[nr * 8 + nf];
            if (p != EMPTY) {
                if (p == bsh || p == qn) return 1;
                break;
            }
            nr += bdr[d];
            nf += bdf[d];
        }
    }

    int rk = (by_side == SIDE_W) ? WR : BR;
    static const int rdr[4] = {-1, 1, 0, 0};
    static const int rdf[4] = {0, 0, -1, 1};
    for (int d = 0; d < 4; d++) {
        int nr = r + rdr[d];
        int nf = f + rdf[d];
        while (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
            int p = st->board[nr * 8 + nf];
            if (p != EMPTY) {
                if (p == rk || p == qn) return 1;
                break;
            }
            nr += rdr[d];
            nf += rdf[d];
        }
    }

    return 0;
}

static int gen_moves(SearchState *st, int ply, int caps_only) {
    int base = ply * MOVE_STRIDE;
    int cnt = 0;
    int us = st->side;
    int them = 1 - us;
    static const int kdr[8] = {-2, -2, -1, -1, 1, 1, 2, 2};
    static const int kdf[8] = {-1, 1, -2, 2, -2, 2, -1, 1};
    static const int gdr[8] = {-1, -1, -1, 0, 0, 1, 1, 1};
    static const int gdf[8] = {-1, 0, 1, -1, 1, -1, 0, 1};
    static const int bdr[4] = {-1, -1, 1, 1};
    static const int bdf[4] = {-1, 1, -1, 1};
    static const int rdr[4] = {-1, 1, 0, 0};
    static const int rdf[4] = {0, 0, -1, 1};

    for (int sq = 0; sq < 64; sq++) {
        int pc = st->board[sq];
        if (pc == EMPTY || piece_side(pc) != us) continue;
        int r = sq >> 3;
        int f = sq & 7;
        int pt = (pc >= BP) ? (pc - 6) : pc;

        if (pt == WP) {
            int dir = (us == SIDE_W) ? 1 : -1;
            int start_r = (us == SIDE_W) ? 1 : 6;
            int promo_r = (us == SIDE_W) ? 7 : 0;
            int promo_q = (us == SIDE_W) ? WQ : BQ;
            int nr = r + dir;
            if (nr >= 0 && nr < 8) {
                int to = nr * 8 + f;
                if (st->board[to] == EMPTY) {
                    if (nr == promo_r) {
                        if (cnt < MOVE_STRIDE) st->moves[base + cnt++] = encode_mv(sq, to, promo_q, EMPTY);
                    } else if (!caps_only) {
                        if (cnt < MOVE_STRIDE) st->moves[base + cnt++] = encode_mv(sq, to, EMPTY, EMPTY);
                        if (r == start_r) {
                            int to2 = (r + 2 * dir) * 8 + f;
                            if (st->board[to2] == EMPTY && cnt < MOVE_STRIDE) {
                                st->moves[base + cnt++] = encode_mv(sq, to2, EMPTY, EMPTY);
                            }
                        }
                    }
                }
                if (f > 0) {
                    int to_l = nr * 8 + (f - 1);
                    int cap = st->board[to_l];
                    if (cap != EMPTY && piece_side(cap) == them && cnt < MOVE_STRIDE) {
                        st->moves[base + cnt++] = encode_mv(sq, to_l, (nr == promo_r) ? promo_q : EMPTY, cap);
                    }
                }
                if (f < 7) {
                    int to_r = nr * 8 + (f + 1);
                    int cap = st->board[to_r];
                    if (cap != EMPTY && piece_side(cap) == them && cnt < MOVE_STRIDE) {
                        st->moves[base + cnt++] = encode_mv(sq, to_r, (nr == promo_r) ? promo_q : EMPTY, cap);
                    }
                }
            }
        } else if (pt == WN) {
            for (int i = 0; i < 8; i++) {
                int nr = r + kdr[i];
                int nf = f + kdf[i];
                if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
                    int to = nr * 8 + nf;
                    int dst = st->board[to];
                    if (dst == EMPTY) {
                        if (!caps_only && cnt < MOVE_STRIDE) {
                            st->moves[base + cnt++] = encode_mv(sq, to, EMPTY, EMPTY);
                        }
                    } else if (piece_side(dst) == them && cnt < MOVE_STRIDE) {
                        st->moves[base + cnt++] = encode_mv(sq, to, EMPTY, dst);
                    }
                }
            }
        } else if (pt == WK) {
            for (int i = 0; i < 8; i++) {
                int nr = r + gdr[i];
                int nf = f + gdf[i];
                if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
                    int to = nr * 8 + nf;
                    int dst = st->board[to];
                    if (dst == EMPTY) {
                        if (!caps_only && cnt < MOVE_STRIDE) {
                            st->moves[base + cnt++] = encode_mv(sq, to, EMPTY, EMPTY);
                        }
                    } else if (piece_side(dst) == them && cnt < MOVE_STRIDE) {
                        st->moves[base + cnt++] = encode_mv(sq, to, EMPTY, dst);
                    }
                }
            }
        } else {
            if (pt == WB || pt == WQ) {
                for (int d = 0; d < 4; d++) {
                    int nr = r + bdr[d];
                    int nf = f + bdf[d];
                    while (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
                        int to = nr * 8 + nf;
                        int dst = st->board[to];
                        if (dst == EMPTY) {
                            if (!caps_only && cnt < MOVE_STRIDE) {
                                st->moves[base + cnt++] = encode_mv(sq, to, EMPTY, EMPTY);
                            }
                        } else {
                            if (piece_side(dst) == them && cnt < MOVE_STRIDE) {
                                st->moves[base + cnt++] = encode_mv(sq, to, EMPTY, dst);
                            }
                            break;
                        }
                        nr += bdr[d];
                        nf += bdf[d];
                    }
                }
            }
            if (pt == WR || pt == WQ) {
                for (int d = 0; d < 4; d++) {
                    int nr = r + rdr[d];
                    int nf = f + rdf[d];
                    while (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
                        int to = nr * 8 + nf;
                        int dst = st->board[to];
                        if (dst == EMPTY) {
                            if (!caps_only && cnt < MOVE_STRIDE) {
                                st->moves[base + cnt++] = encode_mv(sq, to, EMPTY, EMPTY);
                            }
                        } else {
                            if (piece_side(dst) == them && cnt < MOVE_STRIDE) {
                                st->moves[base + cnt++] = encode_mv(sq, to, EMPTY, dst);
                            }
                            break;
                        }
                        nr += rdr[d];
                        nf += rdf[d];
                    }
                }
            }
        }
    }
    return cnt;
}

static void make_move(SearchState *st, const Tables *t, int mv) {
    int from = mv_from(mv);
    int to = mv_to(mv);
    int promo = mv_promo(mv);
    int cap = mv_cap(mv);
    int moved = st->board[from];
    int placed = (promo != EMPTY) ? promo : moved;

    st->board[from] = EMPTY;
    st->board[to] = placed;

    if (moved == WK) st->wk_sq = to;
    if (moved == BK) st->bk_sq = to;

    st->zob_hi ^= t->zob_hi[moved * 64 + from] ^ t->zob_hi[placed * 64 + to] ^ t->zob_side_hi;
    st->zob_lo ^= t->zob_lo[moved * 64 + from] ^ t->zob_lo[placed * 64 + to] ^ t->zob_side_lo;

    nnue_apply_piece(st, t, moved, from, -1);
    if (cap != EMPTY) {
        st->zob_hi ^= t->zob_hi[cap * 64 + to];
        st->zob_lo ^= t->zob_lo[cap * 64 + to];
        if (piece_side(cap) == SIDE_W) {
            if (cap != WK) st->mat_w -= piece_val(cap);
        } else {
            if (cap != BK) st->mat_b -= piece_val(cap);
        }
        nnue_apply_piece(st, t, cap, to, -1);
    }
    if (promo != EMPTY) {
        int diff = piece_val(promo) - piece_val(moved);
        if (st->side == SIDE_W) st->mat_w += diff;
        else st->mat_b += diff;
    }
    nnue_apply_piece(st, t, placed, to, 1);

    st->side = 1 - st->side;
}

static void unmake_move(SearchState *st, const Tables *t, int mv) {
    st->side = 1 - st->side;
    int from = mv_from(mv);
    int to = mv_to(mv);
    int promo = mv_promo(mv);
    int cap = mv_cap(mv);
    int placed = st->board[to];
    int moved = (promo != EMPTY) ? ((st->side == SIDE_W) ? WP : BP) : placed;

    st->board[from] = moved;
    st->board[to] = cap;

    if (moved == WK) st->wk_sq = from;
    if (moved == BK) st->bk_sq = from;

    st->zob_hi ^= t->zob_hi[moved * 64 + from] ^ t->zob_hi[placed * 64 + to] ^ t->zob_side_hi;
    st->zob_lo ^= t->zob_lo[moved * 64 + from] ^ t->zob_lo[placed * 64 + to] ^ t->zob_side_lo;

    nnue_apply_piece(st, t, placed, to, -1);
    if (cap != EMPTY) {
        st->zob_hi ^= t->zob_hi[cap * 64 + to];
        st->zob_lo ^= t->zob_lo[cap * 64 + to];
        if (piece_side(cap) == SIDE_W) {
            if (cap != WK) st->mat_w += piece_val(cap);
        } else {
            if (cap != BK) st->mat_b += piece_val(cap);
        }
        nnue_apply_piece(st, t, cap, to, 1);
    }
    if (promo != EMPTY) {
        int diff = piece_val(promo) - piece_val(moved);
        if (st->side == SIDE_W) st->mat_w -= diff;
        else st->mat_b -= diff;
    }
    nnue_apply_piece(st, t, moved, from, 1);
}

static void score_moves(SearchState *st, int ply, int cnt, int tt_mv) {
    int base = ply * MOVE_STRIDE;
    int k1 = st->killer1[ply];
    int k2 = st->killer2[ply];
    int side_off = st->side * 4096;
    for (int i = 0; i < cnt; i++) {
        int mv = st->moves[base + i];
        int sc;
        if (mv == tt_mv && tt_mv != 0) {
            sc = 1000000;
        } else {
            int cap = mv_cap(mv);
            int promo = mv_promo(mv);
            if (cap != EMPTY || promo != EMPTY) {
                int atk = st->board[mv_from(mv)];
                sc = 500000 + piece_val(cap) * 16 - piece_val(atk) + (promo != EMPTY ? 8000 : 0);
            } else if (mv == k1) {
                sc = 400000;
            } else if (mv == k2) {
                sc = 350000;
            } else {
                sc = st->hist[side_off + mv_from(mv) * 64 + mv_to(mv)];
            }
        }
        st->mscores[base + i] = sc;
    }
}

static int pick_move(SearchState *st, int ply, int idx, int cnt) {
    int base = ply * MOVE_STRIDE;
    int best_i = idx;
    int best_s = st->mscores[base + idx];
    for (int j = idx + 1; j < cnt; j++) {
        int s = st->mscores[base + j];
        if (s > best_s) {
            best_s = s;
            best_i = j;
        }
    }
    if (best_i != idx) {
        int tm = st->moves[base + idx];
        int ts = st->mscores[base + idx];
        st->moves[base + idx] = st->moves[base + best_i];
        st->mscores[base + idx] = st->mscores[base + best_i];
        st->moves[base + best_i] = tm;
        st->mscores[base + best_i] = ts;
    }
    return st->moves[base + idx];
}

static int qsearch(SearchState *st, const Tables *t, int alpha, int beta, int ply, int qply) {
    st->stats[ST_QNODES] += 1;
    int stand_pat = nnue_eval(st, t);
    if (stand_pat >= beta) return beta;
    if (stand_pat > alpha) alpha = stand_pat;
    if (qply >= MAX_QPLY || ply >= MAX_PLY - 1) return alpha;

    int cnt = gen_moves(st, ply, 1);
    score_moves(st, ply, cnt, 0);

    for (int i = 0; i < cnt; i++) {
        int mv = pick_move(st, ply, i, cnt);
        int mover = st->side;
        make_move(st, t, mv);
        int ksq = (mover == SIDE_W) ? st->wk_sq : st->bk_sq;
        if (is_square_attacked(st, ksq, st->side)) {
            unmake_move(st, t, mv);
            continue;
        }
        int sc = -qsearch(st, t, -beta, -alpha, ply + 1, qply + 1);
        unmake_move(st, t, mv);
        if (sc >= beta) return beta;
        if (sc > alpha) alpha = sc;
    }
    return alpha;
}

static int pvs(SearchState *st, const Tables *t, int depth, int alpha, int beta, int ply) {
    if (depth <= 0 || ply >= MAX_PLY - 1) {
        return qsearch(st, t, alpha, beta, ply, 0);
    }
    st->stats[ST_NODES] += 1;

    int alpha_orig = alpha;
    int tt_idx = (int)(st->zob_lo & (uint32_t)TT_MASK) * TT_STRIDE;
    int tt_mv = 0;
    if ((uint32_t)st->tt[tt_idx + 0] == st->zob_hi &&
        (uint32_t)st->tt[tt_idx + 1] == st->zob_lo &&
        st->tt[tt_idx + 3] != TT_NONE) {
        st->stats[ST_TT_HITS] += 1;
        tt_mv = (int)st->tt[tt_idx + 5];
        if ((int)st->tt[tt_idx + 2] >= depth && ply > 0) {
            int tt_sc = (int)st->tt[tt_idx + 4];
            if (tt_sc > MATE_THRESH) tt_sc -= ply;
            else if (tt_sc < -MATE_THRESH) tt_sc += ply;
            int flag = (int)st->tt[tt_idx + 3];
            if (flag == TT_EXACT) {
                st->stats[ST_TT_CUTS] += 1;
                return tt_sc;
            }
            if (flag == TT_LOWER && tt_sc >= beta) {
                st->stats[ST_TT_CUTS] += 1;
                return tt_sc;
            }
            if (flag == TT_UPPER && tt_sc <= alpha) {
                st->stats[ST_TT_CUTS] += 1;
                return tt_sc;
            }
        }
    }

    int cnt = gen_moves(st, ply, 0);
    score_moves(st, ply, cnt, tt_mv);

    int best_sc = -INF_SCORE;
    int best_mv = 0;
    int legal = 0;

    for (int i = 0; i < cnt; i++) {
        int mv = pick_move(st, ply, i, cnt);
        int mover = st->side;
        make_move(st, t, mv);
        int ksq = (mover == SIDE_W) ? st->wk_sq : st->bk_sq;
        if (is_square_attacked(st, ksq, st->side)) {
            unmake_move(st, t, mv);
            continue;
        }
        legal += 1;
        int sc;
        if (legal == 1) {
            sc = -pvs(st, t, depth - 1, -beta, -alpha, ply + 1);
        } else {
            st->stats[ST_PVS_ZW] += 1;
            sc = -pvs(st, t, depth - 1, -alpha - 1, -alpha, ply + 1);
            if (sc > alpha && sc < beta) {
                st->stats[ST_PVS_RE] += 1;
                sc = -pvs(st, t, depth - 1, -beta, -alpha, ply + 1);
            }
        }
        unmake_move(st, t, mv);

        if (sc > best_sc) {
            best_sc = sc;
            best_mv = mv;
        }
        if (sc > alpha) {
            alpha = sc;
        }
        if (alpha >= beta) {
            st->stats[ST_BETA_CUTS] += 1;
            if (mv_cap(mv) == EMPTY && mv_promo(mv) == EMPTY) {
                if (mv == st->killer1[ply] || mv == st->killer2[ply]) {
                    st->stats[ST_KILLER_HITS] += 1;
                } else {
                    st->killer2[ply] = st->killer1[ply];
                    st->killer1[ply] = mv;
                }
                int hidx = st->side * 4096 + mv_from(mv) * 64 + mv_to(mv);
                int nv = st->hist[hidx] + depth * depth;
                st->hist[hidx] = (nv > 300000) ? 300000 : nv;
            }
            break;
        }
    }

    if (legal == 0) {
        int ksq = (st->side == SIDE_W) ? st->wk_sq : st->bk_sq;
        if (is_square_attacked(st, ksq, 1 - st->side)) {
            best_sc = -MATE_SCORE + ply;
        } else {
            best_sc = 0;
        }
    }

    int flag = TT_EXACT;
    if (best_sc <= alpha_orig) flag = TT_UPPER;
    else if (best_sc >= beta) flag = TT_LOWER;

    if (st->tt[tt_idx + 3] == TT_NONE || depth >= (int)st->tt[tt_idx + 2]) {
        int store_sc = best_sc;
        if (store_sc > MATE_THRESH) store_sc += ply;
        else if (store_sc < -MATE_THRESH) store_sc -= ply;
        st->tt[tt_idx + 0] = (int64_t)st->zob_hi;
        st->tt[tt_idx + 1] = (int64_t)st->zob_lo;
        st->tt[tt_idx + 2] = (int64_t)depth;
        st->tt[tt_idx + 3] = (int64_t)flag;
        st->tt[tt_idx + 4] = (int64_t)store_sc;
        st->tt[tt_idx + 5] = (int64_t)best_mv;
    }

    if (ply == 0) {
        st->root_best_mv = best_mv;
    }
    return best_sc;
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        long v = strtol(argv[1], NULL, 10);
        if (v > 0 && v <= 1000000) scale = (int)v;
    }

    Tables *t = (Tables *)calloc(1, sizeof(Tables));
    SearchState *st = (SearchState *)calloc(1, sizeof(SearchState));
    if (!t || !st) {
        free(t);
        free(st);
        return 1;
    }
    init_tables(t);

    uint64_t h = 14695981039346656037ULL;
    int64_t score_sum = 0;
    int sync_ok = 0;
    int total_pos = scale * NUM_POS;

    for (int rep = 0; rep < scale; rep++) {
        for (int p = 0; p < NUM_POS; p++) {
            reset_search_tables(st);
            load_position(st, t, p);
            int val = 0;
            for (int d = 1; d <= MAX_DEPTH; d++) {
                val = pvs(st, t, d, -INF_SCORE, INF_SCORE, 0);
            }
            int ok_p = nnue_verify_sync(st, t);
            score_sum += (int64_t)val;
            sync_ok += ok_p;
            h = fnv64_step(h, (int64_t)p);
            h = fnv64_step(h, (int64_t)val);
            h = fnv64_step(h, (int64_t)st->root_best_mv);
            h = fnv64_step(h, (int64_t)ok_p);
        }
    }

    for (int i = 0; i < 9; i++) {
        h = fnv64_step(h, st->stats[i]);
    }
    h = fnv64_step(h, score_sum);

    int ok = (sync_ok == total_pos &&
              st->stats[ST_NODES] > 0 &&
              st->stats[ST_QNODES] > 0 &&
              st->stats[ST_TT_HITS] > 0 &&
              st->stats[ST_TT_CUTS] > 0 &&
              st->stats[ST_PVS_ZW] > 0 &&
              st->stats[ST_PVS_RE] > 0 &&
              st->stats[ST_BETA_CUTS] > 0 &&
              st->stats[ST_KILLER_HITS] > 0 &&
              st->stats[ST_NNUE_UPDATES] > 0) ? 1 : 0;

    printf("chess_nnue_alphabeta_pvs scale=%d positions=%d nodes=%lld qnodes=%lld "
           "tt_hits=%lld tt_cutoffs=%lld pvs_zw=%lld pvs_re=%lld beta_cutoffs=%lld "
           "killer_hits=%lld nnue_updates=%lld score_sum=%lld sync_ok=%d ok=%d fnv64=%016llx\n",
           scale, total_pos,
           (long long)st->stats[ST_NODES],
           (long long)st->stats[ST_QNODES],
           (long long)st->stats[ST_TT_HITS],
           (long long)st->stats[ST_TT_CUTS],
           (long long)st->stats[ST_PVS_ZW],
           (long long)st->stats[ST_PVS_RE],
           (long long)st->stats[ST_BETA_CUTS],
           (long long)st->stats[ST_KILLER_HITS],
           (long long)st->stats[ST_NNUE_UPDATES],
           (long long)score_sum,
           sync_ok, ok,
           (unsigned long long)h);

    free(t);
    free(st);
    return ok ? 0 : 1;
}
