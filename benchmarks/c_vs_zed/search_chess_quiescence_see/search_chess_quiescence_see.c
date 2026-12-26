/*
 * Chess Static Exchange Evaluation (SEE) + Quiescence Tactical Capture Search
 * Stress Benchmark (C99 Reference).
 *
 * Complexity: O(n) in scale (linearly scales the number of tactical position
 * evaluations: `scale * REPS_PER_SCALE * NUM_POSITIONS`).
 *
 * Implements:
 *   1. Full 64-square chess board with all 12 piece types (White/Black P, N, B, R, Q, K).
 *   2. Exact Static Exchange Evaluation (SEE) Swap algorithm with 64-bit split-limb
 *      occupancy bitmask (`occ_lo`, `occ_hi`) for zero-allocation X-ray battery
 *      discovery (rooks/queens on files & ranks, bishops/queens on diagonals, pawns).
 *   3. Legal tactical capture & queen-promotion move generator with king-safety
 *      attack verification (`is_square_attacked`).
 *   4. Quiescence search (`qsearch`) featuring stand-pat evaluation (material,
 *      piece-square tables, bishop pair, passed pawns, rook open/semi-open files),
 *      big & per-move delta pruning, SEE < 0 capture pruning, and MVV-LVA + SEE
 *      move ordering across 16 deterministic tactical test positions.
 *   5. Deterministic split-limb 64-bit FNV-1a checksum with 100% bit-exact parity
 *      against Pure Zed (`search_chess_quiescence_see.zed`).
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    EMPTY = 0,
    WP = 1,
    WN = 2,
    WB = 3,
    WR = 4,
    WQ = 5,
    WK = 6,
    BP = 7,
    BN = 8,
    BB = 9,
    BR = 10,
    BQ = 11,
    BK = 12,
    SIDE_WHITE = 0,
    SIDE_BLACK = 1,
    NUM_POSITIONS = 16,
    REPS_PER_SCALE = 32,
    Q_MAX_PLY = 8,
    MAX_CAPS = 64,
    INF_SCORE = 30000,
    DELTA_MARGIN = 200,
    BIG_DELTA = 975
};

static const int PIECE_VAL[13] = {
    0, 100, 320, 330, 500, 900, 20000,
    100, 320, 330, 500, 900, 20000
};

static const int KNIGHT_DR[8] = {-2, -2, -1, -1, 1, 1, 2, 2};
static const int KNIGHT_DF[8] = {-1, 1, -2, 2, -2, 2, -1, 1};

static const int KING_DR[8] = {-1, -1, -1, 0, 0, 1, 1, 1};
static const int KING_DF[8] = {-1, 0, 1, -1, 1, -1, 0, 1};

static const int BISHOP_DR[4] = {-1, -1, 1, 1};
static const int BISHOP_DF[4] = {-1, 1, -1, 1};

static const int ROOK_DR[4] = {-1, 1, 0, 0};
static const int ROOK_DF[4] = {0, 0, -1, 1};

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

static inline Hash64 fnv_init(void) {
    Hash64 h = {3421674724U, 2216829733U};
    return h;
}

static inline Hash64 fnv_byte(Hash64 h, uint32_t b) {
    uint32_t xlo = h.lo ^ (b & 255U);
    uint32_t xhi = h.hi;
    /* Multiply (xhi:xlo) by FNV prime 0x00000100_000001b3 (435 + 2^40) */
    uint64_t lo_prod = (uint64_t)xlo * 435ULL;
    uint32_t new_lo = (uint32_t)(lo_prod & 0xffffffffULL);
    uint32_t carry = (uint32_t)(lo_prod >> 32);
    uint32_t new_hi = (uint32_t)((uint64_t)xhi * 435ULL + (uint64_t)carry + ((uint64_t)xlo << 8));
    Hash64 out = {new_hi, new_lo};
    return out;
}

static inline Hash64 fnv_i64(Hash64 h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int i = 0; i < 8; i++) {
        h = fnv_byte(h, (uint32_t)((u >> (i * 8)) & 255ULL));
    }
    return h;
}

static inline int piece_side(int p) {
    if (p >= WP && p <= WK) return SIDE_WHITE;
    if (p >= BP && p <= BK) return SIDE_BLACK;
    return -1;
}

static inline int piece_type(int p) {
    if (p >= WP && p <= WK) return p;
    if (p >= BP && p <= BK) return p - 6;
    return 0;
}

static inline int make_piece(int side, int ptype) {
    return side == SIDE_WHITE ? ptype : (ptype + 6);
}

static inline int has_occ(uint32_t occ_lo, uint32_t occ_hi, int sq) {
    if (sq < 32) {
        return (int)((occ_lo >> sq) & 1U);
    }
    return (int)((occ_hi >> (sq - 32)) & 1U);
}

static inline void clear_occ(uint32_t *occ_lo, uint32_t *occ_hi, int sq) {
    if (sq < 32) {
        *occ_lo &= ~(1U << sq);
    } else {
        *occ_hi &= ~(1U << (sq - 32));
    }
}

static void build_occ(const int board[64], uint32_t *occ_lo, uint32_t *occ_hi) {
    uint32_t lo = 0U;
    uint32_t hi = 0U;
    for (int sq = 0; sq < 64; sq++) {
        if (board[sq] != EMPTY) {
            if (sq < 32) {
                lo |= (1U << sq);
            } else {
                hi |= (1U << (sq - 32));
            }
        }
    }
    *occ_lo = lo;
    *occ_hi = hi;
}

/*
 * Find the least valuable attacker (LVA) of `target_sq` for `side` given the
 * current active occupancy bitmask `(occ_lo, occ_hi)`. Because previously-used
 * attackers are cleared from `(occ_lo, occ_hi)`, sliding rays automatically
 * pass through vacated squares and discover X-ray batteries.
 *
 * Returns square index [0..63] of the LVA, or -1 if no attacker exists.
 */
static int find_lva(const int board[64], uint32_t occ_lo, uint32_t occ_hi, int target_sq, int side) {
    int tr = target_sq >> 3;
    int tf = target_sq & 7;
    int my_p = make_piece(side, 1);
    int my_n = make_piece(side, 2);
    int my_b = make_piece(side, 3);
    int my_r = make_piece(side, 4);
    int my_q = make_piece(side, 5);
    int my_k = make_piece(side, 6);

    /* 1. Pawns */
    int pr = (side == SIDE_WHITE) ? (tr - 1) : (tr + 1);
    if (pr >= 0 && pr < 8) {
        if (tf > 0) {
            int sq = (pr << 3) + (tf - 1);
            if (has_occ(occ_lo, occ_hi, sq) && board[sq] == my_p) return sq;
        }
        if (tf < 7) {
            int sq = (pr << 3) + (tf + 1);
            if (has_occ(occ_lo, occ_hi, sq) && board[sq] == my_p) return sq;
        }
    }

    /* 2. Knights */
    for (int i = 0; i < 8; i++) {
        int r = tr + KNIGHT_DR[i];
        int f = tf + KNIGHT_DF[i];
        if (r >= 0 && r < 8 && f >= 0 && f < 8) {
            int sq = (r << 3) + f;
            if (has_occ(occ_lo, occ_hi, sq) && board[sq] == my_n) return sq;
        }
    }

    /* 3. Bishops (diagonal rays; also record first queen found on diagonals) */
    int q_sq = -1;
    for (int d = 0; d < 4; d++) {
        int r = tr + BISHOP_DR[d];
        int f = tf + BISHOP_DF[d];
        while (r >= 0 && r < 8 && f >= 0 && f < 8) {
            int sq = (r << 3) + f;
            if (has_occ(occ_lo, occ_hi, sq)) {
                int p = board[sq];
                if (p == my_b) return sq;
                if (p == my_q && q_sq < 0) q_sq = sq;
                break;
            }
            r += BISHOP_DR[d];
            f += BISHOP_DF[d];
        }
    }

    /* 4. Rooks (orthogonal rays; also record first queen found on orthogonals) */
    for (int d = 0; d < 4; d++) {
        int r = tr + ROOK_DR[d];
        int f = tf + ROOK_DF[d];
        while (r >= 0 && r < 8 && f >= 0 && f < 8) {
            int sq = (r << 3) + f;
            if (has_occ(occ_lo, occ_hi, sq)) {
                int p = board[sq];
                if (p == my_r) return sq;
                if (p == my_q && q_sq < 0) q_sq = sq;
                break;
            }
            r += ROOK_DR[d];
            f += ROOK_DF[d];
        }
    }

    /* 5. Queens (discovered during diagonal/orthogonal ray scans) */
    if (q_sq >= 0) return q_sq;

    /* 6. King */
    for (int i = 0; i < 8; i++) {
        int r = tr + KING_DR[i];
        int f = tf + KING_DF[i];
        if (r >= 0 && r < 8 && f >= 0 && f < 8) {
            int sq = (r << 3) + f;
            if (has_occ(occ_lo, occ_hi, sq) && board[sq] == my_k) return sq;
        }
    }

    return -1;
}

/*
 * Exact Static Exchange Evaluation (SEE) Swap algorithm with X-ray discovery.
 */
static int see_capture(const int board[64], int from_sq, int to_sq, int promo, int side) {
    int gain[32];
    int victim = board[to_sq];
    int attacker = board[from_sq];
    int promo_bonus = (promo != 0) ? (PIECE_VAL[WQ] - PIECE_VAL[WP]) : 0;
    int on_target_val = (promo != 0) ? PIECE_VAL[WQ] : PIECE_VAL[attacker];

    uint32_t occ_lo = 0U;
    uint32_t occ_hi = 0U;
    build_occ(board, &occ_lo, &occ_hi);

    gain[0] = PIECE_VAL[victim] + promo_bonus;
    clear_occ(&occ_lo, &occ_hi, from_sq);

    int cur_side = 1 - side;
    int depth = 1;

    while (depth < 32) {
        int lva_sq = find_lva(board, occ_lo, occ_hi, to_sq, cur_side);
        if (lva_sq < 0) break;

        int g = on_target_val - gain[depth - 1];
        gain[depth] = g;
        int neg_prev = -gain[depth - 1];
        int best_so_far = (neg_prev > g) ? neg_prev : g;
        if (best_so_far < 0) {
            depth++;
            break;
        }

        int lva_p = board[lva_sq];
        int tr = to_sq >> 3;
        if ((lva_p == WP && tr == 7) || (lva_p == BP && tr == 0)) {
            on_target_val = PIECE_VAL[WQ];
        } else {
            on_target_val = PIECE_VAL[lva_p];
        }
        clear_occ(&occ_lo, &occ_hi, lva_sq);
        cur_side = 1 - cur_side;
        depth++;
    }

    for (int k = depth - 1; k >= 1; k--) {
        int a = -gain[k - 1];
        int b = gain[k];
        int mx = (a > b) ? a : b;
        gain[k - 1] = -mx;
    }

    return gain[0];
}

static int is_square_attacked(const int board[64], int sq, int by_side) {
    uint32_t occ_lo = 0U;
    uint32_t occ_hi = 0U;
    build_occ(board, &occ_lo, &occ_hi);
    return find_lva(board, occ_lo, occ_hi, sq, by_side) >= 0 ? 1 : 0;
}

static int find_king(const int board[64], int side) {
    int k = make_piece(side, 6);
    for (int sq = 0; sq < 64; sq++) {
        if (board[sq] == k) return sq;
    }
    return -1;
}

static int in_check(const int board[64], int side) {
    int ksq = find_king(board, side);
    if (ksq < 0) return 0;
    return is_square_attacked(board, ksq, 1 - side);
}

/*
 * Static position evaluation (centipawns from `side`-to-move's perspective).
 * Includes material, rank/file piece-square bonuses, bishop pair, and rook
 * open/semi-open file bonuses.
 */
static int pst_bonus(int ptype, int r, int f) {
    int center_f = (f <= 3) ? f : (7 - f);
    int center_r = (r <= 3) ? r : (7 - r);
    if (ptype == 1) {
        /* Pawn advancement + central files */
        return r * 6 + center_f * 4;
    } else if (ptype == 2) {
        /* Knight centralization */
        return (center_r + center_f) * 8 - 16;
    } else if (ptype == 3) {
        /* Bishop centralization + long diagonals */
        return (center_r + center_f) * 5 - 8;
    } else if (ptype == 4) {
        /* Rook on 7th rank + central files */
        int r7 = (r == 6) ? 22 : 0;
        return r7 + center_f * 3;
    } else if (ptype == 5) {
        /* Queen mild centralization */
        return (center_r + center_f) * 3 - 6;
    } else if (ptype == 6) {
        /* King safety on back rank corners */
        return (3 - center_f) * 5 - r * 4;
    }
    return 0;
}

static int eval_pos(const int board[64], int side) {
    int wp_file[8] = {0, 0, 0, 0, 0, 0, 0, 0};
    int bp_file[8] = {0, 0, 0, 0, 0, 0, 0, 0};
    int wb_cnt = 0;
    int bb_cnt = 0;
    int score = 0;

    for (int sq = 0; sq < 64; sq++) {
        int p = board[sq];
        if (p == EMPTY) continue;
        int f = sq & 7;
        if (p == WP) wp_file[f]++;
        else if (p == BP) bp_file[f]++;
        else if (p == WB) wb_cnt++;
        else if (p == BB) bb_cnt++;
    }

    for (int sq = 0; sq < 64; sq++) {
        int p = board[sq];
        if (p == EMPTY) continue;
        int r = sq >> 3;
        int f = sq & 7;
        int ps = piece_side(p);
        int pt = piece_type(p);
        int rel_r = (ps == SIDE_WHITE) ? r : (7 - r);
        int val = PIECE_VAL[p] + pst_bonus(pt, rel_r, f);

        if (pt == 4) {
            /* Rook open / semi-open file bonus */
            int own_p = (ps == SIDE_WHITE) ? wp_file[f] : bp_file[f];
            int opp_p = (ps == SIDE_WHITE) ? bp_file[f] : wp_file[f];
            if (own_p == 0 && opp_p == 0) val += 18;
            else if (own_p == 0) val += 10;
        } else if (pt == 1) {
            /* Passed-file pawn bonus */
            int opp_p = (ps == SIDE_WHITE) ? bp_file[f] : wp_file[f];
            if (opp_p == 0 && rel_r >= 4) val += (rel_r - 3) * 12;
        }

        if (ps == SIDE_WHITE) score += val;
        else score -= val;
    }

    if (wb_cnt >= 2) score += 30;
    if (bb_cnt >= 2) score -= 30;

    return side == SIDE_WHITE ? score : -score;
}

/*
 * Move encoding: from_sq | (to_sq << 6) | (promo << 12)
 */
static inline int encode_move(int from_sq, int to_sq, int promo) {
    return from_sq + (to_sq << 6) + (promo << 12);
}

static int gen_captures(const int board[64], int side, int moves[MAX_CAPS]) {
    int cnt = 0;
    int opp = 1 - side;

    for (int sq = 0; sq < 64; sq++) {
        int p = board[sq];
        if (p == EMPTY || piece_side(p) != side) continue;
        int pt = piece_type(p);
        int r = sq >> 3;
        int f = sq & 7;

        if (pt == 1) {
            int nr = (side == SIDE_WHITE) ? (r + 1) : (r - 1);
            int is_promo = (side == SIDE_WHITE) ? (nr == 7) : (nr == 0);
            if (nr >= 0 && nr < 8) {
                /* Quiet queen promotion */
                if (is_promo) {
                    int nsq = (nr << 3) + f;
                    if (board[nsq] == EMPTY && cnt < MAX_CAPS) {
                        moves[cnt++] = encode_move(sq, nsq, 1);
                    }
                }
                /* Diagonal captures */
                if (f > 0) {
                    int nsq = (nr << 3) + (f - 1);
                    if (piece_side(board[nsq]) == opp && cnt < MAX_CAPS) {
                        moves[cnt++] = encode_move(sq, nsq, is_promo ? 1 : 0);
                    }
                }
                if (f < 7) {
                    int nsq = (nr << 3) + (f + 1);
                    if (piece_side(board[nsq]) == opp && cnt < MAX_CAPS) {
                        moves[cnt++] = encode_move(sq, nsq, is_promo ? 1 : 0);
                    }
                }
            }
        } else if (pt == 2) {
            for (int i = 0; i < 8; i++) {
                int nr = r + KNIGHT_DR[i];
                int nf = f + KNIGHT_DF[i];
                if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
                    int nsq = (nr << 3) + nf;
                    if (piece_side(board[nsq]) == opp && cnt < MAX_CAPS) {
                        moves[cnt++] = encode_move(sq, nsq, 0);
                    }
                }
            }
        } else if (pt == 3 || pt == 4 || pt == 5) {
            if (pt == 3 || pt == 5) {
                for (int d = 0; d < 4; d++) {
                    int nr = r + BISHOP_DR[d];
                    int nf = f + BISHOP_DF[d];
                    while (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
                        int nsq = (nr << 3) + nf;
                        int tp = board[nsq];
                        if (tp != EMPTY) {
                            if (piece_side(tp) == opp && cnt < MAX_CAPS) {
                                moves[cnt++] = encode_move(sq, nsq, 0);
                            }
                            break;
                        }
                        nr += BISHOP_DR[d];
                        nf += BISHOP_DF[d];
                    }
                }
            }
            if (pt == 4 || pt == 5) {
                for (int d = 0; d < 4; d++) {
                    int nr = r + ROOK_DR[d];
                    int nf = f + ROOK_DF[d];
                    while (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
                        int nsq = (nr << 3) + nf;
                        int tp = board[nsq];
                        if (tp != EMPTY) {
                            if (piece_side(tp) == opp && cnt < MAX_CAPS) {
                                moves[cnt++] = encode_move(sq, nsq, 0);
                            }
                            break;
                        }
                        nr += ROOK_DR[d];
                        nf += ROOK_DF[d];
                    }
                }
            }
        } else if (pt == 6) {
            for (int i = 0; i < 8; i++) {
                int nr = r + KING_DR[i];
                int nf = f + KING_DF[i];
                if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
                    int nsq = (nr << 3) + nf;
                    if (piece_side(board[nsq]) == opp && cnt < MAX_CAPS) {
                        moves[cnt++] = encode_move(sq, nsq, 0);
                    }
                }
            }
        }
    }

    return cnt;
}

typedef struct {
    int64_t qnodes;
    int64_t see_evals;
    int64_t see_pos;
    int64_t see_neg;
    int64_t see_prunes;
    int64_t delta_prunes;
    int64_t sp_cuts;
} QStats;

static int qsearch(int board[64], int side, int alpha, int beta, int qply, QStats *st) {
    st->qnodes++;
    int stand_pat = eval_pos(board, side);
    if (qply >= Q_MAX_PLY) {
        return stand_pat;
    }

    int checked = in_check(board, side);
    if (!checked) {
        if (stand_pat >= beta) {
            st->sp_cuts++;
            return beta;
        }
        if (stand_pat + BIG_DELTA < alpha) {
            st->delta_prunes++;
            return alpha;
        }
        if (stand_pat > alpha) {
            alpha = stand_pat;
        }
    }

    int moves[MAX_CAPS];
    int scores[MAX_CAPS];
    int n_caps = gen_captures(board, side, moves);
    int kept = 0;

    for (int i = 0; i < n_caps; i++) {
        int mv = moves[i];
        int from_sq = mv & 63;
        int to_sq = (mv >> 6) & 63;
        int promo = (mv >> 12) & 1;
        int victim = board[to_sq];
        int attacker = board[from_sq];

        int see_v = see_capture(board, from_sq, to_sq, promo, side);
        st->see_evals++;
        if (see_v >= 0) st->see_pos++;
        else st->see_neg++;

        if (!checked) {
            if (see_v < 0) {
                st->see_prunes++;
                continue;
            }
            int p_bonus = promo ? (PIECE_VAL[WQ] - PIECE_VAL[WP]) : 0;
            if (stand_pat + PIECE_VAL[victim] + p_bonus + DELTA_MARGIN < alpha) {
                st->delta_prunes++;
                continue;
            }
        }

        int mvv_lva = PIECE_VAL[victim] * 10 - PIECE_VAL[attacker] + (promo ? 8000 : 0);
        moves[kept] = mv;
        scores[kept] = see_v * 16 + mvv_lva;
        kept++;
    }

    int any_legal = 0;

    /* Deterministic selection-sort ordering + search */
    for (int i = 0; i < kept; i++) {
        int best_j = i;
        for (int j = i + 1; j < kept; j++) {
            if (scores[j] > scores[best_j]) {
                best_j = j;
            }
        }
        if (best_j != i) {
            int tm = moves[i];
            moves[i] = moves[best_j];
            moves[best_j] = tm;
            int ts = scores[i];
            scores[i] = scores[best_j];
            scores[best_j] = ts;
        }

        int mv = moves[i];
        int from_sq = mv & 63;
        int to_sq = (mv >> 6) & 63;
        int promo = (mv >> 12) & 1;

        int orig_from = board[from_sq];
        int orig_to = board[to_sq];
        board[from_sq] = EMPTY;
        board[to_sq] = promo ? make_piece(side, 5) : orig_from;

        int sc = -INF_SCORE;
        int legal = !in_check(board, side);
        if (legal) {
            sc = -qsearch(board, 1 - side, -beta, -alpha, qply + 1, st);
        }

        board[from_sq] = orig_from;
        board[to_sq] = orig_to;

        if (legal) {
            any_legal = 1;
            if (sc >= beta) {
                return beta;
            }
            if (sc > alpha) {
                alpha = sc;
            }
        }
    }

    if (checked && !any_legal) {
        return stand_pat;
    }
    return alpha;
}

static inline int sq_rf(int r, int f) {
    return (r << 3) + f;
}

static void clear_board(int board[64]) {
    for (int i = 0; i < 64; i++) board[i] = EMPTY;
}

/*
 * 16 deterministic tactical chess positions exercising X-ray batteries,
 * SEE positive/negative swaps, pawn promotion captures, pins, and deep
 * quiescence capture chains.
 */
static int load_position(int idx, int board[64]) {
    clear_board(board);
    if (idx == 0) {
        /* Pos 0: Classic d-file R+Q X-ray battery vs R+N+P defense */
        board[sq_rf(0, 6)] = WK;
        board[sq_rf(0, 3)] = WQ;
        board[sq_rf(1, 3)] = WR;
        board[sq_rf(2, 5)] = WN;
        board[sq_rf(1, 5)] = WP;
        board[sq_rf(1, 6)] = WP;
        board[sq_rf(1, 7)] = WP;
        board[sq_rf(3, 4)] = WP;
        board[sq_rf(7, 6)] = BK;
        board[sq_rf(7, 3)] = BR;
        board[sq_rf(6, 3)] = BQ;
        board[sq_rf(4, 3)] = BN;
        board[sq_rf(5, 4)] = BP;
        board[sq_rf(6, 5)] = BP;
        board[sq_rf(6, 6)] = BP;
        board[sq_rf(6, 7)] = BP;
        return SIDE_WHITE;
    } else if (idx == 1) {
        /* Pos 1: Diagonal B+Q battery targeting f7 / e6 */
        board[sq_rf(0, 6)] = WK;
        board[sq_rf(1, 1)] = WQ;
        board[sq_rf(2, 2)] = WB;
        board[sq_rf(4, 6)] = WN;
        board[sq_rf(0, 4)] = WR;
        board[sq_rf(1, 5)] = WP;
        board[sq_rf(1, 6)] = WP;
        board[sq_rf(3, 3)] = WP;
        board[sq_rf(7, 6)] = BK;
        board[sq_rf(7, 5)] = BR;
        board[sq_rf(6, 4)] = BQ;
        board[sq_rf(5, 5)] = BN;
        board[sq_rf(6, 5)] = BP;
        board[sq_rf(6, 6)] = BP;
        board[sq_rf(4, 4)] = BP;
        return SIDE_WHITE;
    } else if (idx == 2) {
        /* Pos 2: Central e4/d5 6-piece tactical melee */
        board[sq_rf(0, 6)] = WK;
        board[sq_rf(0, 4)] = WR;
        board[sq_rf(1, 4)] = WQ;
        board[sq_rf(2, 2)] = WN;
        board[sq_rf(2, 5)] = WN;
        board[sq_rf(3, 2)] = WB;
        board[sq_rf(3, 4)] = WP;
        board[sq_rf(2, 3)] = WP;
        board[sq_rf(1, 5)] = WP;
        board[sq_rf(7, 6)] = BK;
        board[sq_rf(7, 4)] = BR;
        board[sq_rf(6, 3)] = BQ;
        board[sq_rf(5, 2)] = BN;
        board[sq_rf(5, 5)] = BN;
        board[sq_rf(5, 1)] = BB;
        board[sq_rf(4, 3)] = BP;
        board[sq_rf(5, 4)] = BP;
        return SIDE_WHITE;
    } else if (idx == 3) {
        /* Pos 3: Poisoned queen/rook captures (tests SEE < 0 pruning) */
        board[sq_rf(0, 6)] = WK;
        board[sq_rf(3, 3)] = WQ;
        board[sq_rf(0, 0)] = WR;
        board[sq_rf(2, 5)] = WB;
        board[sq_rf(1, 6)] = WP;
        board[sq_rf(1, 7)] = WP;
        board[sq_rf(7, 6)] = BK;
        board[sq_rf(6, 6)] = BP;
        board[sq_rf(5, 5)] = BP;
        board[sq_rf(4, 4)] = BP;
        board[sq_rf(5, 3)] = BN;
        board[sq_rf(7, 3)] = BR;
        board[sq_rf(6, 4)] = BQ;
        board[sq_rf(4, 2)] = BB;
        return SIDE_WHITE;
    } else if (idx == 4) {
        /* Pos 4: 7th-rank pawn promotion + capture race */
        board[sq_rf(1, 6)] = WK;
        board[sq_rf(6, 1)] = WP;
        board[sq_rf(6, 4)] = WP;
        board[sq_rf(0, 1)] = WR;
        board[sq_rf(4, 5)] = WN;
        board[sq_rf(7, 6)] = BK;
        board[sq_rf(7, 0)] = BR;
        board[sq_rf(7, 2)] = BB;
        board[sq_rf(7, 5)] = BR;
        board[sq_rf(1, 0)] = BP;
        board[sq_rf(5, 3)] = BN;
        board[sq_rf(6, 6)] = BP;
        return SIDE_WHITE;
    } else if (idx == 5) {
        /* Pos 5: Black to move — counter-battery on e-file */
        board[sq_rf(0, 6)] = WK;
        board[sq_rf(0, 4)] = WR;
        board[sq_rf(1, 4)] = WB;
        board[sq_rf(2, 4)] = WN;
        board[sq_rf(1, 3)] = WP;
        board[sq_rf(1, 5)] = WP;
        board[sq_rf(2, 6)] = WP;
        board[sq_rf(7, 6)] = BK;
        board[sq_rf(7, 4)] = BR;
        board[sq_rf(6, 4)] = BQ;
        board[sq_rf(4, 3)] = BN;
        board[sq_rf(4, 5)] = BP;
        board[sq_rf(5, 2)] = BB;
        board[sq_rf(6, 6)] = BP;
        return SIDE_BLACK;
    } else if (idx == 6) {
        /* Pos 6: Double knight fork & rook cross-captures */
        board[sq_rf(0, 6)] = WK;
        board[sq_rf(4, 3)] = WN;
        board[sq_rf(3, 5)] = WN;
        board[sq_rf(1, 3)] = WR;
        board[sq_rf(1, 1)] = WB;
        board[sq_rf(1, 6)] = WP;
        board[sq_rf(7, 6)] = BK;
        board[sq_rf(6, 2)] = BQ;
        board[sq_rf(6, 4)] = BR;
        board[sq_rf(5, 5)] = BR;
        board[sq_rf(4, 4)] = BB;
        board[sq_rf(5, 2)] = BP;
        board[sq_rf(6, 6)] = BP;
        return SIDE_WHITE;
    } else if (idx == 7) {
        /* Pos 7: Pin-induced illegal capture filter (king on e1, rook on e8) */
        board[sq_rf(0, 4)] = WK;
        board[sq_rf(2, 4)] = WB;
        board[sq_rf(3, 3)] = WN;
        board[sq_rf(0, 3)] = WR;
        board[sq_rf(1, 5)] = WP;
        board[sq_rf(7, 6)] = BK;
        board[sq_rf(7, 4)] = BR;
        board[sq_rf(4, 2)] = BQ;
        board[sq_rf(4, 5)] = BN;
        board[sq_rf(5, 4)] = BP;
        board[sq_rf(6, 6)] = BP;
        return SIDE_WHITE;
    } else if (idx == 8) {
        /* Pos 8: Sicilian f5/e5/d6 tactical capture storm */
        board[sq_rf(0, 6)] = WK;
        board[sq_rf(0, 5)] = WR;
        board[sq_rf(2, 5)] = WQ;
        board[sq_rf(3, 4)] = WP;
        board[sq_rf(3, 5)] = WP;
        board[sq_rf(4, 3)] = WN;
        board[sq_rf(2, 2)] = WB;
        board[sq_rf(7, 6)] = BK;
        board[sq_rf(7, 5)] = BR;
        board[sq_rf(6, 2)] = BQ;
        board[sq_rf(5, 3)] = BP;
        board[sq_rf(5, 5)] = BN;
        board[sq_rf(4, 4)] = BP;
        board[sq_rf(6, 4)] = BB;
        board[sq_rf(6, 6)] = BP;
        return SIDE_WHITE;
    } else if (idx == 9) {
        /* Pos 9: Black to move — QGD c5/d4 central tension */
        board[sq_rf(0, 6)] = WK;
        board[sq_rf(0, 3)] = WR;
        board[sq_rf(1, 3)] = WQ;
        board[sq_rf(2, 2)] = WP;
        board[sq_rf(3, 3)] = WP;
        board[sq_rf(2, 5)] = WN;
        board[sq_rf(4, 6)] = WB;
        board[sq_rf(7, 6)] = BK;
        board[sq_rf(7, 2)] = BR;
        board[sq_rf(6, 3)] = BQ;
        board[sq_rf(4, 2)] = BP;
        board[sq_rf(4, 3)] = BP;
        board[sq_rf(5, 2)] = BN;
        board[sq_rf(5, 5)] = BN;
        board[sq_rf(6, 4)] = BB;
        return SIDE_BLACK;
    } else if (idx == 10) {
        /* Pos 10: Queen trade with X-ray rook behind queen */
        board[sq_rf(0, 6)] = WK;
        board[sq_rf(0, 3)] = WR;
        board[sq_rf(2, 3)] = WQ;
        board[sq_rf(3, 1)] = WB;
        board[sq_rf(1, 6)] = WP;
        board[sq_rf(1, 7)] = WP;
        board[sq_rf(7, 6)] = BK;
        board[sq_rf(7, 3)] = BR;
        board[sq_rf(5, 3)] = BQ;
        board[sq_rf(4, 5)] = BB;
        board[sq_rf(6, 5)] = BP;
        board[sq_rf(6, 6)] = BP;
        return SIDE_WHITE;
    } else if (idx == 11) {
        /* Pos 11: Endgame rook + passed pawns tactical captures */
        board[sq_rf(2, 5)] = WK;
        board[sq_rf(5, 2)] = WR;
        board[sq_rf(5, 4)] = WP;
        board[sq_rf(4, 6)] = WP;
        board[sq_rf(6, 0)] = WP;
        board[sq_rf(5, 6)] = BK;
        board[sq_rf(5, 0)] = BR;
        board[sq_rf(5, 5)] = BP;
        board[sq_rf(6, 3)] = BP;
        board[sq_rf(1, 2)] = BP;
        return SIDE_WHITE;
    } else if (idx == 12) {
        /* Pos 12: Black to move — bishop pair diagonal crossfire */
        board[sq_rf(0, 6)] = WK;
        board[sq_rf(1, 5)] = WP;
        board[sq_rf(1, 6)] = WP;
        board[sq_rf(2, 2)] = WN;
        board[sq_rf(2, 5)] = WN;
        board[sq_rf(0, 2)] = WR;
        board[sq_rf(1, 3)] = WQ;
        board[sq_rf(7, 6)] = BK;
        board[sq_rf(6, 1)] = BB;
        board[sq_rf(5, 3)] = BB;
        board[sq_rf(6, 5)] = BQ;
        board[sq_rf(7, 3)] = BR;
        board[sq_rf(5, 4)] = BP;
        board[sq_rf(6, 6)] = BP;
        return SIDE_BLACK;
    } else if (idx == 13) {
        /* Pos 13: King-defended tactical cluster (king as last SEE attacker) */
        board[sq_rf(2, 4)] = WK;
        board[sq_rf(3, 4)] = WP;
        board[sq_rf(2, 3)] = WB;
        board[sq_rf(0, 3)] = WR;
        board[sq_rf(5, 4)] = BK;
        board[sq_rf(4, 2)] = BN;
        board[sq_rf(6, 4)] = BR;
        board[sq_rf(4, 5)] = BP;
        board[sq_rf(6, 1)] = BB;
        return SIDE_WHITE;
    } else if (idx == 14) {
        /* Pos 14: Heavy piece 4-rook + 2-queen tactical shootout */
        board[sq_rf(0, 6)] = WK;
        board[sq_rf(0, 2)] = WR;
        board[sq_rf(0, 4)] = WR;
        board[sq_rf(2, 4)] = WQ;
        board[sq_rf(3, 2)] = WB;
        board[sq_rf(1, 6)] = WP;
        board[sq_rf(1, 7)] = WP;
        board[sq_rf(7, 6)] = BK;
        board[sq_rf(7, 2)] = BR;
        board[sq_rf(7, 4)] = BR;
        board[sq_rf(5, 4)] = BQ;
        board[sq_rf(4, 2)] = BN;
        board[sq_rf(6, 6)] = BP;
        board[sq_rf(6, 7)] = BP;
        return SIDE_BLACK;
    } else {
        /* Pos 15: In-check evasion via tactical capture */
        board[sq_rf(0, 6)] = WK;
        board[sq_rf(1, 5)] = WP;
        board[sq_rf(1, 7)] = WP;
        board[sq_rf(0, 3)] = WR;
        board[sq_rf(2, 4)] = WN;
        board[sq_rf(2, 2)] = WQ;
        board[sq_rf(7, 6)] = BK;
        board[sq_rf(3, 3)] = BB;
        board[sq_rf(7, 4)] = BR;
        board[sq_rf(4, 5)] = BQ;
        board[sq_rf(5, 5)] = BN;
        board[sq_rf(6, 6)] = BP;
        return SIDE_WHITE;
    }
}

static int parse_pos_int(const char *s, int fallback) {
    if (!s || s[0] == '\0') return fallback;
    int64_t acc = 0;
    int any = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        char c = s[i];
        if (c < '0' || c > '9') return fallback;
        acc = acc * 10 + (int64_t)(c - '0');
        if (acc > 1000000) acc = 1000000;
        any = 1;
    }
    return (any && acc >= 1) ? (int)acc : fallback;
}

static int parse_cli_scale(int argc, char **argv) {
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            return parse_pos_int(argv[i + 1], 1);
        }
        if (argv[i][0] != '-') {
            return parse_pos_int(argv[i], 1);
        }
    }
    return 1;
}

int main(int argc, char **argv) {
    int scale = parse_cli_scale(argc, argv);
    int reps = scale * REPS_PER_SCALE;
    int64_t total_pos = (int64_t)reps * (int64_t)NUM_POSITIONS;

    Hash64 h = fnv_init();
    int64_t tot_qnodes = 0;
    int64_t tot_see_evals = 0;
    int64_t tot_see_pos = 0;
    int64_t tot_see_neg = 0;
    int64_t tot_see_prunes = 0;
    int64_t tot_delta_prunes = 0;
    int64_t tot_sp_cuts = 0;
    int64_t tot_score = 0;
    int64_t tot_ok = 0;

    int board[64];
    int root_caps[MAX_CAPS];

    for (int r = 0; r < reps; r++) {
        for (int p = 0; p < NUM_POSITIONS; p++) {
            int side = load_position(p, board);
            /* Root SEE verification sweep over all pseudo-legal captures */
            int n_root = gen_captures(board, side, root_caps);
            int64_t root_see_sum = 0;
            QStats st = {0, 0, 0, 0, 0, 0, 0};

            for (int ci = 0; ci < n_root; ci++) {
                int mv = root_caps[ci];
                int fr = mv & 63;
                int to = (mv >> 6) & 63;
                int pr = (mv >> 12) & 1;
                int sv = see_capture(board, fr, to, pr, side);
                root_see_sum += sv;
                st.see_evals++;
                if (sv >= 0) st.see_pos++;
                else st.see_neg++;
            }

            /* Full Quiescence tactical capture search */
            int qscore = qsearch(board, side, -INF_SCORE, INF_SCORE, 0, &st);

            int ok = (st.qnodes > 0 && st.see_evals > 0 && qscore > -INF_SCORE && qscore < INF_SCORE) ? 1 : 0;
            tot_ok += ok;
            tot_qnodes += st.qnodes;
            tot_see_evals += st.see_evals;
            tot_see_pos += st.see_pos;
            tot_see_neg += st.see_neg;
            tot_see_prunes += st.see_prunes;
            tot_delta_prunes += st.delta_prunes;
            tot_sp_cuts += st.sp_cuts;
            tot_score += (int64_t)qscore + root_see_sum;

            h = fnv_i64(h, (int64_t)p);
            h = fnv_i64(h, (int64_t)n_root);
            h = fnv_i64(h, root_see_sum);
            h = fnv_i64(h, (int64_t)qscore);
            h = fnv_i64(h, st.qnodes);
            h = fnv_i64(h, st.see_evals);
            h = fnv_i64(h, st.see_prunes);
            h = fnv_i64(h, st.delta_prunes);
            h = fnv_i64(h, st.sp_cuts);
        }
    }

    int all_ok = (tot_ok == total_pos && tot_see_prunes > 0 && tot_sp_cuts > 0) ? 1 : 0;

    printf(
        "search_chess_quiescence_see scale=%d positions=%" PRId64
        " see_evals=%" PRId64 " see_pos=%" PRId64 " see_neg=%" PRId64
        " qnodes=%" PRId64 " see_prunes=%" PRId64 " delta_prunes=%" PRId64
        " sp_cuts=%" PRId64 " score_sum=%" PRId64
        " verify_ok=%" PRId64 "/%" PRId64 " checksum=%08" PRIx32 "%08" PRIx32 "\n",
        scale,
        total_pos,
        tot_see_evals,
        tot_see_pos,
        tot_see_neg,
        tot_qnodes,
        tot_see_prunes,
        tot_delta_prunes,
        tot_sp_cuts,
        tot_score,
        tot_ok,
        total_pos,
        h.hi,
        h.lo
    );

    return all_ok ? 0 : 1;
}
