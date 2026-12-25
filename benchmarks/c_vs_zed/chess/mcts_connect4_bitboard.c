#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#define NUM_POS 8
#define AB_DEPTH 15
#define MCTS_SIMS 4096
#define ROLLOUT_MAX_PLIES 16
#define MAX_MCTS_NODES 4112
#define TT_SIZE 65536
#define TT_MASK (TT_SIZE - 1)
#define FULL_MASK 279258638311359ULL
#define WIN_SCORE 10000
#define INF_SCORE 100000
#define TT_EXACT 1
#define TT_LOWER 2
#define TT_UPPER 3
#define UCB_C 1.4142135623730951
#define RNG_INIT 2463534242U
#define ZOBRIST_SEED 1357924681U
#define Z60_MASK 1152921504606846975ULL
#define FNV64_OFF_HI 3421674724ULL
#define FNV64_OFF_LO 2216829733ULL
#define U32_MASK 4294967295ULL
#define U24_MASK 16777215ULL

typedef struct {
    uint64_t hi;
    uint64_t lo;
} Fnv64;

typedef struct {
    uint64_t tt_key[TT_SIZE];
    int64_t tt_val[TT_SIZE];
    int64_t tt_depth[TT_SIZE];
    int64_t tt_flag[TT_SIZE];
    int64_t tt_move[TT_SIZE];
    uint64_t z_p0[49];
    uint64_t z_p1[49];
    uint64_t z_turn;
    int64_t ab_nodes;
    int64_t tt_hits;
    int64_t tt_cutoffs;
} Solver;

typedef struct {
    uint64_t n_pos[MAX_MCTS_NODES];
    uint64_t n_mask[MAX_MCTS_NODES];
    int64_t n_side[MAX_MCTS_NODES];
    int64_t n_parent[MAX_MCTS_NODES];
    int64_t n_visits[MAX_MCTS_NODES];
    double n_val[MAX_MCTS_NODES];
    int64_t n_term[MAX_MCTS_NODES];
    int64_t n_untried[MAX_MCTS_NODES];
    int64_t n_child[MAX_MCTS_NODES * 7];
    int64_t node_cnt;
} MctsTree;

static inline int64_t col_at(int64_t k) {
    static const int64_t order[7] = {3, 2, 4, 1, 5, 0, 6};
    return order[k];
}

static inline Fnv64 fnv64_init(void) {
    Fnv64 h = {FNV64_OFF_HI, FNV64_OFF_LO};
    return h;
}

static inline Fnv64 fnv64_byte(Fnv64 h, uint64_t b) {
    uint64_t xlo = h.lo ^ (b & 255ULL);
    uint64_t carry = (xlo * 435ULL) >> 32;
    uint64_t sh_hi = (xlo & U24_MASK) * 256ULL;
    Fnv64 out;
    out.hi = (h.hi * 435ULL + carry + sh_hi) & U32_MASK;
    out.lo = (xlo * 435ULL) & U32_MASK;
    return out;
}

static inline Fnv64 fnv64_u32(Fnv64 h, uint64_t v) {
    h = fnv64_byte(h, v & 255ULL);
    h = fnv64_byte(h, (v >> 8) & 255ULL);
    h = fnv64_byte(h, (v >> 16) & 255ULL);
    h = fnv64_byte(h, (v >> 24) & 255ULL);
    return h;
}

static inline uint32_t xorshift32(uint32_t s) {
    uint32_t s1 = s ^ (s << 13);
    uint32_t s2 = s1 ^ (s1 >> 17);
    return s2 ^ (s2 << 5);
}

static double det_ln(double x) {
    double m = x;
    int64_t k = 0;
    while (m >= 1.4142135623730951) {
        m *= 0.5;
        k += 1;
    }
    while (m < 0.7071067811865476) {
        m *= 2.0;
        k -= 1;
    }
    double t = (m - 1.0) / (m + 1.0);
    double t2 = t * t;
    double s = t;
    double p = t;
    for (int64_t i = 1; i <= 7; i++) {
        p *= t2;
        s += p / (double)(2 * i + 1);
    }
    return 2.0 * s + (double)k * 0.6931471805599453;
}

static inline int can_play(uint64_t mask, int64_t c) {
    return (mask & (1ULL << (c * 7 + 5))) == 0;
}

static inline uint64_t play_col_mask(uint64_t mask, int64_t c) {
    return mask | (mask + (1ULL << (c * 7)));
}

static inline int64_t col_top_bit(uint64_t mask, int64_t c) {
    int64_t base = c * 7;
    for (int64_t r = 0; r < 6; r++) {
        if ((mask & (1ULL << (base + r))) == 0) {
            return base + r;
        }
    }
    return base + 5;
}

static inline int is_win(uint64_t pos) {
    uint64_t m1 = pos & (pos >> 1);
    if (m1 & (m1 >> 2)) return 1;
    uint64_t m7 = pos & (pos >> 7);
    if (m7 & (m7 >> 14)) return 1;
    uint64_t m8 = pos & (pos >> 8);
    if (m8 & (m8 >> 16)) return 1;
    uint64_t m6 = pos & (pos >> 6);
    return (m6 & (m6 >> 12)) != 0;
}

static inline int64_t popcount49(uint64_t x) {
    int64_t cnt = 0;
    uint64_t v = x;
    while (v != 0) {
        v &= (v - 1ULL);
        cnt += 1;
    }
    return cnt;
}

static uint64_t winning_spots(uint64_t pos, uint64_t mask) {
    uint64_t r = (pos << 1) & (pos << 2) & (pos << 3);

    uint64_t p = (pos << 7) & (pos << 14);
    r |= p & (pos << 21);
    r |= p & (pos >> 7);
    p = (pos >> 7) & (pos >> 14);
    r |= p & (pos << 7);
    r |= p & (pos >> 21);

    p = (pos << 6) & (pos << 12);
    r |= p & (pos << 18);
    r |= p & (pos >> 6);
    p = (pos >> 6) & (pos >> 12);
    r |= p & (pos << 6);
    r |= p & (pos >> 18);

    p = (pos << 8) & (pos << 16);
    r |= p & (pos << 24);
    r |= p & (pos >> 8);
    p = (pos >> 8) & (pos >> 16);
    r |= p & (pos << 8);
    r |= p & (pos >> 24);

    return r & (FULL_MASK ^ mask);
}

static int64_t eval_position(uint64_t pos, uint64_t mask) {
    uint64_t opp = pos ^ mask;
    uint64_t my_threats = winning_spots(pos, mask);
    uint64_t opp_threats = winning_spots(opp, mask);
    int64_t my_cnt = popcount49(my_threats);
    int64_t opp_cnt = popcount49(opp_threats);

    uint64_t playable = (mask + 4432676798593ULL) & FULL_MASK;
    int64_t my_imm = popcount49(my_threats & playable);
    int64_t opp_imm = popcount49(opp_threats & playable);

    static const int64_t col_w[7] = {2, 5, 9, 14, 9, 5, 2};
    int64_t pos_score = 0;
    for (int64_t c = 0; c < 7; c++) {
        uint64_t cm = 63ULL << (c * 7);
        int64_t mine = popcount49(pos & cm);
        int64_t theirs = popcount49(opp & cm);
        pos_score += (mine - theirs) * col_w[c];
    }

    return pos_score + (my_cnt - opp_cnt) * 42 + (my_imm - opp_imm) * 110;
}

static void init_zobrist(Solver *sv) {
    uint32_t rng = ZOBRIST_SEED;
    for (int64_t i = 0; i < 49; i++) {
        rng = xorshift32(rng);
        uint64_t hi = (uint64_t)(rng & 268435455U);
        rng = xorshift32(rng);
        uint64_t lo = (uint64_t)rng;
        sv->z_p0[i] = ((hi << 32) | lo) | 1ULL;

        rng = xorshift32(rng);
        uint64_t hi2 = (uint64_t)(rng & 268435455U);
        rng = xorshift32(rng);
        uint64_t lo2 = (uint64_t)rng;
        sv->z_p1[i] = ((hi2 << 32) | lo2) | 1ULL;
    }
    rng = xorshift32(rng);
    uint64_t thi = (uint64_t)(rng & 268435455U);
    rng = xorshift32(rng);
    uint64_t tlo = (uint64_t)rng;
    sv->z_turn = ((thi << 32) | tlo) & Z60_MASK;
}

static void clear_tt(Solver *sv) {
    for (int64_t i = 0; i < TT_SIZE; i++) {
        sv->tt_key[i] = 0;
        sv->tt_val[i] = 0;
        sv->tt_depth[i] = 0;
        sv->tt_flag[i] = 0;
        sv->tt_move[i] = -1;
    }
}

static uint64_t compute_zobrist(const Solver *sv, uint64_t pos, uint64_t mask, int64_t side) {
    uint64_t p0 = (side == 0) ? pos : (pos ^ mask);
    uint64_t p1 = (side == 0) ? (pos ^ mask) : pos;
    uint64_t h = (side == 1) ? sv->z_turn : 0ULL;
    for (int64_t i = 0; i < 49; i++) {
        uint64_t bit = 1ULL << i;
        if (p0 & bit) h ^= sv->z_p0[i];
        if (p1 & bit) h ^= sv->z_p1[i];
    }
    return h | 1ULL;
}

static inline uint64_t step_zobrist(const Solver *sv, uint64_t key, int64_t side, int64_t bit) {
    uint64_t z = (side == 0) ? sv->z_p0[bit] : sv->z_p1[bit];
    return (key ^ z ^ sv->z_turn) | 1ULL;
}

static int64_t negamax(
    Solver *sv,
    uint64_t pos,
    uint64_t mask,
    int64_t side,
    uint64_t key,
    int64_t depth,
    int64_t ply,
    int64_t alpha,
    int64_t beta
) {
    sv->ab_nodes += 1;

    if (mask == FULL_MASK) {
        return 0;
    }

    for (int64_t k = 0; k < 7; k++) {
        int64_t c = col_at(k);
        if (can_play(mask, c)) {
            uint64_t nm = play_col_mask(mask, c);
            uint64_t np = pos | (nm ^ mask);
            if (is_win(np)) {
                return WIN_SCORE - ply;
            }
        }
    }

    if (depth <= 0) {
        return eval_position(pos, mask);
    }

    int64_t orig_alpha = alpha;
    int64_t idx = (int64_t)(key & (uint64_t)TT_MASK);
    int64_t tt_mv = -1;

    if (sv->tt_key[idx] == key && sv->tt_flag[idx] != 0) {
        sv->tt_hits += 1;
        tt_mv = sv->tt_move[idx];
        if (sv->tt_depth[idx] >= depth) {
            int64_t tv = sv->tt_val[idx];
            int64_t tf = sv->tt_flag[idx];
            if (tf == TT_EXACT) {
                sv->tt_cutoffs += 1;
                return tv;
            } else if (tf == TT_LOWER) {
                if (tv > alpha) alpha = tv;
            } else if (tf == TT_UPPER) {
                if (tv < beta) beta = tv;
            }
            if (alpha >= beta) {
                sv->tt_cutoffs += 1;
                return tv;
            }
        }
    }

    int64_t order[7];
    int64_t mcnt = 0;
    if (tt_mv >= 0 && tt_mv < 7 && can_play(mask, tt_mv)) {
        order[mcnt++] = tt_mv;
    }
    for (int64_t k = 0; k < 7; k++) {
        int64_t c = col_at(k);
        if (c != tt_mv && can_play(mask, c)) {
            order[mcnt++] = c;
        }
    }

    int64_t best_sc = -INF_SCORE;
    int64_t best_col = order[0];
    int64_t a = alpha;

    for (int64_t i = 0; i < mcnt; i++) {
        int64_t c = order[i];
        int64_t b = col_top_bit(mask, c);
        uint64_t nm = play_col_mask(mask, c);
        uint64_t opp_pos = pos ^ mask;
        uint64_t nkey = step_zobrist(sv, key, side, b);
        int64_t sc = -negamax(sv, opp_pos, nm, 1 - side, nkey, depth - 1, ply + 1, -beta, -a);
        if (sc > best_sc) {
            best_sc = sc;
            best_col = c;
        }
        if (sc > a) {
            a = sc;
        }
        if (a >= beta) {
            break;
        }
    }

    if (sv->tt_flag[idx] == 0 || depth >= sv->tt_depth[idx]) {
        sv->tt_key[idx] = key;
        sv->tt_val[idx] = best_sc;
        sv->tt_depth[idx] = depth;
        sv->tt_move[idx] = best_col;
        if (best_sc <= orig_alpha) {
            sv->tt_flag[idx] = TT_UPPER;
        } else if (best_sc >= beta) {
            sv->tt_flag[idx] = TT_LOWER;
        } else {
            sv->tt_flag[idx] = TT_EXACT;
        }
    }

    return best_sc;
}

static void solve_ab(
    Solver *sv,
    uint64_t pos,
    uint64_t mask,
    int64_t side,
    int64_t *out_col,
    int64_t *out_score
) {
    clear_tt(sv);
    uint64_t key = compute_zobrist(sv, pos, mask, side);
    int64_t best_col = 3;
    int64_t best_sc = 0;

    for (int64_t d = 1; d <= AB_DEPTH; d++) {
        int64_t idx = (int64_t)(key & (uint64_t)TT_MASK);
        int64_t pv_col = (sv->tt_key[idx] == key && sv->tt_move[idx] >= 0) ? sv->tt_move[idx] : best_col;
        int64_t order[7];
        int64_t mcnt = 0;
        if (pv_col >= 0 && pv_col < 7 && can_play(mask, pv_col)) {
            order[mcnt++] = pv_col;
        }
        for (int64_t k = 0; k < 7; k++) {
            int64_t c = col_at(k);
            if (c != pv_col && can_play(mask, c)) {
                order[mcnt++] = c;
            }
        }

        int64_t alpha = -INF_SCORE;
        int64_t beta = INF_SCORE;
        int64_t iter_best_sc = -INF_SCORE;
        int64_t iter_best_col = order[0];

        for (int64_t i = 0; i < mcnt; i++) {
            int64_t c = order[i];
            int64_t b = col_top_bit(mask, c);
            uint64_t nm = play_col_mask(mask, c);
            uint64_t np = pos | (nm ^ mask);
            int64_t sc;
            if (is_win(np)) {
                sc = WIN_SCORE;
            } else {
                uint64_t opp_pos = pos ^ mask;
                uint64_t nkey = step_zobrist(sv, key, side, b);
                sc = -negamax(sv, opp_pos, nm, 1 - side, nkey, d - 1, 1, -beta, -alpha);
            }
            if (sc > iter_best_sc) {
                iter_best_sc = sc;
                iter_best_col = c;
            }
            if (sc > alpha) {
                alpha = sc;
            }
        }

        best_sc = iter_best_sc;
        best_col = iter_best_col;
        sv->tt_key[idx] = key;
        sv->tt_val[idx] = best_sc;
        sv->tt_depth[idx] = d;
        sv->tt_flag[idx] = TT_EXACT;
        sv->tt_move[idx] = best_col;
    }

    *out_col = best_col;
    *out_score = best_sc;
}

static inline int64_t legal_mask(uint64_t mask) {
    int64_t lm = 0;
    for (int64_t c = 0; c < 7; c++) {
        if (can_play(mask, c)) lm |= (1LL << c);
    }
    return lm;
}

static int64_t mcts_add_node(
    MctsTree *t, uint64_t pos, uint64_t mask, int64_t side, int64_t parent, int64_t term
) {
    int64_t idx = t->node_cnt;
    t->node_cnt = idx + 1;
    t->n_pos[idx] = pos;
    t->n_mask[idx] = mask;
    t->n_side[idx] = side;
    t->n_parent[idx] = parent;
    t->n_visits[idx] = 0;
    t->n_val[idx] = 0.0;
    t->n_term[idx] = term;
    t->n_untried[idx] = (term != 0) ? 0 : legal_mask(mask);
    for (int64_t c = 0; c < 7; c++) {
        t->n_child[idx * 7 + c] = -1;
    }
    return idx;
}

static int64_t mcts_select_child(const MctsTree *t, int64_t u) {
    double ln_p = det_ln((double)t->n_visits[u]);
    int64_t best_ch = -1;
    double best_sc = -1e18;
    for (int64_t k = 0; k < 7; k++) {
        int64_t c = col_at(k);
        int64_t ch = t->n_child[u * 7 + c];
        if (ch >= 0) {
            double vis = (double)t->n_visits[ch];
            double q = t->n_val[ch] / vis;
            double sc = q + UCB_C * sqrt(ln_p / vis);
            if (sc > best_sc) {
                best_sc = sc;
                best_ch = ch;
            }
        }
    }
    return best_ch;
}

static double mcts_rollout(
    uint64_t pos0,
    uint64_t mask0,
    int64_t start_side,
    uint32_t *rng_io,
    int64_t *plies_out
) {
    uint64_t pos = pos0;
    uint64_t mask = mask0;
    int64_t side = start_side;
    uint32_t rng = *rng_io;
    int64_t plies = 0;

    while (plies < ROLLOUT_MAX_PLIES) {
        if (mask == FULL_MASK) {
            *rng_io = rng;
            *plies_out = plies;
            return 0.5;
        }
        int64_t win_col = -1;
        int64_t blk_col = -1;
        int64_t lcols[7];
        int64_t lcnt = 0;
        uint64_t opp = pos ^ mask;

        for (int64_t k = 0; k < 7; k++) {
            int64_t c = col_at(k);
            if (can_play(mask, c)) {
                lcols[lcnt++] = c;
                uint64_t nm = play_col_mask(mask, c);
                uint64_t bit = nm ^ mask;
                if (win_col < 0 && is_win(pos | bit)) {
                    win_col = c;
                }
                if (blk_col < 0 && is_win(opp | bit)) {
                    blk_col = c;
                }
            }
        }

        if (win_col >= 0) {
            plies += 1;
            *rng_io = rng;
            *plies_out = plies;
            return (side == start_side) ? 1.0 : 0.0;
        }

        int64_t chosen;
        if (blk_col >= 0) {
            chosen = blk_col;
        } else {
            rng = xorshift32(rng);
            chosen = lcols[(int64_t)(rng % (uint32_t)lcnt)];
        }

        uint64_t nm = play_col_mask(mask, chosen);
        pos = pos ^ mask;
        mask = nm;
        side = 1 - side;
        plies += 1;
    }

    *rng_io = rng;
    *plies_out = plies;
    int64_t ev = eval_position(pos, mask);
    if (side != start_side) {
        ev = -ev;
    }
    double scaled = 0.5 + (double)ev / 1200.0;
    if (scaled < 0.05) scaled = 0.05;
    if (scaled > 0.95) scaled = 0.95;
    return scaled;
}

static void run_mcts(
    MctsTree *t,
    uint64_t root_pos,
    uint64_t root_mask,
    int64_t root_side,
    uint32_t *rng_io,
    int64_t *best_col_out,
    int64_t *best_vis_out,
    int64_t *nodes_out,
    int64_t *plies_out
) {
    t->node_cnt = 0;
    mcts_add_node(t, root_pos, root_mask, root_side, -1, 0);
    int64_t tot_plies = 0;

    for (int64_t sim = 0; sim < MCTS_SIMS; sim++) {
        int64_t u = 0;
        while (t->n_term[u] == 0 && t->n_untried[u] == 0) {
            int64_t ch = mcts_select_child(t, u);
            if (ch < 0) break;
            u = ch;
        }

        if (t->n_term[u] == 0 && t->n_untried[u] != 0 && t->node_cnt < MAX_MCTS_NODES) {
            int64_t c = -1;
            for (int64_t k = 0; k < 7; k++) {
                int64_t cand = col_at(k);
                if (t->n_untried[u] & (1LL << cand)) {
                    c = cand;
                    break;
                }
            }
            t->n_untried[u] &= ~(1LL << c);
            uint64_t u_pos = t->n_pos[u];
            uint64_t u_mask = t->n_mask[u];
            uint64_t nm = play_col_mask(u_mask, c);
            uint64_t np = u_pos | (nm ^ u_mask);
            int64_t term = 0;
            if (is_win(np)) {
                term = 1;
            } else if (nm == FULL_MASK) {
                term = 2;
            }
            int64_t ch = mcts_add_node(t, u_pos ^ u_mask, nm, 1 - t->n_side[u], u, term);
            t->n_child[u * 7 + c] = ch;
            u = ch;
        }

        double val_for_mover;
        if (t->n_term[u] == 1) {
            val_for_mover = 1.0;
        } else if (t->n_term[u] == 2) {
            val_for_mover = 0.5;
        } else {
            int64_t rplies = 0;
            double v_cur = mcts_rollout(t->n_pos[u], t->n_mask[u], t->n_side[u], rng_io, &rplies);
            tot_plies += rplies;
            val_for_mover = 1.0 - v_cur;
        }

        int64_t cur_u = u;
        double cur_v = val_for_mover;
        while (cur_u >= 0) {
            t->n_visits[cur_u] += 1;
            t->n_val[cur_u] += cur_v;
            cur_u = t->n_parent[cur_u];
            cur_v = 1.0 - cur_v;
        }
    }

    int64_t best_col = 3;
    int64_t best_vis = -1;
    for (int64_t k = 0; k < 7; k++) {
        int64_t c = col_at(k);
        int64_t ch = t->n_child[c];
        if (ch >= 0 && t->n_visits[ch] > best_vis) {
            best_vis = t->n_visits[ch];
            best_col = c;
        }
    }

    *best_col_out = best_col;
    *best_vis_out = best_vis;
    *nodes_out = t->node_cnt;
    *plies_out = tot_plies;
}

static void load_midgame_pos(int64_t idx, uint64_t *pos_out, uint64_t *mask_out, int64_t *side_out) {
    static const int64_t seqs[NUM_POS][16] = {
        {3, 3, 2, 4, 3, 2, 4, 3, 2, 1, -1, -1, -1, -1, -1, -1},
        {3, 2, 3, 2, 4, 3, 4, 4, 1, 5, 2, 1, -1, -1, -1, -1},
        {2, 3, 3, 4, 4, 2, 5, 3, 1, 4, 2, 5, -1, -1, -1, -1},
        {3, 3, 4, 2, 2, 4, 5, 1, 3, 5, 1, 2, 0, 6, -1, -1},
        {3, 4, 3, 2, 3, 3, 2, 4, 4, 2, 5, 1, 1, 5, -1, -1},
        {4, 3, 2, 3, 4, 2, 5, 1, 0, 4, 3, 5, -1, -1, -1, -1},
        {3, 2, 4, 3, 3, 4, 2, 5, 1, 1, 5, 0, 6, 2, -1, -1},
        {1, 3, 2, 4, 3, 2, 5, 4, 3, 1, 0, 5, 2, 6, -1, -1}
    };
    uint64_t pos = 0;
    uint64_t mask = 0;
    int64_t side = 0;
    for (int64_t i = 0; i < 16; i++) {
        int64_t c = seqs[idx][i];
        if (c < 0) break;
        uint64_t nm = play_col_mask(mask, c);
        pos = pos ^ mask;
        mask = nm;
        side = 1 - side;
    }
    *pos_out = pos;
    *mask_out = mask;
    *side_out = side;
}

int main(void) {
    static Solver sv;
    static MctsTree tree;
    memset(&sv, 0, sizeof(sv));
    init_zobrist(&sv);

    uint32_t rng = RNG_INIT;
    Fnv64 chk = fnv64_init();
    int64_t best_moves[NUM_POS];
    int64_t best_scores[NUM_POS];
    int64_t tot_mcts_nodes = 0;
    int64_t tot_rollout_plies = 0;

    for (int64_t p = 0; p < NUM_POS; p++) {
        uint64_t pos = 0;
        uint64_t mask = 0;
        int64_t side = 0;
        load_midgame_pos(p, &pos, &mask, &side);

        int64_t ab_col = 3;
        int64_t ab_score = 0;
        solve_ab(&sv, pos, mask, side, &ab_col, &ab_score);

        int64_t mcts_col = 3;
        int64_t mcts_vis = 0;
        int64_t mcts_nodes = 0;
        int64_t rplies = 0;
        run_mcts(&tree, pos, mask, side, &rng, &mcts_col, &mcts_vis, &mcts_nodes, &rplies);

        int64_t hybrid_col = ab_col;
        if (ab_score > -5000 && ab_score < 5000 && mcts_vis > (MCTS_SIMS / 2)) {
            hybrid_col = mcts_col;
        }

        best_moves[p] = hybrid_col;
        best_scores[p] = ab_score;
        tot_mcts_nodes += mcts_nodes;
        tot_rollout_plies += rplies;

        chk = fnv64_u32(chk, (uint64_t)(uint32_t)p);
        chk = fnv64_u32(chk, (uint64_t)(uint32_t)ab_col);
        chk = fnv64_u32(chk, (uint64_t)(uint32_t)ab_score);
        chk = fnv64_u32(chk, (uint64_t)(uint32_t)mcts_col);
        chk = fnv64_u32(chk, (uint64_t)(uint32_t)mcts_vis);
        chk = fnv64_u32(chk, (uint64_t)(uint32_t)hybrid_col);
    }

    chk = fnv64_u32(chk, (uint64_t)(uint32_t)sv.ab_nodes);
    chk = fnv64_u32(chk, (uint64_t)(uint32_t)sv.tt_hits);
    chk = fnv64_u32(chk, (uint64_t)(uint32_t)sv.tt_cutoffs);
    chk = fnv64_u32(chk, (uint64_t)(uint32_t)tot_mcts_nodes);
    chk = fnv64_u32(chk, (uint64_t)(uint32_t)tot_rollout_plies);

    printf(
        "mcts_connect4_bitboard positions=%d ab_depth=%d mcts_sims=%d "
        "moves=%lld,%lld,%lld,%lld,%lld,%lld,%lld,%lld "
        "scores=%lld,%lld,%lld,%lld,%lld,%lld,%lld,%lld "
        "ab_nodes=%lld tt_hits=%lld tt_cutoffs=%lld mcts_nodes=%lld "
        "rollout_plies=%lld fnv64=%08llx%08llx\n",
        NUM_POS,
        AB_DEPTH,
        MCTS_SIMS,
        (long long)best_moves[0], (long long)best_moves[1],
        (long long)best_moves[2], (long long)best_moves[3],
        (long long)best_moves[4], (long long)best_moves[5],
        (long long)best_moves[6], (long long)best_moves[7],
        (long long)best_scores[0], (long long)best_scores[1],
        (long long)best_scores[2], (long long)best_scores[3],
        (long long)best_scores[4], (long long)best_scores[5],
        (long long)best_scores[6], (long long)best_scores[7],
        (long long)sv.ab_nodes,
        (long long)sv.tt_hits,
        (long long)sv.tt_cutoffs,
        (long long)tot_mcts_nodes,
        (long long)tot_rollout_plies,
        (unsigned long long)chk.hi,
        (unsigned long long)chk.lo
    );
    return 0;
}
