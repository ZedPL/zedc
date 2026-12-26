/*
 * Deterministic 64-Bit Bitboard Chess Static Exchange Evaluation (SEE)
 * + X-Ray Battery & Pin/Check Detector (Strict C99 Reference)
 *
 * Paired 1:1 with `chess_see_static_exchange.zed` (100% bit-exact parity).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define BASE_POSITIONS 4096

static const int64_t PVAL[6] = {100, 320, 330, 500, 900, 20000};

/* Directions 0..3: positive rays (N, NE, E, NW -> lsb);
 * Directions 4..7: negative rays (S, SW, W, SE -> msb).
 * Even dirs (0,2,4,6) = orthogonal; Odd dirs (1,3,5,7) = diagonal. */
static const int DIR_DR[8] = {1, 1, 0, 1, -1, -1, 0, -1};
static const int DIR_DF[8] = {0, 1, 1, -1, 0, -1, -1, 1};
static const int KN_DR[8] = {-2, -2, -1, -1, 1, 1, 2, 2};
static const int KN_DF[8] = {-1, 1, -2, 2, -2, 2, -1, 1};

typedef struct {
    uint64_t ray[8][64];
    uint64_t kn[64];
    uint64_t kg[64];
    uint64_t pw[64]; /* squares where a WHITE pawn attacks sq */
    uint64_t pb[64]; /* squares where a BLACK pawn attacks sq */
} Tables;

typedef struct {
    uint64_t bb[12]; /* 0..5 = White P,N,B,R,Q,K; 6..11 = Black P,N,B,R,Q,K */
    uint64_t occ[2];
    uint64_t all;
    int8_t pc[64]; /* 0..11 or -1 for empty */
    int stm;       /* 0 = White, 1 = Black */
    int target_sq;
} Board;

typedef struct {
    uint64_t checkers;
    uint64_t pinned[2];
    uint64_t dc_blockers;
    int8_t pin_dir[2][64];
    int8_t pin_pinner[2][64];
    int ksq[2];
} PinInfo;

static inline uint32_t rng_next(uint32_t *s) {
    *s = (*s * 1664525u + 1013904223u);
    return *s;
}

static inline int rng_mod(uint32_t *s, int n) {
    uint32_t v = rng_next(s);
    return (int)((v >> 8) % (uint32_t)n);
}

static inline int bb_lsb(uint64_t x) {
    if (x == 0) return -1;
    uint32_t lo = (uint32_t)(x & 0xFFFFFFFFu);
    uint32_t v = lo != 0 ? lo : (uint32_t)(x >> 32);
    int base = lo != 0 ? 0 : 32;
    int r = 0;
    if ((v & 0xFFFFu) == 0) { v >>= 16; r += 16; }
    if ((v & 0xFFu) == 0) { v >>= 8; r += 8; }
    if ((v & 0xFu) == 0) { v >>= 4; r += 4; }
    if ((v & 0x3u) == 0) { v >>= 2; r += 2; }
    if ((v & 0x1u) == 0) { r += 1; }
    return base + r;
}

static inline int bb_msb(uint64_t x) {
    if (x == 0) return -1;
    uint32_t hi = (uint32_t)(x >> 32);
    uint32_t v = hi != 0 ? hi : (uint32_t)(x & 0xFFFFFFFFu);
    int base = hi != 0 ? 32 : 0;
    int r = 0;
    if (v >> 16) { v >>= 16; r += 16; }
    if (v >> 8) { v >>= 8; r += 8; }
    if (v >> 4) { v >>= 4; r += 4; }
    if (v >> 2) { v >>= 2; r += 2; }
    if (v >> 1) { r += 1; }
    return base + r;
}

static inline int popcnt32(uint32_t x) {
    x = x - ((x >> 1) & 0x55555555u);
    x = (x & 0x33333333u) + ((x >> 2) & 0x33333333u);
    x = (x + (x >> 4)) & 0x0F0F0F0Fu;
    return (int)((x * 0x01010101u) >> 24);
}

static inline int bb_popcnt(uint64_t x) {
    return popcnt32((uint32_t)(x & 0xFFFFFFFFu)) + popcnt32((uint32_t)(x >> 32));
}

static void init_tables(Tables *t) {
    memset(t, 0, sizeof(*t));
    for (int sq = 0; sq < 64; ++sq) {
        int r = sq / 8;
        int f = sq % 8;
        for (int d = 0; d < 8; ++d) {
            uint64_t mask = 0;
            int rr = r + DIR_DR[d];
            int ff = f + DIR_DF[d];
            while (rr >= 0 && rr < 8 && ff >= 0 && ff < 8) {
                mask |= (uint64_t)1 << (rr * 8 + ff);
                rr += DIR_DR[d];
                ff += DIR_DF[d];
            }
            t->ray[d][sq] = mask;
            int kr = r + DIR_DR[d];
            int kf = f + DIR_DF[d];
            if (kr >= 0 && kr < 8 && kf >= 0 && kf < 8) {
                t->kg[sq] |= (uint64_t)1 << (kr * 8 + kf);
            }
            int nr = r + KN_DR[d];
            int nf = f + KN_DF[d];
            if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
                t->kn[sq] |= (uint64_t)1 << (nr * 8 + nf);
            }
        }
        if (r > 0 && f > 0) t->pw[sq] |= (uint64_t)1 << ((r - 1) * 8 + (f - 1));
        if (r > 0 && f < 7) t->pw[sq] |= (uint64_t)1 << ((r - 1) * 8 + (f + 1));
        if (r < 7 && f > 0) t->pb[sq] |= (uint64_t)1 << ((r + 1) * 8 + (f - 1));
        if (r < 7 && f < 7) t->pb[sq] |= (uint64_t)1 << ((r + 1) * 8 + (f + 1));
    }
}

static inline uint64_t ray_attacks(const Tables *t, int dir, int sq, uint64_t occ) {
    uint64_t atk = t->ray[dir][sq];
    uint64_t blk = atk & occ;
    if (blk != 0) {
        int bsq = dir < 4 ? bb_lsb(blk) : bb_msb(blk);
        atk ^= t->ray[dir][bsq];
    }
    return atk;
}

static inline uint64_t rook_attacks(const Tables *t, int sq, uint64_t occ) {
    return ray_attacks(t, 0, sq, occ) | ray_attacks(t, 2, sq, occ) |
           ray_attacks(t, 4, sq, occ) | ray_attacks(t, 6, sq, occ);
}

static inline uint64_t bishop_attacks(const Tables *t, int sq, uint64_t occ) {
    return ray_attacks(t, 1, sq, occ) | ray_attacks(t, 3, sq, occ) |
           ray_attacks(t, 5, sq, occ) | ray_attacks(t, 7, sq, occ);
}

static inline uint64_t attackers_to(const Board *b, const Tables *t, int sq, uint64_t occ) {
    uint64_t diag = b->bb[2] | b->bb[4] | b->bb[8] | b->bb[10];
    uint64_t orth = b->bb[3] | b->bb[4] | b->bb[9] | b->bb[10];
    uint64_t res = (t->pw[sq] & b->bb[0]) | (t->pb[sq] & b->bb[6]) |
                   (t->kn[sq] & (b->bb[1] | b->bb[7])) |
                   (t->kg[sq] & (b->bb[5] | b->bb[11])) |
                   (bishop_attacks(t, sq, occ) & diag) |
                   (rook_attacks(t, sq, occ) & orth);
    return res & occ;
}

static void board_place(Board *b, int sq, int color, int pt) {
    if (sq < 0 || sq >= 64 || b->pc[sq] >= 0) return;
    if (pt == 0 && (sq < 8 || sq >= 56)) return;
    int idx = color * 6 + pt;
    uint64_t bit = (uint64_t)1 << sq;
    b->bb[idx] |= bit;
    b->occ[color] |= bit;
    b->all |= bit;
    b->pc[sq] = (int8_t)idx;
}

static void generate_position(Board *b, const Tables *t, int pos_idx) {
    memset(b, 0, sizeof(*b));
    for (int i = 0; i < 64; ++i) b->pc[i] = -1;

    uint32_t s = (uint32_t)((uint32_t)pos_idx * 2654435761u + 0x9E3779B9u);
    b->stm = pos_idx & 1;
    int us = b->stm;
    int them = 1 - us;

    int wk = rng_mod(&s, 64);
    int bk = rng_mod(&s, 64);
    for (int tries = 0; tries < 32; ++tries) {
        int dr = (wk / 8) - (bk / 8);
        int df = (wk % 8) - (bk % 8);
        if (dr < 0) dr = -dr;
        if (df < 0) df = -df;
        if (dr >= 2 || df >= 2) break;
        bk = (bk + 17) & 63;
    }
    board_place(b, wk, 0, 5);
    board_place(b, bk, 1, 5);

    int ksq_us = us == 0 ? wk : bk;
    int ksq_th = them == 0 ? wk : bk;

    /* Pick contested capture target square */
    int tsq = rng_mod(&s, 64);
    while (b->pc[tsq] >= 0) tsq = (tsq + 7) & 63;
    int vpt = rng_mod(&s, 5);
    if (vpt == 0 && (tsq < 8 || tsq >= 56)) vpt = 1 + rng_mod(&s, 4);
    board_place(b, tsq, them, vpt);
    b->target_sq = tsq;

    /* Place 2 rays of x-ray batteries aimed at target_sq */
    int d_orth = (rng_mod(&s, 4)) * 2;
    int d_diag = (rng_mod(&s, 4)) * 2 + 1;
    int rays[2] = {d_orth, d_diag};
    for (int ri = 0; ri < 2; ++ri) {
        int d = rays[ri];
        int r = tsq / 8 + DIR_DR[d];
        int f = tsq % 8 + DIR_DF[d];
        int placed = 0;
        while (r >= 0 && r < 8 && f >= 0 && f < 8 && placed < 3) {
            int sq = r * 8 + f;
            if (b->pc[sq] < 0) {
                int col = (placed == 0) ? us : ((rng_mod(&s, 2) == 0) ? us : them);
                int pt = (d & 1) == 0 ? (placed == 2 ? 4 : 3) : (placed == 2 ? 4 : 2);
                if (placed == 0 && rng_mod(&s, 3) == 0 && (d & 1) == 1 && sq >= 8 && sq < 56) {
                    int pr_ok = (col == 0 && r == tsq / 8 - 1) || (col == 1 && r == tsq / 8 + 1);
                    if (pr_ok) pt = 0;
                }
                board_place(b, sq, col, pt);
                placed++;
            }
            r += DIR_DR[d];
            f += DIR_DF[d];
        }
    }

    /* Place opposing battery on opposite orthogonal ray */
    int opp_d = (d_orth + 4) & 7;
    {
        int r = tsq / 8 + DIR_DR[opp_d];
        int f = tsq % 8 + DIR_DF[opp_d];
        int placed = 0;
        while (r >= 0 && r < 8 && f >= 0 && f < 8 && placed < 2) {
            int sq = r * 8 + f;
            if (b->pc[sq] < 0) {
                int col = (placed == 0) ? them : us;
                int pt = placed == 0 ? 3 : 4;
                board_place(b, sq, col, pt);
                placed++;
            }
            r += DIR_DR[opp_d];
            f += DIR_DF[opp_d];
        }
    }

    /* Place pawn & knight attackers on target_sq */
    uint64_t p_us = us == 0 ? t->pw[tsq] : t->pb[tsq];
    if (p_us != 0) {
        int psq = bb_lsb(p_us);
        board_place(b, psq, us, 0);
    }
    uint64_t p_th = them == 0 ? t->pw[tsq] : t->pb[tsq];
    if (p_th != 0) {
        int psq = bb_msb(p_th);
        board_place(b, psq, them, 0);
    }
    uint64_t kn_m = t->kn[tsq];
    int kn_cnt = 0;
    while (kn_m != 0 && kn_cnt < 2) {
        int nsq = bb_lsb(kn_m);
        kn_m ^= (uint64_t)1 << nsq;
        if (b->pc[nsq] < 0) {
            board_place(b, nsq, kn_cnt == 0 ? us : them, 1);
            kn_cnt++;
        }
    }

    /* Inject absolute pin on friendly king */
    int pin_d = rng_mod(&s, 8);
    {
        int r = ksq_us / 8 + DIR_DR[pin_d];
        int f = ksq_us % 8 + DIR_DF[pin_d];
        int p1 = -1;
        while (r >= 0 && r < 8 && f >= 0 && f < 8) {
            int sq = r * 8 + f;
            if (b->pc[sq] < 0) {
                if (p1 < 0) {
                    p1 = sq;
                    board_place(b, sq, us, 1 + rng_mod(&s, 3));
                } else {
                    int spt = (pin_d & 1) == 0 ? 3 : 2;
                    if (rng_mod(&s, 3) == 0) spt = 4;
                    board_place(b, sq, them, spt);
                    break;
                }
            }
            r += DIR_DR[pin_d];
            f += DIR_DF[pin_d];
        }
    }

    /* Inject discovered-check blocker on enemy king */
    int dc_d = rng_mod(&s, 8);
    {
        int r = ksq_th / 8 + DIR_DR[dc_d];
        int f = ksq_th % 8 + DIR_DF[dc_d];
        int p1 = -1;
        while (r >= 0 && r < 8 && f >= 0 && f < 8) {
            int sq = r * 8 + f;
            if (b->pc[sq] < 0) {
                if (p1 < 0) {
                    p1 = sq;
                    board_place(b, sq, us, 1 + rng_mod(&s, 2));
                } else {
                    int spt = (dc_d & 1) == 0 ? 3 : 2;
                    board_place(b, sq, us, spt);
                    break;
                }
            }
            r += DIR_DR[dc_d];
            f += DIR_DF[dc_d];
        }
    }

    /* Optional direct check on friendly king (~25% of positions) */
    if (rng_mod(&s, 4) == 0) {
        uint64_t km = t->kn[ksq_us];
        if (km != 0) board_place(b, bb_lsb(km), them, 1);
    }

    /* Additional midgame clutter pieces */
    int extra = 4 + rng_mod(&s, 5);
    for (int i = 0; i < extra; ++i) {
        int sq = rng_mod(&s, 64);
        int col = rng_mod(&s, 2);
        int pt = rng_mod(&s, 5);
        board_place(b, sq, col, pt);
    }
}

static void analyze_pins_checks(const Board *b, const Tables *t, PinInfo *pi) {
    pi->checkers = 0;
    pi->pinned[0] = 0;
    pi->pinned[1] = 0;
    pi->dc_blockers = 0;
    for (int c = 0; c < 2; ++c) {
        for (int sq = 0; sq < 64; ++sq) {
            pi->pin_dir[c][sq] = -1;
            pi->pin_pinner[c][sq] = -1;
        }
        pi->ksq[c] = bb_lsb(b->bb[c * 6 + 5]);
    }
    int us = b->stm;
    int them = 1 - us;
    pi->checkers = attackers_to(b, t, pi->ksq[us], b->all) & b->occ[them];

    /* Absolute pins for both sides */
    for (int c = 0; c < 2; ++c) {
        int ec = 1 - c;
        int ksq = pi->ksq[c];
        uint64_t e_orth = b->bb[ec * 6 + 3] | b->bb[ec * 6 + 4];
        uint64_t e_diag = b->bb[ec * 6 + 2] | b->bb[ec * 6 + 4];
        for (int d = 0; d < 8; ++d) {
            uint64_t r1 = t->ray[d][ksq] & b->all;
            if (r1 == 0) continue;
            int b1 = d < 4 ? bb_lsb(r1) : bb_msb(r1);
            if (((b->occ[c] >> b1) & 1u) == 0) continue;
            uint64_t r2 = t->ray[d][b1] & b->all;
            if (r2 == 0) continue;
            int b2 = d < 4 ? bb_lsb(r2) : bb_msb(r2);
            uint64_t sliders = (d & 1) == 0 ? e_orth : e_diag;
            if (((sliders >> b2) & 1u) != 0) {
                pi->pinned[c] |= (uint64_t)1 << b1;
                pi->pin_dir[c][b1] = (int8_t)d;
                pi->pin_pinner[c][b1] = (int8_t)b2;
            }
        }
    }

    /* Discovered-check blockers for side to move against enemy king */
    {
        int eksq = pi->ksq[them];
        uint64_t u_orth = b->bb[us * 6 + 3] | b->bb[us * 6 + 4];
        uint64_t u_diag = b->bb[us * 6 + 2] | b->bb[us * 6 + 4];
        for (int d = 0; d < 8; ++d) {
            uint64_t r1 = t->ray[d][eksq] & b->all;
            if (r1 == 0) continue;
            int b1 = d < 4 ? bb_lsb(r1) : bb_msb(r1);
            if (((b->occ[us] >> b1) & 1u) == 0) continue;
            uint64_t r2 = t->ray[d][b1] & b->all;
            if (r2 == 0) continue;
            int b2 = d < 4 ? bb_lsb(r2) : bb_msb(r2);
            uint64_t sliders = (d & 1) == 0 ? u_orth : u_diag;
            if (((sliders >> b2) & 1u) != 0) {
                pi->dc_blockers |= (uint64_t)1 << b1;
            }
        }
    }
}

static inline int is_pin_blocked(const PinInfo *pi, const Tables *t, int side, int sq, int to_sq,
                                 uint64_t occ) {
    if (((pi->pinned[side] >> sq) & 1u) == 0) return 0;
    int pinner = pi->pin_pinner[side][sq];
    if (pinner < 0 || ((occ >> pinner) & 1u) == 0) return 0;
    int dir = pi->pin_dir[side][sq];
    return (((t->ray[dir][pi->ksq[side]] >> to_sq) & 1u) == 0) ? 1 : 0;
}

typedef struct {
    int64_t score;
    int64_t xrays;
    int64_t pin_blocks;
} SeeRes;

static SeeRes see_eval(const Board *b, const Tables *t, const PinInfo *pi, int from_sq, int to_sq) {
    SeeRes out = {0, 0, 0};
    int side = b->stm;
    int att_pt = b->pc[from_sq] % 6;
    int vic_pt = b->pc[to_sq] % 6;
    if (is_pin_blocked(pi, t, side, from_sq, to_sq, b->all)) {
        out.score = -PVAL[5];
        out.pin_blocks = 1;
        return out;
    }

    int64_t gain[32];
    int promo0 = (att_pt == 0 && (to_sq < 8 || to_sq >= 56)) ? 800 : 0;
    gain[0] = PVAL[vic_pt] + promo0;
    int cur_pt = promo0 > 0 ? 4 : att_pt;

    uint64_t occ = b->all ^ ((uint64_t)1 << from_sq);
    uint64_t diag = b->bb[2] | b->bb[4] | b->bb[8] | b->bb[10];
    uint64_t orth = b->bb[3] | b->bb[4] | b->bb[9] | b->bb[10];

    uint64_t att0 = attackers_to(b, t, to_sq, b->all) & occ;
    uint64_t att = attackers_to(b, t, to_sq, occ);
    out.xrays += bb_popcnt(att & ~att0);

    int depth = 1;
    side = 1 - side;
    while (depth < 32) {
        uint64_t side_att = att & b->occ[side] & occ;
        if (side_att == 0) break;

        int chosen_sq = -1;
        int chosen_pt = -1;
        for (int pt = 0; pt < 6; ++pt) {
            uint64_t cand = side_att & b->bb[side * 6 + pt];
            while (cand != 0) {
                int sq = bb_lsb(cand);
                cand ^= (uint64_t)1 << sq;
                if (is_pin_blocked(pi, t, side, sq, to_sq, occ)) {
                    out.pin_blocks++;
                } else {
                    chosen_sq = sq;
                    chosen_pt = pt;
                    break;
                }
            }
            if (chosen_sq >= 0) break;
        }
        if (chosen_sq < 0) break;

        int promo = (chosen_pt == 0 && (to_sq < 8 || to_sq >= 56)) ? 800 : 0;
        gain[depth] = PVAL[cur_pt] + promo - gain[depth - 1];
        cur_pt = promo > 0 ? 4 : chosen_pt;
        depth++;

        occ ^= (uint64_t)1 << chosen_sq;
        uint64_t att_prev = att & occ;
        att = att_prev;
        if (chosen_pt == 0 || chosen_pt == 2 || chosen_pt == 4 || chosen_pt == 5) {
            att |= bishop_attacks(t, to_sq, occ) & diag & occ;
        }
        if (chosen_pt == 3 || chosen_pt == 4 || chosen_pt == 5) {
            att |= rook_attacks(t, to_sq, occ) & orth & occ;
        }
        out.xrays += bb_popcnt(att & ~att_prev);
        side = 1 - side;
    }

    for (int k = depth - 1; k >= 1; --k) {
        int64_t a = -gain[k - 1];
        int64_t c = gain[k];
        gain[k - 1] = -(a > c ? a : c);
    }
    out.score = gain[0];
    return out;
}

static inline uint64_t fnv64_i64(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; ++k) {
        h ^= (u >> (k * 8)) & 0xFFu;
        h *= 1099511628211ULL;
    }
    return h;
}

int main(int argc, char **argv) {
    int scale = 1;
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            scale = atoi(argv[++i]);
        } else {
            int v = atoi(argv[i]);
            if (v > 0) scale = v;
        }
    }
    if (scale < 1) scale = 1;
    if (scale > 1000) scale = 1000;

    Tables tbl;
    init_tables(&tbl);

    int total_positions = BASE_POSITIONS * scale;
    int64_t total_evals = 0;
    int64_t pos_see = 0;
    int64_t zero_see = 0;
    int64_t neg_see = 0;
    int64_t see_sum = 0;
    int64_t see_min = 1000000;
    int64_t see_max = -1000000;
    int64_t total_xrays = 0;
    int64_t total_pin_blocks = 0;
    int64_t total_checks = 0;
    int64_t total_dbl_checks = 0;
    int64_t total_pinned = 0;
    int64_t total_dc = 0;
    uint64_t h = 14695981039346656037ULL;

    for (int pi_idx = 0; pi_idx < total_positions; ++pi_idx) {
        Board b;
        PinInfo pi;
        generate_position(&b, &tbl, pi_idx);
        analyze_pins_checks(&b, &tbl, &pi);

        int chk_cnt = bb_popcnt(pi.checkers);
        int pin_cnt = bb_popcnt(pi.pinned[b.stm]);
        int dc_cnt = bb_popcnt(pi.dc_blockers);
        if (chk_cnt > 0) total_checks++;
        if (chk_cnt >= 2) total_dbl_checks++;
        total_pinned += pin_cnt;
        total_dc += dc_cnt;

        int us = b.stm;
        int them = 1 - us;
        /* Evaluate all captures by `us` onto enemy non-king pieces */
        uint64_t targets = b.occ[them] ^ b.bb[them * 6 + 5];
        int64_t pos_best = -1000000;
        int64_t pos_sum = 0;
        int64_t pos_xrays = 0;

        while (targets != 0) {
            int tsq = bb_lsb(targets);
            targets ^= (uint64_t)1 << tsq;
            uint64_t atts = attackers_to(&b, &tbl, tsq, b.all) & b.occ[us];
            while (atts != 0) {
                int fsq = bb_lsb(atts);
                atts ^= (uint64_t)1 << fsq;
                SeeRes r = see_eval(&b, &tbl, &pi, fsq, tsq);
                total_evals++;
                if (r.score > 0) pos_see++;
                else if (r.score == 0) zero_see++;
                else neg_see++;
                see_sum += r.score;
                if (r.score < see_min) see_min = r.score;
                if (r.score > see_max) see_max = r.score;
                total_xrays += r.xrays;
                total_pin_blocks += r.pin_blocks;
                if (r.score > pos_best) pos_best = r.score;
                pos_sum += r.score;
                pos_xrays += r.xrays;
            }
        }
        h = fnv64_i64(h, chk_cnt * 1024 + pin_cnt * 32 + dc_cnt);
        h = fnv64_i64(h, pos_sum + pos_xrays * 7 + (pos_best > -1000000 ? pos_best : 0));
    }

    printf(
        "chess_see_static_exchange scale=%d positions=%d evals=%lld pos=%lld zero=%lld neg=%lld "
        "sum=%lld min=%lld max=%lld xrays=%lld pin_blocks=%lld checks=%lld dbl_checks=%lld "
        "pinned=%lld dc_blockers=%lld fnv64=%016llx\n",
        scale, total_positions, (long long)total_evals, (long long)pos_see, (long long)zero_see,
        (long long)neg_see, (long long)see_sum, (long long)see_min, (long long)see_max,
        (long long)total_xrays, (long long)total_pin_blocks, (long long)total_checks,
        (long long)total_dbl_checks, (long long)total_pinned, (long long)total_dc,
        (unsigned long long)h
    );
    return 0;
}
