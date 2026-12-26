/*
 * 8x8 Othello Bitboard Move Generator + Multi-ProbCut (MPC) PVS Alpha-Beta Search
 * + Corner/Mobility/Frontier/Stability Evaluation Benchmark (C99).
 *
 * Bit-exact companion to `othello_bitboard_mpc_search.zed`.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define TT_SIZE 32768
#define TT_MASK 32767
#define MAX_DEPTH 7
#define INF_SCORE 1000000
#define MATE_BOUND 50000

#define NOT_A_U64 0xfefefefefefefefeULL
#define NOT_H_U64 0x7f7f7f7f7f7f7f7fULL

#define CORNERS_U64 0x8100000000000081ULL
#define X_SQUARES_U64 0x0042000000004200ULL
#define C_SQUARES_U64 0x4281000000008142ULL
#define EDGES_U64 0x3c0081818181003cULL
#define SWEET16_U64 0x00003c3c3c3c0000ULL

#define ROW0_U64 0x00000000000000ffULL
#define ROW7_U64 0xff00000000000000ULL
#define COLA_U64 0x0101010101010101ULL
#define COLH_U64 0x8080808080808080ULL

#define FNV_OFFSET 0xcbf29ce484222325ULL
#define FNV_PRIME 0x00000100000001b3ULL

typedef struct {
    int64_t sc;
    int32_t mv;
    int64_t nd;
    int64_t ht;
    int64_t ct;
    int64_t mp;
    int64_t mc;
    int64_t ev;
} SRes;

typedef struct {
    uint64_t own;
    uint64_t opp;
    int32_t stm;
    int32_t dp;
    int64_t beta;
    uint64_t h;
    int32_t gen;
    int32_t allow_mpc;
} NodeCtx;

typedef struct {
    int64_t al;
    int64_t sc;
    int32_t mv;
    int32_t searched;
    int64_t nd;
    int64_t ht;
    int64_t ct;
    int64_t mp;
    int64_t mc;
    int64_t ev;
    int32_t cut;
} BAcc;

static int32_t bb_pop(uint64_t b) {
#if defined(__GNUC__) || defined(__clang__)
    return __builtin_popcountll(b);
#else
    b = b - ((b >> 1) & 0x5555555555555555ULL);
    b = (b & 0x3333333333333333ULL) + ((b >> 2) & 0x3333333333333333ULL);
    return (int32_t)((((b + (b >> 4)) & 0x0f0f0f0f0f0f0f0fULL) * 0x0101010101010101ULL) >> 56);
#endif
}

static int32_t ctz32_nz(uint32_t x) {
#if defined(__GNUC__) || defined(__clang__)
    return __builtin_ctz(x);
#else
    int32_t n = 0;
    while ((x & 1u) == 0u) {
        x >>= 1;
        n++;
    }
    return n;
#endif
}

static int64_t div_trunc(int64_t num, int64_t den) {
    if (num >= 0) {
        return num / den;
    }
    return -((-num) / den);
}

static uint32_t xs32(uint32_t s) {
    s ^= s << 13;
    s ^= s >> 17;
    s ^= s << 5;
    return s;
}

static void zobrist_init(uint64_t z[129]) {
    uint32_t s = 0x9e3779b9u;
    for (int32_t i = 0; i < 129; i++) {
        uint32_t s1 = xs32(s);
        uint32_t s2 = xs32(s1);
        z[i] = ((uint64_t)(s1 & 0x3fffffffu) << 32) | (uint64_t)s2;
        s = s2;
    }
}

static uint64_t shift_dir(uint64_t b, int32_t d) {
    switch (d) {
        case 0: return (b & NOT_H_U64) << 1;
        case 1: return (b & NOT_A_U64) >> 1;
        case 2: return b << 8;
        case 3: return b >> 8;
        case 4: return (b & NOT_H_U64) << 9;
        case 5: return (b & NOT_A_U64) >> 9;
        case 6: return (b & NOT_A_U64) << 7;
        default: return (b & NOT_H_U64) >> 7;
    }
}

static uint64_t flood_dir(uint64_t seed, uint64_t opp, int32_t d) {
    uint64_t t = shift_dir(seed, d) & opp;
    if (t == 0ULL) {
        return 0ULL;
    }
    t |= shift_dir(t, d) & opp;
    t |= shift_dir(t, d) & opp;
    t |= shift_dir(t, d) & opp;
    t |= shift_dir(t, d) & opp;
    t |= shift_dir(t, d) & opp;
    return t;
}

static uint64_t gen_moves(uint64_t own, uint64_t opp) {
    uint64_t empty = ~(own | opp);
    uint64_t m = 0ULL;
    for (int32_t d = 0; d < 8; d++) {
        uint64_t t = flood_dir(own, opp, d);
        if (t != 0ULL) {
            m |= shift_dir(t, d) & empty;
        }
    }
    return m;
}

static uint64_t compute_flips(uint64_t own, uint64_t opp, int32_t sq) {
    uint64_t mb = 1ULL << (uint32_t)sq;
    uint64_t fl = 0ULL;
    for (int32_t d = 0; d < 8; d++) {
        uint64_t t = flood_dir(mb, opp, d);
        if (t != 0ULL && (shift_dir(t, d) & own) != 0ULL) {
            fl |= t;
        }
    }
    return fl;
}

static uint64_t xor_half(uint64_t h, uint32_t bits, int32_t base, const uint64_t z[129]) {
    while (bits != 0u) {
        int32_t sq = ctz32_nz(bits);
        h ^= z[base + sq];
        bits &= bits - 1u;
    }
    return h;
}

static uint64_t board_hash(uint64_t own, uint64_t opp, int32_t stm, const uint64_t z[129]) {
    uint64_t blk = (stm == 0) ? own : opp;
    uint64_t wht = (stm == 0) ? opp : own;
    uint64_t h = (stm == 1) ? z[128] : 0ULL;
    h = xor_half(h, (uint32_t)blk, 0, z);
    h = xor_half(h, (uint32_t)(blk >> 32), 32, z);
    h = xor_half(h, (uint32_t)wht, 64, z);
    h = xor_half(h, (uint32_t)(wht >> 32), 96, z);
    return h;
}

static uint64_t xor_flip_half(uint64_t h, uint32_t bits, int32_t ob, int32_t eb,
                              const uint64_t z[129]) {
    while (bits != 0u) {
        int32_t f = ctz32_nz(bits);
        h ^= z[ob + f] ^ z[eb + f];
        bits &= bits - 1u;
    }
    return h;
}

static uint64_t update_hash(uint64_t h, int32_t stm, int32_t sq, uint64_t fl,
                            const uint64_t z[129]) {
    int32_t ob = stm * 64;
    int32_t eb = (1 - stm) * 64;
    h ^= z[ob + sq] ^ z[128];
    h = xor_flip_half(h, (uint32_t)fl, ob, eb, z);
    h = xor_flip_half(h, (uint32_t)(fl >> 32), ob + 32, eb + 32, z);
    return h;
}

static int64_t bit_diff(uint64_t own, uint64_t opp, int32_t sq) {
    int64_t a = ((own >> (uint32_t)sq) & 1ULL) ? 1 : 0;
    int64_t b = ((opp >> (uint32_t)sq) & 1ULL) ? 1 : 0;
    return a - b;
}

static int64_t corner_cx_score(uint64_t own, uint64_t opp, uint64_t occ,
                               int32_t csq, int32_t xsq, int32_t c1, int32_t c2) {
    int64_t xd = bit_diff(own, opp, xsq);
    int64_t cd = bit_diff(own, opp, c1) + bit_diff(own, opp, c2);
    if (((occ >> (uint32_t)csq) & 1ULL) == 0ULL) {
        return -115 * xd - 42 * cd;
    }
    int64_t c_own = ((own >> (uint32_t)csq) & 1ULL) ? 1 : -1;
    return c_own * (14 * xd + 18 * cd);
}

static int64_t stable_edge_bonus(uint64_t own, uint64_t opp) {
    int64_t b = 0;
    if ((own & ROW0_U64) == ROW0_U64) b += 60;
    else if ((opp & ROW0_U64) == ROW0_U64) b -= 60;
    if ((own & ROW7_U64) == ROW7_U64) b += 60;
    else if ((opp & ROW7_U64) == ROW7_U64) b -= 60;
    if ((own & COLA_U64) == COLA_U64) b += 60;
    else if ((opp & COLA_U64) == COLA_U64) b -= 60;
    if ((own & COLH_U64) == COLH_U64) b += 60;
    else if ((opp & COLH_U64) == COLH_U64) b -= 60;
    return b;
}

static int64_t eval_board(uint64_t own, uint64_t opp, uint64_t own_m, uint64_t opp_m) {
    int64_t c_diff = (int64_t)(bb_pop(own & CORNERS_U64) - bb_pop(opp & CORNERS_U64));
    uint64_t occ = own | opp;
    int64_t cx = corner_cx_score(own, opp, occ, 0, 9, 1, 8)
               + corner_cx_score(own, opp, occ, 7, 14, 6, 15)
               + corner_cx_score(own, opp, occ, 56, 49, 48, 57)
               + corner_cx_score(own, opp, occ, 63, 54, 55, 62);
    int64_t mob = (int64_t)(bb_pop(own_m) - bb_pop(opp_m));
    int64_t edg = (int64_t)(bb_pop(own & EDGES_U64) - bb_pop(opp & EDGES_U64));
    int64_t sw16 = (int64_t)(bb_pop(own & SWEET16_U64) - bb_pop(opp & SWEET16_U64));
    uint64_t empty = ~occ;
    uint64_t adj = 0ULL;
    for (int32_t d = 0; d < 8; d++) {
        adj |= shift_dir(empty, d);
    }
    int64_t front = (int64_t)(bb_pop(own & adj) - bb_pop(opp & adj));
    int64_t stab = stable_edge_bonus(own, opp);
    int64_t oc = (int64_t)bb_pop(own);
    int64_t ec = (int64_t)bb_pop(opp);
    int64_t tot = oc + ec;
    int64_t mob_w = (tot <= 24) ? 24 : ((tot <= 46) ? 18 : 12);
    int64_t front_w = (tot <= 44) ? 11 : 6;
    int64_t disc_w = (tot <= 30) ? 1 : ((tot <= 48) ? 4 : 18);
    return 260 * c_diff + cx + mob_w * mob + 22 * edg + 6 * sw16
         - front_w * front + stab + disc_w * (oc - ec);
}

static SRes negamax(uint64_t own, uint64_t opp, int32_t stm, int32_t dp,
                    int64_t al, int64_t beta, uint64_t h, int32_t gen,
                    int32_t allow_mpc, int64_t *tt, const uint64_t z[129]);

static BAcc search_move(const NodeCtx *ctx, int32_t sq, BAcc acc,
                        int64_t *tt, const uint64_t z[129]) {
    uint64_t fl = compute_flips(ctx->own, ctx->opp, sq);
    uint64_t nown = ctx->own | (1ULL << (uint32_t)sq) | fl;
    uint64_t nopp = ctx->opp & ~fl;
    uint64_t nh = update_hash(ctx->h, ctx->stm, sq, fl, z);
    int64_t sc = 0;
    int64_t nd = acc.nd;
    int64_t ht = acc.ht;
    int64_t ct = acc.ct;
    int64_t mp = acc.mp;
    int64_t mc = acc.mc;
    int64_t ev = acc.ev;
    if (acc.searched == 0) {
        SRes sr = negamax(nopp, nown, 1 - ctx->stm, ctx->dp - 1,
                          -ctx->beta, -acc.al, nh, ctx->gen, ctx->allow_mpc, tt, z);
        sc = -sr.sc;
        nd += sr.nd;
        ht += sr.ht;
        ct += sr.ct;
        mp += sr.mp;
        mc += sr.mc;
        ev += sr.ev;
    } else {
        SRes sr1 = negamax(nopp, nown, 1 - ctx->stm, ctx->dp - 1,
                           -acc.al - 1, -acc.al, nh, ctx->gen, ctx->allow_mpc, tt, z);
        sc = -sr1.sc;
        nd += sr1.nd;
        ht += sr1.ht;
        ct += sr1.ct;
        mp += sr1.mp;
        mc += sr1.mc;
        ev += sr1.ev;
        if (sc > acc.al && sc < ctx->beta) {
            SRes sr2 = negamax(nopp, nown, 1 - ctx->stm, ctx->dp - 1,
                               -ctx->beta, -acc.al, nh, ctx->gen, ctx->allow_mpc, tt, z);
            sc = -sr2.sc;
            nd += sr2.nd;
            ht += sr2.ht;
            ct += sr2.ct;
            mp += sr2.mp;
            mc += sr2.mc;
            ev += sr2.ev;
        }
    }
    if (sc > acc.sc) {
        acc.sc = sc;
        acc.mv = sq;
    }
    if (sc > acc.al) {
        acc.al = sc;
    }
    acc.searched = acc.searched + 1;
    acc.nd = nd;
    acc.ht = ht;
    acc.ct = ct;
    acc.mp = mp;
    acc.mc = mc;
    acc.ev = ev;
    if (acc.al >= ctx->beta) {
        acc.ct = acc.ct + 1;
        acc.cut = 1;
    }
    return acc;
}

static BAcc search_half(const NodeCtx *ctx, uint32_t bits, int32_t base, BAcc acc,
                        int64_t *tt, const uint64_t z[129]) {
    while (bits != 0u && acc.cut == 0) {
        int32_t sq = base + ctz32_nz(bits);
        acc = search_move(ctx, sq, acc, tt, z);
        bits &= bits - 1u;
    }
    return acc;
}

static BAcc search_bucket(const NodeCtx *ctx, uint64_t b, BAcc acc,
                          int64_t *tt, const uint64_t z[129]) {
    if (b == 0ULL || acc.cut != 0) {
        return acc;
    }
    acc = search_half(ctx, (uint32_t)b, 0, acc, tt, z);
    if (acc.cut != 0) {
        return acc;
    }
    return search_half(ctx, (uint32_t)(b >> 32), 32, acc, tt, z);
}

static int64_t terminal_score(uint64_t own, uint64_t opp) {
    int64_t diff = (int64_t)(bb_pop(own) - bb_pop(opp));
    if (diff > 0) return 100000 + diff * 64;
    if (diff < 0) return -100000 + diff * 64;
    return 0;
}

static SRes negamax(uint64_t own, uint64_t opp, int32_t stm, int32_t dp,
                    int64_t al, int64_t beta, uint64_t h, int32_t gen,
                    int32_t allow_mpc, int64_t *tt, const uint64_t z[129]) {
    int64_t orig_al = al;
    int32_t idx = (int32_t)(h & (uint64_t)TT_MASK);
    int32_t base = idx * 3;
    int64_t tt_key = tt[base];
    int64_t tt_meta = tt[base + 1];
    int64_t tt_sc = tt[base + 2];
    int32_t tt_mv = 64;
    int64_t ht = 0;

    if (tt_key == (int64_t)h && (tt_meta >> 20) == (int64_t)gen) {
        int32_t tt_dp = (int32_t)((tt_meta >> 10) & 1023);
        int32_t tt_fl = (int32_t)((tt_meta >> 7) & 7);
        tt_mv = (int32_t)(tt_meta & 127);
        if (tt_dp >= dp) {
            if (tt_fl == 1) {
                SRes r = {tt_sc, tt_mv, 1, 1, 0, 0, 0, 0};
                return r;
            }
            if (tt_fl == 2 && tt_sc > al) {
                al = tt_sc;
            } else if (tt_fl == 3 && tt_sc < beta) {
                beta = tt_sc;
            }
            if (al >= beta) {
                SRes r = {tt_sc, tt_mv, 1, 1, 1, 0, 0, 0};
                return r;
            }
            ht = 1;
        }
    }

    uint64_t own_m = gen_moves(own, opp);
    if (dp <= 0) {
        uint64_t opp_m = gen_moves(opp, own);
        if (own_m == 0ULL && opp_m == 0ULL) {
            SRes r = {terminal_score(own, opp), 64, 1, ht, 0, 0, 0, 0};
            return r;
        }
        SRes r = {eval_board(own, opp, own_m, opp_m), 64, 1, ht, 0, 0, 0, 1};
        return r;
    }

    if (own_m == 0ULL) {
        uint64_t opp_m = gen_moves(opp, own);
        if (opp_m == 0ULL) {
            SRes r = {terminal_score(own, opp), 64, 1, ht, 0, 0, 0, 0};
            return r;
        }
        SRes ps = negamax(opp, own, 1 - stm, dp - 1, -beta, -al,
                          h ^ z[128], gen, allow_mpc, tt, z);
        SRes r = {-ps.sc, 64, 1 + ps.nd, ht + ps.ht, ps.ct, ps.mp, ps.mc, ps.ev};
        return r;
    }

    int64_t nd_acc = 1;
    int64_t ht_acc = ht;
    int64_t ct_acc = 0;
    int64_t mp_acc = 0;
    int64_t mc_acc = 0;
    int64_t ev_acc = 0;

    /* Multi-ProbCut (2-tier linear regression pruning) */
    int32_t tot_discs = bb_pop(own | opp);
    int32_t empties = 64 - tot_discs;
    if (allow_mpc != 0 && dp >= 4 && empties > 8 && al > -MATE_BOUND && beta < MATE_BOUND) {
        int64_t a_q10 = (tot_discs <= 24) ? 1080 : ((tot_discs <= 44) ? 1050 : 1024);
        int64_t tsig1 = (tot_discs <= 24) ? 260000 : ((tot_discs <= 44) ? 230000 : 200000);
        int64_t tsig2 = (tot_discs <= 24) ? 175000 : ((tot_discs <= 44) ? 155000 : 135000);

        if (dp >= 6) {
            int32_t sd1 = dp - 4;
            int64_t bb1 = div_trunc(beta * 1024 + tsig1, a_q10);
            if (bb1 < MATE_BOUND) {
                SRes p1 = negamax(own, opp, stm, sd1, bb1 - 1, bb1, h, gen, 0, tt, z);
                nd_acc += p1.nd;
                ht_acc += p1.ht;
                ct_acc += p1.ct;
                mp_acc += 1 + p1.mp;
                mc_acc += p1.mc;
                ev_acc += p1.ev;
                if (p1.sc >= bb1) {
                    SRes r = {beta, 64, nd_acc, ht_acc, ct_acc, mp_acc, mc_acc + 1, ev_acc};
                    return r;
                }
            }
            int64_t ba1 = div_trunc(al * 1024 - tsig1, a_q10);
            if (ba1 > -MATE_BOUND) {
                SRes p2 = negamax(own, opp, stm, sd1, ba1, ba1 + 1, h, gen, 0, tt, z);
                nd_acc += p2.nd;
                ht_acc += p2.ht;
                ct_acc += p2.ct;
                mp_acc += 1 + p2.mp;
                mc_acc += p2.mc;
                ev_acc += p2.ev;
                if (p2.sc <= ba1) {
                    SRes r = {al, 64, nd_acc, ht_acc, ct_acc, mp_acc, mc_acc + 1, ev_acc};
                    return r;
                }
            }
        }

        {
            int32_t sd2 = dp - 2;
            int64_t bb2 = div_trunc(beta * 1024 + tsig2, a_q10);
            if (bb2 < MATE_BOUND) {
                SRes p3 = negamax(own, opp, stm, sd2, bb2 - 1, bb2, h, gen, 0, tt, z);
                nd_acc += p3.nd;
                ht_acc += p3.ht;
                ct_acc += p3.ct;
                mp_acc += 1 + p3.mp;
                mc_acc += p3.mc;
                ev_acc += p3.ev;
                if (p3.sc >= bb2) {
                    SRes r = {beta, 64, nd_acc, ht_acc, ct_acc, mp_acc, mc_acc + 1, ev_acc};
                    return r;
                }
            }
            int64_t ba2 = div_trunc(al * 1024 - tsig2, a_q10);
            if (ba2 > -MATE_BOUND) {
                SRes p4 = negamax(own, opp, stm, sd2, ba2, ba2 + 1, h, gen, 0, tt, z);
                nd_acc += p4.nd;
                ht_acc += p4.ht;
                ct_acc += p4.ct;
                mp_acc += 1 + p4.mp;
                mc_acc += p4.mc;
                ev_acc += p4.ev;
                if (p4.sc <= ba2) {
                    SRes r = {al, 64, nd_acc, ht_acc, ct_acc, mp_acc, mc_acc + 1, ev_acc};
                    return r;
                }
            }
        }
    }

    NodeCtx ctx = {own, opp, stm, dp, beta, h, gen, allow_mpc};
    BAcc acc = {al, -INF_SCORE, 64, 0, nd_acc, ht_acc, ct_acc, mp_acc, mc_acc, ev_acc, 0};
    uint64_t rem = own_m;

    if (tt_mv < 64 && ((rem >> (uint32_t)tt_mv) & 1ULL) != 0ULL) {
        acc = search_move(&ctx, tt_mv, acc, tt, z);
        rem &= ~(1ULL << (uint32_t)tt_mv);
    }

    uint64_t b_cor = rem & CORNERS_U64;
    uint64_t b_edg = rem & EDGES_U64;
    uint64_t b_s16 = rem & SWEET16_U64;
    uint64_t b_csq = rem & C_SQUARES_U64;
    uint64_t b_xsq = rem & X_SQUARES_U64;
    uint64_t b_inr = rem & ~(CORNERS_U64 | EDGES_U64 | SWEET16_U64 | C_SQUARES_U64 | X_SQUARES_U64);

    acc = search_bucket(&ctx, b_cor, acc, tt, z);
    acc = search_bucket(&ctx, b_edg, acc, tt, z);
    acc = search_bucket(&ctx, b_s16, acc, tt, z);
    acc = search_bucket(&ctx, b_inr, acc, tt, z);
    acc = search_bucket(&ctx, b_csq, acc, tt, z);
    acc = search_bucket(&ctx, b_xsq, acc, tt, z);

    int32_t fl = (acc.sc <= orig_al) ? 3 : ((acc.sc >= beta) ? 2 : 1);
    int64_t meta = ((int64_t)gen << 20) | ((int64_t)dp << 10) | ((int64_t)fl << 7) | (int64_t)acc.mv;
    tt[base] = (int64_t)h;
    tt[base + 1] = meta;
    tt[base + 2] = acc.sc;

    SRes res = {acc.sc, acc.mv, acc.nd, acc.ht, acc.ct, acc.mp, acc.mc, acc.ev};
    return res;
}

static int32_t nth_set_bit(uint64_t b, int32_t k) {
    uint32_t lo = (uint32_t)b;
    int32_t cnt = 0;
    while (lo != 0u) {
        int32_t sq = ctz32_nz(lo);
        if (cnt == k) return sq;
        cnt++;
        lo &= lo - 1u;
    }
    uint32_t hi = (uint32_t)(b >> 32);
    while (hi != 0u) {
        int32_t sq = 32 + ctz32_nz(hi);
        if (cnt == k) return sq;
        cnt++;
        hi &= hi - 1u;
    }
    return 64;
}

static void build_pos(int32_t idx, uint64_t *out_own, uint64_t *out_opp, int32_t *out_stm) {
    uint64_t own = (1ULL << 28) | (1ULL << 35);
    uint64_t opp = (1ULL << 27) | (1ULL << 36);
    int32_t stm = 0;
    int32_t plies = 10 + (idx % 6) * 4;
    uint32_t seed = 0x51a7f319u ^ (uint32_t)((idx + 1) * 2654435761u);
    for (int32_t p = 0; p < plies; p++) {
        uint64_t m = gen_moves(own, opp);
        if (m == 0ULL) {
            uint64_t om = gen_moves(opp, own);
            if (om == 0ULL) {
                break;
            }
            uint64_t tmp = own;
            own = opp;
            opp = tmp;
            stm = 1 - stm;
        } else {
            seed = xs32(seed);
            int32_t cnt = bb_pop(m);
            int32_t pick = (int32_t)(seed % (uint32_t)cnt);
            int32_t sq = nth_set_bit(m, pick);
            uint64_t fl = compute_flips(own, opp, sq);
            uint64_t nown = own | (1ULL << (uint32_t)sq) | fl;
            uint64_t nopp = opp & ~fl;
            own = nopp;
            opp = nown;
            stm = 1 - stm;
        }
    }
    *out_own = own;
    *out_opp = opp;
    *out_stm = stm;
}

static uint64_t fnv_u32(uint64_t h, uint32_t v) {
    h ^= (uint64_t)(v & 0xffu);
    h *= FNV_PRIME;
    h ^= (uint64_t)((v >> 8) & 0xffu);
    h *= FNV_PRIME;
    h ^= (uint64_t)((v >> 16) & 0xffu);
    h *= FNV_PRIME;
    h ^= (uint64_t)((v >> 24) & 0xffu);
    h *= FNV_PRIME;
    return h;
}

static int32_t parse_scale(int argc, char **argv) {
    if (argc <= 1 || argv[1][0] == '\0') {
        return 1;
    }
    int64_t acc = 0;
    for (int32_t i = 0; argv[1][i] != '\0'; i++) {
        int32_t d = (int32_t)(unsigned char)argv[1][i] - 48;
        if (d < 0 || d > 9 || acc * 10 + d > 1000000) {
            return 1;
        }
        acc = acc * 10 + d;
    }
    return (acc > 0) ? (int32_t)acc : 1;
}

int main(int argc, char **argv) {
    int32_t scale = parse_scale(argc, argv);
    uint64_t z[129];
    zobrist_init(z);

    uint64_t init_b = (1ULL << 28) | (1ULL << 35);
    uint64_t init_w = (1ULL << 27) | (1ULL << 36);
    uint64_t init_m = gen_moves(init_b, init_w);
    uint64_t init_f = compute_flips(init_b, init_w, 19);
    int32_t ok = (bb_pop(init_m) == 4
                  && (uint32_t)init_m == 67633152u
                  && (uint32_t)(init_m >> 32) == 4128u
                  && bb_pop(init_b | (1ULL << 19) | init_f) == 4
                  && bb_pop(init_w & ~init_f) == 1);

    int64_t *tt = (int64_t *)calloc((size_t)(TT_SIZE * 3), sizeof(int64_t));
    if (tt == NULL) {
        return 2;
    }

    int32_t num_pos = 6 * scale;
    int64_t total_nd = 0;
    int64_t total_ht = 0;
    int64_t total_ct = 0;
    int64_t total_mp = 0;
    int64_t total_mc = 0;
    int64_t total_ev = 0;
    int64_t score_sum = 0;
    int64_t move_sum = 0;
    uint64_t zhash_xor = 0ULL;
    uint64_t fnv = FNV_OFFSET;

    for (int32_t p = 0; p < num_pos; p++) {
        uint64_t own = 0ULL;
        uint64_t opp = 0ULL;
        int32_t stm = 0;
        build_pos(p, &own, &opp, &stm);
        uint64_t zh = board_hash(own, opp, stm, z);

        int64_t bsc = 0;
        int32_t bmv = 64;
        int64_t pnd = 0;
        int64_t pht = 0;
        int64_t pct = 0;
        int64_t pmp = 0;
        int64_t pmc = 0;
        int64_t pev = 0;

        for (int32_t d = 1; d <= MAX_DEPTH; d++) {
            SRes sr = negamax(own, opp, stm, d, -INF_SCORE, INF_SCORE, zh, p + 1, 1, tt, z);
            bsc = sr.sc;
            bmv = sr.mv;
            pnd += sr.nd;
            pht += sr.ht;
            pct += sr.ct;
            pmp += sr.mp;
            pmc += sr.mc;
            pev += sr.ev;
        }

        uint64_t legal = gen_moves(own, opp);
        int32_t mv_ok = (legal == 0ULL) || (bmv < 64 && ((legal >> (uint32_t)bmv) & 1ULL) != 0ULL);
        ok = ok && mv_ok;

        fnv = fnv_u32(fnv, (uint32_t)p);
        fnv = fnv_u32(fnv, (uint32_t)bmv);
        fnv = fnv_u32(fnv, (uint32_t)(bsc + 1000000));
        fnv = fnv_u32(fnv, (uint32_t)pnd);
        fnv = fnv_u32(fnv, (uint32_t)pht);
        fnv = fnv_u32(fnv, (uint32_t)pct);
        fnv = fnv_u32(fnv, (uint32_t)pmp);
        fnv = fnv_u32(fnv, (uint32_t)pmc);
        fnv = fnv_u32(fnv, (uint32_t)pev);
        fnv = fnv_u32(fnv, (uint32_t)zh);
        fnv = fnv_u32(fnv, (uint32_t)(zh >> 32));

        total_nd += pnd;
        total_ht += pht;
        total_ct += pct;
        total_mp += pmp;
        total_mc += pmc;
        total_ev += pev;
        score_sum += bsc;
        move_sum += (int64_t)bmv;
        zhash_xor ^= zh;
    }

    free(tt);

    printf("othello_bitboard_mpc_search scale=%d positions=%d max_depth=%d tt_size=%d check=%s\n",
           scale, num_pos, MAX_DEPTH, TT_SIZE, ok ? "PASS" : "FAIL");
    printf("stats nodes=%lld tt_hits=%lld ab_cuts=%lld mpc_probes=%lld mpc_cuts=%lld evals=%lld\n",
           (long long)total_nd, (long long)total_ht, (long long)total_ct,
           (long long)total_mp, (long long)total_mc, (long long)total_ev);
    printf("result score_sum=%lld move_sum=%lld zhash_xor=%016llx fnv1a64=%016llx\n",
           (long long)score_sum, (long long)move_sum,
           (unsigned long long)zhash_xor, (unsigned long long)fnv);
    return ok ? 0 : 1;
}
