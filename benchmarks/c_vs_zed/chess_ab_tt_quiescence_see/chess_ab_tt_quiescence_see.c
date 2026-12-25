/*
 * Bitboard Chess Engine Benchmark: Negamax Alpha-Beta + Zobrist Transposition Table
 * + MVV-LVA + Static Exchange Evaluation (SEE) with X-rays + Quiescence Search.
 *
 * Self-contained deterministic C99 reference paired bit-for-bit with
 * chess_ab_tt_quiescence_see.zed.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define M32 0xFFFFFFFFu
#define TT_SIZE 16384
#define TT_MASK (TT_SIZE - 1)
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

static const int PVAL[6] = {100, 320, 330, 500, 900, 20000};

static const int PST_P[64] = {
     0,  0,  0,  0,  0,  0,  0,  0,
     5, 10, 10,-20,-20, 10, 10,  5,
     5, -5,-10,  0,  0,-10, -5,  5,
     0,  0,  0, 20, 20,  0,  0,  0,
     5,  5, 10, 25, 25, 10,  5,  5,
    10, 10, 20, 30, 30, 20, 10, 10,
    50, 50, 50, 50, 50, 50, 50, 50,
     0,  0,  0,  0,  0,  0,  0,  0
};

static const int PST_N[64] = {
   -50,-40,-30,-30,-30,-30,-40,-50,
   -40,-20,  0,  5,  5,  0,-20,-40,
   -30,  5, 10, 15, 15, 10,  5,-30,
   -30,  0, 15, 20, 20, 15,  0,-30,
   -30,  5, 15, 20, 20, 15,  5,-30,
   -30,  0, 10, 15, 15, 10,  0,-30,
   -40,-20,  0,  0,  0,  0,-20,-40,
   -50,-40,-30,-30,-30,-30,-40,-50
};

static const int PST_B[64] = {
   -20,-10,-10,-10,-10,-10,-10,-20,
   -10,  5,  0,  0,  0,  0,  5,-10,
   -10, 10, 10, 10, 10, 10, 10,-10,
   -10,  0, 10, 10, 10, 10,  0,-10,
   -10,  5,  5, 10, 10,  5,  5,-10,
   -10,  0,  5, 10, 10,  5,  0,-10,
   -10,  0,  0,  0,  0,  0,  0,-10,
   -20,-10,-10,-10,-10,-10,-10,-20
};

static const int PST_R[64] = {
     0,  0,  0,  5,  5,  0,  0,  0,
    -5,  0,  0,  0,  0,  0,  0, -5,
    -5,  0,  0,  0,  0,  0,  0, -5,
    -5,  0,  0,  0,  0,  0,  0, -5,
    -5,  0,  0,  0,  0,  0,  0, -5,
    -5,  0,  0,  0,  0,  0,  0, -5,
     5, 10, 10, 10, 10, 10, 10,  5,
     0,  0,  0,  0,  0,  0,  0,  0
};

static const int PST_Q[64] = {
   -20,-10,-10, -5, -5,-10,-10,-20,
   -10,  0,  5,  0,  0,  0,  0,-10,
   -10,  5,  5,  5,  5,  5,  0,-10,
     0,  0,  5,  5,  5,  5,  0, -5,
    -5,  0,  5,  5,  5,  5,  0, -5,
   -10,  0,  5,  5,  5,  5,  0,-10,
   -10,  0,  0,  0,  0,  0,  0,-10,
   -20,-10,-10, -5, -5,-10,-10,-20
};

static const int PST_K[64] = {
    20, 30, 10,  0,  0, 10, 30, 20,
    20, 20,  0,  0,  0,  0, 20, 20,
   -10,-20,-20,-20,-20,-20,-20,-10,
   -20,-30,-30,-40,-40,-30,-30,-20,
   -30,-40,-40,-50,-50,-40,-40,-30,
   -30,-40,-40,-50,-50,-40,-40,-30,
   -30,-40,-40,-50,-50,-40,-40,-30,
   -30,-40,-40,-50,-50,-40,-40,-30
};

typedef struct {
    uint32_t ray_lo[512];
    uint32_t ray_hi[512];
    uint32_t kn_lo[64];
    uint32_t kn_hi[64];
    uint32_t kg_lo[64];
    uint32_t kg_hi[64];
    uint32_t pa_lo[128];
    uint32_t pa_hi[128];
    uint32_t zob_lo[781];
    uint32_t zob_hi[781];
    int pst[384];
    int castle_mask[64];
} Tables;

typedef struct {
    int64_t bd[96];
    int64_t tt[TT_SIZE * 4];
    int64_t killers[MAX_PLY * 2];
    int64_t hist[8192];
    int64_t mv_buf[MAX_PLY * MAX_MOVES];
    int64_t sc_buf[MAX_PLY * MAX_MOVES];
    int64_t undo[MAX_PLY * 8];
    int64_t stats[8];
    int64_t res;
} Search;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Fnv64;

static inline uint32_t blo(int sq) { return (sq >= 0 && sq < 32) ? (1u << sq) : 0u; }
static inline uint32_t bhi(int sq) { return (sq >= 32 && sq < 64) ? (1u << (sq - 32)) : 0u; }

static Fnv64 fnv_i64(Fnv64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    uint32_t hi = h.hi;
    uint32_t lo = h.lo;
    for (int k = 0; k < 8; k++) {
        uint32_t b = (uint32_t)((uv >> (k * 8)) & 255u);
        uint32_t x = lo ^ b;
        uint64_t p = (uint64_t)x * 435u;
        hi = (uint32_t)((((uint64_t)hi * 435u) + (p >> 32) + ((uint64_t)(x & 0xFFFFFFu) * 256u)) & M32);
        lo = (uint32_t)(p & M32);
    }
    Fnv64 out = {hi, lo};
    return out;
}

static int lsb64(uint32_t lo, uint32_t hi) {
    uint32_t v;
    int r;
    if (lo != 0u) {
        v = lo;
        r = 0;
    } else if (hi != 0u) {
        v = hi;
        r = 32;
    } else {
        return -1;
    }
    if ((v & 0xFFFFu) == 0u) { v >>= 16; r += 16; }
    if ((v & 0xFFu) == 0u) { v >>= 8; r += 8; }
    if ((v & 0xFu) == 0u) { v >>= 4; r += 4; }
    if ((v & 0x3u) == 0u) { v >>= 2; r += 2; }
    if ((v & 0x1u) == 0u) { r += 1; }
    return r;
}

static int msb64(uint32_t lo, uint32_t hi) {
    uint32_t v;
    int r;
    if (hi != 0u) {
        v = hi;
        r = 32;
    } else if (lo != 0u) {
        v = lo;
        r = 0;
    } else {
        return -1;
    }
    if ((v >> 16) != 0u) { v >>= 16; r += 16; }
    if ((v >> 8) != 0u) { v >>= 8; r += 8; }
    if ((v >> 4) != 0u) { v >>= 4; r += 4; }
    if ((v >> 2) != 0u) { v >>= 2; r += 2; }
    if ((v >> 1) != 0u) { r += 1; }
    return r;
}

static int popcnt32(uint32_t x) {
    x = x - ((x >> 1) & 0x55555555u);
    x = (x & 0x33333333u) + ((x >> 2) & 0x33333333u);
    x = (x + (x >> 4)) & 0x0F0F0F0Fu;
    return (int)((x * 0x01010101u) >> 24);
}

static uint32_t xorshift32(uint32_t s) {
    s ^= (s << 13) & M32;
    s ^= s >> 17;
    s ^= (s << 5) & M32;
    return s & M32;
}

static void init_tables(Tables *t) {
    static const int dr[8] = {1, 0, -1, 0, 1, 1, -1, -1};
    static const int df[8] = {0, 1, 0, -1, 1, -1, 1, -1};
    static const int kdr[8] = {-2, -2, -1, -1, 1, 1, 2, 2};
    static const int kdf[8] = {-1, 1, -2, 2, -2, 2, -1, 1};

    memset(t, 0, sizeof(*t));
    for (int d = 0; d < 8; d++) {
        for (int sq = 0; sq < 64; sq++) {
            int r = sq >> 3, f = sq & 7;
            uint32_t ml = 0u, mh = 0u;
            int cr = r + dr[d], cf = f + df[d];
            while (cr >= 0 && cr < 8 && cf >= 0 && cf < 8) {
                int q = cr * 8 + cf;
                ml |= blo(q);
                mh |= bhi(q);
                cr += dr[d];
                cf += df[d];
            }
            t->ray_lo[d * 64 + sq] = ml;
            t->ray_hi[d * 64 + sq] = mh;
        }
    }
    for (int sq = 0; sq < 64; sq++) {
        int r = sq >> 3, f = sq & 7;
        uint32_t nl = 0u, nh = 0u, gl = 0u, gh = 0u;
        for (int i = 0; i < 8; i++) {
            int nr = r + kdr[i], nf = f + kdf[i];
            if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
                int q = nr * 8 + nf;
                nl |= blo(q);
                nh |= bhi(q);
            }
            int gr = r + dr[i], gf = f + df[i];
            if (gr >= 0 && gr < 8 && gf >= 0 && gf < 8) {
                int q = gr * 8 + gf;
                gl |= blo(q);
                gh |= bhi(q);
            }
        }
        t->kn_lo[sq] = nl;
        t->kn_hi[sq] = nh;
        t->kg_lo[sq] = gl;
        t->kg_hi[sq] = gh;

        uint32_t wpl = 0u, wph = 0u, bpl = 0u, bph = 0u;
        if (r < 7 && f > 0) { wpl |= blo(sq + 7); wph |= bhi(sq + 7); }
        if (r < 7 && f < 7) { wpl |= blo(sq + 9); wph |= bhi(sq + 9); }
        if (r > 0 && f > 0) { bpl |= blo(sq - 9); bph |= bhi(sq - 9); }
        if (r > 0 && f < 7) { bpl |= blo(sq - 7); bph |= bhi(sq - 7); }
        t->pa_lo[sq] = wpl;
        t->pa_hi[sq] = wph;
        t->pa_lo[64 + sq] = bpl;
        t->pa_hi[64 + sq] = bph;

        t->castle_mask[sq] = 15;
    }
    t->castle_mask[0] = 15 - 2;
    t->castle_mask[4] = 15 - 3;
    t->castle_mask[7] = 15 - 1;
    t->castle_mask[56] = 15 - 8;
    t->castle_mask[60] = 15 - 12;
    t->castle_mask[63] = 15 - 4;

    uint32_t s = 0x9E3779B9u;
    for (int i = 0; i < 781; i++) {
        s = xorshift32(s);
        t->zob_lo[i] = s;
        s = xorshift32(s);
        t->zob_hi[i] = s;
    }
    for (int i = 0; i < 64; i++) {
        t->pst[0 * 64 + i] = PST_P[i];
        t->pst[1 * 64 + i] = PST_N[i];
        t->pst[2 * 64 + i] = PST_B[i];
        t->pst[3 * 64 + i] = PST_R[i];
        t->pst[4 * 64 + i] = PST_Q[i];
        t->pst[5 * 64 + i] = PST_K[i];
    }
}

static void slider_att(const Tables *t, int sq, uint32_t ol, uint32_t oh, int d0,
                       uint32_t *out_l, uint32_t *out_h) {
    uint32_t rl = 0u, rh = 0u;
    for (int k = 0; k < 4; k++) {
        int d = (d0 + k) * 64;
        uint32_t al = t->ray_lo[d + sq];
        uint32_t ah = t->ray_hi[d + sq];
        uint32_t bl = al & ol;
        uint32_t bh = ah & oh;
        if (bl != 0u || bh != 0u) {
            int q = (k >= 2) ? msb64(bl, bh) : lsb64(bl, bh);
            al ^= t->ray_lo[d + q];
            ah ^= t->ray_hi[d + q];
        }
        rl |= al;
        rh |= ah;
    }
    *out_l = rl;
    *out_h = rh;
}

static void occ_side(const int64_t *bd, int side, uint32_t *ol, uint32_t *oh) {
    int b = side * 6;
    *ol = (uint32_t)(bd[b] | bd[b + 1] | bd[b + 2] | bd[b + 3] | bd[b + 4] | bd[b + 5]);
    *oh = (uint32_t)(bd[12 + b] | bd[13 + b] | bd[14 + b] | bd[15 + b] | bd[16 + b] | bd[17 + b]);
}

static int is_sq_attacked(const Tables *t, const int64_t *bd, int sq, int by) {
    int b = by * 6;
    uint32_t ol = (uint32_t)(bd[0] | bd[1] | bd[2] | bd[3] | bd[4] | bd[5] |
                             bd[6] | bd[7] | bd[8] | bd[9] | bd[10] | bd[11]);
    uint32_t oh = (uint32_t)(bd[12] | bd[13] | bd[14] | bd[15] | bd[16] | bd[17] |
                             bd[18] | bd[19] | bd[20] | bd[21] | bd[22] | bd[23]);
    int p_idx = (1 - by) * 64 + sq;
    if ((t->pa_lo[p_idx] & (uint32_t)bd[b]) || (t->pa_hi[p_idx] & (uint32_t)bd[12 + b])) return 1;
    if ((t->kn_lo[sq] & (uint32_t)bd[b + 1]) || (t->kn_hi[sq] & (uint32_t)bd[13 + b])) return 1;
    if ((t->kg_lo[sq] & (uint32_t)bd[b + 5]) || (t->kg_hi[sq] & (uint32_t)bd[17 + b])) return 1;
    uint32_t rl, rh;
    slider_att(t, sq, ol, oh, 0, &rl, &rh);
    if ((rl & (uint32_t)(bd[b + 3] | bd[b + 4])) || (rh & (uint32_t)(bd[15 + b] | bd[16 + b]))) return 1;
    uint32_t bl, bh;
    slider_att(t, sq, ol, oh, 4, &bl, &bh);
    if ((bl & (uint32_t)(bd[b + 2] | bd[b + 4])) || (bh & (uint32_t)(bd[14 + b] | bd[16 + b]))) return 1;
    return 0;
}

static int enc_mv(int f, int to, int pr, int fl, int mp, int cp) {
    return f | (to << 6) | (pr << 12) | (fl << 15) | (mp << 18) | (cp << 21);
}

static int see_capture(const Tables *t, const int64_t *bd, int mv, int side) {
    int f = mv & 63;
    int to = (mv >> 6) & 63;
    int pr = (mv >> 12) & 7;
    int fl = (mv >> 15) & 7;
    int mp = (mv >> 18) & 7;
    int cp = (mv >> 21) & 7;

    int gain[32];
    int cap_v = (fl == FLAG_EP) ? PVAL[0] : ((cp < 6) ? PVAL[cp] : 0);
    int cur_v = PVAL[mp];
    if (pr > 0) {
        cap_v += PVAL[pr] - PVAL[0];
        cur_v = PVAL[pr];
    }
    gain[0] = cap_v;

    uint32_t ol = (uint32_t)(bd[0] | bd[1] | bd[2] | bd[3] | bd[4] | bd[5] |
                             bd[6] | bd[7] | bd[8] | bd[9] | bd[10] | bd[11]);
    uint32_t oh = (uint32_t)(bd[12] | bd[13] | bd[14] | bd[15] | bd[16] | bd[17] |
                             bd[18] | bd[19] | bd[20] | bd[21] | bd[22] | bd[23]);
    ol ^= blo(f);
    oh ^= bhi(f);
    if (fl == FLAG_EP) {
        int ep_cap = (side == 0) ? (to - 8) : (to + 8);
        ol ^= blo(ep_cap);
        oh ^= bhi(ep_cap);
    }

    int d = 1;
    int stm = 1 - side;
    while (d < 32) {
        int b = stm * 6;
        int att_sq = -1;
        int att_pt = -1;

        int p_idx = (1 - stm) * 64 + to;
        uint32_t al = t->pa_lo[p_idx] & (uint32_t)bd[b] & ol;
        uint32_t ah = t->pa_hi[p_idx] & (uint32_t)bd[12 + b] & oh;
        if (al || ah) {
            att_sq = lsb64(al, ah);
            att_pt = 0;
        }
        if (att_sq < 0) {
            al = t->kn_lo[to] & (uint32_t)bd[b + 1] & ol;
            ah = t->kn_hi[to] & (uint32_t)bd[13 + b] & oh;
            if (al || ah) { att_sq = lsb64(al, ah); att_pt = 1; }
        }
        uint32_t bsl = 0u, bsh = 0u, rsl = 0u, rsh = 0u;
        int got_bs = 0, got_rs = 0;
        if (att_sq < 0) {
            slider_att(t, to, ol, oh, 4, &bsl, &bsh);
            got_bs = 1;
            al = bsl & (uint32_t)bd[b + 2] & ol;
            ah = bsh & (uint32_t)bd[14 + b] & oh;
            if (al || ah) { att_sq = lsb64(al, ah); att_pt = 2; }
        }
        if (att_sq < 0) {
            slider_att(t, to, ol, oh, 0, &rsl, &rsh);
            got_rs = 1;
            al = rsl & (uint32_t)bd[b + 3] & ol;
            ah = rsh & (uint32_t)bd[15 + b] & oh;
            if (al || ah) { att_sq = lsb64(al, ah); att_pt = 3; }
        }
        if (att_sq < 0) {
            if (!got_bs) slider_att(t, to, ol, oh, 4, &bsl, &bsh);
            if (!got_rs) slider_att(t, to, ol, oh, 0, &rsl, &rsh);
            al = (bsl | rsl) & (uint32_t)bd[b + 4] & ol;
            ah = (bsh | rsh) & (uint32_t)bd[16 + b] & oh;
            if (al || ah) { att_sq = lsb64(al, ah); att_pt = 4; }
        }
        if (att_sq < 0) {
            al = t->kg_lo[to] & (uint32_t)bd[b + 5] & ol;
            ah = t->kg_hi[to] & (uint32_t)bd[17 + b] & oh;
            if (al || ah) { att_sq = lsb64(al, ah); att_pt = 5; }
        }
        if (att_sq < 0) break;

        gain[d] = cur_v - gain[d - 1];
        ol ^= blo(att_sq);
        oh ^= bhi(att_sq);
        cur_v = PVAL[att_pt];
        if (att_pt == 5) {
            d++;
            break;
        }
        stm = 1 - stm;
        d++;
    }
    while (d > 1) {
        d--;
        int neg_prev = -gain[d - 1];
        int best = (neg_prev > gain[d]) ? neg_prev : gain[d];
        gain[d - 1] = -best;
    }
    return gain[0];
}

static int eval_board(const Tables *t, const int64_t *bd) {
    int score = 0;
    for (int pt = 0; pt < 6; pt++) {
        uint32_t wl = (uint32_t)bd[pt], wh = (uint32_t)bd[12 + pt];
        while (wl || wh) {
            int sq = lsb64(wl, wh);
            wl ^= blo(sq);
            wh ^= bhi(sq);
            score += PVAL[pt] + t->pst[pt * 64 + sq];
        }
        uint32_t bl = (uint32_t)bd[6 + pt], bh = (uint32_t)bd[18 + pt];
        while (bl || bh) {
            int sq = lsb64(bl, bh);
            bl ^= blo(sq);
            bh ^= bhi(sq);
            score -= PVAL[pt] + t->pst[pt * 64 + (sq ^ 56)];
        }
    }
    if (popcnt32((uint32_t)bd[2]) + popcnt32((uint32_t)bd[14]) >= 2) score += 30;
    if (popcnt32((uint32_t)bd[8]) + popcnt32((uint32_t)bd[20]) >= 2) score -= 30;
    return (bd[88] == 0) ? score : -score;
}

static int gen_moves(const Tables *t, const int64_t *bd, int64_t *buf, int base, int caps_only) {
    int side = (int)bd[88];
    int opp = 1 - side;
    int b = side * 6;
    uint32_t my_l, my_h, op_l, op_h;
    occ_side(bd, side, &my_l, &my_h);
    occ_side(bd, opp, &op_l, &op_h);
    uint32_t all_l = my_l | op_l;
    uint32_t all_h = my_h | op_h;
    int cnt = 0;

    uint32_t pl = (uint32_t)bd[b], ph = (uint32_t)bd[12 + b];
    int dir = (side == 0) ? 8 : -8;
    int start_r = (side == 0) ? 1 : 6;
    int promo_r = (side == 0) ? 6 : 1;
    int ep = (int)bd[90];

    while (pl || ph) {
        int sq = lsb64(pl, ph);
        pl ^= blo(sq);
        ph ^= bhi(sq);
        int r = sq >> 3;
        int to1 = sq + dir;
        int empty1 = ((all_l & blo(to1)) == 0u) && ((all_h & bhi(to1)) == 0u);
        if (r == promo_r) {
            if (empty1) {
                if (caps_only) {
                    buf[base + cnt++] = enc_mv(sq, to1, 4, FLAG_QUIET, 0, 6);
                } else {
                    for (int pr = 4; pr >= 1; pr--) {
                        buf[base + cnt++] = enc_mv(sq, to1, pr, FLAG_QUIET, 0, 6);
                    }
                }
            }
        } else if (!caps_only && empty1) {
            buf[base + cnt++] = enc_mv(sq, to1, 0, FLAG_QUIET, 0, 6);
            if (r == start_r) {
                int to2 = to1 + dir;
                if (((all_l & blo(to2)) == 0u) && ((all_h & bhi(to2)) == 0u)) {
                    buf[base + cnt++] = enc_mv(sq, to2, 0, FLAG_DPUSH, 0, 6);
                }
            }
        }
        uint32_t al = t->pa_lo[side * 64 + sq] & op_l;
        uint32_t ah = t->pa_hi[side * 64 + sq] & op_h;
        while (al || ah) {
            int cap_sq = lsb64(al, ah);
            al ^= blo(cap_sq);
            ah ^= bhi(cap_sq);
            int cp = (int)bd[24 + cap_sq] - opp * 6;
            if (r == promo_r) {
                if (caps_only) {
                    buf[base + cnt++] = enc_mv(sq, cap_sq, 4, FLAG_CAP, 0, cp);
                } else {
                    for (int pr = 4; pr >= 1; pr--) {
                        buf[base + cnt++] = enc_mv(sq, cap_sq, pr, FLAG_CAP, 0, cp);
                    }
                }
            } else {
                buf[base + cnt++] = enc_mv(sq, cap_sq, 0, FLAG_CAP, 0, cp);
            }
        }
        if (ep >= 0) {
            if ((t->pa_lo[side * 64 + sq] & blo(ep)) || (t->pa_hi[side * 64 + sq] & bhi(ep))) {
                buf[base + cnt++] = enc_mv(sq, ep, 0, FLAG_EP, 0, 0);
            }
        }
    }

    for (int pt = 1; pt <= 5; pt++) {
        uint32_t xl = (uint32_t)bd[b + pt], xh = (uint32_t)bd[12 + b + pt];
        while (xl || xh) {
            int sq = lsb64(xl, xh);
            xl ^= blo(sq);
            xh ^= bhi(sq);
            uint32_t al = 0u, ah = 0u;
            if (pt == 1) {
                al = t->kn_lo[sq]; ah = t->kn_hi[sq];
            } else if (pt == 2) {
                slider_att(t, sq, all_l, all_h, 4, &al, &ah);
            } else if (pt == 3) {
                slider_att(t, sq, all_l, all_h, 0, &al, &ah);
            } else if (pt == 4) {
                uint32_t l1, h1, l2, h2;
                slider_att(t, sq, all_l, all_h, 0, &l1, &h1);
                slider_att(t, sq, all_l, all_h, 4, &l2, &h2);
                al = l1 | l2; ah = h1 | h2;
            } else {
                al = t->kg_lo[sq]; ah = t->kg_hi[sq];
            }
            al &= ~my_l;
            ah &= ~my_h;
            uint32_t cl = al & op_l, ch = ah & op_h;
            while (cl || ch) {
                int to = lsb64(cl, ch);
                cl ^= blo(to);
                ch ^= bhi(to);
                int cp = (int)bd[24 + to] - opp * 6;
                buf[base + cnt++] = enc_mv(sq, to, 0, FLAG_CAP, pt, cp);
            }
            if (!caps_only) {
                uint32_t ql = al & ~op_l, qh = ah & ~op_h;
                while (ql || qh) {
                    int to = lsb64(ql, qh);
                    ql ^= blo(to);
                    qh ^= bhi(to);
                    buf[base + cnt++] = enc_mv(sq, to, 0, FLAG_QUIET, pt, 6);
                }
            }
        }
    }

    if (!caps_only) {
        int c = (int)bd[89];
        if (side == 0) {
            if ((c & 1) && bd[24 + 5] == -1 && bd[24 + 6] == -1 &&
                !is_sq_attacked(t, bd, 4, 1) && !is_sq_attacked(t, bd, 5, 1) && !is_sq_attacked(t, bd, 6, 1)) {
                buf[base + cnt++] = enc_mv(4, 6, 0, FLAG_KCASTLE, 5, 6);
            }
            if ((c & 2) && bd[24 + 1] == -1 && bd[24 + 2] == -1 && bd[24 + 3] == -1 &&
                !is_sq_attacked(t, bd, 4, 1) && !is_sq_attacked(t, bd, 3, 1) && !is_sq_attacked(t, bd, 2, 1)) {
                buf[base + cnt++] = enc_mv(4, 2, 0, FLAG_QCASTLE, 5, 6);
            }
        } else {
            if ((c & 4) && bd[24 + 61] == -1 && bd[24 + 62] == -1 &&
                !is_sq_attacked(t, bd, 60, 0) && !is_sq_attacked(t, bd, 61, 0) && !is_sq_attacked(t, bd, 62, 0)) {
                buf[base + cnt++] = enc_mv(60, 62, 0, FLAG_KCASTLE, 5, 6);
            }
            if ((c & 8) && bd[24 + 57] == -1 && bd[24 + 58] == -1 && bd[24 + 59] == -1 &&
                !is_sq_attacked(t, bd, 60, 0) && !is_sq_attacked(t, bd, 59, 0) && !is_sq_attacked(t, bd, 58, 0)) {
                buf[base + cnt++] = enc_mv(60, 58, 0, FLAG_QCASTLE, 5, 6);
            }
        }
    }
    return cnt;
}

static void toggle_piece(const Tables *t, int64_t *bd, int pc, int sq) {
    bd[pc] ^= blo(sq);
    bd[12 + pc] ^= bhi(sq);
    bd[91] ^= t->zob_lo[pc * 64 + sq];
    bd[92] ^= t->zob_hi[pc * 64 + sq];
}

static void make_move(const Tables *t, Search *sr, int mv, int ply) {
    int64_t *bd = sr->bd;
    int u = ply * 8;
    int side = (int)bd[88];
    int opp = 1 - side;
    int f = mv & 63;
    int to = (mv >> 6) & 63;
    int pr = (mv >> 12) & 7;
    int fl = (mv >> 15) & 7;
    int mp = (mv >> 18) & 7;
    int pc = side * 6 + mp;

    sr->undo[u + 0] = bd[24 + to];
    sr->undo[u + 1] = bd[89];
    sr->undo[u + 2] = bd[90];
    sr->undo[u + 3] = bd[91];
    sr->undo[u + 4] = bd[92];
    sr->undo[u + 5] = bd[93];
    sr->undo[u + 6] = bd[94];
    sr->undo[u + 7] = mv;

    if (bd[90] >= 0) {
        int epf = (int)bd[90] & 7;
        bd[91] ^= t->zob_lo[773 + epf];
        bd[92] ^= t->zob_hi[773 + epf];
    }
    int old_c = (int)bd[89];
    for (int bit = 0; bit < 4; bit++) {
        if ((old_c >> bit) & 1) {
            bd[91] ^= t->zob_lo[769 + bit];
            bd[92] ^= t->zob_hi[769 + bit];
        }
    }

    toggle_piece(t, bd, pc, f);
    bd[24 + f] = -1;

    if (fl == FLAG_CAP) {
        int cap_pc = (int)bd[24 + to];
        toggle_piece(t, bd, cap_pc, to);
    } else if (fl == FLAG_EP) {
        int cap_sq = (side == 0) ? (to - 8) : (to + 8);
        int cap_pc = opp * 6;
        toggle_piece(t, bd, cap_pc, cap_sq);
        bd[24 + cap_sq] = -1;
    }

    int dest_pc = (pr > 0) ? (side * 6 + pr) : pc;
    toggle_piece(t, bd, dest_pc, to);
    bd[24 + to] = dest_pc;

    if (mp == 5) {
        bd[93 + side] = to;
    }

    if (fl == FLAG_KCASTLE) {
        int rf = (side == 0) ? 7 : 63;
        int rt = (side == 0) ? 5 : 61;
        int rpc = side * 6 + 3;
        toggle_piece(t, bd, rpc, rf);
        toggle_piece(t, bd, rpc, rt);
        bd[24 + rf] = -1;
        bd[24 + rt] = rpc;
    } else if (fl == FLAG_QCASTLE) {
        int rf = (side == 0) ? 0 : 56;
        int rt = (side == 0) ? 3 : 59;
        int rpc = side * 6 + 3;
        toggle_piece(t, bd, rpc, rf);
        toggle_piece(t, bd, rpc, rt);
        bd[24 + rf] = -1;
        bd[24 + rt] = rpc;
    }

    int new_c = old_c & t->castle_mask[f] & t->castle_mask[to];
    bd[89] = new_c;
    for (int bit = 0; bit < 4; bit++) {
        if ((new_c >> bit) & 1) {
            bd[91] ^= t->zob_lo[769 + bit];
            bd[92] ^= t->zob_hi[769 + bit];
        }
    }

    if (fl == FLAG_DPUSH) {
        int ep_sq = (side == 0) ? (f + 8) : (f - 8);
        bd[90] = ep_sq;
        bd[91] ^= t->zob_lo[773 + (ep_sq & 7)];
        bd[92] ^= t->zob_hi[773 + (ep_sq & 7)];
    } else {
        bd[90] = -1;
    }

    bd[88] = opp;
    bd[91] ^= t->zob_lo[768];
    bd[92] ^= t->zob_hi[768];
}

static void unmake_move(Search *sr, int ply) {
    int64_t *bd = sr->bd;
    int u = ply * 8;
    int mv = (int)sr->undo[u + 7];
    int opp = (int)bd[88];
    int side = 1 - opp;
    int f = mv & 63;
    int to = (mv >> 6) & 63;
    int pr = (mv >> 12) & 7;
    int fl = (mv >> 15) & 7;
    int mp = (mv >> 18) & 7;
    int pc = side * 6 + mp;
    int dest_pc = (pr > 0) ? (side * 6 + pr) : pc;

    bd[dest_pc] ^= blo(to);
    bd[12 + dest_pc] ^= bhi(to);
    bd[pc] ^= blo(f);
    bd[12 + pc] ^= bhi(f);
    bd[24 + f] = pc;
    bd[24 + to] = sr->undo[u + 0];

    if (fl == FLAG_CAP) {
        int cap_pc = (int)sr->undo[u + 0];
        bd[cap_pc] ^= blo(to);
        bd[12 + cap_pc] ^= bhi(to);
    } else if (fl == FLAG_EP) {
        int cap_sq = (side == 0) ? (to - 8) : (to + 8);
        int cap_pc = opp * 6;
        bd[cap_pc] ^= blo(cap_sq);
        bd[12 + cap_pc] ^= bhi(cap_sq);
        bd[24 + cap_sq] = cap_pc;
    } else if (fl == FLAG_KCASTLE) {
        int rf = (side == 0) ? 7 : 63;
        int rt = (side == 0) ? 5 : 61;
        int rpc = side * 6 + 3;
        bd[rpc] ^= blo(rt) ^ blo(rf);
        bd[12 + rpc] ^= bhi(rt) ^ bhi(rf);
        bd[24 + rt] = -1;
        bd[24 + rf] = rpc;
    } else if (fl == FLAG_QCASTLE) {
        int rf = (side == 0) ? 0 : 56;
        int rt = (side == 0) ? 3 : 59;
        int rpc = side * 6 + 3;
        bd[rpc] ^= blo(rt) ^ blo(rf);
        bd[12 + rpc] ^= bhi(rt) ^ bhi(rf);
        bd[24 + rt] = -1;
        bd[24 + rf] = rpc;
    }

    bd[88] = side;
    bd[89] = sr->undo[u + 1];
    bd[90] = sr->undo[u + 2];
    bd[91] = sr->undo[u + 3];
    bd[92] = sr->undo[u + 4];
    bd[93] = sr->undo[u + 5];
    bd[94] = sr->undo[u + 6];
}

static void pick_best(Search *sr, int base, int i, int cnt) {
    int best_j = i;
    int64_t best_s = sr->sc_buf[base + i];
    for (int j = i + 1; j < cnt; j++) {
        if (sr->sc_buf[base + j] > best_s) {
            best_s = sr->sc_buf[base + j];
            best_j = j;
        }
    }
    if (best_j != i) {
        int64_t tm = sr->mv_buf[base + i];
        int64_t ts = sr->sc_buf[base + i];
        sr->mv_buf[base + i] = sr->mv_buf[base + best_j];
        sr->sc_buf[base + i] = sr->sc_buf[base + best_j];
        sr->mv_buf[base + best_j] = tm;
        sr->sc_buf[base + best_j] = ts;
    }
}

static int qsearch(const Tables *t, Search *sr, int alpha, int beta, int ply) {
    sr->stats[1]++;
    int stand_pat = eval_board(t, sr->bd);
    if (ply >= MAX_PLY - 1) return stand_pat;
    if (stand_pat >= beta) return beta;
    if (stand_pat > alpha) alpha = stand_pat;

    int base = ply * MAX_MOVES;
    int cnt = gen_moves(t, sr->bd, sr->mv_buf, base, 1);
    int side = (int)sr->bd[88];
    for (int i = 0; i < cnt; i++) {
        int mv = (int)sr->mv_buf[base + i];
        int pr = (mv >> 12) & 7;
        int mp = (mv >> 18) & 7;
        int cp = (mv >> 21) & 7;
        int vic = (cp < 6) ? PVAL[cp] : 0;
        int sc = vic * 10 - PVAL[mp] + (pr > 0 ? PVAL[pr] * 10 : 0);
        sr->sc_buf[base + i] = sc;
    }

    for (int i = 0; i < cnt; i++) {
        pick_best(sr, base, i, cnt);
        int mv = (int)sr->mv_buf[base + i];
        int pr = (mv >> 12) & 7;
        int cp = (mv >> 21) & 7;
        int vic = (cp < 6) ? PVAL[cp] : 0;
        int delta = vic + (pr > 0 ? PVAL[pr] : 0) + 200;
        if (stand_pat + delta < alpha) continue;

        sr->stats[4]++;
        int sv = see_capture(t, sr->bd, mv, side);
        if (sv < 0) {
            sr->stats[5]++;
            continue;
        }

        make_move(t, sr, mv, ply);
        int ksq = (int)sr->bd[93 + side];
        int illegal = is_sq_attacked(t, sr->bd, ksq, 1 - side);
        if (illegal) {
            unmake_move(sr, ply);
            continue;
        }
        int sc = -qsearch(t, sr, -beta, -alpha, ply + 1);
        unmake_move(sr, ply);

        if (sc >= beta) {
            sr->stats[6]++;
            return beta;
        }
        if (sc > alpha) alpha = sc;
    }
    return alpha;
}

static int negamax(const Tables *t, Search *sr, int depth, int alpha, int beta, int ply) {
    sr->stats[0]++;
    int side = (int)sr->bd[88];
    int ksq = (int)sr->bd[93 + side];
    int in_check = is_sq_attacked(t, sr->bd, ksq, 1 - side);
    if (in_check && ply < MAX_PLY - 4) depth++;
    if (depth <= 0 || ply >= MAX_PLY - 1) {
        return qsearch(t, sr, alpha, beta, ply);
    }

    int orig_alpha = alpha;
    uint32_t zlo = (uint32_t)sr->bd[91];
    uint32_t zhi = (uint32_t)sr->bd[92];
    int tt_idx = (int)(zlo & TT_MASK) * 4;
    int tt_mv = 0;

    if ((uint32_t)sr->tt[tt_idx] == zlo && (uint32_t)sr->tt[tt_idx + 1] == zhi) {
        int64_t meta = sr->tt[tt_idx + 2];
        int tt_flag = (int)((meta >> 8) & 3);
        if (tt_flag != TT_NONE) {
            sr->stats[2]++;
            int tt_depth = (int)(meta & 255);
            tt_mv = (int)(meta >> 10);
            if (tt_depth >= depth && ply > 0) {
                int tt_sc = (int)sr->tt[tt_idx + 3];
                if (tt_sc > MATE_SCORE - 100) tt_sc -= ply;
                else if (tt_sc < -MATE_SCORE + 100) tt_sc += ply;
                if (tt_flag == TT_EXACT) { sr->stats[3]++; return tt_sc; }
                if (tt_flag == TT_LOWER && tt_sc > alpha) alpha = tt_sc;
                else if (tt_flag == TT_UPPER && tt_sc < beta) beta = tt_sc;
                if (alpha >= beta) { sr->stats[3]++; return tt_sc; }
            }
        }
    }

    int base = ply * MAX_MOVES;
    int cnt = gen_moves(t, sr->bd, sr->mv_buf, base, 0);
    int k0 = (int)sr->killers[ply * 2];
    int k1 = (int)sr->killers[ply * 2 + 1];

    for (int i = 0; i < cnt; i++) {
        int mv = (int)sr->mv_buf[base + i];
        int sc;
        if (mv == tt_mv && tt_mv != 0) {
            sc = 1000000;
        } else {
            int fl = (mv >> 15) & 7;
            int pr = (mv >> 12) & 7;
            if (fl == FLAG_CAP || fl == FLAG_EP) {
                sr->stats[4]++;
                int sv = see_capture(t, sr->bd, mv, side);
                int mp = (mv >> 18) & 7;
                int cp = (mv >> 21) & 7;
                int vic = (cp < 6) ? PVAL[cp] : 100;
                int mvv = vic * 10 - PVAL[mp];
                sc = (sv >= 0) ? (500000 + mvv + sv) : (-100000 + sv);
            } else if (pr > 0) {
                sc = 450000 + PVAL[pr];
            } else if (mv == k0) {
                sc = 300000;
            } else if (mv == k1) {
                sc = 290000;
            } else {
                int f = mv & 63;
                int to = (mv >> 6) & 63;
                sc = (int)sr->hist[side * 4096 + f * 64 + to];
            }
        }
        sr->sc_buf[base + i] = sc;
    }

    int best_sc = -INF_SCORE;
    int best_mv = 0;
    int legal = 0;

    for (int i = 0; i < cnt; i++) {
        pick_best(sr, base, i, cnt);
        int mv = (int)sr->mv_buf[base + i];
        make_move(t, sr, mv, ply);
        int my_k = (int)sr->bd[93 + side];
        if (is_sq_attacked(t, sr->bd, my_k, 1 - side)) {
            unmake_move(sr, ply);
            continue;
        }
        legal++;
        int sc = -negamax(t, sr, depth - 1, -beta, -alpha, ply + 1);
        unmake_move(sr, ply);

        if (sc > best_sc) {
            best_sc = sc;
            best_mv = mv;
            if (sc > alpha) {
                alpha = sc;
                if (alpha >= beta) {
                    sr->stats[6]++;
                    int fl = (mv >> 15) & 7;
                    if (fl != FLAG_CAP && fl != FLAG_EP) {
                        if (mv != sr->killers[ply * 2]) {
                            sr->killers[ply * 2 + 1] = sr->killers[ply * 2];
                            sr->killers[ply * 2] = mv;
                        }
                        int f = mv & 63;
                        int to = (mv >> 6) & 63;
                        int hidx = side * 4096 + f * 64 + to;
                        int64_t nh = sr->hist[hidx] + depth * depth;
                        sr->hist[hidx] = (nh > 200000) ? 200000 : nh;
                    }
                    break;
                }
            }
        }
    }

    if (legal == 0) {
        return in_check ? (-MATE_SCORE + ply) : 0;
    }

    int flag = (best_sc <= orig_alpha) ? TT_UPPER : ((best_sc >= beta) ? TT_LOWER : TT_EXACT);
    int store_sc = best_sc;
    if (store_sc > MATE_SCORE - 100) store_sc += ply;
    else if (store_sc < -MATE_SCORE + 100) store_sc -= ply;

    sr->tt[tt_idx] = (int64_t)zlo;
    sr->tt[tt_idx + 1] = (int64_t)zhi;
    sr->tt[tt_idx + 2] = (int64_t)depth | ((int64_t)flag << 8) | ((int64_t)best_mv << 10);
    sr->tt[tt_idx + 3] = store_sc;
    if (ply == 0) sr->res = best_mv;
    return best_sc;
}

static void load_pos(const Tables *t, Search *sr, const int *pcs, int side, int castle, int ep) {
    memset(sr->bd, 0, sizeof(sr->bd));
    for (int sq = 0; sq < 64; sq++) sr->bd[24 + sq] = -1;
    sr->bd[88] = side;
    sr->bd[89] = castle;
    sr->bd[90] = ep;

    uint32_t zlo = 0u, zhi = 0u;
    for (int sq = 0; sq < 64; sq++) {
        int pc = pcs[sq];
        if (pc >= 0) {
            sr->bd[pc] |= blo(sq);
            sr->bd[12 + pc] |= bhi(sq);
            sr->bd[24 + sq] = pc;
            zlo ^= t->zob_lo[pc * 64 + sq];
            zhi ^= t->zob_hi[pc * 64 + sq];
            if (pc == 5) sr->bd[93] = sq;
            if (pc == 11) sr->bd[94] = sq;
        }
    }
    if (side == 1) { zlo ^= t->zob_lo[768]; zhi ^= t->zob_hi[768]; }
    for (int bit = 0; bit < 4; bit++) {
        if ((castle >> bit) & 1) {
            zlo ^= t->zob_lo[769 + bit];
            zhi ^= t->zob_hi[769 + bit];
        }
    }
    if (ep >= 0) {
        zlo ^= t->zob_lo[773 + (ep & 7)];
        zhi ^= t->zob_hi[773 + (ep & 7)];
    }
    sr->bd[91] = zlo;
    sr->bd[92] = zhi;
}

static void parse_fen_board(const char *fen, int *pcs) {
    for (int i = 0; i < 64; i++) pcs[i] = -1;
    int r = 7, f = 0;
    for (int i = 0; fen[i] != '\0'; i++) {
        char c = fen[i];
        if (c == '/') { r--; f = 0; continue; }
        if (c >= '1' && c <= '8') { f += c - '0'; continue; }
        int pc = -1;
        if (c == 'P') pc = 0; else if (c == 'N') pc = 1; else if (c == 'B') pc = 2;
        else if (c == 'R') pc = 3; else if (c == 'Q') pc = 4; else if (c == 'K') pc = 5;
        else if (c == 'p') pc = 6; else if (c == 'n') pc = 7; else if (c == 'b') pc = 8;
        else if (c == 'r') pc = 9; else if (c == 'q') pc = 10; else if (c == 'k') pc = 11;
        if (pc >= 0 && r >= 0 && f < 8) {
            pcs[r * 8 + f] = pc;
            f++;
        }
    }
}

static void mv_str(int mv, char *out) {
    int f = mv & 63;
    int to = (mv >> 6) & 63;
    int pr = (mv >> 12) & 7;
    out[0] = (char)('a' + (f & 7));
    out[1] = (char)('1' + (f >> 3));
    out[2] = (char)('a' + (to & 7));
    out[3] = (char)('1' + (to >> 3));
    if (pr > 0) {
        static const char pc[5] = {' ', 'n', 'b', 'r', 'q'};
        out[4] = pc[pr];
        out[5] = '\0';
    } else {
        out[4] = '\0';
    }
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        int v = atoi(argv[1]);
        if (v > 0 && v <= 100) scale = v;
    }

    static Tables tbl;
    static Search sr;
    init_tables(&tbl);

    static const char *fens[6] = {
        "rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR",
        "r3k2r/p1ppqpb1/bn2pnp1/3PN3/1p2P3/2N2Q1p/PPPBBPPP/R3K2R",
        "r1bq1rk1/ppp2ppp/2np1n2/2b1p3/2B1P3/2NP1N2/PPP2PPP/R1BQ1RK1",
        "r2q1rk1/pp2ppbp/2np1np1/8/3NP3/2N1BP2/PPPQ2PP/R3KB1R",
        "8/2p5/3p4/KP5r/1R3p1k/8/4P1P1/8",
        "r3k2r/Pppp1ppp/1b3nbN/nP6/BBP1P3/q4N2/Pp1P2PP/R2Q1RK1"
    };
    static const int castles[6] = {15, 15, 0, 3, 0, 12};
    static const int depths[6] = {5, 5, 5, 5, 6, 4};

    Fnv64 digest = {0xCBF29CE4u, 0x84222325u};
    int64_t tot_nodes = 0, tot_qnodes = 0, tot_tt_hits = 0, tot_tt_cuts = 0;
    int64_t tot_see_calls = 0, tot_see_prunes = 0, tot_beta = 0;
    int last_scores[6] = {0, 0, 0, 0, 0, 0};
    int last_mvs[6] = {0, 0, 0, 0, 0, 0};

    for (int rep = 0; rep < scale; rep++) {
        for (int p = 0; p < 6; p++) {
            int pcs[64];
            parse_fen_board(fens[p], pcs);
            memset(sr.tt, 0, sizeof(sr.tt));
            memset(sr.killers, 0, sizeof(sr.killers));
            memset(sr.hist, 0, sizeof(sr.hist));
            memset(sr.stats, 0, sizeof(sr.stats));
            sr.res = 0;
            load_pos(&tbl, &sr, pcs, 0, castles[p], -1);

            int sc = 0;
            int best_mv = 0;
            for (int d = 1; d <= depths[p]; d++) {
                sc = negamax(&tbl, &sr, d, -INF_SCORE, INF_SCORE, 0);
                best_mv = (int)sr.res;
                digest = fnv_i64(digest, sc);
                digest = fnv_i64(digest, best_mv);
            }
            last_scores[p] = sc;
            last_mvs[p] = best_mv;
            tot_nodes += sr.stats[0];
            tot_qnodes += sr.stats[1];
            tot_tt_hits += sr.stats[2];
            tot_tt_cuts += sr.stats[3];
            tot_see_calls += sr.stats[4];
            tot_see_prunes += sr.stats[5];
            tot_beta += sr.stats[6];
            for (int k = 0; k < 7; k++) digest = fnv_i64(digest, sr.stats[k]);
        }
    }

    printf("chess_ab_tt_quiescence_see scale=%d positions=6\n", scale);
    for (int p = 0; p < 6; p++) {
        char ms[8];
        mv_str(last_mvs[p], ms);
        printf("pos%d depth=%d best=%s score=%d\n", p, depths[p], ms, last_scores[p]);
    }
    printf("stats nodes=%lld qnodes=%lld tt_hits=%lld tt_cutoffs=%lld see_calls=%lld see_prunes=%lld beta_cutoffs=%lld\n",
           (long long)tot_nodes, (long long)tot_qnodes, (long long)tot_tt_hits,
           (long long)tot_tt_cuts, (long long)tot_see_calls, (long long)tot_see_prunes,
           (long long)tot_beta);
    printf("checksum fnv64=%08x%08x\n", digest.hi, digest.lo);
    return 0;
}
