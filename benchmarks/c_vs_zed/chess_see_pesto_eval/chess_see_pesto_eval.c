/*
 * Chess Static Exchange Evaluation (SEE) + PeSTO Tapered Evaluation (C99).
 *
 * Deterministic seeded chess evaluation workload (zero external files, zero timing output):
 *   - 64-bit split-32 bitboard attack tables (knights, kings, pawns, 8 sliding rays)
 *   - Full Static Exchange Evaluation (SEE) with X-ray slider discovery & negamax swap
 *   - Ronald Friederich PeSTO tapered piece-square table evaluation (MG/EG + phase +
 *     bishop-pair + tempo)
 *   - Deterministic LCG position generator spanning opening, middlegame, and endgame
 *     with aligned slider batteries around contested tactical squares
 *   - 64-bit FNV-1a verification checksum with 100% bit-exact Pure-Zed parity
 *
 * Build: gcc -std=c99 -O3 -ffp-contract=off -Wall -Wextra -Werror \
 *            chess_see_pesto_eval.c -o chess_see_pesto_eval_c -lm
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define BASE_POS 4096
#define INIT_SEED 0x5EED1234U

static const int32_t SEE_VAL[6] = { 100, 320, 330, 500, 900, 20000 };
static const int32_t MG_VAL[6] = { 82, 337, 365, 477, 1025, 0 };
static const int32_t EG_VAL[6] = { 94, 281, 297, 512, 936, 0 };
static const int32_t PHASE_W[6] = { 0, 1, 1, 2, 4, 0 };

/* Direction deltas: 0..3 positive (N,NE,E,NW), 4..7 negative (S,SW,W,SE), 8..15 knight, 16..17 wp, 18..19 bp */
static const int32_t DIR_R[20] = {
    1, 1, 0, 1, -1, -1, 0, -1,
    -2, -2, -1, -1, 1, 1, 2, 2,
    -1, -1, 1, 1
};
static const int32_t DIR_F[20] = {
    0, 1, 1, -1, 0, -1, -1, 1,
    -1, 1, -2, 2, -2, 2, -1, 1,
    -1, 1, -1, 1
};

/* Standard PeSTO Middlegame Piece-Square Tables (a8=0 .. h1=63) */
static const int32_t MG_PST[384] = {
    /* Pawn */
      0,   0,   0,   0,   0,   0,   0,   0,  98, 134,  61,  95,  68, 126,  34, -11,
     -6,   7,  26,  31,  65,  56,  25, -20, -14,  13,   6,  21,  23,  12,  17, -23,
    -27,  -2,  -5,  12,  17,   6,  10, -25, -26,  -4,  -4, -10,   3,   3,  33, -12,
    -35,  -1, -20, -23, -15,  24,  38, -22,   0,   0,   0,   0,   0,   0,   0,   0,
    /* Knight */
   -167, -89, -34, -49,  61, -97, -15,-107, -73, -41,  72,  36,  23,  62,   7, -17,
    -47,  60,  37,  65,  84, 129,  73,  44,  -9,  17,  19,  53,  37,  69,  18,  22,
    -13,   4,  16,  13,  28,  19,  21,  -8, -23,  -9,  12,  10,  19,  17,  25, -16,
    -29, -53, -12,  -3,  -1,  18, -14, -19,-105, -21, -58, -33, -17, -28, -19, -23,
    /* Bishop */
    -29,   4, -82, -37, -25, -42,   7,  -8, -26,  16, -18, -13,  30,  59,  18, -47,
    -16,  37,  43,  40,  35,  50,  37,  -2,  -4,   5,  19,  50,  37,  37,   7,  -2,
     -6,  13,  13,  26,  34,  12,  10,   4,   0,  15,  15,  15,  14,  27,  18,  10,
      4,  15,  16,   0,   7,  21,  33,   1, -33,  -3, -14, -21, -13, -12, -39, -21,
    /* Rook */
     32,  42,  32,  51,  63,   9,  31,  43,  27,  32,  58,  62,  80,  67,  26,  44,
     -5,  19,  26,  36,  17,  45,  61,  16, -24, -11,   7,  26,  24,  35,  -8, -20,
    -36, -26, -12,  -1,   9,  -7,   6, -23, -45, -25, -16, -17,   3,   0,  -5, -33,
    -44, -16, -20,  -9,  -1,  11,  -6, -71, -19, -13,   1,  17,  16,   7, -37, -26,
    /* Queen */
    -28,   0,  29,  12,  59,  44,  43,  45, -24, -39,  -5,   1, -16,  57,  28,  54,
    -13, -17,   7,   8,  29,  56,  47,  57, -27, -27, -16, -16,  -1,  17,  -2,   1,
     -9, -26,  -9, -10,  -2,  -4,   3,  -3, -14,   2, -11,  -2,  -5,   2,  14,   5,
    -35,  -8,  11,   2,   8,  15,  -3,   1,  -1, -18,  -9,  10, -15, -25, -31, -50,
    /* King */
    -65,  23,  16, -15, -56, -34,   2,  13,  29,  -1, -20,  -7,  -8,  -4, -38, -29,
     -9,  24,   2, -16, -20,   6,  22, -22, -17, -20, -12, -27, -30, -25, -14, -36,
    -49,  -1, -27, -39, -46, -44, -33, -51, -14, -14, -22, -46, -44, -30, -15, -27,
      1,   7,  -8, -64, -43, -16,   9,   8, -15,  36,  12, -54,   8, -28,  24,  14
};

/* Standard PeSTO Endgame Piece-Square Tables (a8=0 .. h1=63) */
static const int32_t EG_PST[384] = {
    /* Pawn */
      0,   0,   0,   0,   0,   0,   0,   0, 178, 173, 158, 134, 147, 132, 165, 187,
     94, 100,  85,  67,  56,  53,  82,  84,  32,  24,  13,   5,  -2,   4,  17,  17,
     13,   9,  -3,  -7,  -7,  -8,   3,  -1,   4,   7,  -6,   1,   0,  -5,  -1,  -8,
     13,   8,   8,  10,  13,   0,   2,  -7,   0,   0,   0,   0,   0,   0,   0,   0,
    /* Knight */
    -58, -38, -13, -28, -31, -27, -63, -99, -25,  -8, -25,  -2,  -9, -25, -24, -52,
    -24, -20,  10,   9,  -1,  -9, -19, -41, -17,   3,  22,  22,  22,  11,   8, -18,
    -18,  -6,  16,  25,  16,  17,   4, -18, -23,  -3,  -1,  15,  10,  -3, -20, -22,
    -42, -20, -10,  -5,  -2, -20, -23, -44, -29, -51, -23, -15, -22, -18, -50, -64,
    /* Bishop */
    -14, -21, -11,  -8,  -7,  -9, -17, -24,  -8,  -4,   7, -12,  -3, -13,  -4, -14,
      2,  -8,   0,  -1,  -2,   6,   0,   4,  -3,   9,  12,   9,  14,  10,   3,   2,
     -6,   3,  13,  19,   7,  10,  -3,  -9, -12,  -3,   8,  10,  13,   3,  -7, -15,
    -14, -18,  -7,  -1,   4,  -9, -15, -27, -23,  -9, -23,  -5,  -9, -16,  -5, -17,
    /* Rook */
     13,  10,  18,  15,  12,  12,   8,   5,  11,  13,  13,  11,  -3,   3,   8,   3,
      7,   7,   7,   5,   4,  -3,  -5,  -3,   4,   3,  13,   1,   2,   1,  -1,   2,
      3,   5,   8,   4,  -5,  -6,  -8, -11,  -4,   0,  -5,  -1,  -7, -12,  -8, -16,
     -6,  -6,   0,   2,  -9,  -9, -11,  -3,  -9,   2,   3,  -1,  -5, -13,   4, -20,
    /* Queen */
     -9,  22,  22,  27,  27,  19,  10,  20, -17,  20,  32,  41,  58,  25,  30,   0,
    -20,   6,   9,  49,  47,  35,  19,   9,   3,  22,  24,  45,  57,  40,  57,  36,
    -18,  28,  19,  47,  31,  34,  39,  23, -16, -27,  15,   6,   9,  17,  10,   5,
    -22, -23, -30, -16, -16, -23, -36, -32, -33, -28, -22, -43,  -5, -32, -20, -41,
    /* King */
    -74, -35, -18, -18, -11,  15,   4, -17, -12,  17,  14,  17,  17,  38,  23,  11,
     10,  17,  23,  15,  20,  45,  44,  13,  -8,  22,  24,  27,  26,  33,  26,   3,
    -18,  -4,  21,  24,  27,  23,   9, -11, -19,  -3,  11,  21,  23,  16,   7,  -9,
    -27, -11,   4,  13,  14,   4,  -5, -17, -53, -34, -21, -11, -28, -14, -24, -43
};

typedef struct {
    uint32_t lo[768];
    uint32_t hi[768];
} Tbl;

typedef struct {
    uint32_t bb_lo[12];
    uint32_t bb_hi[12];
    int32_t sq[64];
    int32_t stm;
} Pos;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} H64;

static inline uint32_t blo(int32_t sq) { return sq < 32 ? (1U << sq) : 0U; }
static inline uint32_t bhi(int32_t sq) { return sq >= 32 ? (1U << (sq - 32)) : 0U; }

static inline int32_t bscan(uint32_t lo, uint32_t hi, int32_t rev) {
    uint32_t x = 0U;
    int32_t base = -1;
    if (rev) {
        if (hi != 0U) { x = hi; base = 32; }
        else if (lo != 0U) { x = lo; base = 0; }
    } else {
        if (lo != 0U) { x = lo; base = 0; }
        else if (hi != 0U) { x = hi; base = 32; }
    }
    if (base < 0) return -1;
    int32_t r = 0;
    for (int32_t s = 16; s > 0; s >>= 1) {
        uint32_t hh = x >> s;
        int32_t tk = rev ? (hh != 0U) : ((x & ((1U << s) - 1U)) == 0U);
        if (tk) {
            x = hh;
            r += s;
        }
    }
    return base + r;
}

static void init_tbl(Tbl *t) {
    for (int32_t i = 0; i < 768; i++) {
        t->lo[i] = 0U;
        t->hi[i] = 0U;
    }
    for (int32_t s = 0; s < 64; s++) {
        int32_t rk = s >> 3;
        int32_t fl = s & 7;
        for (int32_t d = 0; d < 8; d++) {
            int32_t dr = DIR_R[d];
            int32_t df = DIR_F[d];
            int32_t nr = rk + dr;
            int32_t nf = fl + df;
            uint32_t rl = 0U, rh = 0U;
            while (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
                int32_t ns = nr * 8 + nf;
                rl |= blo(ns);
                rh |= bhi(ns);
                nr += dr;
                nf += df;
            }
            t->lo[d * 64 + s] = rl;
            t->hi[d * 64 + s] = rh;
        }
        /* Knight (slot 8) */
        for (int32_t i = 0; i < 8; i++) {
            int32_t nr = rk + DIR_R[8 + i];
            int32_t nf = fl + DIR_F[8 + i];
            if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
                int32_t ns = nr * 8 + nf;
                t->lo[512 + s] |= blo(ns);
                t->hi[512 + s] |= bhi(ns);
            }
        }
        /* King (slot 9) */
        for (int32_t i = 0; i < 8; i++) {
            int32_t nr = rk + DIR_R[i];
            int32_t nf = fl + DIR_F[i];
            if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
                int32_t ns = nr * 8 + nf;
                t->lo[576 + s] |= blo(ns);
                t->hi[576 + s] |= bhi(ns);
            }
        }
        /* White pawn attackers to s (slot 10) */
        for (int32_t i = 0; i < 2; i++) {
            int32_t nr = rk + DIR_R[16 + i];
            int32_t nf = fl + DIR_F[16 + i];
            if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
                int32_t ns = nr * 8 + nf;
                t->lo[640 + s] |= blo(ns);
                t->hi[640 + s] |= bhi(ns);
            }
        }
        /* Black pawn attackers to s (slot 11) */
        for (int32_t i = 0; i < 2; i++) {
            int32_t nr = rk + DIR_R[18 + i];
            int32_t nf = fl + DIR_F[18 + i];
            if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
                int32_t ns = nr * 8 + nf;
                t->lo[704 + s] |= blo(ns);
                t->hi[704 + s] |= bhi(ns);
            }
        }
    }
}

static inline void ray_atk(const Tbl *t, int32_t d, int32_t sq, uint32_t occ_lo, uint32_t occ_hi,
                           uint32_t *out_lo, uint32_t *out_hi) {
    uint32_t rl = t->lo[d * 64 + sq];
    uint32_t rh = t->hi[d * 64 + sq];
    int32_t b = bscan(rl & occ_lo, rh & occ_hi, d >= 4);
    if (b >= 0) {
        rl ^= t->lo[d * 64 + b];
        rh ^= t->hi[d * 64 + b];
    }
    *out_lo |= rl;
    *out_hi |= rh;
}

static inline void diag_atk(const Tbl *t, int32_t sq, uint32_t occ_lo, uint32_t occ_hi,
                            uint32_t *out_lo, uint32_t *out_hi) {
    uint32_t lo = 0U, hi = 0U;
    ray_atk(t, 1, sq, occ_lo, occ_hi, &lo, &hi);
    ray_atk(t, 3, sq, occ_lo, occ_hi, &lo, &hi);
    ray_atk(t, 5, sq, occ_lo, occ_hi, &lo, &hi);
    ray_atk(t, 7, sq, occ_lo, occ_hi, &lo, &hi);
    *out_lo = lo;
    *out_hi = hi;
}

static inline void orth_atk(const Tbl *t, int32_t sq, uint32_t occ_lo, uint32_t occ_hi,
                            uint32_t *out_lo, uint32_t *out_hi) {
    uint32_t lo = 0U, hi = 0U;
    ray_atk(t, 0, sq, occ_lo, occ_hi, &lo, &hi);
    ray_atk(t, 2, sq, occ_lo, occ_hi, &lo, &hi);
    ray_atk(t, 4, sq, occ_lo, occ_hi, &lo, &hi);
    ray_atk(t, 6, sq, occ_lo, occ_hi, &lo, &hi);
    *out_lo = lo;
    *out_hi = hi;
}

static inline void attackers_to(const Pos *p, const Tbl *t, int32_t sq,
                                uint32_t occ_lo, uint32_t occ_hi,
                                uint32_t *out_lo, uint32_t *out_hi) {
    uint32_t diag_lo = p->bb_lo[2] | p->bb_lo[4] | p->bb_lo[8] | p->bb_lo[10];
    uint32_t diag_hi = p->bb_hi[2] | p->bb_hi[4] | p->bb_hi[8] | p->bb_hi[10];
    uint32_t orth_lo = p->bb_lo[3] | p->bb_lo[4] | p->bb_lo[9] | p->bb_lo[10];
    uint32_t orth_hi = p->bb_hi[3] | p->bb_hi[4] | p->bb_hi[9] | p->bb_hi[10];
    uint32_t dlo = 0U, dhi = 0U, olo = 0U, ohi = 0U;
    diag_atk(t, sq, occ_lo, occ_hi, &dlo, &dhi);
    orth_atk(t, sq, occ_lo, occ_hi, &olo, &ohi);
    uint32_t lo = (t->lo[640 + sq] & p->bb_lo[0])
                | (t->lo[704 + sq] & p->bb_lo[6])
                | (t->lo[512 + sq] & (p->bb_lo[1] | p->bb_lo[7]))
                | (t->lo[576 + sq] & (p->bb_lo[5] | p->bb_lo[11]))
                | (dlo & diag_lo)
                | (olo & orth_lo);
    uint32_t hi = (t->hi[640 + sq] & p->bb_hi[0])
                | (t->hi[704 + sq] & p->bb_hi[6])
                | (t->hi[512 + sq] & (p->bb_hi[1] | p->bb_hi[7]))
                | (t->hi[576 + sq] & (p->bb_hi[5] | p->bb_hi[11]))
                | (dhi & diag_hi)
                | (ohi & orth_hi);
    *out_lo = lo;
    *out_hi = hi;
}

static int32_t see_eval(const Pos *p, const Tbl *t, int32_t from_sq, int32_t to_sq,
                        int32_t *out_depth) {
    int32_t att_code = p->sq[from_sq];
    int32_t vic_code = p->sq[to_sq];
    int32_t cur_pt = att_code >= 6 ? att_code - 6 : att_code;
    int32_t vic_pt = vic_code >= 6 ? vic_code - 6 : vic_code;

    uint32_t occ_lo = 0U, occ_hi = 0U;
    for (int32_t c = 0; c < 12; c++) {
        occ_lo |= p->bb_lo[c];
        occ_hi |= p->bb_hi[c];
    }
    uint32_t diag_lo = p->bb_lo[2] | p->bb_lo[4] | p->bb_lo[8] | p->bb_lo[10];
    uint32_t diag_hi = p->bb_hi[2] | p->bb_hi[4] | p->bb_hi[8] | p->bb_hi[10];
    uint32_t orth_lo = p->bb_lo[3] | p->bb_lo[4] | p->bb_lo[9] | p->bb_lo[10];
    uint32_t orth_hi = p->bb_hi[3] | p->bb_hi[4] | p->bb_hi[9] | p->bb_hi[10];

    int32_t gain[32];
    gain[0] = SEE_VAL[vic_pt];
    occ_lo ^= blo(from_sq);
    occ_hi ^= bhi(from_sq);

    uint32_t atk_lo = 0U, atk_hi = 0U;
    attackers_to(p, t, to_sq, occ_lo, occ_hi, &atk_lo, &atk_hi);
    atk_lo &= occ_lo;
    atk_hi &= occ_hi;

    int32_t side = 1 - p->stm;
    int32_t d = 0;

    while (d < 31) {
        int32_t lva_sq = -1;
        int32_t lva_pt = 6;
        int32_t base = side * 6;
        for (int32_t pt = 0; pt < 6; pt++) {
            uint32_t ml = atk_lo & p->bb_lo[base + pt];
            uint32_t mh = atk_hi & p->bb_hi[base + pt];
            if ((ml | mh) != 0U) {
                lva_sq = bscan(ml, mh, 0);
                lva_pt = pt;
                break;
            }
        }
        if (lva_sq < 0) break;
        d++;
        gain[d] = SEE_VAL[cur_pt] - gain[d - 1];
        cur_pt = lva_pt;
        occ_lo ^= blo(lva_sq);
        occ_hi ^= bhi(lva_sq);
        if (lva_pt == 0 || lva_pt == 2 || lva_pt == 4) {
            uint32_t dlo = 0U, dhi = 0U;
            diag_atk(t, to_sq, occ_lo, occ_hi, &dlo, &dhi);
            atk_lo |= (dlo & diag_lo);
            atk_hi |= (dhi & diag_hi);
        }
        if (lva_pt == 3 || lva_pt == 4) {
            uint32_t olo = 0U, ohi = 0U;
            orth_atk(t, to_sq, occ_lo, occ_hi, &olo, &ohi);
            atk_lo |= (olo & orth_lo);
            atk_hi |= (ohi & orth_hi);
        }
        atk_lo &= occ_lo;
        atk_hi &= occ_hi;
        side = 1 - side;
    }

    for (int32_t i = d - 1; i >= 0; i--) {
        int32_t neg_gi = -gain[i];
        int32_t mx = neg_gi > gain[i + 1] ? neg_gi : gain[i + 1];
        gain[i] = -mx;
    }
    *out_depth = d;
    return gain[0];
}

static inline int32_t div_trunc_24(int32_t x) {
    return x >= 0 ? (x / 24) : -((-x) / 24);
}

static void pesto_eval(const Pos *p, int32_t *out_score, int32_t *out_phase) {
    int32_t mg_w = 0, mg_b = 0, eg_w = 0, eg_b = 0;
    int32_t phase = 0, wb = 0, bb = 0;
    for (int32_t s = 0; s < 64; s++) {
        int32_t code = p->sq[s];
        if (code < 12) {
            if (code < 6) {
                int32_t idx = code * 64 + (s ^ 56);
                mg_w += MG_VAL[code] + MG_PST[idx];
                eg_w += EG_VAL[code] + EG_PST[idx];
                phase += PHASE_W[code];
                if (code == 2) wb++;
            } else {
                int32_t pt = code - 6;
                int32_t idx = pt * 64 + s;
                mg_b += MG_VAL[pt] + MG_PST[idx];
                eg_b += EG_VAL[pt] + EG_PST[idx];
                phase += PHASE_W[pt];
                if (pt == 2) bb++;
            }
        }
    }
    if (wb >= 2) { mg_w += 30; eg_w += 45; }
    if (bb >= 2) { mg_b += 30; eg_b += 45; }
    int32_t mg_score = (p->stm == 0 ? (mg_w - mg_b) : (mg_b - mg_w)) + 12;
    int32_t eg_score = (p->stm == 0 ? (eg_w - eg_b) : (eg_b - eg_w)) + 8;
    int32_t mg_p = phase > 24 ? 24 : phase;
    int32_t eg_p = 24 - mg_p;
    *out_score = div_trunc_24(mg_score * mg_p + eg_score * eg_p);
    *out_phase = mg_p;
}

static inline uint32_t lcg_next(uint32_t *st) {
    *st = (*st * 1664525U + 1013904223U);
    return *st;
}

static inline int32_t lcg_range(uint32_t *st, int32_t bound) {
    uint32_t r = lcg_next(st);
    return (int32_t)((r >> 8) % (uint32_t)bound);
}

static inline void place_piece(Pos *p, int32_t sq, int32_t code) {
    if (sq < 0 || sq >= 64 || p->sq[sq] != 12) return;
    p->sq[sq] = code;
    p->bb_lo[code] |= blo(sq);
    p->bb_hi[code] |= bhi(sq);
}

static void gen_position(Pos *p, uint32_t *rng, int32_t idx) {
    for (int32_t c = 0; c < 12; c++) { p->bb_lo[c] = 0U; p->bb_hi[c] = 0U; }
    for (int32_t s = 0; s < 64; s++) p->sq[s] = 12;
    p->stm = idx & 1;

    /* Place White and Black Kings non-adjacently */
    int32_t wk_r = lcg_range(rng, 2);
    int32_t wk_f = lcg_range(rng, 8);
    int32_t bk_r = 6 + lcg_range(rng, 2);
    int32_t bk_f = lcg_range(rng, 8);
    place_piece(p, wk_r * 8 + wk_f, 5);
    place_piece(p, bk_r * 8 + bk_f, 11);

    /* Contested tactical target square in central 4x6 region (ranks 2..5, files 1..6) */
    int32_t tr = 2 + lcg_range(rng, 4);
    int32_t tf = 1 + lcg_range(rng, 6);
    int32_t to_sq = tr * 8 + tf;
    int32_t opp = 1 - p->stm;
    int32_t vic_pt = lcg_range(rng, 5);
    place_piece(p, to_sq, opp * 6 + vic_pt);

    /* Place aligned slider batteries along 4 rays from to_sq for rich SEE + X-ray chains */
    for (int32_t k = 0; k < 4; k++) {
        int32_t d = (lcg_range(rng, 8) + k * 2) & 7;
        int32_t is_diag = d & 1;
        int32_t dr = DIR_R[d];
        int32_t df = DIR_F[d];
        for (int32_t step = 1; step <= 2; step++) {
            int32_t nr = tr + dr * step;
            int32_t nf = tf + df * step;
            if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
                int32_t ns = nr * 8 + nf;
                int32_t side = ((step + k) & 1) == 0 ? p->stm : opp;
                int32_t pt = is_diag ? (step == 1 ? 2 : 4) : (step == 1 ? 3 : 4);
                place_piece(p, ns, side * 6 + pt);
            }
        }
    }

    /* Place 2 tactical knights / pawns attacking to_sq */
    for (int32_t k = 0; k < 2; k++) {
        int32_t kd = lcg_range(rng, 8);
        int32_t nr = tr + DIR_R[8 + kd];
        int32_t nf = tf + DIR_F[8 + kd];
        if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
            place_piece(p, nr * 8 + nf, ((k & 1) == 0 ? p->stm : opp) * 6 + 1);
        }
    }
    for (int32_t k = 0; k < 2; k++) {
        int32_t side = k == 0 ? p->stm : opp;
        int32_t base = side == 0 ? 16 : 18;
        int32_t nr = tr + DIR_R[base + (lcg_range(rng, 2))];
        int32_t nf = tf + DIR_F[base + (lcg_range(rng, 2))];
        if (nr >= 1 && nr <= 6 && nf >= 0 && nf < 8) {
            place_piece(p, nr * 8 + nf, side * 6 + 0);
        }
    }

    /* Sprinkle background pieces spanning opening/middlegame/endgame phases */
    int32_t extra = 4 + (idx & 3) * 4;
    for (int32_t e = 0; e < extra; e++) {
        int32_t side = e & 1;
        int32_t pt = lcg_range(rng, 5);
        int32_t rk = pt == 0 ? (1 + lcg_range(rng, 6)) : lcg_range(rng, 8);
        int32_t fl = lcg_range(rng, 8);
        place_piece(p, rk * 8 + fl, side * 6 + pt);
    }
}

static inline H64 fnv_i64(H64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    uint64_t hi = h.hi;
    uint64_t lo = h.lo;
    for (int32_t k = 0; k < 8; k++) {
        uint64_t x = lo ^ ((uv >> (k * 8)) & 255ULL);
        uint64_t p = x * 435ULL;
        hi = (hi * 435ULL + (p >> 32) + ((x & 16777215ULL) << 8)) & 0xFFFFFFFFULL;
        lo = p & 0xFFFFFFFFULL;
    }
    H64 out = { (uint32_t)hi, (uint32_t)lo };
    return out;
}

int main(int argc, char **argv) {
    int32_t scale = 1;
    if (argc > 1) {
        int64_t parsed = strtol(argv[1], NULL, 10);
        if (parsed > 0 && parsed <= 1000000) scale = (int32_t)parsed;
    }
    int32_t n_pos = BASE_POS * scale;

    Tbl tbl;
    init_tbl(&tbl);

    uint32_t rng = INIT_SEED;
    H64 h = { 3421674724U, 2216829733U };

    int64_t captures = 0;
    int64_t see_pos = 0, see_zero = 0, see_neg = 0;
    int64_t see_sum = 0, see_min = 1000000, see_max = -1000000;
    int64_t max_depth = 0;
    int64_t pesto_sum = 0, pesto_min = 1000000, pesto_max = -1000000;
    int64_t phase_sum = 0;

    for (int32_t pi = 0; pi < n_pos; pi++) {
        Pos pos;
        gen_position(&pos, &rng, pi);

        int32_t ps = 0, ph = 0;
        pesto_eval(&pos, &ps, &ph);
        pesto_sum += ps;
        if (ps < pesto_min) pesto_min = ps;
        if (ps > pesto_max) pesto_max = ps;
        phase_sum += ph;
        h = fnv_i64(fnv_i64(h, ps), ph);

        uint32_t occ_lo = 0U, occ_hi = 0U;
        for (int32_t c = 0; c < 12; c++) {
            occ_lo |= pos.bb_lo[c];
            occ_hi |= pos.bb_hi[c];
        }
        int32_t opp_base = (1 - pos.stm) * 6;
        int32_t stm_base = pos.stm * 6;
        uint32_t opp_lo = pos.bb_lo[opp_base] | pos.bb_lo[opp_base + 1] | pos.bb_lo[opp_base + 2]
                        | pos.bb_lo[opp_base + 3] | pos.bb_lo[opp_base + 4];
        uint32_t opp_hi = pos.bb_hi[opp_base] | pos.bb_hi[opp_base + 1] | pos.bb_hi[opp_base + 2]
                        | pos.bb_hi[opp_base + 3] | pos.bb_hi[opp_base + 4];
        uint32_t stm_lo = pos.bb_lo[stm_base] | pos.bb_lo[stm_base + 1] | pos.bb_lo[stm_base + 2]
                        | pos.bb_lo[stm_base + 3] | pos.bb_lo[stm_base + 4] | pos.bb_lo[stm_base + 5];
        uint32_t stm_hi = pos.bb_hi[stm_base] | pos.bb_hi[stm_base + 1] | pos.bb_hi[stm_base + 2]
                        | pos.bb_hi[stm_base + 3] | pos.bb_hi[stm_base + 4] | pos.bb_hi[stm_base + 5];

        while ((opp_lo | opp_hi) != 0U) {
            int32_t tsq = bscan(opp_lo, opp_hi, 0);
            opp_lo ^= blo(tsq);
            opp_hi ^= bhi(tsq);

            uint32_t alo = 0U, ahi = 0U;
            attackers_to(&pos, &tbl, tsq, occ_lo, occ_hi, &alo, &ahi);
            alo &= stm_lo;
            ahi &= stm_hi;

            while ((alo | ahi) != 0U) {
                int32_t fsq = bscan(alo, ahi, 0);
                alo ^= blo(fsq);
                ahi ^= bhi(fsq);

                int32_t depth = 0;
                int32_t sc = see_eval(&pos, &tbl, fsq, tsq, &depth);
                captures++;
                if (sc > 0) see_pos++;
                else if (sc == 0) see_zero++;
                else see_neg++;
                see_sum += sc;
                if (sc < see_min) see_min = sc;
                if (sc > see_max) see_max = sc;
                if (depth > max_depth) max_depth = depth;
                h = fnv_i64(h, (int64_t)sc * 64LL + (int64_t)depth);
            }
        }
    }

    h = fnv_i64(fnv_i64(h, captures), pesto_sum + see_sum);
    printf("chess_see_pesto_eval scale=%d positions=%d captures=%lld\n",
           scale, n_pos, (long long)captures);
    printf("see pos=%lld zero=%lld neg=%lld sum=%lld min=%lld max=%lld max_depth=%lld\n",
           (long long)see_pos, (long long)see_zero, (long long)see_neg,
           (long long)see_sum, (long long)see_min, (long long)see_max, (long long)max_depth);
    printf("pesto sum=%lld min=%lld max=%lld phase_sum=%lld fnv64=%08x%08x\n",
           (long long)pesto_sum, (long long)pesto_min, (long long)pesto_max,
           (long long)phase_sum, h.hi, h.lo);
    return 0;
}
