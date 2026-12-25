/*
 * Magic-Bitboard Sliding Piece Attack Generation + Zobrist Transposition Table Perft (C99).
 * Bit-identical reference implementation for benchmarks/c_vs_zed/chess_magic_bitboard_perft.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define TT_SIZE 65536
#define TT_MASK 65535
#define ATK_TOTAL 107648

static const uint32_t RMAGIC_LO[64] = {
    684933120u, 1048644u, 4196368u, 2101249u, 268566532u, 67109120u, 570425600u, 303232u,
    541065360u, 4202498u, 2097280u, 16785416u, 524416u, 8389120u, 33555457u, 1174448384u,
    8404992u, 536887315u, 276832256u, 151003152u, 134218754u, 67109376u, 2416460034u, 343958788u,
    2147577984u, 2151678080u, 2149581952u, 1083712u, 524304u, 2149843072u, 8523841u, 17409u,
    2172649572u, 2155880451u, 16781376u, 2155876356u, 2155874304u, 8389120u, 67109128u, 33561732u,
    8552480u, 268451840u, 4259857u, 9109536u, 1114116u, 142737424u, 67174656u, 1090650116u,
    2376448u, 71303936u, 2148535424u, 537460992u, 134283520u, 33570880u, 16909312u, 1275660800u,
    136347649u, 272629891u, 1109394449u, 268436489u, 542114818u, 2416183298u, 2181115916u, 1083441410u
};

static const uint32_t RMAGIC_HI[64] = {
    25165952u, 541065248u, 33562754u, 1895827461u, 167780360u, 2164262914u, 897581184u, 8390213u,
    12615680u, 2415935504u, 23101456u, 196624u, 32772u, 32772u, 557908224u, 302317572u,
    8320u, 32896u, 1110442112u, 1074790656u, 268468352u, 805339264u, 1084228608u, 69206528u,
    2147500037u, 1077944320u, 335548420u, 336386u, 2293765u, 402784386u, 9439236u, 536879234u,
    1079001089u, 2222997504u, 2147491841u, 3672064u, 1115685888u, 536903684u, 159617090u, 8257u,
    1619001408u, 8405024u, 1619009537u, 593921u, 2156545u, 269615236u, 2181628416u, 33554592u,
    136380544u, 1073750145u, 402661376u, 268439552u, 34079760u, 8651008u, 134219792u, 339740800u,
    754978881u, 739254528u, 75563016u, 67174432u, 2147615048u, 655361u, 536905728u, 2080u
};

static const uint32_t BMAGIC_LO[64] = {
    168558608u, 2181070848u, 2097152u, 2415988736u, 536870944u, 571261968u, 268829184u, 1209548800u,
    805377288u, 8656192u, 71319600u, 50628705u, 1075871749u, 1359225024u, 17383428u, 285286656u,
    2181597184u, 2214626321u, 134349440u, 37906464u, 10486273u, 268705792u, 67371778u, 71828481u,
    67385378u, 537395713u, 134746384u, 2228288u, 603987968u, 80217088u, 33686016u, 9175172u,
    1057284u, 1109393664u, 132096u, 2148008064u, 1450112u, 1090650370u, 328720u, 1142456400u,
    1082794528u, 268567050u, 134239232u, 603998208u, 2166367744u, 205783168u, 604506640u, 2181234944u,
    537133057u, 824182784u, 34078720u, 67698945u, 84148224u, 44173312u, 134291649u, 71337984u,
    269493248u, 134349329u, 2554857472u, 1346441344u, 1150305280u, 271583522u, 33691712u, 134250624u
};

static const uint32_t BMAGIC_HI[64] = {
    136321538u, 1314844u, 336726050u, 67372032u, 282688u, 3288989956u, 262658u, 136396864u,
    268567569u, 33556744u, 4164u, 402661513u, 543687760u, 268534274u, 2214723716u, 536871042u,
    269566216u, 1050628u, 268567553u, 3225682056u, 33588244u, 138420426u, 32772u, 2420129795u,
    2117632u, 201458304u, 304104448u, 67373056u, 17041440u, 134283780u, 33834u, 1207998720u,
    4736192u, 268567056u, 553665584u, 50332160u, 3359638018u, 537919552u, 539034916u, 4719104u,
    270569992u, 8423428u, 335677480u, 65569u, 49152u, 2418016400u, 12717061u, 4260368u,
    16908802u, 329993u, 4325412u, 3230697479u, 1703940u, 574891024u, 524808u, 35934212u,
    1052939u, 537428098u, 67240004u, 1076953120u, 67117312u, 34112016u, 33570832u, 2281963848u
};

typedef struct {
    uint64_t rmask[64], bmask[64];
    uint64_t rmagic[64], bmagic[64];
    int rshift[64], bshift[64];
    int roff[64], boff[64];
    uint64_t atk[ATK_TOTAL];
    uint64_t kn[64], kg[64], pw[64], pb[64];
    uint64_t z[1050];
    int magic_ok;
} Tables;

typedef struct {
    int sq[64];
    uint64_t bb[12];
    uint64_t occ[2];
    int side;
    int castle;
    int ep;
    uint64_t key;
    int64_t tt_probes;
    int64_t tt_hits;
} Board;

typedef struct {
    uint64_t key;
    int64_t depth;
    int64_t nodes;
    uint32_t dlo;
    uint32_t dhi;
} TTEntry;

typedef struct {
    int64_t nodes;
    uint32_t dlo;
    uint32_t dhi;
} PerftRes;

static uint32_t xorshift32(uint32_t s) {
    s ^= (s << 13);
    s ^= (s >> 17);
    s ^= (s << 5);
    return s;
}

static uint64_t rook_mask_sq(int sq) {
    int r = sq >> 3, f = sq & 7;
    uint64_t m = 0;
    for (int rr = r + 1; rr < 7; ++rr) m |= 1ULL << (rr * 8 + f);
    for (int rr = r - 1; rr > 0; --rr) m |= 1ULL << (rr * 8 + f);
    for (int ff = f + 1; ff < 7; ++ff) m |= 1ULL << (r * 8 + ff);
    for (int ff = f - 1; ff > 0; --ff) m |= 1ULL << (r * 8 + ff);
    return m;
}

static uint64_t bishop_mask_sq(int sq) {
    int r = sq >> 3, f = sq & 7;
    uint64_t m = 0;
    const int dr[4] = {1, 1, -1, -1}, df[4] = {1, -1, 1, -1};
    for (int d = 0; d < 4; ++d) {
        int rr = r + dr[d], ff = f + df[d];
        while (rr >= 1 && rr <= 6 && ff >= 1 && ff <= 6) {
            m |= 1ULL << (rr * 8 + ff);
            rr += dr[d]; ff += df[d];
        }
    }
    return m;
}

static uint64_t rook_ray(int sq, uint64_t occ) {
    int r = sq >> 3, f = sq & 7;
    uint64_t a = 0;
    const int dr[4] = {1, -1, 0, 0}, df[4] = {0, 0, 1, -1};
    for (int d = 0; d < 4; ++d) {
        int rr = r + dr[d], ff = f + df[d];
        while (rr >= 0 && rr < 8 && ff >= 0 && ff < 8) {
            uint64_t b = 1ULL << (rr * 8 + ff);
            a |= b;
            if (occ & b) break;
            rr += dr[d]; ff += df[d];
        }
    }
    return a;
}

static uint64_t bishop_ray(int sq, uint64_t occ) {
    int r = sq >> 3, f = sq & 7;
    uint64_t a = 0;
    const int dr[4] = {1, 1, -1, -1}, df[4] = {1, -1, 1, -1};
    for (int d = 0; d < 4; ++d) {
        int rr = r + dr[d], ff = f + df[d];
        while (rr >= 0 && rr < 8 && ff >= 0 && ff < 8) {
            uint64_t b = 1ULL << (rr * 8 + ff);
            a |= b;
            if (occ & b) break;
            rr += dr[d]; ff += df[d];
        }
    }
    return a;
}

static int popcount64(uint64_t x) {
    int c = 0;
    while (x) { x &= x - 1; ++c; }
    return c;
}

static inline int lsb_sq(uint64_t x) {
    return __builtin_ctzll(x);
}

static void init_tables(Tables *t) {
    uint8_t *used = (uint8_t *)calloc(ATK_TOTAL, 1);
    t->magic_ok = 1;
    int off = 0;
    for (int sq = 0; sq < 64; ++sq) {
        uint64_t m = rook_mask_sq(sq);
        int bits = popcount64(m);
        uint64_t mg = ((uint64_t)RMAGIC_HI[sq] << 32) | (uint64_t)RMAGIC_LO[sq];
        t->rmask[sq] = m;
        t->rmagic[sq] = mg;
        t->rshift[sq] = 64 - bits;
        t->roff[sq] = off;
        uint64_t sub = 0;
        for (;;) {
            uint64_t a = rook_ray(sq, sub);
            int idx = off + (int)((sub * mg) >> (64 - bits));
            if (used[idx] && t->atk[idx] != a) t->magic_ok = 0;
            t->atk[idx] = a;
            used[idx] = 1;
            sub = (sub - m) & m;
            if (sub == 0) break;
        }
        off += (1 << bits);
    }
    for (int sq = 0; sq < 64; ++sq) {
        uint64_t m = bishop_mask_sq(sq);
        int bits = popcount64(m);
        uint64_t mg = ((uint64_t)BMAGIC_HI[sq] << 32) | (uint64_t)BMAGIC_LO[sq];
        t->bmask[sq] = m;
        t->bmagic[sq] = mg;
        t->bshift[sq] = 64 - bits;
        t->boff[sq] = off;
        uint64_t sub = 0;
        for (;;) {
            uint64_t a = bishop_ray(sq, sub);
            int idx = off + (int)((sub * mg) >> (64 - bits));
            if (used[idx] && t->atk[idx] != a) t->magic_ok = 0;
            t->atk[idx] = a;
            used[idx] = 1;
            sub = (sub - m) & m;
            if (sub == 0) break;
        }
        off += (1 << bits);
    }
    free(used);

    const int ndr[8] = {-2, -2, -1, -1, 1, 1, 2, 2};
    const int ndf[8] = {-1, 1, -2, 2, -2, 2, -1, 1};
    const int kdr[8] = {-1, -1, -1, 0, 0, 1, 1, 1};
    const int kdf[8] = {-1, 0, 1, -1, 1, -1, 0, 1};
    for (int sq = 0; sq < 64; ++sq) {
        int r = sq >> 3, f = sq & 7;
        uint64_t kn = 0, kg = 0, pw = 0, pb = 0;
        for (int d = 0; d < 8; ++d) {
            int rr = r + ndr[d], ff = f + ndf[d];
            if (rr >= 0 && rr < 8 && ff >= 0 && ff < 8) kn |= 1ULL << (rr * 8 + ff);
            rr = r + kdr[d]; ff = f + kdf[d];
            if (rr >= 0 && rr < 8 && ff >= 0 && ff < 8) kg |= 1ULL << (rr * 8 + ff);
        }
        if (r < 7 && f > 0) pw |= 1ULL << ((r + 1) * 8 + (f - 1));
        if (r < 7 && f < 7) pw |= 1ULL << ((r + 1) * 8 + (f + 1));
        if (r > 0 && f > 0) pb |= 1ULL << ((r - 1) * 8 + (f - 1));
        if (r > 0 && f < 7) pb |= 1ULL << ((r - 1) * 8 + (f + 1));
        t->kn[sq] = kn; t->kg[sq] = kg; t->pw[sq] = pw; t->pb[sq] = pb;
    }

    uint32_t s = 2654435769u;
    for (int i = 0; i < 1050; ++i) {
        uint32_t s1 = xorshift32(s);
        uint32_t s2 = xorshift32(s1);
        t->z[i] = ((uint64_t)s1 << 32) | (uint64_t)s2;
        s = s2;
    }
}

static inline uint64_t rook_attacks(const Tables *t, int sq, uint64_t occ) {
    uint64_t o = occ & t->rmask[sq];
    return t->atk[t->roff[sq] + (int)((o * t->rmagic[sq]) >> t->rshift[sq])];
}

static inline uint64_t bishop_attacks(const Tables *t, int sq, uint64_t occ) {
    uint64_t o = occ & t->bmask[sq];
    return t->atk[t->boff[sq] + (int)((o * t->bmagic[sq]) >> t->bshift[sq])];
}

static inline int castle_mask(int sq) {
    if (sq == 0) return 13;
    if (sq == 4) return 12;
    if (sq == 7) return 14;
    if (sq == 56) return 7;
    if (sq == 60) return 3;
    if (sq == 63) return 11;
    return 15;
}

static inline int piece_idx(int p) {
    return ((p >> 3) * 6) + ((p & 7) - 1);
}

static int is_attacked(const Board *b, const Tables *t, int sq, int by_side) {
    int base = by_side * 6;
    uint64_t occ = b->occ[0] | b->occ[1];
    uint64_t pa = (by_side == 0) ? t->pb[sq] : t->pw[sq];
    if (pa & b->bb[base + 0]) return 1;
    if (t->kn[sq] & b->bb[base + 1]) return 1;
    if (t->kg[sq] & b->bb[base + 5]) return 1;
    if (bishop_attacks(t, sq, occ) & (b->bb[base + 2] | b->bb[base + 4])) return 1;
    if (rook_attacks(t, sq, occ) & (b->bb[base + 3] | b->bb[base + 4])) return 1;
    return 0;
}

static inline uint32_t enc_mv(int fr, int to, int pr, int fl) {
    return (uint32_t)(fr | (to << 6) | (pr << 12) | (fl << 15));
}

static int char_to_piece(char ch) {
    switch (ch) {
        case 'P': return 1; case 'N': return 2; case 'B': return 3;
        case 'R': return 4; case 'Q': return 5; case 'K': return 6;
        case 'p': return 9; case 'n': return 10; case 'b': return 11;
        case 'r': return 12; case 'q': return 13; case 'k': return 14;
        default: return 0;
    }
}

static void load_fen(Board *b, const Tables *t, const char *fen) {
    memset(b, 0, sizeof(*b));
    b->ep = -1;
    int rk = 7, fl = 0, ph = 0;
    for (int i = 0; fen[i] != '\0'; ++i) {
        char c = fen[i];
        if (c == ' ') { ++ph; continue; }
        if (ph == 0) {
            if (c == '/') { --rk; fl = 0; }
            else if (c >= '1' && c <= '8') { fl += (c - '0'); }
            else {
                int p = char_to_piece(c);
                int sq = rk * 8 + fl;
                b->sq[sq] = p;
                uint64_t bit = 1ULL << sq;
                b->bb[piece_idx(p)] |= bit;
                b->occ[p >> 3] |= bit;
                ++fl;
            }
        } else if (ph == 1) {
            b->side = (c == 'b') ? 1 : 0;
        } else if (ph == 2) {
            if (c == 'K') b->castle |= 1;
            else if (c == 'Q') b->castle |= 2;
            else if (c == 'k') b->castle |= 4;
            else if (c == 'q') b->castle |= 8;
        } else if (ph == 3 && c != '-') {
            if (c >= 'a' && c <= 'h') b->ep = c - 'a';
            else if (c >= '1' && c <= '8') b->ep = (c - '1') * 8 + b->ep;
        }
    }
    uint64_t h = 0;
    for (int sq = 0; sq < 64; ++sq) {
        if (b->sq[sq]) h ^= t->z[b->sq[sq] * 64 + sq];
    }
    h ^= t->z[1024 + b->castle];
    h ^= t->z[1040 + (b->ep >= 0 ? (b->ep & 7) : 8)];
    if (b->side == 1) h ^= t->z[1049];
    b->key = h;
}

static int gen_moves(const Board *b, const Tables *t, uint32_t *mvs) {
    int n = 0;
    int us = b->side, them = us ^ 1;
    int base = us * 6;
    uint64_t own = b->occ[us], opp = b->occ[them], all = own | opp;

    /* 1. Pawns */
    uint64_t pawns = b->bb[base + 0];
    while (pawns) {
        int fr = lsb_sq(pawns);
        pawns &= pawns - 1;
        int r = fr >> 3;
        int step = (us == 0) ? 8 : -8;
        int to = fr + step;
        if (!(all & (1ULL << to))) {
            int promo_r = (us == 0) ? 6 : 1;
            int start_r = (us == 0) ? 1 : 6;
            if (r == promo_r) {
                mvs[n++] = enc_mv(fr, to, 5, 0);
                mvs[n++] = enc_mv(fr, to, 4, 0);
                mvs[n++] = enc_mv(fr, to, 3, 0);
                mvs[n++] = enc_mv(fr, to, 2, 0);
            } else {
                mvs[n++] = enc_mv(fr, to, 0, 0);
                if (r == start_r && !(all & (1ULL << (to + step)))) {
                    mvs[n++] = enc_mv(fr, to + step, 0, 1);
                }
            }
        }
        uint64_t caps = ((us == 0) ? t->pw[fr] : t->pb[fr]) & opp;
        while (caps) {
            int cto = lsb_sq(caps);
            caps &= caps - 1;
            int promo_r = (us == 0) ? 6 : 1;
            if (r == promo_r) {
                mvs[n++] = enc_mv(fr, cto, 5, 0);
                mvs[n++] = enc_mv(fr, cto, 4, 0);
                mvs[n++] = enc_mv(fr, cto, 3, 0);
                mvs[n++] = enc_mv(fr, cto, 2, 0);
            } else {
                mvs[n++] = enc_mv(fr, cto, 0, 0);
            }
        }
        if (b->ep >= 0) {
            uint64_t epa = ((us == 0) ? t->pw[fr] : t->pb[fr]) & (1ULL << b->ep);
            if (epa) mvs[n++] = enc_mv(fr, b->ep, 0, 2);
        }
    }

    /* 2. Knights */
    uint64_t kn = b->bb[base + 1];
    while (kn) {
        int fr = lsb_sq(kn); kn &= kn - 1;
        uint64_t atk = t->kn[fr] & ~own;
        while (atk) { int to = lsb_sq(atk); atk &= atk - 1; mvs[n++] = enc_mv(fr, to, 0, 0); }
    }
    /* 3. Bishops */
    uint64_t bi = b->bb[base + 2];
    while (bi) {
        int fr = lsb_sq(bi); bi &= bi - 1;
        uint64_t atk = bishop_attacks(t, fr, all) & ~own;
        while (atk) { int to = lsb_sq(atk); atk &= atk - 1; mvs[n++] = enc_mv(fr, to, 0, 0); }
    }
    /* 4. Rooks */
    uint64_t rk = b->bb[base + 3];
    while (rk) {
        int fr = lsb_sq(rk); rk &= rk - 1;
        uint64_t atk = rook_attacks(t, fr, all) & ~own;
        while (atk) { int to = lsb_sq(atk); atk &= atk - 1; mvs[n++] = enc_mv(fr, to, 0, 0); }
    }
    /* 5. Queens */
    uint64_t qn = b->bb[base + 4];
    while (qn) {
        int fr = lsb_sq(qn); qn &= qn - 1;
        uint64_t atk = (rook_attacks(t, fr, all) | bishop_attacks(t, fr, all)) & ~own;
        while (atk) { int to = lsb_sq(atk); atk &= atk - 1; mvs[n++] = enc_mv(fr, to, 0, 0); }
    }
    /* 6. King + Castling */
    uint64_t kg = b->bb[base + 5];
    if (kg) {
        int fr = lsb_sq(kg);
        uint64_t atk = t->kg[fr] & ~own;
        while (atk) { int to = lsb_sq(atk); atk &= atk - 1; mvs[n++] = enc_mv(fr, to, 0, 0); }
        if (us == 0 && fr == 4) {
            if ((b->castle & 1) && !(all & ((1ULL << 5) | (1ULL << 6)))
                && !is_attacked(b, t, 4, 1) && !is_attacked(b, t, 5, 1) && !is_attacked(b, t, 6, 1))
                mvs[n++] = enc_mv(4, 6, 0, 3);
            if ((b->castle & 2) && !(all & ((1ULL << 1) | (1ULL << 2) | (1ULL << 3)))
                && !is_attacked(b, t, 4, 1) && !is_attacked(b, t, 3, 1) && !is_attacked(b, t, 2, 1))
                mvs[n++] = enc_mv(4, 2, 0, 4);
        } else if (us == 1 && fr == 60) {
            if ((b->castle & 4) && !(all & ((1ULL << 61) | (1ULL << 62)))
                && !is_attacked(b, t, 60, 0) && !is_attacked(b, t, 61, 0) && !is_attacked(b, t, 62, 0))
                mvs[n++] = enc_mv(60, 62, 0, 3);
            if ((b->castle & 8) && !(all & ((1ULL << 57) | (1ULL << 58) | (1ULL << 59)))
                && !is_attacked(b, t, 60, 0) && !is_attacked(b, t, 59, 0) && !is_attacked(b, t, 58, 0))
                mvs[n++] = enc_mv(60, 58, 0, 4);
        }
    }
    return n;
}

static inline void toggle_sq(Board *b, const Tables *t, int p, int sq) {
    uint64_t bit = 1ULL << sq;
    b->bb[piece_idx(p)] ^= bit;
    b->occ[p >> 3] ^= bit;
    b->key ^= t->z[p * 64 + sq];
}

static int make_move(Board *b, const Tables *t, uint32_t mv, int *out_cap) {
    int fr = (int)(mv & 63u), to = (int)((mv >> 6) & 63u);
    int pr = (int)((mv >> 12) & 7u), fl = (int)((mv >> 15) & 7u);
    int us = b->side;
    int p = b->sq[fr];
    int cap = b->sq[to];
    *out_cap = cap;

    b->key ^= t->z[1024 + b->castle];
    b->key ^= t->z[1040 + (b->ep >= 0 ? (b->ep & 7) : 8)];

    toggle_sq(b, t, p, fr);
    b->sq[fr] = 0;
    if (cap != 0) toggle_sq(b, t, cap, to);

    if (fl == 2) {
        int epsq = (us == 0) ? (to - 8) : (to + 8);
        int ep_p = b->sq[epsq];
        toggle_sq(b, t, ep_p, epsq);
        b->sq[epsq] = 0;
    } else if (fl == 3) {
        int rfr = (us == 0) ? 7 : 63, rto = (us == 0) ? 5 : 61;
        int rp = b->sq[rfr];
        toggle_sq(b, t, rp, rfr);
        toggle_sq(b, t, rp, rto);
        b->sq[rfr] = 0; b->sq[rto] = rp;
    } else if (fl == 4) {
        int rfr = (us == 0) ? 0 : 56, rto = (us == 0) ? 3 : 59;
        int rp = b->sq[rfr];
        toggle_sq(b, t, rp, rfr);
        toggle_sq(b, t, rp, rto);
        b->sq[rfr] = 0; b->sq[rto] = rp;
    }

    int np = (pr != 0) ? ((us << 3) | pr) : p;
    toggle_sq(b, t, np, to);
    b->sq[to] = np;

    b->castle &= castle_mask(fr) & castle_mask(to);
    b->ep = (fl == 1) ? ((us == 0) ? (fr + 8) : (fr - 8)) : -1;
    b->side = us ^ 1;

    b->key ^= t->z[1024 + b->castle];
    b->key ^= t->z[1040 + (b->ep >= 0 ? (b->ep & 7) : 8)];
    b->key ^= t->z[1049];

    int ksq = lsb_sq(b->bb[us * 6 + 5]);
    return !is_attacked(b, t, ksq, us ^ 1);
}

static void unmake_move(Board *b, uint32_t mv, int cap, int old_castle, int old_ep, uint64_t old_key) {
    int fr = (int)(mv & 63u), to = (int)((mv >> 6) & 63u);
    int pr = (int)((mv >> 12) & 7u), fl = (int)((mv >> 15) & 7u);
    int us = b->side ^ 1;
    int np = b->sq[to];
    int p = (pr != 0) ? ((us << 3) | 1) : np;

    uint64_t bto = 1ULL << to, bfr = 1ULL << fr;
    b->bb[piece_idx(np)] ^= bto; b->occ[us] ^= bto;
    b->bb[piece_idx(p)] ^= bfr; b->occ[us] ^= bfr;
    b->sq[fr] = p; b->sq[to] = cap;
    if (cap != 0) {
        b->bb[piece_idx(cap)] ^= bto;
        b->occ[cap >> 3] ^= bto;
    }
    if (fl == 2) {
        int epsq = (us == 0) ? (to - 8) : (to + 8);
        int ep_p = ((us ^ 1) << 3) | 1;
        uint64_t bep = 1ULL << epsq;
        b->bb[piece_idx(ep_p)] ^= bep;
        b->occ[us ^ 1] ^= bep;
        b->sq[epsq] = ep_p;
    } else if (fl == 3) {
        int rfr = (us == 0) ? 7 : 63, rto = (us == 0) ? 5 : 61;
        int rp = b->sq[rto];
        uint64_t br = (1ULL << rfr) | (1ULL << rto);
        b->bb[piece_idx(rp)] ^= br; b->occ[us] ^= br;
        b->sq[rfr] = rp; b->sq[rto] = 0;
    } else if (fl == 4) {
        int rfr = (us == 0) ? 0 : 56, rto = (us == 0) ? 3 : 59;
        int rp = b->sq[rto];
        uint64_t br = (1ULL << rfr) | (1ULL << rto);
        b->bb[piece_idx(rp)] ^= br; b->occ[us] ^= br;
        b->sq[rfr] = rp; b->sq[rto] = 0;
    }
    b->side = us;
    b->castle = old_castle;
    b->ep = old_ep;
    b->key = old_key;
}

static PerftRes perft(Board *b, const Tables *t, TTEntry *tt, uint32_t *mv_stk, int depth, int ply) {
    if (depth == 0) {
        PerftRes r = { 1, (uint32_t)(b->key & 0xFFFFFFFFu), (uint32_t)(b->key >> 32) };
        return r;
    }
    int idx = (int)(b->key & TT_MASK);
    b->tt_probes++;
    if (tt[idx].depth == depth && tt[idx].key == b->key) {
        b->tt_hits++;
        PerftRes r = { tt[idx].nodes, tt[idx].dlo, tt[idx].dhi };
        return r;
    }
    uint32_t *mvs = mv_stk + ply * 256;
    int cnt = gen_moves(b, t, mvs);
    int64_t acc_n = 0;
    uint32_t acc_lo = 0, acc_hi = 0;
    int old_castle = b->castle, old_ep = b->ep;
    uint64_t old_key = b->key;
    for (int i = 0; i < cnt; ++i) {
        uint32_t mv = mvs[i];
        int cap = 0;
        if (make_move(b, t, mv, &cap)) {
            PerftRes cr = perft(b, t, tt, mv_stk, depth - 1, ply + 1);
            acc_n += cr.nodes;
            acc_lo ^= (uint32_t)(cr.dlo + mv * 2654435761u);
            acc_hi ^= (uint32_t)(cr.dhi + mv * 2246822519u);
        }
        unmake_move(b, mv, cap, old_castle, old_ep, old_key);
    }
    tt[idx].key = b->key;
    tt[idx].depth = depth;
    tt[idx].nodes = acc_n;
    tt[idx].dlo = acc_lo;
    tt[idx].dhi = acc_hi;
    PerftRes r = { acc_n, acc_lo, acc_hi };
    return r;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) return def_val;
    int acc = 0;
    for (int i = 0; s[i]; ++i) {
        if (s[i] < '0' || s[i] > '9') return def_val;
        acc = acc * 10 + (s[i] - '0');
    }
    return acc > 0 ? acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    Tables *t = (Tables *)calloc(1, sizeof(Tables));
    TTEntry *tt = (TTEntry *)calloc(TT_SIZE, sizeof(TTEntry));
    uint32_t *mv_stk = (uint32_t *)calloc(16 * 256, sizeof(uint32_t));
    init_tables(t);

    static const char *FENS[6] = {
        "rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR w KQkq - 0 1",
        "r3k2r/p1ppqpb1/bn2pnp1/3PN3/1p2P3/2N2Q1p/PPPBBPPP/R3K2R w KQkq - 0 1",
        "8/2p5/3p4/KP5r/1R3p1k/8/4P1P1/8 w - - 0 1",
        "r3k2r/Pppp1ppp/1b3nbN/nP6/BBP1P3/q4N2/Pp1P2PP/R2Q1RK1 w kq - 0 1",
        "rnbq1k1r/pp1Pbppp/2p5/8/2B5/8/PPP1NnPP/RNBQK2R w KQ - 1 8",
        "r4rk1/1pp1qppp/p1np1n2/2b1p1B1/2B1P1b1/P1NP1N2/1PP1QPPP/R4RK1 w - - 0 10"
    };
    static const int DEPTHS[6] = { 4, 3, 4, 3, 3, 3 };
    static const int64_t EXPECT[6] = { 197281, 97862, 43238, 9467, 62379, 89890 };

    int64_t total_nodes = 0, total_probes = 0, total_hits = 0;
    uint32_t dig_lo = 2216829733u, dig_hi = 3421674724u;
    int all_ok = t->magic_ok;

    Board b;
    for (int it = 0; it < scale; ++it) {
        memset(tt, 0, TT_SIZE * sizeof(TTEntry));
        for (int p = 0; p < 6; ++p) {
            load_fen(&b, t, FENS[p]);
            PerftRes r = perft(&b, t, tt, mv_stk, DEPTHS[p], 0);
            if (r.nodes != EXPECT[p]) all_ok = 0;
            total_nodes += r.nodes;
            total_probes += b.tt_probes;
            total_hits += b.tt_hits;
            dig_lo ^= (uint32_t)(r.dlo + (uint32_t)(it * 6 + p + 1) * 2654435761u);
            dig_hi ^= (uint32_t)(r.dhi + (uint32_t)(it * 6 + p + 1) * 2246822519u);
        }
    }

    printf("bench=chess_magic_bitboard_perft scale=%d magic_ok=%d nodes=%lld tt_probes=%lld tt_hits=%lld check=%s\n",
           scale, t->magic_ok, (long long)total_nodes, (long long)total_probes, (long long)total_hits,
           all_ok ? "PASS" : "FAIL");
    printf("zobrist_digest=%08x%08x\n", dig_hi, dig_lo);

    free(mv_stk);
    free(tt);
    free(t);
    return all_ok ? 0 : 1;
}
