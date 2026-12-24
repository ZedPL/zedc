/*
 * 8x8 Othello / Reversi Bitboard Alpha-Beta Search Benchmark (C99 Reference)
 * 64-bit directional shift flood-fill move/flip generator + iterative-deepening
 * negamax alpha-beta with Zobrist transposition table & mobility/corner eval.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define TT_SIZE 16384
#define TT_MASK (TT_SIZE - 1)
#define MAX_DEPTH 6
#define INF_SCORE 1000000

static const uint64_t NOT_A   = 0xFEFEFEFEFEFEFEFEULL;
static const uint64_t NOT_H   = 0x7F7F7F7F7F7F7F7FULL;
static const uint64_t CORNERS = 0x8100000000000081ULL;
static const uint64_t EDGES   = 0x3C0081818181003CULL;
static const uint64_t CX_MASK = 0x42C300000000C342ULL;

static const uint64_t INIT_BLACK = 0x0000000810000000ULL;
static const uint64_t INIT_WHITE = 0x0000001008000000ULL;

static uint64_t g_zob[129];
static int64_t  g_tt_key[TT_SIZE];
static int64_t  g_tt_sc[TT_SIZE];
static int64_t  g_tt_pk[TT_SIZE];

static uint32_t xs32(uint32_t s) {
    s ^= s << 13;
    s ^= s >> 17;
    s ^= s << 5;
    return s;
}

static void zobrist_init(void) {
    uint32_t s = 2654435769u;
    for (int i = 0; i < 129; i++) {
        uint32_t s1 = xs32(s);
        uint32_t s2 = xs32(s1);
        g_zob[i] = (((uint64_t)(s1 & 0x3FFFFFFFu)) << 32) | (uint64_t)s2;
        s = s2;
    }
}

static inline int popcnt64(uint64_t x) {
    return __builtin_popcountll(x);
}

static inline int ctz64(uint64_t x) {
    return __builtin_ctzll(x);
}

static inline uint64_t shift_dir(uint64_t b, int d) {
    switch (d) {
        case 0: return (b & NOT_H) << 1;
        case 1: return (b & NOT_A) >> 1;
        case 2: return b << 8;
        case 3: return b >> 8;
        case 4: return (b & NOT_H) << 9;
        case 5: return (b & NOT_A) >> 9;
        case 6: return (b & NOT_A) << 7;
        default: return (b & NOT_H) >> 7;
    }
}

static uint64_t gen_moves(uint64_t own, uint64_t opp) {
    uint64_t empty = ~(own | opp);
    uint64_t moves = 0ULL;
    for (int d = 0; d < 8; d++) {
        uint64_t t = shift_dir(own, d) & opp;
        t |= shift_dir(t, d) & opp;
        t |= shift_dir(t, d) & opp;
        t |= shift_dir(t, d) & opp;
        t |= shift_dir(t, d) & opp;
        t |= shift_dir(t, d) & opp;
        moves |= shift_dir(t, d) & empty;
    }
    return moves;
}

static uint64_t compute_flips(uint64_t own, uint64_t opp, int sq) {
    uint64_t m = 1ULL << sq;
    uint64_t flips = 0ULL;
    for (int d = 0; d < 8; d++) {
        uint64_t t = shift_dir(m, d) & opp;
        if (t != 0ULL) {
            t |= shift_dir(t, d) & opp;
            t |= shift_dir(t, d) & opp;
            t |= shift_dir(t, d) & opp;
            t |= shift_dir(t, d) & opp;
            t |= shift_dir(t, d) & opp;
            if ((shift_dir(t, d) & own) != 0ULL) {
                flips |= t;
            }
        }
    }
    return flips;
}

static uint64_t board_hash(uint64_t own, uint64_t opp, int stm) {
    uint64_t black = (stm == 0) ? own : opp;
    uint64_t white = (stm == 0) ? opp : own;
    uint64_t h = (stm == 1) ? g_zob[128] : 0ULL;
    while (black != 0ULL) {
        int sq = ctz64(black);
        h ^= g_zob[sq];
        black &= black - 1ULL;
    }
    while (white != 0ULL) {
        int sq = ctz64(white);
        h ^= g_zob[64 + sq];
        white &= white - 1ULL;
    }
    return h;
}

static uint64_t update_hash(uint64_t h, int stm, int sq, uint64_t flips) {
    int ob = stm * 64;
    int eb = (1 - stm) * 64;
    h ^= g_zob[ob + sq] ^ g_zob[128];
    while (flips != 0ULL) {
        int f = ctz64(flips);
        h ^= g_zob[ob + f] ^ g_zob[eb + f];
        flips &= flips - 1ULL;
    }
    return h;
}

static inline int bit_diff(uint64_t own, uint64_t opp, int sq) {
    return (int)((own >> sq) & 1ULL) - (int)((opp >> sq) & 1ULL);
}

static int corner_cx_pen(uint64_t own, uint64_t opp, uint64_t occ,
                         int csq, int xsq, int c1, int c2) {
    if (((occ >> csq) & 1ULL) != 0ULL) return 0;
    int xd = bit_diff(own, opp, xsq);
    int cd = bit_diff(own, opp, c1) + bit_diff(own, opp, c2);
    return -120 * xd - 45 * cd;
}

static int eval_board(uint64_t own, uint64_t opp, uint64_t own_m, uint64_t opp_m) {
    int c_diff = popcnt64(own & CORNERS) - popcnt64(opp & CORNERS);
    uint64_t occ = own | opp;
    int cx = corner_cx_pen(own, opp, occ, 0, 9, 1, 8)
           + corner_cx_pen(own, opp, occ, 7, 14, 6, 15)
           + corner_cx_pen(own, opp, occ, 56, 49, 48, 57)
           + corner_cx_pen(own, opp, occ, 63, 54, 55, 62);
    int mob = popcnt64(own_m) - popcnt64(opp_m);
    int edg = popcnt64(own & EDGES) - popcnt64(opp & EDGES);
    uint64_t empty = ~occ;
    uint64_t adj = 0ULL;
    for (int d = 0; d < 8; d++) adj |= shift_dir(empty, d);
    int front = popcnt64(own & adj) - popcnt64(opp & adj);
    int oc = popcnt64(own);
    int ec = popcnt64(opp);
    int dw = (oc + ec >= 50) ? 15 : 2;
    return 250 * c_diff + cx + 18 * mob + 20 * edg - 10 * front + dw * (oc - ec);
}

typedef struct {
    int64_t nodes;
    int64_t tthits;
    int64_t cutoffs;
    int     best_mv;
} SearchStats;

static int negamax(uint64_t own, uint64_t opp, int stm, int depth,
                   int alpha, int beta, uint64_t hash, int gen,
                   SearchStats *st) {
    st->nodes++;
    int alpha_orig = alpha;
    int idx = (int)(hash & (uint64_t)TT_MASK);
    int tt_mv = 64;
    if ((uint64_t)g_tt_key[idx] == hash && ((g_tt_pk[idx] >> 24) == gen)) {
        int pk = (int)g_tt_pk[idx];
        int td = pk & 255;
        int tf = (pk >> 8) & 3;
        tt_mv = (pk >> 16) & 127;
        if (td >= depth) {
            int tsc = (int)g_tt_sc[idx];
            if (tf == 1 || (tf == 2 && tsc >= beta) || (tf == 3 && tsc <= alpha)) {
                st->tthits++;
                st->best_mv = tt_mv;
                return tsc;
            }
        }
    }

    uint64_t moves = gen_moves(own, opp);
    if (moves == 0ULL) {
        uint64_t opp_m = gen_moves(opp, own);
        if (opp_m == 0ULL) {
            int diff = popcnt64(own) - popcnt64(opp);
            st->best_mv = 64;
            if (diff > 0) return 50000 + diff * 1000;
            if (diff < 0) return -50000 + diff * 1000;
            return 0;
        }
        if (depth == 0) {
            st->best_mv = 64;
            return eval_board(own, opp, moves, opp_m);
        }
        int sc = -negamax(opp, own, 1 - stm, depth - 1, -beta, -alpha,
                          hash ^ g_zob[128], gen, st);
        st->best_mv = 64;
        return sc;
    }

    if (depth == 0) {
        uint64_t opp_m = gen_moves(opp, own);
        st->best_mv = 64;
        return eval_board(own, opp, moves, opp_m);
    }

    uint64_t buckets[4];
    uint64_t tt_bit = (tt_mv < 64 && ((moves >> tt_mv) & 1ULL) != 0ULL)
                    ? (1ULL << tt_mv) : 0ULL;
    uint64_t rem = moves & ~tt_bit;
    buckets[0] = tt_bit;
    buckets[1] = rem & CORNERS;
    buckets[2] = rem & ~(CORNERS | CX_MASK);
    buckets[3] = rem & CX_MASK;

    int best_sc = -INF_SCORE;
    int best_mv = 64;
    int cut = 0;

    for (int b = 0; b < 4 && !cut; b++) {
        uint64_t bm = buckets[b];
        while (bm != 0ULL) {
            int sq = ctz64(bm);
            bm &= bm - 1ULL;
            uint64_t flips = compute_flips(own, opp, sq);
            uint64_t nown = own | (1ULL << sq) | flips;
            uint64_t nopp = opp & ~flips;
            uint64_t nh = update_hash(hash, stm, sq, flips);
            int sc = -negamax(nopp, nown, 1 - stm, depth - 1,
                              -beta, -alpha, nh, gen, st);
            if (sc > best_sc) {
                best_sc = sc;
                best_mv = sq;
            }
            if (sc > alpha) alpha = sc;
            if (alpha >= beta) {
                st->cutoffs++;
                cut = 1;
                break;
            }
        }
    }

    int old_pk = (int)g_tt_pk[idx];
    if (g_tt_key[idx] == 0 || (old_pk >> 24) != gen || depth >= (old_pk & 255)) {
        int flag = (best_sc <= alpha_orig) ? 3 : (best_sc >= beta) ? 2 : 1;
        g_tt_key[idx] = (int64_t)hash;
        g_tt_sc[idx]  = (int64_t)best_sc;
        g_tt_pk[idx]  = (int64_t)(depth | (flag << 8) | (best_mv << 16) | (gen << 24));
    }

    st->best_mv = best_mv;
    return best_sc;
}

static int nth_set_bit(uint64_t m, int k) {
    while (k > 0) {
        m &= m - 1ULL;
        k--;
    }
    return ctz64(m);
}

static uint64_t fnv_mix_u32(uint64_t h, uint32_t v) {
    for (int k = 0; k < 4; k++) {
        h ^= (uint64_t)((v >> (k * 8)) & 0xFFu);
        h *= 1099511628211ULL;
    }
    return h;
}

static int parse_scale(int argc, char **argv) {
    if (argc <= 1) return 1;
    const char *s = argv[1];
    int acc = 0;
    int ok = (s[0] != '\0');
    for (int i = 0; s[i] != '\0' && ok; i++) {
        int d = (int)(unsigned char)s[i] - 48;
        if (d >= 0 && d <= 9 && acc * 10 + d <= 1000000) {
            acc = acc * 10 + d;
        } else {
            ok = 0;
        }
    }
    return (ok && acc > 0) ? acc : 1;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    zobrist_init();

    uint64_t init_m = gen_moves(INIT_BLACK, INIT_WHITE);
    uint64_t init_f = compute_flips(INIT_BLACK, INIT_WHITE, 19);
    int ok = (popcnt64(init_m) == 4)
          && (init_m == 0x0000102004080000ULL)
          && (popcnt64(INIT_BLACK | (1ULL << 19) | init_f) == 4)
          && (popcnt64(INIT_WHITE & ~init_f) == 1);

    int num_pos = 4 * scale;
    int64_t total_nodes = 0;
    int64_t total_tthits = 0;
    int64_t total_cutoffs = 0;
    int64_t score_sum = 0;
    int64_t move_sum = 0;
    uint64_t zhash_xor = 0ULL;
    uint64_t fnv = 14695981039346656037ULL;

    for (int p = 0; p < num_pos; p++) {
        uint32_t rng = xs32((uint32_t)(1337 + p * 7919));
        uint64_t own = INIT_BLACK;
        uint64_t opp = INIT_WHITE;
        int stm = 0;
        int plies = 14 + (p % 15);
        for (int t = 0; t < plies; t++) {
            uint64_t ms = gen_moves(own, opp);
            if (ms == 0ULL) {
                uint64_t tmp = own; own = opp; opp = tmp;
                stm = 1 - stm;
                ms = gen_moves(own, opp);
                if (ms == 0ULL) break;
            }
            int cnt = popcnt64(ms);
            rng = xs32(rng);
            int sq = nth_set_bit(ms, (int)(rng % (uint32_t)cnt));
            uint64_t fl = compute_flips(own, opp, sq);
            uint64_t nown = own | (1ULL << sq) | fl;
            uint64_t nopp = opp & ~fl;
            own = nopp;
            opp = nown;
            stm = 1 - stm;
        }

        uint64_t zh = board_hash(own, opp, stm);
        SearchStats st = {0, 0, 0, 64};
        int best_sc = 0;
        for (int d = 1; d <= MAX_DEPTH; d++) {
            best_sc = negamax(own, opp, stm, d, -INF_SCORE, INF_SCORE, zh, p + 1, &st);
        }
        uint64_t legal = gen_moves(own, opp);
        if (legal != 0ULL && (st.best_mv >= 64 || ((legal >> st.best_mv) & 1ULL) == 0ULL)) {
            ok = 0;
        }

        total_nodes += st.nodes;
        total_tthits += st.tthits;
        total_cutoffs += st.cutoffs;
        score_sum += (int64_t)best_sc;
        move_sum += (int64_t)st.best_mv;
        zhash_xor ^= zh;

        fnv = fnv_mix_u32(fnv, (uint32_t)p);
        fnv = fnv_mix_u32(fnv, (uint32_t)st.best_mv);
        fnv = fnv_mix_u32(fnv, (uint32_t)(best_sc + 1000000));
        fnv = fnv_mix_u32(fnv, (uint32_t)st.nodes);
        fnv = fnv_mix_u32(fnv, (uint32_t)st.tthits);
        fnv = fnv_mix_u32(fnv, (uint32_t)st.cutoffs);
        fnv = fnv_mix_u32(fnv, (uint32_t)(zh & 0xFFFFFFFFULL));
        fnv = fnv_mix_u32(fnv, (uint32_t)(zh >> 32));
    }

    printf("othello_bitboard_ab scale=%d positions=%d depth=%d check=%s\n",
           scale, num_pos, MAX_DEPTH, ok ? "PASS" : "FAIL");
    printf("result total_nodes=%lld total_tthits=%lld total_cutoffs=%lld "
           "score_sum=%lld move_sum=%lld zhash_xor=%016llx fnv1a64=%016llx\n",
           (long long)total_nodes, (long long)total_tthits, (long long)total_cutoffs,
           (long long)score_sum, (long long)move_sum,
           (unsigned long long)zhash_xor, (unsigned long long)fnv);
    return ok ? 0 : 1;
}
