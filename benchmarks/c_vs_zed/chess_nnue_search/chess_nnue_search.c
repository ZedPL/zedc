/*
 * Alpha-Beta PVS + Quiescence + Null-Move Pruning + Incremental NNUE Chess Engine (C99 Reference).
 * Dual-perspective 768->2x16 CReLU->1 incremental NNUE over 8 deterministic tactical positions.
 * Bit-identical counterpart to chess_nnue_search.zed.
 */

#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    NNUE_H = 16,
    MAX_PLY = 24,
    MAX_MOVES = 128,
    TT_SIZE = 4096,
    MAX_DEPTH = 4,
    N_POS = 8
};

static const int64_t ZOB_SIDE = 2654435761LL;
static const int64_t PV[7] = {0, 100, 320, 330, 500, 900, 0};
static const int DR[16] = {-1, 1, 0, 0, -1, -1, 1, 1, -2, -2, -1, -1, 1, 1, 2, 2};
static const int DF[16] = {0, 0, -1, 1, -1, 1, -1, 1, -1, 1, -2, 2, -2, 2, -1, 1};

static const char *const POS_STR[N_POS] = {
    "Kg1Qd1Re1Nf3Pf2Pg2Ph2Pa2kg8qc7ra8re8pf7pg7ph7pa7",
    "Kg1Qd2Nf3Bc4Ra1Pa2Pb2Pf2Pg2Ph2ke8qd8ra8rh8bc8nb8pa7pb7pe5pf7pg7ph7",
    "Kg1Qh5Bg5Nf3Rd1Pa2Pb2Pc2Pf2Pg2Ph2kg8qd8rf8ra8be7nf6pa7pb7pc7pf7pg6ph7",
    "Kg2Re1Pa4Pb3Pe6Pf2Pg3Ph2kg7rd8pa5pb6pf7pg6ph7",
    "Kg1Qe2Bb5Rd1Nc3Pa2Pb2Pc2Pe4Pf2Pg2Ph2ke8qd8nc6bc5ra8rh8pa7pb7pd6pf7pg7ph7",
    "Kg1Qd3Bc2Bb2Re1Pa2Pb3Pc4Pf2Pg2Ph2kg8qc7rf8re8bb7nf6pa7pb6pd5pf7pg7ph7",
    "Kf5Pc6Pg5Ph4kd6pa4pb5ph5",
    "Kh1Qg4Rf1Nf5Pa2Pb2Pg2Ph2kh8qc5rg8nd7pa7pb7pf7pg7ph7",
};

typedef struct {
    int64_t board[64];
    int64_t acc[32];
    int64_t ft_w[768 * NNUE_H];
    int64_t out_w[32];
    int64_t zob[768];
    int64_t tt[TT_SIZE * 3];
    int64_t killers[MAX_PLY];
    int64_t history[832];
    int64_t mv_buf[MAX_PLY * MAX_MOVES];
    int64_t wk;
    int64_t bk;
    int64_t zk;
    int64_t root_best;
    int64_t nodes;
    int64_t qnodes;
    int64_t tt_hits;
    int64_t null_cuts;
    int64_t beta_cuts;
    int64_t pvs_re;
    int64_t nnue_upd;
} Engine;

static inline int64_t pc_type(int64_t pc) { return pc >= 7 ? pc - 6 : pc; }

static inline bool is_enemy(int64_t pc, int64_t s) {
    return s == 0 ? (pc >= 7) : (pc >= 1 && pc <= 6);
}

static void fnv_u32(uint64_t *hi, uint64_t *lo, int64_t w) {
    uint64_t v = (uint64_t)w & 0xFFFFFFFFULL;
    for (int k = 0; k < 4; k++) {
        uint64_t b = (v >> ((3 - k) * 8)) & 255ULL;
        uint64_t x = (*lo) ^ b;
        *hi = ((*hi) * 435ULL + ((x * 435ULL) >> 32) + (x & 16777215ULL) * 256ULL) & 0xFFFFFFFFULL;
        *lo = (x * 435ULL) & 0xFFFFFFFFULL;
    }
}

static void init_engine(Engine *st) {
    memset(st, 0, sizeof(*st));
    for (int i = 0; i < 32; i++) st->acc[i] = 128;
    uint64_t zs = 123456789ULL;
    uint64_t s = 987654321ULL;
    for (int f = 0; f < 768; f++) {
        zs = (zs * 1664525ULL + 1013904223ULL) & 0xFFFFFFFFULL;
        st->zob[f] = (int64_t)zs;
        int64_t pc = (f >> 6) + 1;
        int64_t pt = pc_type(pc);
        int64_t rk = (f & 63) >> 3;
        int64_t fl = f & 7;
        int64_t dr = rk * 2 >= 7 ? rk * 2 - 7 : 7 - rk * 2;
        int64_t df = fl * 2 >= 7 ? fl * 2 - 7 : 7 - fl * 2;
        int64_t adv = (pt == 1) ? (pc <= 6 ? rk * 6 : (7 - rk) * 6) : 0;
        int64_t base = (pc <= 6 ? 1 : -1) * ((PV[pt] >> 3) + (((14 - dr - df) * 2 + adv) >> 2));
        for (int h = 0; h < NNUE_H; h++) {
            s = (s * 1664525ULL + 1013904223ULL) & 0xFFFFFFFFULL;
            int64_t noise = (int64_t)((s >> 16) & 15ULL) - 8;
            st->ft_w[f * NNUE_H + h] = (h < 8 ? base : -base) + noise;
        }
    }
    for (int i = 0; i < 32; i++) {
        int64_t h = i & 15;
        int64_t v = h < 8 ? (16 + h * 2) : -(16 + (h - 8) * 2);
        st->out_w[i] = (i < 16) ? v : -v;
    }
}

static void nnue_delta(Engine *st, int64_t pc, int64_t sq, int64_t d) {
    int64_t fw = ((pc - 1) * 64 + sq) * NNUE_H;
    int64_t fpc = pc >= 7 ? pc - 6 : pc + 6;
    int64_t fb = ((fpc - 1) * 64 + (sq ^ 56)) * NNUE_H;
    for (int h = 0; h < NNUE_H; h++) {
        st->acc[h] += st->ft_w[fw + h] * d;
        st->acc[16 + h] += st->ft_w[fb + h] * d;
    }
    st->nnue_upd += 1;
}

static int64_t nnue_eval(const Engine *st, int64_t sd) {
    int64_t o0 = sd == 0 ? 0 : 16;
    int64_t o1 = 16 - o0;
    int64_t sum = 0;
    for (int h = 0; h < NNUE_H; h++) {
        int64_t x0 = st->acc[o0 + h];
        int64_t x1 = st->acc[o1 + h];
        int64_t c0 = x0 < 0 ? 0 : (x0 > 255 ? 255 : x0);
        int64_t c1 = x1 < 0 ? 0 : (x1 > 255 ? 255 : x1);
        sum += c0 * st->out_w[h] + c1 * st->out_w[16 + h];
    }
    return sum >= 0 ? (sum >> 4) : -((-sum) >> 4);
}

static bool is_attacked(const int64_t *b, int64_t sq, int64_t by) {
    int64_t r0 = sq >> 3;
    int64_t f0 = sq & 7;
    int64_t off = by == 0 ? 0 : 6;
    int64_t pr = by == 0 ? r0 - 1 : r0 + 1;
    if (pr >= 0 && pr < 8 &&
        ((f0 > 0 && b[pr * 8 + f0 - 1] == 1 + off) ||
         (f0 < 7 && b[pr * 8 + f0 + 1] == 1 + off))) {
        return true;
    }
    for (int i = 0; i < 8; i++) {
        int64_t nr = r0 + DR[8 + i];
        int64_t nf = f0 + DF[8 + i];
        int64_t dr = DR[i];
        int64_t df = DF[i];
        if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8 && b[nr * 8 + nf] == 2 + off) return true;
        if (r0 + dr >= 0 && r0 + dr < 8 && f0 + df >= 0 && f0 + df < 8 &&
            b[(r0 + dr) * 8 + f0 + df] == 6 + off) {
            return true;
        }
        int64_t r = r0 + dr;
        int64_t f = f0 + df;
        int64_t p1 = (i < 4 ? 4 : 3) + off;
        while (r >= 0 && r < 8 && f >= 0 && f < 8) {
            int64_t pc = b[r * 8 + f];
            if (pc != 0) {
                if (pc == p1 || pc == 5 + off) return true;
                break;
            }
            r += dr;
            f += df;
        }
    }
    return false;
}

static void push_mv(Engine *st, int64_t base, int64_t tt_mv, int64_t kil, int *cnt, int64_t mv,
                    int64_t pc) {
    if (*cnt >= MAX_MOVES) return;
    int64_t cap = (mv >> 12) & 15;
    int64_t pr = (mv >> 16) & 15;
    int64_t sc;
    if (mv == tt_mv && tt_mv != 0) {
        sc = 1000000;
    } else if (cap != 0) {
        sc = 100000 + pc_type(cap) * 16 - pc_type(pc);
    } else if (pr != 0) {
        sc = 90000;
    } else if (mv == kil && kil != 0) {
        sc = 80000;
    } else {
        sc = st->history[pc * 64 + ((mv >> 6) & 63)];
    }
    st->mv_buf[base + (*cnt)++] = (sc << 20) + mv;
}

static void gen_step(Engine *st, int64_t base, bool caps, int64_t tt_mv, int64_t kil, int *cnt,
                     int64_t sq, int64_t pc, int d0, int d1, bool sl) {
    int64_t sd = pc >= 7 ? 1 : 0;
    for (int k = 0; k < d1 - d0; k++) {
        int64_t dr = DR[d0 + k];
        int64_t df = DF[d0 + k];
        int64_t r = (sq >> 3) + dr;
        int64_t f = (sq & 7) + df;
        while (r >= 0 && r < 8 && f >= 0 && f < 8) {
            int64_t to = r * 8 + f;
            int64_t tpc = st->board[to];
            if (tpc == 0 && !caps) {
                push_mv(st, base, tt_mv, kil, cnt, sq + (to << 6), pc);
            } else if (is_enemy(tpc, sd)) {
                push_mv(st, base, tt_mv, kil, cnt, sq + (to << 6) + (tpc << 12), pc);
            }
            if (!sl || tpc != 0) break;
            r += dr;
            f += df;
        }
    }
}

static void gen_pawn(Engine *st, int64_t base, bool caps, int64_t tt_mv, int64_t kil, int *cnt,
                     int64_t sq, int64_t pc) {
    int64_t sd = pc >= 7 ? 1 : 0;
    int64_t dir = sd == 0 ? 1 : -1;
    int64_t r = sq >> 3;
    int64_t f = sq & 7;
    int64_t nr = r + dir;
    if (nr < 0 || nr > 7) return;
    int64_t pr = (nr == (sd == 0 ? 7 : 0)) ? (sd == 0 ? 5 : 11) : 0;
    int64_t to1 = nr * 8 + f;
    if (st->board[to1] == 0 && (!caps || pr != 0)) {
        push_mv(st, base, tt_mv, kil, cnt, sq + (to1 << 6) + (pr << 16), pc);
        int64_t to2 = (nr + dir) * 8 + f;
        if (!caps && r == (sd == 0 ? 1 : 6) && st->board[to2] == 0) {
            push_mv(st, base, tt_mv, kil, cnt, sq + (to2 << 6), pc);
        }
    }
    if (f > 0 && is_enemy(st->board[to1 - 1], sd)) {
        push_mv(st, base, tt_mv, kil, cnt,
                sq + ((to1 - 1) << 6) + (st->board[to1 - 1] << 12) + (pr << 16), pc);
    }
    if (f < 7 && is_enemy(st->board[to1 + 1], sd)) {
        push_mv(st, base, tt_mv, kil, cnt,
                sq + ((to1 + 1) << 6) + (st->board[to1 + 1] << 12) + (pr << 16), pc);
    }
}

static int gen_moves(Engine *st, int64_t sd, int64_t ply, bool caps, int64_t tt_mv) {
    int64_t base = ply * MAX_MOVES;
    int64_t kil = st->killers[ply];
    int cnt = 0;
    for (int64_t sq = 0; sq < 64; sq++) {
        int64_t pc = st->board[sq];
        if (!is_enemy(pc, 1 - sd)) continue;
        int64_t pt = pc_type(pc);
        if (pt == 1) {
            gen_pawn(st, base, caps, tt_mv, kil, &cnt, sq, pc);
        } else if (pt == 2) {
            gen_step(st, base, caps, tt_mv, kil, &cnt, sq, pc, 8, 16, false);
        } else if (pt == 6) {
            gen_step(st, base, caps, tt_mv, kil, &cnt, sq, pc, 0, 8, false);
        } else if (pt == 4) {
            gen_step(st, base, caps, tt_mv, kil, &cnt, sq, pc, 0, 4, true);
        } else if (pt == 3) {
            gen_step(st, base, caps, tt_mv, kil, &cnt, sq, pc, 4, 8, true);
        } else {
            gen_step(st, base, caps, tt_mv, kil, &cnt, sq, pc, 0, 8, true);
        }
    }
    return cnt;
}

static int64_t apply_mv(Engine *st, int64_t mv, int64_t u) {
    int64_t from = mv & 63;
    int64_t to = (mv >> 6) & 63;
    int64_t cap = (mv >> 12) & 15;
    int64_t pr = (mv >> 16) & 15;
    int64_t pc = (u == 0) ? st->board[from] : u;
    int64_t pl = (pr != 0) ? pr : pc;
    int64_t d = (u == 0) ? 1 : -1;
    int64_t z = st->zk ^ st->zob[(pc - 1) * 64 + from] ^ st->zob[(pl - 1) * 64 + to];
    if (cap != 0) z ^= st->zob[(cap - 1) * 64 + to];
    st->zk = z ^ ZOB_SIDE;
    nnue_delta(st, pc, from, -d);
    if (cap != 0) nnue_delta(st, cap, to, -d);
    nnue_delta(st, pl, to, d);
    if (u == 0) {
        st->board[from] = 0;
        st->board[to] = pl;
    } else {
        st->board[to] = cap;
        st->board[from] = pc;
    }
    int64_t ksq = (u == 0) ? to : from;
    if (pc == 6) st->wk = ksq;
    if (pc == 12) st->bk = ksq;
    return pc;
}

static int64_t pick_best(Engine *st, int64_t base, int i, int cnt) {
    int bi = i;
    int64_t be = st->mv_buf[base + i];
    for (int j = i + 1; j < cnt; j++) {
        int64_t e = st->mv_buf[base + j];
        if (e > be) {
            bi = j;
            be = e;
        }
    }
    if (bi != i) {
        st->mv_buf[base + bi] = st->mv_buf[base + i];
        st->mv_buf[base + i] = be;
    }
    return be & 1048575LL;
}

static int64_t qsearch(Engine *st, int64_t sd, int64_t a, int64_t b, int64_t ply) {
    st->qnodes += 1;
    int64_t stand = nnue_eval(st, sd);
    if (ply >= MAX_PLY - 1 || stand >= b) return stand >= b ? b : stand;
    int64_t ca = stand > a ? stand : a;
    int cnt = gen_moves(st, sd, ply, true, 0);
    int64_t base = ply * MAX_MOVES;
    for (int i = 0; i < cnt; i++) {
        int64_t mv = pick_best(st, base, i, cnt);
        int64_t pc = apply_mv(st, mv, 0);
        int64_t ksq = sd == 0 ? st->wk : st->bk;
        if (is_attacked(st->board, ksq, 1 - sd)) {
            apply_mv(st, mv, pc);
            continue;
        }
        int64_t v = -qsearch(st, 1 - sd, -b, -ca, ply + 1);
        apply_mv(st, mv, pc);
        if (v >= b) return b;
        if (v > ca) ca = v;
    }
    return ca;
}

static int64_t negamax(Engine *st, int64_t sd, int64_t dep, int64_t a, int64_t b, int64_t ply,
                       bool nok) {
    if (dep <= 0 || ply >= MAX_PLY - 1) return qsearch(st, sd, a, b, ply);
    st->nodes += 1;
    bool in_chk = is_attacked(st->board, sd == 0 ? st->wk : st->bk, 1 - sd);
    int64_t tb = (st->zk & (TT_SIZE - 1)) * 3;
    int64_t info = st->tt[tb + 2];
    int64_t tf = (info >> 8) & 3;
    bool tt_ok = (st->tt[tb] == st->zk) && (tf != 0);
    int64_t tv = st->tt[tb + 1];
    if (tt_ok && ply > 0 && (info & 255) >= dep &&
        (tf == 1 || (tf == 2 && tv >= b) || (tf == 3 && tv <= a))) {
        st->tt_hits += 1;
        return tv;
    }
    bool has_np = false;
    for (int sq = 0; sq < 64 && !has_np; sq++) {
        int64_t pc = st->board[sq];
        if (is_enemy(pc, 1 - sd) && pc_type(pc) >= 2 && pc_type(pc) <= 5) has_np = true;
    }
    if (nok && !in_chk && dep >= 3 && ply > 0 && has_np) {
        st->zk ^= ZOB_SIDE;
        int64_t nsc = negamax(st, 1 - sd, dep - 3, -b, -b + 1, ply + 1, false);
        st->zk ^= ZOB_SIDE;
        if (-nsc >= b) {
            st->null_cuts += 1;
            return b;
        }
    }
    int cnt = gen_moves(st, sd, ply, false, tt_ok ? (info >> 10) : 0);
    int64_t base = ply * MAX_MOVES;
    int64_t ca = a;
    int64_t bs = -30000;
    int64_t bm = 0;
    for (int i = 0; i < cnt; i++) {
        int64_t mv = pick_best(st, base, i, cnt);
        int64_t pc = apply_mv(st, mv, 0);
        int64_t ksq = sd == 0 ? st->wk : st->bk;
        if (is_attacked(st->board, ksq, 1 - sd)) {
            apply_mv(st, mv, pc);
            continue;
        }
        int64_t v = -negamax(st, 1 - sd, dep - 1, bm == 0 ? -b : -ca - 1, -ca, ply + 1, true);
        if (bm != 0 && v > ca && v < b) {
            st->pvs_re += 1;
            v = -negamax(st, 1 - sd, dep - 1, -b, -ca, ply + 1, true);
        }
        apply_mv(st, mv, pc);
        if (v > bs) {
            bs = v;
            bm = mv;
        }
        if (v > ca) ca = v;
        if (ca >= b) {
            st->beta_cuts += 1;
            if (((mv >> 12) & 255) == 0) {
                st->killers[ply] = mv;
                st->history[pc * 64 + ((mv >> 6) & 63)] += dep * dep;
            }
            break;
        }
    }
    if (bm == 0) return in_chk ? (-29000 + ply) : 0;
    int64_t flg = bs <= a ? 3 : (bs >= b ? 2 : 1);
    st->tt[tb] = st->zk;
    st->tt[tb + 1] = bs;
    st->tt[tb + 2] = dep + (flg << 8) + (bm << 10);
    if (ply == 0) st->root_best = bm;
    return bs;
}

static int64_t load_pos(Engine *st, int pid, int sym) {
    const char *ps = POS_STR[pid];
    bool flip_f = (sym & 1) != 0;
    bool flip_c = ((sym >> 1) & 1) != 0;
    memset(st->board, 0, sizeof(st->board));
    for (int i = 0; i < 32; i++) st->acc[i] = 128;
    memset(st->tt, 0, sizeof(st->tt));
    memset(st->killers, 0, sizeof(st->killers));
    memset(st->history, 0, sizeof(st->history));
    st->zk = flip_c ? ZOB_SIDE : 0;
    st->root_best = 0;
    size_t len = strlen(ps);
    for (size_t i = 0; i * 3 + 2 < len; i++) {
        int b0 = (unsigned char)ps[i * 3];
        int c = b0 >= 97 ? b0 - 32 : b0;
        int64_t pt = c == 80 ? 1 : (c == 78 ? 2 : (c == 66 ? 3 : (c == 82 ? 4 : (c == 81 ? 5 : 6))));
        int64_t pc0 = pt + (b0 >= 97 ? 6 : 0);
        int64_t sq0 = ((unsigned char)ps[i * 3 + 2] - 49) * 8 + ((unsigned char)ps[i * 3 + 1] - 97);
        int64_t sq = (sq0 ^ (flip_f ? 7 : 0)) ^ (flip_c ? 56 : 0);
        int64_t pc = flip_c ? (pc0 >= 7 ? pc0 - 6 : pc0 + 6) : pc0;
        nnue_delta(st, pc, sq, 1);
        st->board[sq] = pc;
        if (pc == 6) st->wk = sq;
        if (pc == 12) st->bk = sq;
        st->zk ^= st->zob[(pc - 1) * 64 + sq];
    }
    return flip_c ? 1 : 0;
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (size_t i = 0; s[i]; i++) {
        int b = (unsigned char)s[i];
        if (b < 48 || b > 57 || acc * 10 + (b - 48) > 1000000) return def_val;
        acc = acc * 10 + (b - 48);
    }
    return acc > 0 ? acc : def_val;
}

int main(int argc, char **argv) {
    int64_t scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int64_t total_pos = scale * N_POS;
    Engine *st = (Engine *)malloc(sizeof(Engine));
    if (!st) return 1;
    init_engine(st);
    uint64_t hi = 3421674724ULL;
    uint64_t lo = 2216829733ULL;
    int64_t ssum = 0;
    int64_t drift = 0;
    for (int64_t p = 0; p < total_pos; p++) {
        int64_t sd = load_pos(st, (int)(p & 7), (int)((p >> 3) & 3));
        int64_t ref_acc[32];
        memcpy(ref_acc, st->acc, sizeof(ref_acc));
        int64_t sc = 0;
        for (int d = 0; d < MAX_DEPTH; d++) {
            sc = negamax(st, sd, d + 1, -30000, 30000, 0, true);
        }
        fnv_u32(&hi, &lo, st->root_best);
        fnv_u32(&hi, &lo, sc + 65536);
        for (int i = 0; i < 32; i++) {
            int64_t df = st->acc[i] - ref_acc[i];
            drift += df < 0 ? -df : df;
        }
        ssum += sc;
    }
    fnv_u32(&hi, &lo, st->nodes);
    fnv_u32(&hi, &lo, st->qnodes);
    fnv_u32(&hi, &lo, st->nnue_upd);
    printf("chess_nnue_search scale=%" PRId64 " positions=%" PRId64
           " max_depth=4 nnue_h=16 tt_size=4096\n",
           scale, total_pos);
    printf("result nodes=%" PRId64 " qnodes=%" PRId64 " tt_hits=%" PRId64
           " null_cutoffs=%" PRId64 " beta_cutoffs=%" PRId64 " pvs_researches=%" PRId64
           " nnue_updates=%" PRId64 " acc_drift=%" PRId64 " score_sum=%" PRId64
           " fnv64=%08" PRIx64 "%08" PRIx64 "\n",
           st->nodes, st->qnodes, st->tt_hits, st->null_cuts, st->beta_cuts, st->pvs_re,
           st->nnue_upd, drift, ssum, hi, lo);
    free(st);
    return 0;
}
