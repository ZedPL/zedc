#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

/* Board array layout (73 int64_t slots, mirrored identically in chess_alphabeta.zed):
 *   b[0..63] : squares a1=0 .. h8=63 (0=empty, 1..6=W P,N,B,R,Q,K, 9..14=B P,N,B,R,Q,K)
 *   b[64]    : side to move (0=White, 1=Black)
 *   b[65]    : castling rights (1=WK, 2=WQ, 4=BK, 8=BQ)
 *   b[66]    : en passant target square (0..63, or -1 if none)
 *   b[67]    : white king square
 *   b[68]    : black king square
 *   b[69]    : 63-bit positive Zobrist hash
 *   b[70]    : incremental White-minus-Black material + PST evaluation
 *   b[71..72]: split 64-bit FNV-1a checksum (hi, lo)
 *
 * Unified TT + Killer table `tk` (8256 int64_t slots):
 *   tk[0..8191]    : 4096-entry Zobrist TT (key, packed entry)
 *   tk[8192..8255] : 32-ply x 2 killer move slots
 */

#define TT_SIZE 4096
#define TT_MASK 4095
#define KL_BASE 8192
#define MAX_PLY 32
#define MAX_QPLY 6

typedef struct {
    int64_t meta;
    int64_t hash;
    int64_t ev;
} Undo;

typedef struct {
    int sc;
    int mv;
    int64_t nd;
    int64_t ht;
} SearchRes;

static int64_t ZOB[1050];

static const int DR[16] = {-1, -1, 1, 1, -1, 1, 0, 0, -2, -2, -1, -1, 1, 1, 2, 2};
static const int DF[16] = {-1, 1, -1, 1, 0, 0, -1, 1, -1, 1, -2, 2, -2, 2, -1, 1};
static const int MAT_VAL[7] = {0, 100, 320, 330, 500, 900, 20000};

static uint32_t xorshift32(uint32_t s) {
    s ^= s << 13;
    s ^= s >> 17;
    s ^= s << 5;
    return s;
}

static void zobrist_init(void) {
    uint32_t s = 0x9e3779b9u;
    for (int i = 0; i < 1050; i++) {
        uint32_t s1 = xorshift32(s);
        uint32_t s2 = xorshift32(s1);
        ZOB[i] = ((int64_t)(s1 & 0x7fffffffu) << 32) | (int64_t)s2;
        s = s2;
    }
}

static void fnv_mix_u32(int64_t *b, uint32_t v) {
    uint32_t hi = (uint32_t)b[71];
    uint32_t lo = (uint32_t)b[72];
    for (int k = 0; k < 4; k++) {
        uint32_t byte = (v >> (k * 8)) & 0xffu;
        uint64_t lo1 = (uint64_t)(lo ^ byte);
        uint64_t tlo = lo1 * 435u;
        lo = (uint32_t)(tlo & 0xffffffffu);
        hi = (uint32_t)(((uint64_t)hi * 435u + lo1 * 256u + (tlo >> 32)) & 0xffffffffu);
    }
    b[71] = (int64_t)hi;
    b[72] = (int64_t)lo;
}

static int64_t castle_mask(int sq) {
    if (sq == 0) return 13;
    if (sq == 4) return 12;
    if (sq == 7) return 14;
    if (sq == 56) return 7;
    if (sq == 60) return 3;
    if (sq == 63) return 11;
    return 15;
}

static int pst_bonus(int pt, int r, int f) {
    int cf = (f <= 3) ? f : (7 - f);
    int cr = (r <= 3) ? r : (7 - r);
    if (pt == 1) return r * 8 + cf * 4;
    if (pt == 2) return (cr + cf) * 10 - 25;
    if (pt == 3) return (cr + cf) * 6 - 10;
    if (pt == 4) return ((r == 6) ? 15 : 0) + cf * 3;
    if (pt == 5) return (cr + cf) * 3 - 5;
    return (r == 0) ? ((f == 6 || f == 2 || f == 1) ? 20 : -5) : (-r * 8);
}

static int64_t piece_sq_val(int p, int sq) {
    if (p == 0) return 0;
    int c = p >> 3, pt = p & 7;
    int r = (c == 0) ? (sq >> 3) : (7 - (sq >> 3));
    int v = MAT_VAL[pt] + pst_bonus(pt, r, sq & 7);
    return (c == 0) ? (int64_t)v : (int64_t)(-v);
}

static void init_hash_and_eval(int64_t *b) {
    int64_t h = 0, ev = 0;
    for (int sq = 0; sq < 64; sq++) {
        int p = (int)b[sq];
        if (p != 0) {
            h ^= ZOB[p * 64 + sq];
            ev += piece_sq_val(p, sq);
        }
    }
    h ^= ZOB[1024 + (int)b[65]];
    h ^= ZOB[1040 + ((b[66] >= 0) ? ((int)b[66] & 7) : 8)];
    if (b[64] == 1) h ^= ZOB[1049];
    b[69] = h;
    b[70] = ev;
}

static int char_to_piece(char ch) {
    switch (ch) {
        case 'P': return 1;
        case 'N': return 2;
        case 'B': return 3;
        case 'R': return 4;
        case 'Q': return 5;
        case 'K': return 6;
        case 'p': return 9;
        case 'n': return 10;
        case 'b': return 11;
        case 'r': return 12;
        case 'q': return 13;
        case 'k': return 14;
        default: return 0;
    }
}

static void load_fen(int64_t *b, const char *fen, int64_t hi, int64_t lo) {
    for (int i = 0; i < 71; i++) b[i] = 0;
    b[66] = -1;
    b[71] = hi;
    b[72] = lo;
    int rk = 7, fl = 0, ph = 0, cas = 0, epf = -1;
    for (int i = 0; fen[i] != '\0'; i++) {
        char ch = fen[i];
        if (ch == ' ') { ph++; continue; }
        if (ph == 0) {
            if (ch == '/') {
                rk--;
                fl = 0;
            } else if (ch >= '1' && ch <= '8') {
                fl += ch - '0';
            } else {
                int p = char_to_piece(ch);
                int sq = rk * 8 + fl;
                b[sq] = p;
                if (p == 6) b[67] = sq;
                else if (p == 14) b[68] = sq;
                fl++;
            }
        } else if (ph == 1) {
            if (ch == 'b') b[64] = 1;
        } else if (ph == 2) {
            if (ch == 'K') cas |= 1;
            else if (ch == 'Q') cas |= 2;
            else if (ch == 'k') cas |= 4;
            else if (ch == 'q') cas |= 8;
        } else if (ph == 3) {
            if (ch >= 'a' && ch <= 'h') epf = ch - 'a';
            else if (ch >= '1' && ch <= '8' && epf >= 0) b[66] = (ch - '1') * 8 + epf;
        }
    }
    b[65] = cas;
    init_hash_and_eval(b);
}

static int is_sq_attacked(const int64_t *b, int sq, int by) {
    int r = sq >> 3, f = sq & 7;
    if (by == 0) {
        if (r > 0 && ((f > 0 && b[sq - 9] == 1) || (f < 7 && b[sq - 7] == 1))) return 1;
    } else {
        if (r < 7 && ((f > 0 && b[sq + 7] == 9) || (f < 7 && b[sq + 9] == 9))) return 1;
    }
    int ksq = (int)((by == 0) ? b[67] : b[68]);
    int drk = (ksq >> 3) - r, dfk = (ksq & 7) - f;
    if (drk >= -1 && drk <= 1 && dfk >= -1 && dfk <= 1) return 1;
    for (int d = 0; d < 16; d++) {
        int dr = DR[d], df = DF[d], nr = r + dr, nf = f + df;
        while (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
            int p = (int)b[nr * 8 + nf];
            if (d >= 8) {
                if (p == by * 8 + 2) return 1;
                break;
            }
            if (p != 0) {
                int sl = (d < 4) ? 3 : 4;
                if (p == by * 8 + sl || p == by * 8 + 5) return 1;
                break;
            }
            nr += dr;
            nf += df;
        }
    }
    return 0;
}

static int enc_mv(int fr, int to, int pr, int fl) {
    return fr + (to << 6) + (pr << 12) + (fl << 15);
}

static int push_promos(int *m, int n, int fr, int to) {
    m[n++] = enc_mv(fr, to, 5, 0);
    m[n++] = enc_mv(fr, to, 4, 0);
    m[n++] = enc_mv(fr, to, 3, 0);
    m[n++] = enc_mv(fr, to, 2, 0);
    return n;
}

static int add_pcap(const int64_t *b, int *m, int n, int sq, int cto, int r, int pr, int opp, int ep) {
    int cp = (int)b[cto];
    if (cp != 0 && (cp >> 3) == opp) {
        if (r == pr) return push_promos(m, n, sq, cto);
        m[n++] = enc_mv(sq, cto, 0, 0);
    } else if (cto == ep) {
        m[n++] = enc_mv(sq, cto, 0, 1);
    }
    return n;
}

static int gen_pawn(const int64_t *b, int *m, int n, int sq, int side, int ep, int caps_only) {
    int r = sq >> 3, f = sq & 7;
    int dir = (side == 0) ? 8 : -8;
    int sr = (side == 0) ? 1 : 6;
    int pr = (side == 0) ? 6 : 1;
    int to = sq + dir;
    if (b[to] == 0) {
        if (r == pr) {
            n = push_promos(m, n, sq, to);
        } else if (!caps_only) {
            m[n++] = enc_mv(sq, to, 0, 0);
            if (r == sr && b[to + dir] == 0) m[n++] = enc_mv(sq, to + dir, 0, 0);
        }
    }
    if (f > 0) n = add_pcap(b, m, n, sq, to - 1, r, pr, 1 - side, ep);
    if (f < 7) n = add_pcap(b, m, n, sq, to + 1, r, pr, 1 - side, ep);
    return n;
}

static int gen_dir(const int64_t *b, int *m, int n, int sq, int d0, int d1, int slide, int opp, int caps_only) {
    int r = sq >> 3, f = sq & 7;
    for (int d = d0; d < d1; d++) {
        int dr = DR[d], df = DF[d], nr = r + dr, nf = f + df;
        while (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
            int to = nr * 8 + nf, tp = (int)b[to];
            if ((tp == 0 && !caps_only) || (tp != 0 && (tp >> 3) == opp)) {
                m[n++] = enc_mv(sq, to, 0, 0);
            }
            if (tp != 0 || !slide) break;
            nr += dr;
            nf += df;
        }
    }
    return n;
}

static int try_cas(const int64_t *b, int *m, int n, int k, int to, int opp) {
    int s1 = k + ((to > k) ? 1 : -1);
    int rs = (to > k) ? (k + 3) : (k - 4);
    if (b[s1] == 0 && b[to] == 0 && (to > k || b[k - 3] == 0) &&
        b[rs] == ((opp == 1) ? 4 : 12) &&
        !is_sq_attacked(b, k, opp) &&
        !is_sq_attacked(b, s1, opp) &&
        !is_sq_attacked(b, to, opp)) {
        m[n++] = enc_mv(k, to, 0, 2);
    }
    return n;
}

static int gen_moves(const int64_t *b, int *m, int caps_only) {
    int side = (int)b[64], cas = (int)b[65], ep = (int)b[66], opp = 1 - side, n = 0;
    for (int sq = 0; sq < 64; sq++) {
        int p = (int)b[sq];
        if (p == 0 || (p >> 3) != side) continue;
        int pt = p & 7;
        if (pt == 1) {
            n = gen_pawn(b, m, n, sq, side, ep, caps_only);
        } else if (pt == 2) {
            n = gen_dir(b, m, n, sq, 8, 16, 0, opp, caps_only);
        } else if (pt == 6) {
            n = gen_dir(b, m, n, sq, 0, 8, 0, opp, caps_only);
            if (!caps_only) {
                if (side == 0 && sq == 4) {
                    if (cas & 1) n = try_cas(b, m, n, 4, 6, 1);
                    if (cas & 2) n = try_cas(b, m, n, 4, 2, 1);
                } else if (side == 1 && sq == 60) {
                    if (cas & 4) n = try_cas(b, m, n, 60, 62, 0);
                    if (cas & 8) n = try_cas(b, m, n, 60, 58, 0);
                }
            }
        } else {
            n = gen_dir(b, m, n, sq, (pt == 4) ? 4 : 0, (pt == 3) ? 4 : 8, 1, opp, caps_only);
        }
    }
    return n;
}

static Undo make_move(int64_t *b, int mv) {
    int fr = mv & 63, to = (mv >> 6) & 63, pr = (mv >> 12) & 7, fl = (mv >> 15) & 3;
    int side = (int)b[64], cas = (int)b[65], ep = (int)b[66];
    int64_t h = b[69], ev0 = b[70];
    int moved = (int)b[fr], cap = (int)b[to];
    Undo u;
    u.meta = (int64_t)cap | ((int64_t)cas << 4) | ((int64_t)(ep + 1) << 8) |
             (b[67] << 15) | (b[68] << 21);
    u.hash = h;
    u.ev = ev0;
    h ^= ZOB[1024 + cas] ^ ZOB[1040 + ((ep >= 0) ? (ep & 7) : 8)] ^ ZOB[1049];
    h ^= ZOB[moved * 64 + fr];
    int placed = (pr != 0) ? (side * 8 + pr) : moved;
    int64_t ev = ev0 - piece_sq_val(moved, fr) - piece_sq_val(cap, to) + piece_sq_val(placed, to);
    b[fr] = 0;
    b[to] = placed;
    if (cap != 0) h ^= ZOB[cap * 64 + to];
    h ^= ZOB[placed * 64 + to];
    if (fl == 1) {
        int csq = (side == 0) ? (to - 8) : (to + 8);
        int epp = (int)b[csq];
        b[csq] = 0;
        h ^= ZOB[epp * 64 + csq];
        ev -= piece_sq_val(epp, csq);
    } else if (fl == 2) {
        int rf = (to == 6) ? 7 : (to == 2) ? 0 : (to == 62) ? 63 : 56;
        int rt = (to == 6) ? 5 : (to == 2) ? 3 : (to == 62) ? 61 : 59;
        int rp = (int)b[rf];
        b[rf] = 0;
        b[rt] = rp;
        h ^= ZOB[rp * 64 + rf] ^ ZOB[rp * 64 + rt];
        ev += piece_sq_val(rp, rt) - piece_sq_val(rp, rf);
    }
    if (moved == 6) b[67] = to;
    else if (moved == 14) b[68] = to;
    int ncas = cas & (int)castle_mask(fr) & (int)castle_mask(to);
    int nep = ((moved & 7) == 1 && to - fr == 16) ? (fr + 8)
            : ((moved & 7) == 1 && to - fr == -16) ? (fr - 8) : -1;
    h ^= ZOB[1024 + ncas] ^ ZOB[1040 + ((nep >= 0) ? (nep & 7) : 8)];
    b[64] = 1 - side;
    b[65] = ncas;
    b[66] = nep;
    b[69] = h;
    b[70] = ev;
    return u;
}

static void unmake_move(int64_t *b, int mv, Undo u) {
    int fr = mv & 63, to = (mv >> 6) & 63, pr = (mv >> 12) & 7, fl = (mv >> 15) & 3;
    int side = 1 - (int)b[64];
    b[fr] = (pr != 0) ? (side * 8 + 1) : b[to];
    b[to] = u.meta & 15;
    if (fl == 1) {
        int csq = (side == 0) ? (to - 8) : (to + 8);
        b[csq] = (1 - side) * 8 + 1;
    } else if (fl == 2) {
        int rf = (to == 6) ? 7 : (to == 2) ? 0 : (to == 62) ? 63 : 56;
        int rt = (to == 6) ? 5 : (to == 2) ? 3 : (to == 62) ? 61 : 59;
        b[rf] = b[rt];
        b[rt] = 0;
    }
    b[64] = side;
    b[65] = (u.meta >> 4) & 15;
    b[66] = ((u.meta >> 8) & 127) - 1;
    b[67] = (u.meta >> 15) & 63;
    b[68] = (u.meta >> 21) & 63;
    b[69] = u.hash;
    b[70] = u.ev;
}

static int eval_board(const int64_t *b) {
    return (b[64] == 0) ? (int)b[70] : (int)(-b[70]);
}

static int move_order_score(const int64_t *b, int mv, int tt_mv, int k1, int k2) {
    if (tt_mv != 0 && mv == tt_mv) return 1000000;
    int fr = mv & 63, to = (mv >> 6) & 63, pr = (mv >> 12) & 7, fl = (mv >> 15) & 3;
    int cap = (fl == 1) ? 1 : ((int)b[to] & 7);
    int s1 = (cap != 0) ? (100000 + MAT_VAL[cap] * 10 - MAT_VAL[(int)b[fr] & 7]) : 0;
    int s2 = (pr != 0) ? (s1 + 80000 + MAT_VAL[pr]) : s1;
    if (s2 != 0) return s2;
    if (k1 != 0 && mv == k1) return 50000;
    if (k2 != 0 && mv == k2) return 40000;
    return 0;
}

static void sort_moves(const int64_t *b, int *mvs, int n, int tt_mv, int k1, int k2) {
    int scs[256];
    for (int i = 0; i < n; i++) scs[i] = move_order_score(b, mvs[i], tt_mv, k1, k2);
    for (int i = 0; i < n; i++) {
        int bj = i;
        for (int j = i + 1; j < n; j++) {
            if (scs[j] > scs[bj]) bj = j;
        }
        int tm = mvs[i]; mvs[i] = mvs[bj]; mvs[bj] = tm;
        int ts = scs[i]; scs[i] = scs[bj]; scs[bj] = ts;
    }
}

static SearchRes qsearch(int64_t *b, int alpha, int beta, int qply) {
    SearchRes res = {0, 0, 1, 0};
    fnv_mix_u32(b, (uint32_t)((b[69] ^ (b[69] >> 32)) & 0xffffffffLL));
    int stand = eval_board(b);
    if (stand >= beta) {
        res.sc = beta;
        return res;
    }
    int a = (stand > alpha) ? stand : alpha;
    if (qply >= MAX_QPLY) {
        res.sc = a;
        return res;
    }
    int mvs[256];
    int n = gen_moves(b, mvs, 1);
    sort_moves(b, mvs, n, 0, 0, 0);
    int side = (int)b[64];
    for (int i = 0; i < n; i++) {
        Undo u = make_move(b, mvs[i]);
        int ksq = (int)((side == 0) ? b[67] : b[68]);
        if (!is_sq_attacked(b, ksq, 1 - side)) {
            SearchRes ch = qsearch(b, -beta, -a, qply + 1);
            int sc = -ch.sc;
            res.nd += ch.nd;
            unmake_move(b, mvs[i], u);
            if (sc >= beta) {
                res.sc = beta;
                return res;
            }
            if (sc > a) a = sc;
        } else {
            unmake_move(b, mvs[i], u);
        }
    }
    res.sc = a;
    return res;
}

static int64_t pack_tt(int mv, int flag, int depth, int sc, int ply) {
    int adj = (sc > 29000) ? (sc + ply) : (sc < -29000) ? (sc - ply) : sc;
    return (int64_t)(mv & 131071) | ((int64_t)(flag & 3) << 17) |
           ((int64_t)(depth & 63) << 19) | ((int64_t)((adj + 65536) & 262143) << 25);
}

static SearchRes alphabeta(int64_t *b, int depth, int alpha, int beta, int ply, int64_t *tk) {
    int64_t bh = b[69];
    int idx = (int)(bh & TT_MASK);
    int tt_mv = 0;
    if (bh != 0 && tk[idx * 2] == bh) {
        int64_t v = tk[idx * 2 + 1];
        tt_mv = (int)(v & 131071);
        int tt_fl = (int)((v >> 17) & 3);
        int tt_dp = (int)((v >> 19) & 63);
        int raw = (int)((v >> 25) & 262143) - 65536;
        int tt_sc = (raw > 29000) ? (raw - ply) : (raw < -29000) ? (raw + ply) : raw;
        if (tt_dp >= depth && ply > 0 &&
            (tt_fl == 1 || (tt_fl == 2 && tt_sc >= beta) || (tt_fl == 3 && tt_sc <= alpha))) {
            fnv_mix_u32(b, (uint32_t)((bh ^ (bh >> 32)) & 0xffffffffLL));
            SearchRes hit = {tt_sc, tt_mv, 1, 1};
            return hit;
        }
    }
    if (depth <= 0) {
        return qsearch(b, alpha, beta, 0);
    }
    fnv_mix_u32(b, (uint32_t)((bh ^ (bh >> 32)) & 0xffffffffLL));
    SearchRes res = {0, 0, 1, 0};
    int k1 = (ply < MAX_PLY) ? (int)tk[KL_BASE + ply * 2] : 0;
    int k2 = (ply < MAX_PLY) ? (int)tk[KL_BASE + ply * 2 + 1] : 0;
    int mvs[256];
    int n = gen_moves(b, mvs, 0);
    sort_moves(b, mvs, n, tt_mv, k1, k2);
    int side = (int)b[64], legal = 0, best_sc = -100000, best_mv = 0, a = alpha;
    for (int i = 0; i < n; i++) {
        int mv = mvs[i];
        int is_q = (((mv >> 12) & 7) == 0) && (((mv >> 15) & 3) != 1) && (b[(mv >> 6) & 63] == 0);
        Undo u = make_move(b, mv);
        int ksq = (int)((side == 0) ? b[67] : b[68]);
        if (!is_sq_attacked(b, ksq, 1 - side)) {
            legal++;
            SearchRes ch = alphabeta(b, depth - 1, -beta, -a, ply + 1, tk);
            int sc = -ch.sc;
            res.nd += ch.nd;
            res.ht += ch.ht;
            if (sc > best_sc) {
                best_sc = sc;
                best_mv = mv;
                if (sc > a) a = sc;
            }
            unmake_move(b, mv, u);
            if (a >= beta) {
                if (is_q && ply < MAX_PLY && mv != tk[KL_BASE + ply * 2]) {
                    tk[KL_BASE + ply * 2 + 1] = tk[KL_BASE + ply * 2];
                    tk[KL_BASE + ply * 2] = mv;
                }
                break;
            }
        } else {
            unmake_move(b, mv, u);
        }
    }
    if (legal == 0) {
        int ksq = (int)((side == 0) ? b[67] : b[68]);
        res.sc = is_sq_attacked(b, ksq, 1 - side) ? (-30000 + ply) : 0;
        return res;
    }
    int flag = (best_sc <= alpha) ? 3 : (best_sc >= beta) ? 2 : 1;
    tk[idx * 2] = bh;
    tk[idx * 2 + 1] = pack_tt(best_mv, flag, depth, best_sc, ply);
    res.sc = best_sc;
    res.mv = best_mv;
    fnv_mix_u32(b, (uint32_t)best_mv);
    return res;
}

static SearchRes search_pos(const char *fen, int max_d, int64_t *hi, int64_t *lo) {
    int64_t b[73];
    int64_t tk[KL_BASE + MAX_PLY * 2];
    load_fen(b, fen, *hi, *lo);
    for (int i = 0; i < KL_BASE + MAX_PLY * 2; i++) tk[i] = 0;
    SearchRes acc = {0, 0, 0, 0};
    for (int d = 1; d <= max_d; d++) {
        SearchRes r = alphabeta(b, d, -50000, 50000, 0, tk);
        acc.sc = r.sc;
        acc.mv = r.mv;
        acc.nd += r.nd;
        acc.ht += r.ht;
    }
    *hi = b[71];
    *lo = b[72];
    return acc;
}

static void move_to_uci(int mv, char out[8]) {
    int fr = mv & 63, to = (mv >> 6) & 63, pr = (mv >> 12) & 7;
    out[0] = (char)('a' + (fr & 7));
    out[1] = (char)('1' + (fr >> 3));
    out[2] = (char)('a' + (to & 7));
    out[3] = (char)('1' + (to >> 3));
    if (pr == 5) { out[4] = 'q'; out[5] = '\0'; }
    else if (pr == 4) { out[4] = 'r'; out[5] = '\0'; }
    else if (pr == 3) { out[4] = 'b'; out[5] = '\0'; }
    else if (pr == 2) { out[4] = 'n'; out[5] = '\0'; }
    else { out[4] = '\0'; }
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || s[0] == '\0') return def_val;
    int acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9') return def_val;
        acc = acc * 10 + (s[i] - '0');
    }
    return (acc > 0) ? acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    zobrist_init();
    const char *f_p0 = "r3k2r/p1ppqpb1/bn2pnp1/3PN3/1p2P3/2N2Q1p/PPPBBPPP/R3K2R w KQkq - 0 1";
    const char *f_p1 = "r3k2r/Pppp1ppp/1b3nbN/nP6/BBP1P3/q4N2/Pp1P2PP/R2Q1RK1 w kq - 0 1";
    const char *f_m1 = "5rk1/5Npp/8/8/8/1Q6/8/7K w - - 0 1";
    const char *f_m2 = "r5k1/2qb1ppp/8/8/8/4Q3/4R3/4R1K1 w - - 0 1";
    const char *f_p4 = "r1bq1rk1/ppp2ppp/2np1n2/2b1p3/2B1P3/2NP1N2/PPP2PPP/R1BQ1RK1 w - - 0 6";
    int mid_d = (scale >= 8) ? 4 : 3;
    int64_t hi = 3421674724LL, lo = 2216829733LL;
    SearchRes r0 = search_pos(f_p0, mid_d, &hi, &lo);
    SearchRes r1 = search_pos(f_p1, mid_d, &hi, &lo);
    SearchRes rm1 = search_pos(f_m1, 6, &hi, &lo);
    SearchRes rm2 = (scale >= 8) ? search_pos(f_m2, 6, &hi, &lo) : (SearchRes){0, 0, 0, 0};
    SearchRes r4 = (scale >= 8) ? search_pos(f_p4, 4, &hi, &lo) : (SearchRes){0, 0, 0, 0};
    int ok = (rm1.sc == 29995 && rm1.mv == enc_mv(53, 47, 0, 0)) &&
             (scale < 8 || (rm2.sc == 29995 && rm2.mv == enc_mv(20, 60, 0, 0)));
    char u0[8], u1[8], um1[8], um2[8];
    move_to_uci(r0.mv, u0);
    move_to_uci(r1.mv, u1);
    move_to_uci(rm1.mv, um1);
    move_to_uci(rm2.mv, um2);
    int64_t tn = r0.nd + r1.nd + rm1.nd + rm2.nd + r4.nd;
    int64_t th = r0.ht + r1.ht + rm1.ht + rm2.ht + r4.ht;
    printf("bench=chess_alphabeta scale=%d mid_depth=%d mate_depth=6 check=%s\n",
           scale, mid_d, ok ? "PASS" : "FAIL");
    printf("p0_best=%s(%d) p0_score=%d p0_nodes=%lld p0_tthits=%lld\n",
           u0, r0.mv, r0.sc, (long long)r0.nd, (long long)r0.ht);
    printf("p1_best=%s(%d) p1_score=%d p1_nodes=%lld p1_tthits=%lld\n",
           u1, r1.mv, r1.sc, (long long)r1.nd, (long long)r1.ht);
    printf("m1_best=%s(%d) m1_score=%d m1_nodes=%lld m1_tthits=%lld\n",
           um1, rm1.mv, rm1.sc, (long long)rm1.nd, (long long)rm1.ht);
    if (scale >= 8) {
        printf("m2_best=%s(%d) m2_score=%d m2_nodes=%lld m2_tthits=%lld\n",
               um2, rm2.mv, rm2.sc, (long long)rm2.nd, (long long)rm2.ht);
    }
    printf("total_nodes=%lld total_tthits=%lld fnv1a64=%08x%08x\n",
           (long long)tn, (long long)th, (unsigned)hi, (unsigned)lo);
    return ok ? 0 : 1;
}
