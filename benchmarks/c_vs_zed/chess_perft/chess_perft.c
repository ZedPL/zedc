#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

/* Board array layout (70 int64_t slots, mirrored identically in chess_perft.zed):
 *   b[0..63] : squares a1=0 .. h8=63 (0=empty, 1..6=W P,N,B,R,Q,K, 9..14=B P,N,B,R,Q,K)
 *   b[64]    : side to move (0=White, 1=Black)
 *   b[65]    : castling rights (1=WK, 2=WQ, 4=BK, 8=BQ)
 *   b[66]    : en passant target square (0..63, or -1 if none)
 *   b[67]    : white king square
 *   b[68]    : black king square
 *   b[69]    : 63-bit positive Zobrist hash
 */

typedef struct {
    int64_t meta;
    int64_t hash;
} Undo;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Fnv64;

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

static Fnv64 fnv_mix_u32(Fnv64 h, uint32_t v) {
    for (int k = 0; k < 4; k++) {
        uint32_t byte = (v >> (k * 8)) & 0xffu;
        uint64_t lo1 = (uint64_t)(h.lo ^ byte);
        uint64_t tlo = lo1 * 435u;
        uint32_t nlo = (uint32_t)(tlo & 0xffffffffu);
        uint32_t car = (uint32_t)(tlo >> 32);
        uint64_t nhi = ((uint64_t)h.hi * 435u + lo1 * 256u + (uint64_t)car) & 0xffffffffu;
        h.hi = (uint32_t)nhi;
        h.lo = nlo;
    }
    return h;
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

static void compute_hash(int64_t *b) {
    int64_t h = 0;
    for (int sq = 0; sq < 64; sq++) {
        int p = (int)b[sq];
        if (p != 0) h ^= ZOB[p * 64 + sq];
    }
    h ^= ZOB[1024 + (int)b[65]];
    int epf = (b[66] >= 0) ? ((int)b[66] & 7) : 8;
    h ^= ZOB[1040 + epf];
    if (b[64] == 1) h ^= ZOB[1049];
    b[69] = h;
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

static void load_fen(int64_t *b, const char *fen) {
    for (int i = 0; i < 70; i++) b[i] = 0;
    b[66] = -1;
    int r = 7, f = 0, i = 0;
    while (fen[i] != '\0' && fen[i] != ' ') {
        char ch = fen[i++];
        if (ch == '/') { r--; f = 0; }
        else if (ch >= '1' && ch <= '8') f += (ch - '0');
        else {
            int p = char_to_piece(ch);
            int sq = r * 8 + f;
            b[sq] = p;
            if (p == 6) b[67] = sq;
            if (p == 14) b[68] = sq;
            f++;
        }
    }
    if (fen[i] == ' ') i++;
    b[64] = (fen[i] == 'b') ? 1 : 0;
    while (fen[i] != '\0' && fen[i] != ' ') i++;
    if (fen[i] == ' ') i++;
    int64_t castle = 0;
    while (fen[i] != '\0' && fen[i] != ' ') {
        if (fen[i] == 'K') castle |= 1;
        else if (fen[i] == 'Q') castle |= 2;
        else if (fen[i] == 'k') castle |= 4;
        else if (fen[i] == 'q') castle |= 8;
        i++;
    }
    b[65] = castle;
    if (fen[i] == ' ') i++;
    if (fen[i] >= 'a' && fen[i] <= 'h' && fen[i + 1] >= '1' && fen[i + 1] <= '8') {
        b[66] = (fen[i + 1] - '1') * 8 + (fen[i] - 'a');
    }
    compute_hash(b);
}

static int is_sq_attacked(const int64_t *b, int sq, int by_side) {
    int r = sq >> 3, f = sq & 7;
    if (by_side == 0) {
        if (r > 0 && ((f > 0 && b[sq - 9] == 1) || (f < 7 && b[sq - 7] == 1))) return 1;
    } else {
        if (r < 7 && ((f > 0 && b[sq + 7] == 9) || (f < 7 && b[sq + 9] == 9))) return 1;
    }
    int ksq = (int)((by_side == 0) ? b[67] : b[68]);
    int drk = (ksq >> 3) - r, dfk = (ksq & 7) - f;
    if (drk >= -1 && drk <= 1 && dfk >= -1 && dfk <= 1) return 1;
    int kn = by_side * 8 + 2, bi = by_side * 8 + 3, rk = by_side * 8 + 4, qu = by_side * 8 + 5;
    for (int d = 0; d < 16; d++) {
        int nr = r + DR[d], nf = f + DF[d];
        if (d >= 8) {
            if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8 && b[nr * 8 + nf] == kn) return 1;
        } else {
            int tgt = (d < 4) ? bi : rk;
            while (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
                int p = (int)b[nr * 8 + nf];
                if (p != 0) {
                    if (p == tgt || p == qu) return 1;
                    break;
                }
                nr += DR[d];
                nf += DF[d];
            }
        }
    }
    return 0;
}

static int enc_move(int from, int to, int promo, int flag) {
    return from | (to << 6) | (promo << 12) | (flag << 15);
}

static int gen_dir(const int64_t *b, int *mvs, int n, int sq, int d0, int d1, int slide, int opp) {
    int r = sq >> 3, f = sq & 7;
    for (int d = d0; d < d1; d++) {
        int nr = r + DR[d], nf = f + DF[d];
        while (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
            int to = nr * 8 + nf;
            int tp = (int)b[to];
            if (tp == 0) {
                mvs[n++] = enc_move(sq, to, 0, 0);
                if (!slide) break;
                nr += DR[d];
                nf += DF[d];
            } else {
                if ((tp >> 3) == opp) mvs[n++] = enc_move(sq, to, 0, 0);
                break;
            }
        }
    }
    return n;
}

static int try_cas(const int64_t *b, int *mvs, int n, int k, int to, int opp) {
    int st = (to > k) ? 1 : -1;
    int s1 = k + st;
    int rs = (to > k) ? (k + 3) : (k - 4);
    int x = (to > k) ? -1 : (k - 3);
    int rp = (opp == 1) ? 4 : 12;
    if (b[s1] == 0 && b[to] == 0 && (x < 0 || b[x] == 0) && b[rs] == rp &&
        !is_sq_attacked(b, k, opp) && !is_sq_attacked(b, s1, opp) && !is_sq_attacked(b, to, opp)) {
        mvs[n++] = enc_move(k, to, 0, 2);
    }
    return n;
}

static int gen_moves(const int64_t *b, int *mvs) {
    int n = 0;
    int side = (int)b[64], cas = (int)b[65], ep = (int)b[66], opp = 1 - side;
    for (int sq = 0; sq < 64; sq++) {
        int p = (int)b[sq];
        if (p == 0 || (p >> 3) != side) continue;
        int pt = p & 7, r = sq >> 3, f = sq & 7;
        if (pt == 1) {
            int dir = (side == 0) ? 8 : -8;
            int sr = (side == 0) ? 1 : 6, pr = (side == 0) ? 6 : 1;
            int to = sq + dir;
            if (b[to] == 0) {
                if (r == pr) {
                    for (int q = 5; q >= 2; q--) mvs[n++] = enc_move(sq, to, q, 0);
                } else {
                    mvs[n++] = enc_move(sq, to, 0, 0);
                    if (r == sr && b[to + dir] == 0) mvs[n++] = enc_move(sq, to + dir, 0, 0);
                }
            }
            for (int df = -1; df <= 1; df += 2) {
                if (f + df < 0 || f + df > 7) continue;
                int cto = to + df, cp = (int)b[cto];
                if (cp != 0 && (cp >> 3) == opp) {
                    if (r == pr) {
                        for (int q = 5; q >= 2; q--) mvs[n++] = enc_move(sq, cto, q, 0);
                    } else mvs[n++] = enc_move(sq, cto, 0, 0);
                } else if (cto == ep) mvs[n++] = enc_move(sq, cto, 0, 1);
            }
        } else if (pt == 2) {
            n = gen_dir(b, mvs, n, sq, 8, 16, 0, opp);
        } else if (pt == 6) {
            n = gen_dir(b, mvs, n, sq, 0, 8, 0, opp);
            if (side == 0 && sq == 4) {
                if (cas & 1) n = try_cas(b, mvs, n, 4, 6, 1);
                if (cas & 2) n = try_cas(b, mvs, n, 4, 2, 1);
            } else if (side == 1 && sq == 60) {
                if (cas & 4) n = try_cas(b, mvs, n, 60, 62, 0);
                if (cas & 8) n = try_cas(b, mvs, n, 60, 58, 0);
            }
        } else {
            n = gen_dir(b, mvs, n, sq, (pt == 4) ? 4 : 0, (pt == 3) ? 4 : 8, 1, opp);
        }
    }
    return n;
}

static Undo make_move(int64_t *b, int mv) {
    int fr = mv & 63, to = (mv >> 6) & 63, pr = (mv >> 12) & 7, fl = (mv >> 15) & 3;
    int side = (int)b[64], cas = (int)b[65], ep = (int)b[66];
    int moved = (int)b[fr], cap = (int)b[to];
    int64_t h = b[69];
    Undo u;
    u.meta = (int64_t)cap | ((int64_t)cas << 4) | ((int64_t)(ep + 1) << 8) |
             (b[67] << 15) | (b[68] << 21);
    u.hash = h;

    h ^= ZOB[1024 + cas] ^ ZOB[1040 + ((ep >= 0) ? (ep & 7) : 8)] ^ ZOB[1049];
    h ^= ZOB[moved * 64 + fr];
    if (cap != 0) h ^= ZOB[cap * 64 + to];
    int placed = (pr != 0) ? (side * 8 + pr) : moved;
    b[fr] = 0;
    b[to] = placed;
    h ^= ZOB[placed * 64 + to];

    if (fl == 1) {
        int csq = (side == 0) ? (to - 8) : (to + 8);
        h ^= ZOB[(int)b[csq] * 64 + csq];
        b[csq] = 0;
    } else if (fl == 2) {
        int rf = (to == 6) ? 7 : (to == 2) ? 0 : (to == 62) ? 63 : 56;
        int rt = (to == 6) ? 5 : (to == 2) ? 3 : (to == 62) ? 61 : 59;
        int rp = (int)b[rf];
        b[rf] = 0;
        b[rt] = rp;
        h ^= ZOB[rp * 64 + rf] ^ ZOB[rp * 64 + rt];
    }

    if (moved == 6) b[67] = to;
    if (moved == 14) b[68] = to;
    int ncas = (int)(cas & castle_mask(fr) & castle_mask(to));
    int nep = ((moved & 7) == 1 && to - fr == 16) ? (fr + 8)
            : ((moved & 7) == 1 && to - fr == -16) ? (fr - 8) : -1;
    h ^= ZOB[1024 + ncas] ^ ZOB[1040 + ((nep >= 0) ? (nep & 7) : 8)];
    b[64] = 1 - side;
    b[65] = ncas;
    b[66] = nep;
    b[69] = h;
    return u;
}

static void unmake_move(int64_t *b, int mv, Undo u) {
    int fr = mv & 63, to = (mv >> 6) & 63, pr = (mv >> 12) & 7, fl = (mv >> 15) & 3;
    int side = 1 - (int)b[64];
    b[fr] = (pr != 0) ? (side * 8 + 1) : b[to];
    b[to] = u.meta & 15;
    if (fl == 1) {
        b[(side == 0) ? (to - 8) : (to + 8)] = (1 - side) * 8 + 1;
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
}

static int64_t perft(int64_t *b, int depth) {
    if (depth == 0) return 1;
    int mvs[256];
    int n = gen_moves(b, mvs);
    int64_t nodes = 0;
    int side = (int)b[64];
    for (int i = 0; i < n; i++) {
        Undo u = make_move(b, mvs[i]);
        int ksq = (int)((side == 0) ? b[67] : b[68]);
        if (!is_sq_attacked(b, ksq, 1 - side)) {
            nodes += (depth == 1) ? 1 : perft(b, depth - 1);
        }
        unmake_move(b, mvs[i], u);
    }
    return nodes;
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

static int eval_board(const int64_t *b) {
    int score = 0;
    for (int sq = 0; sq < 64; sq++) {
        int p = (int)b[sq];
        if (p == 0) continue;
        int c = p >> 3, pt = p & 7;
        int r = (c == 0) ? (sq >> 3) : (7 - (sq >> 3));
        int v = MAT_VAL[pt] + pst_bonus(pt, r, sq & 7);
        score += (c == 0) ? v : -v;
    }
    return (b[64] == 0) ? score : -score;
}

static int move_order_score(const int64_t *b, int mv) {
    int fr = mv & 63, to = (mv >> 6) & 63, pr = (mv >> 12) & 7, fl = (mv >> 15) & 3;
    int cap = (fl == 1) ? 1 : ((int)b[to] & 7);
    int sc = (cap != 0) ? (10000 + MAT_VAL[cap] * 10 - MAT_VAL[(int)b[fr] & 7]) : 0;
    return (pr != 0) ? (sc + 8000 + MAT_VAL[pr]) : sc;
}

typedef struct {
    int score;
    int best_mv;
    int64_t nodes;
    Fnv64 chk;
} SearchRes;

static SearchRes alphabeta(int64_t *b, int depth, int alpha, int beta, int ply, Fnv64 chk) {
    SearchRes res;
    res.best_mv = 0;
    res.nodes = 1;
    uint32_t hmix = (uint32_t)((b[69] ^ (b[69] >> 32)) & 0xffffffffLL);
    res.chk = fnv_mix_u32(chk, hmix);
    if (depth == 0) {
        res.score = eval_board(b);
        return res;
    }
    int mvs[256], scs[256];
    int n = gen_moves(b, mvs);
    for (int i = 0; i < n; i++) scs[i] = move_order_score(b, mvs[i]);
    for (int i = 0; i < n; i++) {
        int bj = i;
        for (int j = i + 1; j < n; j++) {
            if (scs[j] > scs[bj]) bj = j;
        }
        int tm = mvs[i]; mvs[i] = mvs[bj]; mvs[bj] = tm;
        int ts = scs[i]; scs[i] = scs[bj]; scs[bj] = ts;
    }
    int side = (int)b[64], legal = 0, best_sc = -100000, best_mv = 0, a = alpha;
    for (int i = 0; i < n; i++) {
        Undo u = make_move(b, mvs[i]);
        int ksq = (int)((side == 0) ? b[67] : b[68]);
        if (!is_sq_attacked(b, ksq, 1 - side)) {
            legal++;
            SearchRes child = alphabeta(b, depth - 1, -beta, -a, ply + 1, res.chk);
            int sc = -child.score;
            res.nodes += child.nodes;
            res.chk = child.chk;
            if (sc > best_sc) {
                best_sc = sc;
                best_mv = mvs[i];
                if (sc > a) a = sc;
            }
            unmake_move(b, mvs[i], u);
            if (a >= beta) break;
        } else {
            unmake_move(b, mvs[i], u);
        }
    }
    if (legal == 0) {
        int ksq = (int)((side == 0) ? b[67] : b[68]);
        res.score = is_sq_attacked(b, ksq, 1 - side) ? (-30000 + ply) : 0;
        return res;
    }
    res.score = best_sc;
    res.best_mv = best_mv;
    res.chk = fnv_mix_u32(res.chk, (uint32_t)best_mv);
    return res;
}

static void move_to_uci(int mv, char *out) {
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

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        int v = atoi(argv[1]);
        if (v > 0) scale = v;
    }
    zobrist_init();
    const char *f_std = "rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR w KQkq - 0 1";
    const char *f_kp = "r3k2r/p1ppqpb1/bn2pnp1/3PN3/1p2P3/2N2Q1p/PPPBBPPP/R3K2R w KQkq - 0 1";
    int64_t b[70];
    Fnv64 chk = {3421674724u, 2216829733u};
    int ab_d = (scale >= 8) ? 4 : 3;
    int ok = 1;

    load_fen(b, f_std);
    int64_t std_p4 = perft(b, 4);
    if (std_p4 != 197281) ok = 0;
    chk = fnv_mix_u32(chk, (uint32_t)std_p4);

    load_fen(b, f_kp);
    int64_t kp_p = perft(b, (scale >= 8) ? 4 : 3);
    if (scale >= 8 ? (kp_p != 4085603) : (kp_p != 97862)) ok = 0;
    chk = fnv_mix_u32(chk, (uint32_t)kp_p);

    int64_t ex_p4 = 0;
    if (scale >= 8) {
        load_fen(b, "8/2p5/3p4/KP5r/1R3p1k/8/4P1P1/8 w - - 0 1");
        int64_t n3 = perft(b, 4);
        load_fen(b, "r3k2r/Pppp1ppp/1b3nbN/nP6/BBP1P3/q4N2/Pp1P2PP/R2Q1RK1 w kq - 0 1");
        int64_t n4 = perft(b, 4);
        load_fen(b, "rnbq1k1r/pp1Pbppp/2p5/8/2B5/8/PPP1NnPP/RNBQK2R w KQ - 1 8");
        int64_t n5 = perft(b, 4);
        if (n3 != 43238 || n4 != 422333 || n5 != 2103487) ok = 0;
        ex_p4 = n3 + n4 + n5;
        chk = fnv_mix_u32(fnv_mix_u32(fnv_mix_u32(chk, (uint32_t)n3), (uint32_t)n4), (uint32_t)n5);
    }

    load_fen(b, f_std);
    SearchRes ab_std = alphabeta(b, ab_d, -50000, 50000, 0, chk);
    load_fen(b, f_kp);
    SearchRes ab_kp = alphabeta(b, ab_d, -50000, 50000, 0, ab_std.chk);

    char uci_std[8], uci_kp[8];
    move_to_uci(ab_std.best_mv, uci_std);
    move_to_uci(ab_kp.best_mv, uci_kp);

    printf("bench=chess_perft scale=%d std_p4=%lld kp_p=%lld total_perft=%lld check=%s\n",
           scale, (long long)std_p4, (long long)kp_p, (long long)(std_p4 + kp_p + ex_p4),
           ok ? "PASS" : "FAIL");
    printf("ab_depth=%d std_best=%s(%d) std_score=%d kp_best=%s(%d) kp_score=%d ab_nodes=%lld\n",
           ab_d, uci_std, ab_std.best_mv, ab_std.score,
           uci_kp, ab_kp.best_mv, ab_kp.score, (long long)(ab_std.nodes + ab_kp.nodes));
    printf("fnv1a64=%08x%08x\n", ab_kp.chk.hi, ab_kp.chk.lo);
    return ok ? 0 : 1;
}
