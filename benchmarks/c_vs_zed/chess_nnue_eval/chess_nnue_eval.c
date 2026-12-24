// Deterministic Chess Alpha-Beta + Quiescence Search with Incremental int16 NNUE
// Dual-Perspective Accumulator Updates (768 -> 32x2 = 64 -> 32 -> 1 Quantized Network).

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    NNUE_FEATS = 768,
    NNUE_HALF = 32,
    NNUE_IN = 64,
    NNUE_H1 = 32,
    TT_SIZE = 4096,
    TT_MASK = 4095,
    MAX_PLY = 32,
    MAX_QPLY = 5,
    MATE_SCORE = 30000,
    INF_SCORE = 50000
};

static const int DR[16] = {-1, -1, 1, 1, -1, 1, 0, 0, -2, -2, -1, -1, 1, 1, 2, 2};
static const int DF[16] = {-1, 1, -1, 1, 0, 0, -1, 1, -1, 1, -2, 2, -2, 2, -1, 1};
static const int MAT[7] = {0, 100, 320, 330, 500, 900, 20000};
static const int MAT_W[7] = {0, 10, 32, 33, 50, 90, 0};

typedef struct {
    int16_t ft_w[NNUE_FEATS * NNUE_HALF];
    int16_t ft_b[NNUE_HALF];
    int16_t fc1_w[NNUE_H1 * NNUE_IN];
    int16_t fc1_b[NNUE_H1];
    int16_t fc2_w[NNUE_H1];
    int16_t fc2_b;
} NnueNet;

typedef struct {
    int sq[64];
    int side;
    int castle;
    int ep;
    int ksq[2];
    uint64_t hash;
    int16_t acc[NNUE_IN];
    int64_t acc_updates;
    int64_t nnue_evals;
    int64_t qnodes;
    uint32_t fnv_hi;
    uint32_t fnv_lo;
} Board;

typedef struct {
    uint64_t key[TT_SIZE];
    uint64_t val[TT_SIZE];
    int killer[MAX_PLY][2];
} SearchTables;

typedef struct {
    int score;
    int move;
    int64_t nodes;
    int64_t tthits;
    int acc_ok;
} SearchRes;

static uint32_t xs32(uint32_t s) {
    s ^= (s << 13);
    s ^= (s >> 17);
    s ^= (s << 5);
    return s;
}

static void zobrist_init(uint64_t z[1050]) {
    uint32_t s = 2654435769u;
    for (int i = 0; i < 1050; i++) {
        uint32_t s1 = xs32(s);
        uint32_t s2 = xs32(s1);
        z[i] = ((uint64_t)(s1 & 0x7fffffffu) << 32) | (uint64_t)s2;
        s = s2;
    }
}

static void nnue_init(NnueNet *net) {
    uint32_t s = 1357924681u;
    for (int f = 0; f < NNUE_FEATS; f++) {
        int pi = f / 64;
        int sq = f & 63;
        int c = (pi < 6) ? 0 : 1;
        int pt = (pi % 6) + 1;
        int r = sq >> 3;
        int fl = sq & 7;
        int cf = (fl <= 3) ? fl : 7 - fl;
        int cr = (r <= 3) ? r : 7 - r;
        int pst = (pt == 1) ? r : ((pt == 2 || pt == 3) ? (cr + cf) : 0);
        int base = MAT_W[pt] + pst;
        int sgn = (c == 0) ? 1 : -1;
        for (int j = 0; j < NNUE_HALF; j++) {
            s = xs32(s);
            int rnd = (int)(s & 31u) - 16;
            int w = (j < 8) ? (sgn * base + rnd) : rnd;
            net->ft_w[f * NNUE_HALF + j] = (int16_t)w;
        }
    }
    for (int j = 0; j < NNUE_HALF; j++) {
        s = xs32(s);
        net->ft_b[j] = (int16_t)((int)(s & 31u) - 16);
    }
    for (int o = 0; o < NNUE_H1; o++) {
        for (int i = 0; i < NNUE_IN; i++) {
            s = xs32(s);
            int rnd = (int)(s & 31u) - 16;
            int w = rnd;
            if (o < 8 && i < 8 && o == i) {
                w = 48 + rnd;
            } else if (o < 8 && i >= 32 && i < 40 && o == i - 32) {
                w = -48 + rnd;
            }
            net->fc1_w[o * NNUE_IN + i] = (int16_t)w;
        }
    }
    for (int o = 0; o < NNUE_H1; o++) {
        s = xs32(s);
        net->fc1_b[o] = (int16_t)((int)(s & 63u) - 32);
    }
    for (int o = 0; o < NNUE_H1; o++) {
        s = xs32(s);
        int rnd = (int)(s & 31u) - 16;
        net->fc2_w[o] = (int16_t)((o < 8) ? (40 + rnd) : rnd);
    }
    s = xs32(s);
    net->fc2_b = (int16_t)((int)(s & 31u) - 16);
}

static void fnv_mix(Board *b, uint32_t v) {
    uint64_t hi = b->fnv_hi;
    uint64_t lo = b->fnv_lo;
    for (int k = 0; k < 4; k++) {
        uint64_t lo1 = lo ^ ((v >> (k * 8)) & 255u);
        uint64_t tlo = lo1 * 435u;
        hi = (hi * 435u + lo1 * 256u + (tlo >> 32)) & 0xffffffffu;
        lo = tlo & 0xffffffffu;
    }
    b->fnv_hi = (uint32_t)hi;
    b->fnv_lo = (uint32_t)lo;
}

static inline int emv(int fr, int to, int pr, int fl) {
    return fr | (to << 6) | (pr << 12) | (fl << 15);
}

static int cmask(int q) {
    if (q == 0) return 13;
    if (q == 4) return 12;
    if (q == 7) return 14;
    if (q == 56) return 7;
    if (q == 60) return 3;
    if (q == 63) return 11;
    return 15;
}

static void nnue_upd(Board *b, const NnueNet *net, int p, int sq, int dir) {
    if (p == 0) return;
    int c = p >> 3;
    int pt = p & 7;
    int fw = (c * 6 + pt - 1) * 64 + sq;
    int fb = ((1 - c) * 6 + pt - 1) * 64 + (sq ^ 56);
    const int16_t *ww = &net->ft_w[fw * NNUE_HALF];
    const int16_t *wb = &net->ft_w[fb * NNUE_HALF];
    for (int j = 0; j < NNUE_HALF; j++) {
        b->acc[j] = (int16_t)(b->acc[j] + dir * ww[j]);
        b->acc[NNUE_HALF + j] = (int16_t)(b->acc[NNUE_HALF + j] + dir * wb[j]);
    }
    b->acc_updates++;
}

static void nnue_refresh(Board *b, const NnueNet *net) {
    for (int j = 0; j < NNUE_HALF; j++) {
        b->acc[j] = net->ft_b[j];
        b->acc[NNUE_HALF + j] = net->ft_b[j];
    }
    for (int sq = 0; sq < 64; sq++) {
        if (b->sq[sq] != 0) {
            nnue_upd(b, net, b->sq[sq], sq, 1);
        }
    }
}

static int nnue_verify(const Board *b, const NnueNet *net) {
    int16_t ref[NNUE_IN];
    for (int j = 0; j < NNUE_HALF; j++) {
        ref[j] = net->ft_b[j];
        ref[NNUE_HALF + j] = net->ft_b[j];
    }
    for (int sq = 0; sq < 64; sq++) {
        int p = b->sq[sq];
        if (p != 0) {
            int c = p >> 3;
            int pt = p & 7;
            int fw = (c * 6 + pt - 1) * 64 + sq;
            int fb = ((1 - c) * 6 + pt - 1) * 64 + (sq ^ 56);
            for (int j = 0; j < NNUE_HALF; j++) {
                ref[j] = (int16_t)(ref[j] + net->ft_w[fw * NNUE_HALF + j]);
                ref[NNUE_HALF + j] = (int16_t)(ref[NNUE_HALF + j] + net->ft_w[fb * NNUE_HALF + j]);
            }
        }
    }
    for (int j = 0; j < NNUE_IN; j++) {
        if (ref[j] != b->acc[j]) return 0;
    }
    return 1;
}

static int nnue_eval(Board *b, const NnueNet *net) {
    b->nnue_evals++;
    int o0 = (b->side == 0) ? 0 : NNUE_HALF;
    int o1 = (b->side == 0) ? NNUE_HALF : 0;
    int out = (int)net->fc2_b;
    for (int o = 0; o < NNUE_H1; o++) {
        const int16_t *row = &net->fc1_w[o * NNUE_IN];
        int sum = (int)net->fc1_b[o];
        for (int i = 0; i < NNUE_HALF; i++) {
            int v0 = (int)b->acc[o0 + i];
            if (v0 < 0) v0 = 0;
            else if (v0 > 127) v0 = 127;
            int v1 = (int)b->acc[o1 + i];
            if (v1 < 0) v1 = 0;
            else if (v1 > 127) v1 = 127;
            sum += v0 * (int)row[i] + v1 * (int)row[NNUE_HALF + i];
        }
        int h1 = 0;
        if (sum > 0) {
            int s6 = sum >> 6;
            h1 = (s6 > 127) ? 127 : s6;
        }
        out += h1 * (int)net->fc2_w[o];
    }
    int ev = ((out + 1048576) >> 4) - 65536;
    if (ev > 20000) ev = 20000;
    if (ev < -20000) ev = -20000;
    return ev;
}

static int ch2p(char ch) {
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

static void load_fen(Board *b, const char *fen, const uint64_t z[1050], const NnueNet *net) {
    memset(b->sq, 0, sizeof(b->sq));
    b->side = 0;
    b->castle = 0;
    b->ep = -1;
    b->ksq[0] = 0;
    b->ksq[1] = 0;
    int rk = 7, fl = 0, ph = 0, epf = -1;
    for (int i = 0; fen[i] != '\0'; i++) {
        char ch = fen[i];
        if (ch == ' ') {
            ph++;
            continue;
        }
        if (ph == 0) {
            if (ch == '/') {
                rk--;
                fl = 0;
            } else if (ch >= '1' && ch <= '8') {
                fl += ch - '0';
            } else {
                int p = ch2p(ch);
                int sq = rk * 8 + fl;
                b->sq[sq] = p;
                if (p == 6) b->ksq[0] = sq;
                else if (p == 14) b->ksq[1] = sq;
                fl++;
            }
        } else if (ph == 1) {
            if (ch == 'b') b->side = 1;
        } else if (ph == 2) {
            if (ch == 'K') b->castle |= 1;
            else if (ch == 'Q') b->castle |= 2;
            else if (ch == 'k') b->castle |= 4;
            else if (ch == 'q') b->castle |= 8;
        } else if (ph == 3) {
            if (ch >= 'a' && ch <= 'h') epf = ch - 'a';
            else if (ch >= '1' && ch <= '8' && epf >= 0) b->ep = (ch - '1') * 8 + epf;
        }
    }
    uint64_t h = 0;
    for (int sq = 0; sq < 64; sq++) {
        if (b->sq[sq] != 0) h ^= z[b->sq[sq] * 64 + sq];
    }
    h ^= z[1024 + b->castle];
    h ^= z[1040 + (b->ep >= 0 ? (b->ep & 7) : 8)];
    if (b->side == 1) h ^= z[1049];
    b->hash = h;
    nnue_refresh(b, net);
}

static int attacked(const Board *b, int sq, int by) {
    int r = sq >> 3;
    int f = sq & 7;
    if (by == 0 && r > 0) {
        if ((f > 0 && b->sq[sq - 9] == 1) || (f < 7 && b->sq[sq - 7] == 1)) return 1;
    } else if (by == 1 && r < 7) {
        if ((f > 0 && b->sq[sq + 7] == 9) || (f < 7 && b->sq[sq + 9] == 9)) return 1;
    }
    int ksq = b->ksq[by];
    int kr = (ksq >> 3) - r;
    int kf = (ksq & 7) - f;
    if (kr >= -1 && kr <= 1 && kf >= -1 && kf <= 1) return 1;
    for (int d = 0; d < 16; d++) {
        int nr = r + DR[d];
        int nf = f + DF[d];
        while (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
            int p = b->sq[nr * 8 + nf];
            if (d >= 8) {
                if (p == by * 8 + 2) return 1;
                break;
            }
            if (p != 0) {
                int sl = by * 8 + ((d < 4) ? 3 : 4);
                if (p == sl || p == by * 8 + 5) return 1;
                break;
            }
            nr += DR[d];
            nf += DF[d];
        }
    }
    return 0;
}

static void push_promos(int *mvs, int *cnt, int f, int t) {
    mvs[(*cnt)++] = emv(f, t, 5, 0);
    mvs[(*cnt)++] = emv(f, t, 4, 0);
    mvs[(*cnt)++] = emv(f, t, 3, 0);
    mvs[(*cnt)++] = emv(f, t, 2, 0);
}

static int gen_moves(const Board *b, int *mvs, int caps) {
    int cnt = 0;
    int s = b->side;
    int opp = 1 - s;
    int ks = s * 56 + 4;
    int cs = b->castle >> (s * 2);
    for (int sq = 0; sq < 64; sq++) {
        int p = b->sq[sq];
        if (p == 0 || (p >> 3) != s) continue;
        int pt = p & 7;
        if (pt == 1) {
            int r = sq >> 3;
            int dir = (s == 0) ? 8 : -8;
            int pr = (s == 0) ? 6 : 1;
            int to = sq + dir;
            if (b->sq[to] == 0) {
                if (r == pr) push_promos(mvs, &cnt, sq, to);
                else if (!caps) {
                    mvs[cnt++] = emv(sq, to, 0, 0);
                    if (r == ((s == 0) ? 1 : 6) && b->sq[to + dir] == 0) {
                        mvs[cnt++] = emv(sq, to + dir, 0, 0);
                    }
                }
            }
            for (int k = 0; k < 2; k++) {
                int ok = (k == 0 && (sq & 7) > 0) || (k == 1 && (sq & 7) < 7);
                if (!ok) continue;
                int cto = (k == 0) ? (to - 1) : (to + 1);
                int cp = b->sq[cto];
                if (cp != 0 && (cp >> 3) == opp) {
                    if (r == pr) push_promos(mvs, &cnt, sq, cto);
                    else mvs[cnt++] = emv(sq, cto, 0, 0);
                } else if (cto == b->ep) {
                    mvs[cnt++] = emv(sq, cto, 0, 1);
                }
            }
        } else {
            int d0 = 0, d1 = 8, sl = 1;
            if (pt == 2) { d0 = 8; d1 = 16; sl = 0; }
            else if (pt == 3) { d0 = 0; d1 = 4; sl = 1; }
            else if (pt == 4) { d0 = 4; d1 = 8; sl = 1; }
            else if (pt == 6) { d0 = 0; d1 = 8; sl = 0; }
            for (int d = d0; d < d1; d++) {
                int nr = (sq >> 3) + DR[d];
                int nf = (sq & 7) + DF[d];
                while (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
                    int tp = b->sq[nr * 8 + nf];
                    if ((tp == 0 && !caps) || (tp != 0 && (tp >> 3) == opp)) {
                        mvs[cnt++] = emv(sq, nr * 8 + nf, 0, 0);
                    }
                    if (tp != 0 || !sl) break;
                    nr += DR[d];
                    nf += DF[d];
                }
            }
            if (pt == 6 && !caps && sq == ks) {
                for (int ck = 0; ck < 2; ck++) {
                    int to = (ck == 0) ? (ks + 2) : (ks - 2);
                    int s1 = (ck == 0) ? (ks + 1) : (ks - 1);
                    int o1 = ((cs & (ck + 1)) != 0) && b->sq[s1] == 0 && b->sq[to] == 0;
                    int rk = ks + ((ck == 0) ? 3 : -4);
                    int ok = o1 && (ck == 0 || b->sq[ks - 3] == 0) && b->sq[rk] == s * 8 + 4;
                    if (ok && !attacked(b, ks, opp) && !attacked(b, s1, opp) && !attacked(b, to, opp)) {
                        mvs[cnt++] = emv(ks, to, 0, 2);
                    }
                }
            }
        }
    }
    return cnt;
}

static void make_mv(Board *b, int mv, const uint64_t z[1050], const NnueNet *net,
                    int *out_meta, uint64_t *out_h0) {
    int fr = mv & 63;
    int to = (mv >> 6) & 63;
    int pr = (mv >> 12) & 7;
    int fl = (mv >> 15) & 3;
    int s = b->side;
    int cas = b->castle;
    int ep = b->ep;
    uint64_t h = b->hash;
    int mp = b->sq[fr];
    int cp = b->sq[to];
    *out_meta = cp | (cas << 4) | ((ep + 1) << 8) | (b->ksq[0] << 15) | (b->ksq[1] << 21);
    *out_h0 = h;
    h ^= z[1024 + cas] ^ z[1040 + (ep >= 0 ? (ep & 7) : 8)] ^ z[1049] ^ z[mp * 64 + fr];
    int pl = (pr != 0) ? (s * 8 + pr) : mp;
    nnue_upd(b, net, mp, fr, -1);
    if (cp != 0) {
        h ^= z[cp * 64 + to];
        nnue_upd(b, net, cp, to, -1);
    }
    nnue_upd(b, net, pl, to, 1);
    b->sq[fr] = 0;
    b->sq[to] = pl;
    h ^= z[pl * 64 + to];
    if (fl == 1) {
        int csq = (s == 0) ? (to - 8) : (to + 8);
        int epp = b->sq[csq];
        b->sq[csq] = 0;
        h ^= z[epp * 64 + csq];
        nnue_upd(b, net, epp, csq, -1);
    } else if (fl == 2) {
        int rf = ((to & 7) == 6) ? (to + 1) : (to - 2);
        int rt = ((to & 7) == 6) ? (to - 1) : (to + 1);
        int rp = b->sq[rf];
        b->sq[rf] = 0;
        b->sq[rt] = rp;
        h ^= z[rp * 64 + rf] ^ z[rp * 64 + rt];
        nnue_upd(b, net, rp, rf, -1);
        nnue_upd(b, net, rp, rt, 1);
    }
    if (mp == 6) b->ksq[0] = to;
    else if (mp == 14) b->ksq[1] = to;
    int nc = cas & cmask(fr) & cmask(to);
    int ne = ((mp & 7) == 1 && (to - fr == 16 || to - fr == -16)) ? ((fr + to) >> 1) : -1;
    h ^= z[1024 + nc] ^ z[1040 + (ne >= 0 ? (ne & 7) : 8)];
    b->side = 1 - s;
    b->castle = nc;
    b->ep = ne;
    b->hash = h;
}

static void unmake_mv(Board *b, int mv, int meta, uint64_t h0, const NnueNet *net) {
    int fr = mv & 63;
    int to = (mv >> 6) & 63;
    int pr = (mv >> 12) & 7;
    int fl = (mv >> 15) & 3;
    int s = 1 - b->side;
    int pl = b->sq[to];
    int mp = (pr != 0) ? (s * 8 + 1) : pl;
    int cp = meta & 15;
    nnue_upd(b, net, pl, to, -1);
    nnue_upd(b, net, mp, fr, 1);
    if (cp != 0) nnue_upd(b, net, cp, to, 1);
    b->sq[fr] = mp;
    b->sq[to] = cp;
    if (fl == 1) {
        int csq = (s == 0) ? (to - 8) : (to + 8);
        int epp = (1 - s) * 8 + 1;
        b->sq[csq] = epp;
        nnue_upd(b, net, epp, csq, 1);
    } else if (fl == 2) {
        int rf = ((to & 7) == 6) ? (to + 1) : (to - 2);
        int rt = ((to & 7) == 6) ? (to - 1) : (to + 1);
        int rp = b->sq[rt];
        b->sq[rf] = rp;
        b->sq[rt] = 0;
        nnue_upd(b, net, rp, rt, -1);
        nnue_upd(b, net, rp, rf, 1);
    }
    b->side = s;
    b->castle = (meta >> 4) & 15;
    b->ep = ((meta >> 8) & 127) - 1;
    b->ksq[0] = (meta >> 15) & 63;
    b->ksq[1] = (meta >> 21) & 63;
    b->hash = h0;
}

static void sort_mvs(const Board *b, int *mvs, int cnt, int tm, int k1, int k2) {
    int scs[256];
    for (int i = 0; i < cnt; i++) {
        int mv = mvs[i];
        if (tm != 0 && mv == tm) {
            scs[i] = 1000000;
        } else {
            int pr = (mv >> 12) & 7;
            int cap = (((mv >> 15) & 3) == 1) ? 1 : (b->sq[(mv >> 6) & 63] & 7);
            int ms = MAT[cap] * 10 - MAT[b->sq[mv & 63] & 7];
            int s1 = (cap != 0) ? (100000 + ms) : 0;
            int s2 = (pr != 0) ? (s1 + 80000 + MAT[pr]) : s1;
            if (s2 != 0) scs[i] = s2;
            else if (k1 != 0 && mv == k1) scs[i] = 50000;
            else if (k2 != 0 && mv == k2) scs[i] = 40000;
            else scs[i] = 0;
        }
    }
    for (int i = 0; i < cnt; i++) {
        int best = i;
        for (int j = i + 1; j < cnt; j++) {
            if (scs[j] > scs[best]) best = j;
        }
        int tmpm = mvs[i]; mvs[i] = mvs[best]; mvs[best] = tmpm;
        int tmps = scs[i]; scs[i] = scs[best]; scs[best] = tmps;
    }
}

static int qsearch(Board *b, int alpha, int beta, int qp,
                   const uint64_t z[1050], const NnueNet *net, int64_t *nodes) {
    (*nodes)++;
    b->qnodes++;
    uint64_t bh = b->hash;
    fnv_mix(b, (uint32_t)((bh ^ (bh >> 32)) & 0xffffffffu));
    int st = nnue_eval(b, net);
    fnv_mix(b, (uint32_t)(st + 65536));
    int a = (st > alpha) ? st : alpha;
    if (st >= beta) return beta;
    if (qp >= MAX_QPLY) return a;
    int mvs[256];
    int cnt = gen_moves(b, mvs, 1);
    sort_mvs(b, mvs, cnt, 0, 0, 0);
    int s = b->side;
    for (int i = 0; i < cnt; i++) {
        int mv = mvs[i];
        int meta;
        uint64_t h0;
        make_mv(b, mv, z, net, &meta, &h0);
        int leg = !attacked(b, b->ksq[s], 1 - s);
        int sc = 0;
        if (leg) sc = -qsearch(b, -beta, -a, qp + 1, z, net, nodes);
        unmake_mv(b, mv, meta, h0, net);
        if (leg) {
            if (sc >= beta) return beta;
            if (sc > a) a = sc;
        }
    }
    return a;
}

static int alphabeta(Board *b, int depth, int alpha, int beta, int ply, SearchTables *tb,
                     const uint64_t z[1050], const NnueNet *net,
                     int *best_mv, int64_t *nodes, int64_t *tthits) {
    uint64_t bh = b->hash;
    int idx = (int)(bh & TT_MASK);
    uint32_t hm = (uint32_t)((bh ^ (bh >> 32)) & 0xffffffffu);
    int tm = 0;
    if (bh != 0 && tb->key[idx] == bh) {
        uint64_t v = tb->val[idx];
        tm = (int)(v & 131071u);
        int tfl = (int)((v >> 17) & 3u);
        int td = (int)((v >> 19) & 63u);
        int raw = (int)((v >> 25) & 262143u) - 65536;
        int ts = (raw > 29000) ? (raw - ply) : ((raw < -29000) ? (raw + ply) : raw);
        if (td >= depth && ply > 0) {
            if (tfl == 1 || (tfl == 2 && ts >= beta) || (tfl == 3 && ts <= alpha)) {
                fnv_mix(b, hm);
                (*nodes)++;
                (*tthits)++;
                *best_mv = tm;
                return ts;
            }
        }
    }
    if (depth <= 0) {
        *best_mv = 0;
        return qsearch(b, alpha, beta, 0, z, net, nodes);
    }
    (*nodes)++;
    fnv_mix(b, hm);
    int k1 = (ply < MAX_PLY) ? tb->killer[ply][0] : 0;
    int k2 = (ply < MAX_PLY) ? tb->killer[ply][1] : 0;
    int mvs[256];
    int cnt = gen_moves(b, mvs, 0);
    sort_mvs(b, mvs, cnt, tm, k1, k2);
    int s = b->side;
    int leg = 0, bsc = -100000, bmv = 0, a = alpha;
    for (int i = 0; i < cnt; i++) {
        int mv = mvs[i];
        int iq = (((mv >> 12) & 7) == 0) && (((mv >> 15) & 3) != 1) && (b->sq[(mv >> 6) & 63] == 0);
        int meta;
        uint64_t h0;
        make_mv(b, mv, z, net, &meta, &h0);
        if (!attacked(b, b->ksq[s], 1 - s)) {
            int child_mv = 0;
            int sc = -alphabeta(b, depth - 1, -beta, -a, ply + 1, tb, z, net, &child_mv, nodes, tthits);
            unmake_mv(b, mv, meta, h0, net);
            leg++;
            if (sc > bsc) {
                bsc = sc;
                bmv = mv;
            }
            if (sc > a) a = sc;
            if (a >= beta) {
                if (iq && ply < MAX_PLY && mv != tb->killer[ply][0]) {
                    tb->killer[ply][1] = tb->killer[ply][0];
                    tb->killer[ply][0] = mv;
                }
                break;
            }
        } else {
            unmake_mv(b, mv, meta, h0, net);
        }
    }
    if (leg == 0) {
        *best_mv = 0;
        return attacked(b, b->ksq[s], 1 - s) ? (ply - MATE_SCORE) : 0;
    }
    int fl = (bsc <= alpha) ? 3 : ((bsc >= beta) ? 2 : 1);
    int adj = (bsc > 29000) ? (bsc + ply) : ((bsc < -29000) ? (bsc - ply) : bsc);
    uint64_t pv = (uint64_t)(bmv & 131071)
        | ((uint64_t)fl << 17)
        | ((uint64_t)(depth & 63) << 19)
        | ((uint64_t)((adj + 65536) & 262143) << 25);
    tb->key[idx] = bh;
    tb->val[idx] = pv;
    fnv_mix(b, (uint32_t)bmv);
    *best_mv = bmv;
    return bsc;
}

static SearchRes search_pos(const char *fen, int max_d, Board *b,
                            const uint64_t z[1050], const NnueNet *net) {
    SearchRes res = {0, 0, 0, 0, 1};
    if (max_d <= 0) return res;
    SearchTables tb;
    memset(&tb, 0, sizeof(tb));
    load_fen(b, fen, z, net);
    for (int d = 1; d <= max_d; d++) {
        int mv = 0;
        res.score = alphabeta(b, d, -INF_SCORE, INF_SCORE, 0, &tb, z, net, &mv, &res.nodes, &res.tthits);
        res.move = mv;
    }
    res.acc_ok = nnue_verify(b, net);
    return res;
}

static void fmt_uci(int mv, char out[8]) {
    static const char *ps = "  nbrq";
    out[0] = (char)('a' + (mv & 7));
    out[1] = (char)('1' + ((mv >> 3) & 7));
    out[2] = (char)('a' + ((mv >> 6) & 7));
    out[3] = (char)('1' + ((mv >> 9) & 7));
    int pr = (mv >> 12) & 7;
    if (pr >= 2 && pr <= 5) {
        out[4] = ps[pr];
        out[5] = '\0';
    } else {
        out[4] = '\0';
    }
}

static int parse_scale(const char *s) {
    if (!s || !s[0]) return 1;
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9') return 1;
        acc = acc * 10 + (s[i] - '0');
    }
    return (acc > 0) ? (int)acc : 1;
}

static void print_pos(const char *tag, SearchRes r) {
    char u[8];
    fmt_uci(r.move, u);
    printf("%s_best=%s(%d) %s_score=%d %s_nodes=%lld %s_tthits=%lld\n",
           tag, u, r.move, tag, r.score, tag, (long long)r.nodes, tag, (long long)r.tthits);
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_scale(argv[1]) : 1;
    uint64_t z[1050];
    zobrist_init(z);
    NnueNet net;
    nnue_init(&net);
    int md = (scale >= 8) ? 4 : 2;
    Board b;
    memset(&b, 0, sizeof(b));
    b.fnv_hi = 3421674724u;
    b.fnv_lo = 2216829733u;

    SearchRes r0 = search_pos("r3k2r/p1ppqpb1/bn2pnp1/3PN3/1p2P3/2N2Q1p/PPPBBPPP/R3K2R w KQkq - 0 1", md, &b, z, &net);
    SearchRes r1 = search_pos("r3k2r/Pppp1ppp/1b3nbN/nP6/BBP1P3/q4N2/Pp1P2PP/R2Q1RK1 w kq - 0 1", md, &b, z, &net);
    SearchRes r2 = search_pos("r1bqk2r/ppp2ppp/2n2n2/2bpp3/2B1P3/2NP1N2/PPP2PPP/R1BQK2R w KQkq - 0 6", md, &b, z, &net);
    SearchRes rm1 = search_pos("5rk1/5Npp/8/8/8/1Q6/8/7K w - - 0 1", 6, &b, z, &net);
    int d2 = (scale >= 8) ? 4 : 0;
    int d3 = (scale >= 8) ? 4 : 0;
    SearchRes rm2 = search_pos("r1bq2rk/pp3pbp/2p1p1pQ/7P/3P4/2PB1N2/PP3PPR/2KR4 w - - 0 1", d2, &b, z, &net);
    SearchRes r3 = search_pos("r2q1rk1/pp2ppbp/2np1np1/8/3NP3/2N1BP2/PPPQ2PP/R3KB1R w KQ - 0 9", d3, &b, z, &net);

    int acc_ok = r0.acc_ok && r1.acc_ok && r2.acc_ok && rm1.acc_ok && rm2.acc_ok && r3.acc_ok;
    int mate_ok = (rm1.score == 29995 && rm1.move == 3061)
        && (scale < 8 || (rm2.score == 29997 && rm2.move == 3567));
    int ok = acc_ok && mate_ok;
    int64_t tot_nd = r0.nodes + r1.nodes + r2.nodes + rm1.nodes + rm2.nodes + r3.nodes;
    int64_t tot_ht = r0.tthits + r1.tthits + r2.tthits + rm1.tthits + rm2.tthits + r3.tthits;

    printf("bench=chess_nnue_eval scale=%d nnue=64-32-1 mid_depth=%d mate_depth=6 acc_check=%s check=%s\n",
           scale, md, acc_ok ? "PASS" : "FAIL", ok ? "PASS" : "FAIL");
    print_pos("p0", r0);
    print_pos("p1", r1);
    print_pos("p2", r2);
    print_pos("m1", rm1);
    if (scale >= 8) {
        print_pos("m2", rm2);
        print_pos("p3", r3);
    }
    printf("total_nodes=%lld total_qnodes=%lld total_evals=%lld total_acc_updates=%lld total_tthits=%lld fnv1a64=%08x%08x\n",
           (long long)tot_nd, (long long)b.qnodes, (long long)b.nnue_evals,
           (long long)b.acc_updates, (long long)tot_ht, b.fnv_hi, b.fnv_lo);
    return ok ? 0 : 1;
}
