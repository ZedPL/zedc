/* Hybrid MCTS (PUCT) + Quantized Dual-Perspective Incremental NNUE Chess Search Kernel (C99). */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static const int MAT[7] = {0, 100, 320, 330, 500, 900, 20000};
static const int DR[16] = {-1, -1, 1, 1, -1, 1, 0, 0, -2, -2, -1, -1, 1, 1, 2, 2};
static const int DF[16] = {-1, 1, -1, 1, 0, 0, -1, 1, -1, 1, -2, 2, -2, 2, -1, 1};

static const char *FENS[4] = {
    "r3k2r/p1ppqpb1/bn2pnp1/3PN3/1p2P3/2N2Q1p/PPPBBPPP/R3K2R w KQkq - 0 1",
    "r1bq1rk1/ppp2ppp/2n1pn2/3p4/1bPP4/2NBPN2/PP3PPP/R1BQK2R w KQ - 0 1",
    "4r1k1/p4ppp/1p6/2pP4/2P5/1P3N2/P4PPP/4R1K1 w - - 0 1",
    "r2q1rk1/pp1bbppp/2n1pn2/2pp4/3P4/2PBPN2/PP1N1PPP/R1BQ1RK1 b - - 0 1"
};

typedef struct {
    int64_t bd[69];
    int64_t acc[32];
    int64_t ft_w[12288];
    int64_t out_w[32];
    int64_t *nd;
    int64_t *ei;
    int64_t mv_buf[128];
    int64_t path_n[64];
    int64_t path_e[64];
    int64_t path_u[64];
    int64_t nc;
    int64_t ec;
    int64_t max_nd;
    int64_t max_ei;
    int64_t rng;
    int64_t nnue_upd;
} Hybrid;

static int64_t emv(int64_t fr, int64_t to, int64_t pr, int64_t fl) {
    return fr + (to << 6) + (pr << 12) + (fl << 15);
}

static int64_t cmask(int64_t q) {
    if (q == 0) return 13;
    if (q == 4) return 12;
    if (q == 7) return 14;
    if (q == 56) return 7;
    if (q == 60) return 3;
    if (q == 63) return 11;
    return 15;
}

static int64_t isqrt64(int64_t n) {
    if (n <= 0) return 0;
    int64_t x = n;
    int64_t y = (x + 1) >> 1;
    while (y < x) {
        x = y;
        y = (x + n / x) >> 1;
    }
    return x;
}

static int64_t prng_next(int64_t s) {
    return (s * 1664525LL + 1013904223LL) & 0xffffffffLL;
}

static uint64_t fnv64(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h ^= (u >> (k * 8)) & 0xffULL;
        h *= 1099511628211ULL;
    }
    return h;
}

static void fmt_uci(int64_t mv, char *out) {
    int ff = (int)(mv & 7);
    int fr = (int)((mv >> 3) & 7);
    int tf = (int)((mv >> 6) & 7);
    int tr = (int)((mv >> 9) & 7);
    int pr = (int)((mv >> 12) & 7);
    out[0] = (char)('a' + ff);
    out[1] = (char)('1' + fr);
    out[2] = (char)('a' + tf);
    out[3] = (char)('1' + tr);
    if (pr >= 2 && pr <= 5) {
        static const char *ps = "  nbrq";
        out[4] = ps[pr];
        out[5] = '\0';
    } else {
        out[4] = '\0';
    }
}

static void init_weights(Hybrid *st) {
    int64_t s = 987654321LL;
    for (int64_t f = 0; f < 768; f++) {
        int64_t pc_i = f >> 6;
        int64_t sq = f & 63;
        int64_t is_w = pc_i < 6 ? 1 : 0;
        int64_t pt = (pc_i % 6) + 1;
        int64_t rk = sq >> 3;
        int64_t fl = sq & 7;
        int64_t dr = rk * 2 >= 7 ? rk * 2 - 7 : 7 - rk * 2;
        int64_t df = fl * 2 >= 7 ? fl * 2 - 7 : 7 - fl * 2;
        int64_t adv = (pt == 1) ? (is_w ? rk * 6 : (7 - rk) * 6) : 0;
        int64_t base = (is_w ? 1 : -1) * ((MAT[pt] >> 3) + (((14 - dr - df) * 2 + adv) >> 2));
        for (int64_t h = 0; h < 16; h++) {
            s = prng_next(s);
            int64_t wv = (h < 8 ? base : -base) + ((s >> 16) & 15) - 8;
            st->ft_w[f * 16 + h] = wv;
        }
    }
    for (int64_t i = 0; i < 32; i++) {
        int64_t h = i & 15;
        int64_t sgn = i < 16 ? 1 : -1;
        int64_t mag = h < 8 ? (16 + h * 2) : -(16 + (h - 8) * 2);
        st->out_w[i] = sgn * mag;
    }
}

static void nnue_delta(Hybrid *st, int64_t p, int64_t sq, int64_t d) {
    int64_t c = p >> 3;
    int64_t pt = (p & 7) - 1;
    int64_t fw = ((c * 6 + pt) * 64 + sq) * 16;
    int64_t fb = (((1 - c) * 6 + pt) * 64 + (sq ^ 56)) * 16;
    for (int64_t h = 0; h < 16; h++) {
        st->acc[h] += st->ft_w[fw + h] * d;
        st->acc[16 + h] += st->ft_w[fb + h] * d;
    }
    st->nnue_upd += 1;
}

static int64_t nnue_eval_cp(const Hybrid *st) {
    int64_t o0 = st->bd[64] == 0 ? 0 : 16;
    int64_t o1 = 16 - o0;
    int64_t sum = 0;
    for (int64_t h = 0; h < 16; h++) {
        int64_t x0 = st->acc[o0 + h];
        int64_t x1 = st->acc[o1 + h];
        int64_t c0 = x0 < 0 ? 0 : (x0 > 255 ? 255 : x0);
        int64_t c1 = x1 < 0 ? 0 : (x1 > 255 ? 255 : x1);
        sum += c0 * st->out_w[h] + c1 * st->out_w[16 + h];
    }
    return sum >= 0 ? (sum >> 4) : -((-sum) >> 4);
}

static int64_t cp_to_val(int64_t cp) {
    int64_t acp = cp < 0 ? -cp : cp;
    int64_t v = (cp * 10000LL) / (acp + 400LL);
    if (v > 10000) return 10000;
    if (v < -10000) return -10000;
    return v;
}

static int64_t acc_drift(const Hybrid *st) {
    int64_t ref[32];
    for (int64_t i = 0; i < 32; i++) ref[i] = 128;
    for (int64_t sq = 0; sq < 64; sq++) {
        int64_t p = st->bd[sq];
        if (p != 0) {
            int64_t c = p >> 3;
            int64_t pt = (p & 7) - 1;
            int64_t fw = ((c * 6 + pt) * 64 + sq) * 16;
            int64_t fb = (((1 - c) * 6 + pt) * 64 + (sq ^ 56)) * 16;
            for (int64_t h = 0; h < 16; h++) {
                ref[h] += st->ft_w[fw + h];
                ref[16 + h] += st->ft_w[fb + h];
            }
        }
    }
    int64_t dr = 0;
    for (int64_t i = 0; i < 32; i++) {
        int64_t df = st->acc[i] - ref[i];
        dr += df < 0 ? -df : df;
    }
    return dr;
}

static int64_t b2p(int b) {
    if (b == 'P') return 1;
    if (b == 'N') return 2;
    if (b == 'B') return 3;
    if (b == 'R') return 4;
    if (b == 'Q') return 5;
    if (b == 'K') return 6;
    if (b == 'p') return 9;
    if (b == 'n') return 10;
    if (b == 'b') return 11;
    if (b == 'r') return 12;
    if (b == 'q') return 13;
    if (b == 'k') return 14;
    return 0;
}

static void load_fen(Hybrid *st, const char *fen) {
    for (int i = 0; i < 69; i++) st->bd[i] = 0;
    st->bd[66] = -1;
    for (int i = 0; i < 32; i++) st->acc[i] = 128;
    int sec = 0;
    int rf = 56;
    size_t n = strlen(fen);
    for (size_t i = 0; i < n && sec < 4; i++) {
        int b = (unsigned char)fen[i];
        if (b == 32) {
            sec++;
        } else if (sec == 0) {
            if (b == 47) {
                rf -= 16;
            } else if (b >= 49 && b <= 56) {
                rf += b - 48;
            } else {
                int64_t p = b2p(b);
                if (p != 0) {
                    st->bd[rf] = p;
                    if (p == 6) st->bd[67] = rf;
                    if (p == 14) st->bd[68] = rf;
                    nnue_delta(st, p, rf, 1);
                }
                rf++;
            }
        } else if (sec == 1) {
            st->bd[64] = (b == 'b') ? 1 : 0;
        } else if (sec == 2) {
            if (b == 'K') st->bd[65] |= 1;
            else if (b == 'Q') st->bd[65] |= 2;
            else if (b == 'k') st->bd[65] |= 4;
            else if (b == 'q') st->bd[65] |= 8;
        } else if (b >= 'a' && b <= 'h' && i + 1 < n && fen[i + 1] >= '1' && fen[i + 1] <= '8') {
            st->bd[66] = (int64_t)(fen[i + 1] - '1') * 8 + (int64_t)(b - 'a');
        }
    }
}

static int atk(const int64_t *bd, int64_t sq, int64_t by) {
    int64_t r = sq >> 3;
    int64_t f = sq & 7;
    int64_t pw = 1 + by * 8;
    int64_t pr = r + (by == 0 ? -1 : 1);
    if (pr >= 0 && pr < 8) {
        if (f > 0 && bd[pr * 8 + f - 1] == pw) return 1;
        if (f < 7 && bd[pr * 8 + f + 1] == pw) return 1;
    }
    for (int d = 0; d < 8; d++) {
        int64_t kr = r + DR[8 + d];
        int64_t kf = f + DF[8 + d];
        if (kr >= 0 && kr < 8 && kf >= 0 && kf < 8 && bd[kr * 8 + kf] == 2 + by * 8) return 1;
        int64_t nr0 = r + DR[d];
        int64_t nf0 = f + DF[d];
        if (nr0 >= 0 && nr0 < 8 && nf0 >= 0 && nf0 < 8 && bd[nr0 * 8 + nf0] == 6 + by * 8) return 1;
        int64_t sl = (d < 4 ? 3 : 4) + by * 8;
        for (int s = 1; s <= 7; s++) {
            int64_t nr = r + DR[d] * s;
            int64_t nf = f + DF[d] * s;
            if (nr < 0 || nr >= 8 || nf < 0 || nf >= 8) break;
            int64_t p = bd[nr * 8 + nf];
            if (p != 0) {
                if (p == 5 + by * 8 || p == sl) return 1;
                break;
            }
        }
    }
    return 0;
}

static int64_t make_mv(Hybrid *st, int64_t mv, int upd_nnue) {
    int64_t fr = mv & 63;
    int64_t to = (mv >> 6) & 63;
    int64_t pr = (mv >> 12) & 7;
    int64_t fl = (mv >> 15) & 7;
    int64_t sd = st->bd[64];
    int64_t p = st->bd[fr];
    int64_t cap = (fl == 1) ? (1 + (1 - sd) * 8) : st->bd[to];
    int64_t undo = cap + (st->bd[65] << 5) + ((st->bd[66] + 1) << 9);
    int64_t placed = pr != 0 ? (pr + sd * 8) : p;
    st->bd[fr] = 0;
    st->bd[to] = placed;
    if (upd_nnue) {
        nnue_delta(st, p, fr, -1);
        if (fl != 1 && cap != 0) nnue_delta(st, cap, to, -1);
        nnue_delta(st, placed, to, 1);
    }
    if (fl == 1) {
        int64_t esq = to + (sd == 0 ? -8 : 8);
        st->bd[esq] = 0;
        if (upd_nnue) nnue_delta(st, cap, esq, -1);
    } else if (fl == 2) {
        int64_t rf = to == 6 ? 7 : (to == 2 ? 0 : (to == 62 ? 63 : 56));
        int64_t rt = to == 6 ? 5 : (to == 2 ? 3 : (to == 62 ? 61 : 59));
        int64_t rp = sd == 0 ? 4 : 12;
        st->bd[rf] = 0;
        st->bd[rt] = rp;
        if (upd_nnue) {
            nnue_delta(st, rp, rf, -1);
            nnue_delta(st, rp, rt, 1);
        }
    }
    if ((p & 7) == 6) st->bd[67 + sd] = to;
    st->bd[65] = st->bd[65] & cmask(fr) & cmask(to);
    st->bd[66] = (fl == 3) ? ((fr + to) >> 1) : -1;
    st->bd[64] = 1 - sd;
    return undo;
}

static void unmake_mv(Hybrid *st, int64_t mv, int64_t undo, int upd_nnue) {
    int64_t fr = mv & 63;
    int64_t to = (mv >> 6) & 63;
    int64_t pr = (mv >> 12) & 7;
    int64_t fl = (mv >> 15) & 7;
    int64_t sd = 1 - st->bd[64];
    int64_t cap = undo & 31;
    int64_t placed = st->bd[to];
    int64_t orig = pr != 0 ? (1 + sd * 8) : placed;
    st->bd[64] = sd;
    st->bd[65] = (undo >> 5) & 15;
    st->bd[66] = ((undo >> 9) & 127) - 1;
    if (upd_nnue) {
        nnue_delta(st, placed, to, -1);
        nnue_delta(st, orig, fr, 1);
        if (fl != 1 && cap != 0) nnue_delta(st, cap, to, 1);
    }
    st->bd[fr] = orig;
    st->bd[to] = (fl == 1) ? 0 : cap;
    if (fl == 1) {
        int64_t esq = to + (sd == 0 ? -8 : 8);
        st->bd[esq] = cap;
        if (upd_nnue) nnue_delta(st, cap, esq, 1);
    } else if (fl == 2) {
        int64_t rf = to == 6 ? 7 : (to == 2 ? 0 : (to == 62 ? 63 : 56));
        int64_t rt = to == 6 ? 5 : (to == 2 ? 3 : (to == 62 ? 61 : 59));
        int64_t rp = sd == 0 ? 4 : 12;
        st->bd[rt] = 0;
        st->bd[rf] = rp;
        if (upd_nnue) {
            nnue_delta(st, rp, rt, -1);
            nnue_delta(st, rp, rf, 1);
        }
    }
    if ((orig & 7) == 6) st->bd[67 + sd] = fr;
}

static int64_t gen_moves(Hybrid *st) {
    int64_t sd = st->bd[64];
    int64_t raw[128];
    int64_t rc = 0;
    for (int64_t sq = 0; sq < 64; sq++) {
        int64_t p = st->bd[sq];
        if (p == 0 || (p >> 3) != sd) continue;
        int64_t pt = p & 7;
        int64_t r = sq >> 3;
        int64_t f = sq & 7;
        if (pt == 1) {
            int64_t dir = sd == 0 ? 1 : -1;
            int64_t sr = sd == 0 ? 1 : 6;
            int64_t prk = sd == 0 ? 6 : 1;
            int64_t nr = r + dir;
            if (nr >= 0 && nr < 8 && st->bd[nr * 8 + f] == 0) {
                int64_t to = nr * 8 + f;
                if (r == prk) {
                    for (int64_t pr = 5; pr >= 2; pr--) if (rc < 128) raw[rc++] = emv(sq, to, pr, 0);
                } else {
                    if (rc < 128) raw[rc++] = emv(sq, to, 0, 0);
                    if (r == sr && st->bd[(r + dir * 2) * 8 + f] == 0 && rc < 128) {
                        raw[rc++] = emv(sq, (r + dir * 2) * 8 + f, 0, 3);
                    }
                }
            }
            for (int df = -1; df <= 1; df += 2) {
                int64_t nf = f + df;
                if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
                    int64_t to = nr * 8 + nf;
                    int64_t tp = st->bd[to];
                    if (tp != 0 && (tp >> 3) != sd) {
                        if (r == prk) {
                            for (int64_t pr = 5; pr >= 2; pr--) if (rc < 128) raw[rc++] = emv(sq, to, pr, 0);
                        } else if (rc < 128) {
                            raw[rc++] = emv(sq, to, 0, 0);
                        }
                    } else if (to == st->bd[66] && rc < 128) {
                        raw[rc++] = emv(sq, to, 0, 1);
                    }
                }
            }
        } else if (pt == 2 || pt == 6) {
            int64_t off = pt == 2 ? 8 : 0;
            for (int d = 0; d < 8; d++) {
                int64_t nr = r + DR[off + d];
                int64_t nf = f + DF[off + d];
                if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
                    int64_t to = nr * 8 + nf;
                    int64_t tp = st->bd[to];
                    if ((tp == 0 || (tp >> 3) != sd) && rc < 128) raw[rc++] = emv(sq, to, 0, 0);
                }
            }
            if (pt == 6) {
                int64_t b = sd == 0 ? 0 : 56;
                int64_t km = sd == 0 ? 1 : 4;
                int64_t qm = sd == 0 ? 2 : 8;
                if ((st->bd[65] & km) && st->bd[b + 5] == 0 && st->bd[b + 6] == 0 &&
                    !atk(st->bd, b + 4, 1 - sd) && !atk(st->bd, b + 5, 1 - sd) &&
                    !atk(st->bd, b + 6, 1 - sd) && rc < 128) {
                    raw[rc++] = emv(b + 4, b + 6, 0, 2);
                }
                if ((st->bd[65] & qm) && st->bd[b + 1] == 0 && st->bd[b + 2] == 0 &&
                    st->bd[b + 3] == 0 && !atk(st->bd, b + 4, 1 - sd) &&
                    !atk(st->bd, b + 3, 1 - sd) && !atk(st->bd, b + 2, 1 - sd) && rc < 128) {
                    raw[rc++] = emv(b + 4, b + 2, 0, 2);
                }
            }
        } else {
            int64_t d0 = pt == 4 ? 4 : 0;
            int64_t d1 = pt == 3 ? 4 : 8;
            for (int64_t d = d0; d < d1; d++) {
                for (int64_t s = 1; s <= 7; s++) {
                    int64_t nr = r + DR[d] * s;
                    int64_t nf = f + DF[d] * s;
                    if (nr < 0 || nr >= 8 || nf < 0 || nf >= 8) break;
                    int64_t to = nr * 8 + nf;
                    int64_t tp = st->bd[to];
                    if (tp == 0) {
                        if (rc < 128) raw[rc++] = emv(sq, to, 0, 0);
                    } else {
                        if ((tp >> 3) != sd && rc < 128) raw[rc++] = emv(sq, to, 0, 0);
                        break;
                    }
                }
            }
        }
    }
    int64_t lc = 0;
    for (int64_t i = 0; i < rc; i++) {
        int64_t mv = raw[i];
        int64_t u = make_mv(st, mv, 0);
        int ok = !atk(st->bd, st->bd[67 + sd], 1 - sd);
        unmake_mv(st, mv, u, 0);
        if (ok) st->mv_buf[lc++] = mv;
    }
    return lc;
}

static int64_t move_prior_raw(const Hybrid *st, int64_t mv, int64_t jitter) {
    int64_t fr = mv & 63;
    int64_t to = (mv >> 6) & 63;
    int64_t pr = (mv >> 12) & 7;
    int64_t fl = (mv >> 15) & 7;
    int64_t p = st->bd[fr];
    int64_t cap = (fl == 1) ? 1 : (st->bd[to] & 7);
    int64_t pt = p & 7;
    int64_t tr = to >> 3;
    int64_t tf = to & 7;
    int64_t dr = tr * 2 >= 7 ? tr * 2 - 7 : 7 - tr * 2;
    int64_t df = tf * 2 >= 7 ? tf * 2 - 7 : 7 - tf * 2;
    int64_t sc = 24 + (14 - dr - df) * 2;
    if (cap != 0) sc += MAT[cap] / 5 - MAT[pt] / 40 + 40;
    if (pr != 0) sc += MAT[pr] / 6;
    if (fl == 2) sc += 32;
    sc += jitter;
    return sc < 4 ? 4 : sc;
}

static int64_t expand_and_eval(Hybrid *st, int64_t node, int is_root) {
    int64_t mc = gen_moves(st);
    if (mc == 0) {
        int64_t sd = st->bd[64];
        st->nd[node * 3] = st->ec;
        st->nd[node * 3 + 1] = 0;
        return atk(st->bd, st->bd[67 + sd], 1 - sd) ? -10000 : 0;
    }
    int64_t fe = st->ec;
    int64_t room = st->max_ei - fe;
    int64_t n = mc < room ? mc : room;
    int64_t raw_p[128];
    int64_t sum_p = 0;
    int64_t best_cap = 0;
    for (int64_t i = 0; i < n; i++) {
        int64_t mv = st->mv_buf[i];
        st->rng = prng_next(st->rng);
        int64_t jit = is_root ? (((st->rng >> 16) & 31) - 16) : (((st->rng >> 16) & 7) - 4);
        int64_t rp = move_prior_raw(st, mv, jit);
        raw_p[i] = rp;
        sum_p += rp;
        int64_t fl = (mv >> 15) & 7;
        int64_t to = (mv >> 6) & 63;
        int64_t cap = (fl == 1) ? 1 : (st->bd[to] & 7);
        if (cap != 0) {
            int64_t gain = MAT[cap] - (MAT[st->bd[mv & 63] & 7] >> 2);
            if (gain > best_cap) best_cap = gain;
        }
    }
    if (sum_p <= 0) sum_p = 1;
    for (int64_t i = 0; i < n; i++) {
        int64_t e = fe + i;
        int64_t pr_q = (raw_p[i] * 10000LL) / sum_p;
        if (pr_q < 1) pr_q = 1;
        st->ei[e * 5] = st->mv_buf[i];
        st->ei[e * 5 + 1] = -1;
        st->ei[e * 5 + 2] = 0;
        st->ei[e * 5 + 3] = 0;
        st->ei[e * 5 + 4] = pr_q;
    }
    st->nd[node * 3] = fe;
    st->nd[node * 3 + 1] = n;
    st->ec = fe + n;

    int64_t cp = nnue_eval_cp(st);
    st->rng = prng_next(st->rng);
    int64_t noise = ((st->rng >> 16) & 31) - 16;
    return cp_to_val(cp + (best_cap >> 3) + noise);
}

static void mcts_sim(Hybrid *st) {
    int64_t cur = 0;
    int64_t depth = 0;
    while (depth < 60 && st->nd[cur * 3] >= 0 && st->nd[cur * 3 + 1] > 0) {
        int64_t fe = st->nd[cur * 3];
        int64_t ne = st->nd[cur * 3 + 1];
        int64_t pv = st->nd[cur * 3 + 2];
        int64_t sn = isqrt64((pv > 0 ? pv : 1) * 10000LL);
        int64_t best_e = fe;
        int64_t best_sc = -1000000000LL;
        for (int64_t i = 0; i < ne; i++) {
            int64_t e = fe + i;
            int64_t ev = st->ei[e * 5 + 2];
            int64_t q = ev > 0 ? (st->ei[e * 5 + 3] / ev) : 0;
            int64_t pr = st->ei[e * 5 + 4];
            int64_t u = (15LL * pr * sn) / (1000LL * (ev + 1));
            int64_t sc = q + u;
            if (sc > best_sc) {
                best_sc = sc;
                best_e = e;
            }
        }
        int64_t mv = st->ei[best_e * 5];
        int64_t ch = st->ei[best_e * 5 + 1];
        if (ch < 0 && st->nc < st->max_nd) {
            ch = st->nc++;
            st->nd[ch * 3] = -1;
            st->nd[ch * 3 + 1] = 0;
            st->nd[ch * 3 + 2] = 0;
            st->ei[best_e * 5 + 1] = ch;
        }
        st->path_n[depth] = cur;
        st->path_e[depth] = best_e;
        st->path_u[depth] = make_mv(st, mv, 1);
        depth++;
        if (ch < 0) break;
        cur = ch;
    }

    int64_t val = 0;
    if (st->nd[cur * 3] < 0) {
        val = expand_and_eval(st, cur, cur == 0 ? 1 : 0);
    } else if (st->nd[cur * 3 + 1] == 0) {
        int64_t sd = st->bd[64];
        val = atk(st->bd, st->bd[67 + sd], 1 - sd) ? -10000 : 0;
    } else {
        val = cp_to_val(nnue_eval_cp(st));
    }
    st->nd[cur * 3 + 2] += 1;

    while (depth > 0) {
        depth--;
        int64_t pe = st->path_e[depth];
        int64_t pn = st->path_n[depth];
        unmake_mv(st, st->ei[pe * 5], st->path_u[depth], 1);
        val = -val;
        st->ei[pe * 5 + 2] += 1;
        st->ei[pe * 5 + 3] += val;
        st->nd[pn * 3 + 2] += 1;
    }
}

static int64_t parse_scale(int argc, char **argv) {
    if (argc <= 1) return 1;
    const char *s = argv[1];
    if (!s || !s[0]) return 1;
    int64_t a = 0;
    for (size_t i = 0; s[i]; i++) {
        int b = (unsigned char)s[i] - 48;
        if (b < 0 || b > 9 || a > 1000000) return 1;
        a = a * 10 + b;
    }
    return (a > 0 && a <= 1000000) ? a : 1;
}

int main(int argc, char **argv) {
    int64_t scale = parse_scale(argc, argv);
    int64_t sims = 120 * scale;
    Hybrid st;
    memset(&st, 0, sizeof(st));
    st.max_nd = sims + 32;
    st.max_ei = (sims + 32) * 64;
    st.nd = (int64_t *)calloc((size_t)(st.max_nd * 3), sizeof(int64_t));
    st.ei = (int64_t *)calloc((size_t)(st.max_ei * 5), sizeof(int64_t));
    init_weights(&st);

    printf("chess_mcts_nnue_hybrid scale=%lld positions=4 sims=%lld cpuct=1.50\n",
           (long long)scale, (long long)sims);

    uint64_t chk = 14695981039346656037ULL;
    int64_t tv = 0, tn = 0, te = 0, tu = 0, tdr = 0;

    for (int p = 0; p < 4; p++) {
        st.nnue_upd = 0;
        st.rng = 1357924681LL + (int64_t)p * 2654435761LL;
        st.rng &= 0xffffffffLL;
        load_fen(&st, FENS[p]);
        int64_t root_cp = nnue_eval_cp(&st);
        st.nd[0] = -1;
        st.nd[1] = 0;
        st.nd[2] = 0;
        st.nc = 1;
        st.ec = 0;

        for (int64_t s = 0; s < sims; s++) mcts_sim(&st);

        int64_t dr = acc_drift(&st);
        int64_t fe = st.nd[0];
        int64_t ne = st.nd[1];
        int64_t rv = st.nd[2];
        int64_t be = fe;
        int64_t bn = -1;
        int64_t bq = -20000;
        for (int64_t i = 0; i < ne; i++) {
            int64_t e = fe + i;
            int64_t en = st.ei[e * 5 + 2];
            int64_t q = en > 0 ? (st.ei[e * 5 + 3] / en) : 0;
            if (en > bn || (en == bn && q > bq)) {
                be = e;
                bn = en;
                bq = q;
            }
            chk = fnv64(fnv64(fnv64(chk, st.ei[e * 5]), en), q);
        }
        int64_t bmv = ne > 0 ? st.ei[be * 5] : 0;
        char uci[8];
        fmt_uci(bmv, uci);
        int64_t av = bq < 0 ? -bq : bq;
        printf("pos%d move=%s root_visits=%lld move_visits=%lld value=%s%lld.%04lld "
               "nnue_cp=%lld nodes=%lld edges=%lld nnue_upd=%lld drift=%lld\n",
               p, uci, (long long)rv, (long long)bn, bq < 0 ? "-" : "",
               (long long)(av / 10000), (long long)(av % 10000),
               (long long)root_cp, (long long)st.nc, (long long)st.ec,
               (long long)st.nnue_upd, (long long)dr);

        chk = fnv64(fnv64(fnv64(fnv64(fnv64(fnv64(fnv64(fnv64(chk, p), bmv), rv), bq),
                                      root_cp), st.nc), st.ec), st.nnue_upd);
        chk = fnv64(chk, dr);
        tv += rv;
        tn += st.nc;
        te += st.ec;
        tu += st.nnue_upd;
        tdr += dr;
    }

    chk = fnv64(fnv64(fnv64(fnv64(fnv64(chk, tv), tn), te), tu), tdr);
    printf("summary root_visits=%lld nodes=%lld edges=%lld nnue_upd=%lld acc_drift=%lld fnv64=%016llx\n",
           (long long)tv, (long long)tn, (long long)te, (long long)tu,
           (long long)tdr, (unsigned long long)chk);

    free(st.nd);
    free(st.ei);
    return 0;
}
