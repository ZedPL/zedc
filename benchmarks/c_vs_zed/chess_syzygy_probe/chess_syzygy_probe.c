/*
 * Endgame Retrograde WDL/DTZ Tablebase Generator & Syzygy Probe Engine (KQK, KRK, KBBK)
 * with Alpha-Beta Exact Mate-Distance Verification.
 *
 * 100% bit-identical C99 reference implementation matching chess_syzygy_probe.zed.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    NPOS3 = 262144,
    NSTATES3 = 524288,
    NPOS4 = 655360,
    NSTATES4 = 1310720,
    MATE_BASE = 1000,
    INF_SCORE = 10000
};

static const int KDR[8] = {-1, -1, -1, 0, 0, 1, 1, 1};
static const int KDF[8] = {-1, 0, 1, -1, 1, -1, 0, 1};
static const int RDR[8] = {-1, 1, 0, 0, -1, -1, 1, 1};
static const int RDF[8] = {0, 0, -1, 1, -1, 1, -1, 1};
static const int TRI_SQ[10] = {0, 1, 2, 3, 9, 10, 11, 18, 19, 27};
static const int TRI_IDX[64] = {
    0,  1,  2,  3,  -1, -1, -1, -1, -1, 4,  5,  6,  -1, -1, -1, -1,
    -1, -1, 7,  8,  -1, -1, -1, -1, -1, -1, -1, 9,  -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1
};

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Fnv64;

typedef struct {
    int64_t legal_w;
    int64_t wins_w;
    int64_t draws_w;
    int64_t max_dtz_w;
    int64_t legal_b;
    int64_t losses_b;
    int64_t draws_b;
    int64_t max_dtz_b;
    Fnv64 chk;
} TbStats;

typedef struct {
    int64_t probes;
    int64_t rollouts_ok;
    int64_t rollout_err;
    int64_t plies_sum;
    Fnv64 chk;
} ProbeStats;

typedef struct {
    int64_t verified;
    int64_t mismatches;
    int64_t nodes;
    Fnv64 chk;
} AbStats;

static inline int iabs_val(int x) { return x < 0 ? -x : x; }

static inline int kings_adj(int a, int b) {
    int dr = iabs_val((a >> 3) - (b >> 3));
    int df = iabs_val((a & 7) - (b & 7));
    return dr <= 1 && df <= 1;
}

static inline int between_strict(int x, int a, int b) {
    return (x > a && x < b) || (x > b && x < a);
}

/* mode: 0 = Rook, 1 = Queen, 2 = Bishop */
static int piece_attacks(int wp, int wk, int tgt, int mode) {
    if (wp == tgt) return 0;
    int pr = wp >> 3, pf = wp & 7;
    int tr = tgt >> 3, tf = tgt & 7;
    int kr = wk >> 3, kf = wk & 7;
    if (mode != 2) {
        if (pr == tr) return !(kr == pr && between_strict(kf, pf, tf));
        if (pf == tf) return !(kf == pf && between_strict(kr, pr, tr));
    }
    if (mode != 0) {
        int dr = tr - pr, df = tf - pf;
        if (dr == df) return !(kr - pr == kf - pf && between_strict(kr, pr, tr));
        if (dr == -df) return !(kr - pr == -(kf - pf) && between_strict(kr, pr, tr));
    }
    return 0;
}

static inline Fnv64 fnv_init(void) {
    Fnv64 h = {3421674724u, 2216829733u};
    return h;
}

static inline Fnv64 fnv_mix_byte(Fnv64 h, uint32_t b) {
    uint64_t lo1 = (uint64_t)(h.lo ^ (b & 255u));
    uint64_t tlo = lo1 * 435ULL;
    uint64_t nhi = ((uint64_t)h.hi * 435ULL + lo1 * 256ULL + (tlo >> 32)) & 0xffffffffULL;
    Fnv64 out = {(uint32_t)nhi, (uint32_t)(tlo & 0xffffffffULL)};
    return out;
}

static inline Fnv64 fnv_mix_u32(Fnv64 h, uint32_t v) {
    h = fnv_mix_byte(h, v & 255u);
    h = fnv_mix_byte(h, (v >> 8) & 255u);
    h = fnv_mix_byte(h, (v >> 16) & 255u);
    return fnv_mix_byte(h, (v >> 24) & 255u);
}

static inline int canon_kbbk_idx(int wk, int b1, int b2, int bk, int stm) {
    if (wk >= 32) {
        wk ^= 56;
        bk ^= 56;
        int nb1 = b2 ^ 56;
        int nb2 = b1 ^ 56;
        b1 = nb1;
        b2 = nb2;
    }
    if ((wk & 7) >= 4) {
        wk ^= 7;
        bk ^= 7;
        int nb1 = b2 ^ 7;
        int nb2 = b1 ^ 7;
        b1 = nb1;
        b2 = nb2;
    }
    int wr = wk >> 3, wf = wk & 7;
    int b1r = b1 >> 3, b1f = b1 & 7;
    if (wr > wf || (wr == wf && b1r > b1f)) {
        wk = ((wk & 7) << 3) | (wk >> 3);
        b1 = ((b1 & 7) << 3) | (b1 >> 3);
        b2 = ((b2 & 7) << 3) | (b2 >> 3);
        bk = ((bk & 7) << 3) | (bk >> 3);
    }
    int ti = TRI_IDX[wk];
    return (((((ti << 5) | (b1 >> 1)) << 5) | (b2 >> 1)) << 7) | (bk << 1) | stm;
}

static int count_bk3(int wk, int wp, int bk, int mode) {
    int br = bk >> 3, bf = bk & 7, cnt = 0;
    for (int d = 0; d < 8; d++) {
        int nr = br + KDR[d], nf = bf + KDF[d];
        if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
            int nbk = (nr << 3) + nf;
            if (!kings_adj(wk, nbk) && (nbk == wp || !piece_attacks(wp, wk, nbk, mode))) {
                cnt++;
            }
        }
    }
    return cnt;
}

static void gen_tb3(int mode, int *dtz, int *deg, int *q) {
    int qhead = 0, qtail = 0;
    int ndirs = (mode == 1) ? 8 : 4;
    for (int s = 0; s < NPOS3; s++) {
        int base = s << 1;
        int bk = s & 63, wp = (s >> 6) & 63, wk = s >> 12;
        if (wk == wp || wk == bk || wp == bk || kings_adj(wk, bk)) {
            dtz[base] = -2;
            dtz[base + 1] = -2;
            deg[base] = 0;
            deg[base + 1] = 0;
        } else {
            int in_chk = piece_attacks(wp, wk, bk, mode);
            int cnt = count_bk3(wk, wp, bk, mode);
            dtz[base] = in_chk ? -2 : -1;
            deg[base] = 0;
            deg[base + 1] = cnt;
            if (cnt == 0 && in_chk) {
                dtz[base + 1] = 0;
                q[qtail++] = base + 1;
            } else {
                dtz[base + 1] = -1;
            }
        }
    }
    while (qhead < qtail) {
        int u = q[qhead++];
        int nd = dtz[u] + 1;
        int stm = u & 1, s = u >> 1;
        int bk = s & 63, wp = (s >> 6) & 63, wk = s >> 12;
        if (stm == 1) {
            int kr = wk >> 3, kf = wk & 7;
            int base_wb = (wp << 7) + (bk << 1);
            for (int d = 0; d < 8; d++) {
                int nr = kr + KDR[d], nf = kf + KDF[d];
                if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
                    int p = (((nr << 3) + nf) << 13) + base_wb;
                    if (dtz[p] == -1) {
                        dtz[p] = nd;
                        q[qtail++] = p;
                    }
                }
            }
            int pr = wp >> 3, pf = wp & 7;
            int base_kb = (wk << 13) + (bk << 1);
            for (int d = 0; d < ndirs; d++) {
                int dr = RDR[d], df = RDF[d];
                int nr = pr + dr, nf = pf + df;
                while (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
                    int pwp = (nr << 3) + nf;
                    if (pwp == wk || pwp == bk) break;
                    int p = base_kb + (pwp << 7);
                    if (dtz[p] == -1) {
                        dtz[p] = nd;
                        q[qtail++] = p;
                    }
                    nr += dr;
                    nf += df;
                }
            }
        } else {
            int br = bk >> 3, bf = bk & 7;
            int base_kw = (wk << 13) + (wp << 7) + 1;
            for (int d = 0; d < 8; d++) {
                int nr = br + KDR[d], nf = bf + KDF[d];
                if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
                    int p = base_kw + (((nr << 3) + nf) << 1);
                    if (dtz[p] == -1) {
                        int rem = deg[p] - 1;
                        deg[p] = rem;
                        if (rem == 0) {
                            dtz[p] = nd;
                            q[qtail++] = p;
                        }
                    }
                }
            }
        }
    }
}

static inline int light_sq(int idx) {
    int r = idx >> 2;
    return (r << 3) + ((idx & 3) << 1) + (1 - (r & 1));
}

static inline int dark_sq(int idx) {
    int r = idx >> 2;
    return (r << 3) + ((idx & 3) << 1) + (r & 1);
}

static int count_bk4(int wk, int b1, int b2, int bk) {
    int br = bk >> 3, bf = bk & 7, cnt = 0;
    for (int d = 0; d < 8; d++) {
        int nr = br + KDR[d], nf = bf + KDF[d];
        if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
            int nbk = (nr << 3) + nf;
            if (!kings_adj(wk, nbk)) {
                if (nbk == b1 || nbk == b2 ||
                    (!piece_attacks(b1, wk, nbk, 2) && !piece_attacks(b2, wk, nbk, 2))) {
                    cnt++;
                }
            }
        }
    }
    return cnt;
}

static void gen_tb4(int *dtz, int *deg, int *q) {
    int qhead = 0, qtail = 0;
    for (int s = 0; s < NPOS4; s++) {
        int base = s << 1;
        int bk = s & 63;
        int b2i = (s >> 6) & 31;
        int b1i = (s >> 11) & 31;
        int ti = s >> 16;
        int wk = TRI_SQ[ti];
        int b1 = light_sq(b1i);
        int b2 = dark_sq(b2i);
        int wr = wk >> 3, wf = wk & 7;
        int b1r = b1 >> 3, b1f = b1 & 7;
        if ((wr == wf && b1r > b1f) || wk == b1 || wk == b2 || wk == bk || b1 == bk ||
            b2 == bk || kings_adj(wk, bk)) {
            dtz[base] = -2;
            dtz[base + 1] = -2;
            deg[base] = 0;
            deg[base + 1] = 0;
        } else {
            int in_chk = piece_attacks(b1, wk, bk, 2) || piece_attacks(b2, wk, bk, 2);
            int cnt = count_bk4(wk, b1, b2, bk);
            dtz[base] = in_chk ? -2 : -1;
            deg[base] = 0;
            deg[base + 1] = cnt;
            if (cnt == 0 && in_chk) {
                dtz[base + 1] = 0;
                q[qtail++] = base + 1;
            } else {
                dtz[base + 1] = -1;
            }
        }
    }
    while (qhead < qtail) {
        int u = q[qhead++];
        int nd = dtz[u] + 1;
        int stm = u & 1, s = u >> 1;
        int bk = s & 63;
        int b2 = dark_sq((s >> 6) & 31);
        int b1 = light_sq((s >> 11) & 31);
        int wk = TRI_SQ[s >> 16];
        if (stm == 1) {
            int kr = wk >> 3, kf = wk & 7;
            for (int d = 0; d < 8; d++) {
                int nr = kr + KDR[d], nf = kf + KDF[d];
                if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
                    int pwk = (nr << 3) + nf;
                    if (pwk != b1 && pwk != b2 && !kings_adj(pwk, bk)) {
                        int p = canon_kbbk_idx(pwk, b1, b2, bk, 0);
                        if (dtz[p] == -1) {
                            dtz[p] = nd;
                            q[qtail++] = p;
                        }
                    }
                }
            }
            int b1r = b1 >> 3, b1f = b1 & 7;
            for (int d = 4; d < 8; d++) {
                int dr = RDR[d], df = RDF[d];
                int nr = b1r + dr, nf = b1f + df;
                while (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
                    int pb1 = (nr << 3) + nf;
                    if (pb1 == wk || pb1 == bk) break;
                    int p = canon_kbbk_idx(wk, pb1, b2, bk, 0);
                    if (dtz[p] == -1) {
                        dtz[p] = nd;
                        q[qtail++] = p;
                    }
                    nr += dr;
                    nf += df;
                }
            }
            int b2r = b2 >> 3, b2f = b2 & 7;
            for (int d = 4; d < 8; d++) {
                int dr = RDR[d], df = RDF[d];
                int nr = b2r + dr, nf = b2f + df;
                while (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
                    int pb2 = (nr << 3) + nf;
                    if (pb2 == wk || pb2 == bk) break;
                    int p = canon_kbbk_idx(wk, b1, pb2, bk, 0);
                    if (dtz[p] == -1) {
                        dtz[p] = nd;
                        q[qtail++] = p;
                    }
                    nr += dr;
                    nf += df;
                }
            }
        } else {
            int br = bk >> 3, bf = bk & 7;
            int base_kw = (u & ~127) + 1;
            for (int d = 0; d < 8; d++) {
                int nr = br + KDR[d], nf = bf + KDF[d];
                if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
                    int p = base_kw + (((nr << 3) + nf) << 1);
                    if (dtz[p] == -1) {
                        int rem = deg[p] - 1;
                        deg[p] = rem;
                        if (rem == 0) {
                            dtz[p] = nd;
                            q[qtail++] = p;
                        }
                    }
                }
            }
        }
    }
}

static TbStats collect_stats(const int *dtz, int nstates) {
    TbStats st = {0, 0, 0, 0, 0, 0, 0, 0, fnv_init()};
    for (int u = 0; u < nstates; u++) {
        int d = dtz[u];
        if (d >= -1) {
            if ((u & 1) == 0) {
                st.legal_w++;
                if (d >= 0) {
                    st.wins_w++;
                    if (d > st.max_dtz_w) st.max_dtz_w = d;
                } else {
                    st.draws_w++;
                }
            } else {
                st.legal_b++;
                if (d >= 0) {
                    st.losses_b++;
                    if (d > st.max_dtz_b) st.max_dtz_b = d;
                } else {
                    st.draws_b++;
                }
            }
        }
        st.chk = fnv_mix_u32(st.chk, (uint32_t)(d + 2));
    }
    return st;
}

static inline int probe_wdl_val(int d, int stm) {
    if (d < 0) return 0;
    return stm == 0 ? 2 : -2;
}

/* Returns next state index along optimal Syzygy DTZ move, or -1 if none. */
static int best_move3(const int *dtz, int wk, int wp, int bk, int stm, int mode) {
    int best_u = -1;
    int best_d = (stm == 0) ? 10000 : -1;
    if (stm == 0) {
        int kr = wk >> 3, kf = wk & 7;
        for (int d = 0; d < 8; d++) {
            int nr = kr + KDR[d], nf = kf + KDF[d];
            if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
                int nwk = (nr << 3) + nf;
                if (nwk != wp && !kings_adj(nwk, bk)) {
                    int nu = (nwk << 13) | (wp << 7) | (bk << 1) | 1;
                    int nd = dtz[nu];
                    if (nd >= 0 && nd < best_d) {
                        best_d = nd;
                        best_u = nu;
                    }
                }
            }
        }
        int pr = wp >> 3, pf = wp & 7;
        int ndirs = (mode == 1) ? 8 : 4;
        for (int d = 0; d < ndirs; d++) {
            int dr = RDR[d], df = RDF[d];
            int nr = pr + dr, nf = pf + df;
            while (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
                int nwp = (nr << 3) + nf;
                if (nwp == wk || nwp == bk) break;
                int nu = (wk << 13) | (nwp << 7) | (bk << 1) | 1;
                int nd = dtz[nu];
                if (nd >= 0 && nd < best_d) {
                    best_d = nd;
                    best_u = nu;
                }
                nr += dr;
                nf += df;
            }
        }
    } else {
        int br = bk >> 3, bf = bk & 7;
        for (int d = 0; d < 8; d++) {
            int nr = br + KDR[d], nf = bf + KDF[d];
            if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
                int nbk = (nr << 3) + nf;
                if (!kings_adj(wk, nbk) && nbk != wp && !piece_attacks(wp, wk, nbk, mode)) {
                    int nu = (wk << 13) | (wp << 7) | (nbk << 1);
                    int nd = dtz[nu];
                    if (nd >= 0 && nd > best_d) {
                        best_d = nd;
                        best_u = nu;
                    }
                }
            }
        }
    }
    return best_u;
}

static int best_move4(const int *dtz, int wk, int b1, int b2, int bk, int stm) {
    int best_u = -1;
    int best_d = (stm == 0) ? 10000 : -1;
    if (stm == 0) {
        int kr = wk >> 3, kf = wk & 7;
        for (int d = 0; d < 8; d++) {
            int nr = kr + KDR[d], nf = kf + KDF[d];
            if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
                int nwk = (nr << 3) + nf;
                if (nwk != b1 && nwk != b2 && !kings_adj(nwk, bk)) {
                    int nu = canon_kbbk_idx(nwk, b1, b2, bk, 1);
                    int nd = dtz[nu];
                    if (nd >= 0 && nd < best_d) {
                        best_d = nd;
                        best_u = nu;
                    }
                }
            }
        }
        int b1r = b1 >> 3, b1f = b1 & 7;
        for (int d = 4; d < 8; d++) {
            int dr = RDR[d], df = RDF[d];
            int nr = b1r + dr, nf = b1f + df;
            while (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
                int nb1 = (nr << 3) + nf;
                if (nb1 == wk || nb1 == bk) break;
                int nu = canon_kbbk_idx(wk, nb1, b2, bk, 1);
                int nd = dtz[nu];
                if (nd >= 0 && nd < best_d) {
                    best_d = nd;
                    best_u = nu;
                }
                nr += dr;
                nf += df;
            }
        }
        int b2r = b2 >> 3, b2f = b2 & 7;
        for (int d = 4; d < 8; d++) {
            int dr = RDR[d], df = RDF[d];
            int nr = b2r + dr, nf = b2f + df;
            while (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
                int nb2 = (nr << 3) + nf;
                if (nb2 == wk || nb2 == bk) break;
                int nu = canon_kbbk_idx(wk, b1, nb2, bk, 1);
                int nd = dtz[nu];
                if (nd >= 0 && nd < best_d) {
                    best_d = nd;
                    best_u = nu;
                }
                nr += dr;
                nf += df;
            }
        }
    } else {
        int br = bk >> 3, bf = bk & 7;
        for (int d = 0; d < 8; d++) {
            int nr = br + KDR[d], nf = bf + KDF[d];
            if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
                int nbk = (nr << 3) + nf;
                if (!kings_adj(wk, nbk) && nbk != b1 && nbk != b2 &&
                    !piece_attacks(b1, wk, nbk, 2) && !piece_attacks(b2, wk, nbk, 2)) {
                    int nu = canon_kbbk_idx(wk, b1, b2, nbk, 0);
                    int nd = dtz[nu];
                    if (nd >= 0 && nd > best_d) {
                        best_d = nd;
                        best_u = nu;
                    }
                }
            }
        }
    }
    return best_u;
}

static ProbeStats run_probes(const int *kqk, const int *krk, const int *kbbk, int scale) {
    ProbeStats ps = {0, 0, 0, 0, fnv_init()};
    uint32_t rng = 0x12345678u;
    int n_each = 256 * scale;
    for (int kind = 0; kind < 3; kind++) {
        const int *tb = (kind == 0) ? kqk : (kind == 1 ? krk : kbbk);
        int nst = (kind == 2) ? NSTATES4 : NSTATES3;
        int found = 0;
        while (found < n_each) {
            rng = (rng * 1664525u + 1013904223u);
            int u = (int)(rng % (uint32_t)nst);
            int d0 = tb[u];
            if (d0 >= 0) {
                found++;
                ps.probes++;
                int wdl = probe_wdl_val(d0, u & 1);
                ps.chk = fnv_mix_u32(ps.chk, (uint32_t)(wdl + 2));
                ps.chk = fnv_mix_u32(ps.chk, (uint32_t)d0);
                int cur = u, cur_d = d0, ok = 1;
                while (cur_d > 0 && ok) {
                    int stm = cur & 1, s = cur >> 1;
                    int nxt = -1;
                    if (kind < 2) {
                        nxt = best_move3(tb, s >> 12, (s >> 6) & 63, s & 63, stm, kind == 0 ? 1 : 0);
                    } else {
                        nxt = best_move4(
                            tb, TRI_SQ[s >> 16], light_sq((s >> 11) & 31),
                            dark_sq((s >> 6) & 31), s & 63, stm
                        );
                    }
                    if (nxt < 0 || tb[nxt] != cur_d - 1) {
                        ok = 0;
                    } else {
                        cur = nxt;
                        cur_d = tb[nxt];
                        ps.plies_sum++;
                    }
                }
                if (ok && cur_d == 0) {
                    ps.rollouts_ok++;
                } else {
                    ps.rollout_err++;
                }
                ps.chk = fnv_mix_u32(ps.chk, (uint32_t)cur);
            }
        }
    }
    return ps;
}

static int ab3(
    int wk, int wp, int bk, int stm, int mode, int depth, int alpha, int beta, int64_t *nodes
) {
    (*nodes)++;
    if (stm == 1) {
        int br = bk >> 3, bf = bk & 7;
        int best = -INF_SCORE;
        int any_move = 0;
        for (int d = 0; d < 8; d++) {
            int nr = br + KDR[d], nf = bf + KDF[d];
            if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
                int nbk = (nr << 3) + nf;
                if (!kings_adj(wk, nbk) && (nbk == wp || !piece_attacks(wp, wk, nbk, mode))) {
                    any_move = 1;
                    int sc = 0;
                    if (nbk != wp && depth > 0) {
                        sc = -ab3(wk, wp, nbk, 0, mode, depth - 1, -beta, -alpha, nodes);
                    }
                    if (sc > best) best = sc;
                    if (best > alpha) alpha = best;
                    if (alpha >= beta) return best;
                }
            }
        }
        if (!any_move) {
            return piece_attacks(wp, wk, bk, mode) ? -(MATE_BASE + depth) : 0;
        }
        return best;
    }
    if (depth == 0) return 0;
    int best = -INF_SCORE;
    int kr = wk >> 3, kf = wk & 7;
    for (int d = 0; d < 8; d++) {
        int nr = kr + KDR[d], nf = kf + KDF[d];
        if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
            int nwk = (nr << 3) + nf;
            if (nwk != wp && !kings_adj(nwk, bk)) {
                int sc = -ab3(nwk, wp, bk, 1, mode, depth - 1, -beta, -alpha, nodes);
                if (sc > best) best = sc;
                if (best > alpha) alpha = best;
                if (alpha >= beta) return best;
            }
        }
    }
    int pr = wp >> 3, pf = wp & 7;
    int ndirs = (mode == 1) ? 8 : 4;
    for (int d = 0; d < ndirs; d++) {
        int dr = RDR[d], df = RDF[d];
        int nr = pr + dr, nf = pf + df;
        while (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
            int nwp = (nr << 3) + nf;
            if (nwp == wk || nwp == bk) break;
            int sc = -ab3(wk, nwp, bk, 1, mode, depth - 1, -beta, -alpha, nodes);
            if (sc > best) best = sc;
            if (best > alpha) alpha = best;
            if (alpha >= beta) return best;
            nr += dr;
            nf += df;
        }
    }
    return best;
}

static int ab4(
    int wk, int b1, int b2, int bk, int stm, int depth, int alpha, int beta, int64_t *nodes
) {
    (*nodes)++;
    if (stm == 1) {
        int br = bk >> 3, bf = bk & 7;
        int best = -INF_SCORE;
        int any_move = 0;
        for (int d = 0; d < 8; d++) {
            int nr = br + KDR[d], nf = bf + KDF[d];
            if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
                int nbk = (nr << 3) + nf;
                if (!kings_adj(wk, nbk)) {
                    int cap = (nbk == b1 || nbk == b2);
                    if (cap || (!piece_attacks(b1, wk, nbk, 2) && !piece_attacks(b2, wk, nbk, 2))) {
                        any_move = 1;
                        int sc = 0;
                        if (!cap && depth > 0) {
                            sc = -ab4(wk, b1, b2, nbk, 0, depth - 1, -beta, -alpha, nodes);
                        }
                        if (sc > best) best = sc;
                        if (best > alpha) alpha = best;
                        if (alpha >= beta) return best;
                    }
                }
            }
        }
        if (!any_move) {
            int chk = piece_attacks(b1, wk, bk, 2) || piece_attacks(b2, wk, bk, 2);
            return chk ? -(MATE_BASE + depth) : 0;
        }
        return best;
    }
    if (depth == 0) return 0;
    int best = -INF_SCORE;
    int kr = wk >> 3, kf = wk & 7;
    for (int d = 0; d < 8; d++) {
        int nr = kr + KDR[d], nf = kf + KDF[d];
        if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
            int nwk = (nr << 3) + nf;
            if (nwk != b1 && nwk != b2 && !kings_adj(nwk, bk)) {
                int sc = -ab4(nwk, b1, b2, bk, 1, depth - 1, -beta, -alpha, nodes);
                if (sc > best) best = sc;
                if (best > alpha) alpha = best;
                if (alpha >= beta) return best;
            }
        }
    }
    int b1r = b1 >> 3, b1f = b1 & 7;
    for (int d = 4; d < 8; d++) {
        int dr = RDR[d], df = RDF[d];
        int nr = b1r + dr, nf = b1f + df;
        while (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
            int nb1 = (nr << 3) + nf;
            if (nb1 == wk || nb1 == bk) break;
            int sc = -ab4(wk, nb1, b2, bk, 1, depth - 1, -beta, -alpha, nodes);
            if (sc > best) best = sc;
            if (best > alpha) alpha = best;
            if (alpha >= beta) return best;
            nr += dr;
            nf += df;
        }
    }
    int b2r = b2 >> 3, b2f = b2 & 7;
    for (int d = 4; d < 8; d++) {
        int dr = RDR[d], df = RDF[d];
        int nr = b2r + dr, nf = b2f + df;
        while (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
            int nb2 = (nr << 3) + nf;
            if (nb2 == wk || nb2 == bk) break;
            int sc = -ab4(wk, b1, nb2, bk, 1, depth - 1, -beta, -alpha, nodes);
            if (sc > best) best = sc;
            if (best > alpha) alpha = best;
            if (alpha >= beta) return best;
            nr += dr;
            nf += df;
        }
    }
    return best;
}

static AbStats run_ab_verify(const int *kqk, const int *krk, const int *kbbk, int scale) {
    AbStats as = {0, 0, 0, fnv_init()};
    uint32_t rng = 0x9e3779b9u;
    int n_each = 12 * scale;
    for (int kind = 0; kind < 3; kind++) {
        const int *tb = (kind == 0) ? kqk : (kind == 1 ? krk : kbbk);
        int nst = (kind == 2) ? NSTATES4 : NSTATES3;
        int found = 0;
        while (found < n_each) {
            rng = (rng * 1664525u + 1013904223u);
            int u = (int)(rng % (uint32_t)nst);
            int d0 = tb[u];
            if (d0 >= 1 && d0 <= 5) {
                found++;
                int stm = u & 1, s = u >> 1;
                int search_depth = 5;
                int sc = 0;
                if (kind < 2) {
                    sc = ab3(
                        s >> 12, (s >> 6) & 63, s & 63, stm, kind == 0 ? 1 : 0, search_depth,
                        -INF_SCORE, INF_SCORE, &as.nodes
                    );
                } else {
                    sc = ab4(
                        TRI_SQ[s >> 16], light_sq((s >> 11) & 31), dark_sq((s >> 6) & 31),
                        s & 63, stm, search_depth, -INF_SCORE, INF_SCORE, &as.nodes
                    );
                }
                int exp_sc = (stm == 0) ? (MATE_BASE + (search_depth - d0))
                                        : -(MATE_BASE + (search_depth - d0));
                if (sc == exp_sc) {
                    as.verified++;
                } else {
                    as.mismatches++;
                }
                as.chk = fnv_mix_u32(as.chk, (uint32_t)(sc + INF_SCORE));
            }
        }
    }
    return as;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (int i = 0; s[i]; i++) {
        if (s[i] < '0' || s[i] > '9') return def_val;
        acc = acc * 10 + (s[i] - '0');
        if (acc > 1000000) return def_val;
    }
    return acc > 0 ? (int)acc : def_val;
}

static void print_tb_line(const char *tag, TbStats st) {
    printf(
        "%s legal_w=%lld wins_w=%lld draws_w=%lld max_dtz_w=%lld "
        "legal_b=%lld losses_b=%lld draws_b=%lld max_dtz_b=%lld fnv64=%08x%08x\n",
        tag, (long long)st.legal_w, (long long)st.wins_w, (long long)st.draws_w,
        (long long)st.max_dtz_w, (long long)st.legal_b, (long long)st.losses_b,
        (long long)st.draws_b, (long long)st.max_dtz_b, st.chk.hi, st.chk.lo
    );
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int *kqk = (int *)malloc((size_t)NSTATES3 * sizeof(int));
    int *krk = (int *)malloc((size_t)NSTATES3 * sizeof(int));
    int *kbbk = (int *)malloc((size_t)NSTATES4 * sizeof(int));
    int *deg = (int *)malloc((size_t)NSTATES4 * sizeof(int));
    int *q = (int *)malloc((size_t)NSTATES4 * sizeof(int));
    if (!kqk || !krk || !kbbk || !deg || !q) return 1;

    gen_tb3(1, kqk, deg, q);
    gen_tb3(0, krk, deg, q);
    gen_tb4(kbbk, deg, q);

    TbStats st_kqk = collect_stats(kqk, NSTATES3);
    TbStats st_krk = collect_stats(krk, NSTATES3);
    TbStats st_kbbk = collect_stats(kbbk, NSTATES4);
    ProbeStats ps = run_probes(kqk, krk, kbbk, scale);
    AbStats as = run_ab_verify(kqk, krk, kbbk, scale);

    Fnv64 total = fnv_init();
    total = fnv_mix_u32(total, st_kqk.chk.hi);
    total = fnv_mix_u32(total, st_kqk.chk.lo);
    total = fnv_mix_u32(total, st_krk.chk.hi);
    total = fnv_mix_u32(total, st_krk.chk.lo);
    total = fnv_mix_u32(total, st_kbbk.chk.hi);
    total = fnv_mix_u32(total, st_kbbk.chk.lo);
    total = fnv_mix_u32(total, ps.chk.hi);
    total = fnv_mix_u32(total, ps.chk.lo);
    total = fnv_mix_u32(total, as.chk.hi);
    total = fnv_mix_u32(total, as.chk.lo);

    printf("chess_syzygy_probe scale=%d kqk_states=%d krk_states=%d kbbk_states=%d\n",
           scale, NSTATES3, NSTATES3, NSTATES4);
    print_tb_line("kqk", st_kqk);
    print_tb_line("krk", st_krk);
    print_tb_line("kbbk", st_kbbk);
    printf("probe total=%lld rollouts_ok=%lld rollout_err=%lld plies_sum=%lld fnv64=%08x%08x\n",
           (long long)ps.probes, (long long)ps.rollouts_ok, (long long)ps.rollout_err,
           (long long)ps.plies_sum, ps.chk.hi, ps.chk.lo);
    printf("ab_verify verified=%lld mismatches=%lld nodes=%lld fnv64=%08x%08x\n",
           (long long)as.verified, (long long)as.mismatches, (long long)as.nodes,
           as.chk.hi, as.chk.lo);
    printf("total fnv64=%08x%08x\n", total.hi, total.lo);

    free(kqk);
    free(krk);
    free(kbbk);
    free(deg);
    free(q);
    return 0;
}
