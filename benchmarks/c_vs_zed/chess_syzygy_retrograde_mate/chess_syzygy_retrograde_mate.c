// Deterministic Syzygy-Style KRK/KQK Retrograde Endgame Tablebase WDL/DTM Solver
// with 8-fold D4 Bitboard Symmetry Canonicalization & Optimal PV Mate-Line Verifier.

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    TRI_N = 10,
    NPOS = 40960,
    NSTATES = 81920,
    N_PROBES = 256,
    DTM_ILLEGAL = -2,
    DTM_UNKNOWN = -1
};

static const int TRI_SQ[TRI_N] = {0, 1, 2, 3, 9, 10, 11, 18, 19, 27};
static const int KDR[8] = {-1, -1, -1, 0, 0, 1, 1, 1};
static const int KDF[8] = {-1, 0, 1, -1, 1, -1, 0, 1};
static const int RDR[8] = {1, 0, -1, 0, 1, 1, -1, -1};
static const int RDF[8] = {0, 1, 0, -1, 1, -1, 1, -1};

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Fnv64;

typedef struct {
    uint32_t lo;
    uint32_t hi;
} Bb;

typedef struct {
    int sym_sq[8 * 64];
    int wk_sym[64];
    int wk_cid[64];
    uint32_t king_lo[64];
    uint32_t king_hi[64];
    uint32_t ray_lo[8 * 64];
    uint32_t ray_hi[8 * 64];
} SymBb;

typedef struct {
    int64_t legal_w;
    int64_t wins_w;
    int64_t draws_w;
    int64_t max_dtm_w;
    int64_t legal_b;
    int64_t losses_b;
    int64_t draws_b;
    int64_t max_dtm_b;
    int64_t sym_ok;
    int64_t pv_mates;
    int64_t pv_plies;
    Fnv64 chk;
} TbStats;

static inline uint32_t blo(int sq) { return sq < 32 ? (1U << sq) : 0U; }
static inline uint32_t bhi(int sq) { return sq >= 32 ? (1U << (sq - 32)) : 0U; }

static inline int hasb(uint32_t lo, uint32_t hi, int sq) {
    return ((lo & blo(sq)) != 0U) || ((hi & bhi(sq)) != 0U);
}

static inline int popc32(uint32_t x) {
    x = x - ((x >> 1) & 0x55555555U);
    x = (x & 0x33333333U) + ((x >> 2) & 0x33333333U);
    x = (x + (x >> 4)) & 0x0F0F0F0FU;
    return (int)((x * 0x01010101U) >> 24);
}

static inline int bscan(uint32_t lo, uint32_t hi, int rev) {
    uint32_t x = 0U;
    int base = -1;
    if (rev) {
        if (hi != 0U) {
            x = hi;
            base = 32;
        } else if (lo != 0U) {
            x = lo;
            base = 0;
        }
    } else {
        if (lo != 0U) {
            x = lo;
            base = 0;
        } else if (hi != 0U) {
            x = hi;
            base = 32;
        }
    }
    if (base < 0) return -1;
    uint32_t v = x;
    int s = 16;
    int r = 0;
    while (s > 0) {
        uint32_t hh = v >> s;
        int tk = rev ? (hh != 0U) : ((v & ((1U << s) - 1U)) == 0U);
        if (tk) {
            v = hh;
            r += s;
        }
        s >>= 1;
    }
    return base + r;
}

static inline Fnv64 fnv_u32(Fnv64 h, uint32_t v) {
    for (int k = 0; k < 4; k++) {
        uint32_t b = (v >> (k * 8)) & 255U;
        uint64_t x = (uint64_t)(h.lo ^ b);
        uint64_t p = x * 435ULL;
        h.hi = (uint32_t)(((uint64_t)h.hi * 435ULL + (p >> 32) + ((x & 0x00FFFFFFULL) << 8)) &
                          0xFFFFFFFFULL);
        h.lo = (uint32_t)(p & 0xFFFFFFFFULL);
    }
    return h;
}

static void init_sym_bb(SymBb *tb) {
    for (int t = 0; t < 8; t++) {
        for (int sq = 0; sq < 64; sq++) {
            int r = sq >> 3;
            int f = sq & 7;
            if ((t & 1) != 0) f = 7 - f;
            if ((t & 2) != 0) r = 7 - r;
            if ((t & 4) != 0) {
                int tmp = r;
                r = f;
                f = tmp;
            }
            tb->sym_sq[t * 64 + sq] = r * 8 + f;
        }
    }
    for (int sq = 0; sq < 64; sq++) {
        int r = sq >> 3;
        int f = sq & 7;
        int t0 = (f >= 4 ? 1 : 0) + (r >= 4 ? 2 : 0);
        int r1 = r >= 4 ? (7 - r) : r;
        int f1 = f >= 4 ? (7 - f) : f;
        int t = (r1 > f1) ? (t0 + 4) : t0;
        int csq = tb->sym_sq[t * 64 + sq];
        int cid = 0;
        for (int i = 0; i < TRI_N; i++) {
            if (TRI_SQ[i] == csq) cid = i;
        }
        tb->wk_sym[sq] = t;
        tb->wk_cid[sq] = cid;

        uint32_t klo = 0U;
        uint32_t khi = 0U;
        for (int d = 0; d < 8; d++) {
            int nr = r + KDR[d];
            int nf = f + KDF[d];
            if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
                int ns = nr * 8 + nf;
                klo |= blo(ns);
                khi |= bhi(ns);
            }
        }
        tb->king_lo[sq] = klo;
        tb->king_hi[sq] = khi;

        for (int d = 0; d < 8; d++) {
            uint32_t rlo = 0U;
            uint32_t rhi = 0U;
            int nr = r + RDR[d];
            int nf = f + RDF[d];
            while (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
                int ns = nr * 8 + nf;
                rlo |= blo(ns);
                rhi |= bhi(ns);
                nr += RDR[d];
                nf += RDF[d];
            }
            tb->ray_lo[d * 64 + sq] = rlo;
            tb->ray_hi[d * 64 + sq] = rhi;
        }
    }
}

static inline Bb slide_atk(const SymBb *tb, int sq, uint32_t olo, uint32_t ohi, int is_queen) {
    int nd = is_queen ? 8 : 4;
    uint32_t alo = 0U;
    uint32_t ahi = 0U;
    for (int d = 0; d < nd; d++) {
        uint32_t rl = tb->ray_lo[d * 64 + sq];
        uint32_t rh = tb->ray_hi[d * 64 + sq];
        uint32_t bl = rl & olo;
        uint32_t bh = rh & ohi;
        if (bl != 0U || bh != 0U) {
            int rev = (d == 2 || d == 3 || d == 6 || d == 7);
            int blk = bscan(bl, bh, rev);
            rl ^= tb->ray_lo[d * 64 + blk];
            rh ^= tb->ray_hi[d * 64 + blk];
        }
        alo |= rl;
        ahi |= rh;
    }
    Bb out = {alo, ahi};
    return out;
}

static inline int canon_idx(const SymBb *tb, int wk, int wp, int bk, int stm) {
    int t = tb->wk_sym[wk];
    int cid = tb->wk_cid[wk];
    int cwp = tb->sym_sq[t * 64 + wp];
    int cbk = tb->sym_sq[t * 64 + bk];
    return ((cid * 64 + cwp) * 64 + cbk) * 2 + stm;
}

static inline int dtm_to_wdl(int d) {
    if (d == DTM_ILLEGAL) return -9;
    if (d == DTM_UNKNOWN) return 0;
    if (d == 0) return -2;
    return (d & 1) ? 2 : -2;
}

static int init_tablebase(const SymBb *tb, int is_queen, int *dtm, int *deg, int *q) {
    int qtail = 0;
    for (int cid = 0; cid < TRI_N; cid++) {
        int wk = TRI_SQ[cid];
        uint32_t wk_lo = blo(wk);
        uint32_t wk_hi = bhi(wk);
        uint32_t wk_alo = tb->king_lo[wk];
        uint32_t wk_ahi = tb->king_hi[wk];
        for (int wp = 0; wp < 64; wp++) {
            int base_wp = (cid * 64 + wp) * 64;
            if (wp == wk) {
                for (int bk = 0; bk < 64; bk++) {
                    int idx = (base_wp + bk) * 2;
                    dtm[idx] = DTM_ILLEGAL;
                    dtm[idx + 1] = DTM_ILLEGAL;
                    deg[idx] = 0;
                    deg[idx + 1] = 0;
                }
                continue;
            }
            Bb wp_atk = slide_atk(tb, wp, wk_lo, wk_hi, is_queen);
            uint32_t att_lo = wk_alo | wp_atk.lo;
            uint32_t att_hi = wk_ahi | wp_atk.hi;
            for (int bk = 0; bk < 64; bk++) {
                int idx_w = (base_wp + bk) * 2;
                int idx_b = idx_w + 1;
                if (bk == wk || bk == wp || hasb(wk_alo, wk_ahi, bk)) {
                    dtm[idx_w] = DTM_ILLEGAL;
                    dtm[idx_b] = DTM_ILLEGAL;
                    deg[idx_w] = 0;
                    deg[idx_b] = 0;
                    continue;
                }
                int in_chk = hasb(wp_atk.lo, wp_atk.hi, bk);
                dtm[idx_w] = in_chk ? DTM_ILLEGAL : DTM_UNKNOWN;
                deg[idx_w] = 0;
                uint32_t safe_lo = tb->king_lo[bk] & ~att_lo;
                uint32_t safe_hi = tb->king_hi[bk] & ~att_hi;
                int cnt = popc32(safe_lo) + popc32(safe_hi);
                deg[idx_b] = cnt;
                if (cnt == 0 && in_chk) {
                    dtm[idx_b] = 0;
                    q[qtail++] = idx_b;
                } else {
                    dtm[idx_b] = DTM_UNKNOWN;
                }
            }
        }
    }
    return qtail;
}

static void solve_retrograde(const SymBb *tb, int is_queen, int *dtm, int *deg, int *q, int qtail) {
    int qhead = 0;
    while (qhead < qtail) {
        int s = q[qhead++];
        int d = dtm[s];
        int stm = s & 1;
        int pos = s >> 1;
        int bk = pos & 63;
        int wp = (pos >> 6) & 63;
        int cid = pos >> 12;
        int wk = TRI_SQ[cid];
        if (stm == 1) {
            uint32_t klo = tb->king_lo[wk] & ~(blo(wp) | blo(bk));
            uint32_t khi = tb->king_hi[wk] & ~(bhi(wp) | bhi(bk));
            while (klo != 0U || khi != 0U) {
                int wkp = bscan(klo, khi, 0);
                klo &= ~blo(wkp);
                khi &= ~bhi(wkp);
                int t = tb->wk_sym[wkp];
                int pcid = tb->wk_cid[wkp];
                int pwp = tb->sym_sq[t * 64 + wp];
                int pbk = tb->sym_sq[t * 64 + bk];
                int pidx = ((pcid * 64 + pwp) * 64 + pbk) * 2;
                if (dtm[pidx] == DTM_UNKNOWN) {
                    dtm[pidx] = d + 1;
                    q[qtail++] = pidx;
                }
                if (pcid == 0 || pcid == 4 || pcid == 7 || pcid == 9) {
                    int twp = tb->sym_sq[256 + pwp];
                    int tbk = tb->sym_sq[256 + pbk];
                    int tidx = ((pcid * 64 + twp) * 64 + tbk) * 2;
                    if (dtm[tidx] == DTM_UNKNOWN) {
                        dtm[tidx] = d + 1;
                        q[qtail++] = tidx;
                    }
                }
            }
            uint32_t olo = blo(wk) | blo(bk);
            uint32_t ohi = bhi(wk) | bhi(bk);
            Bb patk = slide_atk(tb, wp, olo, ohi, is_queen);
            uint32_t plo = patk.lo & ~olo;
            uint32_t phi = patk.hi & ~ohi;
            int base_cid = cid * 4096;
            while (plo != 0U || phi != 0U) {
                int wpp = bscan(plo, phi, 0);
                plo &= ~blo(wpp);
                phi &= ~bhi(wpp);
                int pidx = (base_cid + wpp * 64 + bk) * 2;
                if (dtm[pidx] == DTM_UNKNOWN) {
                    dtm[pidx] = d + 1;
                    q[qtail++] = pidx;
                }
            }
        } else {
            uint32_t blo_m = tb->king_lo[bk] & ~(blo(wk) | blo(wp));
            uint32_t bhi_m = tb->king_hi[bk] & ~(bhi(wk) | bhi(wp));
            int base_wp = (cid * 64 + wp) * 64;
            while (blo_m != 0U || bhi_m != 0U) {
                int bkp = bscan(blo_m, bhi_m, 0);
                blo_m &= ~blo(bkp);
                bhi_m &= ~bhi(bkp);
                int pidx = (base_wp + bkp) * 2 + 1;
                if (dtm[pidx] == DTM_UNKNOWN) {
                    int nd = deg[pidx] - 1;
                    deg[pidx] = nd;
                    if (nd == 0) {
                        dtm[pidx] = d + 1;
                        q[qtail++] = pidx;
                    }
                }
            }
        }
    }
}

static void step_pv(const SymBb *tb, int is_queen, const int *dtm, int *wk, int *wp, int *bk,
                    int *stm, int cur_d, int *ok) {
    int cwk = *wk;
    int cwp = *wp;
    int cbk = *bk;
    int tgt = cur_d - 1;
    *ok = 0;
    if (*stm == 0) {
        uint32_t klo = tb->king_lo[cwk] & ~(blo(cwp) | blo(cbk));
        uint32_t khi = tb->king_hi[cwk] & ~(bhi(cwp) | bhi(cbk));
        while (klo != 0U || khi != 0U) {
            int nw = bscan(klo, khi, 0);
            klo &= ~blo(nw);
            khi &= ~bhi(nw);
            if (dtm[canon_idx(tb, nw, cwp, cbk, 1)] == tgt) {
                *wk = nw;
                *stm = 1;
                *ok = 1;
                return;
            }
        }
        uint32_t olo = blo(cwk) | blo(cbk);
        uint32_t ohi = bhi(cwk) | bhi(cbk);
        Bb patk = slide_atk(tb, cwp, olo, ohi, is_queen);
        uint32_t plo = patk.lo & ~olo;
        uint32_t phi = patk.hi & ~ohi;
        while (plo != 0U || phi != 0U) {
            int np = bscan(plo, phi, 0);
            plo &= ~blo(np);
            phi &= ~bhi(np);
            if (dtm[canon_idx(tb, cwk, np, cbk, 1)] == tgt) {
                *wp = np;
                *stm = 1;
                *ok = 1;
                return;
            }
        }
    } else {
        Bb wp_atk = slide_atk(tb, cwp, blo(cwk), bhi(cwk), is_queen);
        uint32_t att_lo = tb->king_lo[cwk] | wp_atk.lo | blo(cwp);
        uint32_t att_hi = tb->king_hi[cwk] | wp_atk.hi | bhi(cwp);
        uint32_t mlo = tb->king_lo[cbk] & ~att_lo;
        uint32_t mhi = tb->king_hi[cbk] & ~att_hi;
        while (mlo != 0U || mhi != 0U) {
            int nb = bscan(mlo, mhi, 0);
            mlo &= ~blo(nb);
            mhi &= ~bhi(nb);
            if (dtm[canon_idx(tb, cwk, cwp, nb, 0)] == tgt) {
                *bk = nb;
                *stm = 0;
                *ok = 1;
                return;
            }
        }
    }
}

static TbStats collect_and_probe(const SymBb *tb, int is_queen, const int *dtm, int round_id) {
    TbStats st = {0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, {3421674724U, 2216829733U}};
    for (int i = 0; i < NSTATES; i++) {
        int d = dtm[i];
        st.chk = fnv_u32(st.chk, (uint32_t)(d + 4));
        if (d == DTM_ILLEGAL) continue;
        if ((i & 1) == 0) {
            st.legal_w++;
            if (d == DTM_UNKNOWN) {
                st.draws_w++;
            } else {
                st.wins_w++;
                if (d > st.max_dtm_w) st.max_dtm_w = d;
            }
        } else {
            st.legal_b++;
            if (d == DTM_UNKNOWN) {
                st.draws_b++;
            } else {
                st.losses_b++;
                if (d > st.max_dtm_b) st.max_dtm_b = d;
            }
        }
    }

    uint32_t rng = (uint32_t)(0x9E3779B9U ^ ((uint32_t)(round_id + 1) * 2654435761U) ^
                              ((uint32_t)is_queen * 2246822519U));
    int probed = 0;
    while (probed < N_PROBES) {
        rng = rng * 1664525U + 1013904223U;
        int wk = (int)((rng >> 26) & 63U);
        int wp = (int)((rng >> 20) & 63U);
        int bk = (int)((rng >> 14) & 63U);
        int stm = (int)((rng >> 13) & 1U);
        int d0 = dtm[canon_idx(tb, wk, wp, bk, stm)];
        if (d0 == DTM_ILLEGAL) continue;
        probed++;
        int wdl0 = dtm_to_wdl(d0);
        int all_eq = 1;
        for (int t = 0; t < 8; t++) {
            int twk = tb->sym_sq[t * 64 + wk];
            int twp = tb->sym_sq[t * 64 + wp];
            int tbk = tb->sym_sq[t * 64 + bk];
            int dt = dtm[canon_idx(tb, twk, twp, tbk, stm)];
            if (dt != d0 || dtm_to_wdl(dt) != wdl0) all_eq = 0;
        }
        if (all_eq) st.sym_ok++;
        st.chk = fnv_u32(st.chk, (uint32_t)((wk << 12) ^ (wp << 6) ^ bk ^ (d0 + 4)));
        if (d0 > 0) {
            int pwk = wk;
            int pwp = wp;
            int pbk = bk;
            int pstm = stm;
            int cd = d0;
            while (cd > 0) {
                int ok = 0;
                step_pv(tb, is_queen, dtm, &pwk, &pwp, &pbk, &pstm, cd, &ok);
                if (!ok) break;
                st.pv_plies++;
                cd--;
                st.chk = fnv_u32(st.chk, (uint32_t)((pwk << 12) ^ (pwp << 6) ^ pbk ^ cd));
            }
            if (cd == 0 && dtm[canon_idx(tb, pwk, pwp, pbk, pstm)] == 0) st.pv_mates++;
        }
    }
    return st;
}

static int parse_scale(const char *s) {
    int a = 0;
    int i = 0;
    if (!s || s[0] == '\0') return 1;
    while (s[i] != '\0') {
        int b = (int)(unsigned char)s[i] - 48;
        if (b < 0 || b > 9 || a > 1000000) return 1;
        a = a * 10 + b;
        i++;
    }
    return (a > 0 && a <= 1000000) ? a : 1;
}

int main(int argc, char **argv) {
    int scale = argc > 1 ? parse_scale(argv[1]) : 1;
    int rounds = 2 * scale;
    SymBb tb;
    init_sym_bb(&tb);

    int *dtm = (int *)malloc((size_t)NSTATES * sizeof(int));
    int *deg = (int *)malloc((size_t)NSTATES * sizeof(int));
    int *q = (int *)malloc((size_t)NSTATES * sizeof(int));
    if (!dtm || !deg || !q) return 1;

    Fnv64 tot = {3421674724U, 2216829733U};
    TbStats krk = {0};
    TbStats kqk = {0};
    int64_t tot_sym_ok = 0;
    int64_t tot_pv_mates = 0;
    int64_t tot_pv_plies = 0;

    for (int r = 0; r < rounds; r++) {
        int qt0 = init_tablebase(&tb, 0, dtm, deg, q);
        solve_retrograde(&tb, 0, dtm, deg, q, qt0);
        krk = collect_and_probe(&tb, 0, dtm, r);

        int qt1 = init_tablebase(&tb, 1, dtm, deg, q);
        solve_retrograde(&tb, 1, dtm, deg, q, qt1);
        kqk = collect_and_probe(&tb, 1, dtm, r);

        tot_sym_ok += krk.sym_ok + kqk.sym_ok;
        tot_pv_mates += krk.pv_mates + kqk.pv_mates;
        tot_pv_plies += krk.pv_plies + kqk.pv_plies;
        tot = fnv_u32(tot, krk.chk.hi);
        tot = fnv_u32(tot, krk.chk.lo);
        tot = fnv_u32(tot, kqk.chk.hi);
        tot = fnv_u32(tot, kqk.chk.lo);
    }

    printf("chess_syzygy_retrograde_mate scale=%d rounds=%d states=%d probes=%d\n",
           scale, rounds, NSTATES, N_PROBES);
    printf("krk legal_w=%lld wins_w=%lld draws_w=%lld max_dtm_w=%lld"
           " legal_b=%lld losses_b=%lld draws_b=%lld max_dtm_b=%lld\n",
           (long long)krk.legal_w, (long long)krk.wins_w, (long long)krk.draws_w,
           (long long)krk.max_dtm_w, (long long)krk.legal_b, (long long)krk.losses_b,
           (long long)krk.draws_b, (long long)krk.max_dtm_b);
    printf("kqk legal_w=%lld wins_w=%lld draws_w=%lld max_dtm_w=%lld"
           " legal_b=%lld losses_b=%lld draws_b=%lld max_dtm_b=%lld\n",
           (long long)kqk.legal_w, (long long)kqk.wins_w, (long long)kqk.draws_w,
           (long long)kqk.max_dtm_w, (long long)kqk.legal_b, (long long)kqk.losses_b,
           (long long)kqk.draws_b, (long long)kqk.max_dtm_b);
    printf("verify sym_ok=%lld pv_mates=%lld pv_plies=%lld fnv64=%08x%08x\n",
           (long long)tot_sym_ok, (long long)tot_pv_mates, (long long)tot_pv_plies,
           tot.hi, tot.lo);

    free(q);
    free(deg);
    free(dtm);
    return 0;
}
