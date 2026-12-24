/*
 * Retrograde 3-Piece Chess Endgame Tablebase Generator (KRK & KQK).
 *
 * Computes exact Distance-To-Mate (DTM, in plies) over all 64*64*64*2 = 524,288
 * (white_king, white_piece, black_king, side_to_move) board states via retrograde
 * BFS, building deterministic mate-distance histograms and split 64-bit FNV-1a
 * checksums. Bit-identical to chess_endgame_tb_gen.zed.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define NSTATES 524288
#define MAX_HIST 40

static const int KDR[8] = {-1, -1, -1, 0, 0, 1, 1, 1};
static const int KDF[8] = {-1, 0, 1, -1, 1, -1, 0, 1};
static const int RDR[8] = {-1, 1, 0, 0, -1, -1, 1, 1};
static const int RDF[8] = {0, 0, -1, 1, -1, 1, -1, 1};

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Fnv64;

typedef struct {
    int legal_w;
    int wins_w;
    int draws_w;
    int max_dtm_w;
    int legal_b;
    int losses_b;
    int draws_b;
    int max_dtm_b;
    int hist[MAX_HIST];
    Fnv64 chk;
} TbStats;

static int iabs_val(int x) { return x < 0 ? -x : x; }

static int kings_adj(int a, int b) {
    int dr = iabs_val((a >> 3) - (b >> 3));
    int df = iabs_val((a & 7) - (b & 7));
    return dr <= 1 && df <= 1;
}

static int between_strict(int x, int a, int b) {
    return (x > a && x < b) || (x > b && x < a);
}

static int piece_attacks(int wp, int wk, int tgt, int is_queen) {
    if (wp == tgt) {
        return 0;
    }
    int pr = wp >> 3;
    int pf = wp & 7;
    int tr = tgt >> 3;
    int tf = tgt & 7;
    int kr = wk >> 3;
    int kf = wk & 7;
    if (pr == tr) {
        return !(kr == pr && between_strict(kf, pf, tf));
    }
    if (pf == tf) {
        return !(kf == pf && between_strict(kr, pr, tr));
    }
    if (is_queen == 1) {
        int dr = tr - pr;
        int df = tf - pf;
        if (dr == df) {
            return !((kr - pr) == (kf - pf) && between_strict(kr, pr, tr));
        }
        if (dr == -df) {
            return !((kr - pr) == -(kf - pf) && between_strict(kr, pr, tr));
        }
    }
    return 0;
}

static Fnv64 fnv_mix_byte(Fnv64 h, uint32_t b) {
    uint32_t lo1 = h.lo ^ (b & 255u);
    uint64_t tlo = (uint64_t)lo1 * 435u;
    uint32_t nhi = (uint32_t)(((uint64_t)h.hi * 435u + (uint64_t)lo1 * 256u + (tlo >> 32)) & 0xffffffffu);
    uint32_t nlo = (uint32_t)(tlo & 0xffffffffu);
    Fnv64 r = {nhi, nlo};
    return r;
}

static Fnv64 fnv_mix_u32(Fnv64 h, uint32_t v) {
    h = fnv_mix_byte(h, v & 255u);
    h = fnv_mix_byte(h, (v >> 8) & 255u);
    h = fnv_mix_byte(h, (v >> 16) & 255u);
    h = fnv_mix_byte(h, (v >> 24) & 255u);
    return h;
}

static int count_black_moves(int wk, int wp, int bk, int is_queen) {
    int br = bk >> 3;
    int bf = bk & 7;
    int cnt = 0;
    for (int d = 0; d < 8; d++) {
        int nr = br + KDR[d];
        int nf = bf + KDF[d];
        if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
            int nbk = (nr << 3) + nf;
            if (!kings_adj(wk, nbk)) {
                if (nbk == wp || !piece_attacks(wp, wk, nbk, is_queen)) {
                    cnt++;
                }
            }
        }
    }
    return cnt;
}

static int init_tablebase(int is_queen, int32_t *dtm, int32_t *deg, int32_t *q) {
    int qtail = 0;
    for (int wk = 0; wk < 64; wk++) {
        for (int wp = 0; wp < 64; wp++) {
            for (int bk = 0; bk < 64; bk++) {
                int base = (wk << 13) + (wp << 7) + (bk << 1);
                if (wk == wp || wk == bk || wp == bk || kings_adj(wk, bk)) {
                    dtm[base] = -2;
                    dtm[base + 1] = -2;
                    deg[base] = 0;
                    deg[base + 1] = 0;
                } else {
                    int in_chk = piece_attacks(wp, wk, bk, is_queen);
                    dtm[base] = in_chk ? -2 : -1;
                    deg[base] = 0;
                    int cnt = count_black_moves(wk, wp, bk, is_queen);
                    deg[base + 1] = cnt;
                    if (cnt == 0 && in_chk) {
                        dtm[base + 1] = 0;
                        q[qtail++] = base + 1;
                    } else {
                        dtm[base + 1] = -1;
                    }
                }
            }
        }
    }
    return qtail;
}

static void run_retro_bfs(int is_queen, int32_t *dtm, int32_t *deg, int32_t *q, int qtail) {
    int ndirs = is_queen == 1 ? 8 : 4;
    int qhead = 0;
    while (qhead < qtail) {
        int u = q[qhead++];
        int du = dtm[u];
        int stm = u & 1;
        int bk = (u >> 1) & 63;
        int wp = (u >> 7) & 63;
        int wk = u >> 13;
        if (stm == 1) {
            int kr = wk >> 3;
            int kf = wk & 7;
            for (int d = 0; d < 8; d++) {
                int nr = kr + KDR[d];
                int nf = kf + KDF[d];
                if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
                    int pwk = (nr << 3) + nf;
                    int p = (pwk << 13) + (wp << 7) + (bk << 1);
                    if (dtm[p] == -1) {
                        dtm[p] = du + 1;
                        q[qtail++] = p;
                    }
                }
            }
            int pr = wp >> 3;
            int pf = wp & 7;
            for (int d = 0; d < ndirs; d++) {
                int dr = RDR[d];
                int df = RDF[d];
                int nr = pr + dr;
                int nf = pf + df;
                while (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
                    int pwp = (nr << 3) + nf;
                    if (pwp == wk || pwp == bk) {
                        break;
                    }
                    int p = (wk << 13) + (pwp << 7) + (bk << 1);
                    if (dtm[p] == -1) {
                        dtm[p] = du + 1;
                        q[qtail++] = p;
                    }
                    nr += dr;
                    nf += df;
                }
            }
        } else {
            int br = bk >> 3;
            int bf = bk & 7;
            for (int d = 0; d < 8; d++) {
                int nr = br + KDR[d];
                int nf = bf + KDF[d];
                if (nr >= 0 && nr < 8 && nf >= 0 && nf < 8) {
                    int pbk = (nr << 3) + nf;
                    int p = (wk << 13) + (wp << 7) + (pbk << 1) + 1;
                    if (dtm[p] == -1) {
                        int nd = deg[p] - 1;
                        deg[p] = nd;
                        if (nd == 0) {
                            dtm[p] = du + 1;
                            q[qtail++] = p;
                        }
                    }
                }
            }
        }
    }
}

static TbStats summarize_tb(const int32_t *dtm) {
    TbStats st;
    st.legal_w = 0;
    st.wins_w = 0;
    st.draws_w = 0;
    st.max_dtm_w = 0;
    st.legal_b = 0;
    st.losses_b = 0;
    st.draws_b = 0;
    st.max_dtm_b = 0;
    for (int k = 0; k < MAX_HIST; k++) {
        st.hist[k] = 0;
    }
    Fnv64 chk = {3421674724u, 2216829733u};
    for (int i = 0; i < NSTATES; i++) {
        int v = dtm[i];
        chk = fnv_mix_byte(chk, (uint32_t)(v + 3));
        if (v != -2) {
            if ((i & 1) == 0) {
                st.legal_w++;
                if (v >= 0) {
                    st.wins_w++;
                    if (v > st.max_dtm_w) {
                        st.max_dtm_w = v;
                    }
                    if (v < MAX_HIST) {
                        st.hist[v]++;
                    }
                } else {
                    st.draws_w++;
                }
            } else {
                st.legal_b++;
                if (v >= 0) {
                    st.losses_b++;
                    if (v > st.max_dtm_b) {
                        st.max_dtm_b = v;
                    }
                    if (v < MAX_HIST) {
                        st.hist[v]++;
                    }
                } else {
                    st.draws_b++;
                }
            }
        }
    }
    st.chk = chk;
    return st;
}

static int parse_pos_int(const char *s, int def_val) {
    if (s == NULL || s[0] == '\0') {
        return def_val;
    }
    int acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        unsigned char c = (unsigned char)s[i];
        if (c < '0' || c > '9') {
            return def_val;
        }
        int next = acc * 10 + (int)(c - '0');
        if (next > 1000000) {
            return def_val;
        }
        acc = next;
    }
    return acc > 0 ? acc : def_val;
}

static void print_hist_line(const char *tag, const int *hist, int max_dtm) {
    printf("%s", tag);
    for (int d = 0; d <= max_dtm && d < MAX_HIST; d++) {
        printf(" %d:%d", d, hist[d]);
    }
    printf("\n");
}

int main(int argc, char **argv) {
    int scale = argc > 1 ? parse_pos_int(argv[1], 1) : 1;
    int rounds = scale;

    int32_t *dtm = (int32_t *)malloc((size_t)NSTATES * sizeof(int32_t));
    int32_t *deg = (int32_t *)malloc((size_t)NSTATES * sizeof(int32_t));
    int32_t *q = (int32_t *)malloc((size_t)NSTATES * sizeof(int32_t));
    if (dtm == NULL || deg == NULL || q == NULL) {
        free(dtm);
        free(deg);
        free(q);
        return 1;
    }

    TbStats krk_last;
    TbStats kqk_last;
    Fnv64 total = {3421674724u, 2216829733u};
    for (int r = 0; r < rounds; r++) {
        int qt0 = init_tablebase(0, dtm, deg, q);
        run_retro_bfs(0, dtm, deg, q, qt0);
        krk_last = summarize_tb(dtm);
        total = fnv_mix_u32(total, (uint32_t)r);
        total = fnv_mix_u32(total, krk_last.chk.hi);
        total = fnv_mix_u32(total, krk_last.chk.lo);

        int qt1 = init_tablebase(1, dtm, deg, q);
        run_retro_bfs(1, dtm, deg, q, qt1);
        kqk_last = summarize_tb(dtm);
        total = fnv_mix_u32(total, kqk_last.chk.hi);
        total = fnv_mix_u32(total, kqk_last.chk.lo);
    }

    printf("chess_endgame_tb_gen scale=%d rounds=%d states=%d\n", scale, rounds, NSTATES);
    printf("krk legal_w=%d wins_w=%d draws_w=%d max_dtm_w=%d legal_b=%d losses_b=%d draws_b=%d max_dtm_b=%d fnv64=%08x%08x\n",
           krk_last.legal_w, krk_last.wins_w, krk_last.draws_w, krk_last.max_dtm_w,
           krk_last.legal_b, krk_last.losses_b, krk_last.draws_b, krk_last.max_dtm_b,
           krk_last.chk.hi, krk_last.chk.lo);
    print_hist_line("krk_hist", krk_last.hist, krk_last.max_dtm_b);
    printf("kqk legal_w=%d wins_w=%d draws_w=%d max_dtm_w=%d legal_b=%d losses_b=%d draws_b=%d max_dtm_b=%d fnv64=%08x%08x\n",
           kqk_last.legal_w, kqk_last.wins_w, kqk_last.draws_w, kqk_last.max_dtm_w,
           kqk_last.legal_b, kqk_last.losses_b, kqk_last.draws_b, kqk_last.max_dtm_b,
           kqk_last.chk.hi, kqk_last.chk.lo);
    print_hist_line("kqk_hist", kqk_last.hist, kqk_last.max_dtm_b);
    printf("total fnv64=%08x%08x\n", total.hi, total.lo);

    free(dtm);
    free(deg);
    free(q);
    return 0;
}
