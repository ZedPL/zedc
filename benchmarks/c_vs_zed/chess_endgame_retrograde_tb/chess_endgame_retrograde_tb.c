/*
 * Deterministic K+R vs K Retrograde Chess Endgame Tablebase (DTM) Generator
 * and Optimal Playout Verifier.
 *
 * Computes exact Distance-To-Mate (DTM) for all 8x8 K+R vs K positions
 * (524,288 half-move states) via retrograde BFS, plus scale-1..N multi-pass
 * obstacle-square variants for deterministic workload scaling.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BOARD_N = 8,
    N_SQ = 64,
    N_HALF = 262144,
    N_STATES = 524288,
    PLAYOUT_SAMPLES = 64
};

typedef struct {
    uint64_t hi;
    uint64_t lo;
} Hash64;

static const uint64_t FNV_INIT_HI = 3421674724ULL;
static const uint64_t FNV_INIT_LO = 2216829733ULL;
static const uint64_t M32 = 4294967295ULL;

static Hash64 fnv64_byte(Hash64 h, uint64_t b) {
    uint64_t x = h.lo ^ (b & 255ULL);
    uint64_t p = x * 435ULL;
    Hash64 out;
    out.hi = (h.hi * 435ULL + (p >> 32) + ((x & 16777215ULL) << 8)) & M32;
    out.lo = p & M32;
    return out;
}

static Hash64 fnv64_u32(Hash64 h, uint64_t v) {
    h = fnv64_byte(h, v);
    h = fnv64_byte(h, v >> 8);
    h = fnv64_byte(h, v >> 16);
    h = fnv64_byte(h, v >> 24);
    return h;
}

static Hash64 fnv64_i64(Hash64 h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h = fnv64_byte(h, u >> (k * 8));
    }
    return h;
}

static int iabs_int(int x) {
    return x < 0 ? -x : x;
}

static int kings_adj(int a, int b) {
    int dr = iabs_int((a >> 3) - (b >> 3));
    int dc = iabs_int((a & 7) - (b & 7));
    return dr <= 1 && dc <= 1;
}

static int rook_attacks(int wr, int target, int wk, int blocked) {
    if (wr == target) {
        return 0;
    }
    int rr = wr >> 3;
    int rc = wr & 7;
    int tr = target >> 3;
    int tc = target & 7;
    if (rr == tr) {
        int lo = wr < target ? wr : target;
        int hi = wr < target ? target : wr;
        if (wk > lo && wk < hi) {
            return 0;
        }
        if (blocked >= 0 && blocked > lo && blocked < hi) {
            return 0;
        }
        return 1;
    }
    if (rc == tc) {
        int lo = wr < target ? wr : target;
        int hi = wr < target ? target : wr;
        if ((wk & 7) == rc && wk > lo && wk < hi) {
            return 0;
        }
        if (blocked >= 0 && (blocked & 7) == rc && blocked > lo && blocked < hi) {
            return 0;
        }
        return 1;
    }
    return 0;
}

static int bk_can_move_to(int wk, int wr, int nbk, int blocked) {
    if (nbk == blocked || kings_adj(wk, nbk)) {
        return 0;
    }
    if (nbk == wr) {
        return 1;
    }
    return !rook_attacks(wr, nbk, wk, blocked);
}

static int count_bk_moves(int wk, int wr, int bk, int blocked) {
    int r = bk >> 3;
    int c = bk & 7;
    int cnt = 0;
    for (int dr = -1; dr <= 1; dr++) {
        int nr = r + dr;
        if (nr < 0 || nr >= BOARD_N) {
            continue;
        }
        for (int dc = -1; dc <= 1; dc++) {
            if (dr == 0 && dc == 0) {
                continue;
            }
            int nc = c + dc;
            if (nc < 0 || nc >= BOARD_N) {
                continue;
            }
            int nbk = (nr << 3) | nc;
            if (bk_can_move_to(wk, wr, nbk, blocked)) {
                cnt++;
            }
        }
    }
    return cnt;
}

typedef struct {
    int64_t legal_w;
    int64_t legal_b;
    int64_t mates;
    int64_t stales;
    int64_t won_w;
    int64_t draw_w;
    int64_t lost_b;
    int64_t draw_b;
    int64_t sum_dtm_w;
    int64_t sum_dtm_b;
    int64_t max_w;
    int64_t max_b;
    int64_t playouts_ok;
    int64_t total_plies;
    Hash64 h;
} PassResult;

static int find_best_wtm_move(const int *dtm, int wk, int wr, int bk, int blocked) {
    int best_sid = -1;
    int best_d = 1000000;
    int wkr = wk >> 3;
    int wkc = wk & 7;
    for (int dr = -1; dr <= 1; dr++) {
        int nr = wkr + dr;
        if (nr < 0 || nr >= BOARD_N) {
            continue;
        }
        for (int dc = -1; dc <= 1; dc++) {
            if (dr == 0 && dc == 0) {
                continue;
            }
            int nc = wkc + dc;
            if (nc < 0 || nc >= BOARD_N) {
                continue;
            }
            int nwk = (nr << 3) | nc;
            if (nwk == blocked || nwk == wr || nwk == bk) {
                continue;
            }
            int ns = (((nwk * N_SQ + wr) * N_SQ + bk) << 1) | 1;
            int nd = dtm[ns];
            if (nd >= 0 && nd < best_d) {
                best_d = nd;
                best_sid = ns;
            }
        }
    }
    static const int ddirs[4][2] = {{-1, 0}, {1, 0}, {0, -1}, {0, 1}};
    int wrr = wr >> 3;
    int wrc = wr & 7;
    for (int di = 0; di < 4; di++) {
        int dr = ddirs[di][0];
        int dc = ddirs[di][1];
        int r = wrr + dr;
        int c = wrc + dc;
        while (r >= 0 && r < BOARD_N && c >= 0 && c < BOARD_N) {
            int nwr = (r << 3) | c;
            if (nwr == blocked || nwr == wk || nwr == bk) {
                break;
            }
            int ns = (((wk * N_SQ + nwr) * N_SQ + bk) << 1) | 1;
            int nd = dtm[ns];
            if (nd >= 0 && nd < best_d) {
                best_d = nd;
                best_sid = ns;
            }
            r += dr;
            c += dc;
        }
    }
    return best_sid;
}

static int find_best_btm_move(const int *dtm, int wk, int wr, int bk, int blocked) {
    int best_sid = -1;
    int best_d = -1;
    int bkr = bk >> 3;
    int bkc = bk & 7;
    for (int dr = -1; dr <= 1; dr++) {
        int nr = bkr + dr;
        if (nr < 0 || nr >= BOARD_N) {
            continue;
        }
        for (int dc = -1; dc <= 1; dc++) {
            if (dr == 0 && dc == 0) {
                continue;
            }
            int nc = bkc + dc;
            if (nc < 0 || nc >= BOARD_N) {
                continue;
            }
            int nbk = (nr << 3) | nc;
            if (nbk == blocked || nbk == wk || nbk == wr) {
                continue;
            }
            int ns = ((wk * N_SQ + wr) * N_SQ + nbk) << 1;
            int nd = dtm[ns];
            if (nd >= 0 && nd > best_d) {
                best_d = nd;
                best_sid = ns;
            }
        }
    }
    return best_sid;
}

static PassResult run_pass(int pass_idx, int *dtm, int *out_deg, int *queue, Hash64 h_in) {
    int blocked = pass_idx == 0 ? -1 : ((pass_idx * 19 + 9) % N_SQ);
    for (int i = 0; i < N_STATES; i++) {
        dtm[i] = -2;
    }
    for (int i = 0; i < N_HALF; i++) {
        out_deg[i] = 0;
    }

    int q_head = 0;
    int q_tail = 0;
    int64_t legal_w = 0;
    int64_t legal_b = 0;
    int64_t mates = 0;
    int64_t stales = 0;

    for (int wk = 0; wk < N_SQ; wk++) {
        if (wk == blocked) {
            continue;
        }
        for (int wr = 0; wr < N_SQ; wr++) {
            if (wr == blocked || wr == wk) {
                continue;
            }
            for (int bk = 0; bk < N_SQ; bk++) {
                if (bk == blocked || bk == wk || bk == wr || kings_adj(wk, bk)) {
                    continue;
                }
                int half = (wk * N_SQ + wr) * N_SQ + bk;
                int in_chk = rook_attacks(wr, bk, wk, blocked);
                if (!in_chk) {
                    dtm[half << 1] = -1;
                    legal_w++;
                }
                int sid_b = (half << 1) | 1;
                legal_b++;
                int deg = count_bk_moves(wk, wr, bk, blocked);
                out_deg[half] = deg;
                if (deg == 0) {
                    if (in_chk) {
                        dtm[sid_b] = 0;
                        queue[q_tail++] = sid_b;
                        mates++;
                    } else {
                        dtm[sid_b] = -1;
                        stales++;
                    }
                } else {
                    dtm[sid_b] = -1;
                }
            }
        }
    }

    static const int ddirs[4][2] = {{-1, 0}, {1, 0}, {0, -1}, {0, 1}};
    while (q_head < q_tail) {
        int sid = queue[q_head++];
        int d = dtm[sid];
        int stm = sid & 1;
        int half = sid >> 1;
        int bk = half & 63;
        int wr = (half >> 6) & 63;
        int wk = (half >> 12) & 63;

        if (stm == 1) {
            int wkr = wk >> 3;
            int wkc = wk & 7;
            for (int dr = -1; dr <= 1; dr++) {
                int nr = wkr + dr;
                if (nr < 0 || nr >= BOARD_N) {
                    continue;
                }
                for (int dc = -1; dc <= 1; dc++) {
                    if (dr == 0 && dc == 0) {
                        continue;
                    }
                    int nc = wkc + dc;
                    if (nc < 0 || nc >= BOARD_N) {
                        continue;
                    }
                    int pwk = (nr << 3) | nc;
                    if (pwk == blocked || pwk == wr || pwk == bk) {
                        continue;
                    }
                    int p_sid = ((pwk * N_SQ + wr) * N_SQ + bk) << 1;
                    if (dtm[p_sid] == -1) {
                        dtm[p_sid] = d + 1;
                        queue[q_tail++] = p_sid;
                    }
                }
            }
            int wrr = wr >> 3;
            int wrc = wr & 7;
            for (int di = 0; di < 4; di++) {
                int dr = ddirs[di][0];
                int dc = ddirs[di][1];
                int r = wrr + dr;
                int c = wrc + dc;
                while (r >= 0 && r < BOARD_N && c >= 0 && c < BOARD_N) {
                    int pwr = (r << 3) | c;
                    if (pwr == blocked || pwr == wk || pwr == bk) {
                        break;
                    }
                    int p_sid = ((wk * N_SQ + pwr) * N_SQ + bk) << 1;
                    if (dtm[p_sid] == -1) {
                        dtm[p_sid] = d + 1;
                        queue[q_tail++] = p_sid;
                    }
                    r += dr;
                    c += dc;
                }
            }
        } else {
            int bkr = bk >> 3;
            int bkc = bk & 7;
            for (int dr = -1; dr <= 1; dr++) {
                int nr = bkr + dr;
                if (nr < 0 || nr >= BOARD_N) {
                    continue;
                }
                for (int dc = -1; dc <= 1; dc++) {
                    if (dr == 0 && dc == 0) {
                        continue;
                    }
                    int nc = bkc + dc;
                    if (nc < 0 || nc >= BOARD_N) {
                        continue;
                    }
                    int pbk = (nr << 3) | nc;
                    if (pbk == blocked || pbk == wk || pbk == wr) {
                        continue;
                    }
                    int p_half = (wk * N_SQ + wr) * N_SQ + pbk;
                    int p_sid = (p_half << 1) | 1;
                    if (dtm[p_sid] == -1) {
                        int nd = out_deg[p_half] - 1;
                        out_deg[p_half] = nd;
                        if (nd == 0) {
                            dtm[p_sid] = d + 1;
                            queue[q_tail++] = p_sid;
                        }
                    }
                }
            }
        }
    }

    Hash64 h = h_in;
    uint64_t acc = 0;
    int cnt = 0;
    int64_t won_w = 0;
    int64_t draw_w = 0;
    int64_t lost_b = 0;
    int64_t draw_b = 0;
    int64_t sum_dtm_w = 0;
    int64_t sum_dtm_b = 0;
    int64_t max_w = 0;
    int64_t max_b = 0;
    int max_w_sid = 0;

    for (int sid = 0; sid < N_STATES; sid++) {
        int dv = dtm[sid];
        acc = (acc * 131ULL + (uint64_t)(dv + 2)) & M32;
        cnt++;
        if (cnt == 64) {
            h = fnv64_u32(h, acc);
            acc = 0;
            cnt = 0;
        }
        if (dv != -2) {
            if ((sid & 1) == 0) {
                if (dv > 0) {
                    won_w++;
                    sum_dtm_w += dv;
                    if (dv > max_w) {
                        max_w = dv;
                        max_w_sid = sid;
                    }
                } else {
                    draw_w++;
                }
            } else {
                if (dv >= 0) {
                    lost_b++;
                    sum_dtm_b += dv;
                    if (dv > max_b) {
                        max_b = dv;
                    }
                } else {
                    draw_b++;
                }
            }
        }
    }

    int64_t playouts_ok = 0;
    int64_t total_plies = 0;
    int stride = N_STATES / PLAYOUT_SAMPLES;
    for (int k = 0; k < PLAYOUT_SAMPLES; k++) {
        int start_sid = -1;
        if (k == 0) {
            start_sid = max_w_sid;
        } else {
            int probe = (k * stride) & ~1;
            for (int off = 0; off < N_STATES; off += 2) {
                int cand = (probe + off) % N_STATES;
                if (dtm[cand] > 0) {
                    start_sid = cand;
                    break;
                }
            }
        }
        if (start_sid >= 0) {
            int cur = start_sid;
            int d_start = dtm[cur];
            int plies = 0;
            int ok = 1;
            while (dtm[cur] > 0 && ok && plies < 128) {
                int cd = dtm[cur];
                int c_stm = cur & 1;
                int c_half = cur >> 1;
                int bk = c_half & 63;
                int wr = (c_half >> 6) & 63;
                int wk = (c_half >> 12) & 63;
                int best_sid = c_stm == 0
                                   ? find_best_wtm_move(dtm, wk, wr, bk, blocked)
                                   : find_best_btm_move(dtm, wk, wr, bk, blocked);
                if (best_sid >= 0 && dtm[best_sid] == cd - 1) {
                    cur = best_sid;
                    plies++;
                    h = fnv64_u32(h, (uint64_t)cur);
                } else {
                    ok = 0;
                }
            }
            if (ok && dtm[cur] == 0 && plies == d_start) {
                playouts_ok++;
                total_plies += plies;
            }
        }
    }

    h = fnv64_i64(fnv64_i64(h, sum_dtm_w), sum_dtm_b);

    PassResult r;
    r.legal_w = legal_w;
    r.legal_b = legal_b;
    r.mates = mates;
    r.stales = stales;
    r.won_w = won_w;
    r.draw_w = draw_w;
    r.lost_b = lost_b;
    r.draw_b = draw_b;
    r.sum_dtm_w = sum_dtm_w;
    r.sum_dtm_b = sum_dtm_b;
    r.max_w = max_w;
    r.max_b = max_b;
    r.playouts_ok = playouts_ok;
    r.total_plies = total_plies;
    r.h = h;
    return r;
}

static int parse_scale(int argc, char **argv) {
    int scale = 1;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            int v = atoi(argv[i + 1]);
            if (v > 0 && v <= 64) {
                scale = v;
            }
            i++;
        } else {
            int v = atoi(argv[i]);
            if (v > 0 && v <= 64) {
                scale = v;
            }
        }
    }
    return scale;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    int *dtm = (int *)malloc((size_t)N_STATES * sizeof(int));
    int *out_deg = (int *)malloc((size_t)N_HALF * sizeof(int));
    int *queue = (int *)malloc((size_t)N_STATES * sizeof(int));
    if (!dtm || !out_deg || !queue) {
        free(dtm);
        free(out_deg);
        free(queue);
        return 1;
    }

    Hash64 h = {FNV_INIT_HI, FNV_INIT_LO};
    int64_t tot_legal_w = 0;
    int64_t tot_legal_b = 0;
    int64_t tot_mates = 0;
    int64_t tot_stales = 0;
    int64_t tot_won_w = 0;
    int64_t tot_draw_w = 0;
    int64_t tot_lost_b = 0;
    int64_t tot_draw_b = 0;
    int64_t tot_sum_w = 0;
    int64_t tot_sum_b = 0;
    int64_t tot_playouts = 0;
    int64_t tot_plies = 0;
    int64_t canon_max_w = 0;
    int64_t canon_max_b = 0;
    int64_t canon_mates = 0;
    int64_t canon_won_w = 0;

    for (int p = 0; p < scale; p++) {
        PassResult pr = run_pass(p, dtm, out_deg, queue, h);
        h = pr.h;
        tot_legal_w += pr.legal_w;
        tot_legal_b += pr.legal_b;
        tot_mates += pr.mates;
        tot_stales += pr.stales;
        tot_won_w += pr.won_w;
        tot_draw_w += pr.draw_w;
        tot_lost_b += pr.lost_b;
        tot_draw_b += pr.draw_b;
        tot_sum_w += pr.sum_dtm_w;
        tot_sum_b += pr.sum_dtm_b;
        tot_playouts += pr.playouts_ok;
        tot_plies += pr.total_plies;
        if (p == 0) {
            canon_max_w = pr.max_w;
            canon_max_b = pr.max_b;
            canon_mates = pr.mates;
            canon_won_w = pr.won_w;
        }
    }

    int64_t target_playouts = (int64_t)scale * PLAYOUT_SAMPLES;
    printf("chess_endgame_retrograde_tb scale=%d board=8x8 states=%d\n", scale, N_STATES);
    printf("canonical max_dtm_wtm=%lld max_dtm_btm=%lld checkmates=%lld won_wtm=%lld\n",
           (long long)canon_max_w,
           (long long)canon_max_b,
           (long long)canon_mates,
           (long long)canon_won_w);
    printf("totals legal_w=%lld legal_b=%lld mates=%lld stales=%lld won_w=%lld draw_w=%lld "
           "lost_b=%lld draw_b=%lld\n",
           (long long)tot_legal_w,
           (long long)tot_legal_b,
           (long long)tot_mates,
           (long long)tot_stales,
           (long long)tot_won_w,
           (long long)tot_draw_w,
           (long long)tot_lost_b,
           (long long)tot_draw_b);
    printf("verify sum_dtm_w=%lld sum_dtm_b=%lld playouts=%lld/%lld plies=%lld fnv64=%08x%08x\n",
           (long long)tot_sum_w,
           (long long)tot_sum_b,
           (long long)tot_playouts,
           (long long)target_playouts,
           (long long)tot_plies,
           (unsigned int)h.hi,
           (unsigned int)h.lo);

    free(dtm);
    free(out_deg);
    free(queue);
    return 0;
}
