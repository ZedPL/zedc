/* 9x9 Go MCTS UCT+RAVE + Union-Find Liberty Tracking + Zobrist Superko (C99).
 * Pure deterministic computation with bit-exact parity against Pure Zed.
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define BSIZE 9
#define N_CELLS 81
#define PASS_MV 81
#define MAX_NODES 24576
#define SK_CAP 512
#define SK_MASK 511
#define MAX_HIST 256
#define MAX_PLIES 96
#define SIMS_PER_TURN 96
#define BASE_TURNS 16
#define LIMB_BITS 27
#define C_UCT 0.7071067811865476
#define RAVE_B 0.025

typedef struct {
    int nbr_idx[N_CELLS * 4];
    int nbr_cnt[N_CELLS];
    uint32_t zob_hi[N_CELLS * 2];
    uint32_t zob_lo[N_CELLS * 2];
} Tables;

typedef struct {
    int board[N_CELLS];
    int par[N_CELLS];
    int next_st[N_CELLS];
    int sz[N_CELLS];
    uint32_t lib0[N_CELLS];
    uint32_t lib1[N_CELLS];
    uint32_t lib2[N_CELLS];
    uint32_t zh_hi;
    uint32_t zh_lo;
    int to_play;
    int passes;
    int captures;
} GoState;

typedef struct {
    uint32_t hi[SK_CAP];
    uint32_t lo[SK_CAP];
    int gen[SK_CAP];
    int cur_gen;
} Superko;

typedef struct {
    int parent[MAX_NODES];
    int move[MAX_NODES];
    int color[MAX_NODES];
    int first_ch[MAX_NODES];
    int next_sib[MAX_NODES];
    int visits[MAX_NODES];
    int wins[MAX_NODES];
    int amaf_n[MAX_NODES];
    int amaf_w[MAX_NODES];
    int expanded[MAX_NODES];
    int count;
} Tree;

typedef struct { uint32_t hi; uint32_t lo; } Hash64;

static uint32_t rng_step(uint32_t x) {
    x ^= (x << 13);
    x ^= (x >> 17);
    x ^= (x << 5);
    return x;
}

static Hash64 fnv64_step(Hash64 h, int64_t v) {
    uint32_t hi = h.hi, lo = h.lo;
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        uint32_t x = lo ^ (uint32_t)((uv >> (k * 8)) & 255U);
        uint64_t p = (uint64_t)x * 435ULL;
        hi = (uint32_t)((uint64_t)hi * 435ULL + (uint64_t)(x & 16777215U) * 256ULL + (p >> 32));
        lo = (uint32_t)p;
    }
    Hash64 out = {hi, lo};
    return out;
}

static double ln_approx(double x) {
    if (x <= 1.0) return 0.0;
    int e = 0;
    double m = x;
    while (m >= 2.0) { m *= 0.5; e++; }
    double t = (m - 1.0) / (m + 1.0);
    double t2 = t * t;
    double poly = t * (2.0 + t2 * (0.6666666666666666 + t2 * (0.4
        + t2 * (0.2857142857142857 + t2 * 0.2222222222222222))));
    return poly + (double)e * 0.6931471805599453;
}

static void init_tables(Tables *tb) {
    uint32_t s = 0x9E3779B9U;
    for (int p = 0; p < N_CELLS; p++) {
        int r = p / BSIZE, c = p % BSIZE, cnt = 0;
        if (r > 0) tb->nbr_idx[p * 4 + cnt++] = p - BSIZE;
        if (r + 1 < BSIZE) tb->nbr_idx[p * 4 + cnt++] = p + BSIZE;
        if (c > 0) tb->nbr_idx[p * 4 + cnt++] = p - 1;
        if (c + 1 < BSIZE) tb->nbr_idx[p * 4 + cnt++] = p + 1;
        tb->nbr_cnt[p] = cnt;
        for (int k = 0; k < 2; k++) {
            s = rng_step(s); tb->zob_hi[p * 2 + k] = s;
            s = rng_step(s); tb->zob_lo[p * 2 + k] = s;
        }
    }
}

static void init_state(GoState *st) {
    for (int i = 0; i < N_CELLS; i++) {
        st->board[i] = 0; st->par[i] = i; st->next_st[i] = i; st->sz[i] = 0;
        st->lib0[i] = 0U; st->lib1[i] = 0U; st->lib2[i] = 0U;
    }
    st->zh_hi = 0U; st->zh_lo = 0U; st->to_play = 1; st->passes = 0; st->captures = 0;
}

static int uf_find(GoState *st, int x) {
    int r = x;
    while (st->par[r] != r) r = st->par[r];
    int cur = x;
    while (st->par[cur] != r) { int nxt = st->par[cur]; st->par[cur] = r; cur = nxt; }
    return r;
}

static void lib_set(GoState *st, int r, int p) {
    if (p < LIMB_BITS) st->lib0[r] |= (1U << p);
    else if (p < 2 * LIMB_BITS) st->lib1[r] |= (1U << (p - LIMB_BITS));
    else st->lib2[r] |= (1U << (p - 2 * LIMB_BITS));
}

static void lib_clr(GoState *st, int r, int p) {
    if (p < LIMB_BITS) st->lib0[r] &= ~(1U << p);
    else if (p < 2 * LIMB_BITS) st->lib1[r] &= ~(1U << (p - LIMB_BITS));
    else st->lib2[r] &= ~(1U << (p - 2 * LIMB_BITS));
}

static int lib_only_p(const GoState *st, int r, int p) {
    uint32_t m0 = (p < LIMB_BITS) ? (1U << p) : 0U;
    uint32_t m1 = (p >= LIMB_BITS && p < 2 * LIMB_BITS) ? (1U << (p - LIMB_BITS)) : 0U;
    uint32_t m2 = (p >= 2 * LIMB_BITS) ? (1U << (p - 2 * LIMB_BITS)) : 0U;
    return ((st->lib0[r] & ~m0) | (st->lib1[r] & ~m1) | (st->lib2[r] & ~m2)) == 0U;
}

static int sk_contains(const Superko *sk, uint32_t hi, uint32_t lo) {
    uint32_t idx = (hi ^ (lo * 2654435761U)) & (uint32_t)SK_MASK;
    for (int step = 0; step < SK_CAP; step++) {
        uint32_t slot = (idx + (uint32_t)step) & (uint32_t)SK_MASK;
        if (sk->gen[slot] != sk->cur_gen) return 0;
        if (sk->hi[slot] == hi && sk->lo[slot] == lo) return 1;
    }
    return 0;
}

static void sk_insert(Superko *sk, uint32_t hi, uint32_t lo) {
    uint32_t idx = (hi ^ (lo * 2654435761U)) & (uint32_t)SK_MASK;
    for (int step = 0; step < SK_CAP; step++) {
        uint32_t slot = (idx + (uint32_t)step) & (uint32_t)SK_MASK;
        if (sk->gen[slot] != sk->cur_gen || (sk->hi[slot] == hi && sk->lo[slot] == lo)) {
            sk->hi[slot] = hi; sk->lo[slot] = lo; sk->gen[slot] = sk->cur_gen;
            return;
        }
    }
}

static int is_single_eye(const Tables *tb, GoState *st, int p, int col) {
    int cnt = tb->nbr_cnt[p];
    for (int i = 0; i < cnt; i++) {
        int nb = tb->nbr_idx[p * 4 + i];
        if (st->board[nb] != col || lib_only_p(st, uf_find(st, nb), p)) return 0;
    }
    return 1;
}

static int check_legal_and_hash(const Tables *tb, GoState *st, const Superko *sk, int p,
                                uint32_t *out_hi, uint32_t *out_lo, int *sk_rej) {
    if (st->board[p] != 0) return 0;
    int col = st->to_play, opp = 3 - col, cnt = tb->nbr_cnt[p], has_lib = 0, n_cap = 0;
    int cap_roots[4];
    uint32_t nhi = st->zh_hi ^ tb->zob_hi[p * 2 + (col - 1)];
    uint32_t nlo = st->zh_lo ^ tb->zob_lo[p * 2 + (col - 1)];
    for (int i = 0; i < cnt; i++) {
        int nb = tb->nbr_idx[p * 4 + i], bc = st->board[nb];
        if (bc == 0) {
            has_lib = 1;
        } else {
            int r = uf_find(st, nb);
            if (bc == col) {
                if (!lib_only_p(st, r, p)) has_lib = 1;
            } else if (lib_only_p(st, r, p)) {
                int dup = 0;
                for (int j = 0; j < n_cap; j++) if (cap_roots[j] == r) dup = 1;
                if (!dup) {
                    cap_roots[n_cap++] = r;
                    has_lib = 1;
                    int cur = r;
                    do {
                        nhi ^= tb->zob_hi[cur * 2 + (opp - 1)];
                        nlo ^= tb->zob_lo[cur * 2 + (opp - 1)];
                        cur = st->next_st[cur];
                    } while (cur != r);
                }
            }
        }
    }
    if (!has_lib) return 0;
    if (sk_contains(sk, nhi, nlo)) { (*sk_rej)++; return 0; }
    *out_hi = nhi; *out_lo = nlo;
    return 1;
}

static void remove_group(const Tables *tb, GoState *st, int root) {
    int cur = root, removed = 0;
    do {
        int nxt = st->next_st[cur];
        st->board[cur] = 0; st->par[cur] = cur; st->next_st[cur] = cur; st->sz[cur] = 0;
        st->lib0[cur] = 0U; st->lib1[cur] = 0U; st->lib2[cur] = 0U;
        int cnt = tb->nbr_cnt[cur];
        for (int i = 0; i < cnt; i++) {
            int nb = tb->nbr_idx[cur * 4 + i];
            if (st->board[nb] != 0) lib_set(st, uf_find(st, nb), cur);
        }
        removed++;
        cur = nxt;
    } while (cur != root);
    st->captures += removed;
}

static int apply_move(const Tables *tb, GoState *st, Superko *sk, int p, int *sk_rej) {
    if (p == PASS_MV) { st->to_play = 3 - st->to_play; st->passes++; return 1; }
    uint32_t nhi = 0U, nlo = 0U;
    if (!check_legal_and_hash(tb, st, sk, p, &nhi, &nlo, sk_rej)) return 0;
    int col = st->to_play, opp = 3 - col, cnt = tb->nbr_cnt[p];
    st->board[p] = col; st->par[p] = p; st->next_st[p] = p; st->sz[p] = 1;
    st->lib0[p] = 0U; st->lib1[p] = 0U; st->lib2[p] = 0U;
    for (int i = 0; i < cnt; i++) {
        int nb = tb->nbr_idx[p * 4 + i], bc = st->board[nb];
        if (bc == 0) {
            lib_set(st, p, nb);
        } else if (bc == col) {
            int nr = uf_find(st, nb);
            if (nr != p) {
                st->par[nr] = p;
                st->sz[p] += st->sz[nr];
                st->lib0[p] |= st->lib0[nr];
                st->lib1[p] |= st->lib1[nr];
                st->lib2[p] |= st->lib2[nr];
                int tmp = st->next_st[p];
                st->next_st[p] = st->next_st[nr];
                st->next_st[nr] = tmp;
            }
        }
    }
    lib_clr(st, p, p);
    for (int i = 0; i < cnt; i++) {
        int nb = tb->nbr_idx[p * 4 + i];
        if (st->board[nb] == opp) {
            int nr = uf_find(st, nb);
            lib_clr(st, nr, p);
            if ((st->lib0[nr] | st->lib1[nr] | st->lib2[nr]) == 0U) remove_group(tb, st, nr);
        }
    }
    st->zh_hi = nhi; st->zh_lo = nlo; st->to_play = opp; st->passes = 0;
    sk_insert(sk, nhi, nlo);
    return 1;
}

static int score_tromp_taylor(const Tables *tb, const GoState *st, int *b_out, int *w2_out) {
    int vis[N_CELLS], stk[N_CELLS], bs = 0, ws = 0;
    for (int i = 0; i < N_CELLS; i++) vis[i] = 0;
    for (int p = 0; p < N_CELLS; p++) {
        if (st->board[p] == 1) { bs++; }
        else if (st->board[p] == 2) { ws++; }
        else if (!vis[p]) {
            int top = 0, area = 0, reach = 0;
            stk[top++] = p; vis[p] = 1;
            while (top > 0) {
                int u = stk[--top], cnt = tb->nbr_cnt[u];
                area++;
                for (int i = 0; i < cnt; i++) {
                    int nb = tb->nbr_idx[u * 4 + i], bc = st->board[nb];
                    if (bc == 0) { if (!vis[nb]) { vis[nb] = 1; stk[top++] = nb; } }
                    else { reach |= bc; }
                }
            }
            if (reach == 1) bs += area;
            else if (reach == 2) ws += area;
        }
    }
    *b_out = bs; *w2_out = ws * 2 + 13;
    return (bs * 2 > ws * 2 + 13) ? 1 : 2;
}

static void add_child(Tree *tr, int u, int mv, int col) {
    int c = tr->count++;
    tr->parent[c] = u; tr->move[c] = mv; tr->color[c] = col;
    tr->first_ch[c] = -1; tr->next_sib[c] = tr->first_ch[u]; tr->first_ch[u] = c;
    tr->visits[c] = 0; tr->wins[c] = 0; tr->amaf_n[c] = 0; tr->amaf_w[c] = 0; tr->expanded[c] = 0;
}

static void expand_node(const Tables *tb, Tree *tr, GoState *st, const Superko *sk, int u, int *sk_rej) {
    int col = st->to_play, added = 0;
    for (int p = 0; p < N_CELLS; p++) {
        if (st->board[p] == 0 && !is_single_eye(tb, st, p, col)) {
            uint32_t nhi = 0U, nlo = 0U;
            if (check_legal_and_hash(tb, st, sk, p, &nhi, &nlo, sk_rej) && tr->count < MAX_NODES) {
                add_child(tr, u, p, col);
                added++;
            }
        }
    }
    if (added == 0 && tr->count < MAX_NODES) add_child(tr, u, PASS_MV, col);
    tr->expanded[u] = 1;
}

static int select_child(const Tree *tr, int u) {
    int pv = tr->visits[u], best = -1;
    double ln_p = ln_approx((double)(pv > 1 ? pv : 1)), best_sc = -1.0e30;
    for (int c = tr->first_ch[u]; c != -1; c = tr->next_sib[c]) {
        double nv = (double)tr->visits[c], an = (double)tr->amaf_n[c];
        double q = (tr->visits[c] > 0) ? ((double)tr->wins[c] / nv) : 0.5;
        double rq = (tr->amaf_n[c] > 0) ? ((double)tr->amaf_w[c] / an) : 0.5;
        double denom = nv + an + 4.0 * RAVE_B * nv * an;
        double beta = (denom > 0.0) ? (an / denom) : 0.0;
        double uct = (tr->visits[c] > 0) ? (C_UCT * sqrt(ln_p / nv)) : 1000.0;
        double sc = (1.0 - beta) * q + beta * rq + uct;
        if (sc > best_sc) { best_sc = sc; best = c; }
    }
    return best;
}

static int run_playout(const Tables *tb, GoState *st, Superko *sk, uint32_t *rng,
                       int *amaf_seen, int sim_id, int *playout_moves, int *sk_rej) {
    for (int ply = 0; ply < MAX_PLIES && st->passes < 2; ply++) {
        *rng = rng_step(*rng);
        int start = (int)(*rng % (uint32_t)N_CELLS), col = st->to_play, moved = 0;
        for (int off = 0; off < N_CELLS; off++) {
            int p = start + off;
            if (p >= N_CELLS) p -= N_CELLS;
            if (st->board[p] == 0 && !is_single_eye(tb, st, p, col)) {
                if (apply_move(tb, st, sk, p, sk_rej)) {
                    amaf_seen[p * 2 + (col - 1)] = sim_id;
                    (*playout_moves)++; moved = 1; break;
                }
            }
        }
        if (!moved) { apply_move(tb, st, sk, PASS_MV, sk_rej); (*playout_moves)++; }
    }
    int bs = 0, w2 = 0;
    return score_tromp_taylor(tb, st, &bs, &w2);
}

static void backprop(Tree *tr, int leaf, int winner, const int *amaf_seen, int sim_id) {
    for (int u = leaf; u != -1; u = tr->parent[u]) {
        tr->visits[u]++;
        if (tr->color[u] == winner) tr->wins[u]++;
        for (int c = tr->first_ch[u]; c != -1; c = tr->next_sib[c]) {
            int mv = tr->move[c];
            if (mv < N_CELLS && amaf_seen[mv * 2 + (tr->color[c] - 1)] == sim_id) {
                tr->amaf_n[c]++;
                if (tr->color[c] == winner) tr->amaf_w[c]++;
            }
        }
    }
}

static int search_turn(const Tables *tb, const GoState *root_st, GoState *sim_st, Superko *sk,
                       Tree *tr, const uint32_t *hist_hi, const uint32_t *hist_lo, int hist_len,
                       uint32_t *rng, int *amaf_seen, int *sim_id, int64_t *total_playout, int *sk_rej) {
    tr->count = 1; tr->parent[0] = -1; tr->move[0] = PASS_MV;
    tr->color[0] = 3 - root_st->to_play; tr->first_ch[0] = -1; tr->next_sib[0] = -1;
    tr->visits[0] = 0; tr->wins[0] = 0; tr->amaf_n[0] = 0; tr->amaf_w[0] = 0; tr->expanded[0] = 0;
    for (int s = 0; s < SIMS_PER_TURN; s++) {
        (*sim_id)++;
        *sim_st = *root_st;
        sk->cur_gen++;
        for (int h = 0; h < hist_len; h++) sk_insert(sk, hist_hi[h], hist_lo[h]);
        int u = 0;
        while (tr->expanded[u] && tr->first_ch[u] != -1) {
            int c = select_child(tr, u);
            if (c == -1) break;
            apply_move(tb, sim_st, sk, tr->move[c], sk_rej);
            if (tr->move[c] < N_CELLS) amaf_seen[tr->move[c] * 2 + (tr->color[c] - 1)] = *sim_id;
            u = c;
        }
        if (sim_st->passes < 2 && !tr->expanded[u]) {
            expand_node(tb, tr, sim_st, sk, u, sk_rej);
            int c = select_child(tr, u);
            if (c != -1) {
                apply_move(tb, sim_st, sk, tr->move[c], sk_rej);
                if (tr->move[c] < N_CELLS) amaf_seen[tr->move[c] * 2 + (tr->color[c] - 1)] = *sim_id;
                u = c;
            }
        }
        int pm = 0;
        int winner = run_playout(tb, sim_st, sk, rng, amaf_seen, *sim_id, &pm, sk_rej);
        *total_playout += pm;
        backprop(tr, u, winner, amaf_seen, *sim_id);
    }
    int best_c = -1, best_v = -1;
    for (int c = tr->first_ch[0]; c != -1; c = tr->next_sib[c]) {
        if (tr->visits[c] > best_v) { best_v = tr->visits[c]; best_c = c; }
    }
    return best_c;
}

static int parse_scale(int argc, char **argv) {
    if (argc <= 1) return 1;
    const char *s = argv[1];
    int a = 0, ok = (s[0] != '\0');
    for (int i = 0; s[i] != '\0' && ok; i++) {
        int d = (int)(unsigned char)s[i] - 48;
        if (d >= 0 && d <= 9 && a <= 1000000) a = a * 10 + d; else ok = 0;
    }
    return (ok && a > 0 && a <= 1000000) ? a : 1;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv), turns = BASE_TURNS * scale;
    Tables *tb = (Tables *)malloc(sizeof(Tables));
    GoState *root_st = (GoState *)malloc(sizeof(GoState));
    GoState *sim_st = (GoState *)malloc(sizeof(GoState));
    Superko *sk = (Superko *)calloc(1, sizeof(Superko));
    Tree *tr = (Tree *)malloc(sizeof(Tree));
    uint32_t hist_hi[MAX_HIST], hist_lo[MAX_HIST];
    int amaf_seen[N_CELLS * 2];
    for (int i = 0; i < N_CELLS * 2; i++) amaf_seen[i] = 0;
    init_tables(tb); init_state(root_st);
    int hist_len = 1, sk_rej = 0, sim_id = 0;
    hist_hi[0] = 0U; hist_lo[0] = 0U;
    uint32_t rng = 0x243F6A88U;
    Hash64 fhv = {3421674724U, 2216829733U};
    int64_t total_sims = 0, total_nodes = 0, total_playout = 0;

    for (int turn = 0; turn < turns && root_st->passes < 2; turn++) {
        int best_c = search_turn(tb, root_st, sim_st, sk, tr, hist_hi, hist_lo, hist_len,
                                 &rng, amaf_seen, &sim_id, &total_playout, &sk_rej);
        total_sims += SIMS_PER_TURN;
        total_nodes += tr->count;
        int chosen = (best_c != -1) ? tr->move[best_c] : PASS_MV;
        sk->cur_gen++;
        for (int h = 0; h < hist_len; h++) sk_insert(sk, hist_hi[h], hist_lo[h]);
        if (!apply_move(tb, root_st, sk, chosen, &sk_rej)) {
            chosen = PASS_MV;
            apply_move(tb, root_st, sk, PASS_MV, &sk_rej);
        }
        if (hist_len < MAX_HIST) {
            hist_hi[hist_len] = root_st->zh_hi; hist_lo[hist_len] = root_st->zh_lo; hist_len++;
        }
        fhv = fnv64_step(fhv, chosen);
        fhv = fnv64_step(fhv, best_c != -1 ? tr->visits[best_c] : 0);
        fhv = fnv64_step(fhv, best_c != -1 ? tr->wins[best_c] : 0);
        fhv = fnv64_step(fhv, best_c != -1 ? tr->amaf_n[best_c] : 0);
        fhv = fnv64_step(fhv, (int64_t)root_st->zh_hi);
        fhv = fnv64_step(fhv, (int64_t)root_st->zh_lo);
    }
    for (int p = 0; p < N_CELLS; p++) fhv = fnv64_step(fhv, root_st->board[p]);
    int bs = 0, w2 = 0, winner = score_tromp_taylor(tb, root_st, &bs, &w2);
    fhv = fnv64_step(fhv, bs); fhv = fnv64_step(fhv, w2);
    fhv = fnv64_step(fhv, root_st->captures); fhv = fnv64_step(fhv, sk_rej);

    printf("go_mcts_uct_rave_9x9 scale=%d turns=%d sims_per_turn=%d\n", scale, turns, SIMS_PER_TURN);
    printf("stats total_sims=%lld tree_nodes=%lld playout_moves=%lld captures=%d superko_rej=%d\n",
           (long long)total_sims, (long long)total_nodes, (long long)total_playout,
           root_st->captures, sk_rej);
    printf("result winner=%d black_score=%d white_score_x2=%d zobrist=%08x%08x fnv64=%08x%08x\n",
           winner, bs, w2, root_st->zh_hi, root_st->zh_lo, fhv.hi, fhv.lo);
    free(tb); free(root_st); free(sim_st); free(sk); free(tr);
    return 0;
}
