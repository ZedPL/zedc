/* Linear-Scan Register Allocator (LSRA) with Lifetime Holes, Split Positions,
 * and Move Coalescing (C99 Reference).
 * Pure deterministic integer computation, bit-exact parity with Pure-Zed counterpart.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define K_REGS 16
#define N_CALLER_SAVED 8
#define N_BLOCKS 24
#define BLOCK_SLOTS 24
#define PROG_END (N_BLOCKS * BLOCK_SLOTS)
#define BASE_VREGS 160
#define MAX_INTERVALS 640
#define MAX_SEGS 6
#define MAX_USES 8
#define MAX_CALLS 16
#define N_MOVES 96
#define BASE_FUNCS 64
#define INF_POS 1000000000

#define LCG_SEED0 2463534242ULL
#define LCG_A 1664525ULL
#define LCG_C 1013904223ULL
#define U32_MASK 4294967295ULL

typedef struct {
    int64_t seg_s[MAX_INTERVALS * MAX_SEGS];
    int64_t seg_e[MAX_INTERVALS * MAX_SEGS];
    int64_t iv_nseg[MAX_INTERVALS];

    int64_t use_p[MAX_INTERVALS * MAX_USES];
    int64_t use_k[MAX_INTERVALS * MAX_USES];
    int64_t iv_nuse[MAX_INTERVALS];

    int64_t iv_parent[MAX_INTERVALS];
    int64_t iv_reg[MAX_INTERVALS];
    int64_t iv_slot[MAX_INTERVALS];
    int64_t iv_hint[MAX_INTERVALS];
    int64_t iv_weight[MAX_INTERVALS];
    int64_t iv_start[MAX_INTERVALS];
    int64_t iv_end[MAX_INTERVALS];
    int64_t iv_alive[MAX_INTERVALS];
    int64_t iv_rep[BASE_VREGS];

    int64_t call_pos[MAX_CALLS];
    int64_t n_calls;

    int64_t mv_src[N_MOVES];
    int64_t mv_dst[N_MOVES];
    int64_t mv_pos[N_MOVES];
    int64_t mv_status[N_MOVES];

    int64_t unh[MAX_INTERVALS];
    int64_t unh_len;
    int64_t act[K_REGS + 4];
    int64_t act_len;
    int64_t inact[MAX_INTERVALS];
    int64_t inact_len;

    int64_t free_pos[K_REGS];
    int64_t next_use[K_REGS];
    int64_t block_pos[K_REGS];

    int64_t slot_end[MAX_INTERVALS];
    int64_t n_slots;
    int64_t n_iv;

    /* Temporary merge scratch */
    int64_t tmp_s[MAX_SEGS * 2];
    int64_t tmp_e[MAX_SEGS * 2];
    int64_t tmp_up[MAX_USES * 2];
    int64_t tmp_uk[MAX_USES * 2];

    /* Aggregate benchmark stats */
    uint64_t rng;
    uint64_t fnv_alloc;
    uint64_t fnv_func;
    int64_t st_total_iv;
    int64_t st_holes_gen;
    int64_t st_coal_pre;
    int64_t st_coal_reg;
    int64_t st_moves_left;
    int64_t st_splits;
    int64_t st_spills;
    int64_t st_evictions;
    int64_t st_hole_react;
    int64_t st_hint_hits;
    int64_t st_max_slots;
    int64_t st_verify_conflicts;
} Lsra;

static inline uint64_t rng_next(Lsra *s) {
    s->rng = (s->rng * LCG_A + LCG_C) & U32_MASK;
    return s->rng;
}

static inline int64_t rng_range(Lsra *s, int64_t bound) {
    uint64_t v = rng_next(s);
    return (int64_t)((v >> 8) % (uint64_t)bound);
}

static inline uint64_t fnv64_step(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h ^= (u >> (k * 8)) & 255ULL;
        h *= 1099511628211ULL;
    }
    return h;
}

static int iv_covers(const Lsra *s, int64_t id, int64_t pos) {
    int64_t base = id * MAX_SEGS;
    int64_t n = s->iv_nseg[id];
    for (int64_t k = 0; k < n; k++) {
        int64_t a = s->seg_s[base + k];
        int64_t b = s->seg_e[base + k];
        if (pos < a) return 0;
        if (pos < b) return 1;
    }
    return 0;
}

static int64_t iv_first_intersect(const Lsra *s, int64_t id_a, int64_t id_b) {
    int64_t ba = id_a * MAX_SEGS;
    int64_t bb = id_b * MAX_SEGS;
    int64_t na = s->iv_nseg[id_a];
    int64_t nb = s->iv_nseg[id_b];
    int64_t i = 0, j = 0;
    while (i < na && j < nb) {
        int64_t sa = s->seg_s[ba + i];
        int64_t ea = s->seg_e[ba + i];
        int64_t sb = s->seg_s[bb + j];
        int64_t eb = s->seg_e[bb + j];
        int64_t lo = sa > sb ? sa : sb;
        int64_t hi = ea < eb ? ea : eb;
        if (lo < hi) return lo;
        if (ea <= eb) {
            i++;
        } else {
            j++;
        }
    }
    return INF_POS;
}

static int64_t fixed_first_intersect(const Lsra *s, int64_t r, int64_t id) {
    if (r >= N_CALLER_SAVED) return INF_POS;
    int64_t base = id * MAX_SEGS;
    int64_t n = s->iv_nseg[id];
    int64_t nc = s->n_calls;
    int64_t i = 0, j = 0;
    while (i < n && j < nc) {
        int64_t sa = s->seg_s[base + i];
        int64_t ea = s->seg_e[base + i];
        int64_t cp = s->call_pos[j];
        int64_t ce = cp + 2;
        int64_t lo = sa > cp ? sa : cp;
        int64_t hi = ea < ce ? ea : ce;
        if (lo < hi) return lo;
        if (ea <= ce) {
            i++;
        } else {
            j++;
        }
    }
    return INF_POS;
}

static int64_t iv_first_use_after(const Lsra *s, int64_t id, int64_t pos, int64_t reg_only) {
    int64_t base = id * MAX_USES;
    int64_t n = s->iv_nuse[id];
    for (int64_t k = 0; k < n; k++) {
        int64_t p = s->use_p[base + k];
        if (p >= pos) {
            if (!reg_only || s->use_k[base + k] == 1) return p;
        }
    }
    return INF_POS;
}

static int64_t find_rep(Lsra *s, int64_t v) {
    int64_t cur = v;
    while (s->iv_rep[cur] != cur) {
        cur = s->iv_rep[cur];
    }
    return cur;
}

static void generate_function(Lsra *s) {
    s->n_iv = BASE_VREGS;
    s->n_slots = 0;
    s->unh_len = 0;
    s->act_len = 0;
    s->inact_len = 0;

    /* Generate sorted call positions across blocks */
    int64_t nc = 0;
    for (int64_t b = 1; b < N_BLOCKS - 1 && nc < MAX_CALLS; b++) {
        if (rng_range(s, 100) < 55) {
            int64_t cp = b * BLOCK_SLOTS + 6 + rng_range(s, 12);
            cp = cp - (cp & 1);
            s->call_pos[nc++] = cp;
        }
    }
    s->n_calls = nc;

    /* Generate BASE_VREGS virtual registers with 1..4 disjoint segments (lifetime holes) */
    for (int64_t v = 0; v < BASE_VREGS; v++) {
        s->iv_parent[v] = v;
        s->iv_reg[v] = -1;
        s->iv_slot[v] = -1;
        s->iv_hint[v] = -1;
        s->iv_alive[v] = 1;
        s->iv_rep[v] = v;
        s->iv_weight[v] = 1 + rng_range(s, 32);

        int64_t base_s = v * MAX_SEGS;
        int64_t base_u = v * MAX_USES;

        /* Pick number of segments: 1..4 (bias toward 2-3 to heavily exercise lifetime holes) */
        int64_t r_seg = rng_range(s, 100);
        int64_t target_segs = 1;
        if (r_seg >= 25 && r_seg < 65) target_segs = 2;
        else if (r_seg >= 65 && r_seg < 90) target_segs = 3;
        else if (r_seg >= 90) target_segs = 4;

        int64_t cur_pos = rng_range(s, PROG_END - 48);
        int64_t nseg = 0;
        int64_t nuse = 0;
        for (int64_t k = 0; k < target_segs && cur_pos < PROG_END - 6; k++) {
            int64_t len = 6 + rng_range(s, 46);
            int64_t end_pos = cur_pos + len;
            if (end_pos > PROG_END) end_pos = PROG_END;
            s->seg_s[base_s + nseg] = cur_pos;
            s->seg_e[base_s + nseg] = end_pos;
            nseg++;

            /* Add 1..2 use positions inside this segment */
            if (nuse < MAX_USES) {
                int64_t u1 = cur_pos + 1 + rng_range(s, end_pos - cur_pos - 1);
                s->use_p[base_u + nuse] = u1;
                s->use_k[base_u + nuse] = (rng_range(s, 100) < 72) ? 1 : 0;
                nuse++;
                if (nuse < MAX_USES && end_pos - u1 > 6 && rng_range(s, 100) < 50) {
                    int64_t u2 = u1 + 1 + rng_range(s, end_pos - u1 - 1);
                    s->use_p[base_u + nuse] = u2;
                    s->use_k[base_u + nuse] = (rng_range(s, 100) < 75) ? 1 : 0;
                    nuse++;
                }
            }
            /* Lifetime hole gap before next segment */
            int64_t hole = 8 + rng_range(s, 44);
            cur_pos = end_pos + hole;
        }
        s->iv_nseg[v] = nseg;
        s->iv_nuse[v] = nuse;
        s->iv_start[v] = s->seg_s[base_s];
        s->iv_end[v] = s->seg_e[base_s + nseg - 1];
        if (nseg > 1) s->st_holes_gen += (nseg - 1);
    }

    /* Generate N_MOVES phi/copy move hints */
    for (int64_t m = 0; m < N_MOVES; m++) {
        int64_t a = rng_range(s, BASE_VREGS);
        int64_t b = rng_range(s, BASE_VREGS);
        if (b == a) b = (a + 1) % BASE_VREGS;
        s->mv_src[m] = a;
        s->mv_dst[m] = b;
        s->mv_pos[m] = s->iv_end[a] < s->iv_end[b] ? s->iv_end[a] : s->iv_end[b];
        s->mv_status[m] = 0;
    }
}

static int try_merge_intervals(Lsra *s, int64_t u, int64_t v) {
    if (iv_first_intersect(s, u, v) < INF_POS) return 0;

    /* Merge segments of u and v into tmp_s/tmp_e, coalescing adjacent endpoints */
    int64_t bu = u * MAX_SEGS;
    int64_t bv = v * MAX_SEGS;
    int64_t nu = s->iv_nseg[u];
    int64_t nv = s->iv_nseg[v];
    int64_t i = 0, j = 0, out = 0;
    while (i < nu || j < nv) {
        int64_t cs, ce;
        if (j >= nv || (i < nu && s->seg_s[bu + i] <= s->seg_s[bv + j])) {
            cs = s->seg_s[bu + i];
            ce = s->seg_e[bu + i];
            i++;
        } else {
            cs = s->seg_s[bv + j];
            ce = s->seg_e[bv + j];
            j++;
        }
        if (out > 0 && s->tmp_e[out - 1] == cs) {
            s->tmp_e[out - 1] = ce;
        } else {
            s->tmp_s[out] = cs;
            s->tmp_e[out] = ce;
            out++;
        }
    }
    if (out > MAX_SEGS) return 0;

    /* Merge uses of u and v */
    int64_t uu = u * MAX_USES;
    int64_t uv = v * MAX_USES;
    int64_t unu = s->iv_nuse[u];
    int64_t unv = s->iv_nuse[v];
    if (unu + unv > MAX_USES) return 0;
    int64_t ui = 0, uj = 0, uout = 0;
    while (ui < unu || uj < unv) {
        if (uj >= unv || (ui < unu && s->use_p[uu + ui] <= s->use_p[uv + uj])) {
            s->tmp_up[uout] = s->use_p[uu + ui];
            s->tmp_uk[uout] = s->use_k[uu + ui];
            ui++;
        } else {
            s->tmp_up[uout] = s->use_p[uv + uj];
            s->tmp_uk[uout] = s->use_k[uv + uj];
            uj++;
        }
        uout++;
    }

    /* Commit merge into u */
    for (int64_t k = 0; k < out; k++) {
        s->seg_s[bu + k] = s->tmp_s[k];
        s->seg_e[bu + k] = s->tmp_e[k];
    }
    s->iv_nseg[u] = out;
    s->iv_start[u] = s->seg_s[bu];
    s->iv_end[u] = s->seg_e[bu + out - 1];

    for (int64_t k = 0; k < uout; k++) {
        s->use_p[uu + k] = s->tmp_up[k];
        s->use_k[uu + k] = s->tmp_uk[k];
    }
    s->iv_nuse[u] = uout;
    s->iv_weight[u] += s->iv_weight[v];
    s->iv_alive[v] = 0;
    s->iv_rep[v] = u;
    return 1;
}

static void coalesce_moves_pre(Lsra *s) {
    for (int64_t m = 0; m < N_MOVES; m++) {
        int64_t u = find_rep(s, s->mv_src[m]);
        int64_t v = find_rep(s, s->mv_dst[m]);
        if (u == v) {
            s->mv_status[m] = 1;
            s->st_coal_pre++;
        } else if (try_merge_intervals(s, u, v)) {
            s->mv_status[m] = 1;
            s->st_coal_pre++;
        } else {
            if (s->iv_start[u] <= s->iv_start[v]) {
                if (s->iv_hint[v] == -1) s->iv_hint[v] = u;
            } else {
                if (s->iv_hint[u] == -1) s->iv_hint[u] = v;
            }
        }
    }
}

static inline int iv_less(const Lsra *s, int64_t a, int64_t b) {
    if (s->iv_start[a] != s->iv_start[b]) return s->iv_start[a] < s->iv_start[b];
    if (s->iv_end[a] != s->iv_end[b]) return s->iv_end[a] < s->iv_end[b];
    return a < b;
}

static void insert_unhandled(Lsra *s, int64_t id) {
    int64_t n = s->unh_len;
    int64_t pos = n;
    while (pos > 0 && iv_less(s, id, s->unh[pos - 1])) {
        s->unh[pos] = s->unh[pos - 1];
        pos--;
    }
    s->unh[pos] = id;
    s->unh_len = n + 1;
}

static int64_t choose_split_pos(const Lsra *s, int64_t id, int64_t min_pos, int64_t max_pos) {
    /* 1. Prefer splitting right at the end of a segment (entering a lifetime hole) */
    int64_t base = id * MAX_SEGS;
    int64_t n = s->iv_nseg[id];
    int64_t best_hole = -1;
    for (int64_t k = 0; k < n - 1; k++) {
        int64_t e = s->seg_e[base + k];
        if (e > min_pos && e <= max_pos) {
            best_hole = e;
        }
    }
    if (best_hole > min_pos) return best_hole;

    /* 2. Prefer splitting at a basic block boundary */
    int64_t blk = (max_pos / BLOCK_SLOTS) * BLOCK_SLOTS;
    if (blk > min_pos && blk <= max_pos) return blk;

    /* 3. Fallback: split right at max_pos */
    return max_pos;
}

static int64_t split_interval(Lsra *s, int64_t id, int64_t sp) {
    if (s->n_iv >= MAX_INTERVALS) return -1;
    if (sp <= s->iv_start[id] || sp >= s->iv_end[id]) return -1;

    int64_t cid = s->n_iv++;
    int64_t bi = id * MAX_SEGS;
    int64_t bc = cid * MAX_SEGS;
    int64_t n = s->iv_nseg[id];
    int64_t nl = 0, nr = 0;

    for (int64_t k = 0; k < n; k++) {
        int64_t a = s->seg_s[bi + k];
        int64_t b = s->seg_e[bi + k];
        if (b <= sp) {
            s->seg_s[bi + nl] = a;
            s->seg_e[bi + nl] = b;
            nl++;
        } else if (a >= sp) {
            s->seg_s[bc + nr] = a;
            s->seg_e[bc + nr] = b;
            nr++;
        } else {
            s->seg_s[bi + nl] = a;
            s->seg_e[bi + nl] = sp;
            nl++;
            s->seg_s[bc + nr] = sp;
            s->seg_e[bc + nr] = b;
            nr++;
        }
    }
    s->iv_nseg[id] = nl;
    s->iv_start[id] = s->seg_s[bi];
    s->iv_end[id] = s->seg_e[bi + nl - 1];

    s->iv_nseg[cid] = nr;
    s->iv_start[cid] = s->seg_s[bc];
    s->iv_end[cid] = s->seg_e[bc + nr - 1];

    /* Partition use positions */
    int64_t ui = id * MAX_USES;
    int64_t uc = cid * MAX_USES;
    int64_t nu = s->iv_nuse[id];
    int64_t nul = 0, nur = 0;
    for (int64_t k = 0; k < nu; k++) {
        int64_t p = s->use_p[ui + k];
        int64_t kind = s->use_k[ui + k];
        if (p < sp) {
            s->use_p[ui + nul] = p;
            s->use_k[ui + nul] = kind;
            nul++;
        } else {
            s->use_p[uc + nur] = p;
            s->use_k[uc + nur] = kind;
            nur++;
        }
    }
    s->iv_nuse[id] = nul;
    s->iv_nuse[cid] = nur;

    s->iv_parent[cid] = s->iv_parent[id];
    s->iv_reg[cid] = -1;
    s->iv_slot[cid] = -1;
    s->iv_hint[cid] = id;
    s->iv_weight[cid] = s->iv_weight[id];
    s->iv_alive[cid] = 1;

    s->st_splits++;
    insert_unhandled(s, cid);
    return cid;
}

static void assign_spill_slot(Lsra *s, int64_t id) {
    int64_t st = s->iv_start[id];
    int64_t en = s->iv_end[id];
    int64_t chosen = -1;
    for (int64_t k = 0; k < s->n_slots; k++) {
        if (s->slot_end[k] <= st) {
            chosen = k;
            break;
        }
    }
    if (chosen == -1) {
        chosen = s->n_slots++;
    }
    s->slot_end[chosen] = en;
    s->iv_reg[id] = -1;
    s->iv_slot[id] = chosen;
    s->st_spills++;
}

static void run_lsra(Lsra *s) {
    /* Populate unhandled in sorted order */
    for (int64_t v = 0; v < BASE_VREGS; v++) {
        if (s->iv_alive[v]) {
            insert_unhandled(s, v);
        }
    }

    while (s->unh_len > 0) {
        /* Pop earliest interval (index 0) */
        int64_t cur = s->unh[0];
        for (int64_t k = 1; k < s->unh_len; k++) {
            s->unh[k - 1] = s->unh[k];
        }
        s->unh_len--;
        int64_t pos = s->iv_start[cur];

        /* 1. Update active: expire or move to inactive (entered a lifetime hole) */
        int64_t new_act = 0;
        for (int64_t k = 0; k < s->act_len; k++) {
            int64_t it = s->act[k];
            if (s->iv_end[it] <= pos) {
                /* Handled */
            } else if (!iv_covers(s, it, pos)) {
                s->inact[s->inact_len++] = it;
            } else {
                s->act[new_act++] = it;
            }
        }
        s->act_len = new_act;

        /* 2. Update inactive: expire or reactivate (exited a lifetime hole) */
        int64_t new_inact = 0;
        for (int64_t k = 0; k < s->inact_len; k++) {
            int64_t it = s->inact[k];
            if (s->iv_end[it] <= pos) {
                /* Handled */
            } else if (iv_covers(s, it, pos)) {
                s->act[s->act_len++] = it;
                s->st_hole_react++;
            } else {
                s->inact[new_inact++] = it;
            }
        }
        s->inact_len = new_inact;

        /* 3. TryAllocateFreeReg */
        for (int64_t r = 0; r < K_REGS; r++) {
            s->free_pos[r] = INF_POS;
        }
        for (int64_t k = 0; k < s->act_len; k++) {
            int64_t r = s->iv_reg[s->act[k]];
            s->free_pos[r] = 0;
        }
        for (int64_t k = 0; k < s->inact_len; k++) {
            int64_t it = s->inact[k];
            int64_t ix = iv_first_intersect(s, cur, it);
            if (ix < INF_POS) {
                int64_t r = s->iv_reg[it];
                if (ix < s->free_pos[r]) s->free_pos[r] = ix;
            }
        }
        for (int64_t r = 0; r < N_CALLER_SAVED; r++) {
            int64_t fx = fixed_first_intersect(s, r, cur);
            if (fx < s->free_pos[r]) s->free_pos[r] = fx;
        }

        /* Check move-coalescing hint first */
        int64_t best_r = -1;
        int64_t h = s->iv_hint[cur];
        if (h >= 0 && s->iv_reg[h] >= 0) {
            int64_t hr = s->iv_reg[h];
            if (s->free_pos[hr] >= s->iv_end[cur]) {
                best_r = hr;
                s->st_hint_hits++;
            }
        }
        if (best_r == -1) {
            best_r = 0;
            for (int64_t r = 1; r < K_REGS; r++) {
                if (s->free_pos[r] > s->free_pos[best_r]) {
                    best_r = r;
                }
            }
        }

        if (s->free_pos[best_r] >= s->iv_end[cur]) {
            s->iv_reg[cur] = best_r;
            s->act[s->act_len++] = cur;
            continue;
        }
        if (s->free_pos[best_r] > pos && s->n_iv < MAX_INTERVALS) {
            int64_t sp = choose_split_pos(s, cur, pos, s->free_pos[best_r]);
            split_interval(s, cur, sp);
            s->iv_reg[cur] = best_r;
            s->act[s->act_len++] = cur;
            continue;
        }

        /* 4. AllocateBlockedReg */
        for (int64_t r = 0; r < K_REGS; r++) {
            s->next_use[r] = INF_POS;
            s->block_pos[r] = INF_POS;
        }
        for (int64_t r = 0; r < N_CALLER_SAVED; r++) {
            int64_t fx = fixed_first_intersect(s, r, cur);
            s->block_pos[r] = fx;
            if (fx < s->next_use[r]) s->next_use[r] = fx;
        }
        for (int64_t k = 0; k < s->act_len; k++) {
            int64_t it = s->act[k];
            int64_t r = s->iv_reg[it];
            if (s->iv_start[it] == pos) {
                s->block_pos[r] = pos;
                s->next_use[r] = 0;
            } else {
                int64_t nu = iv_first_use_after(s, it, pos, 1);
                if (nu < s->next_use[r]) s->next_use[r] = nu;
            }
        }
        for (int64_t k = 0; k < s->inact_len; k++) {
            int64_t it = s->inact[k];
            int64_t ix = iv_first_intersect(s, cur, it);
            if (ix < INF_POS) {
                int64_t r = s->iv_reg[it];
                int64_t nu = iv_first_use_after(s, it, pos, 1);
                if (nu < s->next_use[r]) s->next_use[r] = nu;
            }
        }

        int64_t ev_r = 0;
        for (int64_t r = 1; r < K_REGS; r++) {
            if (s->next_use[r] > s->next_use[ev_r]) {
                ev_r = r;
            }
        }

        int64_t cur_first_use = iv_first_use_after(s, cur, pos, 1);
        if (cur_first_use >= s->next_use[ev_r] || s->block_pos[ev_r] <= pos ||
            s->n_iv + 4 >= MAX_INTERVALS) {
            /* Spill cur (or split cold prefix before first register use) */
            if (cur_first_use > pos && cur_first_use < s->iv_end[cur] &&
                s->n_iv < MAX_INTERVALS) {
                split_interval(s, cur, cur_first_use);
            }
            assign_spill_slot(s, cur);
        } else {
            /* Evict active/inactive intervals occupying ev_r */
            s->st_evictions++;
            int64_t na = 0;
            for (int64_t k = 0; k < s->act_len; k++) {
                int64_t it = s->act[k];
                if (s->iv_reg[it] == ev_r) {
                    split_interval(s, it, pos);
                } else {
                    s->act[na++] = it;
                }
            }
            s->act_len = na;

            int64_t ni = 0;
            for (int64_t k = 0; k < s->inact_len; k++) {
                int64_t it = s->inact[k];
                if (s->iv_reg[it] == ev_r && iv_first_intersect(s, cur, it) < INF_POS) {
                    split_interval(s, it, pos);
                } else {
                    s->inact[ni++] = it;
                }
            }
            s->inact_len = ni;

            if (s->block_pos[ev_r] < s->iv_end[cur]) {
                int64_t sp = choose_split_pos(s, cur, pos, s->block_pos[ev_r]);
                split_interval(s, cur, sp);
            }
            s->iv_reg[cur] = ev_r;
            s->act[s->act_len++] = cur;
        }
    }
}

static void verify_and_hash(Lsra *s) {
    /* 1. Count post-allocation register-coalesced moves */
    for (int64_t m = 0; m < N_MOVES; m++) {
        if (s->mv_status[m] == 0) {
            int64_t u = find_rep(s, s->mv_src[m]);
            int64_t v = find_rep(s, s->mv_dst[m]);
            if (s->iv_reg[u] >= 0 && s->iv_reg[u] == s->iv_reg[v]) {
                s->mv_status[m] = 2;
                s->st_coal_reg++;
            } else {
                s->mv_status[m] = 3;
                s->st_moves_left++;
            }
        }
    }

    /* 2. Exact soundness verifier: zero physical register or call-clobber interference */
    int64_t conflicts = 0;
    for (int64_t i = 0; i < s->n_iv; i++) {
        if (!s->iv_alive[i]) continue;
        int64_t ri = s->iv_reg[i];
        if (ri >= 0) {
            if (fixed_first_intersect(s, ri, i) < INF_POS) {
                conflicts++;
            }
            for (int64_t j = i + 1; j < s->n_iv; j++) {
                if (s->iv_alive[j] && s->iv_reg[j] == ri) {
                    if (iv_first_intersect(s, i, j) < INF_POS) {
                        conflicts++;
                    }
                }
            }
        }
    }
    s->st_verify_conflicts += conflicts;
    if (s->n_slots > s->st_max_slots) s->st_max_slots = s->n_slots;
    s->st_total_iv += s->n_iv;

    /* 3. Fold deterministic 64-bit FNV-1a checksum over all allocated intervals */
    int64_t func_acc = 0;
    for (int64_t i = 0; i < s->n_iv; i++) {
        if (!s->iv_alive[i]) continue;
        int64_t packed = (s->iv_parent[i] * 131072) + ((s->iv_reg[i] + 2) * 4096) +
                         ((s->iv_slot[i] + 2) * 64) + s->iv_nseg[i];
        int64_t span = s->iv_start[i] * 1024 + s->iv_end[i];
        s->fnv_alloc = fnv64_step(s->fnv_alloc, packed);
        s->fnv_alloc = fnv64_step(s->fnv_alloc, span);
        func_acc += packed + span;
    }
    s->fnv_func = fnv64_step(s->fnv_func, func_acc);
}

int main(int argc, char **argv) {
    int64_t scale = 1;
    if (argc > 1) {
        char *endp = NULL;
        long v = strtol(argv[1], &endp, 10);
        if (endp != argv[1] && *endp == '\0' && v > 0 && v <= 1000000) {
            scale = (int64_t)v;
        }
    }
    int64_t n_funcs = BASE_FUNCS * scale;
    Lsra *s = (Lsra *)calloc(1, sizeof(Lsra));
    if (!s) return 1;
    s->rng = LCG_SEED0;
    s->fnv_alloc = 14695981039346656037ULL;
    s->fnv_func = 14695981039346656037ULL;

    for (int64_t f = 0; f < n_funcs; f++) {
        generate_function(s);
        coalesce_moves_pre(s);
        run_lsra(s);
        verify_and_hash(s);
    }

    printf("compiler_lsra_spill_coal scale=%lld funcs=%lld regs=%d vregs=%d moves=%d\n",
           (long long)scale, (long long)n_funcs, K_REGS, BASE_VREGS, N_MOVES);
    printf("stats intervals=%lld holes=%lld splits=%lld spills=%lld evictions=%lld hole_react=%lld max_slots=%lld\n",
           (long long)s->st_total_iv, (long long)s->st_holes_gen, (long long)s->st_splits,
           (long long)s->st_spills, (long long)s->st_evictions, (long long)s->st_hole_react,
           (long long)s->st_max_slots);
    printf("coalesce pre=%lld reg=%lld hint_hits=%lld moves_left=%lld verify_conflicts=%lld\n",
           (long long)s->st_coal_pre, (long long)s->st_coal_reg, (long long)s->st_hint_hits,
           (long long)s->st_moves_left, (long long)s->st_verify_conflicts);
    printf("result alloc_fnv64=%016llx func_fnv64=%016llx\n",
           (unsigned long long)s->fnv_alloc, (unsigned long long)s->fnv_func);

    free(s);
    return 0;
}
