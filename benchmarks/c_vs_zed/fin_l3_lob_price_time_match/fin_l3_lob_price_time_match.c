/* Level-3 Limit Order Book (L3 LOB) Price-Time Priority Matching Engine
 * with Cancel, In-Place/Reprice Modify, Rolling VWAP, and L2 Depth Snapshots (C99 Reference).
 * Pure deterministic integer computation, bit-exact parity with Pure-Zed counterpart.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define N_TICKS 4096
#define N_BLOCKS 64
#define BLOCK_SHIFT 6
#define BASE_PRICE_CENTS 10000
#define INIT_MID_TICK 2048
#define MAX_SLOTS 32768
#define VWAP_WIN 256
#define BASE_EVENTS 250000
#define WARMUP_EVENTS 2000
#define SNAP_MASK 255
#define SIDE_BID 0
#define SIDE_ASK 1
#define NIL_SLOT (-1)
#define NO_BID (-1)
#define NO_ASK N_TICKS

typedef struct {
    int64_t b_head[N_TICKS];
    int64_t b_tail[N_TICKS];
    int64_t b_qty[N_TICKS];
    int64_t b_cnt[N_TICKS];
    int64_t a_head[N_TICKS];
    int64_t a_tail[N_TICKS];
    int64_t a_qty[N_TICKS];
    int64_t a_cnt[N_TICKS];
    int64_t b_l1[N_BLOCKS];
    int64_t a_l1[N_BLOCKS];
    int64_t o_oid[MAX_SLOTS];
    int64_t o_side[MAX_SLOTS];
    int64_t o_px[MAX_SLOTS];
    int64_t o_qty[MAX_SLOTS];
    int64_t o_prev[MAX_SLOTS];
    int64_t o_next[MAX_SLOTS];
    int64_t o_act[MAX_SLOTS];
    int64_t o_seq[MAX_SLOTS];
    int64_t active[MAX_SLOTS];
    int64_t free_stk[MAX_SLOTS];
    int64_t w_px[VWAP_WIN];
    int64_t w_qty[VWAP_WIN];
    int64_t w_sgn[VWAP_WIN];
    int64_t best_bid;
    int64_t best_ask;
    int64_t active_cnt;
    int64_t free_top;
    int64_t next_oid;
    int64_t mid_ref;
    uint32_t rng;
    int64_t w_pos;
    int64_t w_cnt;
    int64_t w_vol;
    int64_t w_notional;
    int64_t w_imbal;
    int64_t trades;
    int64_t vol;
    int64_t notional;
    int64_t limits_added;
    int64_t markets_sent;
    int64_t ioc_expired;
    int64_t cancels;
    int64_t canceled_qty;
    int64_t mod_inplace;
    int64_t mod_reprice;
    int64_t snaps;
    int64_t valid_snaps;
    int64_t spread_sum;
    int64_t max_depth;
    uint64_t trade_hash;
    uint64_t book_hash;
} Lob;

static int64_t clamp_i64(int64_t v, int64_t lo, int64_t hi) {
    if (v < lo) return lo;
    if (v > hi) return hi;
    return v;
}

static uint32_t rng_next(uint32_t s) {
    s ^= s << 13;
    s ^= s >> 17;
    s ^= s << 5;
    return s;
}

static uint64_t fnv64_step(uint64_t h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h ^= (uv >> (k * 8)) & 0xFFULL;
        h *= 1099511628211ULL;
    }
    return h;
}

static int64_t find_best_bid(const int64_t *b_cnt, const int64_t *b_l1, int64_t start_px) {
    if (start_px < 0) return NO_BID;
    int64_t px = start_px >= N_TICKS ? N_TICKS - 1 : start_px;
    int64_t blk = px >> BLOCK_SHIFT;
    int64_t lo = blk << BLOCK_SHIFT;
    for (int64_t p = px; p >= lo; p--) {
        if (b_cnt[p] > 0) return p;
    }
    for (int64_t b = blk - 1; b >= 0; b--) {
        if (b_l1[b] > 0) {
            int64_t hi = (b << BLOCK_SHIFT) + 63;
            int64_t b_lo = b << BLOCK_SHIFT;
            for (int64_t p = hi; p >= b_lo; p--) {
                if (b_cnt[p] > 0) return p;
            }
        }
    }
    return NO_BID;
}

static int64_t find_best_ask(const int64_t *a_cnt, const int64_t *a_l1, int64_t start_px) {
    if (start_px >= N_TICKS) return NO_ASK;
    int64_t px = start_px < 0 ? 0 : start_px;
    int64_t blk = px >> BLOCK_SHIFT;
    int64_t hi = (blk << BLOCK_SHIFT) + 63;
    for (int64_t p = px; p <= hi; p++) {
        if (a_cnt[p] > 0) return p;
    }
    for (int64_t b = blk + 1; b < N_BLOCKS; b++) {
        if (a_l1[b] > 0) {
            int64_t b_lo = b << BLOCK_SHIFT;
            int64_t b_hi = b_lo + 63;
            for (int64_t p = b_lo; p <= b_hi; p++) {
                if (a_cnt[p] > 0) return p;
            }
        }
    }
    return NO_ASK;
}

static void init_lob(Lob *lob) {
    for (int64_t i = 0; i < N_TICKS; i++) {
        lob->b_head[i] = NIL_SLOT;
        lob->b_tail[i] = NIL_SLOT;
        lob->b_qty[i] = 0;
        lob->b_cnt[i] = 0;
        lob->a_head[i] = NIL_SLOT;
        lob->a_tail[i] = NIL_SLOT;
        lob->a_qty[i] = 0;
        lob->a_cnt[i] = 0;
    }
    for (int64_t i = 0; i < N_BLOCKS; i++) {
        lob->b_l1[i] = 0;
        lob->a_l1[i] = 0;
    }
    for (int64_t i = 0; i < MAX_SLOTS; i++) {
        lob->o_oid[i] = 0;
        lob->o_side[i] = 0;
        lob->o_px[i] = 0;
        lob->o_qty[i] = 0;
        lob->o_prev[i] = NIL_SLOT;
        lob->o_next[i] = NIL_SLOT;
        lob->o_act[i] = NIL_SLOT;
        lob->o_seq[i] = 0;
        lob->active[i] = NIL_SLOT;
        lob->free_stk[i] = MAX_SLOTS - 1 - i;
    }
    for (int64_t i = 0; i < VWAP_WIN; i++) {
        lob->w_px[i] = 0;
        lob->w_qty[i] = 0;
        lob->w_sgn[i] = 0;
    }
    lob->best_bid = NO_BID;
    lob->best_ask = NO_ASK;
    lob->active_cnt = 0;
    lob->free_top = MAX_SLOTS;
    lob->next_oid = 1;
    lob->mid_ref = INIT_MID_TICK;
    lob->rng = 2463534242U;
    lob->w_pos = 0;
    lob->w_cnt = 0;
    lob->w_vol = 0;
    lob->w_notional = 0;
    lob->w_imbal = 0;
    lob->trades = 0;
    lob->vol = 0;
    lob->notional = 0;
    lob->limits_added = 0;
    lob->markets_sent = 0;
    lob->ioc_expired = 0;
    lob->cancels = 0;
    lob->canceled_qty = 0;
    lob->mod_inplace = 0;
    lob->mod_reprice = 0;
    lob->snaps = 0;
    lob->valid_snaps = 0;
    lob->spread_sum = 0;
    lob->max_depth = 0;
    lob->trade_hash = 14695981039346656037ULL;
    lob->book_hash = 14695981039346656037ULL;
}

static void link_order(Lob *lob, int64_t slot, int64_t side, int64_t px, int64_t qty, int64_t oid,
                       int64_t seq) {
    int64_t blk = px >> BLOCK_SHIFT;
    int64_t tail;
    if (side == SIDE_BID) {
        tail = lob->b_tail[px];
        if (tail == NIL_SLOT) {
            lob->b_head[px] = slot;
        } else {
            lob->o_next[tail] = slot;
        }
        lob->b_tail[px] = slot;
        lob->b_qty[px] += qty;
        lob->b_cnt[px] += 1;
        lob->b_l1[blk] += 1;
        if (px > lob->best_bid) lob->best_bid = px;
    } else {
        tail = lob->a_tail[px];
        if (tail == NIL_SLOT) {
            lob->a_head[px] = slot;
        } else {
            lob->o_next[tail] = slot;
        }
        lob->a_tail[px] = slot;
        lob->a_qty[px] += qty;
        lob->a_cnt[px] += 1;
        lob->a_l1[blk] += 1;
        if (px < lob->best_ask) lob->best_ask = px;
    }
    lob->o_oid[slot] = oid;
    lob->o_side[slot] = side;
    lob->o_px[slot] = px;
    lob->o_qty[slot] = qty;
    lob->o_prev[slot] = tail;
    lob->o_next[slot] = NIL_SLOT;
    lob->o_seq[slot] = seq;
    int64_t idx = lob->active_cnt;
    lob->active[idx] = slot;
    lob->o_act[slot] = idx;
    lob->active_cnt = idx + 1;
    if (lob->active_cnt > lob->max_depth) lob->max_depth = lob->active_cnt;
}

static void unlink_order(Lob *lob, int64_t slot) {
    int64_t side = lob->o_side[slot];
    int64_t px = lob->o_px[slot];
    int64_t qty = lob->o_qty[slot];
    int64_t prv = lob->o_prev[slot];
    int64_t nxt = lob->o_next[slot];
    int64_t act_i = lob->o_act[slot];
    int64_t blk = px >> BLOCK_SHIFT;
    if (prv != NIL_SLOT) lob->o_next[prv] = nxt;
    if (nxt != NIL_SLOT) lob->o_prev[nxt] = prv;
    if (side == SIDE_BID) {
        if (prv == NIL_SLOT) lob->b_head[px] = nxt;
        if (nxt == NIL_SLOT) lob->b_tail[px] = prv;
        lob->b_qty[px] -= qty;
        lob->b_cnt[px] -= 1;
        lob->b_l1[blk] -= 1;
        if (px == lob->best_bid && lob->b_cnt[px] == 0) {
            lob->best_bid = find_best_bid(lob->b_cnt, lob->b_l1, px - 1);
        }
    } else {
        if (prv == NIL_SLOT) lob->a_head[px] = nxt;
        if (nxt == NIL_SLOT) lob->a_tail[px] = prv;
        lob->a_qty[px] -= qty;
        lob->a_cnt[px] -= 1;
        lob->a_l1[blk] -= 1;
        if (px == lob->best_ask && lob->a_cnt[px] == 0) {
            lob->best_ask = find_best_ask(lob->a_cnt, lob->a_l1, px + 1);
        }
    }
    int64_t last_i = lob->active_cnt - 1;
    int64_t last_slot = lob->active[last_i];
    if (act_i != last_i) {
        lob->active[act_i] = last_slot;
        lob->o_act[last_slot] = act_i;
    }
    lob->o_act[slot] = NIL_SLOT;
    lob->o_qty[slot] = 0;
    lob->active_cnt = last_i;
    lob->free_stk[lob->free_top] = slot;
    lob->free_top += 1;
}

static void record_trade(Lob *lob, int64_t taker_side, int64_t taker_oid, int64_t maker_oid,
                         int64_t exec_px, int64_t fill_qty, int64_t seq) {
    int64_t px_cents = BASE_PRICE_CENTS + exec_px;
    int64_t sgn = taker_side == SIDE_BID ? fill_qty : -fill_qty;
    lob->trades += 1;
    lob->vol += fill_qty;
    lob->notional += fill_qty * px_cents;
    int64_t pos = lob->w_pos;
    if (lob->w_cnt >= VWAP_WIN) {
        int64_t old_q = lob->w_qty[pos];
        lob->w_vol -= old_q;
        lob->w_notional -= old_q * lob->w_px[pos];
        lob->w_imbal -= lob->w_sgn[pos];
    } else {
        lob->w_cnt += 1;
    }
    lob->w_px[pos] = px_cents;
    lob->w_qty[pos] = fill_qty;
    lob->w_sgn[pos] = sgn;
    lob->w_vol += fill_qty;
    lob->w_notional += fill_qty * px_cents;
    lob->w_imbal += sgn;
    lob->w_pos = (pos + 1) & (VWAP_WIN - 1);
    uint64_t h = fnv64_step(lob->trade_hash, seq * 65536 + exec_px);
    h = fnv64_step(h, maker_oid * 1024 + fill_qty);
    lob->trade_hash = fnv64_step(h, taker_oid * 2 + taker_side);
}

static void match_incoming(Lob *lob, int64_t side, int64_t limit_px, int64_t init_qty,
                           int is_ioc, int64_t oid, int64_t seq) {
    int64_t rem = init_qty;
    if (side == SIDE_BID) {
        while (rem > 0 && lob->best_ask < N_TICKS && lob->best_ask <= limit_px) {
            int64_t px = lob->best_ask;
            int64_t maker = lob->a_head[px];
            int64_t mqty = lob->o_qty[maker];
            int64_t fill = rem < mqty ? rem : mqty;
            record_trade(lob, SIDE_BID, oid, lob->o_oid[maker], px, fill, seq);
            if (fill == mqty) {
                unlink_order(lob, maker);
            } else {
                lob->o_qty[maker] = mqty - fill;
                lob->a_qty[px] -= fill;
            }
            rem -= fill;
        }
    } else {
        while (rem > 0 && lob->best_bid >= 0 && lob->best_bid >= limit_px) {
            int64_t px = lob->best_bid;
            int64_t maker = lob->b_head[px];
            int64_t mqty = lob->o_qty[maker];
            int64_t fill = rem < mqty ? rem : mqty;
            record_trade(lob, SIDE_ASK, oid, lob->o_oid[maker], px, fill, seq);
            if (fill == mqty) {
                unlink_order(lob, maker);
            } else {
                lob->o_qty[maker] = mqty - fill;
                lob->b_qty[px] -= fill;
            }
            rem -= fill;
        }
    }
    if (rem > 0) {
        if (is_ioc) {
            lob->ioc_expired += 1;
        } else if (lob->free_top > 0) {
            lob->free_top -= 1;
            int64_t slot = lob->free_stk[lob->free_top];
            link_order(lob, slot, side, limit_px, rem, oid, seq);
            lob->limits_added += 1;
        }
    }
}

static void do_cancel(Lob *lob) {
    if (lob->active_cnt == 0) return;
    lob->rng = rng_next(lob->rng);
    int64_t idx = (int64_t)(lob->rng % (uint32_t)lob->active_cnt);
    int64_t slot = lob->active[idx];
    int64_t qty = lob->o_qty[slot];
    unlink_order(lob, slot);
    lob->cancels += 1;
    lob->canceled_qty += qty;
}

static void do_modify(Lob *lob, int64_t seq) {
    if (lob->active_cnt == 0) return;
    uint32_t r1 = rng_next(lob->rng);
    uint32_t r2 = rng_next(r1);
    lob->rng = r2;
    int64_t idx = (int64_t)(r1 % (uint32_t)lob->active_cnt);
    int64_t slot = lob->active[idx];
    int64_t side = lob->o_side[slot];
    int64_t old_px = lob->o_px[slot];
    int64_t old_qty = lob->o_qty[slot];
    int64_t oid = lob->o_oid[slot];
    if ((r2 % 10U) < 4U && old_qty > 1) {
        int64_t new_qty = 1 + (int64_t)((r2 >> 4) % (uint32_t)(old_qty - 1));
        int64_t diff = old_qty - new_qty;
        lob->o_qty[slot] = new_qty;
        if (side == SIDE_BID) {
            lob->b_qty[old_px] -= diff;
        } else {
            lob->a_qty[old_px] -= diff;
        }
        lob->mod_inplace += 1;
    } else {
        int64_t dp = (int64_t)((r2 >> 4) % 9U) - 4;
        int64_t new_px = clamp_i64(old_px + dp, 0, N_TICKS - 1);
        int64_t new_qty = 10 + (int64_t)((r2 >> 10) % 240U);
        unlink_order(lob, slot);
        lob->mod_reprice += 1;
        match_incoming(lob, side, new_px, new_qty, 0, oid, seq);
    }
}

static void take_snapshot(Lob *lob) {
    int64_t bq = 0;
    int64_t aq = 0;
    int64_t acc = 0;
    int64_t p = lob->best_bid;
    for (int k = 0; k < 5 && p >= 0; k++) {
        int64_t q = lob->b_qty[p];
        bq += q;
        acc += p * 1024 + q;
        p = find_best_bid(lob->b_cnt, lob->b_l1, p - 1);
    }
    p = lob->best_ask;
    for (int k = 0; k < 5 && p < N_TICKS; k++) {
        int64_t q = lob->a_qty[p];
        aq += q;
        acc += p * 1024 + q;
        p = find_best_ask(lob->a_cnt, lob->a_l1, p + 1);
    }
    int64_t win_vwap_e4 = lob->w_vol > 0 ? (lob->w_notional * 100) / lob->w_vol : 0;
    lob->snaps += 1;
    if (lob->best_bid >= 0 && lob->best_ask < N_TICKS) {
        lob->valid_snaps += 1;
        lob->spread_sum += lob->best_ask - lob->best_bid;
    }
    uint64_t h = fnv64_step(lob->book_hash, lob->best_bid * 8192 + lob->best_ask);
    h = fnv64_step(h, bq * 65536 + aq);
    h = fnv64_step(h, acc);
    h = fnv64_step(h, win_vwap_e4);
    lob->book_hash = fnv64_step(h, lob->w_imbal);
}

static void step_event(Lob *lob, int64_t ev) {
    uint32_t r1 = rng_next(lob->rng);
    uint32_t r2 = rng_next(r1);
    lob->rng = r2;
    if ((ev & 63) == 0) {
        int64_t step = (int64_t)(r1 % 5U) - 2;
        int64_t pull = lob->mid_ref > INIT_MID_TICK + 120 ? -1 :
                       (lob->mid_ref < INIT_MID_TICK - 120 ? 1 : 0);
        lob->mid_ref = clamp_i64(lob->mid_ref + step + pull, 64, N_TICKS - 65);
    }
    int64_t op = ev < WARMUP_EVENTS ? 0 : (int64_t)(r1 % 100U);
    if (op < 50) {
        int64_t side = (int64_t)((r1 >> 8) & 1U);
        int64_t agg = (int64_t)((r1 >> 9) % 5U);
        int64_t off = agg == 0 ? ((int64_t)((r2 >> 2) % 7U) - 3)
                               : (1 + (int64_t)((r2 >> 2) % 32U));
        int64_t raw_px = side == SIDE_BID
                             ? (agg == 0 ? lob->mid_ref + off : lob->mid_ref - off)
                             : (agg == 0 ? lob->mid_ref - off : lob->mid_ref + off);
        int64_t px = clamp_i64(raw_px, 0, N_TICKS - 1);
        int64_t qty = 5 + (int64_t)((r2 >> 10) % 196U);
        int64_t oid = lob->next_oid;
        lob->next_oid += 1;
        match_incoming(lob, side, px, qty, 0, oid, ev);
    } else if (op < 58) {
        int64_t side = (int64_t)((r1 >> 8) & 1U);
        int64_t off = (int64_t)((r2 >> 2) % 7U) - 2;
        int64_t raw_px = side == SIDE_BID ? lob->mid_ref + off : lob->mid_ref - off;
        int64_t px = clamp_i64(raw_px, 0, N_TICKS - 1);
        int64_t qty = 10 + (int64_t)((r2 >> 10) % 250U);
        int64_t oid = lob->next_oid;
        lob->next_oid += 1;
        match_incoming(lob, side, px, qty, 1, oid, ev);
    } else if (op < 64) {
        int64_t side = (int64_t)((r1 >> 8) & 1U);
        int64_t px = side == SIDE_BID ? N_TICKS - 1 : 0;
        int64_t qty = 15 + (int64_t)((r2 >> 10) % 300U);
        int64_t oid = lob->next_oid;
        lob->next_oid += 1;
        lob->markets_sent += 1;
        match_incoming(lob, side, px, qty, 1, oid, ev);
    } else if (op < 84) {
        do_cancel(lob);
    } else {
        do_modify(lob, ev);
    }
    if ((ev & SNAP_MASK) == SNAP_MASK) {
        take_snapshot(lob);
    }
}

int main(int argc, char **argv) {
    int64_t scale = 1;
    if (argc > 1) {
        long v = strtol(argv[1], NULL, 10);
        if (v > 0 && v <= 1000000) scale = (int64_t)v;
    }
    int64_t n_events = BASE_EVENTS * scale;
    Lob *lob = (Lob *)calloc(1, sizeof(Lob));
    if (!lob) return 1;
    init_lob(lob);

    for (int64_t ev = 0; ev < n_events; ev++) {
        step_event(lob, ev);
    }
    take_snapshot(lob);
    for (int64_t i = 0; i < lob->active_cnt; i++) {
        int64_t s = lob->active[i];
        int64_t packed = (lob->o_oid[s] << 20) ^ (lob->o_px[s] << 10) ^
                         (lob->o_qty[s] << 1) ^ lob->o_side[s];
        lob->book_hash = fnv64_step(lob->book_hash, packed);
    }

    int64_t vwap_e4 = lob->vol > 0 ? (lob->notional * 100) / lob->vol : 0;
    int64_t win_vwap_e4 = lob->w_vol > 0 ? (lob->w_notional * 100) / lob->w_vol : 0;
    int64_t avg_spread_e2 = lob->valid_snaps > 0 ? (lob->spread_sum * 100) / lob->valid_snaps : 0;

    printf("fin_l3_lob_price_time_match scale=%lld events=%lld ticks=%d slots=%d\n",
           (long long)scale, (long long)n_events, N_TICKS, MAX_SLOTS);
    printf("stats trades=%lld vol=%lld limits=%lld markets=%lld ioc_exp=%lld cancels=%lld "
           "mod_in=%lld mod_rep=%lld\n",
           (long long)lob->trades, (long long)lob->vol, (long long)lob->limits_added,
           (long long)lob->markets_sent, (long long)lob->ioc_expired, (long long)lob->cancels,
           (long long)lob->mod_inplace, (long long)lob->mod_reprice);
    printf("book active=%lld max_depth=%lld best_bid=%lld best_ask=%lld avg_spread_e2=%lld "
           "canceled_qty=%lld\n",
           (long long)lob->active_cnt, (long long)lob->max_depth, (long long)lob->best_bid,
           (long long)lob->best_ask, (long long)avg_spread_e2, (long long)lob->canceled_qty);
    printf("result vwap_e4=%lld win_vwap_e4=%lld trade_fnv64=%016llx book_fnv64=%016llx\n",
           (long long)vwap_e4, (long long)win_vwap_e4,
           (unsigned long long)lob->trade_hash, (unsigned long long)lob->book_hash);

    free(lob);
    return 0;
}
