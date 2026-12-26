/*
 * Deterministic In-Memory B+Tree (Order 32) Benchmark with Bulk Insert,
 * Node Splits/Merges, Prefix-Compressed Binary Search, Range Scans, and MVCC.
 *
 * Bit-exact C99 reference paired with db_bptree_bulk_range_mvcc.zed.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define ORDER_M       32
#define MAX_KEYS      31
#define MIN_KEYS      15
#define MAX_CH        32
#define BULK_FILL     24
#define MAX_NODES     4096
#define MAX_VERS      65536
#define MAX_TXNS      4096

#define N_BULK        24576
#define N_DYN_INS     8192
#define N_DYN_DEL     10240
#define N_PT_LOOKUPS  65536
#define N_RANGE_SCANS 2048
#define BASE_ROUNDS   12

#define U32_MASK      UINT64_C(4294967295)
#define LCG_MASK      INT64_C(2147483647)

/* Telemetry indices in st[0..19] */
#define ST_ROOT       0
#define ST_HEIGHT     1
#define ST_NODE_CNT   2
#define ST_VER_CNT    3
#define ST_TX_CNT     4
#define ST_CUR_TS     5
#define ST_FIRST_LEAF 6
#define ST_LSPLITS    7
#define ST_ISPLITS    8
#define ST_LBORROWS   9
#define ST_LMERGES    10
#define ST_IBORROWS   11
#define ST_IMERGES    12
#define ST_PFX_FAST   13
#define ST_BS_STEPS   14
#define ST_INS_NEW    15
#define ST_UPD_VER    16
#define ST_DEL_PHYS   17
#define ST_DEL_LOG    18
#define ST_COMMITS    19

typedef struct {
    int64_t hi;
    int64_t lo;
} Hash64;

typedef struct {
    int64_t *n_leaf;
    int64_t *n_cnt;
    int64_t *n_next;
    int64_t *n_prev;
    int64_t *n_pfx;
    int64_t *n_mask;
    int64_t *sfx;
    int64_t *val_ch;
    int64_t *v_val;
    int64_t *v_xmin;
    int64_t *v_xmax;
    int64_t *v_next;
    int64_t *tx_cts;
    int64_t *st;
} BPTree;

static int64_t lcg_next(int64_t s) {
    return (int64_t)(((uint64_t)s * UINT64_C(1103515245) + UINT64_C(12345)) & (uint64_t)LCG_MASK);
}

static Hash64 fnv64_init(void) {
    Hash64 h;
    h.hi = INT64_C(3421674724);
    h.lo = INT64_C(2216829733);
    return h;
}

static Hash64 fnv64_i64(Hash64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    uint64_t hi = (uint64_t)h.hi;
    uint64_t lo = (uint64_t)h.lo;
    for (int k = 0; k < 8; k++) {
        uint64_t x = lo ^ ((uv >> (k * 8)) & UINT64_C(255));
        uint64_t p = x * UINT64_C(435);
        uint64_t nhi = (hi * UINT64_C(435) + (x & UINT64_C(16777215)) * UINT64_C(256) + (p >> 32)) & U32_MASK;
        hi = nhi;
        lo = p & U32_MASK;
    }
    Hash64 out;
    out.hi = (int64_t)hi;
    out.lo = (int64_t)lo;
    return out;
}

static void fnv64_hex(Hash64 h, char out[17]) {
    static const char hex[] = "0123456789abcdef";
    for (int i = 0; i < 16; i++) {
        uint64_t limb = (i < 8) ? (uint64_t)h.hi : (uint64_t)h.lo;
        int shift = (7 - (i & 7)) * 4;
        out[i] = hex[(limb >> shift) & 15u];
    }
    out[16] = '\0';
}

static int64_t parse_scale(const char *s) {
    if (!s || s[0] == '\0') {
        return 1;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        unsigned char b = (unsigned char)s[i];
        if (b < '0' || b > '9' || acc > 100000) {
            return 1;
        }
        acc = acc * 10 + (int64_t)(b - '0');
    }
    return (acc > 0 && acc <= 100000) ? acc : 1;
}

static int64_t diff_to_mask(int64_t d) {
    uint64_t m = (uint64_t)d;
    m |= m >> 1;
    m |= m >> 2;
    m |= m >> 4;
    m |= m >> 8;
    m |= m >> 16;
    m |= m >> 32;
    return (int64_t)m;
}

static int64_t key_at(const BPTree *t, int64_t n, int64_t i) {
    return t->n_pfx[n] + t->sfx[n * MAX_KEYS + i];
}

static void write_node_keys_raw(BPTree *t, int64_t n, const int64_t *raw_keys, int64_t cnt) {
    t->n_cnt[n] = cnt;
    if (cnt <= 0) {
        t->n_pfx[n] = 0;
        t->n_mask[n] = 0;
        return;
    }
    int64_t k0 = raw_keys[0];
    int64_t kl = raw_keys[cnt - 1];
    int64_t mask = diff_to_mask((int64_t)((uint64_t)k0 ^ (uint64_t)kl));
    int64_t pfx = k0 - (int64_t)((uint64_t)k0 & (uint64_t)mask);
    int64_t base = n * MAX_KEYS;
    t->n_pfx[n] = pfx;
    t->n_mask[n] = mask;
    for (int64_t i = 0; i < cnt; i++) {
        t->sfx[base + i] = raw_keys[i] - pfx;
    }
}

static int64_t node_bsearch(BPTree *t, int64_t n, int64_t key) {
    int64_t cnt = t->n_cnt[n];
    if (cnt <= 0) {
        return 0;
    }
    int64_t mask = t->n_mask[n];
    int64_t pfx = t->n_pfx[n];
    int64_t q_pfx = key - (int64_t)((uint64_t)key & (uint64_t)mask);
    if (q_pfx < pfx) {
        t->st[ST_PFX_FAST] += 1;
        return 0;
    }
    if (q_pfx > pfx) {
        t->st[ST_PFX_FAST] += 1;
        return cnt;
    }
    int64_t q_sfx = key - pfx;
    int64_t base = n * MAX_KEYS;
    int64_t lo = 0;
    int64_t hi = cnt;
    int64_t steps = 0;
    while (lo < hi) {
        int64_t mid = lo + ((hi - lo) >> 1);
        steps += 1;
        if (t->sfx[base + mid] < q_sfx) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    t->st[ST_BS_STEPS] += steps;
    return lo;
}

static int64_t alloc_node(BPTree *t, int64_t is_leaf) {
    int64_t id = t->st[ST_NODE_CNT];
    t->st[ST_NODE_CNT] = id + 1;
    t->n_leaf[id] = is_leaf;
    t->n_cnt[id] = 0;
    t->n_next[id] = -1;
    t->n_prev[id] = -1;
    t->n_pfx[id] = 0;
    t->n_mask[id] = 0;
    return id;
}

static int64_t alloc_ver(BPTree *t, int64_t val, int64_t xmin, int64_t next_v) {
    int64_t id = t->st[ST_VER_CNT];
    t->st[ST_VER_CNT] = id + 1;
    t->v_val[id] = val;
    t->v_xmin[id] = xmin;
    t->v_xmax[id] = 0;
    t->v_next[id] = next_v;
    return id;
}

static int64_t ver_visible(const BPTree *t, int64_t v, int64_t snap_ts) {
    int64_t xmin = t->v_xmin[v];
    int64_t c_in = t->tx_cts[xmin];
    if (c_in <= 0 || c_in > snap_ts) {
        return 0;
    }
    int64_t xmax = t->v_xmax[v];
    if (xmax == 0) {
        return 1;
    }
    int64_t c_out = t->tx_cts[xmax];
    return (c_out <= 0 || c_out > snap_ts) ? 1 : 0;
}

static int64_t resolve_mvcc(const BPTree *t, int64_t head, int64_t snap_ts, int64_t *out_val, int64_t *out_steps) {
    int64_t v = head;
    int64_t steps = 0;
    while (v >= 0 && steps < 64) {
        steps += 1;
        if (ver_visible(t, v, snap_ts)) {
            *out_val = t->v_val[v];
            *out_steps = steps;
            return 1;
        }
        v = t->v_next[v];
    }
    *out_val = 0;
    *out_steps = steps;
    return 0;
}

static int64_t bulk_key(int64_t idx, int64_t round_id) {
    int64_t tenant = idx >> 11;
    int64_t part = (idx >> 5) & 63;
    int64_t seq = idx & 31;
    return (tenant << 26) + (part << 16) + ((seq * 4 + (round_id & 1)) << 4);
}

static void bptree_bulk_load(BPTree *t, int64_t n_keys, int64_t round_id) {
    int64_t tx_bulk = 1;
    t->tx_cts[tx_bulk] = 1;
    t->st[ST_TX_CNT] = 1;
    t->st[ST_CUR_TS] = 1;
    t->st[ST_COMMITS] = 1;

    int64_t level_nodes[2048];
    int64_t level_min_k[2048];
    int64_t level_cnt = 0;

    int64_t pos = 0;
    int64_t prev_leaf = -1;
    while (pos < n_keys) {
        int64_t rem = n_keys - pos;
        int64_t take = (rem > BULK_FILL) ? BULK_FILL : rem;
        if (rem > BULK_FILL && rem < BULK_FILL + MIN_KEYS) {
            take = rem / 2;
        }
        int64_t leaf = alloc_node(t, 1);
        int64_t raw_k[MAX_KEYS];
        int64_t vc_base = leaf * MAX_CH;
        for (int64_t i = 0; i < take; i++) {
            int64_t k = bulk_key(pos + i, round_id);
            int64_t val = ((k * 31 + (pos + i) * 17 + round_id * 101) & INT64_C(1048575)) + 1;
            int64_t vh = alloc_ver(t, val, tx_bulk, -1);
            raw_k[i] = k;
            t->val_ch[vc_base + i] = vh;
        }
        write_node_keys_raw(t, leaf, raw_k, take);
        t->n_prev[leaf] = prev_leaf;
        if (prev_leaf >= 0) {
            t->n_next[prev_leaf] = leaf;
        } else {
            t->st[ST_FIRST_LEAF] = leaf;
        }
        prev_leaf = leaf;
        level_nodes[level_cnt] = leaf;
        level_min_k[level_cnt] = raw_k[0];
        level_cnt += 1;
        pos += take;
    }

    int64_t height = 1;
    while (level_cnt > 1) {
        int64_t next_nodes[256];
        int64_t next_min_k[256];
        int64_t next_cnt = 0;
        int64_t cpos = 0;
        while (cpos < level_cnt) {
            int64_t rem = level_cnt - cpos;
            int64_t take_ch = (rem > BULK_FILL + 1) ? (BULK_FILL + 1) : rem;
            if (rem > BULK_FILL + 1 && rem < BULK_FILL + 1 + MIN_KEYS + 1) {
                take_ch = rem / 2;
            }
            int64_t inode = alloc_node(t, 0);
            int64_t raw_k[MAX_KEYS];
            int64_t vc_base = inode * MAX_CH;
            for (int64_t i = 0; i < take_ch; i++) {
                t->val_ch[vc_base + i] = level_nodes[cpos + i];
                if (i > 0) {
                    raw_k[i - 1] = level_min_k[cpos + i];
                }
            }
            write_node_keys_raw(t, inode, raw_k, take_ch - 1);
            next_nodes[next_cnt] = inode;
            next_min_k[next_cnt] = level_min_k[cpos];
            next_cnt += 1;
            cpos += take_ch;
        }
        for (int64_t i = 0; i < next_cnt; i++) {
            level_nodes[i] = next_nodes[i];
            level_min_k[i] = next_min_k[i];
        }
        level_cnt = next_cnt;
        height += 1;
    }

    t->st[ST_ROOT] = level_nodes[0];
    t->st[ST_HEIGHT] = height;
    t->st[ST_INS_NEW] += n_keys;
}

static int64_t find_leaf_path(BPTree *t, int64_t key, int64_t p_nodes[8], int64_t p_slots[8], int64_t *out_depth) {
    int64_t cur = t->st[ST_ROOT];
    int64_t depth = 0;
    while (t->n_leaf[cur] == 0) {
        int64_t pos = node_bsearch(t, cur, key);
        int64_t cnt = t->n_cnt[cur];
        int64_t cslot = pos;
        if (pos < cnt && key_at(t, cur, pos) == key) {
            cslot = pos + 1;
        }
        p_nodes[depth] = cur;
        p_slots[depth] = cslot;
        depth += 1;
        cur = t->val_ch[cur * MAX_CH + cslot];
    }
    *out_depth = depth;
    return cur;
}

static void bptree_upsert(BPTree *t, int64_t key, int64_t val, int64_t tx_id) {
    int64_t p_nodes[8];
    int64_t p_slots[8];
    int64_t depth = 0;
    int64_t leaf = find_leaf_path(t, key, p_nodes, p_slots, &depth);
    int64_t pos = node_bsearch(t, leaf, key);
    int64_t cnt = t->n_cnt[leaf];
    int64_t vc_base = leaf * MAX_CH;

    if (pos < cnt && key_at(t, leaf, pos) == key) {
        int64_t old_head = t->val_ch[vc_base + pos];
        if (t->v_xmax[old_head] == 0) {
            t->v_xmax[old_head] = tx_id;
        }
        int64_t nh = alloc_ver(t, val, tx_id, old_head);
        t->val_ch[vc_base + pos] = nh;
        t->st[ST_UPD_VER] += 1;
        return;
    }

    int64_t vh = alloc_ver(t, val, tx_id, -1);
    t->st[ST_INS_NEW] += 1;

    if (cnt < MAX_KEYS) {
        int64_t raw_k[MAX_KEYS];
        for (int64_t i = 0; i < pos; i++) {
            raw_k[i] = key_at(t, leaf, i);
        }
        raw_k[pos] = key;
        for (int64_t i = pos; i < cnt; i++) {
            raw_k[i + 1] = key_at(t, leaf, i);
        }
        for (int64_t i = cnt; i > pos; i--) {
            t->val_ch[vc_base + i] = t->val_ch[vc_base + i - 1];
        }
        t->val_ch[vc_base + pos] = vh;
        write_node_keys_raw(t, leaf, raw_k, cnt + 1);
        return;
    }

    /* Leaf split: 32 keys -> 16 left + 16 right */
    int64_t tmp_k[ORDER_M];
    int64_t tmp_v[ORDER_M];
    for (int64_t i = 0; i < pos; i++) {
        tmp_k[i] = key_at(t, leaf, i);
        tmp_v[i] = t->val_ch[vc_base + i];
    }
    tmp_k[pos] = key;
    tmp_v[pos] = vh;
    for (int64_t i = pos; i < cnt; i++) {
        tmp_k[i + 1] = key_at(t, leaf, i);
        tmp_v[i + 1] = t->val_ch[vc_base + i];
    }

    int64_t left_n = 16;
    int64_t right_n = 16;
    int64_t rleaf = alloc_node(t, 1);
    int64_t r_vc = rleaf * MAX_CH;
    for (int64_t i = 0; i < left_n; i++) {
        t->val_ch[vc_base + i] = tmp_v[i];
    }
    for (int64_t i = 0; i < right_n; i++) {
        t->val_ch[r_vc + i] = tmp_v[left_n + i];
    }
    write_node_keys_raw(t, leaf, tmp_k, left_n);
    write_node_keys_raw(t, rleaf, tmp_k + left_n, right_n);

    int64_t old_next = t->n_next[leaf];
    t->n_next[rleaf] = old_next;
    t->n_prev[rleaf] = leaf;
    t->n_next[leaf] = rleaf;
    if (old_next >= 0) {
        t->n_prev[old_next] = rleaf;
    }
    t->st[ST_LSPLITS] += 1;

    int64_t sep_key = tmp_k[left_n];
    int64_t new_ch = rleaf;
    int64_t d = depth - 1;
    while (d >= 0) {
        int64_t par = p_nodes[d];
        int64_t cslot = p_slots[d];
        int64_t pcnt = t->n_cnt[par];
        int64_t p_vc = par * MAX_CH;
        if (pcnt < MAX_KEYS) {
            int64_t raw_k[MAX_KEYS];
            for (int64_t i = 0; i < cslot; i++) {
                raw_k[i] = key_at(t, par, i);
            }
            raw_k[cslot] = sep_key;
            for (int64_t i = cslot; i < pcnt; i++) {
                raw_k[i + 1] = key_at(t, par, i);
            }
            for (int64_t i = pcnt + 1; i > cslot + 1; i--) {
                t->val_ch[p_vc + i] = t->val_ch[p_vc + i - 1];
            }
            t->val_ch[p_vc + cslot + 1] = new_ch;
            write_node_keys_raw(t, par, raw_k, pcnt + 1);
            return;
        }

        /* Internal split: 32 keys, 33 children -> 15 left + 1 mid + 16 right */
        int64_t ik[ORDER_M];
        int64_t ic[ORDER_M + 1];
        for (int64_t i = 0; i < cslot; i++) {
            ik[i] = key_at(t, par, i);
        }
        ik[cslot] = sep_key;
        for (int64_t i = cslot; i < pcnt; i++) {
            ik[i + 1] = key_at(t, par, i);
        }
        for (int64_t i = 0; i <= cslot; i++) {
            ic[i] = t->val_ch[p_vc + i];
        }
        ic[cslot + 1] = new_ch;
        for (int64_t i = cslot + 1; i <= pcnt; i++) {
            ic[i + 1] = t->val_ch[p_vc + i];
        }

        int64_t rint = alloc_node(t, 0);
        int64_t ri_vc = rint * MAX_CH;
        for (int64_t i = 0; i < 16; i++) {
            t->val_ch[p_vc + i] = ic[i];
        }
        for (int64_t i = 0; i < 17; i++) {
            t->val_ch[ri_vc + i] = ic[16 + i];
        }
        write_node_keys_raw(t, par, ik, 15);
        write_node_keys_raw(t, rint, ik + 16, 16);
        t->st[ST_ISPLITS] += 1;

        sep_key = ik[15];
        new_ch = rint;
        d -= 1;
    }

    int64_t nroot = alloc_node(t, 0);
    int64_t nr_vc = nroot * MAX_CH;
    t->val_ch[nr_vc] = t->st[ST_ROOT];
    t->val_ch[nr_vc + 1] = new_ch;
    int64_t rk[1];
    rk[0] = sep_key;
    write_node_keys_raw(t, nroot, rk, 1);
    t->st[ST_ROOT] = nroot;
    t->st[ST_HEIGHT] += 1;
}

static void bptree_logical_del(BPTree *t, int64_t key, int64_t tx_id) {
    int64_t p_nodes[8];
    int64_t p_slots[8];
    int64_t depth = 0;
    int64_t leaf = find_leaf_path(t, key, p_nodes, p_slots, &depth);
    int64_t pos = node_bsearch(t, leaf, key);
    if (pos < t->n_cnt[leaf] && key_at(t, leaf, pos) == key) {
        int64_t vh = t->val_ch[leaf * MAX_CH + pos];
        if (t->v_xmax[vh] == 0) {
            t->v_xmax[vh] = tx_id;
            t->st[ST_DEL_LOG] += 1;
        }
    }
}

static void set_parent_key(BPTree *t, int64_t par, int64_t idx, int64_t new_k) {
    int64_t cnt = t->n_cnt[par];
    int64_t raw_k[MAX_KEYS];
    for (int64_t i = 0; i < cnt; i++) {
        raw_k[i] = key_at(t, par, i);
    }
    raw_k[idx] = new_k;
    write_node_keys_raw(t, par, raw_k, cnt);
}

static void bptree_phys_delete(BPTree *t, int64_t key) {
    int64_t p_nodes[8];
    int64_t p_slots[8];
    int64_t depth = 0;
    int64_t leaf = find_leaf_path(t, key, p_nodes, p_slots, &depth);
    int64_t pos = node_bsearch(t, leaf, key);
    int64_t cnt = t->n_cnt[leaf];
    if (pos >= cnt || key_at(t, leaf, pos) != key) {
        return;
    }

    int64_t vc_base = leaf * MAX_CH;
    int64_t raw_k[MAX_KEYS];
    for (int64_t i = 0; i < pos; i++) {
        raw_k[i] = key_at(t, leaf, i);
    }
    for (int64_t i = pos + 1; i < cnt; i++) {
        raw_k[i - 1] = key_at(t, leaf, i);
        t->val_ch[vc_base + i - 1] = t->val_ch[vc_base + i];
    }
    write_node_keys_raw(t, leaf, raw_k, cnt - 1);
    t->st[ST_DEL_PHYS] += 1;

    if (depth == 0 || t->n_cnt[leaf] >= MIN_KEYS) {
        return;
    }

    int64_t cur = leaf;
    int64_t d = depth - 1;
    while (d >= 0) {
        int64_t par = p_nodes[d];
        int64_t cslot = p_slots[d];
        int64_t pcnt = t->n_cnt[par];
        int64_t p_vc = par * MAX_CH;
        int64_t lsib = (cslot > 0) ? t->val_ch[p_vc + cslot - 1] : -1;
        int64_t rsib = (cslot < pcnt) ? t->val_ch[p_vc + cslot + 1] : -1;
        int64_t is_leaf = t->n_leaf[cur];

        if (lsib >= 0 && t->n_cnt[lsib] > MIN_KEYS) {
            int64_t lcnt = t->n_cnt[lsib];
            int64_t ccnt = t->n_cnt[cur];
            int64_t l_vc = lsib * MAX_CH;
            int64_t c_vc = cur * MAX_CH;
            int64_t lk[MAX_KEYS];
            int64_t ck[MAX_KEYS];
            for (int64_t i = 0; i < lcnt - 1; i++) {
                lk[i] = key_at(t, lsib, i);
            }
            if (is_leaf) {
                ck[0] = key_at(t, lsib, lcnt - 1);
                for (int64_t i = 0; i < ccnt; i++) {
                    ck[i + 1] = key_at(t, cur, i);
                }
                for (int64_t i = ccnt; i > 0; i--) {
                    t->val_ch[c_vc + i] = t->val_ch[c_vc + i - 1];
                }
                t->val_ch[c_vc] = t->val_ch[l_vc + lcnt - 1];
                write_node_keys_raw(t, lsib, lk, lcnt - 1);
                write_node_keys_raw(t, cur, ck, ccnt + 1);
                set_parent_key(t, par, cslot - 1, ck[0]);
                t->st[ST_LBORROWS] += 1;
            } else {
                int64_t pull_sep = key_at(t, par, cslot - 1);
                int64_t push_sep = key_at(t, lsib, lcnt - 1);
                ck[0] = pull_sep;
                for (int64_t i = 0; i < ccnt; i++) {
                    ck[i + 1] = key_at(t, cur, i);
                }
                for (int64_t i = ccnt + 1; i > 0; i--) {
                    t->val_ch[c_vc + i] = t->val_ch[c_vc + i - 1];
                }
                t->val_ch[c_vc] = t->val_ch[l_vc + lcnt];
                write_node_keys_raw(t, lsib, lk, lcnt - 1);
                write_node_keys_raw(t, cur, ck, ccnt + 1);
                set_parent_key(t, par, cslot - 1, push_sep);
                t->st[ST_IBORROWS] += 1;
            }
            return;
        }

        if (rsib >= 0 && t->n_cnt[rsib] > MIN_KEYS) {
            int64_t rcnt = t->n_cnt[rsib];
            int64_t ccnt = t->n_cnt[cur];
            int64_t r_vc = rsib * MAX_CH;
            int64_t c_vc = cur * MAX_CH;
            int64_t ck[MAX_KEYS];
            int64_t rk[MAX_KEYS];
            for (int64_t i = 0; i < ccnt; i++) {
                ck[i] = key_at(t, cur, i);
            }
            for (int64_t i = 1; i < rcnt; i++) {
                rk[i - 1] = key_at(t, rsib, i);
            }
            if (is_leaf) {
                ck[ccnt] = key_at(t, rsib, 0);
                t->val_ch[c_vc + ccnt] = t->val_ch[r_vc];
                for (int64_t i = 1; i < rcnt; i++) {
                    t->val_ch[r_vc + i - 1] = t->val_ch[r_vc + i];
                }
                write_node_keys_raw(t, cur, ck, ccnt + 1);
                write_node_keys_raw(t, rsib, rk, rcnt - 1);
                set_parent_key(t, par, cslot, rk[0]);
                t->st[ST_LBORROWS] += 1;
            } else {
                int64_t pull_sep = key_at(t, par, cslot);
                int64_t push_sep = key_at(t, rsib, 0);
                ck[ccnt] = pull_sep;
                t->val_ch[c_vc + ccnt + 1] = t->val_ch[r_vc];
                for (int64_t i = 1; i <= rcnt; i++) {
                    t->val_ch[r_vc + i - 1] = t->val_ch[r_vc + i];
                }
                write_node_keys_raw(t, cur, ck, ccnt + 1);
                write_node_keys_raw(t, rsib, rk, rcnt - 1);
                set_parent_key(t, par, cslot, push_sep);
                t->st[ST_IBORROWS] += 1;
            }
            return;
        }

        /* Merge */
        int64_t left = (lsib >= 0) ? lsib : cur;
        int64_t right = (lsib >= 0) ? cur : rsib;
        int64_t sep_idx = (lsib >= 0) ? (cslot - 1) : cslot;
        int64_t lcnt = t->n_cnt[left];
        int64_t rcnt = t->n_cnt[right];
        int64_t l_vc = left * MAX_CH;
        int64_t r_vc = right * MAX_CH;
        int64_t mk[MAX_KEYS];

        for (int64_t i = 0; i < lcnt; i++) {
            mk[i] = key_at(t, left, i);
        }
        if (is_leaf) {
            for (int64_t i = 0; i < rcnt; i++) {
                mk[lcnt + i] = key_at(t, right, i);
                t->val_ch[l_vc + lcnt + i] = t->val_ch[r_vc + i];
            }
            int64_t rnext = t->n_next[right];
            t->n_next[left] = rnext;
            if (rnext >= 0) {
                t->n_prev[rnext] = left;
            }
            write_node_keys_raw(t, left, mk, lcnt + rcnt);
            t->n_cnt[right] = 0;
            t->st[ST_LMERGES] += 1;
        } else {
            mk[lcnt] = key_at(t, par, sep_idx);
            for (int64_t i = 0; i < rcnt; i++) {
                mk[lcnt + 1 + i] = key_at(t, right, i);
            }
            for (int64_t i = 0; i <= rcnt; i++) {
                t->val_ch[l_vc + lcnt + 1 + i] = t->val_ch[r_vc + i];
            }
            write_node_keys_raw(t, left, mk, lcnt + 1 + rcnt);
            t->n_cnt[right] = 0;
            t->st[ST_IMERGES] += 1;
        }

        /* Remove sep_idx and right child from parent */
        int64_t pk[MAX_KEYS];
        for (int64_t i = 0; i < sep_idx; i++) {
            pk[i] = key_at(t, par, i);
        }
        for (int64_t i = sep_idx + 1; i < pcnt; i++) {
            pk[i - 1] = key_at(t, par, i);
        }
        for (int64_t i = sep_idx + 2; i <= pcnt; i++) {
            t->val_ch[p_vc + i - 1] = t->val_ch[p_vc + i];
        }
        write_node_keys_raw(t, par, pk, pcnt - 1);

        if (d == 0) {
            if (t->n_cnt[par] == 0) {
                t->st[ST_ROOT] = t->val_ch[p_vc];
                t->st[ST_HEIGHT] -= 1;
            }
            return;
        }
        if (t->n_cnt[par] >= MIN_KEYS) {
            return;
        }
        cur = par;
        d -= 1;
    }
}

static int64_t bptree_point_lookup(BPTree *t, int64_t key, int64_t snap_ts, int64_t *out_val, int64_t *out_vsteps) {
    int64_t cur = t->st[ST_ROOT];
    while (t->n_leaf[cur] == 0) {
        int64_t pos = node_bsearch(t, cur, key);
        int64_t cnt = t->n_cnt[cur];
        int64_t cslot = (pos < cnt && key_at(t, cur, pos) == key) ? (pos + 1) : pos;
        cur = t->val_ch[cur * MAX_CH + cslot];
    }
    int64_t pos = node_bsearch(t, cur, key);
    if (pos < t->n_cnt[cur] && key_at(t, cur, pos) == key) {
        int64_t vh = t->val_ch[cur * MAX_CH + pos];
        return resolve_mvcc(t, vh, snap_ts, out_val, out_vsteps);
    }
    *out_val = 0;
    *out_vsteps = 0;
    return 0;
}

typedef struct {
    int64_t rows;
    int64_t skipped;
    int64_t vsteps;
    int64_t sum;
    int64_t order_ok;
} RangeRes;

static RangeRes bptree_range_scan(BPTree *t, int64_t lo_key, int64_t hi_key, int64_t snap_ts) {
    int64_t cur = t->st[ST_ROOT];
    while (t->n_leaf[cur] == 0) {
        int64_t pos = node_bsearch(t, cur, lo_key);
        int64_t cnt = t->n_cnt[cur];
        int64_t cslot = (pos < cnt && key_at(t, cur, pos) == lo_key) ? (pos + 1) : pos;
        cur = t->val_ch[cur * MAX_CH + cslot];
    }
    int64_t pos = node_bsearch(t, cur, lo_key);
    RangeRes res;
    res.rows = 0;
    res.skipped = 0;
    res.vsteps = 0;
    res.sum = 0;
    res.order_ok = 1;
    int64_t prev_k = -1;
    int64_t done = 0;

    while (cur >= 0 && !done) {
        int64_t cnt = t->n_cnt[cur];
        int64_t vc_base = cur * MAX_CH;
        for (int64_t i = pos; i < cnt; i++) {
            int64_t k = key_at(t, cur, i);
            if (k > hi_key) {
                done = 1;
                break;
            }
            if (prev_k >= 0 && k <= prev_k) {
                res.order_ok = 0;
            }
            prev_k = k;
            int64_t val = 0;
            int64_t vs = 0;
            int64_t vis = resolve_mvcc(t, t->val_ch[vc_base + i], snap_ts, &val, &vs);
            res.vsteps += vs;
            if (vis) {
                res.rows += 1;
                res.sum += val;
            } else {
                res.skipped += 1;
            }
        }
        cur = t->n_next[cur];
        pos = 0;
    }
    return res;
}

static int64_t verify_tree(const BPTree *t, int64_t *out_leaf_cnt, int64_t *out_key_cnt) {
    int64_t cur = t->st[ST_FIRST_LEAF];
    int64_t prev = -1;
    int64_t prev_k = -1;
    int64_t lcnt = 0;
    int64_t kcnt = 0;
    int64_t ok = 1;
    while (cur >= 0) {
        if (t->n_prev[cur] != prev) {
            ok = 0;
        }
        int64_t cnt = t->n_cnt[cur];
        int64_t pfx = t->n_pfx[cur];
        int64_t mask = t->n_mask[cur];
        int64_t base = cur * MAX_KEYS;
        for (int64_t i = 0; i < cnt; i++) {
            int64_t s = t->sfx[base + i];
            if (s < 0 || s > mask) {
                ok = 0;
            }
            int64_t k = pfx + s;
            if (prev_k >= 0 && k <= prev_k) {
                ok = 0;
            }
            prev_k = k;
            kcnt += 1;
        }
        prev = cur;
        cur = t->n_next[cur];
        lcnt += 1;
    }
    *out_leaf_cnt = lcnt;
    *out_key_cnt = kcnt;
    return ok;
}

static Hash64 run_round(int64_t round_id, int64_t tot[24], Hash64 h) {
    BPTree t;
    t.n_leaf = (int64_t *)calloc((size_t)MAX_NODES, sizeof(int64_t));
    t.n_cnt = (int64_t *)calloc((size_t)MAX_NODES, sizeof(int64_t));
    t.n_next = (int64_t *)calloc((size_t)MAX_NODES, sizeof(int64_t));
    t.n_prev = (int64_t *)calloc((size_t)MAX_NODES, sizeof(int64_t));
    t.n_pfx = (int64_t *)calloc((size_t)MAX_NODES, sizeof(int64_t));
    t.n_mask = (int64_t *)calloc((size_t)MAX_NODES, sizeof(int64_t));
    t.sfx = (int64_t *)calloc((size_t)(MAX_NODES * MAX_KEYS), sizeof(int64_t));
    t.val_ch = (int64_t *)calloc((size_t)(MAX_NODES * MAX_CH), sizeof(int64_t));
    t.v_val = (int64_t *)calloc((size_t)MAX_VERS, sizeof(int64_t));
    t.v_xmin = (int64_t *)calloc((size_t)MAX_VERS, sizeof(int64_t));
    t.v_xmax = (int64_t *)calloc((size_t)MAX_VERS, sizeof(int64_t));
    t.v_next = (int64_t *)calloc((size_t)MAX_VERS, sizeof(int64_t));
    t.tx_cts = (int64_t *)calloc((size_t)MAX_TXNS, sizeof(int64_t));
    t.st = (int64_t *)calloc(20, sizeof(int64_t));

    /* Phase 1: Bottom-up bulk load */
    bptree_bulk_load(&t, N_BULK, round_id);
    int64_t lc1 = 0, kc1 = 0;
    int64_t ok1 = verify_tree(&t, &lc1, &kc1);

    /* Phase 2: Dynamic inserts & MVCC updates (triggers leaf + internal + root splits) */
    int64_t rng = 1357913 + round_id * 99991;
    int64_t cur_tx = 1;
    int64_t cur_ts = 1;
    int64_t snap_mid = 1;
    for (int64_t i = 0; i < N_DYN_INS; i++) {
        if ((i & 7) == 0) {
            cur_tx += 1;
            int64_t abort_tx = ((i & 63) == 56) ? 1 : 0;
            if (abort_tx) {
                t.tx_cts[cur_tx] = -1;
            } else {
                cur_ts += 1;
                t.tx_cts[cur_tx] = cur_ts;
                t.st[ST_COMMITS] += 1;
            }
            if (i == (N_DYN_INS >> 1)) {
                snap_mid = cur_ts;
            }
        }
        rng = lcg_next(rng);
        int64_t key = 0;
        if ((i & 3) == 0) {
            /* Update an existing bulk key */
            int64_t idx = rng % N_BULK;
            key = bulk_key(idx, round_id);
        } else {
            /* Insert brand-new interleaved key to trigger splits */
            int64_t idx = rng % N_BULK;
            int64_t sub = 1 + (i & 13);
            key = bulk_key(idx, round_id) + sub;
        }
        int64_t val = ((rng ^ (i * 131 + round_id * 17)) & INT64_C(1048575)) + 1;
        bptree_upsert(&t, key, val, cur_tx);
    }
    t.st[ST_TX_CNT] = cur_tx;
    t.st[ST_CUR_TS] = cur_ts;
    int64_t lc2 = 0, kc2 = 0;
    int64_t ok2 = verify_tree(&t, &lc2, &kc2);

    /* Phase 3: Clustered physical deletes (borrows + merges + root collapse) & logical deletes */
    int64_t snap_pre_del = cur_ts;
    for (int64_t i = 0; i < N_DYN_DEL; i++) {
        if ((i & 15) == 0) {
            cur_tx += 1;
            cur_ts += 1;
            t.tx_cts[cur_tx] = cur_ts;
            t.st[ST_COMMITS] += 1;
        }
        if ((i & 7) == 0) {
            /* MVCC logical delete on surviving high-partition keys */
            int64_t idx = (N_BULK / 2) + ((i * 13) % (N_BULK / 2));
            bptree_logical_del(&t, bulk_key(idx, round_id), cur_tx);
        } else {
            /* Clustered physical delete to force leaf borrows, leaf merges, internal borrows/merges */
            int64_t blk = i / 128;
            int64_t off = i & 127;
            int64_t idx = (blk * 256 + off) % N_BULK;
            bptree_phys_delete(&t, bulk_key(idx, round_id));
        }
    }
    t.st[ST_TX_CNT] = cur_tx;
    t.st[ST_CUR_TS] = cur_ts;
    int64_t lc3 = 0, kc3 = 0;
    int64_t ok3 = verify_tree(&t, &lc3, &kc3);

    /* Phase 4a: Point lookups across 3 snapshot timestamps */
    int64_t pt_hits = 0;
    int64_t pt_miss = 0;
    int64_t pt_sum = 0;
    int64_t pt_vsteps = 0;
    for (int64_t i = 0; i < N_PT_LOOKUPS; i++) {
        rng = lcg_next(rng);
        int64_t idx = rng % N_BULK;
        int64_t off = ((i & 3) == 3) ? (1 + (i & 13)) : 0;
        int64_t key = bulk_key(idx, round_id) + off;
        int64_t snap = ((i & 3) == 0) ? snap_mid : (((i & 3) == 1) ? snap_pre_del : cur_ts);
        int64_t val = 0;
        int64_t vs = 0;
        if (bptree_point_lookup(&t, key, snap, &val, &vs)) {
            pt_hits += 1;
            pt_sum += val;
        } else {
            pt_miss += 1;
        }
        pt_vsteps += vs;
    }

    /* Phase 4b: Multi-snapshot range scans */
    int64_t rg_rows = 0;
    int64_t rg_skip = 0;
    int64_t rg_vsteps = 0;
    int64_t rg_sum = 0;
    int64_t rg_ok = 1;
    for (int64_t i = 0; i < N_RANGE_SCANS; i++) {
        rng = lcg_next(rng);
        int64_t lo_idx = rng % (N_BULK - 256);
        int64_t span = 32 + (rng & 127);
        int64_t lo_k = bulk_key(lo_idx, round_id);
        int64_t hi_k = bulk_key(lo_idx + span, round_id);
        int64_t snap = ((i & 3) == 0) ? snap_mid : (((i & 3) == 1) ? snap_pre_del : cur_ts);
        RangeRes rr = bptree_range_scan(&t, lo_k, hi_k, snap);
        rg_rows += rr.rows;
        rg_skip += rr.skipped;
        rg_vsteps += rr.vsteps;
        rg_sum += rr.sum;
        if (!rr.order_ok) {
            rg_ok = 0;
        }
        h = fnv64_i64(h, rr.rows * 1000003 + rr.sum);
    }

    int64_t all_ok = (ok1 && ok2 && ok3 && rg_ok && kc1 == N_BULK) ? 1 : 0;
    tot[0] += all_ok;
    tot[1] += t.st[ST_NODE_CNT];
    tot[2] += t.st[ST_VER_CNT];
    tot[3] += t.st[ST_HEIGHT];
    tot[4] += lc3;
    tot[5] += kc3;
    tot[6] += t.st[ST_LSPLITS];
    tot[7] += t.st[ST_ISPLITS];
    tot[8] += t.st[ST_LBORROWS];
    tot[9] += t.st[ST_LMERGES];
    tot[10] += t.st[ST_IBORROWS];
    tot[11] += t.st[ST_IMERGES];
    tot[12] += t.st[ST_PFX_FAST];
    tot[13] += t.st[ST_BS_STEPS];
    tot[14] += t.st[ST_INS_NEW];
    tot[15] += t.st[ST_UPD_VER];
    tot[16] += t.st[ST_DEL_PHYS];
    tot[17] += t.st[ST_DEL_LOG];
    tot[18] += t.st[ST_COMMITS];
    tot[19] += pt_hits;
    tot[20] += pt_miss;
    tot[21] += rg_rows;
    tot[22] += rg_skip;
    tot[23] += pt_sum + rg_sum + pt_vsteps + rg_vsteps;

    h = fnv64_i64(h, pt_sum);
    h = fnv64_i64(h, rg_sum);
    h = fnv64_i64(h, pt_vsteps + rg_vsteps);
    h = fnv64_i64(h, kc2 * 65537 + kc3);
    for (int i = 1; i < 20; i++) {
        h = fnv64_i64(h, t.st[i]);
    }

    free(t.n_leaf);
    free(t.n_cnt);
    free(t.n_next);
    free(t.n_prev);
    free(t.n_pfx);
    free(t.n_mask);
    free(t.sfx);
    free(t.val_ch);
    free(t.v_val);
    free(t.v_xmin);
    free(t.v_xmax);
    free(t.v_next);
    free(t.tx_cts);
    free(t.st);
    return h;
}

int main(int argc, char **argv) {
    int64_t scale = (argc > 1) ? parse_scale(argv[1]) : 1;
    int64_t rounds = scale * BASE_ROUNDS;
    int64_t tot[24];
    for (int i = 0; i < 24; i++) {
        tot[i] = 0;
    }
    Hash64 h = fnv64_init();
    for (int64_t r = 0; r < rounds; r++) {
        h = run_round(r, tot, h);
    }
    int64_t ok = (tot[0] == rounds) ? 1 : 0;
    char hex[17];
    fnv64_hex(h, hex);
    printf("db_bptree_bulk_range_mvcc scale=%lld rounds=%lld order=%d bulk=%lld dyn_ins=%lld dyn_del=%lld\n",
           (long long)scale, (long long)rounds, ORDER_M,
           (long long)(rounds * N_BULK), (long long)(rounds * N_DYN_INS), (long long)(rounds * N_DYN_DEL));
    printf("tree nodes=%lld vers=%lld height_sum=%lld final_leaves=%lld final_keys=%lld\n",
           (long long)tot[1], (long long)tot[2], (long long)tot[3], (long long)tot[4], (long long)tot[5]);
    printf("rebal lsplits=%lld isplits=%lld lborrows=%lld lmerges=%lld iborrows=%lld imerges=%lld\n",
           (long long)tot[6], (long long)tot[7], (long long)tot[8],
           (long long)tot[9], (long long)tot[10], (long long)tot[11]);
    printf("pfx fast_exits=%lld bsearch_steps=%lld ins_new=%lld upd_ver=%lld del_phys=%lld del_log=%lld commits=%lld\n",
           (long long)tot[12], (long long)tot[13], (long long)tot[14], (long long)tot[15],
           (long long)tot[16], (long long)tot[17], (long long)tot[18]);
    printf("queries pt_hits=%lld pt_miss=%lld rg_rows=%lld rg_skip=%lld ok=%lld\n",
           (long long)tot[19], (long long)tot[20], (long long)tot[21], (long long)tot[22], (long long)ok);
    printf("verify total_sum=%lld fnv64=%s\n", (long long)tot[23], hex);
    return 0;
}
