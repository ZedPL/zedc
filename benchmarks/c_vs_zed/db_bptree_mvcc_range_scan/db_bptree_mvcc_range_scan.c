/* Deterministic B+Tree Insert/Split/Rebalance + MVCC Snapshot-Isolated Range Scan
 * + Key Prefix Compression Benchmark (C99 Reference).
 * Pure deterministic computation, bit-exact 64-bit FNV-1a parity with Pure-Zed counterpart.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAX_KEYS 16
#define MIN_KEYS 8
#define KEY_STRIDE 18
#define VAL_STRIDE 18
#define META_STRIDE 8
#define VER_STRIDE 6

#define MAX_NODES 2048
#define MAX_VERS 65536
#define MAX_TXNS 4096
#define ST_LEN 24

#define TX_ACTIVE 0
#define TX_COMMITTED 1
#define TX_ABORTED 2

typedef struct {
    int64_t hi;
    int64_t lo;
} Hash64;

typedef struct {
    int64_t meta[MAX_NODES * META_STRIDE];
    int64_t keys[MAX_NODES * KEY_STRIDE];
    int64_t vals[MAX_NODES * VAL_STRIDE];
    int64_t ver[MAX_VERS * VER_STRIDE];
    int64_t tx_state[MAX_TXNS];
    int64_t tx_cts[MAX_TXNS];
    int64_t st[ST_LEN];
    int64_t del_buf[1024];
} Tree;

static inline int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) & 2147483647LL;
}

static inline Hash64 fnv64_init(void) {
    Hash64 h;
    h.hi = 3421674724LL;
    h.lo = 2216829733LL;
    return h;
}

static inline Hash64 fnv64_step(Hash64 h, int64_t v) {
    int64_t hi = h.hi;
    int64_t lo = h.lo;
    for (int k = 0; k < 8; k++) {
        int64_t b = (int64_t)(((uint64_t)v >> (k * 8)) & 255ULL);
        int64_t x = lo ^ b;
        int64_t p = x * 435LL;
        int64_t nhi = (hi * 435LL + (x & 16777215LL) * 256LL + (p >> 32)) & 4294967295LL;
        hi = nhi;
        lo = p & 4294967295LL;
    }
    Hash64 out;
    out.hi = hi;
    out.lo = lo;
    return out;
}

static inline int64_t make_key(int64_t tenant, int64_t table, int64_t shard, int64_t row) {
    return (tenant << 40) + (table << 32) + (shard << 24) + row;
}

static inline int64_t compute_lcp_bytes(int64_t kmin, int64_t kmax) {
    int64_t diff = kmin ^ kmax;
    int64_t plen = 0;
    for (int b = 5; b >= 0; b--) {
        if (((diff >> (b * 8)) & 255LL) == 0) {
            plen++;
        } else {
            break;
        }
    }
    return plen;
}

static inline int64_t prefix_of_key(int64_t k, int64_t plen) {
    if (plen <= 0) return 0;
    if (plen >= 6) return k;
    int64_t shift = (6 - plen) * 8;
    return (k >> shift) << shift;
}

static inline int64_t leaf_key_at(const Tree *t, int64_t leaf, int64_t slot) {
    return t->meta[leaf * META_STRIDE + 5] + t->keys[leaf * KEY_STRIDE + slot];
}

static void leaf_recompress(Tree *t, int64_t leaf) {
    int64_t mbase = leaf * META_STRIDE;
    int64_t kbase = leaf * KEY_STRIDE;
    int64_t n = t->meta[mbase + 1];
    if (n <= 0) {
        t->meta[mbase + 5] = 0;
        t->meta[mbase + 6] = 0;
        return;
    }
    int64_t old_p = t->meta[mbase + 5];
    int64_t kmin = old_p + t->keys[kbase];
    int64_t kmax = old_p + t->keys[kbase + n - 1];
    int64_t new_len = compute_lcp_bytes(kmin, kmax);
    int64_t new_p = prefix_of_key(kmin, new_len);
    if (new_p != old_p || new_len != t->meta[mbase + 6]) {
        for (int64_t i = 0; i < n; i++) {
            t->keys[kbase + i] = (old_p + t->keys[kbase + i]) - new_p;
        }
        t->meta[mbase + 5] = new_p;
        t->meta[mbase + 6] = new_len;
    }
    t->st[22] += new_len * n;
}

static void leaf_decompress(Tree *t, int64_t leaf) {
    int64_t mbase = leaf * META_STRIDE;
    int64_t kbase = leaf * KEY_STRIDE;
    int64_t old_p = t->meta[mbase + 5];
    if (old_p != 0) {
        int64_t n = t->meta[mbase + 1];
        for (int64_t i = 0; i < n; i++) {
            t->keys[kbase + i] += old_p;
        }
        t->meta[mbase + 5] = 0;
        t->meta[mbase + 6] = 0;
    }
}

static int64_t alloc_node(Tree *t, int64_t is_leaf) {
    int64_t id = t->st[1];
    if (id >= MAX_NODES) return -1;
    t->st[1] = id + 1;
    t->st[4] += 1;
    int64_t mb = id * META_STRIDE;
    t->meta[mb + 0] = is_leaf;
    t->meta[mb + 1] = 0;
    t->meta[mb + 2] = -1;
    t->meta[mb + 3] = -1;
    t->meta[mb + 4] = -1;
    t->meta[mb + 5] = 0;
    t->meta[mb + 6] = 0;
    t->meta[mb + 7] = 1;
    return id;
}

static int64_t alloc_ver(Tree *t, int64_t val, int64_t xmin, int64_t prev, int64_t flags) {
    int64_t vid = t->st[2] + 1;
    if (vid >= MAX_VERS) return 0;
    t->st[2] = vid;
    int64_t vb = vid * VER_STRIDE;
    t->ver[vb + 0] = val;
    t->ver[vb + 1] = xmin;
    t->ver[vb + 2] = 0;
    t->ver[vb + 3] = prev;
    t->ver[vb + 4] = flags;
    t->ver[vb + 5] = 0;
    return vid;
}

static int64_t find_leaf(const Tree *t, int64_t key) {
    int64_t cur = t->st[0];
    while (cur >= 0 && t->meta[cur * META_STRIDE + 0] == 0) {
        int64_t n = t->meta[cur * META_STRIDE + 1];
        int64_t kb = cur * KEY_STRIDE;
        int64_t lo = 0;
        int64_t hi = n;
        while (lo < hi) {
            int64_t mid = (lo + hi) >> 1;
            if (key < t->keys[kb + mid]) {
                hi = mid;
            } else {
                lo = mid + 1;
            }
        }
        cur = t->vals[cur * VAL_STRIDE + lo];
    }
    return cur;
}

static int64_t leaf_lower_bound(const Tree *t, int64_t leaf, int64_t key) {
    int64_t mb = leaf * META_STRIDE;
    int64_t n = t->meta[mb + 1];
    int64_t pval = t->meta[mb + 5];
    int64_t plen = t->meta[mb + 6];
    if (plen > 0) {
        int64_t tp = prefix_of_key(key, plen);
        if (tp < pval) return 0;
        if (tp > pval) return n;
    }
    int64_t target_suf = key - pval;
    int64_t kb = leaf * KEY_STRIDE;
    int64_t lo = 0;
    int64_t hi = n;
    while (lo < hi) {
        int64_t mid = (lo + hi) >> 1;
        if (t->keys[kb + mid] < target_suf) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    return lo;
}

static int64_t find_child_idx(const Tree *t, int64_t parent, int64_t child) {
    int64_t n = t->meta[parent * META_STRIDE + 1];
    int64_t vb = parent * VAL_STRIDE;
    for (int64_t i = 0; i <= n; i++) {
        if (t->vals[vb + i] == child) return i;
    }
    return -1;
}

static void insert_into_parent(Tree *t, int64_t left, int64_t sep_key, int64_t right) {
    while (1) {
        int64_t par = t->meta[left * META_STRIDE + 2];
        if (par < 0) {
            int64_t nr = alloc_node(t, 0);
            if (nr < 0) return;
            t->meta[nr * META_STRIDE + 1] = 1;
            t->keys[nr * KEY_STRIDE + 0] = sep_key;
            t->vals[nr * VAL_STRIDE + 0] = left;
            t->vals[nr * VAL_STRIDE + 1] = right;
            t->meta[left * META_STRIDE + 2] = nr;
            t->meta[right * META_STRIDE + 2] = nr;
            t->st[0] = nr;
            return;
        }
        int64_t idx = find_child_idx(t, par, left);
        if (idx < 0) return;
        int64_t pn = t->meta[par * META_STRIDE + 1];
        int64_t pkb = par * KEY_STRIDE;
        int64_t pvb = par * VAL_STRIDE;
        for (int64_t i = pn; i > idx; i--) {
            t->keys[pkb + i] = t->keys[pkb + i - 1];
        }
        for (int64_t i = pn + 1; i > idx + 1; i--) {
            t->vals[pvb + i] = t->vals[pvb + i - 1];
        }
        t->keys[pkb + idx] = sep_key;
        t->vals[pvb + idx + 1] = right;
        t->meta[right * META_STRIDE + 2] = par;
        pn += 1;
        t->meta[par * META_STRIDE + 1] = pn;
        if (pn <= MAX_KEYS) {
            return;
        }
        /* Split internal node */
        int64_t mid = pn >> 1;
        int64_t push_key = t->keys[pkb + mid];
        int64_t rnode = alloc_node(t, 0);
        if (rnode < 0) return;
        int64_t rkb = rnode * KEY_STRIDE;
        int64_t rvb = rnode * VAL_STRIDE;
        int64_t rn = pn - mid - 1;
        for (int64_t i = 0; i < rn; i++) {
            t->keys[rkb + i] = t->keys[pkb + mid + 1 + i];
        }
        for (int64_t i = 0; i <= rn; i++) {
            int64_t ch = t->vals[pvb + mid + 1 + i];
            t->vals[rvb + i] = ch;
            t->meta[ch * META_STRIDE + 2] = rnode;
        }
        t->meta[par * META_STRIDE + 1] = mid;
        t->meta[rnode * META_STRIDE + 1] = rn;
        t->st[6] += 1;
        left = par;
        sep_key = push_key;
        right = rnode;
    }
}

static void split_leaf(Tree *t, int64_t leaf) {
    leaf_decompress(t, leaf);
    int64_t n = t->meta[leaf * META_STRIDE + 1];
    int64_t mid = n >> 1;
    int64_t rn = n - mid;
    int64_t rleaf = alloc_node(t, 1);
    if (rleaf < 0) return;
    int64_t lkb = leaf * KEY_STRIDE;
    int64_t lvb = leaf * VAL_STRIDE;
    int64_t rkb = rleaf * KEY_STRIDE;
    int64_t rvb = rleaf * VAL_STRIDE;
    for (int64_t i = 0; i < rn; i++) {
        t->keys[rkb + i] = t->keys[lkb + mid + i];
        t->vals[rvb + i] = t->vals[lvb + mid + i];
    }
    int64_t sep_key = t->keys[rkb + 0];
    int64_t old_next = t->meta[leaf * META_STRIDE + 3];
    t->meta[leaf * META_STRIDE + 1] = mid;
    t->meta[rleaf * META_STRIDE + 1] = rn;
    t->meta[rleaf * META_STRIDE + 3] = old_next;
    t->meta[rleaf * META_STRIDE + 4] = leaf;
    t->meta[leaf * META_STRIDE + 3] = rleaf;
    if (old_next >= 0) {
        t->meta[old_next * META_STRIDE + 4] = rleaf;
    }
    leaf_recompress(t, leaf);
    leaf_recompress(t, rleaf);
    t->st[5] += 1;
    insert_into_parent(t, leaf, sep_key, rleaf);
}

static void rebalance_internal(Tree *t, int64_t node) {
    while (1) {
        if (node == t->st[0]) {
            if (t->meta[node * META_STRIDE + 1] == 0) {
                int64_t child = t->vals[node * VAL_STRIDE + 0];
                t->meta[child * META_STRIDE + 2] = -1;
                t->meta[node * META_STRIDE + 7] = 0;
                t->st[0] = child;
                t->st[4] -= 1;
                t->st[10] += 1;
            }
            return;
        }
        int64_t n = t->meta[node * META_STRIDE + 1];
        if (n >= MIN_KEYS) return;
        int64_t par = t->meta[node * META_STRIDE + 2];
        int64_t idx = find_child_idx(t, par, node);
        if (idx < 0) return;
        int64_t pn = t->meta[par * META_STRIDE + 1];
        int64_t pkb = par * KEY_STRIDE;
        int64_t pvb = par * VAL_STRIDE;
        int64_t nkb = node * KEY_STRIDE;
        int64_t nvb = node * VAL_STRIDE;

        /* Borrow from left internal sibling */
        if (idx > 0) {
            int64_t lsib = t->vals[pvb + idx - 1];
            int64_t ln = t->meta[lsib * META_STRIDE + 1];
            if (ln > MIN_KEYS) {
                int64_t lkb = lsib * KEY_STRIDE;
                int64_t lvb = lsib * VAL_STRIDE;
                for (int64_t i = n; i > 0; i--) {
                    t->keys[nkb + i] = t->keys[nkb + i - 1];
                }
                for (int64_t i = n + 1; i > 0; i--) {
                    t->vals[nvb + i] = t->vals[nvb + i - 1];
                }
                t->keys[nkb + 0] = t->keys[pkb + idx - 1];
                int64_t moved_ch = t->vals[lvb + ln];
                t->vals[nvb + 0] = moved_ch;
                t->meta[moved_ch * META_STRIDE + 2] = node;
                t->keys[pkb + idx - 1] = t->keys[lkb + ln - 1];
                t->meta[node * META_STRIDE + 1] = n + 1;
                t->meta[lsib * META_STRIDE + 1] = ln - 1;
                t->st[9] += 1;
                return;
            }
        }
        /* Borrow from right internal sibling */
        if (idx < pn) {
            int64_t rsib = t->vals[pvb + idx + 1];
            int64_t rn = t->meta[rsib * META_STRIDE + 1];
            if (rn > MIN_KEYS) {
                int64_t rkb = rsib * KEY_STRIDE;
                int64_t rvb = rsib * VAL_STRIDE;
                t->keys[nkb + n] = t->keys[pkb + idx];
                int64_t moved_ch = t->vals[rvb + 0];
                t->vals[nvb + n + 1] = moved_ch;
                t->meta[moved_ch * META_STRIDE + 2] = node;
                t->keys[pkb + idx] = t->keys[rkb + 0];
                for (int64_t i = 0; i < rn - 1; i++) {
                    t->keys[rkb + i] = t->keys[rkb + i + 1];
                }
                for (int64_t i = 0; i < rn; i++) {
                    t->vals[rvb + i] = t->vals[rvb + i + 1];
                }
                t->meta[node * META_STRIDE + 1] = n + 1;
                t->meta[rsib * META_STRIDE + 1] = rn - 1;
                t->st[9] += 1;
                return;
            }
        }
        /* Merge internal nodes */
        int64_t dst, src, sep_idx;
        if (idx > 0) {
            dst = t->vals[pvb + idx - 1];
            src = node;
            sep_idx = idx - 1;
        } else {
            dst = node;
            src = t->vals[pvb + idx + 1];
            sep_idx = idx;
        }
        int64_t dn = t->meta[dst * META_STRIDE + 1];
        int64_t sn = t->meta[src * META_STRIDE + 1];
        int64_t dkb = dst * KEY_STRIDE;
        int64_t dvb = dst * VAL_STRIDE;
        int64_t skb = src * KEY_STRIDE;
        int64_t svb = src * VAL_STRIDE;
        t->keys[dkb + dn] = t->keys[pkb + sep_idx];
        for (int64_t i = 0; i < sn; i++) {
            t->keys[dkb + dn + 1 + i] = t->keys[skb + i];
        }
        for (int64_t i = 0; i <= sn; i++) {
            int64_t ch = t->vals[svb + i];
            t->vals[dvb + dn + 1 + i] = ch;
            t->meta[ch * META_STRIDE + 2] = dst;
        }
        t->meta[dst * META_STRIDE + 1] = dn + 1 + sn;
        t->meta[src * META_STRIDE + 7] = 0;
        t->st[4] -= 1;
        t->st[9] += 1;
        for (int64_t i = sep_idx; i < pn - 1; i++) {
            t->keys[pkb + i] = t->keys[pkb + i + 1];
        }
        for (int64_t i = sep_idx + 1; i < pn; i++) {
            t->vals[pvb + i] = t->vals[pvb + i + 1];
        }
        t->meta[par * META_STRIDE + 1] = pn - 1;
        node = par;
    }
}

static void rebalance_leaf(Tree *t, int64_t leaf) {
    if (leaf == t->st[0]) return;
    int64_t n = t->meta[leaf * META_STRIDE + 1];
    if (n >= MIN_KEYS) return;
    int64_t par = t->meta[leaf * META_STRIDE + 2];
    if (par < 0) return;
    int64_t idx = find_child_idx(t, par, leaf);
    if (idx < 0) return;
    int64_t pn = t->meta[par * META_STRIDE + 1];
    int64_t pkb = par * KEY_STRIDE;
    int64_t pvb = par * VAL_STRIDE;

    /* Borrow from left leaf sibling */
    if (idx > 0) {
        int64_t lsib = t->vals[pvb + idx - 1];
        int64_t ln = t->meta[lsib * META_STRIDE + 1];
        if (ln > MIN_KEYS) {
            leaf_decompress(t, lsib);
            leaf_decompress(t, leaf);
            int64_t lkb = lsib * KEY_STRIDE;
            int64_t lvb = lsib * VAL_STRIDE;
            int64_t kb = leaf * KEY_STRIDE;
            int64_t vb = leaf * VAL_STRIDE;
            for (int64_t i = n; i > 0; i--) {
                t->keys[kb + i] = t->keys[kb + i - 1];
                t->vals[vb + i] = t->vals[vb + i - 1];
            }
            t->keys[kb + 0] = t->keys[lkb + ln - 1];
            t->vals[vb + 0] = t->vals[lvb + ln - 1];
            t->meta[leaf * META_STRIDE + 1] = n + 1;
            t->meta[lsib * META_STRIDE + 1] = ln - 1;
            t->keys[pkb + idx - 1] = t->keys[kb + 0];
            leaf_recompress(t, lsib);
            leaf_recompress(t, leaf);
            t->st[7] += 1;
            return;
        }
    }
    /* Borrow from right leaf sibling */
    if (idx < pn) {
        int64_t rsib = t->vals[pvb + idx + 1];
        int64_t rn = t->meta[rsib * META_STRIDE + 1];
        if (rn > MIN_KEYS) {
            leaf_decompress(t, leaf);
            leaf_decompress(t, rsib);
            int64_t kb = leaf * KEY_STRIDE;
            int64_t vb = leaf * VAL_STRIDE;
            int64_t rkb = rsib * KEY_STRIDE;
            int64_t rvb = rsib * VAL_STRIDE;
            t->keys[kb + n] = t->keys[rkb + 0];
            t->vals[vb + n] = t->vals[rvb + 0];
            for (int64_t i = 0; i < rn - 1; i++) {
                t->keys[rkb + i] = t->keys[rkb + i + 1];
                t->vals[rvb + i] = t->vals[rvb + i + 1];
            }
            t->meta[leaf * META_STRIDE + 1] = n + 1;
            t->meta[rsib * META_STRIDE + 1] = rn - 1;
            t->keys[pkb + idx] = t->keys[rkb + 0];
            leaf_recompress(t, leaf);
            leaf_recompress(t, rsib);
            t->st[7] += 1;
            return;
        }
    }
    /* Merge leaves */
    int64_t dst, src, sep_idx;
    if (idx > 0) {
        dst = t->vals[pvb + idx - 1];
        src = leaf;
        sep_idx = idx - 1;
    } else {
        dst = leaf;
        src = t->vals[pvb + idx + 1];
        sep_idx = idx;
    }
    leaf_decompress(t, dst);
    leaf_decompress(t, src);
    int64_t dn = t->meta[dst * META_STRIDE + 1];
    int64_t sn = t->meta[src * META_STRIDE + 1];
    int64_t dkb = dst * KEY_STRIDE;
    int64_t dvb = dst * VAL_STRIDE;
    int64_t skb = src * KEY_STRIDE;
    int64_t svb = src * VAL_STRIDE;
    for (int64_t i = 0; i < sn; i++) {
        t->keys[dkb + dn + i] = t->keys[skb + i];
        t->vals[dvb + dn + i] = t->vals[svb + i];
    }
    t->meta[dst * META_STRIDE + 1] = dn + sn;
    int64_t src_next = t->meta[src * META_STRIDE + 3];
    t->meta[dst * META_STRIDE + 3] = src_next;
    if (src_next >= 0) {
        t->meta[src_next * META_STRIDE + 4] = dst;
    }
    t->meta[src * META_STRIDE + 7] = 0;
    t->st[4] -= 1;
    t->st[8] += 1;
    leaf_recompress(t, dst);

    for (int64_t i = sep_idx; i < pn - 1; i++) {
        t->keys[pkb + i] = t->keys[pkb + i + 1];
    }
    for (int64_t i = sep_idx + 1; i < pn; i++) {
        t->vals[pvb + i] = t->vals[pvb + i + 1];
    }
    t->meta[par * META_STRIDE + 1] = pn - 1;
    rebalance_internal(t, par);
}

static void btree_delete_key(Tree *t, int64_t key) {
    int64_t leaf = find_leaf(t, key);
    if (leaf < 0) return;
    int64_t pos = leaf_lower_bound(t, leaf, key);
    int64_t n = t->meta[leaf * META_STRIDE + 1];
    if (pos >= n || leaf_key_at(t, leaf, pos) != key) return;
    leaf_decompress(t, leaf);
    int64_t kb = leaf * KEY_STRIDE;
    int64_t vb = leaf * VAL_STRIDE;
    for (int64_t i = pos; i < n - 1; i++) {
        t->keys[kb + i] = t->keys[kb + i + 1];
        t->vals[vb + i] = t->vals[vb + i + 1];
    }
    t->meta[leaf * META_STRIDE + 1] = n - 1;
    leaf_recompress(t, leaf);
    t->st[17] += 1;
    rebalance_leaf(t, leaf);
}

/* Returns 1 on MVCC write-write conflict, 0 on success */
static int64_t btree_upsert(Tree *t, int64_t key, int64_t val, int64_t tx, int64_t snap_ts, int64_t is_del) {
    int64_t leaf = find_leaf(t, key);
    int64_t pos = leaf_lower_bound(t, leaf, key);
    int64_t n = t->meta[leaf * META_STRIDE + 1];
    int64_t vb = leaf * VAL_STRIDE;
    if (pos < n && leaf_key_at(t, leaf, pos) == key) {
        int64_t head = t->vals[vb + pos];
        if (head > 0) {
            int64_t hxmin = t->ver[head * VER_STRIDE + 1];
            if (hxmin != tx && t->tx_state[hxmin] == TX_COMMITTED && t->tx_cts[hxmin] > snap_ts) {
                return 1;
            }
        }
        int64_t nv = alloc_ver(t, val, tx, head, is_del);
        if (nv <= 0) return 0;
        if (head > 0) {
            t->ver[head * VER_STRIDE + 2] = tx;
        }
        t->vals[vb + pos] = nv;
        if (is_del != 0) {
            t->st[13] += 1;
        } else {
            t->st[12] += 1;
        }
        return 0;
    }
    if (is_del != 0) {
        return 0;
    }
    int64_t nv = alloc_ver(t, val, tx, 0, 0);
    if (nv <= 0) return 0;
    leaf_decompress(t, leaf);
    int64_t kb = leaf * KEY_STRIDE;
    for (int64_t i = n; i > pos; i--) {
        t->keys[kb + i] = t->keys[kb + i - 1];
        t->vals[vb + i] = t->vals[vb + i - 1];
    }
    t->keys[kb + pos] = key;
    t->vals[vb + pos] = nv;
    n += 1;
    t->meta[leaf * META_STRIDE + 1] = n;
    t->st[11] += 1;
    if (n > MAX_KEYS) {
        split_leaf(t, leaf);
    } else {
        leaf_recompress(t, leaf);
    }
    return 0;
}

static inline int64_t ver_is_visible(const Tree *t, int64_t vid, int64_t snap_ts, int64_t self_tx) {
    int64_t vb = vid * VER_STRIDE;
    int64_t xmin = t->ver[vb + 1];
    int64_t created = (xmin == self_tx) || (t->tx_state[xmin] == TX_COMMITTED && t->tx_cts[xmin] <= snap_ts);
    if (!created) return 0;
    int64_t xmax = t->ver[vb + 2];
    if (xmax == 0) return 1;
    if (xmax == self_tx) return 0;
    if (t->tx_state[xmax] == TX_COMMITTED && t->tx_cts[xmax] <= snap_ts) return 0;
    return 1;
}

static int64_t point_lookup(Tree *t, int64_t key, int64_t snap_ts, int64_t self_tx, int64_t *out_val) {
    int64_t leaf = find_leaf(t, key);
    int64_t pos = leaf_lower_bound(t, leaf, key);
    int64_t n = t->meta[leaf * META_STRIDE + 1];
    if (pos < n && leaf_key_at(t, leaf, pos) == key) {
        int64_t vid = t->vals[leaf * VAL_STRIDE + pos];
        while (vid > 0) {
            t->st[21] += 1;
            if (ver_is_visible(t, vid, snap_ts, self_tx)) {
                int64_t vb = vid * VER_STRIDE;
                if (t->ver[vb + 4] == 0) {
                    *out_val = t->ver[vb + 0];
                    t->st[18] += 1;
                    return 1;
                }
                t->st[19] += 1;
                return 0;
            }
            vid = t->ver[vid * VER_STRIDE + 3];
        }
    }
    t->st[19] += 1;
    return 0;
}

static Hash64 range_scan(Tree *t, int64_t lo_key, int64_t hi_key, int64_t snap_ts, int64_t self_tx, Hash64 h) {
    int64_t leaf = find_leaf(t, lo_key);
    int64_t cnt = 0;
    int64_t sum = 0;
    int64_t mn = 1000000000LL;
    int64_t mx = -1000000000LL;
    int64_t xmix = 0;
    int64_t start_slot = (leaf >= 0) ? leaf_lower_bound(t, leaf, lo_key) : 0;
    int64_t done = 0;

    while (leaf >= 0 && done == 0) {
        int64_t mb = leaf * META_STRIDE;
        int64_t n = t->meta[mb + 1];
        int64_t pval = t->meta[mb + 5];
        int64_t plen = t->meta[mb + 6];
        t->st[22] += plen;
        int64_t kb = leaf * KEY_STRIDE;
        int64_t vb = leaf * VAL_STRIDE;
        for (int64_t i = start_slot; i < n; i++) {
            int64_t fk = pval + t->keys[kb + i];
            if (fk > hi_key) {
                done = 1;
                break;
            }
            if (fk >= lo_key) {
                int64_t vid = t->vals[vb + i];
                while (vid > 0) {
                    t->st[21] += 1;
                    if (ver_is_visible(t, vid, snap_ts, self_tx)) {
                        int64_t verb = vid * VER_STRIDE;
                        if (t->ver[verb + 4] == 0) {
                            int64_t v = t->ver[verb + 0];
                            cnt += 1;
                            sum += v;
                            if (v < mn) mn = v;
                            if (v > mx) mx = v;
                            xmix ^= (fk ^ v);
                        }
                        break;
                    }
                    vid = t->ver[vid * VER_STRIDE + 3];
                }
            }
        }
        leaf = t->meta[mb + 3];
        start_slot = 0;
    }

    t->st[20] += cnt;
    t->st[23] += sum;
    h = fnv64_step(h, cnt);
    h = fnv64_step(h, sum);
    h = fnv64_step(h, (cnt > 0) ? mn : 0);
    h = fnv64_step(h, (cnt > 0) ? mx : 0);
    h = fnv64_step(h, xmix);
    return h;
}

static void vacuum_pass(Tree *t, int64_t low_water_ts, int64_t max_deletes) {
    int64_t leaf = find_leaf(t, 0);
    int64_t dcnt = 0;
    while (leaf >= 0) {
        int64_t mb = leaf * META_STRIDE;
        int64_t n = t->meta[mb + 1];
        int64_t pval = t->meta[mb + 5];
        int64_t kb = leaf * KEY_STRIDE;
        int64_t vb = leaf * VAL_STRIDE;
        for (int64_t i = 0; i < n; i++) {
            int64_t head = t->vals[vb + i];
            /* Unlink aborted head versions */
            while (head > 0) {
                int64_t hxmin = t->ver[head * VER_STRIDE + 1];
                if (t->tx_state[hxmin] == TX_ABORTED) {
                    head = t->ver[head * VER_STRIDE + 3];
                    t->vals[vb + i] = head;
                    t->st[16] += 1;
                } else {
                    break;
                }
            }
            if (head <= 0) continue;
            int64_t hxmin = t->ver[head * VER_STRIDE + 1];
            int64_t h_comm = (t->tx_state[hxmin] == TX_COMMITTED && t->tx_cts[hxmin] <= low_water_ts);
            if (h_comm && t->ver[head * VER_STRIDE + 4] == 1 && dcnt < max_deletes) {
                t->del_buf[dcnt] = pval + t->keys[kb + i];
                dcnt += 1;
            }
            /* Prune versions strictly older than the first version committed <= low_water_ts */
            int64_t cur = head;
            int64_t found_base = 0;
            while (cur > 0) {
                int64_t cxmin = t->ver[cur * VER_STRIDE + 1];
                if (found_base == 0) {
                    if (t->tx_state[cxmin] == TX_COMMITTED && t->tx_cts[cxmin] <= low_water_ts) {
                        found_base = 1;
                        int64_t nxt = t->ver[cur * VER_STRIDE + 3];
                        if (nxt > 0) {
                            t->ver[cur * VER_STRIDE + 3] = 0;
                            while (nxt > 0) {
                                t->st[16] += 1;
                                nxt = t->ver[nxt * VER_STRIDE + 3];
                            }
                        }
                        break;
                    }
                }
                cur = t->ver[cur * VER_STRIDE + 3];
            }
        }
        leaf = t->meta[mb + 3];
    }
    for (int64_t i = 0; i < dcnt; i++) {
        btree_delete_key(t, t->del_buf[i]);
    }
}

static Hash64 run_round(Tree *t, int64_t seed0, Hash64 h) {
    memset(t, 0, sizeof(Tree));
    int64_t root = alloc_node(t, 1);
    t->st[0] = root;
    int64_t r = seed0;

    /* Phase 1: Bulk load 3200 structured keys across 32 committed transactions */
    for (int64_t tx = 1; tx <= 32; tx++) {
        int64_t snap = t->st[3];
        for (int64_t j = 0; j < 100; j++) {
            r = lcg_next(r);
            int64_t ten = (r >> 8) & 3;
            int64_t tbl = (r >> 10) & 7;
            int64_t shd = (r >> 13) & 3;
            int64_t row = (r >> 15) & 63;
            r = lcg_next(r);
            int64_t val = 100 + ((r >> 8) % 9000);
            int64_t key = make_key(ten, tbl, shd, row);
            btree_upsert(t, key, val, tx, snap, 0);
        }
        int64_t nts = t->st[3] + 1;
        t->st[3] = nts;
        t->tx_state[tx] = TX_COMMITTED;
        t->tx_cts[tx] = nts;
        t->st[14] += 1;
    }
    int64_t snap_load = t->st[3];

    /* Phase 2: 2400 mixed OLTP transactions with snapshot isolation, conflicts, and periodic vacuum */
    int64_t snap_mid = snap_load;
    for (int64_t w = 0; w < 2400; w++) {
        int64_t tx = 33 + w;
        int64_t cur_ts = t->st[3];
        /* 1 in 4 txns uses a slightly older snapshot to exercise MVCC conflict detection */
        int64_t snap = ((w & 3) == 0 && cur_ts > 16) ? (cur_ts - 16) : cur_ts;
        int64_t aborted = 0;

        for (int64_t op = 0; op < 3; op++) {
            r = lcg_next(r);
            int64_t kind = (r >> 8) % 100;
            int64_t ten = (r >> 15) & 3;
            int64_t tbl = (r >> 17) & 7;
            int64_t shd = (r >> 20) & 3;
            r = lcg_next(r);
            int64_t row = (r >> 8) & 63;
            int64_t key = make_key(ten, tbl, shd, row);

            if (kind < 24) {
                /* Insert / upsert */
                int64_t val = 200 + ((r >> 16) % 8500);
                if (btree_upsert(t, key, val, tx, snap, 0) != 0) {
                    aborted = 1;
                    break;
                }
            } else if (kind < 50) {
                /* Update existing hot key */
                int64_t hkey = make_key(ten, tbl, shd, row & 31);
                int64_t val = 500 + ((r >> 16) % 7500);
                if (btree_upsert(t, hkey, val, tx, snap, 0) != 0) {
                    aborted = 1;
                    break;
                }
            } else if (kind < 78) {
                /* Logical MVCC delete (tombstone) */
                int64_t dkey = make_key(ten, tbl, shd, row & 63);
                if (btree_upsert(t, dkey, 0, tx, snap, 1) != 0) {
                    aborted = 1;
                    break;
                }
            } else if (kind < 92) {
                /* Point lookup */
                int64_t pv = 0;
                if (point_lookup(t, key, snap, tx, &pv)) {
                    t->st[23] += pv;
                    h = fnv64_step(h, pv);
                }
            } else {
                /* Shard range scan */
                int64_t lo = make_key(ten, tbl, shd, row & 31);
                int64_t hi = make_key(ten, tbl, shd, (row & 31) + 32);
                h = range_scan(t, lo, hi, snap, tx, h);
            }
        }

        if (aborted != 0) {
            t->tx_state[tx] = TX_ABORTED;
            t->st[15] += 1;
        } else {
            int64_t nts = t->st[3] + 1;
            t->st[3] = nts;
            t->tx_state[tx] = TX_COMMITTED;
            t->tx_cts[tx] = nts;
            t->st[14] += 1;
        }

        if (w == 600) {
            vacuum_pass(t, snap_load, 400);
        } else if (w == 1200) {
            snap_mid = t->st[3];
            h = range_scan(t, make_key(0, 0, 0, 0), make_key(3, 7, 3, 63), snap_load, 0, h);
        } else if (w == 1800) {
            int64_t lw = (snap_mid > 10) ? (snap_mid - 10) : 0;
            vacuum_pass(t, lw, 500);
        }
    }

    int64_t snap_late = t->st[3];
    /* Phase 3: Multi-snapshot range scans across shards */
    for (int64_t s = 0; s < 64; s++) {
        int64_t ten = s & 3;
        int64_t tbl = (s >> 2) & 7;
        int64_t lo = make_key(ten, tbl, 0, 0);
        int64_t hi = make_key(ten, tbl, 3, 63);
        h = range_scan(t, lo, hi, snap_mid, 0, h);
        h = range_scan(t, lo, hi, snap_late, 0, h);
    }

    /* Full scan at snap_late, then deep vacuum + rebalance, then post-vacuum full scan */
    int64_t k_all_lo = make_key(0, 0, 0, 0);
    int64_t k_all_hi = make_key(3, 7, 3, 63);
    h = range_scan(t, k_all_lo, k_all_hi, snap_late, 0, h);
    vacuum_pass(t, snap_late, 1024);
    h = range_scan(t, k_all_lo, k_all_hi, snap_late, 0, h);

    for (int i = 0; i < ST_LEN; i++) {
        h = fnv64_step(h, t->st[i]);
    }
    return h;
}

static int64_t parse_scale(int argc, char **argv) {
    if (argc <= 1) return 1;
    const char *s = argv[1];
    if (s[0] == '\0') return 1;
    int64_t a = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        int d = (int)(unsigned char)s[i] - 48;
        if (d < 0 || d > 9 || a > 1000000) return 1;
        a = a * 10 + d;
    }
    return (a > 0 && a <= 1000000) ? a : 1;
}

int main(int argc, char **argv) {
    int64_t scale = parse_scale(argc, argv);
    int64_t rounds = 4 * scale;
    Tree *t = (Tree *)malloc(sizeof(Tree));
    if (!t) return 1;

    int64_t tot[ST_LEN];
    memset(tot, 0, sizeof(tot));
    Hash64 h = fnv64_init();

    for (int64_t r = 0; r < rounds; r++) {
        int64_t seed0 = (135792468LL + r * 2654435761LL) & 2147483647LL;
        h = run_round(t, seed0, h);
        for (int i = 0; i < ST_LEN; i++) {
            tot[i] += t->st[i];
        }
    }

    uint64_t f64 = ((uint64_t)(uint32_t)h.hi << 32) | (uint64_t)(uint32_t)h.lo;
    printf("db_bptree_mvcc_range_scan scale=%lld rounds=%lld order=%d txns=%lld\n",
           (long long)scale, (long long)rounds, MAX_KEYS, (long long)(rounds * 2432));
    printf("tree nodes=%lld live=%lld lsplits=%lld isplits=%lld borrows=%lld merges=%lld irebal=%lld rcoll=%lld\n",
           (long long)tot[1], (long long)tot[4], (long long)tot[5], (long long)tot[6],
           (long long)tot[7], (long long)tot[8], (long long)tot[9], (long long)tot[10]);
    printf("mvcc vers=%lld ins=%lld upd=%lld tomb=%lld commits=%lld aborts=%lld pruned=%lld pdel=%lld\n",
           (long long)tot[2], (long long)tot[11], (long long)tot[12], (long long)tot[13],
           (long long)tot[14], (long long)tot[15], (long long)tot[16], (long long)tot[17]);
    printf("scan pt_hits=%lld pt_miss=%lld range_rows=%lld ver_steps=%lld pfx_saved=%lld agg_sum=%lld fnv64=%016llx\n",
           (long long)tot[18], (long long)tot[19], (long long)tot[20], (long long)tot[21],
           (long long)tot[22], (long long)tot[23], (unsigned long long)f64);

    free(t);
    return 0;
}
