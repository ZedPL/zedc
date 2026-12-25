/*
 * Deterministic Adaptive Radix Tree (ART) Benchmark (C99 Reference).
 *
 * Implements a full 4-node-type Adaptive Radix Tree (Node4 / Node16 / Node48 / Node256)
 * with path compression and lazy leaf expansion over flat arenas:
 *   1. Bulk insert & upsert across 3 database key distributions (hierarchical composite,
 *      dense 256-way sequential clusters, and sparse pseudorandom keys).
 *   2. Point lookup batch (hits + prefix-sharing misses).
 *   3. Ordered prefix scans (2..5-byte prefixes) + full-tree ordered integrity scan
 *      with strict monotonic key-order verification and FNV-1a 64-bit digest.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAX_NODES 32768
#define MAX_LEAVES 36000
#define MAX_N4 32768
#define MAX_N16 4096
#define MAX_N48 1024
#define MAX_N256 256

#define N_HIER 12288
#define N_DENSE 12288
#define N_SPARSE 8192
#define N_UPSERT 4096
#define N_LOOKUPS 131072
#define N_SCANS 2048
#define BASE_ROUNDS 4

#define NODE_4 1
#define NODE_16 2
#define NODE_48 3
#define NODE_256 4

#define U32_MASK INT64_C(4294967295)
#define LCG_MASK INT64_C(2147483647)

typedef struct {
    int64_t hi;
    int64_t lo;
} Hash64;

typedef struct {
    int64_t *ntype;
    int64_t *ncnt;
    int64_t *nplen;
    int64_t *npfx;
    int64_t *nslot;
    int64_t *n4_k;
    int64_t *n4_c;
    int64_t *n16_k;
    int64_t *n16_c;
    int64_t *n48_idx;
    int64_t *n48_c;
    int64_t *n256_c;
    int64_t *lkey;
    int64_t *lval;
    int64_t *st;
} Art;

static int64_t lcg_next(int64_t s) {
    return (s * INT64_C(1103515245) + INT64_C(12345)) & LCG_MASK;
}

static Hash64 fnv64_i64(Hash64 h, int64_t v) {
    int64_t hi = h.hi;
    int64_t lo = h.lo;
    for (int k = 0; k < 8; k++) {
        int64_t x = lo ^ ((v >> (k * 8)) & 255);
        int64_t p = x * INT64_C(435);
        int64_t nhi = (hi * INT64_C(435) + (x & INT64_C(16777215)) * INT64_C(256) + (p >> 32)) & U32_MASK;
        hi = nhi;
        lo = p & U32_MASK;
    }
    Hash64 out = {hi, lo};
    return out;
}

static int64_t key_byte(int64_t key, int64_t depth) {
    return (key >> ((7 - depth) * 8)) & 255;
}

static int64_t pfx_byte(int64_t pfx, int64_t j) {
    return (pfx >> (j * 8)) & 255;
}

static int64_t pack_prefix(int64_t key, int64_t depth, int64_t len) {
    int64_t acc = 0;
    for (int64_t j = 0; j < len; j++) {
        acc |= (key_byte(key, depth + j) << (j * 8));
    }
    return acc;
}

static int64_t prefix_mismatch(int64_t key, int64_t depth, int64_t pfx, int64_t plen) {
    int64_t j = 0;
    while (j < plen && key_byte(key, depth + j) == pfx_byte(pfx, j)) {
        j++;
    }
    return j;
}

static int64_t lcp_keys(int64_t k1, int64_t k2, int64_t depth) {
    int64_t j = 0;
    while (depth + j < 8 && key_byte(k1, depth + j) == key_byte(k2, depth + j)) {
        j++;
    }
    return j;
}

static void art_alloc(Art *t) {
    t->ntype = (int64_t *)calloc((size_t)MAX_NODES, sizeof(int64_t));
    t->ncnt = (int64_t *)calloc((size_t)MAX_NODES, sizeof(int64_t));
    t->nplen = (int64_t *)calloc((size_t)MAX_NODES, sizeof(int64_t));
    t->npfx = (int64_t *)calloc((size_t)MAX_NODES, sizeof(int64_t));
    t->nslot = (int64_t *)calloc((size_t)MAX_NODES, sizeof(int64_t));
    t->n4_k = (int64_t *)calloc((size_t)MAX_N4 * 4, sizeof(int64_t));
    t->n4_c = (int64_t *)calloc((size_t)MAX_N4 * 4, sizeof(int64_t));
    t->n16_k = (int64_t *)calloc((size_t)MAX_N16 * 16, sizeof(int64_t));
    t->n16_c = (int64_t *)calloc((size_t)MAX_N16 * 16, sizeof(int64_t));
    t->n48_idx = (int64_t *)calloc((size_t)MAX_N48 * 256, sizeof(int64_t));
    t->n48_c = (int64_t *)calloc((size_t)MAX_N48 * 48, sizeof(int64_t));
    t->n256_c = (int64_t *)calloc((size_t)MAX_N256 * 256, sizeof(int64_t));
    t->lkey = (int64_t *)calloc((size_t)MAX_LEAVES, sizeof(int64_t));
    t->lval = (int64_t *)calloc((size_t)MAX_LEAVES, sizeof(int64_t));
    t->st = (int64_t *)calloc(16, sizeof(int64_t));
    t->st[0] = -1;
}

static void art_free(Art *t) {
    free(t->ntype);
    free(t->ncnt);
    free(t->nplen);
    free(t->npfx);
    free(t->nslot);
    free(t->n4_k);
    free(t->n4_c);
    free(t->n16_k);
    free(t->n16_c);
    free(t->n48_idx);
    free(t->n48_c);
    free(t->n256_c);
    free(t->lkey);
    free(t->lval);
    free(t->st);
}

static int64_t alloc_leaf(Art *t, int64_t key, int64_t val) {
    int64_t lid = t->st[2];
    t->lkey[lid] = key;
    t->lval[lid] = val;
    t->st[2] = lid + 1;
    t->st[7] = t->st[7] + 1;
    return -(lid + 2);
}

static int64_t alloc_node4(Art *t, int64_t plen, int64_t pfx, int64_t b1, int64_t c1, int64_t b2, int64_t c2) {
    int64_t nid = t->st[1];
    int64_t slot = t->st[3];
    t->st[1] = nid + 1;
    t->st[3] = slot + 1;
    t->ntype[nid] = NODE_4;
    t->ncnt[nid] = 2;
    t->nplen[nid] = plen;
    t->npfx[nid] = pfx;
    t->nslot[nid] = slot;
    int64_t base = slot * 4;
    if (b1 < b2) {
        t->n4_k[base] = b1;
        t->n4_c[base] = c1;
        t->n4_k[base + 1] = b2;
        t->n4_c[base + 1] = c2;
    } else {
        t->n4_k[base] = b2;
        t->n4_c[base] = c2;
        t->n4_k[base + 1] = b1;
        t->n4_c[base + 1] = c1;
    }
    return nid;
}

static int64_t find_child(const Art *t, int64_t nid, int64_t b) {
    int64_t ty = t->ntype[nid];
    int64_t slot = t->nslot[nid];
    int64_t cnt = t->ncnt[nid];
    if (ty == NODE_4) {
        int64_t base = slot * 4;
        for (int64_t i = 0; i < cnt; i++) {
            if (t->n4_k[base + i] == b) {
                return t->n4_c[base + i];
            }
        }
        return -1;
    }
    if (ty == NODE_16) {
        int64_t base = slot * 16;
        int64_t lo = 0;
        int64_t hi = cnt;
        while (lo < hi) {
            int64_t mid = (lo + hi) >> 1;
            if (t->n16_k[base + mid] < b) {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        if (lo < cnt && t->n16_k[base + lo] == b) {
            return t->n16_c[base + lo];
        }
        return -1;
    }
    if (ty == NODE_48) {
        int64_t idx = t->n48_idx[slot * 256 + b];
        return idx > 0 ? t->n48_c[slot * 48 + idx - 1] : -1;
    }
    return t->n256_c[slot * 256 + b];
}

static void replace_child(Art *t, int64_t nid, int64_t b, int64_t nh) {
    int64_t ty = t->ntype[nid];
    int64_t slot = t->nslot[nid];
    int64_t cnt = t->ncnt[nid];
    if (ty == NODE_4) {
        int64_t base = slot * 4;
        for (int64_t i = 0; i < cnt; i++) {
            if (t->n4_k[base + i] == b) {
                t->n4_c[base + i] = nh;
                return;
            }
        }
    } else if (ty == NODE_16) {
        int64_t base = slot * 16;
        int64_t lo = 0;
        int64_t hi = cnt;
        while (lo < hi) {
            int64_t mid = (lo + hi) >> 1;
            if (t->n16_k[base + mid] < b) {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        if (lo < cnt && t->n16_k[base + lo] == b) {
            t->n16_c[base + lo] = nh;
        }
    } else if (ty == NODE_48) {
        int64_t idx = t->n48_idx[slot * 256 + b];
        if (idx > 0) {
            t->n48_c[slot * 48 + idx - 1] = nh;
        }
    } else {
        t->n256_c[slot * 256 + b] = nh;
    }
}

static void insert_sorted_n4(Art *t, int64_t slot, int64_t cnt, int64_t b, int64_t ch) {
    int64_t base = slot * 4;
    int64_t pos = cnt;
    while (pos > 0 && t->n4_k[base + pos - 1] > b) {
        t->n4_k[base + pos] = t->n4_k[base + pos - 1];
        t->n4_c[base + pos] = t->n4_c[base + pos - 1];
        pos--;
    }
    t->n4_k[base + pos] = b;
    t->n4_c[base + pos] = ch;
}

static void insert_sorted_n16(Art *t, int64_t slot, int64_t cnt, int64_t b, int64_t ch) {
    int64_t base = slot * 16;
    int64_t pos = cnt;
    while (pos > 0 && t->n16_k[base + pos - 1] > b) {
        t->n16_k[base + pos] = t->n16_k[base + pos - 1];
        t->n16_c[base + pos] = t->n16_c[base + pos - 1];
        pos--;
    }
    t->n16_k[base + pos] = b;
    t->n16_c[base + pos] = ch;
}

static void add_child(Art *t, int64_t nid, int64_t b, int64_t ch) {
    int64_t ty = t->ntype[nid];
    int64_t slot = t->nslot[nid];
    int64_t cnt = t->ncnt[nid];
    if (ty == NODE_4) {
        if (cnt < 4) {
            insert_sorted_n4(t, slot, cnt, b, ch);
            t->ncnt[nid] = cnt + 1;
            return;
        }
        int64_t s16 = t->st[4];
        t->st[4] = s16 + 1;
        t->st[10] = t->st[10] + 1;
        for (int64_t i = 0; i < 4; i++) {
            t->n16_k[s16 * 16 + i] = t->n4_k[slot * 4 + i];
            t->n16_c[s16 * 16 + i] = t->n4_c[slot * 4 + i];
        }
        t->ntype[nid] = NODE_16;
        t->nslot[nid] = s16;
        insert_sorted_n16(t, s16, 4, b, ch);
        t->ncnt[nid] = 5;
        return;
    }
    if (ty == NODE_16) {
        if (cnt < 16) {
            insert_sorted_n16(t, slot, cnt, b, ch);
            t->ncnt[nid] = cnt + 1;
            return;
        }
        int64_t s48 = t->st[5];
        t->st[5] = s48 + 1;
        t->st[11] = t->st[11] + 1;
        int64_t ibase = s48 * 256;
        int64_t cbase = s48 * 48;
        for (int64_t i = 0; i < 16; i++) {
            int64_t kb = t->n16_k[slot * 16 + i];
            t->n48_c[cbase + i] = t->n16_c[slot * 16 + i];
            t->n48_idx[ibase + kb] = i + 1;
        }
        t->n48_c[cbase + 16] = ch;
        t->n48_idx[ibase + b] = 17;
        t->ntype[nid] = NODE_48;
        t->nslot[nid] = s48;
        t->ncnt[nid] = 17;
        return;
    }
    if (ty == NODE_48) {
        if (cnt < 48) {
            t->n48_c[slot * 48 + cnt] = ch;
            t->n48_idx[slot * 256 + b] = cnt + 1;
            t->ncnt[nid] = cnt + 1;
            return;
        }
        int64_t s256 = t->st[6];
        t->st[6] = s256 + 1;
        t->st[12] = t->st[12] + 1;
        int64_t base256 = s256 * 256;
        int64_t ibase = slot * 256;
        int64_t cbase = slot * 48;
        for (int64_t k = 0; k < 256; k++) {
            int64_t idx = t->n48_idx[ibase + k];
            t->n256_c[base256 + k] = idx > 0 ? t->n48_c[cbase + idx - 1] : -1;
        }
        t->n256_c[base256 + b] = ch;
        t->ntype[nid] = NODE_256;
        t->nslot[nid] = s256;
        t->ncnt[nid] = 49;
        return;
    }
    t->n256_c[slot * 256 + b] = ch;
    t->ncnt[nid] = cnt + 1;
}

static void art_insert(Art *t, int64_t key, int64_t val) {
    int64_t cur = t->st[0];
    int64_t parent = -1;
    int64_t pbyte = 0;
    int64_t depth = 0;
    while (depth <= 8) {
        if (cur == -1) {
            t->st[0] = alloc_leaf(t, key, val);
            return;
        }
        if (cur <= -2) {
            int64_t lid = -(cur + 2);
            int64_t okey = t->lkey[lid];
            if (okey == key) {
                t->lval[lid] = val;
                t->st[8] = t->st[8] + 1;
                return;
            }
            int64_t lcp = lcp_keys(okey, key, depth);
            int64_t pfx = pack_prefix(key, depth, lcp);
            int64_t nlh = alloc_leaf(t, key, val);
            int64_t bo = key_byte(okey, depth + lcp);
            int64_t bn = key_byte(key, depth + lcp);
            int64_t nid = alloc_node4(t, lcp, pfx, bo, cur, bn, nlh);
            if (parent == -1) {
                t->st[0] = nid;
            } else {
                replace_child(t, parent, pbyte, nid);
            }
            return;
        }
        int64_t plen = t->nplen[cur];
        int64_t pfx = t->npfx[cur];
        int64_t m = prefix_mismatch(key, depth, pfx, plen);
        if (m < plen) {
            t->st[9] = t->st[9] + 1;
            int64_t nlh = alloc_leaf(t, key, val);
            int64_t spfx = pack_prefix(key, depth, m);
            int64_t bo = pfx_byte(pfx, m);
            int64_t bn = key_byte(key, depth + m);
            t->nplen[cur] = plen - m - 1;
            t->npfx[cur] = pfx >> ((m + 1) * 8);
            int64_t snid = alloc_node4(t, m, spfx, bo, cur, bn, nlh);
            if (parent == -1) {
                t->st[0] = snid;
            } else {
                replace_child(t, parent, pbyte, snid);
            }
            return;
        }
        int64_t ndepth = depth + plen;
        int64_t b = key_byte(key, ndepth);
        int64_t ch = find_child(t, cur, b);
        if (ch == -1) {
            int64_t nlh = alloc_leaf(t, key, val);
            add_child(t, cur, b, nlh);
            return;
        }
        parent = cur;
        pbyte = b;
        cur = ch;
        depth = ndepth + 1;
    }
}

static int64_t art_lookup(const Art *t, int64_t key, int64_t *found_out) {
    int64_t cur = t->st[0];
    int64_t depth = 0;
    while (depth <= 8) {
        if (cur == -1) {
            *found_out = 0;
            return 0;
        }
        if (cur <= -2) {
            int64_t lid = -(cur + 2);
            if (t->lkey[lid] == key) {
                *found_out = 1;
                return t->lval[lid];
            }
            *found_out = 0;
            return 0;
        }
        int64_t plen = t->nplen[cur];
        if (prefix_mismatch(key, depth, t->npfx[cur], plen) < plen) {
            *found_out = 0;
            return 0;
        }
        int64_t ndepth = depth + plen;
        cur = find_child(t, cur, key_byte(key, ndepth));
        depth = ndepth + 1;
    }
    *found_out = 0;
    return 0;
}

typedef struct {
    int64_t cnt;
    int64_t vsum;
    int64_t order_ok;
    Hash64 h;
} ScanRes;

static ScanRes scan_subtree(const Art *t, int64_t sub, Hash64 h0) {
    int64_t stk_n[16];
    int64_t stk_p[16];
    int64_t sp = 1;
    stk_n[0] = sub;
    stk_p[0] = 0;
    int64_t cnt = 0;
    int64_t vsum = 0;
    int64_t prev_k = -1;
    int64_t order_ok = 1;
    Hash64 h = h0;
    while (sp > 0) {
        int64_t top = sp - 1;
        int64_t cur = stk_n[top];
        int64_t pos = stk_p[top];
        if (cur <= -2) {
            int64_t lid = -(cur + 2);
            int64_t k = t->lkey[lid];
            int64_t v = t->lval[lid];
            if (cnt > 0 && k <= prev_k) {
                order_ok = 0;
            }
            prev_k = k;
            cnt++;
            vsum += v;
            h = fnv64_i64(fnv64_i64(h, k), v);
            sp--;
        } else {
            int64_t ty = t->ntype[cur];
            int64_t slot = t->nslot[cur];
            int64_t lim = (ty == NODE_4 || ty == NODE_16) ? t->ncnt[cur] : 256;
            int64_t next_ch = -1;
            int64_t npos = pos;
            while (npos < lim && next_ch == -1) {
                if (ty == NODE_4) {
                    next_ch = t->n4_c[slot * 4 + npos];
                } else if (ty == NODE_16) {
                    next_ch = t->n16_c[slot * 16 + npos];
                } else if (ty == NODE_48) {
                    int64_t idx = t->n48_idx[slot * 256 + npos];
                    if (idx > 0) {
                        next_ch = t->n48_c[slot * 48 + idx - 1];
                    }
                } else {
                    next_ch = t->n256_c[slot * 256 + npos];
                }
                npos++;
            }
            if (next_ch == -1) {
                sp--;
            } else {
                stk_p[top] = npos;
                stk_n[sp] = next_ch;
                stk_p[sp] = 0;
                sp++;
            }
        }
    }
    ScanRes res = {cnt, vsum, order_ok, h};
    return res;
}

static ScanRes art_prefix_scan(const Art *t, int64_t pfx_key, int64_t pfx_len, Hash64 h0) {
    int64_t cur = t->st[0];
    int64_t depth = 0;
    while (cur >= 0 && depth < pfx_len) {
        int64_t plen = t->nplen[cur];
        int64_t rem = pfx_len - depth;
        int64_t clen = plen < rem ? plen : rem;
        if (prefix_mismatch(pfx_key, depth, t->npfx[cur], clen) < clen) {
            ScanRes empty = {0, 0, 1, h0};
            return empty;
        }
        if (depth + plen >= pfx_len) {
            return scan_subtree(t, cur, h0);
        }
        int64_t ndepth = depth + plen;
        cur = find_child(t, cur, key_byte(pfx_key, ndepth));
        depth = ndepth + 1;
    }
    if (cur == -1) {
        ScanRes empty = {0, 0, 1, h0};
        return empty;
    }
    if (cur <= -2) {
        int64_t lid = -(cur + 2);
        int64_t shift = (8 - pfx_len) * 8;
        if ((t->lkey[lid] >> shift) == (pfx_key >> shift)) {
            return scan_subtree(t, cur, h0);
        }
        ScanRes empty = {0, 0, 1, h0};
        return empty;
    }
    return scan_subtree(t, cur, h0);
}

static int64_t make_hier_key(int64_t i, int64_t r) {
    int64_t b0 = 16 + ((i >> 10) & 15);
    int64_t b1 = (i >> 7) & 7;
    int64_t b2 = (i >> 2) & 31;
    int64_t b3 = ((i * 7 + r * 3) & 63);
    int64_t b4 = ((i * 13 + r * 5) & 255);
    int64_t b5 = ((i * 29 + r * 11) & 255);
    int64_t b6 = ((i * 53 + 17) & 255);
    int64_t b7 = ((i * 97 + r) & 255);
    return (b0 << 56) | (b1 << 48) | (b2 << 40) | (b3 << 32) | (b4 << 24) | (b5 << 16) | (b6 << 8) | b7;
}

static int64_t make_dense_key(int64_t i, int64_t r) {
    int64_t cl = i >> 8;
    int64_t seq = i & 255;
    int64_t b0 = 32 + (cl & 1);
    int64_t b1 = (cl >> 1) & 31;
    int64_t b2 = (170 + (r & 15)) & 255;
    int64_t b3 = (187 + (cl & 7)) & 255;
    int64_t b4 = (cl & 1) == 0 ? 204 : seq;
    int64_t b5 = (cl & 1) == 0 ? 221 : 119;
    int64_t b6 = (cl & 1) == 0 ? seq : ((cl * 19 + r) & 255);
    int64_t b7 = (cl & 1) == 0 ? 1 : 2;
    return (b0 << 56) | (b1 << 48) | (b2 << 40) | (b3 << 32) | (b4 << 24) | (b5 << 16) | (b6 << 8) | b7;
}

static int64_t make_sparse_key(int64_t s1, int64_t s2) {
    int64_t b0 = 64 + ((s1 >> 20) & 31);
    int64_t b1 = (s1 >> 12) & 255;
    int64_t b2 = (s1 >> 4) & 255;
    int64_t b3 = ((s1 & 15) << 4) | ((s2 >> 24) & 15);
    int64_t b4 = (s2 >> 16) & 255;
    int64_t b5 = (s2 >> 8) & 255;
    int64_t b6 = s2 & 255;
    int64_t b7 = ((s1 ^ s2) >> 7) & 255;
    return (b0 << 56) | (b1 << 48) | (b2 << 40) | (b3 << 32) | (b4 << 24) | (b5 << 16) | (b6 << 8) | b7;
}

static int64_t parse_scale(const char *s) {
    if (!s || !s[0]) return 1;
    int64_t acc = 0;
    for (int i = 0; s[i]; i++) {
        if (s[i] < '0' || s[i] > '9' || acc > 100000) return 1;
        acc = acc * 10 + (s[i] - '0');
    }
    return (acc > 0 && acc <= 100000) ? acc : 1;
}

static void run_round(int64_t r, int64_t *tot, Hash64 *h_inout) {
    Art t;
    art_alloc(&t);
    int64_t seed = (INT64_C(135792468) + r * INT64_C(2654435761)) & LCG_MASK;
    int64_t n_total = N_HIER + N_DENSE + N_SPARSE;
    int64_t *keys = (int64_t *)calloc((size_t)n_total, sizeof(int64_t));

    for (int64_t i = 0; i < N_HIER; i++) {
        int64_t k = make_hier_key(i, r);
        keys[i] = k;
        art_insert(&t, k, 1000 + i * 3 + r);
    }
    for (int64_t i = 0; i < N_DENSE; i++) {
        int64_t k = make_dense_key(i, r);
        keys[N_HIER + i] = k;
        art_insert(&t, k, 50000 + i * 5 + r);
    }
    for (int64_t i = 0; i < N_SPARSE; i++) {
        int64_t s1 = lcg_next(seed);
        int64_t s2 = lcg_next(s1);
        seed = s2;
        int64_t k = make_sparse_key(s1, s2);
        keys[N_HIER + N_DENSE + i] = k;
        art_insert(&t, k, 100000 + i * 7 + r);
    }
    for (int64_t i = 0; i < N_UPSERT; i++) {
        seed = lcg_next(seed);
        int64_t idx = (seed >> 8) % n_total;
        art_insert(&t, keys[idx], 200000 + i * 11 + r);
    }

    Hash64 h = *h_inout;
    int64_t lookup_sum = 0;
    for (int64_t q = 0; q < N_LOOKUPS; q++) {
        seed = lcg_next(seed);
        int64_t idx = (seed >> 7) % n_total;
        int64_t qk = keys[idx];
        if ((q & 3) == 3) {
            int64_t shift = (q & 7) * 8;
            qk ^= (INT64_C(1) << shift);
        }
        int64_t found = 0;
        int64_t val = art_lookup(&t, qk, &found);
        if (found) {
            t.st[13] = t.st[13] + 1;
            lookup_sum += val;
            h = fnv64_i64(h, val);
        } else {
            t.st[14] = t.st[14] + 1;
        }
    }

    int64_t scan_sum = 0;
    int64_t order_ok = 1;
    for (int64_t s = 0; s < N_SCANS; s++) {
        seed = lcg_next(seed);
        int64_t idx = (seed >> 7) % n_total;
        int64_t plen = 2 + (s & 3);
        ScanRes sr = art_prefix_scan(&t, keys[idx], plen, h);
        t.st[15] = t.st[15] + sr.cnt;
        scan_sum += sr.vsum;
        if (sr.order_ok == 0) order_ok = 0;
        h = sr.h;
    }

    ScanRes full = scan_subtree(&t, t.st[0], h);
    if (full.order_ok == 0 || full.cnt != t.st[2]) order_ok = 0;
    h = full.h;
    h = fnv64_i64(h, lookup_sum);
    h = fnv64_i64(h, scan_sum);
    h = fnv64_i64(h, full.vsum);
    for (int i = 1; i < 16; i++) {
        h = fnv64_i64(h, t.st[i]);
        tot[i] += t.st[i];
    }
    tot[0] += order_ok;
    tot[16] += lookup_sum;
    tot[17] += scan_sum;
    tot[18] += full.vsum;
    *h_inout = h;

    free(keys);
    art_free(&t);
}

int main(int argc, char **argv) {
    int64_t scale = argc > 1 ? parse_scale(argv[1]) : 1;
    int64_t rounds = scale * BASE_ROUNDS;
    int64_t tot[19];
    memset(tot, 0, sizeof(tot));
    Hash64 h = {INT64_C(3421674724), INT64_C(2216829733)};
    for (int64_t r = 0; r < rounds; r++) {
        run_round(r, tot, &h);
    }
    printf(
        "db_art_adaptive_radix_tree scale=%lld rounds=%lld keys=%lld lookups=%lld scans=%lld\n"
        "nodes total=%lld n4=%lld n16=%lld n48=%lld n256=%lld leaves=%lld\n"
        "ops inserts=%lld updates=%lld pfx_splits=%lld grow4_16=%lld grow16_48=%lld grow48_256=%lld\n"
        "queries pt_hits=%lld pt_miss=%lld scan_keys=%lld order_ok=%lld\n"
        "verify lookup_sum=%lld scan_sum=%lld full_sum=%lld fnv64=%08llx%08llx\n",
        (long long)scale, (long long)rounds, (long long)(rounds * (N_HIER + N_DENSE + N_SPARSE)),
        (long long)(rounds * N_LOOKUPS), (long long)(rounds * N_SCANS),
        (long long)tot[1], (long long)tot[3], (long long)tot[4], (long long)tot[5],
        (long long)tot[6], (long long)tot[2],
        (long long)tot[7], (long long)tot[8], (long long)tot[9],
        (long long)tot[10], (long long)tot[11], (long long)tot[12],
        (long long)tot[13], (long long)tot[14], (long long)tot[15],
        (long long)(tot[0] == rounds ? 1 : 0),
        (long long)tot[16], (long long)tot[17], (long long)tot[18],
        (unsigned long long)h.hi, (unsigned long long)h.lo
    );
    return 0;
}
