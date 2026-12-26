/*
 * Deterministic Byte-Pair Encoding (BPE) Vocabulary Trainer Benchmark (C99).
 *
 * Implements realistic BPE training with:
 * - Doubly-linked list token sequence across word boundaries
 * - Open-addressing pair-count hash table with inverted per-pair occurrence lists
 * - Lazy-deletion binary max-heap with deterministic tie-breaking (higher count, smaller key)
 * - Bit-exact 64-bit FNV-1a checksums over learned merges and surviving tokens
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    BASE_VOCAB = 64,
    NUM_MERGES = 256,
    CORPUS_LEN = 32768,
    BASE_ROUNDS = 4,
    HT_SIZE = 65536,
    HT_MASK = 65535,
    MAX_OCC = 131072,
    MAX_HEAP = 131072,
    PAIR_SHIFT = 16,
    PAIR_MASK = 65535
};

typedef struct {
    int64_t *tok;
    int64_t *prev;
    int64_t *next;
    int64_t *ht_key;
    int64_t *ht_cnt;
    int64_t *ht_pushed;
    int64_t *ht_head;
    int64_t *occ_pos;
    int64_t *occ_next;
    int64_t *h_cnt;
    int64_t *h_key;
    int64_t occ_len;
    int64_t h_len;
    int64_t unique_pairs;
    int64_t heap_pushes;
    int64_t heap_pops;
    int64_t stale_pops;
    int64_t stale_occs;
    int64_t ht_probes;
} BpeState;

static inline int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static uint64_t fnv_i64(uint64_t h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h ^= (uv >> (k * 8)) & 255ULL;
        h *= 1099511628211ULL;
    }
    return h;
}

static inline int heap_better(int64_t c1, int64_t k1, int64_t c2, int64_t k2) {
    return (c1 > c2) || (c1 == c2 && k1 < k2);
}

static void heap_push(BpeState *st, int64_t c, int64_t k) {
    if (st->h_len >= MAX_HEAP) {
        return;
    }
    int64_t idx = st->h_len;
    st->h_len = idx + 1;
    st->heap_pushes += 1;
    while (idx > 0) {
        int64_t par = (idx - 1) >> 1;
        int64_t pc = st->h_cnt[par];
        int64_t pk = st->h_key[par];
        if (heap_better(c, k, pc, pk)) {
            st->h_cnt[idx] = pc;
            st->h_key[idx] = pk;
            idx = par;
        } else {
            break;
        }
    }
    st->h_cnt[idx] = c;
    st->h_key[idx] = k;
}

static void heap_pop(BpeState *st, int64_t *out_c, int64_t *out_k) {
    *out_c = st->h_cnt[0];
    *out_k = st->h_key[0];
    st->heap_pops += 1;
    int64_t n = st->h_len - 1;
    st->h_len = n;
    if (n <= 0) {
        return;
    }
    int64_t lc = st->h_cnt[n];
    int64_t lk = st->h_key[n];
    int64_t idx = 0;
    for (;;) {
        int64_t left = (idx << 1) + 1;
        if (left >= n) {
            break;
        }
        int64_t best = left;
        int64_t bc = st->h_cnt[left];
        int64_t bk = st->h_key[left];
        int64_t right = left + 1;
        if (right < n) {
            int64_t rc = st->h_cnt[right];
            int64_t rk = st->h_key[right];
            if (heap_better(rc, rk, bc, bk)) {
                best = right;
                bc = rc;
                bk = rk;
            }
        }
        if (heap_better(bc, bk, lc, lk)) {
            st->h_cnt[idx] = bc;
            st->h_key[idx] = bk;
            idx = best;
        } else {
            break;
        }
    }
    st->h_cnt[idx] = lc;
    st->h_key[idx] = lk;
}

static int64_t ht_find_slot(BpeState *st, int64_t key, int create) {
    int64_t h = (key * 2654435761LL) ^ (key >> 11);
    int64_t slot = h & HT_MASK;
    for (int64_t p = 0; p < HT_SIZE; p++) {
        int64_t idx = (slot + p) & HT_MASK;
        st->ht_probes += 1;
        int64_t cur = st->ht_key[idx];
        if (cur == key) {
            return idx;
        }
        if (cur < 0) {
            if (create) {
                st->ht_key[idx] = key;
                st->ht_cnt[idx] = 0;
                st->ht_pushed[idx] = 0;
                st->ht_head[idx] = -1;
                st->unique_pairs += 1;
                return idx;
            }
            return -1;
        }
    }
    return -1;
}

static void add_pair_occ(BpeState *st, int64_t a, int64_t b, int64_t pos, int push_heap) {
    int64_t key = (a << PAIR_SHIFT) | b;
    int64_t slot = ht_find_slot(st, key, 1);
    if (slot < 0) {
        return;
    }
    int64_t nc = st->ht_cnt[slot] + 1;
    st->ht_cnt[slot] = nc;
    if (st->occ_len < MAX_OCC) {
        int64_t oi = st->occ_len;
        st->occ_len = oi + 1;
        st->occ_pos[oi] = pos;
        st->occ_next[oi] = st->ht_head[slot];
        st->ht_head[slot] = oi;
    }
    if (push_heap && nc >= 2 && st->ht_pushed[slot] != nc) {
        st->ht_pushed[slot] = nc;
        heap_push(st, nc, key);
    }
}

static void dec_pair_cnt(BpeState *st, int64_t a, int64_t b) {
    int64_t key = (a << PAIR_SHIFT) | b;
    int64_t slot = ht_find_slot(st, key, 0);
    if (slot >= 0 && st->ht_cnt[slot] > 0) {
        st->ht_cnt[slot] -= 1;
    }
}

static int64_t generate_corpus(BpeState *st, int64_t seed0, int64_t rshift) {
    int64_t s = seed0;
    int64_t pos = 0;
    while (pos < CORPUS_LEN) {
        s = lcg_next(s);
        int64_t wlen = 4 + ((s >> 8) % 15);
        int64_t wend = pos + wlen;
        if (wend > CORPUS_LEN) {
            wend = CORPUS_LEN;
        }
        int64_t wstart = pos;
        while (pos < wend) {
            s = lcg_next(s);
            int64_t kind = (s >> 12) % 20;
            int64_t rem = wend - pos;
            if (kind < 11 && rem >= 3) {
                int64_t m = (s >> 4) & 7;
                int64_t t0 = (m * 3 + 1 + rshift) & 63;
                int64_t t1 = (m * 3 + 2 + rshift) & 63;
                int64_t t2 = (m * 3 + 3 + (m & 1) * 7 + rshift) & 63;
                st->tok[pos] = t0;
                st->tok[pos + 1] = t1;
                st->tok[pos + 2] = t2;
                pos += 3;
            } else if (kind < 16 && rem >= 2) {
                int64_t m = (s >> 4) & 7;
                int64_t t0 = (m * 2 + 17 + rshift) & 63;
                int64_t t1 = (m * 2 + 18 + (m & 3) + rshift) & 63;
                st->tok[pos] = t0;
                st->tok[pos + 1] = t1;
                pos += 2;
            } else {
                int64_t v = (s >> 4);
                int64_t sym = ((v & 3) != 0) ? ((v >> 2) & 15) : (16 + ((v >> 2) % 48));
                st->tok[pos] = (sym + rshift) & 63;
                pos += 1;
            }
        }
        for (int64_t i = wstart; i < wend; i++) {
            st->prev[i] = (i == wstart) ? -1 : (i - 1);
            st->next[i] = (i + 1 == wend) ? -1 : (i + 1);
        }
    }
    return s;
}

static int64_t parse_scale(int argc, char **argv) {
    if (argc <= 1) {
        return 1;
    }
    const char *p = argv[1];
    int64_t a = 0;
    int ok = (*p != '\0');
    while (*p != '\0' && ok) {
        int d = (int)(unsigned char)(*p) - 48;
        if (d >= 0 && d <= 9 && a <= 1000000) {
            a = a * 10 + d;
        } else {
            ok = 0;
        }
        p++;
    }
    return (ok && a > 0 && a <= 1000000) ? a : 1;
}

int main(int argc, char **argv) {
    int64_t scale = parse_scale(argc, argv);
    int64_t rounds = BASE_ROUNDS * scale;

    BpeState st;
    st.tok = (int64_t *)malloc((size_t)CORPUS_LEN * sizeof(int64_t));
    st.prev = (int64_t *)malloc((size_t)CORPUS_LEN * sizeof(int64_t));
    st.next = (int64_t *)malloc((size_t)CORPUS_LEN * sizeof(int64_t));
    st.ht_key = (int64_t *)malloc((size_t)HT_SIZE * sizeof(int64_t));
    st.ht_cnt = (int64_t *)malloc((size_t)HT_SIZE * sizeof(int64_t));
    st.ht_pushed = (int64_t *)malloc((size_t)HT_SIZE * sizeof(int64_t));
    st.ht_head = (int64_t *)malloc((size_t)HT_SIZE * sizeof(int64_t));
    st.occ_pos = (int64_t *)malloc((size_t)MAX_OCC * sizeof(int64_t));
    st.occ_next = (int64_t *)malloc((size_t)MAX_OCC * sizeof(int64_t));
    st.h_cnt = (int64_t *)malloc((size_t)MAX_HEAP * sizeof(int64_t));
    st.h_key = (int64_t *)malloc((size_t)MAX_HEAP * sizeof(int64_t));
    st.occ_len = 0;
    st.h_len = 0;
    st.unique_pairs = 0;
    st.heap_pushes = 0;
    st.heap_pops = 0;
    st.stale_pops = 0;
    st.stale_occs = 0;
    st.ht_probes = 0;

    uint64_t merge_h = 14695981039346656037ULL;
    uint64_t tok_h = 14695981039346656037ULL;
    int64_t total_merges = 0;
    int64_t total_applied = 0;
    int64_t total_surviving = 0;
    int64_t total_occ_nodes = 0;
    int64_t seed = 1357924681LL;

    for (int64_t r = 0; r < rounds; r++) {
        for (int64_t i = 0; i < HT_SIZE; i++) {
            st.ht_key[i] = -1;
            st.ht_cnt[i] = 0;
            st.ht_pushed[i] = 0;
            st.ht_head[i] = -1;
        }
        st.occ_len = 0;
        st.h_len = 0;

        seed = generate_corpus(&st, seed, (r * 7) & 63);

        for (int64_t i = 0; i < CORPUS_LEN; i++) {
            int64_t nxt = st.next[i];
            if (nxt >= 0) {
                add_pair_occ(&st, st.tok[i], st.tok[nxt], i, 0);
            }
        }
        for (int64_t i = 0; i < HT_SIZE; i++) {
            if (st.ht_key[i] >= 0 && st.ht_cnt[i] >= 2) {
                int64_t c = st.ht_cnt[i];
                st.ht_pushed[i] = c;
                heap_push(&st, c, st.ht_key[i]);
            }
        }

        for (int64_t m = 0; m < NUM_MERGES; m++) {
            int64_t best_key = -1;
            int64_t best_slot = -1;
            while (st.h_len > 0) {
                int64_t pc = 0;
                int64_t pk = 0;
                heap_pop(&st, &pc, &pk);
                int64_t sl = ht_find_slot(&st, pk, 0);
                int64_t cur = (sl >= 0) ? st.ht_cnt[sl] : 0;
                if (pc != cur) {
                    st.stale_pops += 1;
                    if (sl >= 0) {
                        if (cur >= 2) {
                            if (st.ht_pushed[sl] != cur) {
                                st.ht_pushed[sl] = cur;
                                heap_push(&st, cur, pk);
                            }
                        } else {
                            st.ht_pushed[sl] = 0;
                        }
                    }
                } else if (cur < 2) {
                    if (sl >= 0) {
                        st.ht_pushed[sl] = 0;
                    }
                } else {
                    best_key = pk;
                    best_slot = sl;
                    break;
                }
            }
            if (best_key < 0) {
                break;
            }
            int64_t new_id = BASE_VOCAB + m;
            int64_t a = best_key >> PAIR_SHIFT;
            int64_t b = best_key & PAIR_MASK;
            int64_t occ = st.ht_head[best_slot];
            st.ht_head[best_slot] = -1;
            int64_t applied = 0;

            while (occ >= 0) {
                int64_t p = st.occ_pos[occ];
                occ = st.occ_next[occ];
                int64_t q = st.next[p];
                if (st.tok[p] != a || q < 0 || st.tok[q] != b) {
                    st.stale_occs += 1;
                    continue;
                }
                int64_t lp = st.prev[p];
                int64_t rn = st.next[q];
                if (st.ht_cnt[best_slot] > 0) {
                    st.ht_cnt[best_slot] -= 1;
                }
                if (lp >= 0) {
                    dec_pair_cnt(&st, st.tok[lp], a);
                }
                if (rn >= 0) {
                    dec_pair_cnt(&st, b, st.tok[rn]);
                }
                st.tok[p] = new_id;
                st.tok[q] = -1;
                st.next[p] = rn;
                st.prev[q] = -1;
                st.next[q] = -1;
                if (rn >= 0) {
                    st.prev[rn] = p;
                }
                if (lp >= 0) {
                    add_pair_occ(&st, st.tok[lp], new_id, lp, 1);
                }
                if (rn >= 0) {
                    add_pair_occ(&st, new_id, st.tok[rn], p, 1);
                }
                applied += 1;
            }
            st.ht_pushed[best_slot] = 0;
            total_merges += 1;
            total_applied += applied;
            merge_h = fnv_i64(fnv_i64(fnv_i64(merge_h, new_id), best_key), applied);
        }

        total_occ_nodes += st.occ_len;
        for (int64_t i = 0; i < CORPUS_LEN; i++) {
            int64_t t = st.tok[i];
            if (t >= 0) {
                total_surviving += 1;
                tok_h = fnv_i64(tok_h, t);
            }
        }
    }

    printf("ml_bpe_vocab_merge_train scale=%lld rounds=%lld corpus_len=%d base_vocab=%d target_merges=%d\n",
           (long long)scale, (long long)rounds, CORPUS_LEN, BASE_VOCAB, NUM_MERGES);
    printf("train merges=%lld applied=%lld surviving=%lld unique_pairs=%lld occ_nodes=%lld\n",
           (long long)total_merges, (long long)total_applied, (long long)total_surviving,
           (long long)st.unique_pairs, (long long)total_occ_nodes);
    printf("heap pushes=%lld pops=%lld stale_pops=%lld stale_occs=%lld ht_probes=%lld\n",
           (long long)st.heap_pushes, (long long)st.heap_pops, (long long)st.stale_pops,
           (long long)st.stale_occs, (long long)st.ht_probes);
    printf("result merge_fnv64=%016llx tok_fnv64=%016llx\n",
           (unsigned long long)merge_h, (unsigned long long)tok_h);

    free(st.tok);
    free(st.prev);
    free(st.next);
    free(st.ht_key);
    free(st.ht_cnt);
    free(st.ht_pushed);
    free(st.ht_head);
    free(st.occ_pos);
    free(st.occ_next);
    free(st.h_cnt);
    free(st.h_key);
    return 0;
}
