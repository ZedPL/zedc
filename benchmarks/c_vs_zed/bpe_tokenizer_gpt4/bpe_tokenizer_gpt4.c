/* Deterministic GPT-4-style Byte-Pair Encoding (BPE) Tokenizer Benchmark (C99). */
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BASE_VOCAB = 256,
    NUM_MERGES = 256,
    VOCAB_MAX = 512,
    WORD_HT_SZ = 4096,
    WORD_HT_MASK = 4095,
    WORD_LIMIT = 3500,
    PAIR_HT_SZ = 16384,
    PAIR_HT_MASK = 16383,
    RANK_HT_SZ = 2048,
    RANK_HT_MASK = 2047,
    MAX_CHUNK_LEN = 48,
    DOC_BYTES = 512,
    MAX_WORK = 64
};

static uint32_t xs32(uint32_t s) {
    s ^= s << 13;
    s ^= s >> 17;
    s ^= s << 5;
    return s;
}

static uint64_t fnv_u32(uint64_t h, uint32_t v) {
    for (int i = 0; i < 4; ++i) {
        h ^= (uint64_t)((v >> (i * 8)) & 0xffu);
        h *= 1099511628211ULL;
    }
    return h;
}

static const char *phrase_at(int p) {
    static const char *const PHRASES[16] = {
        " the transformer attention layer computes scaled dot product",
        " function encode_tokens(vocab, input_bytes) -> token_ids {",
        " return merge_rank_table.lookup(left_id, right_id); }\n",
        " struct Tokenizer { merges: 256, vocab_size: 512, seed: ",
        "{\"model\":\"gpt4-bpe\",\"encoding\":\"cl100k\",\"tokens\":",
        " The quick brown fox jumps over the lazy dog in 2026.\n",
        " loop i { while i < len; acc = acc + table[i]; }\n",
        " byte pair encoding merges the most frequent adjacent pair",
        " priority queue selects lowest rank merge deterministically",
        " status=OK region=us-west-2 latency_us=142 batch=",
        " if (best_rank < limit) { apply_merge(work, left, right); }\n",
        " checksum=fnv1a64 verified=true roundtrip=exact id=",
        " compression ratio improves when common subwords combine",
        " token_id_sum and merge_count must match bit-for-bit.\n",
        " memory arena holds unique pretokenized word frequencies ",
        " alpha beta gamma delta epsilon theta lambda sigma "
    };
    return PHRASES[p & 15];
}

static void gen_doc(int doc_id, bool is_enc, uint8_t *out, int n) {
    uint32_t s = (uint32_t)(2463534242u + (uint32_t)doc_id * 104729u + (is_enc ? 7919u : 0u));
    int pos = 0;
    while (pos < n) {
        s = xs32(s);
        const char *ph = phrase_at((int)(s & 15u));
        for (int j = 0; ph[j] != '\0' && pos < n; ++j) {
            out[pos++] = (uint8_t)ph[j];
        }
        s = xs32(s);
        uint32_t mode = s % 10u;
        if (mode < 5u) {
            int cnt = 2 + (int)(s % 5u);
            for (int k = 0; k < cnt && pos < n; ++k) {
                s = xs32(s);
                out[pos++] = (uint8_t)('0' + (s % 10u));
            }
            if (pos < n) out[pos++] = (uint8_t)' ';
        } else if (mode < 8u) {
            int cnt = 3 + (int)(s % 5u);
            for (int k = 0; k < cnt && pos < n; ++k) {
                s = xs32(s);
                out[pos++] = (uint8_t)('a' + (s % 26u));
            }
            if (pos < n) out[pos++] = (uint8_t)' ';
        } else {
            if (pos < n) out[pos++] = (uint8_t)',';
            if (pos < n) out[pos++] = (uint8_t)'\n';
        }
    }
}

static bool is_alpha(uint8_t b) {
    return (b >= 65 && b <= 90) || (b >= 97 && b <= 122) || b == 95;
}

static bool is_digit(uint8_t b) {
    return b >= 48 && b <= 57;
}

static bool is_nl(uint8_t b) {
    return b == 10 || b == 13;
}

static int pretokenize(const uint8_t *buf, int n, int *offs, int *lens) {
    int cnt = 0;
    int i = 0;
    while (i < n) {
        int start = i;
        uint8_t b = buf[i];
        if (b == 32 && i + 1 < n && is_alpha(buf[i + 1])) {
            i += 2;
            while (i < n && i - start < MAX_CHUNK_LEN && is_alpha(buf[i])) i += 1;
        } else if (is_alpha(b)) {
            i += 1;
            while (i < n && i - start < MAX_CHUNK_LEN && is_alpha(buf[i])) i += 1;
        } else if (is_digit(b)) {
            i += 1;
            while (i < n && i - start < 3 && is_digit(buf[i])) i += 1;
        } else if (is_nl(b)) {
            i += 1;
            while (i < n && i - start < MAX_CHUNK_LEN && is_nl(buf[i])) i += 1;
        } else if (b == 32) {
            i += 1;
            while (i < n && i - start < MAX_CHUNK_LEN && buf[i] == 32) i += 1;
        } else {
            i += 1;
            while (i < n && i - start < 4 && !is_alpha(buf[i]) && !is_digit(buf[i]) &&
                   !is_nl(buf[i]) && buf[i] != 32) {
                i += 1;
            }
        }
        offs[cnt] = start;
        lens[cnt] = i - start;
        cnt += 1;
    }
    return cnt;
}

typedef struct {
    int *toks;
    int toks_len;
    int toks_cap;
    int off[WORD_LIMIT];
    int len[WORD_LIMIT];
    int freq[WORD_LIMIT];
    int count;
    int ht[WORD_HT_SZ];
} WordTable;

static void wt_init(WordTable *wt) {
    wt->toks_cap = 65536;
    wt->toks = (int *)malloc((size_t)wt->toks_cap * sizeof(int));
    wt->toks_len = 0;
    wt->count = 0;
    for (int i = 0; i < WORD_HT_SZ; ++i) wt->ht[i] = -1;
}

static void wt_add_chunk(WordTable *wt, const uint8_t *buf, int off, int len) {
    uint32_t h = 2166136261u;
    for (int i = 0; i < len; ++i) {
        h ^= (uint32_t)buf[off + i];
        h *= 16777619u;
    }
    int slot = (int)(h & (uint32_t)WORD_HT_MASK);
    for (int probe = 0; probe < WORD_HT_SZ; ++probe) {
        int wid = wt->ht[slot];
        if (wid < 0) {
            if (wt->count >= WORD_LIMIT) return;
            if (wt->toks_len + len > wt->toks_cap) {
                wt->toks_cap *= 2;
                wt->toks = (int *)realloc(wt->toks, (size_t)wt->toks_cap * sizeof(int));
            }
            int nw = wt->count++;
            wt->off[nw] = wt->toks_len;
            wt->len[nw] = len;
            wt->freq[nw] = 1;
            for (int i = 0; i < len; ++i) wt->toks[wt->toks_len + i] = (int)buf[off + i];
            wt->toks_len += len;
            wt->ht[slot] = nw;
            return;
        }
        if (wt->len[wid] == len) {
            bool eq = true;
            int woff = wt->off[wid];
            for (int i = 0; i < len; ++i) {
                if (wt->toks[woff + i] != (int)buf[off + i]) {
                    eq = false;
                    break;
                }
            }
            if (eq) {
                wt->freq[wid] += 1;
                return;
            }
        }
        slot = (slot + 1) & WORD_HT_MASK;
    }
}

typedef struct {
    int m_left[NUM_MERGES];
    int m_right[NUM_MERGES];
    int m_freq[NUM_MERGES];
    int n_merges;
    int rk_key[RANK_HT_SZ];
    int rk_val[RANK_HT_SZ];
} BpeVocab;

static void rk_insert(BpeVocab *v, int key, int rank) {
    uint64_t h = ((uint64_t)(uint32_t)key * 2654435761ULL) & 0xffffffffULL;
    int slot = (int)((h >> 21) & (uint64_t)RANK_HT_MASK);
    for (int p = 0; p < RANK_HT_SZ; ++p) {
        if (v->rk_key[slot] < 0) {
            v->rk_key[slot] = key;
            v->rk_val[slot] = rank;
            return;
        }
        slot = (slot + 1) & RANK_HT_MASK;
    }
}

static int rk_lookup(const BpeVocab *v, int left, int right) {
    int key = (left << 10) + right;
    uint64_t h = ((uint64_t)(uint32_t)key * 2654435761ULL) & 0xffffffffULL;
    int slot = (int)((h >> 21) & (uint64_t)RANK_HT_MASK);
    for (int p = 0; p < RANK_HT_SZ; ++p) {
        int k = v->rk_key[slot];
        if (k < 0) return NUM_MERGES;
        if (k == key) return v->rk_val[slot];
        slot = (slot + 1) & RANK_HT_MASK;
    }
    return NUM_MERGES;
}

static int64_t train_bpe(WordTable *wt, BpeVocab *v) {
    static int p_stamp[PAIR_HT_SZ];
    static int p_key[PAIR_HT_SZ];
    static int p_cnt[PAIR_HT_SZ];
    static int active[PAIR_HT_SZ];
    memset(p_stamp, 0, sizeof(p_stamp));
    for (int i = 0; i < RANK_HT_SZ; ++i) {
        v->rk_key[i] = -1;
        v->rk_val[i] = NUM_MERGES;
    }
    v->n_merges = 0;
    int64_t total_train_merges = 0;

    for (int r = 0; r < NUM_MERGES; ++r) {
        int stamp = r + 1;
        int n_act = 0;
        for (int w = 0; w < wt->count; ++w) {
            int wlen = wt->len[w];
            if (wlen < 2) continue;
            int woff = wt->off[w];
            int wfreq = wt->freq[w];
            for (int j = 0; j + 1 < wlen; ++j) {
                int key = (wt->toks[woff + j] << 10) + wt->toks[woff + j + 1];
                uint64_t h = ((uint64_t)(uint32_t)key * 2654435761ULL) & 0xffffffffULL;
                int slot = (int)((h >> 18) & (uint64_t)PAIR_HT_MASK);
                for (int p = 0; p < PAIR_HT_SZ; ++p) {
                    if (p_stamp[slot] != stamp) {
                        p_stamp[slot] = stamp;
                        p_key[slot] = key;
                        p_cnt[slot] = wfreq;
                        active[n_act++] = slot;
                        break;
                    }
                    if (p_key[slot] == key) {
                        p_cnt[slot] += wfreq;
                        break;
                    }
                    slot = (slot + 1) & PAIR_HT_MASK;
                }
            }
        }
        int best_cnt = 1;
        int best_key = -1;
        for (int a = 0; a < n_act; ++a) {
            int s = active[a];
            int c = p_cnt[s];
            int k = p_key[s];
            if (c > best_cnt || (c == best_cnt && best_key >= 0 && k < best_key)) {
                best_cnt = c;
                best_key = k;
            }
        }
        if (best_key < 0) break;
        int bl = best_key >> 10;
        int br = best_key & 1023;
        int nid = BASE_VOCAB + r;
        v->m_left[r] = bl;
        v->m_right[r] = br;
        v->m_freq[r] = best_cnt;
        v->n_merges = r + 1;
        rk_insert(v, best_key, r);

        for (int w = 0; w < wt->count; ++w) {
            int wlen = wt->len[w];
            if (wlen < 2) continue;
            int woff = wt->off[w];
            int out_j = 0;
            int j = 0;
            while (j < wlen) {
                if (j + 1 < wlen && wt->toks[woff + j] == bl && wt->toks[woff + j + 1] == br) {
                    wt->toks[woff + out_j] = nid;
                    out_j += 1;
                    j += 2;
                } else {
                    wt->toks[woff + out_j] = wt->toks[woff + j];
                    out_j += 1;
                    j += 1;
                }
            }
            if (out_j < wlen) {
                total_train_merges += (int64_t)(wlen - out_j) * (int64_t)wt->freq[w];
                wt->len[w] = out_j;
            }
        }
    }
    return total_train_merges;
}

static int encode_chunk(const BpeVocab *v, const uint8_t *buf, int off, int len,
                        int *work, int64_t *out_merges) {
    for (int i = 0; i < len; ++i) work[i] = (int)buf[off + i];
    int wlen = len;
    while (wlen >= 2) {
        int best_rank = NUM_MERGES;
        for (int j = 0; j + 1 < wlen; ++j) {
            int rk = rk_lookup(v, work[j], work[j + 1]);
            if (rk < best_rank) best_rank = rk;
        }
        if (best_rank >= NUM_MERGES) break;
        int bl = v->m_left[best_rank];
        int br = v->m_right[best_rank];
        int nid = BASE_VOCAB + best_rank;
        int out_j = 0;
        int j = 0;
        while (j < wlen) {
            if (j + 1 < wlen && work[j] == bl && work[j + 1] == br) {
                work[out_j++] = nid;
                j += 2;
            } else {
                work[out_j++] = work[j++];
            }
        }
        *out_merges += (int64_t)(wlen - out_j);
        wlen = out_j;
    }
    return wlen;
}

static bool verify_roundtrip(const BpeVocab *v, const int *work, int wlen,
                             const uint8_t *buf, int off, int len) {
    int stk[MAX_WORK];
    int pos = 0;
    for (int i = 0; i < wlen; ++i) {
        int sp = 1;
        stk[0] = work[i];
        while (sp > 0) {
            int t = stk[--sp];
            if (t < BASE_VOCAB) {
                if (pos >= len || (int)buf[off + pos] != t) return false;
                pos += 1;
            } else {
                int r = t - BASE_VOCAB;
                stk[sp++] = v->m_right[r];
                stk[sp++] = v->m_left[r];
            }
        }
    }
    return pos == len;
}

static int parse_scale(int argc, char **argv) {
    if (argc <= 1 || argv[1][0] == '\0') return 1;
    int64_t acc = 0;
    for (const char *p = argv[1]; *p != '\0'; ++p) {
        int d = *p - '0';
        if (d < 0 || d > 9 || acc * 10 + d > 1000000) return 1;
        acc = acc * 10 + d;
    }
    return acc > 0 ? (int)acc : 1;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    int train_docs = 16 * scale;
    int encode_docs = 64 * scale;

    static WordTable wt;
    wt_init(&wt);
    uint8_t doc[DOC_BYTES];
    int offs[DOC_BYTES];
    int lens[DOC_BYTES];

    for (int d = 0; d < train_docs; ++d) {
        gen_doc(d, false, doc, DOC_BYTES);
        int n_chunks = pretokenize(doc, DOC_BYTES, offs, lens);
        for (int c = 0; c < n_chunks; ++c) {
            wt_add_chunk(&wt, doc, offs[c], lens[c]);
        }
    }

    static BpeVocab vocab;
    int64_t train_merges = train_bpe(&wt, &vocab);

    uint64_t fnv = 14695981039346656037ULL;
    for (int r = 0; r < vocab.n_merges; ++r) {
        fnv = fnv_u32(fnv, (uint32_t)vocab.m_left[r]);
        fnv = fnv_u32(fnv, (uint32_t)vocab.m_right[r]);
        fnv = fnv_u32(fnv, (uint32_t)vocab.m_freq[r]);
    }

    int64_t enc_bytes = (int64_t)encode_docs * (int64_t)DOC_BYTES;
    int64_t enc_chunks = 0;
    int64_t enc_tokens = 0;
    int64_t enc_merges = 0;
    int64_t tok_id_sum = 0;
    int64_t rt_ok = 0;
    int64_t rt_fail = 0;
    int work[MAX_WORK];

    for (int d = 0; d < encode_docs; ++d) {
        gen_doc(d, true, doc, DOC_BYTES);
        int n_chunks = pretokenize(doc, DOC_BYTES, offs, lens);
        enc_chunks += n_chunks;
        for (int c = 0; c < n_chunks; ++c) {
            int wlen = encode_chunk(&vocab, doc, offs[c], lens[c], work, &enc_merges);
            enc_tokens += wlen;
            for (int i = 0; i < wlen; ++i) {
                tok_id_sum += work[i];
                fnv = fnv_u32(fnv, (uint32_t)work[i]);
            }
            if (verify_roundtrip(&vocab, work, wlen, doc, offs[c], lens[c])) {
                rt_ok += 1;
            } else {
                rt_fail += 1;
            }
        }
    }

    free(wt.toks);

    printf("bpe_tokenizer_gpt4 scale=%d train_docs=%d encode_docs=%d merges=%d vocab_size=%d\n",
           scale, train_docs, encode_docs, vocab.n_merges, BASE_VOCAB + vocab.n_merges);
    printf("result unique_words=%d train_merges=%" PRId64 " enc_bytes=%" PRId64
           " enc_chunks=%" PRId64 " enc_tokens=%" PRId64 " enc_merges=%" PRId64
           " tok_id_sum=%" PRId64 " roundtrip_ok=%" PRId64 " roundtrip_fail=%" PRId64
           " fnv64=%016" PRIx64 "\n",
           wt.count, train_merges, enc_bytes, enc_chunks, enc_tokens, enc_merges,
           tok_id_sum, rt_ok, rt_fail, fnv);
    return 0;
}
