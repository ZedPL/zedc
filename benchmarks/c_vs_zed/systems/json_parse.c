#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum {
    NUM_RECORDS = 500,
    K_NULL = 0,
    K_FALSE = 1,
    K_TRUE = 2,
    K_NUM = 3,
    K_STR = 4,
    K_ARR = 5,
    K_OBJ = 6
};

static int64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (int64_t)ts.tv_sec * 1000000000LL + (int64_t)ts.tv_nsec;
}

static uint32_t fnv1a_step(uint32_t h, uint32_t v) {
    return (h ^ v) * 16777619u;
}

static uint32_t fnv1a_str(const char *s) {
    uint32_t h = 2166136261u;
    for (size_t i = 0; s[i] != '\0'; i++) {
        h = fnv1a_step(h, (uint32_t)(uint8_t)s[i]);
    }
    return h;
}

typedef struct {
    uint8_t *data;
    size_t len;
    size_t cap;
} ByteBuf;

static void bb_push(ByteBuf *b, uint8_t c) {
    if (b->len == b->cap) {
        b->cap = b->cap ? b->cap * 2 : 4096;
        b->data = (uint8_t *)realloc(b->data, b->cap);
    }
    b->data[b->len++] = c;
}

static void bb_push_str(ByteBuf *b, const char *s) {
    for (size_t i = 0; s[i] != '\0'; i++) {
        bb_push(b, (uint8_t)s[i]);
    }
}

static void bb_push_int(ByteBuf *b, int64_t v) {
    char tmp[32];
    int n = snprintf(tmp, sizeof(tmp), "%lld", (long long)v);
    for (int i = 0; i < n; i++) bb_push(b, (uint8_t)tmp[i]);
}

static void generate_json(ByteBuf *b, int num_records) {
    bb_push_str(b, "{\"service\":\"zedpl-telemetry\",\"version\":2,");
    bb_push_str(b, "\"escaped\":\"line1\\nline2\\t\\\"quoted\\\"\\\\path\\/\\u0041\\u005A\",");
    bb_push_str(b, "\"records\":[");
    int64_t seed = 987654321LL;
    for (int i = 0; i < num_records; i++) {
        if (i > 0) bb_push(b, ',');
        seed = (seed * 1103515245LL + 12345LL) % 2147483647LL;
        int active = (int)(seed % 2);
        seed = (seed * 1103515245LL + 12345LL) % 2147483647LL;
        int64_t score = (seed % 1200) - 100;
        seed = (seed * 1103515245LL + 12345LL) % 2147483647LL;
        int64_t frac = seed % 100;
        seed = (seed * 1103515245LL + 12345LL) % 2147483647LL;
        int64_t retries = seed % 6;

        bb_push_str(b, "{\"id\":");
        bb_push_int(b, i + 1);
        bb_push_str(b, ",\"active\":");
        bb_push_str(b, active ? "true" : "false");
        bb_push_str(b, ",\"score\":");
        bb_push_int(b, score);
        if (i % 3 == 0) {
            bb_push(b, '.');
            if (frac < 10) bb_push(b, '0');
            bb_push_int(b, frac);
        } else if (i % 5 == 0) {
            bb_push_str(b, "e+1");
        }
        bb_push_str(b, ",\"tag\":\"svc_");
        bb_push_int(b, i % 17);
        bb_push_str(b, "_\\u0041\",\"meta\":{\"region\":\"us-west\",\"retries\":");
        bb_push_int(b, retries);
        bb_push_str(b, ",\"note\":");
        if (i % 4 == 0) {
            bb_push_str(b, "null");
        } else {
            bb_push_str(b, "\"ok\\t\\\"v\\\"\"");
        }
        bb_push_str(b, "},\"metrics\":[");
        for (int m = 0; m < 4; m++) {
            if (m > 0) bb_push(b, ',');
            seed = (seed * 1103515245LL + 12345LL) % 2147483647LL;
            bb_push_int(b, (seed % 500) - 50);
        }
        bb_push_str(b, "]}");
    }
    bb_push_str(b, "]}");
}

typedef struct {
    int *kinds;
    int64_t *vals;
    uint32_t *hashes;
    int *depths;
    int *parents;
    uint32_t *key_hashes;
    int len;
    int cap;
} Arena;

static int arena_add(Arena *a, int kind, int64_t val, uint32_t h, int depth, int parent, uint32_t kh) {
    if (a->len == a->cap) {
        a->cap = a->cap ? a->cap * 2 : 4096;
        a->kinds = (int *)realloc(a->kinds, (size_t)a->cap * sizeof(int));
        a->vals = (int64_t *)realloc(a->vals, (size_t)a->cap * sizeof(int64_t));
        a->hashes = (uint32_t *)realloc(a->hashes, (size_t)a->cap * sizeof(uint32_t));
        a->depths = (int *)realloc(a->depths, (size_t)a->cap * sizeof(int));
        a->parents = (int *)realloc(a->parents, (size_t)a->cap * sizeof(int));
        a->key_hashes = (uint32_t *)realloc(a->key_hashes, (size_t)a->cap * sizeof(uint32_t));
    }
    int idx = a->len++;
    a->kinds[idx] = kind;
    a->vals[idx] = val;
    a->hashes[idx] = h;
    a->depths[idx] = depth;
    a->parents[idx] = parent;
    a->key_hashes[idx] = kh;
    return idx;
}

static size_t skip_ws(const uint8_t *s, size_t n, size_t p) {
    while (p < n) {
        uint8_t c = s[p];
        if (c == ' ' || c == '\t' || c == '\n' || c == '\r') p++;
        else break;
    }
    return p;
}

static int hex_val(uint8_t c) {
    if (c >= '0' && c <= '9') return (int)(c - '0');
    if (c >= 'a' && c <= 'f') return (int)(c - 'a' + 10);
    if (c >= 'A' && c <= 'F') return (int)(c - 'A' + 10);
    return -1;
}

static int parse_string(const uint8_t *s, size_t n, size_t *pos, int64_t *out_len, uint32_t *out_h) {
    size_t p = *pos;
    if (p >= n || s[p] != '"') return 1;
    p++;
    uint32_t h = 2166136261u;
    int64_t dlen = 0;
    while (p < n) {
        uint8_t c = s[p++];
        if (c == '"') {
            *pos = p;
            *out_len = dlen;
            *out_h = h;
            return 0;
        }
        if (c < 0x20) return 1;
        if (c == '\\') {
            if (p >= n) return 1;
            uint8_t e = s[p++];
            uint32_t ch = 0;
            if (e == '"') ch = '"';
            else if (e == '\\') ch = '\\';
            else if (e == '/') ch = '/';
            else if (e == 'b') ch = 8;
            else if (e == 'f') ch = 12;
            else if (e == 'n') ch = 10;
            else if (e == 'r') ch = 13;
            else if (e == 't') ch = 9;
            else if (e == 'u') {
                if (p + 4 > n) return 1;
                int h0 = hex_val(s[p]);
                int h1 = hex_val(s[p + 1]);
                int h2 = hex_val(s[p + 2]);
                int h3 = hex_val(s[p + 3]);
                if (h0 < 0 || h1 < 0 || h2 < 0 || h3 < 0) return 1;
                ch = (uint32_t)((h0 << 12) | (h1 << 8) | (h2 << 4) | h3);
                p += 4;
            } else {
                return 1;
            }
            h = fnv1a_step(h, ch & 255u);
            dlen++;
        } else {
            h = fnv1a_step(h, (uint32_t)c);
            dlen++;
        }
    }
    return 1;
}

static int parse_number(const uint8_t *s, size_t n, size_t *pos, int64_t *out_val, uint32_t *out_h) {
    size_t p = *pos;
    uint32_t h = 2166136261u;
    int neg = 0;
    if (p < n && s[p] == '-') {
        neg = 1;
        h = fnv1a_step(h, '-');
        p++;
    }
    if (p >= n) return 1;
    int64_t iv = 0;
    if (s[p] == '0') {
        h = fnv1a_step(h, '0');
        p++;
    } else if (s[p] >= '1' && s[p] <= '9') {
        while (p < n && s[p] >= '0' && s[p] <= '9') {
            iv = iv * 10 + (int64_t)(s[p] - '0');
            h = fnv1a_step(h, s[p]);
            p++;
        }
    } else {
        return 1;
    }
    if (p < n && s[p] == '.') {
        h = fnv1a_step(h, '.');
        p++;
        if (p >= n || s[p] < '0' || s[p] > '9') return 1;
        while (p < n && s[p] >= '0' && s[p] <= '9') {
            h = fnv1a_step(h, s[p]);
            p++;
        }
    }
    if (p < n && (s[p] == 'e' || s[p] == 'E')) {
        h = fnv1a_step(h, s[p]);
        p++;
        if (p < n && (s[p] == '+' || s[p] == '-')) {
            h = fnv1a_step(h, s[p]);
            p++;
        }
        if (p >= n || s[p] < '0' || s[p] > '9') return 1;
        while (p < n && s[p] >= '0' && s[p] <= '9') {
            h = fnv1a_step(h, s[p]);
            p++;
        }
    }
    *pos = p;
    *out_val = neg ? -iv : iv;
    *out_h = h;
    return 0;
}

static int parse_json(const uint8_t *s, size_t n, Arena *a) {
    int st_node[256];
    int st_kind[256];
    int st_state[256]; /* 0=start, 1=after_val, 2=expect_val_after_colon */
    uint32_t st_key[256];
    int sp = 0;
    size_t p = skip_ws(s, n, 0);
    int have_root = 0;

    while (1) {
        p = skip_ws(s, n, p);
        if (sp > 0 && st_state[sp - 1] == 1) {
            uint8_t close_ch = (st_kind[sp - 1] == K_ARR) ? ']' : '}';
            if (p >= n) return 1;
            if (s[p] == close_ch) {
                p++;
                sp--;
                if (sp == 0) break;
                st_state[sp - 1] = 1;
                continue;
            }
            if (s[p] != ',') return 1;
            p = skip_ws(s, n, p + 1);
            if (st_kind[sp - 1] == K_OBJ) {
                int64_t klen = 0;
                uint32_t kh = 0;
                if (parse_string(s, n, &p, &klen, &kh) != 0) return 1;
                p = skip_ws(s, n, p);
                if (p >= n || s[p] != ':') return 1;
                p = skip_ws(s, n, p + 1);
                st_key[sp - 1] = kh;
                st_state[sp - 1] = 2;
            }
        } else if (sp > 0 && st_state[sp - 1] == 0) {
            uint8_t close_ch = (st_kind[sp - 1] == K_ARR) ? ']' : '}';
            if (p >= n) return 1;
            if (s[p] == close_ch) {
                p++;
                sp--;
                if (sp == 0) break;
                st_state[sp - 1] = 1;
                continue;
            }
            if (st_kind[sp - 1] == K_OBJ) {
                int64_t klen = 0;
                uint32_t kh = 0;
                if (parse_string(s, n, &p, &klen, &kh) != 0) return 1;
                p = skip_ws(s, n, p);
                if (p >= n || s[p] != ':') return 1;
                p = skip_ws(s, n, p + 1);
                st_key[sp - 1] = kh;
                st_state[sp - 1] = 2;
            }
        }

        if (p >= n) return 1;
        int parent = (sp > 0) ? st_node[sp - 1] : -1;
        uint32_t kh = (sp > 0 && st_kind[sp - 1] == K_OBJ) ? st_key[sp - 1] : 0u;
        int depth = sp;
        uint8_t c = s[p];

        if (c == '{' || c == '[') {
            int kind = (c == '{') ? K_OBJ : K_ARR;
            int idx = arena_add(a, kind, 0, 0u, depth, parent, kh);
            if (parent >= 0) a->vals[parent]++;
            have_root = 1;
            if (sp >= 256) return 1;
            st_node[sp] = idx;
            st_kind[sp] = kind;
            st_state[sp] = 0;
            st_key[sp] = 0u;
            sp++;
            p++;
            continue;
        }

        if (c == '"') {
            int64_t slen = 0;
            uint32_t sh = 0;
            if (parse_string(s, n, &p, &slen, &sh) != 0) return 1;
            arena_add(a, K_STR, slen, sh, depth, parent, kh);
        } else if (c == 't') {
            if (p + 4 > n || memcmp(s + p, "true", 4) != 0) return 1;
            p += 4;
            arena_add(a, K_TRUE, 1, 1u, depth, parent, kh);
        } else if (c == 'f') {
            if (p + 5 > n || memcmp(s + p, "false", 5) != 0) return 1;
            p += 5;
            arena_add(a, K_FALSE, 0, 2u, depth, parent, kh);
        } else if (c == 'n') {
            if (p + 4 > n || memcmp(s + p, "null", 4) != 0) return 1;
            p += 4;
            arena_add(a, K_NULL, 0, 3u, depth, parent, kh);
        } else {
            int64_t nv = 0;
            uint32_t nh = 0;
            if (parse_number(s, n, &p, &nv, &nh) != 0) return 1;
            arena_add(a, K_NUM, nv, nh, depth, parent, kh);
        }

        if (parent >= 0) a->vals[parent]++;
        have_root = 1;
        if (sp == 0) break;
        st_state[sp - 1] = 1;
    }

    p = skip_ws(s, n, p);
    return (have_root && p == n) ? 0 : 1;
}

int main(int argc, char **argv) {
    int nrec = NUM_RECORDS;
    if (argc > 1) { int v = atoi(argv[1]); if (v > 0) nrec = v; }
    ByteBuf jb = {NULL, 0, 0};
    Arena a = {NULL, NULL, NULL, NULL, NULL, NULL, 0, 0};

    int64_t t0 = now_ns();
    generate_json(&jb, nrec);
    int err = parse_json(jb.data, jb.len, &a);

    int obj_c = 0, arr_c = 0, str_c = 0, num_c = 0, bool_c = 0, null_c = 0, max_d = 0;
    int64_t num_sum = 0, str_bytes = 0;
    uint32_t cksum = 2166136261u;

    uint32_t kh_id = fnv1a_str("id");
    uint32_t kh_active = fnv1a_str("active");
    uint32_t kh_score = fnv1a_str("score");

    int *rec_active = (int *)calloc((size_t)(a.len + 1), sizeof(int));
    int64_t *rec_score = (int64_t *)calloc((size_t)(a.len + 1), sizeof(int64_t));
    int64_t *rec_id = (int64_t *)calloc((size_t)(a.len + 1), sizeof(int64_t));
    int *rec_has_score = (int *)calloc((size_t)(a.len + 1), sizeof(int));

    for (int i = 0; i < a.len; i++) {
        int k = a.kinds[i];
        int d = a.depths[i];
        if (d > max_d) max_d = d;
        if (k == K_OBJ) obj_c++;
        else if (k == K_ARR) arr_c++;
        else if (k == K_STR) { str_c++; str_bytes += a.vals[i]; }
        else if (k == K_NUM) { num_c++; num_sum += a.vals[i]; }
        else if (k == K_TRUE || k == K_FALSE) bool_c++;
        else null_c++;

        cksum = fnv1a_step(cksum, (uint32_t)k);
        cksum = fnv1a_step(cksum, (uint32_t)(a.vals[i] & 0xFFFFFFFFLL));
        cksum = fnv1a_step(cksum, a.hashes[i]);
        cksum = fnv1a_step(cksum, (uint32_t)d);
        cksum = fnv1a_step(cksum, a.key_hashes[i]);

        int par = a.parents[i];
        if (par >= 0) {
            if (a.key_hashes[i] == kh_active && k == K_TRUE) rec_active[par] = 1;
            if (a.key_hashes[i] == kh_score && k == K_NUM) {
                rec_score[par] = a.vals[i];
                rec_has_score[par] = 1;
            }
            if (a.key_hashes[i] == kh_id && k == K_NUM) rec_id[par] = a.vals[i];
        }
    }

    int q_matches = 0;
    int64_t q_sum = 0;
    for (int i = 0; i < a.len; i++) {
        if (a.kinds[i] == K_OBJ && rec_active[i] && rec_has_score[i] && rec_score[i] >= 500) {
            q_matches++;
            q_sum += rec_id[i] + rec_score[i];
        }
    }
    int64_t t1 = now_ns();

    printf("bench=json_parse err=%d bytes=%zu nodes=%d objs=%d arrs=%d strs=%d nums=%d bools=%d nulls=%d\n",
           err, jb.len, a.len, obj_c, arr_c, str_c, num_c, bool_c, null_c);
    printf("stats max_depth=%d num_sum=%lld str_bytes=%lld query_matches=%d query_sum=%lld checksum=%u\n",
           max_d, (long long)num_sum, (long long)str_bytes, q_matches, (long long)q_sum, cksum);
    fprintf(stderr, "elapsed_ns=%lld\n", (long long)(t1 - t0));

    free(rec_active);
    free(rec_score);
    free(rec_id);
    free(rec_has_score);
    free(a.kinds);
    free(a.vals);
    free(a.hashes);
    free(a.depths);
    free(a.parents);
    free(a.key_hashes);
    free(jb.data);
    return err;
}
