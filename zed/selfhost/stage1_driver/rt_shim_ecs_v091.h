/* Runtime C99 primitives for @min_aws ECS pillars:
 *  1. Packed unboxed `[f32]` arrays (`S1_ARR_AUX_PACKED_F32`, 4 bytes/elem, 0 per-element RC)
 *  2. Flat `@unboxed` inline value-struct arrays (`S1_ARR_AUX_UNBOXED`, contiguous int64_t words, 0 boxes)
 *  3. Auto swap-out / RC==1 preservation (`s1_arr_take_slot`, `s1_arr_put_slot`, `s1_arr_restore_slot`)
 *  4. Zero-copy `@borrowed` read-only FFI slice views (`s1_bytes_borrowed_*`, `s1_arr_borrowed_*`)
 *
 * Self-contained C99 header designed to be `#include`d inside `rt_shim.c` right after
 * `S1Arr`, `S1Str`, Perceus RC helpers, and flat-array helpers.
 * Preserves exact `sizeof(S1Arr) == 24` ABI and deterministic `g_s1_live_objects == 0` accounting.
 */
#ifndef S1_RT_SHIM_ECS_V091_H
#define S1_RT_SHIM_ECS_V091_H

/* Linkage qualifier for exported ECS runtime entrypoints:
 * - Default (`static inline`) when included standalone as a header-only utility.
 * - Defined empty by `rt_shim.c` so `rt_shim.o` directly exports all public symbols. */
#ifndef S1_ECS_V091_API
#define S1_ECS_V091_API static inline
#endif

/* Compile-time ABI & layout invariants (zero ABI breakage). */
typedef char s1_ecs_v091_arr_size_check[(sizeof(S1Arr) == 24u) ? 1 : -1];
typedef char s1_ecs_v091_hdr_size_check[(sizeof(S1RcHdr) == 16u) ? 1 : -1];
typedef char s1_ecs_v091_f32_size_check[(sizeof(float) == 4u) ? 1 : -1];

/* Unused aux bits in `S1_KIND_ARR` (`aux12` bits 7 & 8; bits 9..11 are WIDE_TRIE/SHARED_COW/FLAT). */
#ifndef S1_ARR_AUX_PACKED_F32
#define S1_ARR_AUX_PACKED_F32   0x080u  /* aux bit 7 (meta bit 10 = 1024): packed 4-byte float32 buffer */
#define S1_ARR_META_PACKED_F32  ((uint64_t)S1_ARR_AUX_PACKED_F32 << 3)
#endif

#ifndef S1_ARR_AUX_UNBOXED
#define S1_ARR_AUX_UNBOXED      0x100u  /* aux bit 8 (meta bit 11 = 2048): flat inline @unboxed structs */
#define S1_ARR_META_UNBOXED     ((uint64_t)S1_ARR_AUX_UNBOXED << 3)
#endif

typedef char s1_ecs_v091_aux_disjoint_check[
    ((S1_ARR_AUX_PACKED_F32 & (S1_ARR_AUX_WIDE_TRIE | S1_ARR_AUX_SHARED_COW | S1_ARR_AUX_FLAT | 0x3Fu)) == 0u &&
     (S1_ARR_AUX_UNBOXED    & (S1_ARR_AUX_WIDE_TRIE | S1_ARR_AUX_SHARED_COW | S1_ARR_AUX_FLAT | 0x3Fu)) == 0u &&
     (S1_ARR_AUX_PACKED_F32 & S1_ARR_AUX_UNBOXED) == 0u) ? 1 : -1
];

/* =========================================================================
 * Pillar 1: Packed Unboxed `[f32]` Arrays (4 bytes/elem, 0 per-element RC)
 * ========================================================================= */

static inline float s1_f32_from_u32_bits(uint32_t u) {
    float f = 0.0f;
    memcpy(&f, &u, sizeof(f));
    return f;
}

static inline uint32_t s1_f32_to_u32_bits(float f) {
    uint32_t u = 0u;
    memcpy(&u, &f, sizeof(u));
    return u;
}

static inline float *s1_arr_f32_buf(S1Arr *a) {
    return (float *)(void *)a->u.f.data;
}

static inline const float *s1_arr_f32_cbuf(const S1Arr *a) {
    return (const float *)(const void *)a->u.f.data;
}

static inline int s1_arr_is_packed_f32(const S1Arr *a) {
    return a != NULL && (s1_chdr(a)->meta & S1_ARR_META_PACKED_F32) != 0u;
}

static inline float *s1_f32_raw_alloc(int64_t cap) {
    if (cap <= 0) return NULL;
    if ((uint64_t)cap > SIZE_MAX / sizeof(float)) abort();
    float *p = (float *)malloc((size_t)cap * sizeof(float));
    if (p == NULL) abort();
    g_s1_alloc_bytes += (int64_t)((size_t)cap * sizeof(float));
    return p;
}

static inline S1Arr *s1_arr_f32_alloc_hdr(int64_t len, int64_t cap, float *fdata) {
    S1Arr *a = (S1Arr *)s1_slab_alloc_cls(
        (uint32_t)(sizeof(S1Arr) / 8u),
        s1_meta_pack(S1_KIND_ARR, S1_ARR_AUX_PACKED_F32, 0u));
    a->len = len;
    a->u.f.cap = cap;
    a->u.f.data = (int64_t *)(void *)fdata;
    return a;
}

/* Allocate an empty packed `[f32]` array with capacity for `cap` floats (`4 * cap` bytes). */
S1_ECS_V091_API int64_t s1_arr_f32_new(int64_t cap) {
    if (cap < 0) cap = 0;
    float *fdata = s1_f32_raw_alloc(cap);
    S1Arr *a = s1_arr_f32_alloc_hdr(0, cap, fdata);
    return (int64_t)(uintptr_t)a;
}

/* Convert `n` IEEE-754 `f64` bit words into a tightly packed `[f32]` array (`4 * n` bytes). */
S1_ECS_V091_API int64_t s1_arr_f32_from_f64_words(const int64_t *ws, int64_t n) {
    if (n <= 0) return s1_arr_f32_new(0);
    float *fdata = s1_f32_raw_alloc(n);
    for (int64_t i = 0; i < n; ++i) {
        fdata[i] = (float)s1_f64_from_bits(ws[i]);
    }
    S1Arr *a = s1_arr_f32_alloc_hdr(n, n, fdata);
    return (int64_t)(uintptr_t)a;
}

/* Release a packed `[f32]` array: single `free()` for the `float *` buffer, 0 per-element RC. */
S1_ECS_V091_API void s1_arr_f32_drop(int64_t arr_p) {
    if (arr_p == 0) return;
    S1Arr *a = (S1Arr *)(uintptr_t)arr_p;
    s1_strict_check_kind(arr_p, S1_KIND_ARR, "s1_arr_f32_drop");
    if (__builtin_expect(!s1_arr_is_packed_f32(a), 0)) {
        if (s1_rt_strict_on()) {
            s1_strict_trap("s1_arr_f32_drop", "expected S1_ARR_AUX_PACKED_F32", (uintptr_t)arr_p, s1_chdr(a)->meta);
        }
        s1_rt_fatal("s1_arr_f32_drop", "expected S1_ARR_AUX_PACKED_F32 array");
    }
    S1RcHdr *h = s1_hdr(a);
    if (__builtin_expect(h->rc == S1_RC_IMMORTAL, 0)) return;
    if (__builtin_expect(h->rc > 1u, 0)) {
        h->rc -= 1u;
        return;
    }
    float *fdata = s1_arr_f32_buf(a);
    if (fdata != NULL) {
        if (__builtin_expect(g_s1_rt_strict == 1, 0) && a->u.f.cap > 0) {
            memset(fdata, 0xDD, (size_t)a->u.f.cap * sizeof(float));
        }
        free(fdata);
        a->u.f.data = NULL;
        a->u.f.cap = 0;
    }
    s1_rc_free_node_cls(a, (uint32_t)(sizeof(S1Arr) / 8u));
}

/* Read raw zero-extended uint32 IEEE-754 float32 bits at `idx` (returns 0 if OOB or wrong array kind). */
S1_ECS_V091_API int64_t s1_arr_f32_get_bits(int64_t arr_p, int64_t idx) {
    if (__builtin_expect(arr_p == 0, 0)) return 0;
    const S1Arr *a = (const S1Arr *)(uintptr_t)arr_p;
    if (__builtin_expect(!s1_arr_is_packed_f32(a) || (uint64_t)idx >= (uint64_t)a->len, 0)) return 0;
    return (int64_t)(uint64_t)s1_f32_to_u32_bits(s1_arr_f32_cbuf(a)[idx]);
}

/* Read `f32` element widened to canonical IEEE-754 `f64` bits (returns 0.0 bits if OOB or wrong array kind). */
S1_ECS_V091_API int64_t s1_arr_f32_get_f64_bits(int64_t arr_p, int64_t idx) {
    if (__builtin_expect(arr_p == 0, 0)) return 0;
    const S1Arr *a = (const S1Arr *)(uintptr_t)arr_p;
    if (__builtin_expect(!s1_arr_is_packed_f32(a) || (uint64_t)idx >= (uint64_t)a->len, 0)) return 0;
    return s1_f64_to_bits((double)s1_arr_f32_cbuf(a)[idx]);
}

/* Bounds-checked read returning `S1Word{0, u32_bits}` or `S1Word{oob_tag, 0}`. */
S1_ECS_V091_API S1Word s1_arr_f32_get_checked_bits(int64_t arr_p, int64_t idx, int64_t oob_tag) {
    if (__builtin_expect(arr_p != 0, 1)) {
        const S1Arr *a = (const S1Arr *)(uintptr_t)arr_p;
        if (__builtin_expect(s1_arr_is_packed_f32(a) && (uint64_t)idx < (uint64_t)a->len, 1)) {
            S1Word w = {0, (int64_t)(uint64_t)s1_f32_to_u32_bits(s1_arr_f32_cbuf(a)[idx])};
            return w;
        }
    }
    S1Word oob = {oob_tag, 0};
    return oob;
}

/* Set `f32` element from low-32-bit IEEE-754 float32 `bits`.
 * Ownership: `arr_p` OWNED; in-place when `rc == 1`, CoW clone when `rc > 1`. */
S1_ECS_V091_API S1Word s1_arr_f32_set_bits(int64_t arr_p, int64_t idx, int64_t bits, int64_t oob_tag) {
    if (__builtin_expect(arr_p == 0, 0)) {
        S1Word oob = {oob_tag, 0};
        return oob;
    }
    S1Arr *a = (S1Arr *)(uintptr_t)arr_p;
    s1_strict_check_kind(arr_p, S1_KIND_ARR, "s1_arr_f32_set_bits");
    if (__builtin_expect(!s1_arr_is_packed_f32(a), 0)) {
        s1_rc_drop(arr_p);
        S1Word oob = {oob_tag, 0};
        return oob;
    }
    if (__builtin_expect((uint64_t)idx >= (uint64_t)a->len, 0)) {
        s1_arr_f32_drop(arr_p);
        S1Word oob = {oob_tag, 0};
        return oob;
    }
    float fv = s1_f32_from_u32_bits((uint32_t)(uint64_t)bits);
    S1RcHdr *h = s1_hdr(a);
    if (__builtin_expect(h->rc == 1u, 1)) {
        s1_arr_f32_buf(a)[idx] = fv;
        S1Word ok = {0, arr_p};
        return ok;
    }
    int64_t len = a->len;
    float *nd = s1_f32_raw_alloc(len);
    memcpy(nd, s1_arr_f32_cbuf(a), (size_t)len * sizeof(float));
    nd[idx] = fv;
    S1Arr *na = s1_arr_f32_alloc_hdr(len, len, nd);
    s1_arr_f32_drop(arr_p);
    S1Word ok = {0, (int64_t)(uintptr_t)na};
    return ok;
}

/* Convenience wrapper accepting IEEE-754 `f64` bits and narrowing to `float`. */
S1_ECS_V091_API S1Word s1_arr_f32_set_f64_bits(int64_t arr_p, int64_t idx, int64_t f64_bits, int64_t oob_tag) {
    float fv = (float)s1_f64_from_bits(f64_bits);
    return s1_arr_f32_set_bits(arr_p, idx, (int64_t)(uint64_t)s1_f32_to_u32_bits(fv), oob_tag);
}

/* Push low-32-bit IEEE-754 float32 `bits` onto a packed `[f32]` array.
 * Ownership: `arr_p` OWNED; in-place when `rc == 1`, CoW clone when `rc > 1`. */
S1_ECS_V091_API int64_t s1_arr_f32_push_bits(int64_t arr_p, int64_t bits) {
    float fv = s1_f32_from_u32_bits((uint32_t)(uint64_t)bits);
    if (__builtin_expect(arr_p == 0, 0)) {
        arr_p = s1_arr_f32_new(8);
    }
    S1Arr *a = (S1Arr *)(uintptr_t)arr_p;
    s1_strict_check_kind(arr_p, S1_KIND_ARR, "s1_arr_f32_push_bits");
    if (__builtin_expect(!s1_arr_is_packed_f32(a), 0)) {
        s1_rt_fatal("s1_arr_f32_push_bits", "expected S1_ARR_AUX_PACKED_F32 array");
    }
    S1RcHdr *h = s1_hdr(a);
    int64_t len = a->len;
    if (__builtin_expect(h->rc == 1u, 1)) {
        if (__builtin_expect(len >= a->u.f.cap, 0)) {
            int64_t old_cap = a->u.f.cap;
            int64_t new_cap = old_cap > 0 ? old_cap * 2 : 8;
            if (new_cap <= len) new_cap = s1_arr_next_cap(len + 1);
            if ((uint64_t)new_cap > SIZE_MAX / sizeof(float)) abort();
            float *nd = (float *)realloc(s1_arr_f32_buf(a), (size_t)new_cap * sizeof(float));
            if (nd == NULL) abort();
            g_s1_alloc_bytes += (int64_t)((size_t)(new_cap - old_cap) * sizeof(float));
            a->u.f.data = (int64_t *)(void *)nd;
            a->u.f.cap = new_cap;
        }
        s1_arr_f32_buf(a)[len] = fv;
        a->len = len + 1;
        return arr_p;
    }
    int64_t new_cap = (len + 1 > a->u.f.cap) ? s1_arr_next_cap(len + 1) : a->u.f.cap;
    if (new_cap < 8) new_cap = 8;
    float *nd = s1_f32_raw_alloc(new_cap);
    if (len > 0 && a->u.f.data != NULL) {
        memcpy(nd, s1_arr_f32_cbuf(a), (size_t)len * sizeof(float));
    }
    nd[len] = fv;
    S1Arr *na = s1_arr_f32_alloc_hdr(len + 1, new_cap, nd);
    s1_arr_f32_drop(arr_p);
    return (int64_t)(uintptr_t)na;
}

S1_ECS_V091_API int64_t s1_arr_f32_push_f64_bits(int64_t arr_p, int64_t f64_bits) {
    float fv = (float)s1_f64_from_bits(f64_bits);
    return s1_arr_f32_push_bits(arr_p, (int64_t)(uint64_t)s1_f32_to_u32_bits(fv));
}

/* Exact backing buffer size in bytes (`4 * cap`, `4 bytes/elem` when tightly sized). */
S1_ECS_V091_API int64_t s1_arr_f32_backing_bytes(int64_t arr_p) {
    if (arr_p == 0) return 0;
    const S1Arr *a = (const S1Arr *)(uintptr_t)arr_p;
    if (!s1_arr_is_packed_f32(a)) return 0;
    return a->u.f.cap * (int64_t)sizeof(float);
}

/* =========================================================================
 * Pillar 2: Flat `@unboxed` Inline Value-Struct Arrays (0 per-element boxes)
 * ========================================================================= */

static inline int s1_arr_is_unboxed(const S1Arr *a) {
    return a != NULL && (s1_chdr(a)->meta & S1_ARR_META_UNBOXED) != 0u;
}

static inline int64_t s1_arr_unboxed_elem_words(const S1Arr *a) {
    return (int64_t)s1_hdr_hi48(s1_chdr(a));
}

static inline S1Arr *s1_arr_unboxed_alloc_hdr(int64_t elem_words, int64_t len, int64_t cap_words, int64_t *data) {
    uint64_t meta = s1_meta_pack(
        S1_KIND_ARR,
        S1_ARR_AUX_FLAT | S1_ARR_AUX_UNBOXED,
        (uint64_t)elem_words);
    S1Arr *a = (S1Arr *)s1_slab_alloc_cls((uint32_t)(sizeof(S1Arr) / 8u), meta);
    a->len = len;
    a->u.f.cap = cap_words;
    a->u.f.data = data;
    return a;
}

/* Allocate a flat `@unboxed` value-struct array with `elem_words` int64 fields/elem and initial `cap` elements.
 * `a->u.f.cap` stores power-of-two word capacity so both `s1_arr_unboxed_drop` and `s1_rc_drop` free cleanly. */
S1_ECS_V091_API int64_t s1_arr_unboxed_new(int64_t elem_words, int64_t cap) {
    if (elem_words <= 0 || elem_words > 65535) abort();
    if (cap < 0) cap = 0;
    int64_t cap_words = 0;
    int64_t *data = NULL;
    if (cap > 0) {
        if ((uint64_t)cap > (SIZE_MAX / sizeof(int64_t)) / (uint64_t)elem_words) abort();
        int64_t min_words = cap * elem_words;
        cap_words = s1_arr_next_cap(min_words);
        data = s1_flat_buf_alloc(cap_words);
    }
    S1Arr *a = s1_arr_unboxed_alloc_hdr(elem_words, 0, cap_words, data);
    return (int64_t)(uintptr_t)a;
}

S1_ECS_V091_API void s1_arr_unboxed_drop(int64_t arr_p) {
    s1_rc_drop(arr_p);
}

/* Push an inline `elem_words`-word struct onto a flat `@unboxed` array.
 * Ownership: `arr_p` OWNED (and BigInt handles inside `fields` OWNED); in-place when `rc == 1`, CoW clone when `rc > 1`. */
S1_ECS_V091_API int64_t s1_arr_unboxed_push_n(int64_t arr_p, int64_t elem_words, const int64_t *fields) {
    if (elem_words <= 0 || elem_words > 65535 || fields == NULL) abort();
    if (__builtin_expect(arr_p == 0, 0)) {
        arr_p = s1_arr_unboxed_new(elem_words, 4);
    }
    S1Arr *a = (S1Arr *)(uintptr_t)arr_p;
    s1_strict_check_kind(arr_p, S1_KIND_ARR, "s1_arr_unboxed_push_n");
    if (__builtin_expect(!s1_arr_is_unboxed(a) || s1_arr_unboxed_elem_words(a) != elem_words, 0)) {
        s1_rt_fatal("s1_arr_unboxed_push_n", "elem_words mismatch or non-unboxed array");
    }
    S1RcHdr *h = s1_hdr(a);
    int64_t len = a->len;
    if ((uint64_t)(len + 1) > (SIZE_MAX / sizeof(int64_t)) / (uint64_t)elem_words) abort();
    int64_t cur_words = len * elem_words;
    int64_t need_words = cur_words + elem_words;
    if (__builtin_expect(h->rc == 1u, 1)) {
        if (__builtin_expect(need_words > a->u.f.cap, 0)) {
            int64_t old_cap = a->u.f.cap;
            int64_t new_cap = s1_arr_next_cap(need_words);
            int64_t *nd = s1_flat_buf_alloc(new_cap);
            if (cur_words > 0 && a->u.f.data != NULL) {
                memcpy(nd, a->u.f.data, (size_t)cur_words * sizeof(int64_t));
            }
            if (a->u.f.data != NULL) {
                s1_flat_buf_free(a->u.f.data, old_cap);
            }
            a->u.f.data = nd;
            a->u.f.cap = new_cap;
        }
        memcpy(a->u.f.data + cur_words, fields, (size_t)elem_words * sizeof(int64_t));
        a->len = len + 1;
        return arr_p;
    }
    int64_t new_cap = (need_words > a->u.f.cap) ? s1_arr_next_cap(need_words) : a->u.f.cap;
    if (new_cap < 4) new_cap = s1_arr_next_cap(need_words);
    int64_t *nd = s1_flat_buf_alloc(new_cap);
    if (cur_words > 0 && a->u.f.data != NULL) {
        memcpy(nd, a->u.f.data, (size_t)cur_words * sizeof(int64_t));
        if (__builtin_expect(g_s1_bigint_active != 0, 0)) {
            for (int64_t i = 0; i < cur_words; ++i) s1_int_dup(nd[i]);
        }
    }
    memcpy(nd + cur_words, fields, (size_t)elem_words * sizeof(int64_t));
    S1Arr *na = s1_arr_unboxed_alloc_hdr(elem_words, len + 1, new_cap, nd);
    s1_rc_drop(arr_p);
    return (int64_t)(uintptr_t)na;
}

/* Read field `field_off` of element `idx` from a flat `@unboxed` array (O(1)). */
S1_ECS_V091_API S1Word s1_arr_unboxed_get_field(
    int64_t arr_p,
    int64_t idx,
    int64_t elem_words,
    int64_t field_off,
    int64_t oob_tag
) {
    if (__builtin_expect(arr_p != 0 && elem_words > 0, 1)) {
        const S1Arr *a = (const S1Arr *)(uintptr_t)arr_p;
        if (__builtin_expect(
                s1_arr_is_unboxed(a) &&
                s1_arr_unboxed_elem_words(a) == elem_words &&
                (uint64_t)idx < (uint64_t)a->len &&
                (uint64_t)field_off < (uint64_t)elem_words,
                1)) {
            int64_t v = a->u.f.data[idx * elem_words + field_off];
            if (__builtin_expect(g_s1_bigint_active != 0, 0)) s1_int_dup(v);
            S1Word ok = {0, v};
            return ok;
        }
    }
    S1Word oob = {oob_tag, 0};
    return oob;
}

/* Write field `field_off` of element `idx` in a flat `@unboxed` array.
 * Ownership: `arr_p` OWNED (and `val` if BigInt OWNED); in-place when `rc == 1`, CoW clone when `rc > 1`. */
S1_ECS_V091_API S1Word s1_arr_unboxed_set_field(
    int64_t arr_p,
    int64_t idx,
    int64_t elem_words,
    int64_t field_off,
    int64_t val,
    int64_t oob_tag
) {
    if (__builtin_expect(arr_p == 0 || elem_words <= 0, 0)) {
        if (g_s1_bigint_active != 0) s1_int_drop(val);
        if (arr_p != 0) s1_rc_drop(arr_p);
        S1Word oob = {oob_tag, 0};
        return oob;
    }
    S1Arr *a = (S1Arr *)(uintptr_t)arr_p;
    s1_strict_check_kind(arr_p, S1_KIND_ARR, "s1_arr_unboxed_set_field");
    if (__builtin_expect(
            !s1_arr_is_unboxed(a) ||
            s1_arr_unboxed_elem_words(a) != elem_words ||
            (uint64_t)idx >= (uint64_t)a->len ||
            (uint64_t)field_off >= (uint64_t)elem_words,
            0)) {
        if (g_s1_bigint_active != 0) s1_int_drop(val);
        s1_rc_drop(arr_p);
        S1Word oob = {oob_tag, 0};
        return oob;
    }
    S1RcHdr *h = s1_hdr(a);
    int64_t slot = idx * elem_words + field_off;
    if (__builtin_expect(h->rc == 1u, 1)) {
        if (__builtin_expect(g_s1_bigint_active != 0, 0)) s1_int_drop(a->u.f.data[slot]);
        a->u.f.data[slot] = val;
        S1Word ok = {0, arr_p};
        return ok;
    }
    int64_t total_words = a->len * elem_words;
    int64_t new_cap = s1_arr_next_cap(total_words);
    int64_t *nd = s1_flat_buf_alloc(new_cap);
    memcpy(nd, a->u.f.data, (size_t)total_words * sizeof(int64_t));
    if (__builtin_expect(g_s1_bigint_active != 0, 0)) {
        for (int64_t i = 0; i < total_words; ++i) {
            if (i != slot) s1_int_dup(nd[i]);
        }
    }
    nd[slot] = val;
    S1Arr *na = s1_arr_unboxed_alloc_hdr(elem_words, a->len, new_cap, nd);
    s1_rc_drop(arr_p);
    S1Word ok = {0, (int64_t)(uintptr_t)na};
    return ok;
}

/* Overwrite all `elem_words` fields of element `idx` in a flat `@unboxed` array.
 * Ownership: `arr_p` OWNED (and BigInts in `fields` OWNED); in-place when `rc == 1`, CoW clone when `rc > 1`. */
S1_ECS_V091_API S1Word s1_arr_unboxed_set_elem(
    int64_t arr_p,
    int64_t idx,
    int64_t elem_words,
    const int64_t *fields,
    int64_t oob_tag
) {
    if (__builtin_expect(arr_p == 0 || elem_words <= 0 || fields == NULL, 0)) {
        if (g_s1_bigint_active != 0 && fields != NULL && elem_words > 0) {
            for (int64_t j = 0; j < elem_words; ++j) s1_int_drop(fields[j]);
        }
        if (arr_p != 0) s1_rc_drop(arr_p);
        S1Word oob = {oob_tag, 0};
        return oob;
    }
    S1Arr *a = (S1Arr *)(uintptr_t)arr_p;
    s1_strict_check_kind(arr_p, S1_KIND_ARR, "s1_arr_unboxed_set_elem");
    if (__builtin_expect(
            !s1_arr_is_unboxed(a) ||
            s1_arr_unboxed_elem_words(a) != elem_words ||
            (uint64_t)idx >= (uint64_t)a->len,
            0)) {
        if (g_s1_bigint_active != 0) {
            for (int64_t j = 0; j < elem_words; ++j) s1_int_drop(fields[j]);
        }
        s1_rc_drop(arr_p);
        S1Word oob = {oob_tag, 0};
        return oob;
    }
    S1RcHdr *h = s1_hdr(a);
    int64_t base = idx * elem_words;
    if (__builtin_expect(h->rc == 1u, 1)) {
        if (__builtin_expect(g_s1_bigint_active != 0, 0)) {
            for (int64_t j = 0; j < elem_words; ++j) s1_int_drop(a->u.f.data[base + j]);
        }
        memcpy(a->u.f.data + base, fields, (size_t)elem_words * sizeof(int64_t));
        S1Word ok = {0, arr_p};
        return ok;
    }
    int64_t total_words = a->len * elem_words;
    int64_t new_cap = s1_arr_next_cap(total_words);
    int64_t *nd = s1_flat_buf_alloc(new_cap);
    memcpy(nd, a->u.f.data, (size_t)total_words * sizeof(int64_t));
    if (__builtin_expect(g_s1_bigint_active != 0, 0)) {
        for (int64_t i = 0; i < total_words; ++i) {
            if (i < base || i >= base + elem_words) s1_int_dup(nd[i]);
        }
    }
    memcpy(nd + base, fields, (size_t)elem_words * sizeof(int64_t));
    S1Arr *na = s1_arr_unboxed_alloc_hdr(elem_words, a->len, new_cap, nd);
    s1_rc_drop(arr_p);
    S1Word ok = {0, (int64_t)(uintptr_t)na};
    return ok;
}

/* =========================================================================
 * Pillar 3: Auto Swap-Out / RC == 1 Preservation (`cs[c]*.method(...)`)
 * ========================================================================= */

/* Atomically take `data[idx]` out of a uniquely-owned flat array without `s1_rc_dup`,
 * replacing the slot with non-RC sentinel `0` and setting `*out_taken_flag = 1`.
 * Preserves `rc(inner) == 1` for both `[[f64]]` and `[Struct]`!
 * Refuses packed `[f32]` and `@unboxed` arrays (returns `oob_tag`, `*out_taken_flag = 0`).
 * Falls back to `s1_arr_get_checked` (`*out_taken_flag = 0`) when shared, trie, or OOB. */
S1_ECS_V091_API S1Word s1_arr_take_slot(
    int64_t arr_p,
    int64_t idx,
    int64_t oob_tag,
    int64_t *out_taken_flag
) {
    if (__builtin_expect(arr_p != 0, 1)) {
        S1Arr *a = (S1Arr *)(uintptr_t)arr_p;
        s1_strict_check_kind(arr_p, S1_KIND_ARR, "s1_arr_take_slot");
        S1RcHdr *h = s1_hdr(a);
        uint64_t meta = h->meta;
        if (__builtin_expect((meta & (S1_ARR_META_PACKED_F32 | S1_ARR_META_UNBOXED)) != 0u, 0)) {
            if (out_taken_flag != NULL) *out_taken_flag = 0;
            S1Word oob = {oob_tag, 0};
            return oob;
        }
        if (__builtin_expect(
                h->rc == 1u &&
                (meta & S1_ARR_META_FLAT) != 0u &&
                (uint64_t)idx < (uint64_t)a->len,
                1)) {
            int64_t v = a->u.f.data[idx];
            a->u.f.data[idx] = 0;
            if (out_taken_flag != NULL) *out_taken_flag = 1;
            S1Word ok = {0, v};
            return ok;
        }
    }
    if (out_taken_flag != NULL) *out_taken_flag = 0;
    return s1_arr_get_checked(arr_p, idx, oob_tag);
}

/* Put updated `new_val` back into `arr_p[idx]`.
 * Refuses packed `[f32]` and `@unboxed` arrays (drops owned args and returns `oob_tag`).
 * When `taken_flag == 1`, directly stores `data[idx] = new_val` in O(1) without dropping
 * sentinel `0` or reallocating `arr_p`; otherwise delegates to `s1_arr_set_checked_rc`. */
S1_ECS_V091_API S1Word s1_arr_put_slot(
    int64_t arr_p,
    int64_t idx,
    int64_t new_val,
    int64_t taken_flag,
    int64_t oob_tag,
    int64_t elem_rc
) {
    if (__builtin_expect(arr_p != 0, 1)) {
        S1Arr *a = (S1Arr *)(uintptr_t)arr_p;
        s1_strict_check_kind(arr_p, S1_KIND_ARR, "s1_arr_put_slot");
        S1RcHdr *h = s1_hdr(a);
        if (__builtin_expect((h->meta & (S1_ARR_META_PACKED_F32 | S1_ARR_META_UNBOXED)) != 0u, 0)) {
            s1_drop_elem(new_val, elem_rc != 0 ? 1u : 0u);
            s1_rc_drop(arr_p);
            S1Word oob = {oob_tag, 0};
            return oob;
        }
        if (__builtin_expect(
                taken_flag == 1 &&
                h->rc == 1u &&
                (h->meta & S1_ARR_META_FLAT) != 0u &&
                (uint64_t)idx < (uint64_t)a->len,
                1)) {
            a->u.f.data[idx] = new_val;
            S1Word ok = {0, arr_p};
            return ok;
        }
    }
    return s1_arr_set_checked_rc(arr_p, idx, new_val, oob_tag, elem_rc);
}

/* Fail-safe error-path restore: when `taken_flag == 1`, writes `orig_val` back to `data[idx]`,
 * restoring container ownership without leaks; when `taken_flag == 0`, releases the extra
 * RC reference acquired by the fallback read if `elem_rc == 1`. */
S1_ECS_V091_API void s1_arr_restore_slot(
    int64_t arr_p,
    int64_t idx,
    int64_t orig_val,
    int64_t taken_flag
) {
    if (arr_p == 0) return;
    S1Arr *a = (S1Arr *)(uintptr_t)arr_p;
    s1_strict_check_kind(arr_p, S1_KIND_ARR, "s1_arr_restore_slot");
    uint64_t meta = s1_chdr(a)->meta;
    if (__builtin_expect((meta & (S1_ARR_META_PACKED_F32 | S1_ARR_META_UNBOXED)) != 0u, 0)) {
        return;
    }
    if (taken_flag == 1) {
        if ((meta & S1_ARR_META_FLAT) != 0u && (uint64_t)idx < (uint64_t)a->len) {
            a->u.f.data[idx] = orig_val;
            return;
        }
    }
    s1_drop_elem(orig_val, (meta & 8u) != 0u ? 1u : 0u);
}

/* =========================================================================
 * Pillar 4: Zero-Copy `@borrowed` Read-Only FFI Slice Views
 * ========================================================================= */

/* Zero-copy read-only byte pointer for `Bytes` / `Str` (`S1Str`). */
S1_ECS_V091_API const void *s1_bytes_borrowed_ptr(int64_t b) {
    const S1Str *s = s1_as_str(b);
    return (const void *)s->bytes;
}

/* Exact byte length for `Bytes` / `Str` (`S1Str`). */
S1_ECS_V091_API int64_t s1_bytes_borrowed_len(int64_t b) {
    const S1Str *s = s1_as_str(b);
    return s->len;
}

/* Acquire a pinned flat view handle for `a_ptr` suitable for zero-copy FFI borrowing.
 * Always owns one reference to the returned view so mutations/pushes/drops on `a_ptr`
 * trigger CoW instead of invalidating the borrowed slice's memory (C70.5).
 * Caller MUST release it via `s1_arr_borrowed_release(orig, view)`. */
S1_ECS_V091_API int64_t s1_arr_borrowed_acquire(int64_t a_ptr) {
    if (__builtin_expect(a_ptr == 0, 0)) return (int64_t)(uintptr_t)g_empty_arr_ptr;
    S1Arr *a = (S1Arr *)(uintptr_t)a_ptr;
    s1_strict_check_kind(a_ptr, S1_KIND_ARR, "s1_arr_borrowed_acquire");
    S1RcHdr *h = s1_hdr(a);
    uint64_t meta = h->meta;
    if (__builtin_expect(
            (meta & (S1_ARR_META_FLAT | S1_ARR_META_PACKED_F32)) != 0u,
            1)) {
        s1_rc_dup(a_ptr);
        return a_ptr;
    }
    if ((meta & S1_ARR_META_WIDE_TRIE) == 0u && a->len <= 2) {
        s1_rc_dup(a_ptr);
        return a_ptr;
    }
    if (h->rc == 1u) {
        s1_arr_trie_to_flat_inplace(a);
        s1_rc_dup(a_ptr);
        return a_ptr;
    }
    /* Shared wide-trie or 8-way trie (`rc > 1`): materialize pinned temporary flat view. */
    int64_t len = a->len;
    uint32_t elem_rc = (uint32_t)((meta >> 3) & 1u);
    int64_t cap = s1_arr_next_cap(len);
    S1Arr *tmp = s1_arr_alloc_flat(len, cap, elem_rc, 0u);
    uint32_t steps = (uint32_t)((meta >> 4) & 31u);
    if ((meta & S1_ARR_META_WIDE_TRIE) != 0u) {
        s1_wtrie_copy_to_flat(tmp->u.f.data, len, (void *)(a->u.t.rs), steps);
        if (__builtin_expect(g_s1_bigint_active != 0, 0)) {
            for (int64_t i = 0; i < len; ++i) s1_int_dup(tmp->u.f.data[i]);
        }
    } else {
        s1_trie8_copy_to_flat(tmp->u.f.data, len, (S1ArrNode *)(a->u.t.rs), a->u.t.tail, steps);
        if (elem_rc != 0u) {
            for (int64_t i = 0; i < len; ++i) s1_rc_dup(tmp->u.f.data[i]);
        } else if (__builtin_expect(g_s1_bigint_active != 0, 0)) {
            for (int64_t i = 0; i < len; ++i) s1_int_dup(tmp->u.f.data[i]);
        }
    }
    return (int64_t)(uintptr_t)tmp;
}

/* Release a pinned view acquired by `s1_arr_borrowed_acquire`. */
S1_ECS_V091_API void s1_arr_borrowed_release(int64_t orig, int64_t view) {
    (void)orig;
    if (__builtin_expect(view != 0, 1)) {
        s1_rc_drop(view);
    }
}

/* Zero-copy read-only data pointer for `[f64]`, `[int]`, packed `[f32]`, `@unboxed [T]`,
 * inline `<=2`, or unique (`rc == 1`) wide-trie (auto-flattened in place). */
S1_ECS_V091_API const void *s1_arr_borrowed_ptr(int64_t a_ptr) {
    if (__builtin_expect(a_ptr == 0, 0)) return NULL;
    S1Arr *a = (S1Arr *)(uintptr_t)a_ptr;
    s1_strict_check_kind(a_ptr, S1_KIND_ARR, "s1_arr_borrowed_ptr");
    S1RcHdr *h = s1_hdr(a);
    uint64_t meta = h->meta;
    if (__builtin_expect(
            (meta & (S1_ARR_META_FLAT | S1_ARR_META_PACKED_F32)) != 0u,
            1)) {
        return (const void *)a->u.f.data;
    }
    if ((meta & S1_ARR_META_WIDE_TRIE) == 0u && a->len <= 2) {
        return (const void *)a->u.inl;
    }
    if (h->rc == 1u) {
        s1_arr_trie_to_flat_inplace(a);
        return (const void *)a->u.f.data;
    }
    return NULL;
}

/* Element length for any `S1Arr` (`[f64]`, `[int]`, packed `[f32]`, `@unboxed [T]`, trie). */
S1_ECS_V091_API int64_t s1_arr_borrowed_len(int64_t a_ptr) {
    if (__builtin_expect(a_ptr == 0, 0)) return 0;
    const S1Arr *a = (const S1Arr *)(uintptr_t)a_ptr;
    return a->len;
}

/* Byte length of the contiguous payload for any `S1Arr`. */
S1_ECS_V091_API int64_t s1_arr_borrowed_byte_len(int64_t a_ptr) {
    if (__builtin_expect(a_ptr == 0, 0)) return 0;
    const S1Arr *a = (const S1Arr *)(uintptr_t)a_ptr;
    const S1RcHdr *h = s1_chdr(a);
    uint64_t meta = h->meta;
    if ((meta & S1_ARR_META_PACKED_F32) != 0u) {
        return a->len * (int64_t)sizeof(float);
    }
    if ((meta & S1_ARR_META_UNBOXED) != 0u) {
        return a->len * (int64_t)s1_hdr_hi48(h) * (int64_t)sizeof(int64_t);
    }
    return a->len * (int64_t)sizeof(int64_t);
}

typedef struct S1BorrowedSlice {
    const void *ptr;
    int64_t len;
    int64_t byte_len;
    int64_t view;
} S1BorrowedSlice;

/* One-shot borrowed view acquisition for FFI calls (handles flat, packed f32, unboxed, and shared tries). */
S1_ECS_V091_API S1BorrowedSlice s1_arr_borrowed_slice(int64_t a_ptr) {
    int64_t view = s1_arr_borrowed_acquire(a_ptr);
    S1BorrowedSlice s;
    s.ptr = s1_arr_borrowed_ptr(view);
    s.len = s1_arr_borrowed_len(view);
    s.byte_len = s1_arr_borrowed_byte_len(view);
    s.view = view;
    return s;
}

#endif /* S1_RT_SHIM_ECS_V091_H */
