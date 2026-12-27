/* Standalone C99 verification suite & microbenchmark for `rt_shim_ecs_v091.h`.
 *
 * Build & run (optimized, strict warnings):
 *   cc -std=c99 -O3 -Wall -Wextra -Werror \
 *      zed/selfhost/stage1_driver/tests/rt_shim_ecs_v091_tests.c -lm -ldl -o /tmp/ecs_v091_o3
 *   ZED_S1_VERIFY_LIVE_ZERO=1 /tmp/ecs_v091_o3
 *
 * Build & run (ASan + UBSan + strict RC mode):
 *   cc -std=c99 -O3 -g -Wall -Wextra -Werror -fsanitize=address,undefined -fno-omit-frame-pointer \
 *      zed/selfhost/stage1_driver/tests/rt_shim_ecs_v091_tests.c -lm -ldl -o /tmp/ecs_v091_san
 *   ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/ecs_v091_san
 */
#include "../rt_shim.c"
#ifndef S1_RT_SHIM_ECS_V091_H
#include "../rt_shim_ecs_v091.h"
#endif

#include <math.h>

#define ECS_OOB_TAG 999LL

#define ECS_CHECK(cond, msg)                                                           \
    do {                                                                               \
        if (!(cond)) {                                                                 \
            fprintf(stderr, "FAIL [%s:%d]: %s\n", __FILE__, __LINE__, (msg));          \
            exit(1);                                                                   \
        }                                                                              \
    } while (0)

static double ecs_now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec / 1e6;
}

/* Simulated C FFI GPU/network buffer upload sink taking a zero-copy `@borrowed` slice. */
static volatile uintptr_t g_ffi_sink_ptr_xor = 0u;
static volatile int64_t g_ffi_sink_len_sum = 0;

static void ecs_ffi_upload_slice(const void *ptr, int64_t len) {
    g_ffi_sink_ptr_xor ^= (uintptr_t)ptr;
    g_ffi_sink_len_sum += len;
}

/* Force creation of a wide-trie `S1Arr` (`S1_ARR_META_WIDE_TRIE`) by triggering CoW on len > 512. */
static int64_t ecs_make_wtrie_arr(int64_t n) {
    int64_t a = s1_arr_empty();
    for (int64_t i = 0; i < n; ++i) {
        a = s1_arr_push_rc(a, i * 3 + 7, 0);
    }
    /* Trigger hysteresis promotion to wide-trie by performing repeated shared CoW sets. */
    for (int k = 0; k < 6; ++k) {
        s1_rc_dup(a);
        S1Word w = s1_arr_set_checked(a, (int64_t)k, (int64_t)k * 3 + 8 + (int64_t)k, ECS_OOB_TAG);
        ECS_CHECK(w.tag == 0, "wtrie promotion set failed");
        int64_t next = w.val;
        s1_rc_drop(a);
        a = next;
        if ((s1_chdr((const void *)(uintptr_t)a)->meta & S1_ARR_META_WIDE_TRIE) != 0u) {
            break;
        }
    }
    return a;
}

/* -------------------------------------------------------------------------
 * Test 1: Packed `[f32]` arrays (correctness, CoW, OOB, 4 B/elem footprint)
 * ------------------------------------------------------------------------- */
static void test_packed_f32(void) {
    int64_t live0 = s1_exact_live_objects();
    ECS_CHECK(sizeof(S1Arr) == 24u, "sizeof(S1Arr) must remain 24 bytes");

    /* Push growth from empty (cap=0 -> 8 -> 16 -> ... -> 2048). */
    int64_t a = s1_arr_f32_new(0);
    ECS_CHECK(s1_arr_is_packed_f32((const S1Arr *)(uintptr_t)a), "must set S1_ARR_AUX_PACKED_F32");
    ECS_CHECK((s1_chdr((const void *)(uintptr_t)a)->meta & 8u) == 0u, "elem_rc must be 0");

    for (int64_t i = 0; i < 2000; ++i) {
        float fv = (float)i * 0.25f - 100.0f;
        uint32_t ub = s1_f32_to_u32_bits(fv);
        a = s1_arr_f32_push_bits(a, (int64_t)(uint64_t)ub);
    }
    ECS_CHECK(s1_arr_borrowed_len(a) == 2000, "f32 len after push");
    for (int64_t i = 0; i < 2000; ++i) {
        float expected = (float)i * 0.25f - 100.0f;
        uint32_t got_u = (uint32_t)(uint64_t)s1_arr_f32_get_bits(a, i);
        ECS_CHECK(got_u == s1_f32_to_u32_bits(expected), "f32 push/get_bits mismatch");
        int64_t got_f64 = s1_arr_f32_get_f64_bits(a, i);
        ECS_CHECK(got_f64 == s1_f64_to_bits((double)expected), "f32 get_f64_bits mismatch");
    }

    /* In-place set when rc == 1. */
    int64_t orig_ptr = a;
    uint32_t pi_bits = s1_f32_to_u32_bits(3.14159265f);
    S1Word sw = s1_arr_f32_set_bits(a, 42, (int64_t)(uint64_t)pi_bits, ECS_OOB_TAG);
    ECS_CHECK(sw.tag == 0 && sw.val == orig_ptr, "f32 set rc==1 must mutate in place");
    a = sw.val;
    ECS_CHECK((uint32_t)(uint64_t)s1_arr_f32_get_bits(a, 42) == pi_bits, "f32 in-place set value");

    /* CoW clone when rc > 1. */
    s1_rc_dup(a);
    ECS_CHECK(s1_chdr((const void *)(uintptr_t)a)->rc == 2u, "f32 rc must be 2 after dup");
    uint32_t neg_bits = s1_f32_to_u32_bits(-42.5f);
    S1Word cw = s1_arr_f32_set_bits(a, 42, (int64_t)(uint64_t)neg_bits, ECS_OOB_TAG);
    ECS_CHECK(cw.tag == 0 && cw.val != a, "f32 set rc>1 must CoW clone");
    int64_t b = cw.val;
    ECS_CHECK(s1_chdr((const void *)(uintptr_t)a)->rc == 1u, "orig f32 rc must drop to 1");
    ECS_CHECK(s1_chdr((const void *)(uintptr_t)b)->rc == 1u, "clone f32 rc must be 1");
    ECS_CHECK((uint32_t)(uint64_t)s1_arr_f32_get_bits(a, 42) == pi_bits, "orig f32 must be unchanged");
    ECS_CHECK((uint32_t)(uint64_t)s1_arr_f32_get_bits(b, 42) == neg_bits, "clone f32 must have new val");

    /* CoW push when rc > 1. */
    s1_rc_dup(b);
    int64_t c = s1_arr_f32_push_bits(b, (int64_t)(uint64_t)s1_f32_to_u32_bits(99.0f));
    ECS_CHECK(c != b, "f32 push rc>1 must CoW clone");
    ECS_CHECK(s1_arr_borrowed_len(b) == 2000 && s1_arr_borrowed_len(c) == 2001, "f32 CoW push lens");
    ECS_CHECK((uint32_t)(uint64_t)s1_arr_f32_get_bits(c, 2000) == s1_f32_to_u32_bits(99.0f), "f32 CoW push val");

    /* OOB checked get & set (must drop owned array on OOB set without leak). */
    S1Word oob_g = s1_arr_f32_get_checked_bits(c, 2001, ECS_OOB_TAG);
    ECS_CHECK(oob_g.tag == ECS_OOB_TAG, "f32 get_checked OOB tag");
    S1Word oob_s = s1_arr_f32_set_bits(c, -1, 0, ECS_OOB_TAG);
    ECS_CHECK(oob_s.tag == ECS_OOB_TAG, "f32 set_bits OOB tag");
    s1_arr_f32_drop(b);
    s1_arr_f32_drop(a);

    /* Bulk conversion `from_f64_words` + 4 bytes/elem (2x less RAM than [f64]) proof. */
    const int64_t N = 65536;
    int64_t *f64_ws = (int64_t *)malloc((size_t)N * sizeof(int64_t));
    ECS_CHECK(f64_ws != NULL, "malloc f64_ws");
    for (int64_t i = 0; i < N; ++i) {
        f64_ws[i] = s1_f64_to_bits((double)i * 0.125 - 1024.0);
    }
    int64_t pf32 = s1_arr_f32_from_f64_words(f64_ws, N);
    int64_t f32_bytes = s1_arr_f32_backing_bytes(pf32);
    int64_t f64_bytes = N * (int64_t)sizeof(int64_t);
    ECS_CHECK(f32_bytes == N * 4, "packed [f32] must use exactly 4 bytes/elem");
    ECS_CHECK(f32_bytes * 2 == f64_bytes, "packed [f32] must use exactly 2x less RAM than [f64]");
    for (int64_t i = 0; i < N; i += 257) {
        float expected = (float)((double)i * 0.125 - 1024.0);
        uint32_t got = (uint32_t)(uint64_t)s1_arr_f32_get_bits(pf32, i);
        ECS_CHECK(got == s1_f32_to_u32_bits(expected), "from_f64_words bit exactness");
    }
    free(f64_ws);
    s1_arr_f32_drop(pf32);

    /* Generic `s1_rc_drop` on standalone empty, small (len<=2), and large packed `[f32]` + nested box/array. */
    {
        int64_t f_empty = s1_arr_f32_new(0);
        int64_t f_small = s1_arr_f32_push_f64_bits(s1_arr_f32_new(2), s1_f64_to_bits(1.5));
        int64_t f_large = s1_arr_f32_new(16);
        for (int64_t i = 0; i < 16; ++i) {
            f_large = s1_arr_f32_push_f64_bits(f_large, s1_f64_to_bits((double)i));
        }
        s1_rc_drop(f_empty);
        s1_rc_drop(f_small);
        s1_rc_drop(f_large);

        int64_t f_nested1 = s1_arr_f32_push_f64_bits(s1_arr_f32_new(2), s1_f64_to_bits(2.5));
        int64_t f_nested2 = s1_arr_f32_new(8);
        for (int64_t i = 0; i < 8; ++i) {
            f_nested2 = s1_arr_f32_push_f64_bits(f_nested2, s1_f64_to_bits((double)(i + 1)));
        }
        int64_t *bx = (int64_t *)s1_slab_alloc_cls(2u, s1_meta_pack(S1_KIND_BOX, 2u, 3u));
        bx[0] = f_nested1;
        bx[1] = f_nested2;
        s1_rc_drop((int64_t)(uintptr_t)bx);

        int64_t outer_arr = s1_arr_empty();
        outer_arr = s1_arr_push_rc(outer_arr, s1_arr_f32_push_f64_bits(s1_arr_f32_new(1), s1_f64_to_bits(3.0)), 1);
        outer_arr = s1_arr_push_rc(outer_arr, s1_arr_f32_new(0), 1);
        s1_rc_drop(outer_arr);
    }

    ECS_CHECK(s1_exact_live_objects() == live0, "test_packed_f32 must leak 0 objects");
    printf("[PASS] Pillar 1 packed [f32]: N=%lld backing=%lld B (4 B/elem, 2.00x smaller than [f64]=%lld B), 0 leaks\n",
           (long long)N, (long long)f32_bytes, (long long)f64_bytes);
}

/* -------------------------------------------------------------------------
 * Test 2: Flat `@unboxed` inline value-struct arrays (0 per-element boxes)
 * ------------------------------------------------------------------------- */
static void test_unboxed_structs(void) {
    int64_t live0 = s1_exact_live_objects();
    const int64_t W = 4; /* e.g. struct Particle { x, y, vx, vy } */
    const int64_t N = 10000;

    int64_t u = s1_arr_unboxed_new(W, 8);
    ECS_CHECK(s1_arr_is_unboxed((const S1Arr *)(uintptr_t)u), "must set S1_ARR_AUX_UNBOXED");
    ECS_CHECK(s1_arr_unboxed_elem_words((const S1Arr *)(uintptr_t)u) == W, "hi48 must store elem_words");

    for (int64_t i = 0; i < N; ++i) {
        int64_t fields[4] = { i, i * 2, i * 3 + 1, -i };
        u = s1_arr_unboxed_push_n(u, W, fields);
    }
    ECS_CHECK(s1_arr_borrowed_len(u) == N, "unboxed len must be N");
    /* Prove ZERO per-element heap boxes: only 1 live S1Arr object exists! */
    int64_t live_delta = s1_exact_live_objects() - live0;
    ECS_CHECK(live_delta == 1, "unboxed [Struct] must allocate ONLY 1 S1Arr object (0 per-element boxes)");

    /* Verify field reads. */
    for (int64_t i = 0; i < N; i += 113) {
        S1Word f0 = s1_arr_unboxed_get_field(u, i, W, 0, ECS_OOB_TAG);
        S1Word f1 = s1_arr_unboxed_get_field(u, i, W, 1, ECS_OOB_TAG);
        S1Word f2 = s1_arr_unboxed_get_field(u, i, W, 2, ECS_OOB_TAG);
        S1Word f3 = s1_arr_unboxed_get_field(u, i, W, 3, ECS_OOB_TAG);
        ECS_CHECK(f0.tag == 0 && f0.val == i, "unboxed get_field 0");
        ECS_CHECK(f1.tag == 0 && f1.val == i * 2, "unboxed get_field 1");
        ECS_CHECK(f2.tag == 0 && f2.val == i * 3 + 1, "unboxed get_field 2");
        ECS_CHECK(f3.tag == 0 && f3.val == -i, "unboxed get_field 3");
    }

    /* In-place set_field and set_elem when rc == 1. */
    int64_t u_orig = u;
    S1Word sf = s1_arr_unboxed_set_field(u, 500, W, 2, 777777, ECS_OOB_TAG);
    ECS_CHECK(sf.tag == 0 && sf.val == u_orig, "unboxed set_field rc==1 must be in-place");
    u = sf.val;
    ECS_CHECK(s1_arr_unboxed_get_field(u, 500, W, 2, ECS_OOB_TAG).val == 777777, "unboxed set_field value");

    int64_t repl[4] = { 11, 22, 33, 44 };
    S1Word se = s1_arr_unboxed_set_elem(u, 501, W, repl, ECS_OOB_TAG);
    ECS_CHECK(se.tag == 0 && se.val == u_orig, "unboxed set_elem rc==1 must be in-place");
    u = se.val;
    for (int64_t f = 0; f < W; ++f) {
        ECS_CHECK(s1_arr_unboxed_get_field(u, 501, W, f, ECS_OOB_TAG).val == repl[f], "unboxed set_elem value");
    }

    /* CoW clone on set_field when rc > 1. */
    s1_rc_dup(u);
    S1Word cow_f = s1_arr_unboxed_set_field(u, 500, W, 2, 888888, ECS_OOB_TAG);
    ECS_CHECK(cow_f.tag == 0 && cow_f.val != u, "unboxed set_field rc>1 must CoW clone");
    int64_t u2 = cow_f.val;
    ECS_CHECK(s1_arr_unboxed_get_field(u, 500, W, 2, ECS_OOB_TAG).val == 777777, "orig unboxed unchanged");
    ECS_CHECK(s1_arr_unboxed_get_field(u2, 500, W, 2, ECS_OOB_TAG).val == 888888, "clone unboxed updated");

    /* OOB get/set_field/set_elem (zero leaks). */
    ECS_CHECK(s1_arr_unboxed_get_field(u2, N, W, 0, ECS_OOB_TAG).tag == ECS_OOB_TAG, "unboxed OOB idx");
    ECS_CHECK(s1_arr_unboxed_get_field(u2, 0, W, W, ECS_OOB_TAG).tag == ECS_OOB_TAG, "unboxed OOB field");
    ECS_CHECK(s1_arr_unboxed_set_field(u2, N, W, 0, 1, ECS_OOB_TAG).tag == ECS_OOB_TAG, "unboxed OOB set_field");

    s1_arr_unboxed_drop(u);

    /* Generic `s1_rc_drop` on empty + non-empty `@unboxed` arrays standalone and nested inside a box. */
    {
        int64_t u_empty = s1_arr_unboxed_new(W, 0);
        int64_t u_small = s1_arr_unboxed_new(W, 1);
        int64_t fs0[4] = { 1, 2, 3, 4 };
        u_small = s1_arr_unboxed_push_n(u_small, W, fs0);
        s1_rc_drop(u_empty);
        s1_rc_drop(u_small);

        int64_t u_in1 = s1_arr_unboxed_new(2, 0);
        int64_t u_in2 = s1_arr_unboxed_new(2, 4);
        int64_t fs2[2] = { 42, 99 };
        u_in2 = s1_arr_unboxed_push_n(u_in2, 2, fs2);
        int64_t *bx = (int64_t *)s1_slab_alloc_cls(2u, s1_meta_pack(S1_KIND_BOX, 2u, 3u));
        bx[0] = u_in1;
        bx[1] = u_in2;
        s1_rc_drop((int64_t)(uintptr_t)bx);
    }

    ECS_CHECK(s1_exact_live_objects() == live0, "test_unboxed_structs must leak 0 objects");
    printf("[PASS] Pillar 2 @unboxed [Struct]: N=%lld x %lld words, live_objects_delta=%lld (0 per-elem boxes), 0 leaks\n",
           (long long)N, (long long)W, (long long)live_delta);
}

/* -------------------------------------------------------------------------
 * Test 3: Auto swap-out / RC==1 preservation (`take_slot`/`put_slot`/`restore_slot`)
 * ------------------------------------------------------------------------- */
static void test_swapout_rc1_preservation(void) {
    int64_t live0 = s1_exact_live_objects();

    /* 3A. Nested `[[f64]]`: 50,000 ticks with ZERO CoW allocations! */
    const int64_t NCOLS = 8;
    const int64_t COL_LEN = 64;
    const int64_t TICKS = 50000;

    int64_t outer = s1_arr_empty();
    for (int64_t c = 0; c < NCOLS; ++c) {
        int64_t inner = s1_arr_empty();
        for (int64_t i = 0; i < COL_LEN; ++i) {
            inner = s1_arr_push_rc(inner, s1_f64_to_bits((double)(c * 100 + i)), 0);
        }
        outer = s1_arr_push_rc(outer, inner, 1); /* elem_rc = 1 */
    }

    int64_t alloc_before = g_s1_alloc_bytes;
    int64_t cow_count = 0;
    for (int64_t t = 0; t < TICKS; ++t) {
        int64_t c = t & (NCOLS - 1);
        int64_t i = (t >> 3) & (COL_LEN - 1);
        int64_t taken = 0;
        S1Word tw = s1_arr_take_slot(outer, c, ECS_OOB_TAG, &taken);
        ECS_CHECK(tw.tag == 0 && taken == 1, "take_slot must take uniquely-owned flat slot");
        int64_t inner = tw.val;
        ECS_CHECK(s1_chdr((const void *)(uintptr_t)inner)->rc == 1u, "inner rc MUST stay 1 after take_slot");

        /* Mutate inner `[f64]` in place! */
        double cur = s1_f64_from_bits(s1_arr_get_checked(inner, i, ECS_OOB_TAG).val);
        S1Word iw = s1_arr_set_checked(inner, i, s1_f64_to_bits(cur + 1.0), ECS_OOB_TAG);
        ECS_CHECK(iw.tag == 0, "inner set_checked ok");
        if (iw.val != inner) cow_count += 1;

        S1Word pw = s1_arr_put_slot(outer, c, iw.val, taken, ECS_OOB_TAG, 1);
        ECS_CHECK(pw.tag == 0 && pw.val == outer, "put_slot must write back in O(1) without realloc");
        outer = pw.val;
    }
    int64_t alloc_delta = g_s1_alloc_bytes - alloc_before;
    ECS_CHECK(cow_count == 0, "50,000 ticks of [[f64]] MUST have 0 CoW allocations");
    ECS_CHECK(alloc_delta == 0, "50,000 ticks of [[f64]] MUST allocate 0 bytes");

    /* 3B. Error-path `s1_arr_restore_slot` when taken == 1. */
    {
        int64_t taken = 0;
        S1Word tw = s1_arr_take_slot(outer, 0, ECS_OOB_TAG, &taken);
        ECS_CHECK(tw.tag == 0 && taken == 1, "restore_slot setup taken==1");
        /* Simulate method error -> restore original inner back into outer[0]. */
        s1_arr_restore_slot(outer, 0, tw.val, taken);
        ECS_CHECK(s1_chdr((const void *)(uintptr_t)tw.val)->rc == 1u, "restored inner rc==1");
    }

    /* 3C. Shared outer (`rc == 2`): fallback `taken == 0`, CoW on put_slot, and restore_slot. */
    {
        s1_rc_dup(outer);
        int64_t taken = -1;
        S1Word tw = s1_arr_take_slot(outer, 1, ECS_OOB_TAG, &taken);
        ECS_CHECK(tw.tag == 0 && taken == 0, "shared outer must fall back with taken==0");
        ECS_CHECK(s1_chdr((const void *)(uintptr_t)tw.val)->rc == 2u, "fallback take_slot must dup inner");
        /* Test restore_slot on taken == 0 (must drop extra dup'd ref without leaking). */
        s1_arr_restore_slot(outer, 1, tw.val, taken);
        ECS_CHECK(s1_chdr((const void *)(uintptr_t)tw.val)->rc == 1u, "restore_slot taken==0 drops extra ref");

        /* Now test put_slot fallback on shared outer -> CoW clone of outer. */
        S1Word tw2 = s1_arr_take_slot(outer, 1, ECS_OOB_TAG, &taken);
        ECS_CHECK(tw2.tag == 0 && taken == 0, "shared outer take2");
        S1Word iw2 = s1_arr_set_checked(tw2.val, 0, s1_f64_to_bits(-999.0), ECS_OOB_TAG);
        ECS_CHECK(iw2.tag == 0, "shared inner CoW set");
        S1Word pw2 = s1_arr_put_slot(outer, 1, iw2.val, taken, ECS_OOB_TAG, 1);
        ECS_CHECK(pw2.tag == 0 && pw2.val != outer, "put_slot fallback on shared outer must CoW");
        s1_rc_drop(pw2.val);
        /* outer still has rc == 1 now (pw2 consumed one ref). */
        ECS_CHECK(s1_chdr((const void *)(uintptr_t)outer)->rc == 1u, "outer rc back to 1");
    }

    s1_rc_drop(outer);

    /* 3D. Nested `[Struct]` (boxed `S1_KIND_BOX`): `rc(struct) == 1` preserved across swap-out. */
    {
        int64_t structs = s1_arr_empty();
        for (int64_t i = 0; i < 16; ++i) {
            int64_t *bx = (int64_t *)s1_slab_alloc_cls(3u, s1_meta_pack(S1_KIND_BOX, 3u, 0u));
            bx[0] = i;
            bx[1] = i * 10;
            bx[2] = i * 100;
            structs = s1_arr_push_rc(structs, (int64_t)(uintptr_t)bx, 1);
        }
        int64_t taken = 0;
        S1Word tw = s1_arr_take_slot(structs, 7, ECS_OOB_TAG, &taken);
        ECS_CHECK(tw.tag == 0 && taken == 1, "[Struct] take_slot taken==1");
        int64_t *bx = (int64_t *)(uintptr_t)tw.val;
        ECS_CHECK(s1_chdr(bx)->rc == 1u, "[Struct] box rc MUST stay 1");
        bx[1] += 42;
        S1Word pw = s1_arr_put_slot(structs, 7, tw.val, taken, ECS_OOB_TAG, 1);
        ECS_CHECK(pw.tag == 0 && pw.val == structs, "[Struct] put_slot in-place");
        S1Word chk = s1_arr_get_checked(structs, 7, ECS_OOB_TAG);
        ECS_CHECK(chk.tag == 0 && ((int64_t *)(uintptr_t)chk.val)[1] == 112, "[Struct] updated field");
        s1_rc_drop(chk.val);
        s1_rc_drop(structs);
    }

    ECS_CHECK(s1_exact_live_objects() == live0, "test_swapout_rc1_preservation must leak 0 objects");
    printf("[PASS] Pillar 3 swap-out take/put/restore: %lld ticks of [[f64]], cow_allocs=%lld, alloc_delta=%lld B, [Struct] ok, 0 leaks\n",
           (long long)TICKS, (long long)cow_count, (long long)alloc_delta);
}

/* -------------------------------------------------------------------------
 * Test 4: Zero-copy `@borrowed` FFI slice views + 100k upload microbenchmark
 * ------------------------------------------------------------------------- */
static void test_borrowed_ffi_slices(void) {
    int64_t live0 = s1_exact_live_objects();

    /* 4A. `Bytes` / `Str` zero-copy borrowed view. */
    int64_t bs_empty = s1_bytes_empty();
    ECS_CHECK(s1_bytes_borrowed_len(bs_empty) == 0, "empty bytes len == 0");
    ECS_CHECK(s1_bytes_borrowed_ptr(bs_empty) != NULL, "empty bytes ptr non-null");

    int64_t word_bytes[4] = { 'Z', 'e', 'd', '!' };
    int64_t bs = s1_bytes_from_words((int64_t)(uintptr_t)word_bytes, 4);
    const uint8_t *bp = (const uint8_t *)s1_bytes_borrowed_ptr(bs);
    ECS_CHECK(s1_bytes_borrowed_len(bs) == 4, "bytes len == 4");
    ECS_CHECK(bp[0] == 'Z' && bp[1] == 'e' && bp[2] == 'd' && bp[3] == '!', "bytes zero-copy content");
    s1_rc_drop(bs);

    /* 4B. Flat `[f64]`, packed `[f32]`, and `@unboxed [T]` zero-copy views. */
    int64_t af64 = s1_arr_empty();
    for (int64_t i = 0; i < 16; ++i) af64 = s1_arr_push_rc(af64, s1_f64_to_bits((double)i), 0);
    S1BorrowedSlice sf64 = s1_arr_borrowed_slice(af64);
    ECS_CHECK(sf64.view == af64 && sf64.len == 16 && sf64.byte_len == 16 * 8, "flat [f64] zero-copy slice");
    ECS_CHECK(sf64.ptr == (const void *)((const S1Arr *)(uintptr_t)af64)->u.f.data, "flat [f64] exact data ptr");
    s1_arr_borrowed_release(af64, sf64.view);
    s1_rc_drop(af64);

    int64_t af32 = s1_arr_f32_new(16);
    for (int64_t i = 0; i < 16; ++i) {
        af32 = s1_arr_f32_push_bits(af32, (int64_t)(uint64_t)s1_f32_to_u32_bits((float)i * 2.0f));
    }
    S1BorrowedSlice sf32 = s1_arr_borrowed_slice(af32);
    ECS_CHECK(sf32.view == af32 && sf32.len == 16 && sf32.byte_len == 16 * 4, "packed [f32] zero-copy slice");
    ECS_CHECK(((const float *)sf32.ptr)[7] == 14.0f, "packed [f32] zero-copy content");
    s1_arr_borrowed_release(af32, sf32.view);
    s1_arr_f32_drop(af32);

    int64_t aunb = s1_arr_unboxed_new(3, 8);
    for (int64_t i = 0; i < 8; ++i) {
        int64_t fs[3] = { i, i + 10, i + 20 };
        aunb = s1_arr_unboxed_push_n(aunb, 3, fs);
    }
    S1BorrowedSlice sunb = s1_arr_borrowed_slice(aunb);
    ECS_CHECK(sunb.view == aunb && sunb.len == 8 && sunb.byte_len == 8 * 3 * 8, "@unboxed zero-copy slice");
    ECS_CHECK(((const int64_t *)sunb.ptr)[5 * 3 + 2] == 25, "@unboxed zero-copy content");
    s1_arr_borrowed_release(aunb, sunb.view);
    s1_arr_unboxed_drop(aunb);

    /* 4C. Wide-trie auto-flatten (rc == 1) and pinned temporary flat view (rc > 1). */
    int64_t wt_shared = ecs_make_wtrie_arr(1024);
    ECS_CHECK((s1_chdr((const void *)(uintptr_t)wt_shared)->meta & S1_ARR_META_WIDE_TRIE) != 0u,
              "wt_shared must be wide-trie");
    s1_rc_dup(wt_shared); /* rc == 2 -> cannot flatten in place */
    S1BorrowedSlice swt_sh = s1_arr_borrowed_slice(wt_shared);
    ECS_CHECK(swt_sh.view != wt_shared && swt_sh.len == 1024 && swt_sh.ptr != NULL,
              "shared wide-trie must materialize temporary flat view");
    ECS_CHECK(((const int64_t *)swt_sh.ptr)[513] == 513 * 3 + 7, "shared wide-trie view content");
    s1_arr_borrowed_release(wt_shared, swt_sh.view);
    s1_rc_drop(wt_shared); /* rc back to 1 */

    S1BorrowedSlice swt_uniq = s1_arr_borrowed_slice(wt_shared);
    ECS_CHECK(swt_uniq.view == wt_shared && swt_uniq.len == 1024 && swt_uniq.ptr != NULL,
              "unique wide-trie must auto-flatten in place");
    ECS_CHECK((s1_chdr((const void *)(uintptr_t)wt_shared)->meta & S1_ARR_META_FLAT) != 0u,
              "unique wide-trie is now flat");
    ECS_CHECK(((const int64_t *)swt_uniq.ptr)[1023] == 1023 * 3 + 7, "flattened wide-trie content");
    s1_arr_borrowed_release(wt_shared, swt_uniq.view);
    s1_rc_drop(wt_shared);

    /* 4D. Microbenchmark: 100k-element borrowed slice FFI upload (< 0.1 ms). */
    const int64_t N_UPLOAD = 100000;
    int64_t big_f32 = s1_arr_f32_new(N_UPLOAD);
    for (int64_t i = 0; i < N_UPLOAD; ++i) {
        big_f32 = s1_arr_f32_push_bits(big_f32, (int64_t)(uint64_t)s1_f32_to_u32_bits((float)i));
    }
    int64_t alloc_before = g_s1_alloc_bytes;
    double t0 = ecs_now_ms();
    const void *uptr = s1_arr_borrowed_ptr(big_f32);
    int64_t ulen = s1_arr_borrowed_len(big_f32);
    ecs_ffi_upload_slice(uptr, ulen);
    double single_upload_ms = ecs_now_ms() - t0;

    /* Also benchmark 100,000 repeated borrowed slice FFI handoffs in a tight loop. */
    double t1 = ecs_now_ms();
    for (int64_t k = 0; k < 100000; ++k) {
        ecs_ffi_upload_slice(s1_arr_borrowed_ptr(big_f32), s1_arr_borrowed_len(big_f32));
    }
    double loop_100k_ms = ecs_now_ms() - t1;
    int64_t alloc_delta = g_s1_alloc_bytes - alloc_before;

    ECS_CHECK(alloc_delta == 0, "borrowed slice FFI upload must allocate 0 bytes");
    ECS_CHECK(single_upload_ms < 0.1, "100k-element borrowed slice FFI upload must be < 0.1 ms");
    s1_arr_f32_drop(big_f32);

    ECS_CHECK(s1_exact_live_objects() == live0, "test_borrowed_ffi_slices must leak 0 objects");
    printf("[PASS] Pillar 4 @borrowed FFI slices: 100k-elem upload=%.6f ms (<0.1 ms), 100k handoffs=%.4f ms, alloc_delta=%lld B, 0 leaks\n",
           single_upload_ms, loop_100k_ms, (long long)alloc_delta);
}

int main(void) {
    test_packed_f32();
    test_unboxed_structs();
    test_swapout_rc1_preservation();
    test_borrowed_ffi_slices();

    int64_t live = s1_exact_live_objects();
    ECS_CHECK(live == 0, "final s1_exact_live_objects() must be 0");
    printf("[ALL PASS] rt_shim_ecs_v091: all 4 pillars verified, s1_exact_live_objects=%lld\n",
           (long long)live);
    return 0;
}
