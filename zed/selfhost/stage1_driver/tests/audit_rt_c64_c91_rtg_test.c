/* Comprehensive C99 RED-THEN-GREEN audit verification suite for CLAUDE_AUDIT C64..C91 + S140/S142.
 *
 * Build & run (strict warnings + zero-leak + strict RC):
 *   gcc -std=c99 -D_GNU_SOURCE -O2 -Wall -Wextra -Werror \
 *      zed/selfhost/stage1_driver/tests/audit_rt_c64_c91_rtg_test.c -lm -ldl -lpthread -o /tmp/audit_rt_test
 *   ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/audit_rt_test
 */
#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#include "../rt_shim.c"

#include <math.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <sys/stat.h>

static int g_failures = 0;
static int g_checks = 0;
static int g_report_only = 0;

#define AUD_CHECK(id, cond, msg)                                                           \
    do {                                                                                   \
        g_checks++;                                                                        \
        if (!(cond)) {                                                                     \
            fprintf(stderr, "FAIL [%s] (%s:%d): %s\n", (id), __FILE__, __LINE__, (msg));   \
            g_failures++;                                                                  \
            if (!g_report_only) exit(1);                                                   \
        }                                                                                  \
    } while (0)

static int64_t make_str(const char *s) {
    size_t n = strlen(s);
    S1Str *o = s1_str_alloc((int64_t)n);
    if (n > 0u) memcpy(o->bytes, s, n);
    s1_str_finalize_ascii(o);
    return (int64_t)(uintptr_t)o;
}

static int64_t make_bi_2pow_plus(int shift, int64_t add) {
    int64_t p = s1_int_shl(1, shift);
    int64_t r = s1_int_add_slow(p, add);
    s1_int_drop(p);
    return r;
}

static int64_t make_bi_neg_2pow_plus(int shift, int64_t add) {
    int64_t pos = make_bi_2pow_plus(shift, add);
    int64_t r = s1_int_neg_slow(pos);
    s1_int_drop(pos);
    return r;
}

static int run_in_child(void (*fn)(void), int *out_exit_code, int *out_sig) {
    fflush(stdout);
    fflush(stderr);
    pid_t pid = fork();
    if (pid < 0) return -1;
    if (pid == 0) {
        fn();
        _exit(0);
    }
    int status = 0;
    while (waitpid(pid, &status, 0) < 0) {
        if (errno != EINTR) return -1;
    }
    if (out_exit_code) *out_exit_code = WIFEXITED(status) ? WEXITSTATUS(status) : -1;
    if (out_sig) *out_sig = WIFSIGNALED(status) ? WTERMSIG(status) : 0;
    return 0;
}

/* =========================================================================
 * C64: s1_str_contains / s1_memmem_twoway OOB read & false true
 * ========================================================================= */
static void c64_guard_page_child(void) {
    long ps = sysconf(_SC_PAGESIZE);
    if (ps <= 0) ps = 4096;
    uint8_t *mem = (uint8_t *)mmap(NULL, (size_t)ps * 2u, PROT_READ | PROT_WRITE,
                                   MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (mem == MAP_FAILED) _exit(99);
    if (mprotect(mem + ps, (size_t)ps, PROT_NONE) != 0) _exit(98);

    const char *hay = "axxaxxaxxaxxaxxaxxaxxaxx";
    size_t hlen = strlen(hay);
    uint8_t *dst = mem + ps - hlen;
    memcpy(dst, hay, hlen);

    /* Direct s1_memmem_twoway check when hlen < nlen */
    if (s1_memmem_twoway(mem + ps - 2u, 2u, (const uint8_t *)"abc", 3u) != 0) _exit(2);

    /* Place S1Str right before guard page */
    size_t total = sizeof(S1RcHdr) + sizeof(int64_t) + hlen;
    uint8_t *base = mem + ps - total;
    S1RcHdr *hdr = (S1RcHdr *)base;
    hdr->rc = S1_RC_IMMORTAL;
    hdr->meta = s1_meta_pack(S1_KIND_STR, 0u, 0u);
    S1Str *s = (S1Str *)(hdr + 1);
    s->len = (int64_t)hlen;
    memcpy(s->bytes, hay, hlen);
    int64_t ndl = make_str("abc");
    int64_t got = s1_str_contains((int64_t)(uintptr_t)s, ndl);
    s1_rc_drop(ndl);
    if (got != 0) _exit(3);

    /* 50,000 randomized 3-letter pairs right against the guard page */
    uint64_t rng = 0x123456789ABCDEFULL;
    for (int it = 0; it < 50000; ++it) {
        rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
        size_t hl = 20u + (size_t)(rng % 32u);
        size_t nl = 3u + (size_t)((rng >> 8) % 4u);
        uint8_t nbuf[8];
        for (size_t k = 0; k < nl; ++k) {
            rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
            nbuf[k] = (uint8_t)('a' + (rng % 3u));
        }
        /* 1) Byte-flush s1_memmem_twoway directly against PROT_NONE guard page */
        uint8_t *hflush = mem + ps - hl;
        for (size_t k = 0; k < hl; ++k) {
            rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
            hflush[k] = (uint8_t)('a' + (rng % 3u));
        }
        int expected = 0;
        for (size_t pos = 0; pos + nl <= hl; ++pos) {
            if (memcmp(hflush + pos, nbuf, nl) == 0) { expected = 1; break; }
        }
        if (s1_memmem_twoway(hflush, hl, nbuf, nl) != expected) _exit(5);

        /* 2) 8-byte-aligned S1Str right before PROT_NONE guard page (strict-mode compliant) */
        size_t tot = sizeof(S1RcHdr) + sizeof(int64_t) + hl;
        uint8_t *b = (uint8_t *)(((uintptr_t)(mem + ps - tot)) & ~(uintptr_t)7u);
        S1RcHdr *h2 = (S1RcHdr *)b;
        h2->rc = S1_RC_IMMORTAL;
        h2->meta = s1_meta_pack(S1_KIND_STR, 0u, 0u);
        S1Str *s2 = (S1Str *)(h2 + 1);
        s2->len = (int64_t)hl;
        memmove(s2->bytes, hflush, hl);
        S1Str *ns = s1_str_alloc((int64_t)nl);
        memcpy(ns->bytes, nbuf, nl);
        s1_str_finalize_ascii(ns);
        int64_t r = s1_str_contains((int64_t)(uintptr_t)s2, (int64_t)(uintptr_t)ns);
        s1_rc_drop((int64_t)(uintptr_t)ns);
        if (r != expected) _exit(4);
    }
    munmap(mem, (size_t)ps * 2u);
    _exit(0);
}

static void test_c64(void) {
    int64_t live0 = s1_exact_live_objects();
    int rc = -1, sig = 0;
    run_in_child(c64_guard_page_child, &rc, &sig);
    AUD_CHECK("C64", sig == 0 && rc == 0, "s1_str_contains guard-page & 50k random pairs must not crash or return false true");
    AUD_CHECK("C64", s1_exact_live_objects() == live0, "C64 zero leaks");
}

/* =========================================================================
 * C70: rt_shim_ecs_v091.h (5 sub-bugs)
 * ========================================================================= */
static void c70_oob_width_get_child(void) {
    const int64_t OOB = 999;
    int64_t u = s1_arr_unboxed_new(2, 4);
    int64_t f0[2] = {10, 20};
    u = s1_arr_unboxed_push_n(u, 2, f0);
    S1Word gbad = s1_arr_unboxed_get_field(u, 0, 5000, 4999, OOB);
    int ok = (gbad.tag == OOB);
    s1_rc_dup(u);
    S1Word sbad = s1_arr_unboxed_set_field(u, 0, 5000, 4999, 1, OOB);
    ok = ok && (sbad.tag == OOB);
    s1_arr_unboxed_drop(u);
    if (!ok || s1_exact_live_objects() != 0) _exit(2);
    _exit(0);
}

static void c70_push_unboxed_generic_child(void) {
    int64_t u = s1_arr_unboxed_new(3, 4);
    int64_t fs[3] = {10, 20, 30};
    u = s1_arr_unboxed_push_n(u, 3, fs);
    s1_rc_dup(u);
    /* Generic push on unboxed array MUST fail closed (abort/trap) rather than producing truncated ordinary array */
    int64_t bad = s1_arr_push_rc(u, 999, 0);
    (void)bad;
    _exit(0);
}

static void c70_push_wrong_width_child(void) {
    int64_t u = s1_arr_unboxed_new(1, 4);
    int64_t fs[4] = {1, 2, 3, 4};
    int64_t bad = s1_arr_unboxed_push_n(u, 4, fs);
    (void)bad;
    _exit(0);
}

static void test_c70(void) {
    int64_t live0 = s1_exact_live_objects();
    const int64_t OOB = 999;

    /* C70.1: take_slot & put_slot must refuse packed [f32] and @unboxed arrays */
    {
        int64_t pf = s1_arr_f32_new(5);
        for (int i = 0; i < 5; ++i) {
            pf = s1_arr_f32_push_f64_bits(pf, s1_f64_to_bits(1.5 + (double)i));
        }
        int64_t taken = -1;
        S1Word tw = s1_arr_take_slot(pf, 2, OOB, &taken);
        AUD_CHECK("C70.1", tw.tag == OOB && taken == 0, "take_slot must refuse packed [f32]");
        s1_rc_dup(pf);
        S1Word pw = s1_arr_put_slot(pf, 2, 0, 0, OOB, 0);
        AUD_CHECK("C70.1", pw.tag == OOB, "put_slot must refuse packed [f32]");
        AUD_CHECK("C70.1", s1_f64_from_bits(s1_arr_f32_get_f64_bits(pf, 2)) == 3.5, "packed [f32] uncorrupted");
        s1_arr_f32_drop(pf);

        int64_t ub = s1_arr_unboxed_new(3, 4);
        int64_t s0[3] = {100, 101, 102};
        int64_t s1[3] = {200, 201, 202};
        int64_t s2[3] = {300, 301, 302};
        ub = s1_arr_unboxed_push_n(ub, 3, s0);
        ub = s1_arr_unboxed_push_n(ub, 3, s1);
        ub = s1_arr_unboxed_push_n(ub, 3, s2);
        S1Word tu = s1_arr_take_slot(ub, 2, OOB, &taken);
        AUD_CHECK("C70.1", tu.tag == OOB && taken == 0, "take_slot must refuse @unboxed");
        s1_rc_dup(ub);
        S1Word pu = s1_arr_put_slot(ub, 2, 7777, 0, OOB, 0);
        AUD_CHECK("C70.1", pu.tag == OOB, "put_slot must refuse @unboxed");
        AUD_CHECK("C70.1", s1_arr_unboxed_get_field(ub, 0, 3, 2, OOB).val == 102, "unboxed elem 0 field 2 uncorrupted");
        AUD_CHECK("C70.1", s1_arr_unboxed_get_field(ub, 1, 3, 0, OOB).val == 200, "unboxed elem 1 field 0 uncorrupted");
        s1_arr_unboxed_drop(ub);
    }

    /* C70.2: s1_arr_eq on unboxed structs differing only in last field & packed f32; generic push refuses */
    {
        int64_t u1 = s1_arr_unboxed_new(3, 4);
        int64_t u2 = s1_arr_unboxed_new(3, 4);
        int64_t a0[3] = {1, 2, 3}, a1[3] = {4, 5, 6}, a1_diff[3] = {4, 5, 999};
        u1 = s1_arr_unboxed_push_n(u1, 3, a0);
        u1 = s1_arr_unboxed_push_n(u1, 3, a1);
        u2 = s1_arr_unboxed_push_n(u2, 3, a0);
        u2 = s1_arr_unboxed_push_n(u2, 3, a1_diff);
        AUD_CHECK("C70.2", s1_arr_eq(u1, u2) == 0, "s1_arr_eq must compare all len*elem_words fields of unboxed arrays");
        int64_t u3 = s1_arr_unboxed_new(3, 4);
        u3 = s1_arr_unboxed_push_n(u3, 3, a0);
        u3 = s1_arr_unboxed_push_n(u3, 3, a1);
        AUD_CHECK("C70.2", s1_arr_eq(u1, u3) == 1, "s1_arr_eq on identical unboxed arrays == 1");
        s1_arr_unboxed_drop(u1);
        s1_arr_unboxed_drop(u2);
        s1_arr_unboxed_drop(u3);

        int rc = -1, sig = 0;
        run_in_child(c70_push_unboxed_generic_child, &rc, &sig);
        AUD_CHECK("C70.2", sig != 0 || rc != 0, "s1_arr_push_rc on unboxed array must trap/fail");
    }

    /* C70.3: BigInt fields in @unboxed structs released on drop and dup'd on CoW clone */
    {
        int64_t live_bi0 = s1_exact_live_objects();
        int64_t u = s1_arr_unboxed_new(2, 4);
        int64_t bi1 = make_bi_2pow_plus(72, 1);
        int64_t bi2 = make_bi_2pow_plus(72, 2);
        int64_t f0[2] = {bi1, 42};
        u = s1_arr_unboxed_push_n(u, 2, f0);
        s1_rc_dup(u); /* share u so CoW triggers */
        S1Word sw = s1_arr_unboxed_set_field(u, 0, 2, 1, 99, OOB);
        AUD_CHECK("C70.3", sw.tag == 0 && sw.val != u, "unboxed CoW clone on BigInt struct");
        int64_t u2 = sw.val;
        /* Update BigInt field in-place on u2 */
        S1Word sw2 = s1_arr_unboxed_set_field(u2, 0, 2, 0, bi2, OOB);
        AUD_CHECK("C70.3", sw2.tag == 0, "unboxed set_field BigInt ok");
        u2 = sw2.val;
        s1_arr_unboxed_drop(u2);
        s1_arr_unboxed_drop(u);
        AUD_CHECK("C70.3", s1_exact_live_objects() == live_bi0, "BigInt fields in @unboxed structs must leak 0 objects");
    }

    /* C70.4: caller elem_words validated against stored elem_words */
    {
        int rc = -1, sig = 0;
        run_in_child(c70_oob_width_get_child, &rc, &sig);
        AUD_CHECK("C70.4", sig == 0 && rc == 0, "get_field/set_field width mismatch must return oob_tag without crash");

        run_in_child(c70_push_wrong_width_child, &rc, &sig);
        AUD_CHECK("C70.4", sig != 0 || rc != 0, "push_n width mismatch must fail");
    }

    /* C70.5: borrowed slice keeps memory alive across push/reallocation of original array */
    {
        int64_t a = s1_arr_empty();
        for (int64_t i = 0; i < 8; ++i) a = s1_arr_push_rc(a, i + 100, 0);
        int64_t orig = a;
        S1BorrowedSlice sl = s1_arr_borrowed_slice(a);
        const int64_t *p = (const int64_t *)sl.ptr;
        /* Push 1 element to force capacity growth 8 -> 16 (which frees old buffer if rc==1!) */
        int64_t a2 = s1_arr_push_rc(a, 108, 0);
        int ok = 1;
        for (int64_t i = 0; i < 8; ++i) {
            if (p[i] != i + 100) ok = 0;
        }
        AUD_CHECK("C70.5", ok, "borrowed slice memory must stay alive and uncorrupted after push on original array");
        s1_arr_borrowed_release(orig, sl.view);
        s1_rc_drop(a2);
    }

    AUD_CHECK("C70", s1_exact_live_objects() == live0, "C70 zero leaks");
}

/* =========================================================================
 * C85: s1_unbox_any_tagged crashes on ints >= 65536 divisible by 8
 * ========================================================================= */
static void c85_child(void) {
    const int64_t vals[] = {
        0, 5, 65535, 65536, 65537, 65540, 65544, 65552,
        1000000, 4200000, 1000000000LL, (1LL << 31) - 1,
        (1LL << 32), 100000000000000LL, (1LL << 47) - 8, (1LL << 48), -65536
    };
    for (size_t i = 0; i < sizeof(vals) / sizeof(vals[0]); ++i) {
        S1Word w = s1_unbox_any_tagged(vals[i]);
        if (w.tag != 0 || w.val != vals[i]) _exit(2);
    }
    /* Real heap string */
    int64_t s = make_str("hello_c85");
    S1Word ws = s1_unbox_any_tagged(s);
    if (ws.tag != 0 || ws.val != s) _exit(3);
    s1_rc_drop(ws.val);
    s1_rc_drop(s);

    /* Real boxed tagged union (S1_KIND_PAIR) */
    int64_t s2 = make_str("payload");
    int64_t pr = s1_box_pair_rc(42, s2, S1_PAIR_W1_RC);
    S1Word wp = s1_unbox_any_tagged(pr);
    if (wp.tag != 42 || wp.val != s2) _exit(4);
    s1_rc_drop(wp.val);
    s1_rc_drop(pr);

    /* Real BigInt */
    int64_t bi = make_bi_2pow_plus(72, 7);
    S1Word wb = s1_unbox_any_tagged(bi);
    if (wb.tag != 0 || s1_scalar_cmp(wb.val, bi) != 0) _exit(5);
    s1_int_drop(wb.val);
    s1_int_drop(bi);

    if (s1_exact_live_objects() != 0) _exit(6);
    _exit(0);
}

static void test_c85(void) {
    int rc = -1, sig = 0;
    run_in_child(c85_child, &rc, &sig);
    AUD_CHECK("C85", sig == 0 && rc == 0, "s1_unbox_any_tagged must handle 65536..2^47 ints without SIGSEGV and still unbox real RC/pairs");
}

/* =========================================================================
 * C86: Set.union / intersect / diff on non-text RC objects (tuples, structs, atoms, arrays)
 * ========================================================================= */
static void c86_child(void) {
    /* 1. Tuples (int, Utf8String) */
    int64_t a = 0, b = 0;
    for (int i = 1; i <= 2; ++i) {
        int64_t t = s1_box_alloc(2, 2); /* (int, Str) */
        ((int64_t *)(uintptr_t)t)[0] = i;
        ((int64_t *)(uintptr_t)t)[1] = make_str("z");
        a = s1_map_set_rc(a, t, 1, -1, 1);
    }
    for (int i = 2; i <= 3; ++i) {
        int64_t t = s1_box_alloc(2, 2);
        ((int64_t *)(uintptr_t)t)[0] = i;
        ((int64_t *)(uintptr_t)t)[1] = make_str("z");
        b = s1_map_set_rc(b, t, 1, -1, 1);
    }
    int64_t u = s1_set_union(a, b);
    int64_t inter = s1_set_intersect(a, b);
    int64_t diff = s1_set_diff(a, b);

    int64_t q1 = s1_box_alloc(2, 2); ((int64_t *)(uintptr_t)q1)[0] = 1; ((int64_t *)(uintptr_t)q1)[1] = make_str("z");
    int64_t q2 = s1_box_alloc(2, 2); ((int64_t *)(uintptr_t)q2)[0] = 2; ((int64_t *)(uintptr_t)q2)[1] = make_str("z");
    int64_t q3 = s1_box_alloc(2, 2); ((int64_t *)(uintptr_t)q3)[0] = 3; ((int64_t *)(uintptr_t)q3)[1] = make_str("z");

    int ok = (s1_map_len(u) == 3 && s1_coll_contains(u, q1) && s1_coll_contains(u, q2) && s1_coll_contains(u, q3)
              && s1_map_len(inter) == 1 && s1_coll_contains(inter, q2) && !s1_coll_contains(inter, q1)
              && s1_map_len(diff) == 1 && s1_coll_contains(diff, q1) && !s1_coll_contains(diff, q2));
    s1_rc_drop(q1); s1_rc_drop(q2); s1_rc_drop(q3);
    s1_rc_drop(u); s1_rc_drop(inter); s1_rc_drop(diff);
    s1_rc_drop(a); s1_rc_drop(b);
    if (!ok) _exit(2);

    /* 2. Boxed atoms (#red | #green | #blue represented as S1_KIND_PAIR(tag, 0)) */
    int64_t sa = s1_map_set_rc(0, s1_box_pair_rc(101, 0, S1_PAIR_NONE), 1, -1, 1);
    sa = s1_map_set_rc(sa, s1_box_pair_rc(103, 0, S1_PAIR_NONE), 1, -1, 1);
    int64_t sb = s1_map_set_rc(0, s1_box_pair_rc(101, 0, S1_PAIR_NONE), 1, -1, 1);
    sb = s1_map_set_rc(sb, s1_box_pair_rc(102, 0, S1_PAIR_NONE), 1, -1, 1);
    int64_t su = s1_set_union(sa, sb);
    int64_t si = s1_set_intersect(sa, sb);
    int64_t sd = s1_set_diff(sa, sb);
    int64_t red = s1_box_pair_rc(101, 0, S1_PAIR_NONE);
    int64_t grn = s1_box_pair_rc(102, 0, S1_PAIR_NONE);
    int64_t blu = s1_box_pair_rc(103, 0, S1_PAIR_NONE);
    int ok2 = (s1_map_len(su) == 3 && s1_coll_contains(su, red) && s1_coll_contains(su, grn) && s1_coll_contains(su, blu)
               && s1_map_len(si) == 1 && s1_coll_contains(si, red)
               && s1_map_len(sd) == 1 && s1_coll_contains(sd, blu));
    s1_rc_drop(red); s1_rc_drop(grn); s1_rc_drop(blu);
    s1_rc_drop(su); s1_rc_drop(si); s1_rc_drop(sd);
    s1_rc_drop(sa); s1_rc_drop(sb);
    if (!ok2) _exit(3);

    /* 3. Arrays [int] as set elements */
    int64_t ar1 = s1_arr_push_rc(s1_arr_push_rc(s1_arr_empty(), 1, 0), 2, 0);
    int64_t ar2 = s1_arr_push_rc(s1_arr_push_rc(s1_arr_empty(), 3, 0), 4, 0);
    int64_t ar1b = s1_arr_push_rc(s1_arr_push_rc(s1_arr_empty(), 1, 0), 2, 0);
    int64_t s_a = s1_map_set_rc(0, ar1, 1, -1, 1);
    int64_t s_b = s1_map_set_rc(s1_map_set_rc(0, ar1b, 1, -1, 1), ar2, 1, -1, 1);
    int64_t s_u = s1_set_union(s_a, s_b);
    int64_t s_i = s1_set_intersect(s_a, s_b);
    int64_t s_d = s1_set_diff(s_b, s_a);
    int ok3 = (s1_map_len(s_u) == 2 && s1_map_len(s_i) == 1 && s1_map_len(s_d) == 1);
    s1_rc_drop(s_u); s1_rc_drop(s_i); s1_rc_drop(s_d);
    s1_rc_drop(s_a); s1_rc_drop(s_b);
    if (!ok3) _exit(4);

    if (s1_exact_live_objects() != 0) _exit(5);
    _exit(0);
}

static void test_c86(void) {
    int rc = -1, sig = 0;
    run_in_child(c86_child, &rc, &sig);
    AUD_CHECK("C86", sig == 0 && rc == 0, "Set.union/intersect/diff on tuples, boxed atoms, arrays must be exact and strict-clean");
}

/* =========================================================================
 * C67: BigInt UAF in arr_any/all/only/count_pred/flat_map/group/partition/
 *      only_pred/delay_n/map_keys/map_vals/map_invert/map_map_vals/set_ops
 * ========================================================================= */
static int64_t clo_eq5(int64_t env, int64_t v) {
    (void)env;
    int64_t r = s1_int_cmp_slow(v, 5, 4);
    s1_int_drop(v);
    return r;
}

static int64_t clo_is_even(int64_t env, int64_t v) {
    (void)env;
    int64_t r = s1_math_is_even(v);
    s1_int_drop(v);
    return r;
}

static int64_t clo_id_bi(int64_t env, int64_t v) {
    (void)env;
    return v; /* takes ownership, returns ownership */
}

static int64_t clo_singleton_arr(int64_t env, int64_t v) {
    (void)env;
    return s1_arr_push_rc(s1_arr_empty(), v, 0);
}

static void c67_child(void) {
    int64_t a = s1_arr_empty();
    a = s1_arr_push_rc(a, make_bi_2pow_plus(72, 1), 0);
    a = s1_arr_push_rc(a, make_bi_2pow_plus(72, 2), 0);
    a = s1_arr_push_rc(a, make_bi_2pow_plus(72, 3), 0);

    int64_t c_eq5 = s1_box_pair_rc((int64_t)(uintptr_t)clo_eq5, 0, S1_PAIR_NONE);
    int64_t c_even = s1_box_pair_rc((int64_t)(uintptr_t)clo_is_even, 0, S1_PAIR_NONE);
    int64_t c_id = s1_box_pair_rc((int64_t)(uintptr_t)clo_id_bi, 0, S1_PAIR_NONE);
    int64_t c_sing = s1_box_pair_rc((int64_t)(uintptr_t)clo_singleton_arr, 0, S1_PAIR_NONE);

    if (s1_arr_any(a, c_eq5) != 0) _exit(2);
    if (s1_arr_all(a, c_eq5) != 0) _exit(3);
    if (s1_arr_count_pred(a, c_even) != 1) _exit(4);
    S1Word op = s1_arr_only_pred(a, c_even, 91, 92);
    if (op.tag != 0) _exit(5);
    int64_t e2 = make_bi_2pow_plus(72, 2);
    if (!s1_int_cmp_slow(op.val, e2, 4)) _exit(6);
    s1_int_drop(op.val);
    s1_int_drop(e2);

    int64_t fm = s1_arr_flat_map(a, c_sing);
    int64_t part = s1_arr_partition(a, c_even);
    int64_t del = s1_arr_delay_n(a, 1);
    int64_t grp = s1_arr_group(a, c_id, 0);

    /* Allocate new BigInts to overwrite any prematurely freed slots */
    int64_t x = make_bi_2pow_plus(72, 101);
    int64_t y = make_bi_2pow_plus(72, 201);
    int64_t w = make_bi_2pow_plus(72, 301);

    int64_t exp0 = make_bi_2pow_plus(72, 1);
    int64_t got0 = s1_arr_get_unchecked(a, 0);
    int ok = (s1_int_cmp_slow(got0, exp0, 4) != 0);
    s1_int_drop(got0);
    s1_int_drop(exp0);
    s1_int_drop(x); s1_int_drop(y); s1_int_drop(w);
    s1_rc_drop(fm); s1_rc_drop(part); s1_rc_drop(del); s1_rc_drop(grp);

    /* s1_arr_only on 1-elem BigInt array */
    int64_t a1 = s1_arr_push_rc(s1_arr_empty(), make_bi_2pow_plus(72, 9), 0);
    S1Word ow = s1_arr_only(a1, 91, 92);
    int64_t e9 = make_bi_2pow_plus(72, 9);
    if (ow.tag != 0 || !s1_int_cmp_slow(ow.val, e9, 4)) ok = 0;
    s1_int_drop(ow.val); s1_int_drop(e9);
    s1_rc_drop(a1);

    /* Map keys/vals/invert/map_vals & Set union/intersect/diff with BigInts */
    int64_t m = s1_map_set_rc(0, make_bi_2pow_plus(72, 10), make_bi_2pow_plus(72, 20), 0, 0);
    m = s1_map_set_rc(m, make_bi_2pow_plus(72, 11), make_bi_2pow_plus(72, 21), 0, 0);
    int64_t ks = s1_map_to_keys_arr(m);
    int64_t vs = s1_map_to_vals_arr(m);
    int64_t inv = s1_map_invert(m, 0, 0);
    int64_t mm = s1_map_map_vals(m, c_id);
    s1_rc_drop(ks); s1_rc_drop(vs); s1_rc_drop(inv); s1_rc_drop(mm);
    int64_t k10 = make_bi_2pow_plus(72, 10);
    if (!s1_map_contains(m, k10, 0)) ok = 0;
    s1_int_drop(k10);

    int64_t m2 = s1_map_set_rc(0, make_bi_2pow_plus(72, 11), 1, 0, 0);
    m2 = s1_map_set_rc(m2, make_bi_2pow_plus(72, 12), 1, 0, 0);
    int64_t su = s1_set_union(m, m2);
    int64_t si = s1_set_intersect(m, m2);
    int64_t sd = s1_set_diff(m, m2);
    if (s1_map_len(su) != 3 || s1_map_len(si) != 1 || s1_map_len(sd) != 1) ok = 0;
    s1_rc_drop(su); s1_rc_drop(si); s1_rc_drop(sd);
    s1_rc_drop(m); s1_rc_drop(m2);
    s1_rc_drop(a);
    s1_rc_drop(c_eq5); s1_rc_drop(c_even); s1_rc_drop(c_id); s1_rc_drop(c_sing);

    if (!ok) _exit(7);
    if (s1_exact_live_objects() != 0) _exit(8);
    _exit(0);
}

static void test_c67(void) {
    int rc = -1, sig = 0;
    run_in_child(c67_child, &rc, &sig);
    AUD_CHECK("C67", sig == 0 && rc == 0, "BigInt elements must not UAF/corrupt in arr/map/set HOFs & set ops");
}

/* =========================================================================
 * C68 & C88: IntervalSet BigInt support + IntervalSet.len() cardinality
 * ========================================================================= */
static void test_c68_c88(void) {
    int64_t live0 = s1_exact_live_objects();

    /* C68.1: [0..=2^72+1].contains(9000000000000000000) == 1 */
    {
        int64_t hi = make_bi_2pow_plus(72, 1);
        int64_t rng = s1_interval_from_range(0, hi);
        s1_int_drop(hi);
        int64_t arr = s1_arr_push_rc(s1_arr_empty(), rng, 1);
        int64_t is = s1_iset_from_arr_ranges(arr);
        AUD_CHECK("C68", s1_coll_contains(is, 9000000000000000000LL) == 1, "[0..=2^72+1].contains(9e18) == true");
        AUD_CHECK("C68", s1_coll_contains(is, -1) == 0, "[0..=2^72+1].contains(-1) == false");
        s1_rc_drop(arr);
        s1_rc_drop(is);
    }
    /* C68.2: [-(2^72+1)..=5].contains(3) == 1 */
    {
        int64_t lo = make_bi_neg_2pow_plus(72, 1);
        int64_t rng = s1_interval_from_range(lo, 5);
        s1_int_drop(lo);
        int64_t arr = s1_arr_push_rc(s1_arr_empty(), rng, 1);
        int64_t is = s1_iset_from_arr_ranges(arr);
        AUD_CHECK("C68", s1_coll_contains(is, 3) == 1, "[-(2^72+1)..=5].contains(3) == true");
        AUD_CHECK("C68", s1_coll_contains(is, 6) == 0, "[-(2^72+1)..=5].contains(6) == false");
        s1_rc_drop(arr);
        s1_rc_drop(is);
    }
    /* C68.3: [2^72+1, 2^72+2, 2^72+3].contains(2^72+101) == 0 */
    {
        int64_t arr = s1_arr_empty();
        arr = s1_arr_push_rc(arr, make_bi_2pow_plus(72, 1), 0);
        arr = s1_arr_push_rc(arr, make_bi_2pow_plus(72, 2), 0);
        arr = s1_arr_push_rc(arr, make_bi_2pow_plus(72, 3), 0);
        int64_t is = s1_iset_from_arr_ints(arr);
        int64_t q_hit = make_bi_2pow_plus(72, 2);
        int64_t q_miss = make_bi_2pow_plus(72, 101);
        AUD_CHECK("C68", s1_coll_contains(is, q_hit) == 1, "BigInt set contains 2^72+2");
        AUD_CHECK("C68", s1_coll_contains(is, q_miss) == 0, "BigInt set does not contain 2^72+101");
        AUD_CHECK("C68", s1_iset_interval_count(is) == 1, "consecutive BigInts coalesce to 1 interval");
        s1_int_drop(q_hit); s1_int_drop(q_miss);
        s1_rc_drop(arr);
        s1_rc_drop(is);
    }
    /* C88: IntervalSet.len() returns cardinality (elements), interval_count() returns intervals */
    {
        int64_t a_arr = s1_arr_empty();
        a_arr = s1_arr_push_rc(a_arr, s1_interval_from_range(0, 10), 1);
        a_arr = s1_arr_push_rc(a_arr, s1_interval_from_range(20, 30), 1);
        int64_t a = s1_iset_from_arr_ranges(a_arr);
        int64_t b_arr = s1_arr_push_rc(s1_arr_empty(), s1_interval_from_range(5, 25), 1);
        int64_t b = s1_iset_from_arr_ranges(b_arr);
        int64_t u = s1_set_union(a, b);
        int64_t inter = s1_set_intersect(a, b);
        int64_t d = s1_set_diff(a, b);
        AUD_CHECK("C88", s1_iset_len(a) == 22, "IntervalSet([0..=10, 20..=30]).len == 22");
        AUD_CHECK("C88", s1_map_len(a) == 2 && s1_any_len(a) == 2, "C123: s1_map_len/s1_any_len stay plain counts");
        AUD_CHECK("C88", s1_iset_interval_count(a) == 2, "interval_count == 2");
        AUD_CHECK("C88", s1_iset_len(u) == 31 && s1_iset_interval_count(u) == 1, "union len == 31");
        AUD_CHECK("C88", s1_iset_len(inter) == 12 && s1_iset_interval_count(inter) == 2, "inter len == 12");
        AUD_CHECK("C88", s1_iset_len(d) == 10, "diff len == 10");
        s1_rc_drop(a_arr); s1_rc_drop(b_arr);
        s1_rc_drop(a); s1_rc_drop(b); s1_rc_drop(u); s1_rc_drop(inter); s1_rc_drop(d);
    }

    AUD_CHECK("C68/C88", s1_exact_live_objects() == live0, "C68/C88 zero leaks");
}

/* =========================================================================
 * C87: xs.group(f) with struct keys containing RC fields (key_kind == 0 ABI)
 * ========================================================================= */
static int64_t clo_wrap_wt(int64_t env, int64_t s) {
    (void)env;
    /* struct WT { x: Utf8String } -> 1-word box with RC mask 1 */
    int64_t bx = s1_box_alloc(1, 1);
    ((int64_t *)(uintptr_t)bx)[0] = s; /* takes ownership of s */
    return bx;
}

static void test_c87(void) {
    int64_t live0 = s1_exact_live_objects();
    int64_t xs = s1_arr_empty();
    xs = s1_arr_push_rc(xs, make_str("b"), 1);
    xs = s1_arr_push_rc(xs, make_str("a"), 1);
    xs = s1_arr_push_rc(xs, make_str("b"), 1);
    int64_t clo = s1_box_pair_rc((int64_t)(uintptr_t)clo_wrap_wt, 0, S1_PAIR_NONE);

    /* Compiler passes key_kind = 0 for struct keys! */
    int64_t m = s1_arr_group(xs, clo, 0);
    AUD_CHECK("C87", s1_map_len(m) == 2, "group by WT(x: v) must produce 2 groups, not 3");

    int64_t probe = s1_box_alloc(1, 1);
    ((int64_t *)(uintptr_t)probe)[0] = make_str("b");
    S1Word got = s1_map_get(m, probe, 0, -1);
    AUD_CHECK("C87", got.tag == 0 && s1_map_len(got.val) == 2, "get(WT('b')) must find bucket of size 2");
    if (got.tag == 0) s1_rc_drop(got.val);
    s1_rc_drop(probe);
    s1_rc_drop(m);
    s1_rc_drop(clo);
    s1_rc_drop(xs);
    AUD_CHECK("C87", s1_exact_live_objects() == live0, "C87 zero leaks (struct keys freed)");
}

/* =========================================================================
 * C71: s1_codec_apply and s1_serialize_bytes fail closed on unsupported grammar structs
 * ========================================================================= */
static void c71_codec_apply_child(void) {
    int64_t bx = s1_box_alloc(3, 0);
    ((int64_t *)(uintptr_t)bx)[0] = 4;
    ((int64_t *)(uintptr_t)bx)[1] = 5;
    ((int64_t *)(uintptr_t)bx)[2] = 258;
    int64_t r = s1_codec_apply(0, bx);
    (void)r;
    _exit(0);
}

static void c71_serialize_bytes_child(void) {
    int64_t bx = s1_box_alloc(3, 0);
    ((int64_t *)(uintptr_t)bx)[0] = 4;
    ((int64_t *)(uintptr_t)bx)[1] = 5;
    ((int64_t *)(uintptr_t)bx)[2] = 258;
    int64_t r = s1_serialize_bytes(bx);
    (void)r;
    _exit(0);
}

static void test_c71(void) {
    int rc = -1, sig = 0;
    run_in_child(c71_codec_apply_child, &rc, &sig);
    AUD_CHECK("C71", sig != 0 || rc != 0, "s1_codec_apply must abort instead of returning serialize_text");
    run_in_child(c71_serialize_bytes_child, &rc, &sig);
    AUD_CHECK("C71", sig != 0 || rc != 0, "s1_serialize_bytes on struct must fail closed instead of writing printed text");
}

/* =========================================================================
 * C72: nested_fix with Utf8String and BigInt nodes
 * ========================================================================= */
static void test_c72(void) {
    int64_t live0 = s1_exact_live_objects();

    /* 1. Runtime-built Utf8String nodes */
    {
        int64_t e_tup = s1_box_alloc(3, 3); /* ("n1", "b1", 1) */
        ((int64_t *)(uintptr_t)e_tup)[0] = make_str("n1");
        ((int64_t *)(uintptr_t)e_tup)[1] = make_str("b1");
        ((int64_t *)(uintptr_t)e_tup)[2] = 1;
        int64_t e_arr = s1_arr_push_rc(s1_arr_empty(), e_tup, 1);
        int64_t ez = s1_zset_from_arr(e_arr);
        s1_rc_drop(e_arr);
        int64_t edges = s1_arr_push_rc(s1_arr_empty(), ez, 1);

        int64_t s_tup = s1_box_alloc(3, 1); /* ("n1", 0, 1) - distinct Str allocation! */
        ((int64_t *)(uintptr_t)s_tup)[0] = make_str("n1");
        ((int64_t *)(uintptr_t)s_tup)[1] = 0;
        ((int64_t *)(uintptr_t)s_tup)[2] = 1;
        int64_t s_arr = s1_arr_push_rc(s1_arr_empty(), s_tup, 1);
        int64_t sz = s1_zset_from_arr(s_arr);
        s1_rc_drop(s_arr);
        int64_t seeds = s1_arr_push_rc(s1_arr_empty(), sz, 1);

        S1Word res = s1_nested_fix_checked(edges, seeds, 16, 99);
        AUD_CHECK("C72", res.tag == 0, "nested_fix with string nodes converges");
        if (res.tag == 0) {
            int64_t r0 = s1_arr_get_unchecked(res.val, 0);
            int64_t qn = make_str("n1"), qb = make_str("b1");
            AUD_CHECK("C72", s1_map_len(r0) == 2 && s1_map_contains(r0, qn, 1) && s1_map_contains(r0, qb, 1),
                      "nested_fix reaches both n1 and b1 by UTF-8 content");
            int64_t txt = s1_serialize_text(r0);
            int64_t exp = make_str("{b1:1,n1:1}");
            AUD_CHECK("C72", s1_str_eq(txt, exp) == 1, "nested_fix string result prints as {b1:1,n1:1}");
            s1_rc_drop(txt); s1_rc_drop(exp);
            s1_rc_drop(qn); s1_rc_drop(qb);
            s1_rc_drop(r0);
            s1_rc_drop(res.val);
        }
        s1_rc_drop(edges);
        s1_rc_drop(seeds);
    }

    /* 2. BigInt nodes (2^63 + 5 -> 2^63 + 6) */
    {
        int64_t e_tup = s1_box_alloc(3, 0);
        ((int64_t *)(uintptr_t)e_tup)[0] = make_bi_2pow_plus(63, 5);
        ((int64_t *)(uintptr_t)e_tup)[1] = make_bi_2pow_plus(63, 6);
        ((int64_t *)(uintptr_t)e_tup)[2] = 1;
        int64_t e_arr = s1_arr_push_rc(s1_arr_empty(), e_tup, 1);
        int64_t ez = s1_zset_from_arr(e_arr);
        s1_rc_drop(e_arr);
        int64_t edges = s1_arr_push_rc(s1_arr_empty(), ez, 1);

        int64_t s_tup = s1_box_alloc(3, 0);
        ((int64_t *)(uintptr_t)s_tup)[0] = make_bi_2pow_plus(63, 5);
        ((int64_t *)(uintptr_t)s_tup)[1] = 0;
        ((int64_t *)(uintptr_t)s_tup)[2] = 1;
        int64_t s_arr = s1_arr_push_rc(s1_arr_empty(), s_tup, 1);
        int64_t sz = s1_zset_from_arr(s_arr);
        s1_rc_drop(s_arr);
        int64_t seeds = s1_arr_push_rc(s1_arr_empty(), sz, 1);

        S1Word res = s1_nested_fix_checked(edges, seeds, 16, 99);
        AUD_CHECK("C72", res.tag == 0, "nested_fix with BigInt nodes converges");
        if (res.tag == 0) {
            int64_t r0 = s1_arr_get_unchecked(res.val, 0);
            int64_t q5 = make_bi_2pow_plus(63, 5);
            int64_t q6 = make_bi_2pow_plus(63, 6);
            AUD_CHECK("C72", s1_map_len(r0) == 2 && s1_map_contains(r0, q5, 0) && s1_map_contains(r0, q6, 0),
                      "nested_fix reaches exact BigInt nodes");
            s1_int_drop(q5); s1_int_drop(q6);
            s1_rc_drop(r0);
            s1_rc_drop(res.val);
        }
        s1_rc_drop(edges);
        s1_rc_drop(seeds);
    }

    AUD_CHECK("C72", s1_exact_live_objects() == live0, "C72 zero leaks");
}

/* =========================================================================
 * C73 & C75: window / sliding_window non-event 4-tuples, BigInt ts, width<=0
 * ========================================================================= */
static void test_c73_c75(void) {
    int64_t live0 = s1_exact_live_objects();

    /* C73.1: [("a1", 1, 2, 3), ("b1", 4, 5, 6)].window(2, 0) -> chunks, NOT event stream */
    {
        int64_t t0 = s1_box_alloc(4, 1); /* field 0 is Str (RC) */
        ((int64_t *)(uintptr_t)t0)[0] = make_str("a1");
        ((int64_t *)(uintptr_t)t0)[1] = 1;
        ((int64_t *)(uintptr_t)t0)[2] = 2;
        ((int64_t *)(uintptr_t)t0)[3] = 3;
        int64_t t1 = s1_box_alloc(4, 1);
        ((int64_t *)(uintptr_t)t1)[0] = make_str("b1");
        ((int64_t *)(uintptr_t)t1)[1] = 4;
        ((int64_t *)(uintptr_t)t1)[2] = 5;
        ((int64_t *)(uintptr_t)t1)[3] = 6;
        int64_t arr = s1_arr_push_rc(s1_arr_push_rc(s1_arr_empty(), t0, 1), t1, 1);
        int64_t w = s1_arr_window_late(arr, 2, 0);
        AUD_CHECK("C73", s1_any_len(w) == 1, "4-tuple with text field 0 must chunk (1 chunk of 2), not event stream");
        int64_t chunk0 = s1_arr_get_unchecked(w, 0);
        AUD_CHECK("C73", s1_hdr_kind(s1_chdr((const void *)(uintptr_t)chunk0)) == S1_KIND_ARR && s1_any_len(chunk0) == 2,
                  "chunk 0 is an array of 2 tuples");
        s1_rc_drop(chunk0);
        s1_rc_drop(w);
        s1_rc_drop(arr);
    }
    /* C73.2: [(1, 1, 2, "p1"), (2, 4, 5, "q1")].window(2, 0) -> chunks, NOT event stream */
    {
        int64_t t0 = s1_box_alloc(4, 8); /* field 3 is Str (RC) */
        ((int64_t *)(uintptr_t)t0)[0] = 1; ((int64_t *)(uintptr_t)t0)[1] = 1;
        ((int64_t *)(uintptr_t)t0)[2] = 2; ((int64_t *)(uintptr_t)t0)[3] = make_str("p1");
        int64_t t1 = s1_box_alloc(4, 8);
        ((int64_t *)(uintptr_t)t1)[0] = 2; ((int64_t *)(uintptr_t)t1)[1] = 4;
        ((int64_t *)(uintptr_t)t1)[2] = 5; ((int64_t *)(uintptr_t)t1)[3] = make_str("q1");
        int64_t arr = s1_arr_push_rc(s1_arr_push_rc(s1_arr_empty(), t0, 1), t1, 1);
        int64_t w = s1_arr_window_late(arr, 2, 0);
        AUD_CHECK("C73", s1_any_len(w) == 1, "4-tuple with text field 3 must chunk, not event stream");
        int64_t chunk0 = s1_arr_get_unchecked(w, 0);
        AUD_CHECK("C73", s1_hdr_kind(s1_chdr((const void *)(uintptr_t)chunk0)) == S1_KIND_ARR, "chunk 0 is array");
        s1_rc_drop(chunk0);
        s1_rc_drop(w);
        s1_rc_drop(arr);
    }
    /* C73.3: BigInt timestamp [(2^63 + 5, 1, 2, 1)].window(10, 0) -> exact BigInt window bounds */
    {
        int64_t ev = s1_box_alloc(4, 0);
        ((int64_t *)(uintptr_t)ev)[0] = make_bi_2pow_plus(63, 5);
        ((int64_t *)(uintptr_t)ev)[1] = 1;
        ((int64_t *)(uintptr_t)ev)[2] = 2;
        ((int64_t *)(uintptr_t)ev)[3] = 1;
        int64_t arr = s1_arr_push_rc(s1_arr_empty(), ev, 1);
        int64_t w = s1_arr_window_late(arr, 10, 0);
        AUD_CHECK("C73", s1_any_len(w) == 1, "BigInt event window returns 1 bucket");
        int64_t b0 = s1_arr_get_unchecked(w, 0);
        const int64_t *bw = (const int64_t *)(uintptr_t)b0;
        /* 2^63 = 9223372036854775808 -> 2^63 + 5 = ...813 -> floor to multiple of 10 = ...810 (2^63 + 2) */
        int64_t exp_start = make_bi_2pow_plus(63, 2);
        int64_t exp_end = make_bi_2pow_plus(63, 12);
        AUD_CHECK("C73", s1_scalar_cmp(bw[0], exp_start) == 0 && s1_scalar_cmp(bw[1], exp_end) == 0,
                  "BigInt timestamp window bounds computed mathematically, not from handle bits");
        s1_int_drop(exp_start); s1_int_drop(exp_end);
        s1_rc_drop(b0);
        s1_rc_drop(w);
        s1_rc_drop(arr);
    }
    /* C75: width <= 0 or slide <= 0 returns empty array, NOT the input array */
    {
        int64_t xs = s1_arr_push_rc(s1_arr_push_rc(s1_arr_push_rc(s1_arr_empty(), 1, 0), 2, 0), 3, 0);
        int64_t w0 = s1_arr_window_late(xs, 0, 0);
        int64_t sw0 = s1_arr_sliding_window_step(xs, 0, 1);
        int64_t sw1 = s1_arr_sliding_window_step(xs, 2, 0);
        AUD_CHECK("C75", s1_any_len(w0) == 0 && s1_any_len(sw0) == 0 && s1_any_len(sw1) == 0,
                  "window/sliding_window with width<=0 or slide<=0 must return empty array");
        s1_rc_drop(w0); s1_rc_drop(sw0); s1_rc_drop(sw1);
        s1_rc_drop(xs);
    }

    AUD_CHECK("C73/C75", s1_exact_live_objects() == live0, "C73/C75 zero leaks");
}

/* =========================================================================
 * C77: wave_validate_graph nested positive-delay loops, edge op checks, DoS
 * ========================================================================= */
static int64_t make_edge5(int64_t u, int64_t v, int64_t op, int64_t din, int64_t dout) {
    int64_t b = s1_box_alloc(5, 0);
    int64_t *w = (int64_t *)(uintptr_t)b;
    w[0] = u; w[1] = v; w[2] = op; w[3] = din; w[4] = dout;
    return b;
}

static void c77_huge_scope_child(void);
static void test_c77(void) {
    int64_t live0 = s1_exact_live_objects();
    const int64_t INV = 77;

    /* Row 1: [0,1,1,0], inner loop with positive inner delay (2,1,1,1,0) -> VALID */
    {
        int64_t sc = s1_arr_empty();
        sc = s1_arr_push_rc(sc, 0, 0); sc = s1_arr_push_rc(sc, 1, 0);
        sc = s1_arr_push_rc(sc, 1, 0); sc = s1_arr_push_rc(sc, 0, 0);
        int64_t ed = s1_arr_empty();
        ed = s1_arr_push_rc(ed, make_edge5(0, 1, 2, 0, 0), 1);
        ed = s1_arr_push_rc(ed, make_edge5(1, 2, 0, 0, 0), 1);
        ed = s1_arr_push_rc(ed, make_edge5(2, 1, 1, 1, 0), 1);
        ed = s1_arr_push_rc(ed, make_edge5(2, 3, 3, 0, 0), 1);
        S1Word r = s1_wave_validate_graph_checked(sc, ed, INV);
        AUD_CHECK("C77", r.tag == 0 && r.val == 1, "nested positive-delay loop (2,1,1,1,0) must be valid");
        s1_rc_drop(sc); s1_rc_drop(ed);
    }
    /* Row 2: [0,1,1,0], inner loop (2,1,1,1,1) -> VALID */
    {
        int64_t sc = s1_arr_empty();
        sc = s1_arr_push_rc(sc, 0, 0); sc = s1_arr_push_rc(sc, 1, 0);
        sc = s1_arr_push_rc(sc, 1, 0); sc = s1_arr_push_rc(sc, 0, 0);
        int64_t ed = s1_arr_empty();
        ed = s1_arr_push_rc(ed, make_edge5(0, 1, 2, 0, 0), 1);
        ed = s1_arr_push_rc(ed, make_edge5(1, 2, 0, 0, 0), 1);
        ed = s1_arr_push_rc(ed, make_edge5(2, 1, 1, 1, 1), 1);
        ed = s1_arr_push_rc(ed, make_edge5(2, 3, 3, 0, 0), 1);
        S1Word r = s1_wave_validate_graph_checked(sc, ed, INV);
        AUD_CHECK("C77", r.tag == 0 && r.val == 1, "nested positive-delay loop (2,1,1,1,1) must be valid");
        s1_rc_drop(sc); s1_rc_drop(ed);
    }
    /* Row 3: [1,1], (0,1,0,0,0), (1,0,1,1,1) -> VALID */
    {
        int64_t sc = s1_arr_push_rc(s1_arr_push_rc(s1_arr_empty(), 1, 0), 1, 0);
        int64_t ed = s1_arr_push_rc(s1_arr_push_rc(s1_arr_empty(), make_edge5(0, 1, 0, 0, 0), 1), make_edge5(1, 0, 1, 1, 1), 1);
        S1Word r = s1_wave_validate_graph_checked(sc, ed, INV);
        AUD_CHECK("C77", r.tag == 0 && r.val == 1, "[1,1] positive-delay loop must be valid");
        s1_rc_drop(sc); s1_rc_drop(ed);
    }
    /* Row 4: [1,0], (0,1,0,0,0) plain edge crossing scopes -> INVALID */
    {
        int64_t sc = s1_arr_push_rc(s1_arr_push_rc(s1_arr_empty(), 1, 0), 0, 0);
        int64_t ed = s1_arr_push_rc(s1_arr_empty(), make_edge5(0, 1, 0, 0, 0), 1);
        S1Word r = s1_wave_validate_graph_checked(sc, ed, INV);
        AUD_CHECK("C77", r.tag == INV, "plain edge changing scope [1->0] must be invalid");
        s1_rc_drop(sc); s1_rc_drop(ed);
    }
    /* Existing regression tests: ok_graph VALID and bad_cycle INVALID */
    {
        int64_t sc = s1_arr_empty();
        sc = s1_arr_push_rc(sc, 0, 0); sc = s1_arr_push_rc(sc, 1, 0);
        sc = s1_arr_push_rc(sc, 1, 0); sc = s1_arr_push_rc(sc, 0, 0);
        int64_t ok_ed = s1_arr_empty();
        ok_ed = s1_arr_push_rc(ok_ed, make_edge5(0, 1, 2, 0, 0), 1);
        ok_ed = s1_arr_push_rc(ok_ed, make_edge5(1, 2, 1, 1, 1), 1);
        ok_ed = s1_arr_push_rc(ok_ed, make_edge5(2, 3, 3, 0, 0), 1);
        ok_ed = s1_arr_push_rc(ok_ed, make_edge5(3, 0, 1, 0, 1), 1);
        AUD_CHECK("C77", s1_wave_validate_graph_checked(sc, ok_ed, INV).tag == 0, "existing ok_graph stays valid");

        int64_t bad_ed = s1_arr_empty();
        bad_ed = s1_arr_push_rc(bad_ed, make_edge5(0, 1, 2, 0, 0), 1);
        bad_ed = s1_arr_push_rc(bad_ed, make_edge5(1, 2, 1, 1, 1), 1);
        bad_ed = s1_arr_push_rc(bad_ed, make_edge5(2, 3, 3, 0, 0), 1);
        bad_ed = s1_arr_push_rc(bad_ed, make_edge5(3, 0, 0, 0, 0), 1);
        AUD_CHECK("C77", s1_wave_validate_graph_checked(sc, bad_ed, INV).tag == INV, "existing bad_cycle stays invalid");
        s1_rc_drop(sc); s1_rc_drop(ok_ed); s1_rc_drop(bad_ed);
    }
    /* High scope value DoS test: scope = 10^12 must complete instantly (only distinct scopes!) */
    {
        int rc = -1, sig = 0;
        run_in_child(c77_huge_scope_child, &rc, &sig);
        AUD_CHECK("C77", sig == 0 && rc == 0, "huge scope 10^12 must validate in O(distinct scopes), < 50ms");
    }

    AUD_CHECK("C77", s1_exact_live_objects() == live0, "C77 zero leaks");
}

/* =========================================================================
 * C81: s1_any_push, s1_any_set, s1_val_abs
 * ========================================================================= */
static void c81_child(void) {
    /* 1. s1_any_push with borrowed BigInt */
    int64_t a = s1_arr_push_rc(s1_arr_push_rc(s1_arr_empty(), 1, 0), 2, 0);
    int64_t bi = make_bi_2pow_plus(63, 6);
    int64_t a2 = s1_any_push(a, bi); /* borrowed a, borrowed bi */
    s1_int_drop(bi); /* caller drops its own ref */
    int64_t junk = make_bi_2pow_plus(63, 999); /* reuse slot if bi was UAF'd */
    int64_t g = s1_arr_get_unchecked(a2, 2);
    int64_t exp = make_bi_2pow_plus(63, 6);
    if (!s1_int_cmp_slow(g, exp, 4)) _exit(2);
    s1_int_drop(g); s1_int_drop(exp); s1_int_drop(junk);
    s1_rc_drop(a2); s1_rc_drop(a);

    /* 2. s1_any_set on array with borrowed BigInt */
    int64_t b = s1_arr_push_rc(s1_arr_push_rc(s1_arr_empty(), 1, 0), 2, 0);
    int64_t bi2 = make_bi_2pow_plus(63, 7);
    int64_t b2 = s1_any_set(b, 0, bi2);
    s1_int_drop(bi2);
    int64_t junk2 = make_bi_2pow_plus(63, 888);
    int64_t g2 = s1_arr_get_unchecked(b2, 0);
    int64_t exp2 = make_bi_2pow_plus(63, 7);
    if (!s1_int_cmp_slow(g2, exp2, 4)) _exit(3);
    s1_int_drop(g2); s1_int_drop(exp2); s1_int_drop(junk2);
    s1_rc_drop(b2); s1_rc_drop(b);

    /* 3. s1_any_push onto empty array with heap Utf8String */
    int64_t emp = s1_arr_empty();
    int64_t s = make_str("b1");
    int64_t e2 = s1_any_push(emp, s);
    s1_rc_drop(s);
    if (!s1_arr_elem_rc((const S1Arr *)(uintptr_t)e2)) _exit(4);
    int64_t gs = s1_arr_get_unchecked(e2, 0);
    int64_t es = make_str("b1");
    if (!s1_str_eq(gs, es)) _exit(5);
    s1_rc_drop(gs); s1_rc_drop(es); s1_rc_drop(e2);

    /* 4. s1_val_abs ownership symmetry for positive & negative BigInts */
    int64_t pos = make_bi_2pow_plus(72, 11);
    int64_t ap = s1_val_abs(pos);
    s1_int_drop(ap); /* must NOT invalidate pos! */
    int64_t junk3 = make_bi_2pow_plus(72, 777);
    int64_t e11 = make_bi_2pow_plus(72, 11);
    if (!s1_int_cmp_slow(pos, e11, 4)) _exit(6);
    s1_int_drop(pos); s1_int_drop(junk3); s1_int_drop(e11);

    int64_t neg = make_bi_neg_2pow_plus(72, 13);
    int64_t an = s1_val_abs(neg);
    int64_t e13 = make_bi_2pow_plus(72, 13);
    if (!s1_int_cmp_slow(an, e13, 4)) _exit(7);
    s1_int_drop(an); s1_int_drop(neg); s1_int_drop(e13);

    if (s1_exact_live_objects() != 0) _exit(8);
    _exit(0);
}

static void test_c81(void) {
    int rc = -1, sig = 0;
    run_in_child(c81_child, &rc, &sig);
    AUD_CHECK("C81", sig == 0 && rc == 0, "s1_any_push/s1_any_set/s1_val_abs must preserve BigInt/RC ownership");
}

/* =========================================================================
 * C90 & C91: m.stdin invalid UTF-8 fails loudly + repeated reads idempotent
 * ========================================================================= */
static void test_c90_c91(void) {
    /* C90: invalid UTF-8 in stdin exits 1 with diagnostic on stderr */
    {
        int in_pipe[2], err_pipe[2];
        AUD_CHECK("C90", pipe(in_pipe) == 0 && pipe(err_pipe) == 0, "pipe");
        const uint8_t payload[] = {'a', '\n', 0xFF, '\n', '1', '\n'};
        ssize_t nw = write(in_pipe[1], payload, sizeof(payload));
        (void)nw;
        close(in_pipe[1]);

        fflush(stdout); fflush(stderr);
        pid_t pid = fork();
        if (pid == 0) {
            dup2(in_pipe[0], 0);
            dup2(err_pipe[1], 2);
            close(in_pipe[0]); close(err_pipe[0]); close(err_pipe[1]);
            int64_t lines = s1_main_stdin_get(0);
            s1_rc_drop(lines);
            _exit(0);
        }
        close(in_pipe[0]);
        close(err_pipe[1]);
        char ebuf[256];
        memset(ebuf, 0, sizeof(ebuf));
        ssize_t nr = read(err_pipe[0], ebuf, sizeof(ebuf) - 1u);
        close(err_pipe[0]);
        int st = 0;
        waitpid(pid, &st, 0);
        AUD_CHECK("C90", WIFEXITED(st) && WEXITSTATUS(st) == 1 && nr > 0 && strstr(ebuf, "invalid UTF-8") != NULL,
                  "m.stdin invalid UTF-8 must exit 1 with diagnostic on stderr");
    }

    /* C91: repeated m.stdin reads return identical lines */
    {
        int in_pipe[2];
        AUD_CHECK("C91", pipe(in_pipe) == 0, "pipe");
        const char *payload = "alpha\nbeta\n";
        ssize_t nw = write(in_pipe[1], payload, strlen(payload));
        (void)nw;
        close(in_pipe[1]);

        fflush(stdout); fflush(stderr);
        pid_t pid = fork();
        if (pid == 0) {
            dup2(in_pipe[0], 0);
            close(in_pipe[0]);
            int64_t a = s1_main_stdin_get(0);
            int64_t b = s1_main_stdin_get(0);
            int ok = (s1_any_len(a) == 2 && s1_any_len(b) == 2 && s1_arr_eq(a, b) == 1);
            s1_rc_drop(a);
            s1_rc_drop(b);
            exit(ok ? 0 : 2);
        }
        close(in_pipe[0]);
        int st = 0;
        waitpid(pid, &st, 0);
        AUD_CHECK("C91", WIFEXITED(st) && WEXITSTATUS(st) == 0, "repeated s1_main_stdin_get(0) must return identical lines with 0 leaks");
    }
}

/* =========================================================================
 * S140: Range / Set / IntervalSet reduce
 * ========================================================================= */
static void test_s140(void) {
    int64_t live0 = s1_exact_live_objects();
    int64_t add_clo = s1_op_closure(0); /* S1_OP_INT_ADD */
    const int64_t EMPTY = 777;

    /* Range (1..=5) >< (+) == 15 */
    int64_t rng = s1_interval_from_range(1, 5);
    S1Word r1 = s1_coll_reduce(rng, add_clo, EMPTY);
    AUD_CHECK("S140", r1.tag == 0 && r1.val == 15, "(1..=5) >< (+) must be 15, not 6");
    s1_rc_drop(rng);

    /* Empty range (5..=1) >< (+) == #empty */
    int64_t erng = s1_interval_from_range(5, 1);
    S1Word r2 = s1_coll_reduce(erng, add_clo, EMPTY);
    AUD_CHECK("S140", r2.tag == EMPTY, "(5..=1) >< (+) must return empty tag");
    s1_rc_drop(erng);

    /* Set(10, 20, 30) >< (+) == 60 (tagged with S1_MAP_FLAG_SET=32 + explicit s1_set_reduce) */
    int64_t st = s1_map_set_rc(0, 10, 1, 0, S1_MAP_FLAG_SET);
    st = s1_map_set_rc(st, 20, 1, 0, S1_MAP_FLAG_SET);
    st = s1_map_set_rc(st, 30, 1, 0, S1_MAP_FLAG_SET);
    S1Word r3 = s1_coll_reduce(st, add_clo, EMPTY);
    AUD_CHECK("S140", r3.tag == 0 && r3.val == 60, "Set(10,20,30) >< (+) must be 60, not 3");
    S1Word r3b = s1_set_reduce(st, add_clo, EMPTY);
    AUD_CHECK("C115", r3b.tag == 0 && r3b.val == 60, "s1_set_reduce(Set(10,20,30)) == 60");
    s1_rc_drop(st);

    /* C115: Map((6, 1), (8, 1)) >< (+) MUST reduce values (2), NEVER keys (14) */
    int64_t max_clo = s1_op_closure(5); /* S1_OP_INT_MAX */
    int64_t mp1 = s1_map_set_rc(0, 6, 1, 0, 0);
    mp1 = s1_map_set_rc(mp1, 8, 1, 0, 0);
    S1Word r_c115_add = s1_coll_reduce(mp1, add_clo, EMPTY);
    S1Word r_c115_add_m = s1_map_reduce(mp1, add_clo, EMPTY);
    S1Word r_c115_max = s1_coll_reduce(mp1, max_clo, EMPTY);
    AUD_CHECK("C115", r_c115_add.tag == 0 && r_c115_add.val == 2, "Map((6,1),(8,1)) >< (+) == 2 (not 14)");
    AUD_CHECK("C115", r_c115_add_m.tag == 0 && r_c115_add_m.val == 2, "s1_map_reduce(Map((6,1),(8,1))) == 2");
    AUD_CHECK("C115", r_c115_max.tag == 0 && r_c115_max.val == 1, "Map((6,1),(8,1)) >< (max) == 1 (not 8)");
    s1_rc_drop(mp1);
    s1_rc_drop(max_clo);

    /* C115: Map(("a1", 1), ("b1", 1)) >< (+) MUST be 2 (never pointer sum) */
    int64_t ka = make_str("a1"), kb = make_str("b1");
    int64_t mps = s1_map_set_rc(0, ka, 1, 1, 1);
    mps = s1_map_set_rc(mps, kb, 1, 1, 1);
    S1Word r_c115_str = s1_coll_reduce(mps, add_clo, EMPTY);
    S1Word r_c115_str_m = s1_map_reduce(mps, add_clo, EMPTY);
    AUD_CHECK("C115", r_c115_str.tag == 0 && r_c115_str.val == 2, "Map((a1,1),(b1,1)) >< (+) == 2");
    AUD_CHECK("C115", r_c115_str_m.tag == 0 && r_c115_str_m.val == 2, "s1_map_reduce str keys == 2");
    s1_rc_drop(mps);

    /* Map({1: 10, 2: 20}) >< (+) == 30 (must still reduce map values) */
    int64_t mp = s1_map_set_rc(0, 1, 10, 0, 0);
    mp = s1_map_set_rc(mp, 2, 20, 0, 0);
    S1Word r4 = s1_coll_reduce(mp, add_clo, EMPTY);
    AUD_CHECK("S140", r4.tag == 0 && r4.val == 30, "Map({1:10, 2:20}) >< (+) must still reduce values (30)");
    s1_rc_drop(mp);

    /* IntervalSet([1..=3, 10..=11]) >< (+) == 27 */
    int64_t ia = s1_arr_push_rc(s1_arr_push_rc(s1_arr_empty(), s1_interval_from_range(1, 3), 1), s1_interval_from_range(10, 11), 1);
    int64_t is = s1_iset_from_arr_ranges(ia);
    S1Word r5 = s1_coll_reduce(is, add_clo, EMPTY);
    AUD_CHECK("S140", r5.tag == 0 && r5.val == 27, "IntervalSet([1..=3, 10..=11]) >< (+) == 27");
    s1_rc_drop(ia); s1_rc_drop(is);
    s1_rc_drop(add_clo);
    AUD_CHECK("S140", s1_exact_live_objects() == live0, "S140 zero leaks");
}

/* =========================================================================
 * Priority 5: C66, C69, C74, C76, C78, C79, C83, C84, S142
 * ========================================================================= */
static void test_c66(void) {
    int64_t live0 = s1_exact_live_objects();

    /* 1. /proc/sys/kernel/ostype reports size 0 in stat/fseek -> must read non-empty bytes */
    int64_t p_proc = make_str("/proc/sys/kernel/ostype");
    int64_t proc_bytes = s1_fs_read_file_bytes(p_proc);
    AUD_CHECK("C66", proc_bytes != 0 && s1_any_len(proc_bytes) > 0, "s1_fs_read_file_bytes on /proc/sys/kernel/ostype must be non-empty");
    if (proc_bytes != 0) s1_rc_drop(proc_bytes);
    s1_rc_drop(p_proc);

    /* 2. Directory must give EISDIR, not EFBIG */
    int64_t p_dir = make_str("/tmp");
    int64_t dir_bytes = s1_fs_read_file_bytes(p_dir);
    AUD_CHECK("C66", dir_bytes == 0 && s1_last_io_errno() == EISDIR, "s1_fs_read_file_bytes on folder must give EISDIR");
    s1_rc_drop(p_dir);

    /* 3 & 4. Atomic write preserves 0600 mode and follows symlink target */
    char fpath[128], lpath[128];
    snprintf(fpath, sizeof(fpath), "/tmp/51a_c66_target_%d", (int)getpid());
    snprintf(lpath, sizeof(lpath), "/tmp/51a_c66_link_%d", (int)getpid());
    unlink(lpath); unlink(fpath);
    int fd = open(fpath, O_WRONLY | O_CREAT | O_TRUNC, 0600);
    AUD_CHECK("C66", fd >= 0, "create 0600 file");
    if (fd >= 0) {
        (void)write(fd, "old", 3);
        fchmod(fd, 0600);
        close(fd);
    }
    AUD_CHECK("C66", symlink(fpath, lpath) == 0, "create symlink");
    int64_t ps_link = make_str(lpath);
    int64_t content = make_str("new_secret_data");
    AUD_CHECK("C66", s1_fs_write_file_atomic(ps_link, content) == 0, "atomic write through symlink succeeds");
    struct stat lst, fst;
    AUD_CHECK("C66", lstat(lpath, &lst) == 0 && S_ISLNK(lst.st_mode), "symlink must remain a symlink");
    AUD_CHECK("C66", stat(fpath, &fst) == 0 && (fst.st_mode & 0777) == 0600, "target mode 0600 must be preserved");
    int64_t ps_target = make_str(fpath);
    int64_t got_b = s1_fs_read_file_bytes(ps_target);
    AUD_CHECK("C66", got_b != 0 && s1_any_len(got_b) == 15, "symlink target received updated content");
    if (got_b != 0) s1_rc_drop(got_b);
    s1_rc_drop(ps_link); s1_rc_drop(ps_target); s1_rc_drop(content);
    unlink(lpath); unlink(fpath);
    AUD_CHECK("C66", s1_exact_live_objects() == live0, "C66 zero leaks");
}

static void c77_huge_scope_child(void) {
    alarm(1);
    const int64_t INV = 77;
    int64_t sc = s1_arr_push_rc(s1_arr_empty(), 1000000000000LL, 0);
    int64_t ed = s1_arr_empty();
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    S1Word r = s1_wave_validate_graph_checked(sc, ed, INV);
    clock_gettime(CLOCK_MONOTONIC, &t1);
    double ms = (double)(t1.tv_sec - t0.tv_sec) * 1000.0 + (double)(t1.tv_nsec - t0.tv_nsec) / 1e6;
    s1_rc_drop(sc);
    if (r.tag != 0 || ms >= 50.0 || s1_exact_live_objects() != 0) _exit(2);
    _exit(0);
}

static void c69_ilog_neg_child(void) {
    alarm(1);
    int64_t live0 = s1_exact_live_objects();
    int64_t neg_b72 = make_bi_neg_2pow_plus(72, 1);
    int64_t r = s1_math_ilog(neg_b72, 100);
    s1_int_drop(neg_b72);
    if (r != 0 || s1_exact_live_objects() != live0) _exit(2);
    _exit(0);
}

static void c69_pow_child(void) {
    alarm(1);
    int64_t live0 = s1_exact_live_objects();
    int64_t b72 = make_bi_2pow_plus(72, 1);
    int64_t b72_even = make_bi_2pow_plus(72, 0);
    int ok = (s1_int_pow(-1, b72_even) == 1 && s1_int_pow(-1, b72) == -1
              && s1_int_pow(1, b72) == 1 && s1_int_pow(0, b72) == 0);
    s1_int_drop(b72); s1_int_drop(b72_even);
    if (!ok || s1_exact_live_objects() != live0) _exit(2);
    _exit(0);
}

static void test_c69(void) {
    int64_t live0 = s1_exact_live_objects();
    int64_t b72 = make_bi_2pow_plus(72, 1);
    int64_t neg_b72 = make_bi_neg_2pow_plus(72, 1);

    AUD_CHECK("C69", s1_math_sat_add(b72, 1) == INT64_MAX, "sat_add(2^72+1, 1) == INT64_MAX");
    AUD_CHECK("C69", s1_math_sat_add(neg_b72, -1) == INT64_MIN, "sat_add(-(2^72+1), -1) == INT64_MIN");
    AUD_CHECK("C69", s1_math_sat_mul(b72, 1) == INT64_MAX, "sat_mul(2^72+1, 1) == INT64_MAX");
    AUD_CHECK("C69", s1_math_sat_mul(b72, -1) == INT64_MIN, "sat_mul(2^72+1, -1) == INT64_MIN");
    AUD_CHECK("C69", s1_math_sat_mul(b72, 0) == 0, "sat_mul(2^72+1, 0) == 0");

    int rc = -1, sig = 0;
    run_in_child(c69_pow_child, &rc, &sig);
    AUD_CHECK("C69", sig == 0 && rc == 0, "s1_int_pow(-1/0/1, 2^72[+1]) must be exact & fast");

    run_in_child(c69_ilog_neg_child, &rc, &sig);
    AUD_CHECK("C69", sig == 0 && rc == 0, "ilog(-(2^72+1), 100) == 0 (no infinite loop)");

    s1_int_drop(b72); s1_int_drop(neg_b72);
    AUD_CHECK("C69", s1_exact_live_objects() == live0, "C69 zero leaks");
}

static void test_c74(void) {
    int64_t live0 = s1_exact_live_objects();
    int64_t a = s1_arr_push_rc(s1_arr_empty(), 9223372036854775801LL, 0);
    S1Word r1 = s1_wave_advance_checked(a, 2, 100, 99);
    AUD_CHECK("C74", r1.tag == 0, "wave_advance op 2 succeeds on overflow");
    int64_t v = s1_arr_get_unchecked(r1.val, 0);
    int64_t exp = s1_int_add_slow(9223372036854775801LL, 100);
    AUD_CHECK("C74", s1_scalar_cmp(v, exp) == 0, "wave_advance op 2 produces exact BigInt 9223372036854775901");
    s1_int_drop(v); s1_int_drop(exp);
    s1_rc_drop(r1.val); s1_rc_drop(a);

    int64_t z = s1_arr_push_rc(s1_arr_empty(), 0, 0);
    int64_t bi = make_bi_2pow_plus(63, 93);
    S1Word r2 = s1_wave_advance_checked(z, 0, bi, 99);
    s1_int_drop(bi); /* caller drops its own ref */
    int64_t junk = make_bi_2pow_plus(63, 555);
    int64_t got = s1_arr_get_unchecked(r2.val, 1);
    int64_t exp2 = make_bi_2pow_plus(63, 93);
    AUD_CHECK("C74", r2.tag == 0 && s1_scalar_cmp(got, exp2) == 0, "wave_advance op 0 preserves BigInt ref");
    s1_int_drop(got); s1_int_drop(exp2); s1_int_drop(junk);
    s1_rc_drop(r2.val); s1_rc_drop(z);
    AUD_CHECK("C74", s1_exact_live_objects() == live0, "C74 zero leaks");
}

static void test_c76(void) {
    int64_t live0 = s1_exact_live_objects();
    int64_t e1 = s1_bin_zigzag_encode(1LL << 62);
    int64_t exp1 = make_bi_2pow_plus(63, 0);
    AUD_CHECK("C76", s1_scalar_cmp(e1, exp1) == 0, "zigzag_encode(2^62) == 2^63");
    int64_t d1 = s1_bin_zigzag_decode(e1);
    AUD_CHECK("C76", s1_scalar_cmp(d1, 1LL << 62) == 0, "zigzag_decode(2^63) == 2^62");
    s1_int_drop(e1); s1_int_drop(exp1); s1_int_drop(d1);

    int64_t e2 = s1_bin_zigzag_encode(INT64_MIN);
    int64_t exp2 = make_bi_2pow_plus(64, -1);
    AUD_CHECK("C76", s1_scalar_cmp(e2, exp2) == 0, "zigzag_encode(-2^63) == 2^64-1");
    int64_t d2 = s1_bin_zigzag_decode(e2);
    AUD_CHECK("C76", s1_scalar_cmp(d2, INT64_MIN) == 0, "zigzag_decode(2^64-1) == -2^63");
    s1_int_drop(e2); s1_int_drop(exp2); s1_int_drop(d2);

    int64_t b100 = make_bi_2pow_plus(100, 0);
    int64_t e3 = s1_bin_zigzag_encode(b100);
    int64_t exp3 = make_bi_2pow_plus(101, 0);
    AUD_CHECK("C76", s1_scalar_cmp(e3, exp3) == 0, "zigzag_encode(2^100) == 2^101");
    int64_t d3 = s1_bin_zigzag_decode(e3);
    AUD_CHECK("C76", s1_scalar_cmp(d3, b100) == 0, "zigzag_decode(2^101) == 2^100");
    s1_int_drop(e3); s1_int_drop(exp3); s1_int_drop(d3);

    int64_t b63 = make_bi_2pow_plus(63, 0);
    AUD_CHECK("C76", s1_bin_uleb128_size(b63) == 10, "uleb128_size(2^63) == 10");
    AUD_CHECK("C76", s1_bin_uleb128_size(b100) == 15, "uleb128_size(2^100) == 15");
    AUD_CHECK("C76", s1_bin_uleb128_size(0) == 1 && s1_bin_uleb128_size(127) == 1 && s1_bin_uleb128_size(128) == 2, "uleb128 small");
    s1_int_drop(b63); s1_int_drop(b100);
    AUD_CHECK("C76", s1_exact_live_objects() == live0, "C76 zero leaks");
}

static int64_t make_cf(double re, double im) {
    double vals[2] = {re, im};
    return s1_alg_alloc_f64(2, vals);
}

static void test_c78_c79(void) {
    int64_t live0 = s1_exact_live_objects();
    double inf = s1_f64_pos_inf();
    double nanv = s1_f64_qnan();

    /* C79: sqrt(0.5) bit-exact + 10,000 random values in [1,4) */
    uint64_t got_half = (uint64_t)s1_f64_to_bits(s1_f64_sqrt_impl(0.5));
    AUD_CHECK("C79", got_half == 0x3fe6a09e667f3bcdULL, "s1_f64_sqrt_impl(0.5) must be 0x3fe6a09e667f3bcd");
    uint64_t rng = 0xCAFEBABE12345678ULL;
    int bad_ulp = 0;
    for (int i = 0; i < 10000; ++i) {
        rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
        uint64_t u = (0x3FFULL << 52) | (rng & 0x001FFFFFFFFFFFFFULL); /* [1.0, 4.0) */
        double x = s1_f64_from_bits((int64_t)u);
        if (s1_f64_to_bits(s1_f64_sqrt_impl(x)) != s1_f64_to_bits(sqrt(x))) bad_ulp++;
    }
    AUD_CHECK("C79", bad_ulp == 0, "s1_f64_sqrt_impl must be 0-ULP correctly rounded on 10k random doubles");

    /* C78: all 9 cases */
    {
        /* inv(0.0) == +inf */
        double inv0 = s1_f64_from_bits(s1_f64_bits_unary(13, s1_f64_to_bits(0.0)));
        AUD_CHECK("C78", inv0 == inf, "inv(0.0) == +inf");

        /* csqrt(-1.0, -0.0) == (+0.0, -1.0) */
        int64_t z1 = make_cf(-1.0, -0.0);
        int64_t r1 = s1_alg_unary(4, z1);
        double re1 = s1_alg_re_f64(r1), im1 = s1_alg_im_cf(r1);
        AUD_CHECK("C78", re1 == 0.0 && !s1_f64_signbit(re1) && im1 == -1.0, "csqrt(-1, -0) == (+0, -1)");
        s1_rc_drop(z1); s1_rc_drop(r1);

        /* csqrt(inf, 1.0) == (inf, +0.0) */
        int64_t z2 = make_cf(inf, 1.0);
        int64_t r2 = s1_alg_unary(4, z2);
        double re2 = s1_alg_re_f64(r2), im2 = s1_alg_im_cf(r2);
        AUD_CHECK("C78", re2 == inf && im2 == 0.0 && !s1_f64_signbit(im2), "csqrt(inf, 1) == (inf, +0)");
        AUD_CHECK("C78", s1_alg_abs(z2) == inf, "alg_abs(inf, 1) == inf");
        s1_rc_drop(z2); s1_rc_drop(r2);

        /* alg_abs(NaN, NaN) == NaN */
        int64_t zn = make_cf(nanv, nanv);
        AUD_CHECK("C78", s1_f64_isnan(s1_alg_abs(zn)), "alg_abs(NaN, NaN) == NaN");
        s1_rc_drop(zn);

        /* cpow(0, 2) == (0, 0) */
        int64_t z0 = make_cf(0.0, 0.0), p2 = make_cf(2.0, 0.0);
        int64_t rp = s1_alg_binary(4, z0, p2);
        AUD_CHECK("C78", s1_alg_re_f64(rp) == 0.0 && s1_alg_im_cf(rp) == 0.0, "cpow(0, 2) == (0, 0)");
        s1_rc_drop(z0); s1_rc_drop(p2); s1_rc_drop(rp);

        /* cexp(1000 + 0i) == (inf, 0) */
        int64_t ze = make_cf(1000.0, 0.0);
        int64_t re = s1_alg_unary(2, ze);
        AUD_CHECK("C78", s1_alg_re_f64(re) == inf && s1_alg_im_cf(re) == 0.0, "cexp(1000+0i) == (inf, 0)");
        s1_rc_drop(ze); s1_rc_drop(re);

        /* clog(1.7e308 + 1.7e308i): real part ~ 710.07 (not inf) */
        int64_t zh = make_cf(1.7e308, 1.7e308);
        int64_t rl = s1_alg_unary(5, zh);
        double lre = s1_alg_re_f64(rl);
        AUD_CHECK("C78", lre > 710.0 && lre < 710.15, "clog(1.7e308+1.7e308i) real part ~ 710.07");
        int64_t rs = s1_alg_unary(4, zh);
        double sre = s1_alg_re_f64(rs), sim = s1_alg_im_cf(rs);
        AUD_CHECK("C78", sre > 1.4e154 && sre < 1.5e154 && sim > 5.8e153 && sim < 6.0e153,
                  "csqrt(1.7e308+1.7e308i) ~ (1.43e154, 5.9e153)");
        s1_rc_drop(zh); s1_rc_drop(rl); s1_rc_drop(rs);
    }

    AUD_CHECK("C78/C79", s1_exact_live_objects() == live0, "C78/C79 zero leaks");
}

static void c84_ad_k6_child(void) {
    double xs[6] = {1, 2, 3, 4, 5, 6};
    int64_t fn = s1_box_pair_rc((int64_t)(uintptr_t)clo_eq5, 0, S1_PAIR_NONE);
    double r = s1_ad_call_n(fn, 6, xs);
    (void)r;
    _exit(0);
}

static void test_c83_c84(void) {
    int64_t live0 = s1_exact_live_objects();

    /* C83: valid UTF-8 sequences preserved, invalid byte replaced with U+FFFD */
    {
        const uint8_t raw[4] = {0xC3, 0xA9, 0x61, 0xFF};
        const uint8_t exp_bytes[6] = {0xC3, 0xA9, 0x61, 0xEF, 0xBF, 0xBD};
        int64_t s = s1_zabi_str_from_raw(raw, 4);
        const S1Str *st = s1_as_str(s);
        AUD_CHECK("C83", st->len == 6 && memcmp(st->bytes, exp_bytes, 6) == 0,
                  "s1_zabi_str_from_raw must preserve valid UTF-8 and replace only invalid byte with U+FFFD");
        s1_rc_drop(s);
    }

    /* C84: s1_open & s1_os_mkdir set g_s1_last_io_errno; s1_mprotect_ro rejects unaligned; s1_ad_call_n k>5 aborts */
    {
        g_s1_last_io_errno = 0;
        int64_t missing = make_str("/tmp/51a_nonexistent_dir_xyz/file.txt");
        AUD_CHECK("C84", s1_open(missing, 0) < 0 && s1_last_io_errno() == ENOENT, "s1_open sets last_io_errno");
        g_s1_last_io_errno = 0;
        AUD_CHECK("C84", s1_os_mkdir(missing) < 0 && s1_last_io_errno() == ENOENT, "s1_os_mkdir sets last_io_errno");
        s1_rc_drop(missing);

        uint8_t buf[64];
        AUD_CHECK("C84", s1_mprotect_ro((int64_t)(uintptr_t)(buf + 1), 16) == -1,
                  "s1_mprotect_ro must reject unaligned address/length");

        int rc = -1, sig = 0;
        run_in_child(c84_ad_k6_child, &rc, &sig);
        AUD_CHECK("C84", sig != 0 || rc != 0, "s1_ad_call_n with k>5 must fail closed");
    }

    AUD_CHECK("C83/C84", s1_exact_live_objects() == live0, "C83/C84 zero leaks");
}

static void test_s142_small_floats(void) {
    int64_t live0 = s1_exact_live_objects();
    const char *cases[] = {
        "5e-324", "1e-323", "2.4703282292062328e-324", "2.4703282292062327e-324",
        "1e-308", "2.2250738585072009e-308", "2.2250738585072014e-308",
        "1e-309", "1e-320", "-5e-324", "1e-325", "1e-24", "1e-50"
    };
    for (size_t i = 0; i < sizeof(cases) / sizeof(cases[0]); ++i) {
        int64_t s = make_str(cases[i]);
        S1Word w = s1_str_to_f64(s, 99);
        double ref = strtod(cases[i], NULL);
        AUD_CHECK("S142", w.tag == 0 && w.val == s1_f64_to_bits(ref), "s1_str_to_f64 matches strtod on small/subnormal float");
        s1_rc_drop(s);
    }
    AUD_CHECK("S142", s1_exact_live_objects() == live0, "S142 zero leaks");
}

/* =========================================================================
 * C115-C118 + C122-C124: Set/Map reduce, typed RC cmp/hash, rodata bounds,
 * chunk allocator, IntervalSet 2^63+ cardinality, s1_iset_len, tuple reduce
 * ========================================================================= */
static int64_t clo_str_concat_owned(int64_t env, int64_t x, int64_t y) {
    (void)env;
    int64_t r = s1_str_concat(x, y);
    s1_rc_drop(x);
    s1_rc_drop(y);
    return r;
}

static int64_t clo_bi_add_owned(int64_t env, int64_t x, int64_t y) {
    (void)env;
    int64_t r = s1_int_add_slow(x, y);
    s1_int_drop(x);
    s1_int_drop(y);
    return r;
}

static int c122_check_single_interval(int64_t lo, int64_t hi, const char *want_dec) {
    if (g_s1_bigint_active != 0) return 0;
    int64_t rng = s1_interval_from_range(lo, hi);
    int64_t arr = s1_arr_push_rc(s1_arr_empty(), rng, 1);
    int64_t is = s1_iset_from_arr_ranges(arr);
    int64_t sz = s1_iset_len(is);
    int64_t dec = s1_int_to_dec(sz);
    int64_t exp = make_str(want_dec);
    int ok = (s1_str_eq(dec, exp) == 1);
    s1_rc_drop(dec);
    s1_rc_drop(exp);
    s1_int_drop(sz);
    s1_rc_drop(arr);
    s1_rc_drop(is);
    return ok && s1_exact_live_objects() == 0;
}

static void c122_child_0_to_max(void) {
    _exit(c122_check_single_interval(0, INT64_MAX, "9223372036854775808") ? 0 : 2);
}

static void c122_child_m1_to_max(void) {
    _exit(c122_check_single_interval(-1, INT64_MAX, "9223372036854775809") ? 0 : 2);
}

static void c122_child_min_to_maxm1(void) {
    _exit(c122_check_single_interval(INT64_MIN, INT64_MAX - 1, "18446744073709551615") ? 0 : 2);
}

static void c122_child_min_to_max(void) {
    _exit(c122_check_single_interval(INT64_MIN, INT64_MAX, "18446744073709551616") ? 0 : 2);
}

static void c122_child_two_intervals_overflow(void) {
    if (g_s1_bigint_active != 0) _exit(10);
    int64_t arr = s1_arr_empty();
    arr = s1_arr_push_rc(arr, s1_interval_from_range(-100, -100), 1);
    arr = s1_arr_push_rc(arr, s1_interval_from_range(0, INT64_MAX - 1), 1);
    int64_t is = s1_iset_from_arr_ranges(arr);
    int64_t sz = s1_iset_len(is);
    int64_t dec = s1_int_to_dec(sz);
    int64_t exp = make_str("9223372036854775808");
    int ok = (s1_str_eq(dec, exp) == 1);
    s1_rc_drop(dec);
    s1_rc_drop(exp);
    s1_int_drop(sz);
    s1_rc_drop(arr);
    s1_rc_drop(is);
    _exit((ok && s1_exact_live_objects() == 0) ? 0 : 2);
}

static void test_c122_cold_bigint_fastpath(void) {
    /* Must run BEFORE any BigInt is created so g_s1_bigint_active == 0! */
    AUD_CHECK("C122", g_s1_bigint_active == 0, "C122 cold test starts with g_s1_bigint_active == 0");

    /* Exact boundary that still fits in i64: 0..=INT64_MAX-1 has size INT64_MAX (keeps bigint_active == 0) */
    {
        int64_t rng = s1_interval_from_range(0, INT64_MAX - 1);
        int64_t arr = s1_arr_push_rc(s1_arr_empty(), rng, 1);
        int64_t is = s1_iset_from_arr_ranges(arr);
        int64_t sz = s1_iset_len(is);
        AUD_CHECK("C122", !s1_is_bi(sz) && sz == INT64_MAX && g_s1_bigint_active == 0,
                  "0..=2^63-2 fits in INT64_MAX without activating BigInt");
        s1_rc_drop(arr);
        s1_rc_drop(is);
    }

    int rc = -1, sig = 0;
    run_in_child(c122_child_0_to_max, &rc, &sig);
    AUD_CHECK("C122", sig == 0 && rc == 0, "0..=2^63-1 size == 9223372036854775808 (bigint_active==0)");
    run_in_child(c122_child_m1_to_max, &rc, &sig);
    AUD_CHECK("C122", sig == 0 && rc == 0, "-1..=2^63-1 size == 9223372036854775809 (bigint_active==0)");
    run_in_child(c122_child_min_to_maxm1, &rc, &sig);
    AUD_CHECK("C122", sig == 0 && rc == 0, "-2^63..=2^63-2 size == 18446744073709551615 (bigint_active==0)");
    run_in_child(c122_child_min_to_max, &rc, &sig);
    AUD_CHECK("C122", sig == 0 && rc == 0, "-2^63..=2^63-1 size == 18446744073709551616 (bigint_active==0)");
    run_in_child(c122_child_two_intervals_overflow, &rc, &sig);
    AUD_CHECK("C122", sig == 0 && rc == 0, "two intervals summing to 2^63 overflow cleanly to BigInt");
}

static void c118_chunk_alloc_child(void) {
    /* Force non-strict mode to exercise the 64 KiB chunk allocator + 512B live bitmap fast path. */
    g_s1_rt_strict = 0;
    g_s1_rt_strict_nz = 0u;
    g_s1_strict_ptr_floor = 0;
    int64_t live0 = s1_exact_live_objects();
    int64_t ptrs[2048];
    for (int i = 0; i < 2048; ++i) {
        size_t n = (size_t)((i % 256) + 1);
        S1Str *s = s1_str_alloc((int64_t)n);
        memset(s->bytes, 'a' + (i % 26), n);
        s1_str_finalize_ascii(s);
        ptrs[i] = (int64_t)(uintptr_t)s;
        if (!s1_is_live_heap_obj(ptrs[i])) _exit(2);
    }
    for (int i = 0; i < 2048; i += 2) {
        s1_rc_drop(ptrs[i]);
        if (s1_is_live_heap_obj(ptrs[i])) _exit(3);
    }
    for (int i = 0; i < 2048; i += 2) {
        ptrs[i] = make_str("reused_chunk_slot");
        if (!s1_is_live_heap_obj(ptrs[i])) _exit(4);
    }
    for (int i = 0; i < 2048; ++i) {
        s1_rc_drop(ptrs[i]);
    }
    if (s1_exact_live_objects() != live0) _exit(5);
    _exit(0);
}

static void test_c115_c118(void) {
    int64_t live0 = s1_exact_live_objects();

    /* C115: Set vs Map reduce with strings and ints */
    {
        const int64_t EMPTY = 777;
        int64_t cc = s1_box_pair_rc((int64_t)(uintptr_t)clo_str_concat_owned, 0, S1_PAIR_NONE);
        int64_t st = s1_map_set_rc(0, make_str("aa"), 1, 1, 1u | S1_MAP_FLAG_SET);
        st = s1_map_set_rc(st, make_str("bb"), 1, 1, 1u | S1_MAP_FLAG_SET);
        S1Word rs = s1_set_reduce(st, cc, EMPTY);
        int64_t exp = make_str("aabb");
        AUD_CHECK("C115", rs.tag == 0 && s1_str_eq(rs.val, exp) == 1, "s1_set_reduce on string set == aabb");
        if (rs.tag == 0) s1_rc_drop(rs.val);
        s1_rc_drop(exp);
        s1_rc_drop(st);
        s1_rc_drop(cc);
    }

    /* C116: integer slot holding a live heap pointer's address must not be treated as RC pointer,
     * and s1_rt_pair / s1_rt_triple must dup BigInt slots. */
    {
        int64_t s = make_str("alias_addr_c116");
        int64_t b1 = s1_box_alloc(2, 0); /* both slots non-RC ints */
        int64_t b2 = s1_box_alloc(2, 0);
        int64_t b3 = s1_box_alloc(2, 1); /* slot 0 is RC string */
        ((int64_t *)(uintptr_t)b1)[0] = s;
        ((int64_t *)(uintptr_t)b1)[1] = 1;
        ((int64_t *)(uintptr_t)b2)[0] = s;
        ((int64_t *)(uintptr_t)b2)[1] = 2;
        s1_rc_dup(s);
        ((int64_t *)(uintptr_t)b3)[0] = s;
        ((int64_t *)(uintptr_t)b3)[1] = 1;
        AUD_CHECK("C116", s1_val_cmp(b1, b2) < 0 && s1_val_eq(b1, b3) == 0,
                  "non-RC int slot equal to heap address must compare as scalar, not RC pointer");
        s1_rc_drop(b1);
        s1_rc_drop(b2);
        s1_rc_drop(b3);
        s1_rc_drop(s);

        int64_t x1 = make_bi_2pow_plus(72, 11);
        int64_t x2 = make_bi_2pow_plus(72, 22);
        int64_t x3 = make_bi_2pow_plus(72, 33);
        int64_t pr = s1_rt_pair(x1, x2);
        int64_t tr = s1_rt_triple(x1, x2, x3);
        s1_int_drop(x1);
        s1_int_drop(x2);
        s1_int_drop(x3);
        int64_t junk = make_bi_2pow_plus(72, 999);
        int64_t e1 = make_bi_2pow_plus(72, 11);
        int64_t e2 = make_bi_2pow_plus(72, 22);
        int64_t e3 = make_bi_2pow_plus(72, 33);
        const int64_t *pw = (const int64_t *)(uintptr_t)pr;
        const int64_t *tw = (const int64_t *)(uintptr_t)tr;
        AUD_CHECK("C116",
                  s1_scalar_cmp(pw[0], e1) == 0 && s1_scalar_cmp(pw[1], e2) == 0
                      && s1_scalar_cmp(tw[0], e1) == 0 && s1_scalar_cmp(tw[1], e2) == 0
                      && s1_scalar_cmp(tw[2], e3) == 0,
                  "s1_rt_pair/s1_rt_triple must retain BigInt elements");
        s1_int_drop(junk);
        s1_int_drop(e1);
        s1_int_drop(e2);
        s1_int_drop(e3);
        s1_rc_drop(pr);
        s1_rc_drop(tr);
    }

    /* C117: OS-independent immortal rodata string recognition via s1_rodata_register_range */
    {
        static const struct {
            S1RcHdr hdr;
            int64_t len;
            uint8_t bytes[8];
        } ro_str = {
            { S1_RC_IMMORTAL, ((uint64_t)S1_KIND_STR) },
            5,
            { 'r', 'o', '1', '1', '7', 0, 0, 0 }
        };
        s1_rodata_register_range(&ro_str, &ro_str + 1);
        int64_t rp = (int64_t)(uintptr_t)&ro_str.len;
        AUD_CHECK("C117", s1_is_live_rt_obj(rp) == 1, "registered immortal rodata string recognized");
        int64_t dyn = make_str("ro117");
        int64_t t_ro = s1_box_alloc(2, 2);
        ((int64_t *)(uintptr_t)t_ro)[0] = 1;
        ((int64_t *)(uintptr_t)t_ro)[1] = rp;
        int64_t t_dyn = s1_box_alloc(2, 2);
        ((int64_t *)(uintptr_t)t_dyn)[0] = 1;
        ((int64_t *)(uintptr_t)t_dyn)[1] = dyn;
        AUD_CHECK("C117", s1_val_eq(t_ro, t_dyn) == 1, "tuple with rodata string equals tuple with heap string");
        s1_rc_drop(t_ro);
        s1_rc_drop(t_dyn);
    }

    /* C118: chunk allocator + live bitmap in non-strict mode */
    {
        int rc = -1, sig = 0;
        run_in_child(c118_chunk_alloc_child, &rc, &sig);
        AUD_CHECK("C118", sig == 0 && rc == 0, "64 KiB chunk allocator bitmap live/drop/reuse 0-leak");
    }

    AUD_CHECK("C115-C118", s1_exact_live_objects() == live0, "C115-C118 zero leaks");
}

static void test_c123_c124(void) {
    int64_t live0 = s1_exact_live_objects();

    /* C123: s1_iset_len returns exact BigInt; s1_map_len/s1_any_len stay plain counts (no BigInt leak) */
    {
        int64_t emp = s1_iset_empty();
        AUD_CHECK("C123", s1_iset_len(emp) == 0, "s1_iset_len(empty) == 0");

        int64_t rng = s1_interval_from_range(INT64_MIN, INT64_MAX);
        int64_t arr = s1_arr_push_rc(s1_arr_empty(), rng, 1);
        int64_t is = s1_iset_from_arr_ranges(arr);
        int64_t sz = s1_iset_len(is);
        int64_t sz_p1 = s1_int_add_slow(sz, 1);
        int64_t dec = s1_int_to_dec(sz_p1);
        int64_t exp = make_str("18446744073709551617");
        AUD_CHECK("C123", s1_is_bi(sz) && s1_str_eq(dec, exp) == 1,
                  "s1_iset_len([-2^63..=2^63-1]) + 1 == 18446744073709551617");
        int64_t ml = s1_map_len(is);
        int64_t al = s1_any_len(is);
        AUD_CHECK("C123", !s1_is_bi(ml) && ml == 1 && !s1_is_bi(al) && al == 1,
                  "s1_map_len and s1_any_len return plain count without allocating BigInt");
        s1_rc_drop(dec);
        s1_rc_drop(exp);
        s1_int_drop(sz_p1);
        s1_int_drop(sz);
        s1_rc_drop(arr);
        s1_rc_drop(is);
    }

    /* C124: s1_coll_reduce on BOX, PAIR, and BOX_BIG tuples never double-frees or drops fields */
    {
        const int64_t EMPTY = 777;
        int64_t cc = s1_box_pair_rc((int64_t)(uintptr_t)clo_str_concat_owned, 0, S1_PAIR_NONE);
        int64_t ba = s1_box_pair_rc((int64_t)(uintptr_t)clo_bi_add_owned, 0, S1_PAIR_NONE);

        /* 1. 3-tuple BOX of Utf8String */
        int64_t t3 = s1_box_alloc(3, 7);
        ((int64_t *)(uintptr_t)t3)[0] = make_str("a1");
        ((int64_t *)(uintptr_t)t3)[1] = make_str("b1");
        ((int64_t *)(uintptr_t)t3)[2] = make_str("c1");
        S1Word r3 = s1_coll_reduce(t3, cc, EMPTY);
        int64_t e3 = make_str("a1b1c1");
        int64_t ea = make_str("a1"), eb = make_str("b1"), ec = make_str("c1");
        const int64_t *p3 = (const int64_t *)(uintptr_t)t3;
        AUD_CHECK("C124",
                  r3.tag == 0 && s1_str_eq(r3.val, e3) == 1 && s1_str_eq(p3[0], ea) == 1
                      && s1_str_eq(p3[1], eb) == 1 && s1_str_eq(p3[2], ec) == 1,
                  "3-tuple BOX string reduce preserves tuple fields");
        if (r3.tag == 0) s1_rc_drop(r3.val);
        s1_rc_drop(e3); s1_rc_drop(ea); s1_rc_drop(eb); s1_rc_drop(ec);
        s1_rc_drop(t3);

        /* 2. 2-tuple PAIR (S1_PAIR_BOTH_RC) of Utf8String */
        int64_t pr = s1_box_pair_rc(make_str("p1"), make_str("q1"), (int64_t)S1_PAIR_BOTH_RC);
        S1Word rp = s1_coll_reduce(pr, cc, EMPTY);
        int64_t epq = make_str("p1q1"), ep = make_str("p1"), eq = make_str("q1");
        const int64_t *pp = (const int64_t *)(uintptr_t)pr;
        AUD_CHECK("C124",
                  rp.tag == 0 && s1_str_eq(rp.val, epq) == 1 && s1_str_eq(pp[0], ep) == 1
                      && s1_str_eq(pp[1], eq) == 1,
                  "2-tuple PAIR string reduce preserves both fields");
        if (rp.tag == 0) s1_rc_drop(rp.val);
        s1_rc_drop(epq); s1_rc_drop(ep); s1_rc_drop(eq);
        s1_rc_drop(pr);

        /* 3. 1-tuple BOX of Utf8String */
        int64_t t1 = s1_box_alloc(1, 1);
        ((int64_t *)(uintptr_t)t1)[0] = make_str("solo");
        S1Word r1 = s1_coll_reduce(t1, cc, EMPTY);
        int64_t esolo = make_str("solo");
        AUD_CHECK("C124",
                  r1.tag == 0 && s1_str_eq(r1.val, esolo) == 1
                      && s1_str_eq(((const int64_t *)(uintptr_t)t1)[0], esolo) == 1,
                  "1-tuple BOX string reduce dups element 0");
        if (r1.tag == 0) s1_rc_drop(r1.val);
        s1_rc_drop(esolo);
        s1_rc_drop(t1);

        /* 4. 3-tuple BOX of BigInts */
        int64_t u3 = s1_box_alloc(3, 0);
        int64_t s27 = make_str("27000000000000000000");
        int64_t s45 = make_str("45000000000000000000");
        int64_t s72 = make_str("72000000000000000001");
        int64_t v27 = s1_int_from_lit_str(s27);
        int64_t v45 = s1_int_from_lit_str(s45);
        int64_t v72 = s1_int_from_lit_str(s72);
        ((int64_t *)(uintptr_t)u3)[0] = v27;
        ((int64_t *)(uintptr_t)u3)[1] = v45;
        ((int64_t *)(uintptr_t)u3)[2] = 1;
        S1Word ru = s1_coll_reduce(u3, ba, EMPTY);
        /* Allocate junk BigInts to clobber any prematurely freed slots */
        int64_t j1 = make_bi_2pow_plus(72, 111);
        int64_t j2 = make_bi_2pow_plus(72, 222);
        int64_t c27 = s1_int_from_lit_str(s27);
        int64_t c45 = s1_int_from_lit_str(s45);
        const int64_t *pu = (const int64_t *)(uintptr_t)u3;
        AUD_CHECK("C124",
                  ru.tag == 0 && s1_scalar_cmp(ru.val, v72) == 0 && s1_scalar_cmp(pu[0], c27) == 0
                      && s1_scalar_cmp(pu[1], c45) == 0,
                  "3-tuple BOX BigInt reduce preserves BigInt fields");
        if (ru.tag == 0) s1_int_drop(ru.val);
        s1_int_drop(j1); s1_int_drop(j2); s1_int_drop(c27); s1_int_drop(c45); s1_int_drop(v72);
        s1_rc_drop(s27); s1_rc_drop(s45); s1_rc_drop(s72);
        s1_rc_drop(u3);

        /* 5. 50-tuple S1_KIND_BOX_BIG of Utf8String */
        uint64_t bm[1] = { (1ULL << 50) - 1ULL };
        int64_t big_s = s1_box_alloc_big(50, (int64_t)(uintptr_t)bm);
        int64_t *pbs = (int64_t *)(uintptr_t)big_s;
        for (int i = 0; i < 50; ++i) pbs[i] = make_str("x");
        S1Word rbs = s1_coll_reduce(big_s, cc, EMPTY);
        int64_t ex = make_str("x");
        int ok_bs = (rbs.tag == 0 && s1_as_str(rbs.val)->len == 50);
        for (int i = 0; i < 50; ++i) {
            if (s1_str_eq(pbs[i], ex) != 1) ok_bs = 0;
        }
        AUD_CHECK("C124", ok_bs, "50-tuple BOX_BIG string reduce preserves all 50 RC fields");
        if (rbs.tag == 0) s1_rc_drop(rbs.val);
        s1_rc_drop(ex);
        s1_rc_drop(big_s);

        /* 6. 50-tuple S1_KIND_BOX_BIG of BigInts */
        int64_t big_b = s1_box_alloc_big(50, 0);
        int64_t *pbb = (int64_t *)(uintptr_t)big_b;
        for (int i = 0; i < 50; ++i) pbb[i] = make_bi_2pow_plus(72, i);
        S1Word rbb = s1_coll_reduce(big_b, ba, EMPTY);
        int64_t jb = make_bi_2pow_plus(72, 777);
        int ok_bb = (rbb.tag == 0);
        for (int i = 0; i < 50; ++i) {
            int64_t ei = make_bi_2pow_plus(72, i);
            if (s1_scalar_cmp(pbb[i], ei) != 0) ok_bb = 0;
            s1_int_drop(ei);
        }
        AUD_CHECK("C124", ok_bb, "50-tuple BOX_BIG BigInt reduce preserves all 50 BigInt fields");
        if (rbb.tag == 0) s1_int_drop(rbb.val);
        s1_int_drop(jb);
        s1_rc_drop(big_b);

        s1_rc_drop(cc);
        s1_rc_drop(ba);
    }

    AUD_CHECK("C123/C124", s1_exact_live_objects() == live0, "C123/C124 zero leaks");
}

static void c70_pop_unboxed_child(void) {
    int64_t u = s1_arr_unboxed_new(3, 4);
    int64_t s0[3] = {100, 101, 102};
    int64_t s1[3] = {200, 201, 202};
    u = s1_arr_unboxed_push_n(u, 3, s0);
    u = s1_arr_unboxed_push_n(u, 3, s1);
    (void)s1_arr_pop_checked(u, 77);
}

static void c70_slice_packed_child(void) {
    int64_t ws[2] = {s1_f64_to_bits(1.5), s1_f64_to_bits(2.5)};
    int64_t pf = s1_arr_f32_from_f64_words(ws, 2);
    (void)s1_arr_slice(pf, 0, 1);
}

static void c70_concat_unboxed_child(void) {
    int64_t u1 = s1_arr_unboxed_new(3, 2);
    int64_t u2 = s1_arr_unboxed_new(3, 2);
    int64_t s0[3] = {10, 20, 30};
    u1 = s1_arr_unboxed_push_n(u1, 3, s0);
    u2 = s1_arr_unboxed_push_n(u2, 3, s0);
    (void)s1_arr_concat(u1, u2);
}

static void test_c70_c73_w167_gaps(void) {
    int64_t live0 = s1_exact_live_objects();

    /* C70: s1_arr_eq_f64 & s1_arr_eq_typed on packed [f32] and @unboxed struct arrays */
    int64_t ws1[2] = {s1_f64_to_bits(1.5), s1_f64_to_bits(2.5)};
    int64_t ws3[2] = {s1_f64_to_bits(1.5), s1_f64_to_bits(9.5)};
    int64_t pf1 = s1_arr_f32_from_f64_words(ws1, 2);
    int64_t pf2 = s1_arr_f32_from_f64_words(ws1, 2);
    int64_t pf3 = s1_arr_f32_from_f64_words(ws3, 2);
    AUD_CHECK("C70", s1_arr_eq_f64(pf1, pf2) == 1 && s1_arr_eq_f64(pf1, pf3) == 0,
              "s1_arr_eq_f64 delegates packed [f32] without crashing");
    AUD_CHECK("C70", s1_arr_eq_typed(pf1, pf2, 2) == 1 && s1_arr_eq_typed(pf1, pf3, 2) == 0,
              "s1_arr_eq_typed(mode=2) delegates packed [f32] without crashing");
    s1_arr_f32_drop(pf1);
    s1_arr_f32_drop(pf2);
    s1_arr_f32_drop(pf3);

    int64_t u1 = s1_arr_unboxed_new(3, 2);
    int64_t u2 = s1_arr_unboxed_new(3, 2);
    int64_t u3 = s1_arr_unboxed_new(3, 2);
    int64_t sa[3] = {100, 101, 102};
    int64_t sb[3] = {200, 201, 202};
    int64_t sc[3] = {200, 201, 999};
    u1 = s1_arr_unboxed_push_n(u1, 3, sa);
    u1 = s1_arr_unboxed_push_n(u1, 3, sb);
    u2 = s1_arr_unboxed_push_n(u2, 3, sa);
    u2 = s1_arr_unboxed_push_n(u2, 3, sb);
    u3 = s1_arr_unboxed_push_n(u3, 3, sa);
    u3 = s1_arr_unboxed_push_n(u3, 3, sc);
    AUD_CHECK("C70", s1_arr_eq_f64(u1, u2) == 1 && s1_arr_eq_f64(u1, u3) == 0,
              "s1_arr_eq_f64 delegates @unboxed struct arrays and compares all fields");
    AUD_CHECK("C70", s1_arr_eq_typed(u1, u2, 2) == 1 && s1_arr_eq_typed(u1, u3, 2) == 0,
              "s1_arr_eq_typed(mode=2) delegates @unboxed struct arrays");
    s1_rc_drop(u1);
    s1_rc_drop(u2);
    s1_rc_drop(u3);

    /* C70: fail-closed traps on s1_arr_pop_checked, s1_arr_slice, s1_arr_concat */
    int ec = 0, sig = 0;
    run_in_child(c70_pop_unboxed_child, &ec, &sig);
    AUD_CHECK("C70", sig == SIGABRT || ec != 0, "s1_arr_pop_checked refuses @unboxed array");
    run_in_child(c70_slice_packed_child, &ec, &sig);
    AUD_CHECK("C70", sig == SIGABRT || ec != 0, "s1_arr_slice refuses packed [f32] array");
    run_in_child(c70_concat_unboxed_child, &ec, &sig);
    AUD_CHECK("C70", sig == SIGABRT || ec != 0, "s1_arr_concat refuses @unboxed array");

    /* C73: heterogeneous event4 array (elem 0 valid event4, elem 1 text timestamp) */
    int64_t t0 = s1_box_alloc(4, 0);
    int64_t *p0 = (int64_t *)(uintptr_t)t0;
    p0[0] = 1; p0[1] = 10; p0[2] = 20; p0[3] = 1;
    int64_t t1 = s1_box_alloc(4, 1);
    int64_t *p1 = (int64_t *)(uintptr_t)t1;
    p1[0] = s1_cstr_to_utf8((int64_t)(uintptr_t)"b1"); p1[1] = 4; p1[2] = 5; p1[3] = 6;
    int64_t arr = s1_arr_push_rc(s1_arr_push_rc(s1_arr_empty(), t0, 1), t1, 1);
    const S1Arr *ap = (const S1Arr *)(uintptr_t)arr;
    AUD_CHECK("C73", s1_arr_is_event4_stream(ap) == 0,
              "s1_arr_is_event4_stream rejects heterogeneous array with text timestamp at index 1");
    int64_t w = s1_arr_window_late(arr, 2, 0);
    int64_t wlen = s1_any_len(w);
    int64_t first = wlen > 0 ? s1_arr_get_unchecked(w, 0) : 0;
    uint32_t fkind = first != 0 ? s1_hdr_kind(s1_chdr((const void *)(uintptr_t)first)) : 0u;
    AUD_CHECK("C73", wlen == 1 && fkind == S1_KIND_ARR,
              "heterogeneous 4-tuple array chunks into 1 ARR window of 2 elements");
    if (first != 0) s1_rc_drop(first);
    s1_rc_drop(w);
    s1_rc_drop(arr);

    AUD_CHECK("C70/C73", s1_exact_live_objects() == live0, "C70/C73 w167 gap checks zero leaks");
}

int main(int argc, char **argv) {
    if (argc > 1 && strcmp(argv[1], "--report") == 0) g_report_only = 1;
    test_c122_cold_bigint_fastpath();
    test_c64();
    test_c70();
    test_c85();
    test_c86();
    test_c67();
    test_c68_c88();
    test_c87();
    test_c71();
    test_c72();
    test_c73_c75();
    test_c77();
    test_c81();
    test_c90_c91();
    test_s140();
    test_c66();
    test_c69();
    test_c74();
    test_c76();
    test_c78_c79();
    test_c83_c84();
    test_s142_small_floats();
    test_c115_c118();
    test_c123_c124();
    test_c70_c73_w167_gaps();

    int64_t live = s1_exact_live_objects();
    AUD_CHECK("FINAL", live == 0, "final s1_exact_live_objects() must be 0");
    printf("[SUMMARY] checks=%d failures=%d live=%lld\n", g_checks, g_failures, (long long)live);
    return g_failures == 0 ? 0 : 1;
}
