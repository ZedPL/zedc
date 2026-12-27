/* Comprehensive C99 RED-THEN-GREEN audit verification suite for CLAUDE_AUDIT C92..C100.
 *
 * Build & run (strict warnings + zero-leak + strict RC):
 *   gcc -std=c99 -D_GNU_SOURCE -O2 -Wall -Wextra -Werror \
 *      zed/selfhost/stage1_driver/tests/audit_rt_c92_c100_rtg_test.c -lm -ldl -lpthread -o /tmp/audit_c92_c100
 *   ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/audit_c92_c100
 *
 * RED-on-HEAD verification:
 *   Compile with -DS1_RT_SHIM_INCLUDE='"/tmp/.../head/rt_shim.c"' -DS1_AUDIT_HEAD_RED=1 and run with --report.
 */
#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#ifndef S1_RT_SHIM_INCLUDE
#define S1_RT_SHIM_INCLUDE "../rt_shim.c"
#endif
#include S1_RT_SHIM_INCLUDE

#include <math.h>
#include <sys/wait.h>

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

static int64_t make_bi_c99_neg(void) {
    /* g = -(2^63 - 1) * 4 */
    int64_t m = s1_int_mul_slow((1LL << 62) - 1, -8);
    int64_t g = s1_int_sub_slow(m, 4);
    s1_int_drop(m);
    return g;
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

static int run_in_child_stderr(void (*fn)(void), int *out_exit_code, int *out_sig, char *ebuf, size_t ecap) {
    int ep[2];
    if (pipe(ep) != 0) return -1;
    fflush(stdout);
    fflush(stderr);
    pid_t pid = fork();
    if (pid < 0) {
        close(ep[0]); close(ep[1]);
        return -1;
    }
    if (pid == 0) {
        dup2(ep[1], 2);
        close(ep[0]); close(ep[1]);
        fn();
        _exit(0);
    }
    close(ep[1]);
    size_t got = 0u;
    if (ebuf != NULL && ecap > 0u) {
        while (got + 1u < ecap) {
            ssize_t nr = read(ep[0], ebuf + got, ecap - 1u - got);
            if (nr <= 0) break;
            got += (size_t)nr;
        }
        ebuf[got] = '\0';
    }
    close(ep[0]);
    int status = 0;
    while (waitpid(pid, &status, 0) < 0) {
        if (errno != EINTR) return -1;
    }
    if (out_exit_code) *out_exit_code = WIFEXITED(status) ? WEXITSTATUS(status) : -1;
    if (out_sig) *out_sig = WIFSIGNALED(status) ? WTERMSIG(status) : 0;
    return 0;
}

/* =========================================================================
 * C92: s1_arr_reduce & s1_arr_only_pred runtime ownership/integrity
 * (Note: unwrapping S1_KIND_PAIR for tagged-union arrays is compiler-only in
 * lower_surface_ext.zed / lower_ad_ext.zed; runtime keeps pair intact + BigInt-safe.)
 * ========================================================================= */
static int64_t clo_keep_first_rc(int64_t env, int64_t x, int64_t y) {
    (void)env;
    s1_rc_drop(y);
    return x;
}

static int64_t clo_tag_is_val65536(int64_t env, int64_t p) {
    (void)env;
    const int64_t *pw = (const int64_t *)(uintptr_t)p;
    int64_t ok = (pw[0] == 101 && pw[1] == 65536) ? 1 : 0;
    s1_rc_drop(p);
    return ok;
}

static int64_t clo_bi_is_eq2(int64_t env, int64_t v) {
    int64_t ok = s1_int_cmp_slow(v, env, 4);
    s1_int_drop(v);
    return ok;
}

static void c92_child(void) {
    int64_t live0 = s1_exact_live_objects();
    /* 1. Boxed tagged union array: [#val(65536), #val(0), #val(3)] */
    int64_t a = s1_arr_empty();
    a = s1_arr_push_rc(a, s1_box_pair_rc(101, 65536, S1_PAIR_NONE), 1);
    a = s1_arr_push_rc(a, s1_box_pair_rc(101, 0, S1_PAIR_NONE), 1);
    a = s1_arr_push_rc(a, s1_box_pair_rc(101, 3, S1_PAIR_NONE), 1);

    int64_t c_fst = s1_box_pair_rc((int64_t)(uintptr_t)clo_keep_first_rc, 0, S1_PAIR_NONE);
    int64_t c_hit = s1_box_pair_rc((int64_t)(uintptr_t)clo_tag_is_val65536, 0, S1_PAIR_NONE);

    S1Word r = s1_arr_reduce(a, c_fst, 999);
    if (r.tag != 0) _exit(2);
    S1Word ur = s1_unbox_any_tagged(r.val);
    if (ur.tag != 101 || ur.val != 65536) _exit(3);
    s1_rc_drop(r.val);

    S1Word op = s1_arr_only_pred(a, c_hit, 91, 92);
    if (op.tag != 0) _exit(4);
    S1Word uop = s1_unbox_any_tagged(op.val);
    if (uop.tag != 101 || uop.val != 65536) _exit(5);
    s1_rc_drop(op.val);

    s1_rc_drop(c_fst); s1_rc_drop(c_hit); s1_rc_drop(a);

    /* 2. s1_arr_only_pred on BigInt array (RED on HEAD via C67 UAF!) */
    int64_t ba = s1_arr_empty();
    ba = s1_arr_push_rc(ba, make_bi_2pow_plus(72, 1), 0);
    ba = s1_arr_push_rc(ba, make_bi_2pow_plus(72, 2), 0);
    ba = s1_arr_push_rc(ba, make_bi_2pow_plus(72, 3), 0);
    int64_t target = make_bi_2pow_plus(72, 2);
    s1_int_dup(target);
    int64_t c_bi = s1_box_pair_rc((int64_t)(uintptr_t)clo_bi_is_eq2, target, S1_PAIR_NONE);
    S1Word bop = s1_arr_only_pred(ba, c_bi, 91, 92);
    int64_t junk = make_bi_2pow_plus(72, 999);
    if (bop.tag != 0 || !s1_int_cmp_slow(bop.val, target, 4)) _exit(6);
    int64_t b0 = s1_arr_get_unchecked(ba, 0);
    int64_t exp0 = make_bi_2pow_plus(72, 1);
    if (!s1_int_cmp_slow(b0, exp0, 4)) _exit(7);
    s1_int_drop(b0); s1_int_drop(exp0); s1_int_drop(junk); s1_int_drop(bop.val);
    s1_rc_drop(c_bi); s1_int_drop(target); s1_rc_drop(ba);

    if (s1_exact_live_objects() != live0) _exit(8);
    _exit(0);
}

static void test_c92(void) {
    int rc = -1, sig = 0;
    run_in_child(c92_child, &rc, &sig);
    AUD_CHECK("C92", sig == 0 && rc == 0,
              "s1_arr_reduce & s1_arr_only_pred preserve tagged pairs and BigInt refs with 0 leaks");
}

/* =========================================================================
 * C93: findKey / findEntry & general #any comparison (s1_val_eq / s1_val_cmp)
 * on ordinary integers >= 65536 divisible by 8 (RED: SIGSEGV on HEAD!)
 * ========================================================================= */
static int64_t clo_val_ne_env(int64_t env, int64_t v) {
    return s1_val_eq(v, env) == 0 ? 1 : 0;
}

static void c93_child(void) {
    int64_t live0 = s1_exact_live_objects();
    int64_t a = s1_arr_empty();
    a = s1_arr_push_rc(a, 1, 0);
    a = s1_arr_push_rc(a, 65536, 0);
    a = s1_arr_push_rc(a, 1000000, 0);
    a = s1_arr_push_rc(a, 3, 0);

    int64_t c_ne1 = s1_box_pair_rc((int64_t)(uintptr_t)clo_val_ne_env, 1, S1_PAIR_NONE);
    S1Word fk = s1_arr_find_key(a, c_ne1, 99);
    if (fk.tag != 0 || fk.val != 1) _exit(2);
    S1Word fe = s1_arr_find_entry(a, c_ne1, 99);
    if (fe.tag != 0) _exit(3);
    const int64_t *ep = (const int64_t *)(uintptr_t)fe.val;
    if (ep[0] != 1 || ep[1] != 65536) _exit(4);
    s1_rc_drop(fe.val);

    /* Direct s1_val_eq & s1_val_cmp across 65536..2^47 ints vs ints & real heap strings */
    const int64_t ints[] = {65536, 65544, 80000, 1000000, 4200000, 1000000000LL, (1LL << 32), 100000000000000LL};
    int64_t hs = make_str("hello_c93");
    int64_t hs2 = make_str("hello_c93");
    if (s1_val_eq(hs, hs2) != 1 || s1_val_cmp(hs, hs2) != 0) _exit(5);
    for (size_t i = 0; i < sizeof(ints) / sizeof(ints[0]); ++i) {
        if (s1_val_eq(ints[i], 1) != 0) _exit(6);
        if (s1_val_eq(ints[i], ints[i]) != 1) _exit(7);
        if (s1_val_eq(ints[i], hs) != 0) _exit(8);
        if (s1_val_cmp(ints[i], 1) <= 0) _exit(9);
        if (s1_val_cmp(1, ints[i]) >= 0) _exit(10);
        if (s1_val_cmp(ints[i], ints[i]) != 0) _exit(11);
    }
    if (s1_val_cmp(65536, 65544) >= 0) _exit(12);
    s1_rc_drop(hs); s1_rc_drop(hs2);
    s1_rc_drop(c_ne1); s1_rc_drop(a);

    if (s1_exact_live_objects() != live0) _exit(13);
    _exit(0);
}

static void test_c93(void) {
    int rc = -1, sig = 0;
    run_in_child(c93_child, &rc, &sig);
    AUD_CHECK("C93", sig == 0 && rc == 0,
              "findKey/findEntry & s1_val_eq/s1_val_cmp must not SIGSEGV on ints >= 65536 divisible by 8");
}

/* =========================================================================
 * C94: xs.delay(n) (s1_arr_delay_n) on arrays, strings, Z-sets, tuples, unions
 * ========================================================================= */
static void c94_tuple_delay_child(void) {
    int64_t t0 = s1_box_alloc(2, 0);
    ((int64_t *)(uintptr_t)t0)[0] = 1; ((int64_t *)(uintptr_t)t0)[1] = 2;
    int64_t t1 = s1_box_alloc(2, 0);
    ((int64_t *)(uintptr_t)t1)[0] = 3; ((int64_t *)(uintptr_t)t1)[1] = 4;
    int64_t a = s1_arr_push_rc(s1_arr_push_rc(s1_arr_empty(), t0, 1), t1, 1);
    /* Must fail closed (abort via s1_rt_fatal) rather than putting NULL in slot 0 */
    int64_t d = s1_arr_delay_n(a, 1);
    int64_t e0 = s1_arr_get_unchecked(d, 0);
    /* On HEAD, d[0] is NULL (0), so the next check fails/exits 0 instead of trapping! */
    if (e0 == 0) _exit(0);
    s1_rc_drop(e0); s1_rc_drop(d); s1_rc_drop(a);
    _exit(0);
}

static void c94_union_delay_child(void) {
    int64_t u0 = s1_box_pair_rc(101, 42, S1_PAIR_NONE);
    int64_t u1 = s1_box_pair_rc(102, 99, S1_PAIR_NONE);
    int64_t a = s1_arr_push_rc(s1_arr_push_rc(s1_arr_empty(), u0, 1), u1, 1);
    int64_t d = s1_arr_delay_n(a, 1);
    (void)d;
    _exit(0);
}

static void c94_valid_child(void) {
    int64_t live0 = s1_exact_live_objects();

    /* 1. [[1], [1, 2]].delay(1) -> [[], [1]] with valid non-NULL S1Arr at slot 0! */
    int64_t inner0 = s1_arr_push_rc(s1_arr_empty(), 1, 0);
    int64_t inner1 = s1_arr_push_rc(s1_arr_push_rc(s1_arr_empty(), 1, 0), 2, 0);
    int64_t nested = s1_arr_push_rc(s1_arr_push_rc(s1_arr_empty(), inner0, 1), inner1, 1);
    int64_t dn = s1_arr_delay_n(nested, 1);
    int64_t dn0 = s1_arr_get_unchecked(dn, 0);
    int64_t dn1 = s1_arr_get_unchecked(dn, 1);
    if (dn0 == 0 || s1_hdr_kind(s1_chdr((const void *)(uintptr_t)dn0)) != S1_KIND_ARR || s1_any_len(dn0) != 0) _exit(2);
    if (s1_any_len(dn1) != 1 || s1_arr_get_unchecked(dn1, 0) != 1) _exit(3);
    s1_rc_drop(dn0); s1_rc_drop(dn1); s1_rc_drop(dn); s1_rc_drop(nested);

    /* 2. ["a", "b"].delay(1) -> ["", "a"] with valid non-NULL S1Str at slot 0! */
    int64_t sa = s1_arr_push_rc(s1_arr_push_rc(s1_arr_empty(), make_str("a"), 1), make_str("b"), 1);
    int64_t ds = s1_arr_delay_n(sa, 1);
    int64_t ds0 = s1_arr_get_unchecked(ds, 0);
    int64_t ds1 = s1_arr_get_unchecked(ds, 1);
    int64_t exp_a = make_str("a");
    if (ds0 == 0 || s1_hdr_kind(s1_chdr((const void *)(uintptr_t)ds0)) != S1_KIND_STR || s1_any_len(ds0) != 0) _exit(4);
    if (!s1_str_eq(ds1, exp_a)) _exit(5);
    s1_rc_drop(exp_a); s1_rc_drop(ds0); s1_rc_drop(ds1); s1_rc_drop(ds); s1_rc_drop(sa);

    /* 3. ZSet stream [z1, z2].delay(1) -> [0, z1] (valid empty ZSet at slot 0!) */
    int64_t z1 = s1_zset_insert(0, 10, 1);
    int64_t z2 = s1_zset_insert(0, 20, 1);
    int64_t za = s1_arr_push_rc(s1_arr_push_rc(s1_arr_empty(), z1, 1), z2, 1);
    int64_t dz = s1_arr_delay_n(za, 1);
    int64_t dz0 = s1_arr_get_unchecked(dz, 0);
    int64_t dz1 = s1_arr_get_unchecked(dz, 1);
    if (dz0 != 0 || s1_map_len(dz1) != 1) _exit(6);
    s1_rc_drop(dz1); s1_rc_drop(dz); s1_rc_drop(za);

#ifndef S1_AUDIT_HEAD_RED
    /* 4. Explicit zero helper s1_arr_delay_n_zero on tuples [(1,2),(3,4)] with zero (0,0) */
    int64_t t0 = s1_box_alloc(2, 0); ((int64_t *)(uintptr_t)t0)[0] = 1; ((int64_t *)(uintptr_t)t0)[1] = 2;
    int64_t t1 = s1_box_alloc(2, 0); ((int64_t *)(uintptr_t)t1)[0] = 3; ((int64_t *)(uintptr_t)t1)[1] = 4;
    int64_t ta = s1_arr_push_rc(s1_arr_push_rc(s1_arr_empty(), t0, 1), t1, 1);
    int64_t tz = s1_box_alloc(2, 0); ((int64_t *)(uintptr_t)tz)[0] = 0; ((int64_t *)(uintptr_t)tz)[1] = 0;
    int64_t dt = s1_arr_delay_n_zero(ta, 1, tz);
    int64_t dt0 = s1_arr_get_unchecked(dt, 0);
    int64_t dt1 = s1_arr_get_unchecked(dt, 1);
    if (((const int64_t *)(uintptr_t)dt0)[0] != 0 || ((const int64_t *)(uintptr_t)dt0)[1] != 0) _exit(7);
    if (((const int64_t *)(uintptr_t)dt1)[0] != 1 || ((const int64_t *)(uintptr_t)dt1)[1] != 2) _exit(8);
    s1_rc_drop(dt0); s1_rc_drop(dt1); s1_rc_drop(dt); s1_rc_drop(tz); s1_rc_drop(ta);
#endif

    if (s1_exact_live_objects() != live0) _exit(9);
    _exit(0);
}

static void test_c94(void) {
    int rc = -1, sig = 0;
    run_in_child(c94_valid_child, &rc, &sig);
    AUD_CHECK("C94", sig == 0 && rc == 0,
              "s1_arr_delay_n produces valid empty Array/String/ZSet zeros (and s1_arr_delay_n_zero works for tuples) with 0 leaks");

    char ebuf[256];
    memset(ebuf, 0, sizeof(ebuf));
    run_in_child_stderr(c94_tuple_delay_child, &rc, &sig, ebuf, sizeof(ebuf));
    AUD_CHECK("C94", (sig == SIGABRT) && strstr(ebuf, "s1_arr_delay_n") != NULL,
              "s1_arr_delay_n on tuples must fail closed via s1_rt_fatal instead of inserting NULL");

    memset(ebuf, 0, sizeof(ebuf));
    run_in_child_stderr(c94_union_delay_child, &rc, &sig, ebuf, sizeof(ebuf));
    AUD_CHECK("C94", (sig == SIGABRT) && strstr(ebuf, "s1_arr_delay_n") != NULL,
              "s1_arr_delay_n on unions must fail closed via s1_rt_fatal instead of inserting NULL");
}

/* =========================================================================
 * C95: integrate / differentiate on f64 & non-ZSet RC arrays (strings/tuples)
 * ========================================================================= */
static void c95_str_integrate_child(void) {
    int64_t a = s1_arr_push_rc(s1_arr_push_rc(s1_arr_empty(), make_str("a"), 1), make_str("b"), 1);
    int64_t r = s1_arr_integrate(a);
    (void)r;
    _exit(0);
}

static void c95_tuple_diff_child(void) {
    int64_t t0 = s1_box_alloc(2, 0); ((int64_t *)(uintptr_t)t0)[0] = 1; ((int64_t *)(uintptr_t)t0)[1] = 2;
    int64_t t1 = s1_box_alloc(2, 0); ((int64_t *)(uintptr_t)t1)[0] = 3; ((int64_t *)(uintptr_t)t1)[1] = 4;
    int64_t a = s1_arr_push_rc(s1_arr_push_rc(s1_arr_empty(), t0, 1), t1, 1);
    int64_t r = s1_arr_differentiate(a);
    (void)r;
    _exit(0);
}

static void test_c95(void) {
    int64_t live0 = s1_exact_live_objects();
    int rc = -1, sig = 0;
    char ebuf[256];

    memset(ebuf, 0, sizeof(ebuf));
    run_in_child_stderr(c95_str_integrate_child, &rc, &sig, ebuf, sizeof(ebuf));
    AUD_CHECK("C95", sig == SIGABRT && strstr(ebuf, "s1_arr_integrate") != NULL,
              "s1_arr_integrate on [Utf8String] must fail closed via s1_rt_fatal, not crash/corrupt");

    memset(ebuf, 0, sizeof(ebuf));
    run_in_child_stderr(c95_tuple_diff_child, &rc, &sig, ebuf, sizeof(ebuf));
    AUD_CHECK("C95", sig == SIGABRT && strstr(ebuf, "s1_arr_differentiate") != NULL,
              "s1_arr_differentiate on [(int,int)] must fail closed via s1_rt_fatal, not crash/corrupt");

    /* f64 integrate & differentiate: [0.5, 1.5, 2.0].differentiate() == [0.5, 1.0, 0.5] */
    {
        int64_t fa = s1_arr_empty();
        fa = s1_arr_push_rc(fa, s1_f64_to_bits(0.5), 0);
        fa = s1_arr_push_rc(fa, s1_f64_to_bits(1.5), 0);
        fa = s1_arr_push_rc(fa, s1_f64_to_bits(2.0), 0);
#ifndef S1_AUDIT_HEAD_RED
        int64_t df = s1_arr_differentiate_f64(fa);
        int64_t ig = s1_arr_integrate_f64(df);
#else
        int64_t df = s1_arr_differentiate(fa);
        int64_t ig = s1_arr_integrate(df);
#endif
        AUD_CHECK("C95", s1_any_len(df) == 3
                  && s1_f64_from_bits(s1_arr_get_unchecked(df, 0)) == 0.5
                  && s1_f64_from_bits(s1_arr_get_unchecked(df, 1)) == 1.0
                  && s1_f64_from_bits(s1_arr_get_unchecked(df, 2)) == 0.5,
                  "[0.5, 1.5, 2.0].differentiate_f64() == [0.5, 1.0, 0.5]");
        AUD_CHECK("C95", s1_any_len(ig) == 3
                  && s1_f64_from_bits(s1_arr_get_unchecked(ig, 0)) == 0.5
                  && s1_f64_from_bits(s1_arr_get_unchecked(ig, 1)) == 1.5
                  && s1_f64_from_bits(s1_arr_get_unchecked(ig, 2)) == 2.0,
                  "[0.5, 1.0, 0.5].integrate_f64() == [0.5, 1.5, 2.0]");
        s1_rc_drop(ig); s1_rc_drop(df); s1_rc_drop(fa);
    }

    /* Z-set integrate/differentiate still work cleanly */
    {
        int64_t z0 = s1_zset_insert(0, 1, 2);
        int64_t z1 = s1_zset_insert(0, 1, 3);
        int64_t za = s1_arr_push_rc(s1_arr_push_rc(s1_arr_empty(), z0, 1), z1, 1);
        int64_t zi = s1_arr_integrate(za);
        int64_t zd = s1_arr_differentiate(zi);
        int64_t zi1 = s1_arr_get_unchecked(zi, 1);
        int64_t zd1 = s1_arr_get_unchecked(zd, 1);
        S1Word w_i = s1_map_get(zi1, 1, 0, -1);
        S1Word w_d = s1_map_get(zd1, 1, 0, -1);
        AUD_CHECK("C95", w_i.tag == 0 && w_i.val == 5 && w_d.tag == 0 && w_d.val == 3,
                  "ZSet stream integrate/differentiate round-trip exact");
        s1_rc_drop(zi1); s1_rc_drop(zd1); s1_rc_drop(zd); s1_rc_drop(zi); s1_rc_drop(za);
    }

    AUD_CHECK("C95", s1_exact_live_objects() == live0, "C95 zero leaks");
}

/* =========================================================================
 * C96: whereMap & findMap when callback returns plain int, Utf8String, 65536,
 * or tagged union int | #none
 * ========================================================================= */
static int64_t clo_mul3(int64_t env, int64_t v) { (void)env; return v * 3; }
static int64_t clo_mul65536(int64_t env, int64_t v) { (void)env; return v * 65536; }
static int64_t clo_fmt_a(int64_t env, int64_t v) {
    (void)env;
    char buf[32];
    snprintf(buf, sizeof(buf), "a%lld", (long long)v);
    return make_str(buf);
}
static int64_t clo_even_or_none(int64_t env, int64_t v) {
    int64_t none_tag = env;
    if ((v & 1) == 0) return s1_box_pair_rc(0, v * 10, S1_PAIR_NONE);
    return s1_box_pair_rc(none_tag, 0, S1_PAIR_NONE);
}

static void c96_child(void) {
    int64_t live0 = s1_exact_live_objects();
    const int64_t NONE = 777;
    int64_t a = s1_arr_push_rc(s1_arr_push_rc(s1_arr_empty(), 1, 0), 2, 0);

    /* 1. Plain small int callback: v -> v * 3 */
    int64_t c_m3 = s1_box_pair_rc((int64_t)(uintptr_t)clo_mul3, 0, S1_PAIR_NONE);
    int64_t wm1 = s1_arr_where_map_rc(a, c_m3, NONE, 0);
    if (s1_any_len(wm1) != 2 || s1_arr_get_unchecked(wm1, 0) != 3 || s1_arr_get_unchecked(wm1, 1) != 6) _exit(2);
    S1Word fm1 = s1_arr_find_map(a, c_m3, NONE, 0);
    if (fm1.tag != 0 || fm1.val != 3) _exit(3);
    s1_rc_drop(wm1); s1_rc_drop(c_m3);

    /* 2. Plain Utf8String callback: v -> "a${v}" (must NOT drop or leak!) */
    int64_t c_str = s1_box_pair_rc((int64_t)(uintptr_t)clo_fmt_a, 0, S1_PAIR_NONE);
    int64_t wm2 = s1_arr_where_map_rc(a, c_str, NONE, 1);
    int64_t s_a1 = make_str("a1"), s_a2 = make_str("a2");
    if (s1_any_len(wm2) != 2) _exit(4);
    int64_t e0 = s1_arr_get_unchecked(wm2, 0), e1 = s1_arr_get_unchecked(wm2, 1);
    if (!s1_str_eq(e0, s_a1) || !s1_str_eq(e1, s_a2)) _exit(5);
    s1_rc_drop(e0); s1_rc_drop(e1);
    S1Word fm2 = s1_arr_find_map(a, c_str, NONE, 1);
    if (fm2.tag != 0 || !s1_str_eq(fm2.val, s_a1)) _exit(6);
    s1_rc_drop(fm2.val);
    s1_rc_drop(s_a1); s1_rc_drop(s_a2); s1_rc_drop(wm2); s1_rc_drop(c_str);

    /* 3. Plain 65536*v callback (SIGSEGVs on HEAD!) */
    int64_t c_65k = s1_box_pair_rc((int64_t)(uintptr_t)clo_mul65536, 0, S1_PAIR_NONE);
    int64_t wm3 = s1_arr_where_map_rc(a, c_65k, NONE, 0);
    if (s1_any_len(wm3) != 2 || s1_arr_get_unchecked(wm3, 0) != 65536 || s1_arr_get_unchecked(wm3, 1) != 131072) _exit(7);
    S1Word fm3 = s1_arr_find_map(a, c_65k, NONE, 0);
    if (fm3.tag != 0 || fm3.val != 65536) _exit(8);
    s1_rc_drop(wm3); s1_rc_drop(c_65k);

    /* 4. Tagged union int | #none callback still filters #none cleanly */
    int64_t c_opt = s1_box_pair_rc((int64_t)(uintptr_t)clo_even_or_none, NONE, S1_PAIR_NONE);
    int64_t wm4 = s1_arr_where_map_rc(a, c_opt, NONE, 0);
    if (s1_any_len(wm4) != 1 || s1_arr_get_unchecked(wm4, 0) != 20) _exit(9);
    S1Word fm4 = s1_arr_find_map(a, c_opt, NONE, 0);
    if (fm4.tag != 0 || fm4.val != 20) _exit(10);
    s1_rc_drop(wm4); s1_rc_drop(c_opt);
    s1_rc_drop(a);

    if (s1_exact_live_objects() != live0) _exit(11);
    _exit(0);
}

static void test_c96(void) {
    int rc = -1, sig = 0;
    run_in_child(c96_child, &rc, &sig);
    AUD_CHECK("C96", sig == 0 && rc == 0,
              "whereMap & findMap must keep plain int/Utf8String/65536 results and filter #none with 0 leaks");
}

/* =========================================================================
 * C97: zset_insert with 65536/80000 on empty/canceled Z-sets & pair mismatch
 * ========================================================================= */
static void c97_empty_ints_child(void) {
    int64_t live0 = s1_exact_live_objects();

    /* 1. zset([]).zset_insert(65536, 2) */
    int64_t z1 = s1_zset_insert(0, 65536, 2);
    S1Word w1 = s1_map_get(z1, 65536, 0, -1);
    if (w1.tag != 0 || w1.val != 2) _exit(2);
    s1_rc_drop(z1);

    /* 2. z = zset([(3, 1)]), z.zset_add(z.zset_negate()).zset_insert(65536, 2) */
    int64_t z2 = s1_zset_insert(0, 3, 1);
    int64_t zn = s1_zset_negate(z2);
    int64_t z0 = s1_zset_add(z2, zn);
    int64_t z2b = s1_zset_insert(z0, 65536, 2);
    S1Word w2 = s1_map_get(z2b, 65536, 0, -1);
    if (w2.tag != 0 || w2.val != 2) _exit(3);
    s1_rc_drop(z2b); s1_rc_drop(z0); s1_rc_drop(zn); s1_rc_drop(z2);

    /* 3. zset([(3, 1), (3, -1)]).zset_insert(80000, 2) */
    int64_t z3a = s1_zset_insert(0, 3, 1);
    int64_t z3b = s1_zset_insert(z3a, 3, -1);
    int64_t z3c = s1_zset_insert(z3b, 80000, 2);
    S1Word w3 = s1_map_get(z3c, 80000, 0, -1);
    if (w3.tag != 0 || w3.val != 2) _exit(4);
    s1_rc_drop(z3c); s1_rc_drop(z3b); s1_rc_drop(z3a);

    /* 4. String & tuple keys into empty Z-set still work cleanly */
    int64_t ks = make_str("alpha");
    int64_t zs = s1_zset_insert(0, ks, 4);
    int64_t ks2 = make_str("alpha");
    S1Word ws = s1_map_get(zs, ks2, 1, -1);
    if (ws.tag != 0 || ws.val != 4) _exit(5);
    s1_rc_drop(ks); s1_rc_drop(ks2); s1_rc_drop(zs);

#ifndef S1_AUDIT_HEAD_RED
    /* 5. Explicit typed helper s1_zset_insert_krc */
    int64_t zk = s1_zset_insert_krc(0, 65536, 5, 0);
    S1Word wk = s1_map_get(zk, 65536, 0, -1);
    if (wk.tag != 0 || wk.val != 5) _exit(6);
    s1_rc_drop(zk);
#endif

    if (s1_exact_live_objects() != live0) _exit(7);
    _exit(0);
}

static void c97_pair_mismatch_child(void) {
    /* zset([(3, 7, 1)]).zset_insert(5, 2) -> must fail closed via s1_rt_fatal, NOT SIGSEGV! */
    int64_t t = s1_box_alloc(3, 0);
    ((int64_t *)(uintptr_t)t)[0] = 3; ((int64_t *)(uintptr_t)t)[1] = 7; ((int64_t *)(uintptr_t)t)[2] = 1;
    int64_t a = s1_arr_push_rc(s1_arr_empty(), t, 1);
    int64_t zp = s1_zset_from_arr(a);
    s1_rc_drop(a);
    int64_t bad = s1_zset_insert(zp, 5, 2);
    (void)bad;
    _exit(0);
}

static void test_c97(void) {
    int rc = -1, sig = 0;
    run_in_child(c97_empty_ints_child, &rc, &sig);
    AUD_CHECK("C97", sig == 0 && rc == 0,
              "s1_zset_insert on empty/canceled Z-sets must handle 65536/80000 and string/tuple keys with 0 leaks");

    char ebuf[256];
    memset(ebuf, 0, sizeof(ebuf));
    run_in_child_stderr(c97_pair_mismatch_child, &rc, &sig, ebuf, sizeof(ebuf));
    AUD_CHECK("C97", sig == SIGABRT && strstr(ebuf, "s1_zset_insert") != NULL,
              "s1_zset_insert of plain int into (k,v) pair Z-set must fail closed via s1_rt_fatal, not SIGSEGV");
}

/* =========================================================================
 * C98: simplify/expand 2-arg s1_ad_eval2 on 65536, 70000, strings, BigInts
 * ========================================================================= */
static int64_t clo_add2(int64_t env, int64_t a, int64_t b) {
    (void)env;
    int64_t r = s1_int_add_slow(a, b);
    s1_int_drop(a);
    s1_int_drop(b);
    return r;
}

static int64_t clo_cat2(int64_t env, int64_t a, int64_t b) {
    (void)env;
    int64_t r = s1_str_concat(a, b);
    s1_rc_drop(a);
    s1_rc_drop(b);
    return r;
}

static void c98_child(void) {
    int64_t live0 = s1_exact_live_objects();
    int64_t c_add = s1_box_pair_rc((int64_t)(uintptr_t)clo_add2, 0, S1_PAIR_NONE);
    int64_t c_cat = s1_box_pair_rc((int64_t)(uintptr_t)clo_cat2, 0, S1_PAIR_NONE);

    /* 1. Ordinary ints divisible by 8 (SIGSEGV on HEAD!) */
    int64_t r1 = s1_ad_eval2(c_add, 65536, 70000);
    if (r1 != 135536) _exit(2);

    /* 2. Heap strings (proper RC dup & drop) */
    int64_t s1 = make_str("foo"), s2 = make_str("bar"), exp = make_str("foobar");
    int64_t r2 = s1_ad_eval2(c_cat, s1, s2);
    if (!s1_str_eq(r2, exp)) _exit(3);
    s1_rc_drop(r2); s1_rc_drop(exp); s1_rc_drop(s1); s1_rc_drop(s2);

    /* 3. BigInts (proper BigInt dup & drop) */
    int64_t b1 = make_bi_2pow_plus(72, 10), b2 = make_bi_2pow_plus(72, 20);
    int64_t r3 = s1_ad_eval2(c_add, b1, b2);
    int64_t e3 = s1_int_add_slow(b1, b2);
    if (!s1_int_cmp_slow(r3, e3, 4)) _exit(4);
    s1_int_drop(r3); s1_int_drop(e3); s1_int_drop(b1); s1_int_drop(b2);

#ifndef S1_AUDIT_HEAD_RED
    int64_t r4 = s1_ad_eval2_rc(c_add, 65536, 70000, 0, 0);
    if (r4 != 135536) _exit(5);
#endif

    s1_rc_drop(c_add); s1_rc_drop(c_cat);
    if (s1_exact_live_objects() != live0) _exit(6);
    _exit(0);
}

static void test_c98(void) {
    int rc = -1, sig = 0;
    run_in_child(c98_child, &rc, &sig);
    AUD_CHECK("C98", sig == 0 && rc == 0,
              "s1_ad_eval2 must handle 65536/70000, strings, and BigInts without SIGSEGV/UAF/leaks");
}

/* =========================================================================
 * C99: Negative BigInt length/index in slice, take, drop, delay, window
 * ========================================================================= */
static void test_c99(void) {
    int64_t live0 = s1_exact_live_objects();
    int64_t g = make_bi_c99_neg();            /* -(2^63 - 1) * 4 */
    int64_t gp = s1_int_neg_slow(g);          /* +(2^63 - 1) * 4 */

    int64_t a = s1_arr_empty();
    for (int64_t i = 1; i <= 4; ++i) a = s1_arr_push_rc(a, i, 0);

    int64_t t_neg = s1_arr_take(a, g);
    AUD_CHECK("C99", s1_any_len(t_neg) == 0, "a.take(neg_bigint) == []");
    int64_t t_pos = s1_arr_take(a, gp);
    AUD_CHECK("C99", s1_any_len(t_pos) == 4 && s1_arr_eq(t_pos, a) == 1, "a.take(pos_bigint) == a");
    s1_rc_drop(t_neg); s1_rc_drop(t_pos);

    int64_t d_neg = s1_arr_drop(a, g);
    AUD_CHECK("C99", s1_any_len(d_neg) == 4 && s1_arr_eq(d_neg, a) == 1, "a.drop(neg_bigint) == a");
    int64_t d_pos = s1_arr_drop(a, gp);
    AUD_CHECK("C99", s1_any_len(d_pos) == 0, "a.drop(pos_bigint) == []");
    s1_rc_drop(d_neg); s1_rc_drop(d_pos);

    int64_t sl_neg = s1_arr_slice(a, g, 2);
    AUD_CHECK("C99", s1_any_len(sl_neg) == 2 && s1_arr_get_unchecked(sl_neg, 0) == 1 && s1_arr_get_unchecked(sl_neg, 1) == 2,
              "a.slice(neg_bigint, 2) == [1, 2]");
    int64_t sl_hi_neg = s1_arr_slice(a, 0, g);
    AUD_CHECK("C99", s1_any_len(sl_hi_neg) == 0, "a.slice(0, neg_bigint) == []");
    int64_t sl_pos = s1_arr_slice(a, 1, gp);
    AUD_CHECK("C99", s1_any_len(sl_pos) == 3 && s1_arr_get_unchecked(sl_pos, 0) == 2, "a.slice(1, pos_bigint) == [2,3,4]");
    s1_rc_drop(sl_neg); s1_rc_drop(sl_hi_neg); s1_rc_drop(sl_pos);

    int64_t st = make_str("abcd");
    int64_t ss_neg = s1_str_slice(st, 0, g);
    AUD_CHECK("C99", s1_any_len(ss_neg) == 0, "\"abcd\".slice(0, neg_bigint) == \"\"");
    int64_t ss_lo_neg = s1_str_slice(st, g, 2);
    int64_t exp_ab = make_str("ab");
    AUD_CHECK("C99", s1_str_eq(ss_lo_neg, exp_ab) == 1, "\"abcd\".slice(neg_bigint, 2) == \"ab\"");
    int64_t ss_pos = s1_str_slice(st, 1, gp);
    int64_t exp_bcd = make_str("bcd");
    AUD_CHECK("C99", s1_str_eq(ss_pos, exp_bcd) == 1, "\"abcd\".slice(1, pos_bigint) == \"bcd\"");
    s1_rc_drop(ss_neg); s1_rc_drop(ss_lo_neg); s1_rc_drop(ss_pos);
    s1_rc_drop(exp_ab); s1_rc_drop(exp_bcd); s1_rc_drop(st);

    int64_t dl_neg = s1_arr_delay_n(a, g);
    AUD_CHECK("C99", s1_arr_eq(dl_neg, a) == 1, "a.delay(neg_bigint) == a (same as delay(-5))");
    int64_t dl_pos = s1_arr_delay_n(a, gp);
    AUD_CHECK("C99", s1_any_len(dl_pos) == 4 && s1_arr_get_unchecked(dl_pos, 0) == 0 && s1_arr_get_unchecked(dl_pos, 3) == 0,
              "a.delay(pos_bigint) == [0,0,0,0]");
    s1_rc_drop(dl_neg); s1_rc_drop(dl_pos);

    int64_t wn_neg = s1_arr_window(a, g);
    int64_t wn_m5 = s1_arr_window(a, -5);
    AUD_CHECK("C99", s1_any_len(wn_neg) == 0 && s1_any_len(wn_neg) == s1_any_len(wn_m5),
              "a.window(neg_bigint) == a.window(-5) == []");
    int64_t swn_neg = s1_arr_sliding_window_step(a, g, 1);
    int64_t swn_sneg = s1_arr_sliding_window_step(a, 2, g);
    AUD_CHECK("C99", s1_any_len(swn_neg) == 0 && s1_any_len(swn_sneg) == 0,
              "a.sliding_window with neg_bigint width/slide == []");
    s1_rc_drop(wn_neg); s1_rc_drop(wn_m5); s1_rc_drop(swn_neg); s1_rc_drop(swn_sneg);

    /* Randomized 240-case check against exact reference clamp */
    uint64_t rng = 0x51C99000DEADBEEFULL;
    int bad_fuzz = 0;
    for (int it = 0; it < 240; ++it) {
        rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
        int kind = (int)(rng % 5u);
        int64_t sz;
        int64_t ref_sz;
        if (kind == 0) { sz = make_bi_c99_neg(); ref_sz = -1000; }
        else if (kind == 1) { sz = make_bi_2pow_plus(70, (int64_t)(rng & 255u)); ref_sz = 1000; }
        else { ref_sz = (int64_t)((int)(rng % 15u) - 7); sz = ref_sz; }

        int64_t r_tk = s1_arr_take(a, sz);
        int64_t exp_tk = ref_sz < 0 ? 0 : (ref_sz > 4 ? 4 : ref_sz);
        if (s1_any_len(r_tk) != exp_tk) bad_fuzz++;
        s1_rc_drop(r_tk);

        int64_t r_dr = s1_arr_drop(a, sz);
        int64_t exp_dr = ref_sz < 0 ? 4 : (ref_sz > 4 ? 0 : 4 - ref_sz);
        if (s1_any_len(r_dr) != exp_dr) bad_fuzz++;
        s1_rc_drop(r_dr);

        int64_t r_sl = s1_arr_slice(a, sz, 3);
        int64_t clo = ref_sz < 0 ? 0 : (ref_sz > 4 ? 4 : ref_sz);
        int64_t exp_sl = clo >= 3 ? 0 : (3 - clo);
        if (s1_any_len(r_sl) != exp_sl) bad_fuzz++;
        s1_rc_drop(r_sl);

        s1_int_drop(sz);
    }
    AUD_CHECK("C99", bad_fuzz == 0, "240 randomized BigInt/i64 take/drop/slice cases match reference");

    s1_rc_drop(a);
    s1_int_drop(g);
    s1_int_drop(gp);
    AUD_CHECK("C99", s1_exact_live_objects() == live0, "C99 zero leaks");
}

/* =========================================================================
 * C100: Unchecked mallocs in s1_ad_grad_n / s1_ad_jvp_n / s1_ad_vjp_n
 * must fail via s1_oom_abort (SIGABRT + function name), NOT SIGSEGV at NULL!
 * ========================================================================= */
static void c100_grad_oom_child(void) {
    /* Huge k causes malloc to fail (NULL) or overflow; HEAD dereferences NULL -> SIGSEGV! */
    int64_t k = (int64_t)1 << 55;
    int64_t r = s1_ad_grad_n(0, 0, k);
    (void)r;
    _exit(0);
}

static void c100_jvp_oom_child(void) {
    int64_t k = (int64_t)1 << 55;
    int64_t r = s1_ad_jvp_n(0, 0, 0, k);
    (void)r;
    _exit(0);
}

static void c100_vjp_oom_child(void) {
    int64_t k = (int64_t)1 << 55;
    int64_t r = s1_ad_vjp_n(0, 0, 0, k);
    (void)r;
    _exit(0);
}

static void test_c100(void) {
    int rc = -1, sig = 0;
    char ebuf[256];

    memset(ebuf, 0, sizeof(ebuf));
    run_in_child_stderr(c100_grad_oom_child, &rc, &sig, ebuf, sizeof(ebuf));
    AUD_CHECK("C100", sig == SIGABRT && strstr(ebuf, "s1_ad_grad_n") != NULL,
              "s1_ad_grad_n OOM must call s1_oom_abort('s1_ad_grad_n'), not SIGSEGV");

    memset(ebuf, 0, sizeof(ebuf));
    run_in_child_stderr(c100_jvp_oom_child, &rc, &sig, ebuf, sizeof(ebuf));
    AUD_CHECK("C100", sig == SIGABRT && strstr(ebuf, "s1_ad_jvp_n") != NULL,
              "s1_ad_jvp_n OOM must call s1_oom_abort('s1_ad_jvp_n'), not SIGSEGV");

    memset(ebuf, 0, sizeof(ebuf));
    run_in_child_stderr(c100_vjp_oom_child, &rc, &sig, ebuf, sizeof(ebuf));
    AUD_CHECK("C100", sig == SIGABRT && strstr(ebuf, "s1_ad_vjp_n") != NULL,
              "s1_ad_vjp_n OOM must call s1_oom_abort('s1_ad_vjp_n'), not SIGSEGV");
}

int main(int argc, char **argv) {
    if (argc > 1 && strcmp(argv[1], "--report") == 0) g_report_only = 1;
    test_c92();
    test_c93();
    test_c94();
    test_c95();
    test_c96();
    test_c97();
    test_c98();
    test_c99();
    test_c100();

    int64_t live = s1_exact_live_objects();
    AUD_CHECK("FINAL", live == 0, "final s1_exact_live_objects() must be 0");
    printf("[SUMMARY] checks=%d failures=%d live=%lld\n", g_checks, g_failures, (long long)live);
    return g_failures == 0 ? 0 : 1;
}
