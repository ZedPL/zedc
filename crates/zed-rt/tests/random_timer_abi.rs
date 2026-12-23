//! C-ABI verification for `zed_rt_random_os_bytes`, `zed_rt_random_entropy_health`,
//! `zed_rt_timer_now_ns`, `zed_rt_timer_elapsed_ns`, and `zed_rt_port_clock_monotonic_ns`.

use std::ptr;

use zed_rt::abi::{
    zed_rt_bytes_len, zed_rt_ctx_free, zed_rt_ctx_new, zed_rt_dec_rc, zed_rt_live_objects,
    zed_rt_port_clock_monotonic_ns, zed_rt_random_entropy_health, zed_rt_random_os_bytes,
    zed_rt_timer_elapsed_ns, zed_rt_timer_now_ns,
};
use zed_rt::{PortCaps, RtContext, StdPortHost, Word, builtin_atom};

#[test]
#[expect(
    unsafe_code,
    reason = "exercising raw-pointer C-ABI random and timer entrypoints"
)]
fn c_abi_random_os_bytes_and_fast_monotonic_timer_enforce_safety_and_zero_leaks() {
    // SAFETY: Null context and live contexts follow the documented C-ABI preconditions.
    unsafe {
        let tm = Word::atom(builtin_atom::TYPE_MISMATCH);
        assert_eq!(zed_rt_random_os_bytes(ptr::null_mut(), Word::int(16)), tm);
        assert_eq!(zed_rt_random_entropy_health(), 0);

        let ctx = zed_rt_ctx_new(64);
        assert!(!ctx.is_null());
        assert_eq!(zed_rt_random_os_bytes(ctx, Word::unit()), tm);
        assert_eq!(
            zed_rt_random_os_bytes(ctx, Word::int(-1)),
            Word::atom(builtin_atom::INVALID_LIMIT)
        );

        let empty = zed_rt_random_os_bytes(ctx, Word::int(0));
        assert_eq!(zed_rt_bytes_len(ctx, empty), 0);
        let draw_a = zed_rt_random_os_bytes(ctx, Word::int(32));
        let draw_b = zed_rt_random_os_bytes(ctx, Word::int(32));
        assert_eq!(zed_rt_bytes_len(ctx, draw_a), 32);
        assert_eq!(zed_rt_bytes_len(ctx, draw_b), 32);
        assert_ne!(draw_a, draw_b);

        for w in [empty, draw_a, draw_b] {
            zed_rt_dec_rc(ctx, w);
        }
        assert_eq!(zed_rt_live_objects(ctx), 0);
        zed_rt_ctx_free(ctx);

        // OOM budget fails closed with #allocFailed and zero leaks.
        let mut oom_ctx = RtContext::with_limits(8, 16);
        let optr: *mut RtContext = &mut oom_ctx;
        assert_eq!(
            zed_rt_random_os_bytes(optr, Word::int(128)),
            Word::atom(builtin_atom::ALLOC_FAILED)
        );
        assert_eq!(zed_rt_live_objects(optr), 0);

        // StdPortHost monotonic fast path via C-ABI + direct unboxed timer C-ABI.
        let mut clk_ctx = RtContext::new(32);
        clk_ctx.set_ports(Box::new(StdPortHost::new(
            PortCaps::deny_all().with_clock(true),
        )));
        let cptr: *mut RtContext = &mut clk_ctx;
        let p0 = zed_rt_port_clock_monotonic_ns(cptr);
        let p1 = zed_rt_port_clock_monotonic_ns(cptr);
        assert!(p0.as_int().is_some() && p1.as_int().is_some());
        assert!(p1.as_int().unwrap_or(0) >= p0.as_int().unwrap_or(1));
        assert_eq!(zed_rt_live_objects(cptr), 0);

        let t0 = zed_rt_timer_now_ns();
        let t1 = zed_rt_timer_now_ns();
        assert!(t0 >= 0 && t1 >= t0);
        assert!(zed_rt_timer_elapsed_ns(t0) >= 0);
    }
}
