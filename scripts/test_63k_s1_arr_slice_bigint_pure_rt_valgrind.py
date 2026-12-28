#!/usr/bin/env python3
"""Pure-RT `s1_arr_slice` BigInt SIGSEGV & Valgrind Memcheck Gate (`agy63k`).

Reproduces and verifies the pure-RT `s1_arr_slice` (and sibling `um_dup_elem` array ops in
`zed/prelude/rt_unified_pure/rt_unified_math_str_abi.zed`) BigInt element refcount bug:
previously `s1_arr_slice` loaded elements with `__rt_load_u64` (unretained) and passed `w`
to `um_dup_elem(w, erc)` -> `um_bi_ptr(w)`, causing Perceus on the `g_s1_bigint_active != 0`
path to emit `s1_int_drop(w)` BEFORE `um_rc_dup(p)` — immediately unmapping sole-owner BigInt
pages (`SIGSEGV` at `p - 16`) or leaving net `+0` RC (use-after-free on drop).

Builds `libzed_rt_pure_full.a` + CRT-free `z20a_start.o` via `stage_z20d_zero_c_shim_cutover_gate`
(with `ZED_S1_VERIFY_LIVE_ZERO` unset during `emit-obj`), links static `-nostdlib` ELF64
executables via `ld.lld`, and runs every case under BOTH:
- Native strict mode (`ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`), and
- `/usr/bin/valgrind --tool=memcheck --leak-check=full --show-leak-kinds=all --track-origins=yes --error-exitcode=99`
with `cwd=td` and `RLIMIT_CORE=0` (asserting 0 Valgrind errors, 0 leaks, and 0 `vgcore.*` files).

Coverage:
1. Slicing `[int]` with small ints (sub-slices, full slice, CoW mutation & drop of orig + slice).
2. Slicing `[int]` containing BigInts (`1 << 100`, `-(1 << 100)`, `1 << 130`), both sole-owner
   (`rc == 1`) and shared (`rc >= 2`), chained slices, drop-orig-before-slice & drop-slice-before-orig,
   CoW mutations (`push`, `set`, `pop`) on both orig & slice, plus `reverse()` and `++` (`concat`).
3. Slicing nested `[[int]]` containing BigInts (`erc == 1` outer + `erc == 0` inner), mutating and
   dropping both original and sliced nested arrays.
4. Empty and out-of-bounds slices (`[]`, `lo == hi`, `lo > hi`, negative `lo`, oversized `hi`,
   and BigInt `lo`/`hi` bounds `-(1 << 100)` / `1 << 100`) on small-int, BigInt, and nested arrays.
5. Armed negative control proving `ZED_S1_VERIFY_LIVE_ZERO=1` catches an intentional leak (`rc=86`).
"""

from __future__ import annotations

import argparse
import os
import resource
import shutil
import stat
import subprocess
import sys
import tempfile
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import stage_z20d_zero_c_shim_cutover_gate as z20d  # noqa: E402

VALGRIND_BIN = Path("/usr/bin/valgrind")

SLICE_SMALL_INTS_SRC = """PortCaps = [];

local mk_small() -> [int] = [10, 20, 30, 40, 50, 60];

local do_slice(xs: [int], lo: int, hi: int) -> [int] = xs.slice(lo, hi);

main() -> int {
    orig = mk_small();
    mid = do_slice(orig, 1, 4);
    full = do_slice(orig, 0, 6);
    single = do_slice(mid, 1, 2);

    // Mutate BOTH original and slice independently, then read back all views
    orig_m = orig.set(1, 999) else #outOfBounds -> orig;
    orig_p = orig_m.push(70);
    mid_m = mid.set(0, -111) else #outOfBounds -> mid;
    mid_p = mid_m.push(888);

    o1 = orig_p[1] else #outOfBounds -> 0;
    o6 = orig_p[6] else #outOfBounds -> 0;
    m0 = mid_p[0] else #outOfBounds -> 0;
    m1 = mid_p[1] else #outOfBounds -> 0;
    m3 = mid_p[3] else #outOfBounds -> 0;
    f1 = full[1] else #outOfBounds -> 0;
    f5 = full[5] else #outOfBounds -> 0;
    s0 = single[0] else #outOfBounds -> 0;

    ok = orig_p.len == 7
        && mid_p.len == 4
        && full.len == 6
        && single.len == 1
        && o1 == 999
        && o6 == 70
        && m0 == -111
        && m1 == 30
        && m3 == 888
        && f1 == 20
        && f5 == 60
        && s0 == 30;
    _w = writeStdout(if ok { "ZED_63K_SLICE_SMALL_OK\\n" } else { "ZED_63K_SLICE_SMALL_FAIL\\n" });
    if ok { 0 } else { 11 }
}
"""

SLICE_BIGINT_ELEMS_SRC = """PortCaps = [];

local mk_sole_owner_bigints() -> [int] = [
    7,
    shl(1, 100),
    0 - shl(1, 100),
    shl(1, 130) + 19,
    0 - (shl(1, 130) + 23),
    42,
];

local do_slice(xs: [int], lo: int, hi: int) -> [int] = xs.slice(lo, hi);

local slice_and_drop_orig(lo: int, hi: int) -> [int] {
    tmp = mk_sole_owner_bigints();
    do_slice(tmp, lo, hi)
}

local verify_drop_slice_keep_orig() -> bool {
    orig = mk_sole_owner_bigints();
    sl_ok = {
        sl = do_slice(orig, 1, 5);
        a = sl[0] else #outOfBounds -> 0;
        b = sl[1] else #outOfBounds -> 0;
        sl.len == 4 && a == shl(1, 100) && b == 0 - shl(1, 100)
    };
    // orig must still be completely valid after sl was dropped
    v1 = orig[1] else #outOfBounds -> 0;
    v2 = orig[2] else #outOfBounds -> 0;
    v3 = orig[3] else #outOfBounds -> 0;
    sl_ok && orig.len == 6 && v1 == shl(1, 100) && v2 == 0 - shl(1, 100) && v3 == shl(1, 130) + 19
}

main() -> int {
    pos100 = shl(1, 100);
    neg100 = 0 - pos100;
    pos130 = shl(1, 130) + 19;
    neg130 = 0 - (shl(1, 130) + 23);

    // 1. Sole-owner BigInts (rc == 1 in array at slice time -> previously instant SIGSEGV!)
    xs = mk_sole_owner_bigints();
    sl1 = do_slice(xs, 1, 5);
    sl2 = do_slice(sl1, 1, 3);

    // 2. Drop original before using slice
    detached = slice_and_drop_orig(1, 4);

    // 3. Drop slice before using original
    keep_orig_ok = verify_drop_slice_keep_orig();

    // 4. Shared BigInts (rc >= 2) + mutating BOTH original and slice (set/push/pop)
    sh = [pos100, neg100, 99, pos130];
    sh_sl = do_slice(sh, 0, 3);
    sh_mut = (sh.set(0, 555) else #outOfBounds -> sh).push(neg130);
    sl_mut = (sh_sl.set(1, pos130) else #outOfBounds -> sh_sl).push(pos100);
    (sl_pop_rest, sl_pop_val) = sl_mut.pop() else #empty -> ([], 0);

    // 5. Sibling um_dup_elem array ops on sole-owner BigInt arrays: reverse() and ++ (concat)
    rv = mk_sole_owner_bigints().reverse();
    cat = do_slice(mk_sole_owner_bigints(), 1, 3) ++ do_slice(mk_sole_owner_bigints(), 3, 5);

    x1 = xs[1] else #outOfBounds -> 0;
    s1_0 = sl1[0] else #outOfBounds -> 0;
    s1_1 = sl1[1] else #outOfBounds -> 0;
    s1_3 = sl1[3] else #outOfBounds -> 0;
    s2_0 = sl2[0] else #outOfBounds -> 0;
    s2_1 = sl2[1] else #outOfBounds -> 0;
    d0 = detached[0] else #outOfBounds -> 0;
    d1 = detached[1] else #outOfBounds -> 0;
    d2 = detached[2] else #outOfBounds -> 0;
    shm0 = sh_mut[0] else #outOfBounds -> 0;
    shm1 = sh_mut[1] else #outOfBounds -> 0;
    shm4 = sh_mut[4] else #outOfBounds -> 0;
    slr0 = sl_pop_rest[0] else #outOfBounds -> 0;
    slr1 = sl_pop_rest[1] else #outOfBounds -> 0;
    rv1 = rv[1] else #outOfBounds -> 0;
    rv4 = rv[4] else #outOfBounds -> 0;
    c0 = cat[0] else #outOfBounds -> 0;
    c3 = cat[3] else #outOfBounds -> 0;

    ok = keep_orig_ok
        && xs.len == 6
        && sl1.len == 4
        && sl2.len == 2
        && detached.len == 3
        && x1 == pos100
        && s1_0 == pos100
        && s1_1 == neg100
        && s1_3 == neg130
        && s2_0 == neg100
        && s2_1 == pos130
        && d0 == pos100
        && d1 == neg100
        && d2 == pos130
        && shm0 == 555
        && shm1 == neg100
        && shm4 == neg130
        && sl_pop_val == pos100
        && slr0 == pos100
        && slr1 == pos130
        && rv.len == 6
        && rv1 == neg130
        && rv4 == pos100
        && cat.len == 4
        && c0 == pos100
        && c3 == neg130;
    _w = writeStdout(if ok { "ZED_63K_SLICE_BIGINT_OK\\n" } else { "ZED_63K_SLICE_BIGINT_FAIL\\n" });
    if ok { 0 } else { 12 }
}
"""

SLICE_NESTED_2D_BIGINT_SRC = """PortCaps = [];

local mk_nested() -> [[int]] = [
    [1, shl(1, 100), 0 - shl(1, 100)],
    [shl(1, 110), 2, 0 - shl(1, 110), shl(1, 120)],
    [0 - shl(1, 100), shl(1, 100)],
    [9, 8, 7],
];

local do_slice2d(xss: [[int]], lo: int, hi: int) -> [[int]] = xss.slice(lo, hi);

local do_slice1d(xs: [int], lo: int, hi: int) -> [int] = xs.slice(lo, hi);

local detach_outer_slice() -> [[int]] {
    mat = mk_nested();
    do_slice2d(mat, 0, 3)
}

main() -> int {
    pos100 = shl(1, 100);
    neg100 = 0 - pos100;
    pos110 = shl(1, 110);
    neg110 = 0 - pos110;
    pos120 = shl(1, 120);

    // Outer [[int]] slice (erc == 1) + inner [int] slice (erc == 0)
    mat = mk_nested();
    sub = do_slice2d(mat, 0, 3);
    det = detach_outer_slice();

    row1 = sub[1] else #outOfBounds -> [];
    row1_sl = do_slice1d(row1, 1, 4);

    // Mutate BOTH original outer/inner AND sliced outer/inner
    row0_orig = mat[0] else #outOfBounds -> [];
    row0_mut = (row0_orig.set(1, 777) else #outOfBounds -> row0_orig).push(pos120);
    mat_mut = (mat.set(0, row0_mut) else #outOfBounds -> mat).push([neg110, pos100]);

    row0_sub = sub[0] else #outOfBounds -> [];
    row0_sub_sl = do_slice1d(row0_sub, 1, 3);
    sub_mut = (sub.set(2, row0_sub_sl) else #outOfBounds -> sub).push(row1_sl);

    // Readback across mat_mut, sub_mut, det, row1_sl
    m0 = mat_mut[0] else #outOfBounds -> [];
    m0_1 = m0[1] else #outOfBounds -> 0;
    m0_2 = m0[2] else #outOfBounds -> 0;
    m0_3 = m0[3] else #outOfBounds -> 0;
    m4 = mat_mut[4] else #outOfBounds -> [];
    m4_0 = m4[0] else #outOfBounds -> 0;

    s0 = sub_mut[0] else #outOfBounds -> [];
    s0_1 = s0[1] else #outOfBounds -> 0;
    s2 = sub_mut[2] else #outOfBounds -> [];
    s2_0 = s2[0] else #outOfBounds -> 0;
    s2_1 = s2[1] else #outOfBounds -> 0;
    s3 = sub_mut[3] else #outOfBounds -> [];
    s3_1 = s3[1] else #outOfBounds -> 0;
    s3_2 = s3[2] else #outOfBounds -> 0;

    d1 = det[1] else #outOfBounds -> [];
    d1_0 = d1[0] else #outOfBounds -> 0;
    d1_3 = d1[3] else #outOfBounds -> 0;

    ok = mat_mut.len == 5
        && sub_mut.len == 4
        && det.len == 3
        && m0_1 == 777
        && m0_2 == neg100
        && m0_3 == pos120
        && m4_0 == neg110
        && s0_1 == pos100
        && s2_0 == pos100
        && s2_1 == neg100
        && s3.len == 3
        && s3_1 == neg110
        && s3_2 == pos120
        && d1_0 == pos110
        && d1_3 == pos120;
    _w = writeStdout(if ok { "ZED_63K_SLICE_NESTED_OK\\n" } else { "ZED_63K_SLICE_NESTED_FAIL\\n" });
    if ok { 0 } else { 13 }
}
"""

SLICE_EMPTY_OOB_SRC = """PortCaps = [];

local mk_big() -> [int] = [shl(1, 100), 0 - shl(1, 100), 5];

local mk_nested() -> [[int]] = [[shl(1, 100)], [0 - shl(1, 100)]];

local do_slice(xs: [int], lo: int, hi: int) -> [int] = xs.slice(lo, hi);

local do_slice2d(xss: [[int]], lo: int, hi: int) -> [[int]] = xss.slice(lo, hi);

main() -> int {
    pos100 = shl(1, 100);
    neg100 = 0 - pos100;
    empty: [int] = [];
    small = [1, 2, 3];
    big = mk_big();
    nested = mk_nested();

    // Empty source slices
    e0 = do_slice(empty, 0, 0);
    e1 = do_slice(empty, -5, 5);
    e2 = do_slice(empty, 3, 1);

    // Small int OOB & empty slices
    s_eq = do_slice(small, 2, 2);
    s_inv = do_slice(small, 3, 1);
    s_neg = do_slice(small, -10, 2);
    s_hi = do_slice(small, 1, 999);
    s_both = do_slice(small, -100, 100);
    s_past = do_slice(small, 50, 100);
    s_pre = do_slice(small, -50, -10);

    // BigInt array empty, OOB, and BigInt-bound slices
    b_eq = do_slice(big, 1, 1);
    b_inv = do_slice(big, 3, 0);
    b_neg = do_slice(big, -10, 2);
    b_hi = do_slice(big, 1, 999);
    b_past = do_slice(big, 10, 20);
    b_pre = do_slice(big, -20, -5);
    b_bi_full = do_slice(big, 0 - shl(1, 100), shl(1, 100));
    b_bi_empty1 = do_slice(big, shl(1, 100), shl(1, 100));
    b_bi_empty2 = do_slice(big, shl(1, 100), 0 - shl(1, 100));
    b_bi_empty3 = do_slice(big, 1, 0 - shl(1, 100));

    // Nested [[int]] empty & OOB slices
    n_eq = do_slice2d(nested, 1, 1);
    n_inv = do_slice2d(nested, 2, 0);
    n_oob = do_slice2d(nested, -5, 99);
    n_past = do_slice2d(nested, 5, 10);

    bn0 = b_neg[0] else #outOfBounds -> 0;
    bn1 = b_neg[1] else #outOfBounds -> 0;
    bh0 = b_hi[0] else #outOfBounds -> 0;
    bh1 = b_hi[1] else #outOfBounds -> 0;
    bf0 = b_bi_full[0] else #outOfBounds -> 0;
    bf1 = b_bi_full[1] else #outOfBounds -> 0;
    no0 = n_oob[0] else #outOfBounds -> [];
    no0_0 = no0[0] else #outOfBounds -> 0;
    no1 = n_oob[1] else #outOfBounds -> [];
    no1_0 = no1[0] else #outOfBounds -> 0;
    orig0 = big[0] else #outOfBounds -> 0;
    orig1 = big[1] else #outOfBounds -> 0;

    ok = e0.len == 0
        && e1.len == 0
        && e2.len == 0
        && s_eq.len == 0
        && s_inv.len == 0
        && s_neg.len == 2
        && s_hi.len == 2
        && s_both.len == 3
        && s_past.len == 0
        && s_pre.len == 0
        && b_eq.len == 0
        && b_inv.len == 0
        && b_neg.len == 2
        && bn0 == pos100
        && bn1 == neg100
        && b_hi.len == 2
        && bh0 == neg100
        && bh1 == 5
        && b_past.len == 0
        && b_pre.len == 0
        && b_bi_full.len == 3
        && bf0 == pos100
        && bf1 == neg100
        && b_bi_empty1.len == 0
        && b_bi_empty2.len == 0
        && b_bi_empty3.len == 0
        && n_eq.len == 0
        && n_inv.len == 0
        && n_oob.len == 2
        && no0_0 == pos100
        && no1_0 == neg100
        && n_past.len == 0
        && orig0 == pos100
        && orig1 == neg100;
    _w = writeStdout(if ok { "ZED_63K_SLICE_OOB_OK\\n" } else { "ZED_63K_SLICE_OOB_FAIL\\n" });
    if ok { 0 } else { 14 }
}
"""

LEAK_TRAP_SRC = """PortCaps = [];

@foreign("c", "slab_alloc_raw")
local raw_slab_alloc: (nbytes: int, meta: int) -> int;

main() -> int {
    p = raw_slab_alloc(48, 0);
    if p != 0 { 0 } else { 2 }
}
"""


def disable_core_dumps() -> None:
    """Prevents kernel or Valgrind from ever creating core or vgcore dump files."""
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))


def build_env_unset_live_zero() -> dict[str, str]:
    """Returns a host build env with `ZED_S1_VERIFY_LIVE_ZERO` explicitly unset."""
    env = os.environ.copy()
    env.pop("ZED_S1_VERIFY_LIVE_ZERO", None)
    return env


def compile_and_link_pure_rt(
    compiler: Path,
    start_o: Path,
    archive_a: Path,
    work_dir: Path,
    name: str,
    src: str,
    *,
    require_slice_sym: bool = True,
) -> Path:
    zpath = work_dir / f"{name}.zed"
    opath = work_dir / f"{name}.o"
    exe = work_dir / name
    zpath.write_text(src, encoding="utf-8")
    compile_env = build_env_unset_live_zero()
    z20d.run_cmd([str(compiler), "check", str(zpath)], cwd=REPO_ROOT, env=compile_env)
    z20d.run_cmd(
        [str(compiler), "emit-obj", str(zpath), str(opath)],
        cwd=REPO_ROOT,
        env=compile_env,
    )
    if require_slice_sym:
        undefs = z20d.nm_undefs(opath)
        if "s1_arr_slice" not in undefs:
            raise AssertionError(
                f"[{name}] expected live `s1_arr_slice` undefined symbol in {opath.name}, "
                f"got arr undefs={sorted(u for u in undefs if 'arr' in u)}"
            )
    z20d.run_cmd(
        [
            "ld.lld",
            "-static",
            "-nostdlib",
            str(start_o),
            str(opath),
            str(archive_a),
            "-o",
            str(exe),
        ],
        cwd=REPO_ROOT,
        env=compile_env,
    )
    exe.chmod(exe.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
    return exe


def run_verified_case(
    label: str,
    name: str,
    exe: Path,
    work_dir: Path,
    expected_stdout: str,
) -> None:
    run_env = {"ZED_S1_VERIFY_LIVE_ZERO": "1", "ZED_RT_STRICT": "1"}

    nat = subprocess.run(
        [str(exe)],
        cwd=str(work_dir),
        env=run_env,
        preexec_fn=disable_core_dumps,
        capture_output=True,
        text=True,
        timeout=60,
    )
    if nat.returncode != 0 or nat.stdout != expected_stdout or nat.stderr != "":
        raise AssertionError(
            f"[{label}/{name}] native strict run failed: rc={nat.returncode}\n"
            f"stdout={nat.stdout!r}\nstderr={nat.stderr!r}"
        )

    vg = subprocess.run(
        [
            str(VALGRIND_BIN),
            "--tool=memcheck",
            "--leak-check=full",
            "--show-leak-kinds=all",
            "--track-origins=yes",
            "--error-exitcode=99",
            str(exe),
        ],
        cwd=str(work_dir),
        env=run_env,
        preexec_fn=disable_core_dumps,
        capture_output=True,
        text=True,
        timeout=180,
    )
    if vg.returncode != 0 or vg.stdout != expected_stdout:
        raise AssertionError(
            f"[{label}/{name}] Valgrind run failed: rc={vg.returncode}\n"
            f"stdout={vg.stdout!r}\nstderr={vg.stderr}"
        )
    if "ERROR SUMMARY: 0 errors from 0 contexts" not in vg.stderr:
        raise AssertionError(
            f"[{label}/{name}] Valgrind did not report 0 errors:\n{vg.stderr}"
        )
    if "All heap blocks were freed -- no leaks are possible" not in vg.stderr and (
        "definitely lost: 0 bytes in 0 blocks" not in vg.stderr
    ):
        raise AssertionError(
            f"[{label}/{name}] Valgrind reported non-zero leaked heap blocks:\n{vg.stderr}"
        )
    print(
        f"  PASS [{label}] {name}: native rc=0, valgrind rc=0, 0 errors, 0 leaks",
        flush=True,
    )


def run_suite_for_compiler(label: str, compiler: Path, root_td: Path, jobs: int) -> None:
    if not compiler.is_file() or not os.access(compiler, os.X_OK):
        raise AssertionError(f"Compiler not executable: {compiler}")

    # Ensure emit-obj during archive build never sees ZED_S1_VERIFY_LIVE_ZERO
    prev_live_zero = os.environ.pop("ZED_S1_VERIFY_LIVE_ZERO", None)
    try:
        cdir = root_td / label
        cdir.mkdir(parents=True, exist_ok=True)
        archive_a, start_o, _defs, info = z20d.build_full_unified_archive(
            REPO_ROOT, compiler, cdir, jobs=jobs, json_mode=True
        )
    finally:
        if prev_live_zero is not None:
            os.environ["ZED_S1_VERIFY_LIVE_ZERO"] = prev_live_zero

    if info["duplicate_globals"] != 0 or info["unresolved_internal_undefs"] != 0:
        raise AssertionError(f"[{label}] impure archive metadata: {info}")
    print(
        f"[{label}] Built {archive_a.name} ({info['member_count']} members, "
        f"0 duplicates, 0 internal undefs)",
        flush=True,
    )

    cases = (
        ("slice_small_ints", SLICE_SMALL_INTS_SRC, "ZED_63K_SLICE_SMALL_OK\n"),
        ("slice_bigint_elements", SLICE_BIGINT_ELEMS_SRC, "ZED_63K_SLICE_BIGINT_OK\n"),
        ("slice_nested_2d_bigint", SLICE_NESTED_2D_BIGINT_SRC, "ZED_63K_SLICE_NESTED_OK\n"),
        ("slice_empty_and_oob", SLICE_EMPTY_OOB_SRC, "ZED_63K_SLICE_OOB_OK\n"),
    )
    for name, src, exp_out in cases:
        exe = compile_and_link_pure_rt(
            compiler, start_o, archive_a, cdir, name, src, require_slice_sym=True
        )
        run_verified_case(label, name, exe, cdir, exp_out)

    # Negative control: verify ZED_S1_VERIFY_LIVE_ZERO=1 catches an intentional leak with rc=86
    leak_exe = compile_and_link_pure_rt(
        compiler,
        start_o,
        archive_a,
        cdir,
        "neg_leak_trap",
        LEAK_TRAP_SRC,
        require_slice_sym=False,
    )
    leak_proc = subprocess.run(
        [str(leak_exe)],
        cwd=str(cdir),
        env={"ZED_S1_VERIFY_LIVE_ZERO": "1", "ZED_RT_STRICT": "1"},
        preexec_fn=disable_core_dumps,
        capture_output=True,
        text=True,
        timeout=60,
    )
    if leak_proc.returncode != 86:
        raise AssertionError(
            f"[{label}] leak negative control expected rc=86, got rc={leak_proc.returncode}"
        )
    print(
        f"  PASS [{label}] neg_leak_trap: verified rc=86 under ZED_S1_VERIFY_LIVE_ZERO=1",
        flush=True,
    )


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument(
        "--compiler",
        type=Path,
        default=Path("/tmp/s1_v25"),
        help="Zed compiler path (default: /tmp/s1_v25)",
    )
    ap.add_argument("--jobs", type=int, default=8, help="Parallel emit-obj workers")
    args = ap.parse_args(argv)

    if not VALGRIND_BIN.is_file() or not os.access(VALGRIND_BIN, os.X_OK):
        raise RuntimeError(f"Valgrind binary not found: {VALGRIND_BIN}")

    td = Path(tempfile.mkdtemp(prefix="zed_63k_arr_slice_bi_vg_"))
    try:
        run_suite_for_compiler(args.compiler.name, args.compiler, td, jobs=args.jobs)

        vgcores_wt = list(REPO_ROOT.glob("vgcore.*"))
        vgcores_td = list(td.rglob("vgcore.*"))
        if vgcores_wt or vgcores_td:
            raise AssertionError(
                f"Unexpected vgcore files detected: worktree={vgcores_wt}, tmp={vgcores_td}"
            )
    finally:
        shutil.rmtree(td, ignore_errors=True)

    print(
        "PASS: agy63k pure-RT s1_arr_slice BigInt Valgrind memcheck gate clean "
        "(0 errors, 0 leaks)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
