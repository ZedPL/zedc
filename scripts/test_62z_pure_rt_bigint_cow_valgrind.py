#!/usr/bin/env python3
"""Pure-RT BigInt CoW Double-Retain & Valgrind Memcheck Gate (`agy62z`).

Builds `libzed_rt_pure_full.a` + CRT-free `z20a_start.o` via `stage_z20d_zero_c_shim_cutover_gate`,
links static `-nostdlib` ELF64 executables with `ld.lld`, and verifies under BOTH native execution
and `/usr/bin/valgrind --tool=memcheck --track-origins=yes --error-exitcode=99` with
`ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1` (with `cwd=td` and `RLIMIT_CORE=0` so ZERO `vgcore.*`
files are ever created in the worktree):

1. Shared CoW `[int]` BigInt `push`, `set` (both non-BigInt and BigInt slots, plus unique `rc == 1`
   overwrite), and `pop` — including the exact `xs = [1, 2, shl(1, 70)]; snap = xs; ys = snap.push(99);
   zs = snap.set(0, 99)` regression (`rc=0`, `0` Valgrind errors, `0` Perceus leaks).
2. Shared CoW `struct` (`s1_box_set` / `s1_box_clone`) updates carrying BigInt, `Utf8String`, and
   `[int]` fields (`rc=0`, `0` Valgrind errors, `0` Perceus leaks).
3. 5-level nested `Map(Utf8String, [Map(int, [Bucket])])` where `Bucket` contains BigInt (`shl(1, 80)`),
   strings, and BigInt arrays with shared CoW mutations across all 5 levels (`rc=0`, `0` Valgrind
   errors, `0` Perceus leaks).
4. Armed leak-detector negative control proving `ZED_S1_VERIFY_LIVE_ZERO=1` catches an intentional
   unfreed slab allocation with `rc=86`.

Note: Deliberately does NOT exercise `.slice(...)` (`s1_arr_slice` is tracked separately in `agy62u`).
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

BIGINT_COW_ARR_SRC = """PortCaps = [];

main() -> int {
    b70 = shl(1, 70);
    b75 = shl(1, 75);
    b80 = shl(1, 80);

    // Exact agy62z regression: shared CoW push + set on [int] holding a BigInt
    xs = [1, 2, b70];
    snap = xs;
    ys = snap.push(99);
    zs = snap.set(0, 99) else #outOfBounds -> snap;
    ws = snap.set(2, b75) else #outOfBounds -> snap;

    // Shared CoW pop on [int] holding multiple BigInts
    ps = [7, b70, b80];
    ps_snap = ps;
    (rest, last) = ps_snap.pop() else #empty -> ([], 0);

    // Unique (rc == 1) overwrite of a BigInt element
    us0 = [b70, 5];
    us1 = us0.set(0, 42) else #outOfBounds -> us0;

    x2 = xs[2] else #outOfBounds -> 0;
    y2 = ys[2] else #outOfBounds -> 0;
    y3 = ys[3] else #outOfBounds -> 0;
    z0 = zs[0] else #outOfBounds -> 0;
    z2 = zs[2] else #outOfBounds -> 0;
    w2 = ws[2] else #outOfBounds -> 0;
    r1 = rest[1] else #outOfBounds -> 0;
    u0 = us1[0] else #outOfBounds -> 0;

    ok = xs.len == 3
        && ys.len == 4
        && zs.len == 3
        && ws.len == 3
        && ps.len == 3
        && rest.len == 2
        && x2 == b70
        && y2 == b70
        && y3 == 99
        && z0 == 99
        && z2 == b70
        && w2 == b75
        && r1 == b70
        && last == b80
        && u0 == 42;
    _w = writeStdout(if ok { "ZED_62Z_ARR_COW_OK\\n" } else { "ZED_62Z_ARR_COW_FAIL\\n" });
    if ok { 0 } else { 11 }
}
"""

BIGINT_COW_BOX_SRC = """PortCaps = [];

struct LedgerBox {
    tag: Utf8String,
    hi: int,
    lo: int,
    items: [int],
}

main() -> int {
    b70 = shl(1, 70);
    b80 = shl(1, 80);
    b90 = shl(1, 90);
    a0 = LedgerBox(tag: "seed", hi: b80, lo: b70, items: [1, b70]);
    snap = a0;
    a1 = snap with { tag = snap.tag ++ "-mut", lo = 123 };
    a2 = snap with { hi = b90, items = snap.items.push(b80) };

    i0 = a0.items[1] else #outOfBounds -> 0;
    i2 = a2.items[2] else #outOfBounds -> 0;
    ok = a0.tag == "seed"
        && a0.hi == b80
        && a0.lo == b70
        && a0.items.len == 2
        && i0 == b70
        && a1.tag == "seed-mut"
        && a1.hi == b80
        && a1.lo == 123
        && a2.hi == b90
        && a2.lo == b70
        && a2.items.len == 3
        && i2 == b80;
    _w = writeStdout(if ok { "ZED_62Z_BOX_COW_OK\\n" } else { "ZED_62Z_BOX_COW_FAIL\\n" });
    if ok { 0 } else { 12 }
}
"""

NESTED_5LEVEL_MAP_SRC = """PortCaps = [];

struct Bucket {
    label: Utf8String,
    big: int,
    nums: [int],
    tags: [Utf8String],
}

main() -> int {
    b70 = shl(1, 70);
    b80 = shl(1, 80);
    b85 = shl(1, 85);

    // Level 5: Bucket struct with BigInt (shl(1, 80)), strings, and arrays
    bk0 = Bucket(label: "alpha", big: b80, nums: [1, b70, 3], tags: ["t0", "t1"]);
    bk_snap = bk0;
    bk1 = bk_snap with {
        label = bk_snap.label ++ "-cow",
        nums = bk_snap.nums.push(b85),
        tags = bk_snap.tags.push("t2"),
    };
    bk2 = bk_snap with {
        label = "beta",
        big = b80 + 7,
        nums = bk_snap.nums.set(0, b85) else #outOfBounds -> bk_snap.nums,
    };

    // Level 4: [Bucket] with shared CoW push & set
    bs0: [Bucket] = [bk0];
    bs_snap = bs0;
    bs1 = bs_snap.push(bk1);
    bs2 = bs1.set(0, bk2) else #outOfBounds -> bs1;

    // Level 3: Map(int, [Bucket]) with shared CoW set & key overwrite
    im0: Map(int, [Bucket]) = Map();
    im1 = im0.set(1, bs0).set(2, bs1);
    im_snap = im1;
    im2 = im_snap.set(2, bs2).set(3, [bk2]);

    // Level 2: [Map(int, [Bucket])] with shared CoW push & set
    am0: [Map(int, [Bucket])] = [im1];
    am_snap = am0;
    am1 = am_snap.push(im2);
    am2 = am1.set(0, im2) else #outOfBounds -> am1;

    // Level 1: Map(Utf8String, [Map(int, [Bucket])]) with shared CoW set
    top0: Map(Utf8String, [Map(int, [Bucket])]) = Map();
    top1 = top0.set("primary", am1);
    top_snap = top1;
    top2 = top_snap.set("secondary", am2).set("mirror", [im1, im2]);

    // Deep readback across BOTH snapshots (top1 & top2)
    p_arr = top2.get("primary") else #notFound -> [];
    p_m0 = p_arr[0] else #outOfBounds -> Map();
    p_m1 = p_arr[1] else #outOfBounds -> Map();
    p_bs = p_m0.get(2) else #notFound -> [];
    p_bk1 = p_bs[1] else #outOfBounds -> Bucket(label: "", big: 0, nums: [], tags: []);
    p_n1 = p_bk1.nums[1] else #outOfBounds -> 0;
    p_n3 = p_bk1.nums[3] else #outOfBounds -> 0;
    p_t2 = p_bk1.tags[2] else #outOfBounds -> "";

    s_bs = p_m1.get(2) else #notFound -> [];
    s_bk0 = s_bs[0] else #outOfBounds -> Bucket(label: "", big: 0, nums: [], tags: []);
    s_n0 = s_bk0.nums[0] else #outOfBounds -> 0;

    m_arr = top1.get("primary") else #notFound -> [];
    ok = top1.len == 1
        && top2.len == 3
        && m_arr.len == 2
        && p_bk1.label == "alpha-cow"
        && p_bk1.big == b80
        && p_bk1.nums.len == 4
        && p_n1 == b70
        && p_n3 == b85
        && p_t2 == "t2"
        && s_bk0.label == "beta"
        && s_bk0.big == b80 + 7
        && s_n0 == b85;
    _w = writeStdout(if ok { "ZED_62Z_5LEVEL_MAP_OK\\n" } else { "ZED_62Z_5LEVEL_MAP_FAIL\\n" });
    if ok { 0 } else { 13 }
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
    """Prevents kernel or Valgrind from ever emitting core/vgcore dump files."""
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))


def compile_and_link_pure_rt(
    compiler: Path,
    start_o: Path,
    archive_a: Path,
    work_dir: Path,
    name: str,
    src: str,
) -> Path:
    zpath = work_dir / f"{name}.zed"
    opath = work_dir / f"{name}.o"
    exe = work_dir / name
    zpath.write_text(src, encoding="utf-8")
    z20d.run_cmd([str(compiler), "check", str(zpath)], cwd=REPO_ROOT)
    z20d.run_cmd([str(compiler), "emit-obj", str(zpath), str(opath)], cwd=REPO_ROOT)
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
            f"[{label}/{name}] Valgrind reported non-zero heap blocks:\n{vg.stderr}"
        )
    print(
        f"  PASS [{label}] {name}: native rc=0, valgrind rc=0, 0 errors, 0 leaks",
        flush=True,
    )


def run_suite_for_compiler(label: str, compiler: Path, root_td: Path, jobs: int) -> None:
    if not compiler.is_file() or not os.access(compiler, os.X_OK):
        raise AssertionError(f"Compiler not executable: {compiler}")

    cdir = root_td / label
    cdir.mkdir(parents=True, exist_ok=True)
    archive_a, start_o, _defs, info = z20d.build_full_unified_archive(
        REPO_ROOT, compiler, cdir, jobs=jobs, json_mode=True
    )
    if info["duplicate_globals"] != 0 or info["unresolved_internal_undefs"] != 0:
        raise AssertionError(f"[{label}] impure archive metadata: {info}")
    print(
        f"[{label}] Built {archive_a.name} ({info['member_count']} members, "
        f"0 duplicates, 0 internal undefs)",
        flush=True,
    )

    cases = (
        ("bigint_cow_arr_push_set_pop", BIGINT_COW_ARR_SRC, "ZED_62Z_ARR_COW_OK\n"),
        ("bigint_cow_box_struct", BIGINT_COW_BOX_SRC, "ZED_62Z_BOX_COW_OK\n"),
        ("nested_5level_map_bigint", NESTED_5LEVEL_MAP_SRC, "ZED_62Z_5LEVEL_MAP_OK\n"),
    )
    for name, src, exp_out in cases:
        if ".slice(" in src:
            raise AssertionError(f"Forbidden .slice() call found in test case {name}")
        exe = compile_and_link_pure_rt(compiler, start_o, archive_a, cdir, name, src)
        run_verified_case(label, name, exe, cdir, exp_out)

    # Negative control: verify ZED_S1_VERIFY_LIVE_ZERO=1 catches an intentional leak with rc=86
    leak_exe = compile_and_link_pure_rt(
        compiler, start_o, archive_a, cdir, "neg_leak_trap", LEAK_TRAP_SRC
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
    print(f"  PASS [{label}] neg_leak_trap: verified rc=86 under ZED_S1_VERIFY_LIVE_ZERO=1", flush=True)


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

    td = Path(tempfile.mkdtemp(prefix="zed_62z_bigint_cow_vg_"))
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

    print("PASS: agy62z pure-RT BigInt CoW + 5-level Map Valgrind memcheck gate clean (0 errors, 0 leaks)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
