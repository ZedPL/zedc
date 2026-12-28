#!/usr/bin/env python3
"""End-to-end 5-way control + positive gate for opt-in `--valgrind-slab` (`agy66k`).

Proves:
- Control 0: Default build (`libzed_rt_pure_full.a` + linked static binary) has ZERO Valgrind symbols,
  ZERO magic-NOP bytes, ZERO `z20a_vg_client_req.o`, and ZERO hook calls/branches in `z13_slab_rc.o`.
- Control 1: Valgrind exit 99 (`definitely lost`) on small-slab leak with `ZED_S1_VERIFY_LIVE_ZERO` unset.
- Control 2: Valgrind exit 99 (`Invalid read`) on small-slab UAF with `ZED_S1_VERIFY_LIVE_ZERO` unset.
- Control 3: Valgrind exit 99 (`Invalid write`) on trailing + leading 16B redzone OOB (`ZED_S1_VERIFY_LIVE_ZERO` unset).
- Control 4: Valgrind exit 99 (`uninitialised value(s)`) on recycled-slot `slab_alloc_raw_uninit` read
  (`ZED_S1_VERIFY_LIVE_ZERO` unset).
- Positive: `test_63p_z20d_100pct_and_export_c_emit_obj.py --valgrind` 6/6 PASS AND every positive case
  reports `total heap usage: N allocs, N frees` with `N > 0`, 0 errors, 0 leaks (plus Case 4 leak caught
  with exit 99 when `ZED_S1_VERIFY_LIVE_ZERO` is unset).
"""
from __future__ import annotations

import argparse
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
SCRIPTS_DIR = REPO / "scripts"
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import stage_z20d_zero_c_shim_cutover_gate as z20d  # noqa: E402
import test_63p_z20d_100pct_and_export_c_emit_obj as t63p  # noqa: E402

VG_MAGIC_NOP_SEQ = bytes(
    [
        0x48, 0xC1, 0xC7, 0x03,  # rol $3, %rdi
        0x48, 0xC1, 0xC7, 0x0D,  # rol $13, %rdi
        0x48, 0xC1, 0xC7, 0x3D,  # rol $61, %rdi
        0x48, 0xC1, 0xC7, 0x33,  # rol $51, %rdi
        0x48, 0x87, 0xDB,        # xchg %rbx, %rbx
    ]
)

HEAP_USAGE_RE = re.compile(
    r"total heap usage:\s*([\d,]+)\s+allocs,\s*([\d,]+)\s+frees,\s*([\d,]+)\s+bytes allocated"
)
DEF_LOST_RE = re.compile(r"definitely lost:\s*([\d,]+)\s+bytes in\s*([\d,]+)\s+blocks")
ERR_SUM_RE = re.compile(r"ERROR SUMMARY:\s*([\d,]+)\s+errors")

CTRL1_LEAK_SRC = """PortCaps = [];

@foreign("c", "s1_heap_alloc")
local heap_alloc: (nb: int) -> int;

@foreign("c", "s1_rc_dup")
local rc_dup: (p: int) -> int;

@foreign("c", "__rt_store_u64")
local st64: (addr: int, val: int) -> int;

main() -> int {
    p = heap_alloc(32);
    _dup = rc_dup(p);
    _w = st64(p, 0xCAFEBABE);
    0
}
"""

CTRL2_UAF_SRC = """PortCaps = [];

@foreign("c", "slab_alloc_raw")
local slab_alloc: (nb: int, meta: int) -> int;

@foreign("c", "s1_rc_drop")
local rc_drop: (p: int) -> int;

@foreign("c", "__rt_store_u64")
local st64: (addr: int, val: int) -> int;

@foreign("c", "__rt_load_u64")
local ld64: (addr: int) -> int;

main() -> int {
    p = slab_alloc(32, 0);
    _w = st64(p, 42);
    _d = rc_drop(p);
    v = ld64(p);
    if v == 999999 { 1 } else { 0 }
}
"""

CTRL3A_OOB_TRAIL_SRC = """PortCaps = [];

@foreign("c", "slab_alloc_raw")
local slab_alloc: (nb: int, meta: int) -> int;

@foreign("c", "s1_rc_drop")
local rc_drop: (p: int) -> int;

@foreign("c", "__rt_store_u64")
local st64: (addr: int, val: int) -> int;

main() -> int {
    p = slab_alloc(16, 0);
    _w0 = st64(p, 11);
    _w1 = st64(p + 16, 0x11223344);
    _d = rc_drop(p);
    0
}
"""

CTRL3B_OOB_LEAD_SRC = """PortCaps = [];

@foreign("c", "slab_alloc_raw")
local slab_alloc: (nb: int, meta: int) -> int;

@foreign("c", "s1_rc_drop")
local rc_drop: (p: int) -> int;

@foreign("c", "__rt_store_u64")
local st64: (addr: int, val: int) -> int;

main() -> int {
    p = slab_alloc(16, 0);
    _w0 = st64(p, 11);
    _w1 = st64(p - 40, 0x55667788);
    _d = rc_drop(p);
    0
}
"""

CTRL4_RECYCLED_UNINIT_SRC = """PortCaps = [];

@foreign("c", "slab_alloc_raw")
local slab_alloc: (nb: int, meta: int) -> int;

@foreign("c", "slab_alloc_raw_uninit")
local alloc_uninit: (nb: int, meta: int) -> int;

@foreign("c", "s1_rc_drop")
local rc_drop: (p: int) -> int;

@foreign("c", "__rt_store_u64")
local st64: (addr: int, val: int) -> int;

@foreign("c", "__rt_load_u64")
local ld64: (addr: int) -> int;

main() -> int {
    p1 = slab_alloc(32, 0);
    _w = st64(p1, 0x12345678);
    _d1 = rc_drop(p1);
    p2 = alloc_uninit(32, 0);
    if p2 != p1 {
        _d2 = rc_drop(p2);
        return 77;
    }
    stale = ld64(p2);
    rc = if stale == 0x12345678 { 0 } else { 1 };
    _d2 = rc_drop(p2);
    rc
}
"""


def compile_and_link(
    compiler: Path, src: str, archive: Path, start_obj: Path, td: Path, name: str
) -> Path:
    z = td / f"{name}.zed"
    o = td / f"{name}.o"
    b = td / name
    z.write_text(src, encoding="utf-8")
    env_c = {k: v for k, v in os.environ.items() if k != "ZED_S1_VERIFY_LIVE_ZERO"}
    subprocess.run(
        [str(compiler), "emit-obj", str(z), str(o)],
        check=True,
        env=env_c,
        stdout=subprocess.DEVNULL,
    )
    subprocess.run(
        [
            "ld.lld",
            "-static",
            "-nostdlib",
            "--wrap=__rt_sys_mmap",
            "--wrap=__rt_sys_munmap",
            str(start_obj),
            str(o),
            str(archive),
            "-o",
            str(b),
        ],
        check=True,
    )
    return b


def run_vg(
    exe: Path,
    *,
    strict_env: bool,
    track_origins: bool = False,
    leak_kinds: str = "definite,indirect",
) -> subprocess.CompletedProcess[str]:
    cmd = ["env", "-i"]
    if strict_env:
        cmd.extend(["ZED_S1_VERIFY_LIVE_ZERO=1", "ZED_RT_STRICT=1"])
    cmd.extend(
        [
            "valgrind",
            "--tool=memcheck",
            "--error-exitcode=99",
            "--leak-check=full",
            f"--errors-for-leak-kinds={leak_kinds}",
        ]
    )
    if track_origins:
        cmd.append("--track-origins=yes")
    cmd.append(str(exe))
    return subprocess.run(cmd, capture_output=True, text=True, check=False)


def parse_heap_usage(stderr: str) -> tuple[int, int, int]:
    m = HEAP_USAGE_RE.search(stderr)
    assert m, f"missing total heap usage line in Valgrind stderr:\n{stderr[-600:]}"
    return (
        int(m.group(1).replace(",", "")),
        int(m.group(2).replace(",", "")),
        int(m.group(3).replace(",", "")),
    )


def verify_control_0(
    def_arc: Path, def_obj_dir: Path, def_bin: Path, vg_arc: Path
) -> None:
    def_members = subprocess.run(
        ["ar", "t", str(def_arc)], capture_output=True, text=True, check=True
    ).stdout.splitlines()
    assert "z20a_vg_client_req.o" not in def_members, f"default archive leaked VG obj: {def_members}"

    vg_sym_pat = re.compile(r"(?:__rt_vg_|valgrind|vg_client_req|vg_slab|vg_req)", re.IGNORECASE)
    for label, path in (("default archive", def_arc), ("default static exe", def_bin)):
        nm_out = subprocess.run(
            ["nm", "-a", str(path)], capture_output=True, text=True, check=True
        ).stdout
        hits = [ln.strip() for ln in nm_out.splitlines() if vg_sym_pat.search(ln)]
        assert not hits, f"Control 0 FAIL: VG symbols in {label}: {hits[:10]}"
        raw = path.read_bytes()
        nop_cnt = raw.count(VG_MAGIC_NOP_SEQ)
        assert nop_cnt == 0, f"Control 0 FAIL: {nop_cnt} VG magic-NOP sequences in {label}"

    slab_o = def_obj_dir / "z13_slab_rc.o"
    rel_out = subprocess.run(
        ["readelf", "-rW", str(slab_o)], capture_output=True, text=True, check=True
    ).stdout
    hook_relocs = [
        ln.strip()
        for ln in rel_out.splitlines()
        if "slab_hook" in ln.lower() or "vg" in ln.lower() or "valgrind" in ln.lower()
    ]
    assert not hook_relocs, f"Control 0 FAIL: hook/VG relocations in default z13_slab_rc.o: {hook_relocs[:10]}"

    # Contrast: verify --valgrind-slab archive DOES contain VG object, symbols, and magic-NOP bytes
    vg_members = subprocess.run(
        ["ar", "t", str(vg_arc)], capture_output=True, text=True, check=True
    ).stdout.splitlines()
    assert "z20a_vg_client_req.o" in vg_members, "valgrind archive missing z20a_vg_client_req.o"
    vg_nm = subprocess.run(
        ["nm", "-g", "--defined-only", str(vg_arc)], capture_output=True, text=True, check=True
    ).stdout
    for sym in ("__rt_vg_client_req", "__rt_vg_req5"):
        assert re.search(rf"\b{sym}\b", vg_nm), f"valgrind archive missing {sym}"
    vg_nop_cnt = vg_arc.read_bytes().count(VG_MAGIC_NOP_SEQ)
    assert vg_nop_cnt >= 1, "valgrind archive missing VG magic-NOP bytes"
    print(
        f"  PASS Control 0: default archive & exe have 0 VG symbols, 0 VG magic-NOP bytes, "
        f"0 hook relocs in z13_slab_rc.o (vs --valgrind-slab: {vg_nop_cnt} magic-NOP seq, "
        f"__rt_vg_client_req + __rt_vg_req5 present)"
    )


def main() -> int:
    ap = argparse.ArgumentParser(description="5-way Valgrind slab controls + test_63p gate (agy66k)")
    ap.add_argument("--compiler", default="/tmp/s1_v25")
    ap.add_argument("--jobs", type=int, default=min(8, os.cpu_count() or 4))
    args = ap.parse_args()
    compiler = Path(args.compiler).resolve()

    with tempfile.TemporaryDirectory(prefix="agy66k_vg_slab_") as td_s:
        td = Path(td_s)
        def_dir = td / "default_rt"
        vg_dir = td / "valgrind_rt"
        def_dir.mkdir()
        vg_dir.mkdir()

        print("[1/6] Building default libzed_rt_pure_full.a and opt-in --valgrind-slab libzed_rt_pure_valgrind.a...")
        def_arc, def_start, _, def_info = z20d.build_full_unified_archive(
            REPO, compiler, def_dir, jobs=args.jobs, json_mode=True, valgrind_slab=False
        )
        vg_arc, vg_start, _, vg_info = z20d.build_full_unified_archive(
            REPO, compiler, vg_dir, jobs=args.jobs, json_mode=True, valgrind_slab=True
        )
        assert not def_info["valgrind_slab"] and vg_info["valgrind_slab"]

        print("[2/6] Verifying Control 0 (zero VG symbols/bytes/branches in default build)...")
        def_leak_bin = compile_and_link(compiler, CTRL1_LEAK_SRC, def_arc, def_start, td, "c0_def_leak")
        verify_control_0(def_arc, def_dir / "full_objs", def_leak_bin, vg_arc)

        # Baseline contrast: default build sees 0 allocs and NEVER exits 99 (Valgrind blind to slab)
        r_def_leak = run_vg(def_leak_bin, strict_env=False)
        def_allocs, def_frees, _ = parse_heap_usage(r_def_leak.stderr)
        assert r_def_leak.returncode != 99 and def_allocs == 0 and def_frees == 0, (
            f"default build unexpectedly tracked heap: rc={r_def_leak.returncode} "
            f"allocs={def_allocs} frees={def_frees}"
        )

        print("[3/6] Verifying Control 1 (slab leak -> Valgrind exit 99, ZED_S1_VERIFY_LIVE_ZERO unset)...")
        c1_bin = compile_and_link(compiler, CTRL1_LEAK_SRC, vg_arc, vg_start, td, "c1_vg_leak")
        r1 = run_vg(c1_bin, strict_env=False)
        a1, f1, b1 = parse_heap_usage(r1.stderr)
        m_dl = DEF_LOST_RE.search(r1.stderr)
        assert r1.returncode == 99, f"Control 1 expected exit 99, got {r1.returncode}:\n{r1.stderr[-600:]}"
        assert a1 >= 1 and m_dl and int(m_dl.group(1).replace(",", "")) >= 32, (
            f"Control 1 missing definite leak evidence:\n{r1.stderr[-600:]}"
        )
        print(
            f"  PASS Control 1 (slab leak): valgrind rc=99, heap={a1} allocs/{f1} frees/{b1}B, "
            f"definitely lost={m_dl.group(1)}B in {m_dl.group(2)} block(s) "
            f"(default build: 0 allocs, rc={r_def_leak.returncode})"
        )

        print("[4/6] Verifying Control 2 (slab UAF -> Valgrind exit 99, ZED_S1_VERIFY_LIVE_ZERO unset)...")
        c2_bin = compile_and_link(compiler, CTRL2_UAF_SRC, vg_arc, vg_start, td, "c2_vg_uaf")
        r2 = run_vg(c2_bin, strict_env=False)
        assert r2.returncode == 99, f"Control 2 expected exit 99, got {r2.returncode}:\n{r2.stderr[-600:]}"
        assert "Invalid read of size 8" in r2.stderr and "free'd" in r2.stderr, (
            f"Control 2 missing UAF diagnostic:\n{r2.stderr[-600:]}"
        )
        print("  PASS Control 2 (slab UAF): valgrind rc=99, Invalid read of size 8 inside free'd block")

        print("[5/6] Verifying Controls 3 & 4 (16B redzone OOB + recycled-slot uninit read -> exit 99)...")
        c3a_bin = compile_and_link(compiler, CTRL3A_OOB_TRAIL_SRC, vg_arc, vg_start, td, "c3a_vg_oob_trail")
        r3a = run_vg(c3a_bin, strict_env=False)
        assert r3a.returncode == 99, f"Control 3a expected exit 99, got {r3a.returncode}:\n{r3a.stderr[-600:]}"
        assert "Invalid write of size 8" in r3a.stderr and "after a block of size 16 alloc'd" in r3a.stderr, (
            f"Control 3a missing trailing OOB diagnostic:\n{r3a.stderr[-600:]}"
        )
        c3b_bin = compile_and_link(compiler, CTRL3B_OOB_LEAD_SRC, vg_arc, vg_start, td, "c3b_vg_oob_lead")
        r3b = run_vg(c3b_bin, strict_env=False)
        assert r3b.returncode == 99, f"Control 3b expected exit 99, got {r3b.returncode}:\n{r3b.stderr[-600:]}"
        assert "Invalid write of size 8" in r3b.stderr, (
            f"Control 3b missing leading redzone OOB diagnostic:\n{r3b.stderr[-600:]}"
        )
        print(
            "  PASS Control 3 (16B redzone OOB): trailing OOB rc=99 (after block of size 16 alloc'd) + "
            "leading 16B redzone OOB rc=99 (Invalid write of size 8)"
        )

        c4_bin = compile_and_link(compiler, CTRL4_RECYCLED_UNINIT_SRC, vg_arc, vg_start, td, "c4_vg_uninit")
        r4_nat = subprocess.run(["env", "-i", str(c4_bin)], capture_output=True, text=True, check=False)
        assert r4_nat.returncode == 0, f"Control 4 native slot reuse failed: rc={r4_nat.returncode}"
        r4 = run_vg(c4_bin, strict_env=False, track_origins=True)
        assert r4.returncode == 99, f"Control 4 expected exit 99, got {r4.returncode}:\n{r4.stderr[-600:]}"
        assert "Conditional jump or move depends on uninitialised value(s)" in r4.stderr, (
            f"Control 4 missing uninit diagnostic:\n{r4.stderr[-600:]}"
        )
        print(
            "  PASS Control 4 (recycled-slot uninit read): native p2==p1 rc=0; valgrind rc=99 "
            "(Conditional jump or move depends on uninitialised value(s))"
        )

        print("[6/6] Verifying Positive Gate: test_63p --valgrind 6/6 with N > 0 allocs, 0 errors, 0 leaks...")
        p_63p = subprocess.run(
            [
                sys.executable,
                str(SCRIPTS_DIR / "test_63p_z20d_100pct_and_export_c_emit_obj.py"),
                "--compiler",
                str(compiler),
                "--archive",
                str(vg_arc),
                "--start-obj",
                str(vg_start),
                "--valgrind",
            ],
            capture_output=True,
            text=True,
            check=False,
        )
        assert p_63p.returncode == 0, f"test_63p --valgrind failed:\n{p_63p.stdout}\n{p_63p.stderr}"
        print(p_63p.stdout.strip())

        for name, exp, src in t63p.CASES:
            b = compile_and_link(compiler, src, vg_arc, vg_start, td, f"p63_{name}")
            if exp == 0:
                rv = run_vg(b, strict_env=True)
                assert rv.returncode == 0, f"test_63p {name} valgrind rc={rv.returncode}:\n{rv.stderr[-600:]}"
                allocs, frees, nbytes = parse_heap_usage(rv.stderr)
                m_err = ERR_SUM_RE.search(rv.stderr)
                assert allocs > 0 and allocs == frees, (
                    f"test_63p {name} expected N>0 balanced allocs/frees, got {allocs}/{frees}"
                )
                assert "All heap blocks were freed -- no leaks are possible" in rv.stderr, (
                    f"test_63p {name} reported leaks:\n{rv.stderr[-600:]}"
                )
                assert m_err and int(m_err.group(1).replace(",", "")) == 0, (
                    f"test_63p {name} reported errors:\n{rv.stderr[-600:]}"
                )
                print(
                    f"  PASS positive {name}: total heap usage: {allocs} allocs, {frees} frees, "
                    f"{nbytes} bytes allocated; 0 errors; 0 leaks"
                )
            else:
                rv_neg = run_vg(b, strict_env=False, leak_kinds="definite,indirect,possible")
                a_n, f_n, _ = parse_heap_usage(rv_neg.stderr)
                assert rv_neg.returncode == 99 and a_n > f_n, (
                    f"test_63p neg {name} expected valgrind rc=99 with leak, got rc={rv_neg.returncode} "
                    f"({a_n}/{f_n}):\n{rv_neg.stderr[-600:]}"
                )
                print(
                    f"  PASS neg-control {name} (ZED_S1_VERIFY_LIVE_ZERO unset): "
                    f"valgrind rc=99 ({a_n} allocs, {f_n} frees)"
                )

    print("PASS test_66k_valgrind_slab_client_req_neg_controls (ALL 5 CONTROLS + test_63p 6/6)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
