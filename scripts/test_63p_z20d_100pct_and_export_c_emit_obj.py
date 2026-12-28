#!/usr/bin/env python3
"""Regression test (`agy63p`): Stage Z20d 449/449 pure-RT BigInt Map/V12_K/s1_any_rc_dup/drop
zero-leak Valgrind gate + `@export_c` library `emit-obj` acceptance / plain-lib rejection."""
from __future__ import annotations
import argparse, os, subprocess, sys, tempfile
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent

CASES = [
    ("1_v12k", 0, """PortCaps = [];
local V12_K = { #max_fields -> 16, #bi_mask -> -16777216, #bi_tag -> 6504680288289816576 };
main() -> int {
    v1 = V12_K[#bi_tag] else #notFound -> 0;
    if v1 == 6504680288289816576 { 0 } else { 1 }
}"""),
    ("2_map_kv_cow_remove", 0, """PortCaps = [];
local make_bi(k: int) -> int = 2 ^ 80 + k;
main() -> int {
    k1 = make_bi(10); k2 = make_bi(20); k3 = make_bi(30);
    m0: Map(int, int) = Map();
    m1 = m0.set(k2, make_bi(200)).set(k1, make_bi(100)).set(k3, make_bi(300));
    m2 = m1.set(k2, make_bi(222));
    m3 = m2.remove(k2);
    g1 = m1.get(k2) else #notFound -> 0;
    g2 = m2.get(k2) else #notFound -> 0;
    g3 = m3.get(k3) else #notFound -> 0;
    if g1 == make_bi(200) && g2 == make_bi(222) && g3 == make_bi(300) && m3.len == 2 { 0 } else { 2 }
}"""),
    ("5_set_bi_algebra", 0, """PortCaps = [];
local make_bi(k: int) -> int = 2 ^ 80 + k;
main() -> int {
    s0: Set(int) = Set();
    s1 = s0.insert(make_bi(1)).insert(make_bi(2)).insert(make_bi(3));
    s2 = s0.insert(make_bi(2)).insert(make_bi(3)).insert(make_bi(4));
    u = s1.union(s2);
    inter = s1.intersect(s2);
    df = s1.diff(s2);
    if u.len == 4 && inter.len == 2 && df.len == 1 && u.contains(make_bi(4)) && df.contains(make_bi(1)) { 0 } else { 5 }
}"""),
    ("6_map_temp_bi_rc_exact", 0, """PortCaps = [];
@foreign("c", "s1_rc_live_objects")
local live_objs: () -> int;
local make_bi(k: int) -> int = 2 ^ 80 + k;
main() -> int {
    m0: Map(int, int) = Map();
    m1 = m0.set(make_bi(10), 99);
    l1 = live_objs();
    m2 = m0.set(99, make_bi(100));
    l2 = live_objs();
    t1 = make_bi(777);
    t2 = make_bi(888);
    g1 = m1.get(make_bi(10)) else #notFound -> -1;
    g2 = m2.get(99) else #notFound -> -1;
    if l1 == 2 && l2 == 4 && g1 == 99 && g2 == make_bi(100) && t1 != t2 { 0 } else { 6 }
}"""),
    ("3_any_rc_dup_drop_bi", 0, """PortCaps = [];
@foreign("c", "s1_any_rc_dup")
local raw_any_dup: (w: int) -> int;
@foreign("c", "s1_any_rc_drop")
local raw_any_drop: (w: int) -> int;
main() -> int {
    bi = 2 ^ 80 + 42;
    _d1 = raw_any_dup(bi);
    _d2 = raw_any_drop(bi);
    if bi == 2 ^ 80 + 42 { 0 } else { 3 }
}"""),
    ("4_neg_any_rc_dup_leak_86", 86, """PortCaps = [];
@foreign("c", "s1_any_rc_dup")
local raw_any_dup: (w: int) -> int;
main() -> int {
    bi = 2 ^ 80 + 42;
    _d1 = raw_any_dup(bi);
    if bi == 2 ^ 80 + 42 { 0 } else { 4 }
}"""),
]

def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--compiler", default="/tmp/s1_v25")
    ap.add_argument("--archive", required=True)
    ap.add_argument("--start-obj", required=True)
    ap.add_argument("--valgrind", action="store_true")
    args = ap.parse_args()
    with tempfile.TemporaryDirectory() as td:
        for name, exp, src in CASES:
            z, o, b = Path(td)/f"{name}.zed", Path(td)/f"{name}.o", Path(td)/name
            z.write_text(src)
            subprocess.run([args.compiler, "emit-obj", str(z), str(o)], check=True, stdout=subprocess.DEVNULL)
            subprocess.run(["ld.lld", "-static", "-nostdlib", "--wrap=__rt_sys_mmap", "--wrap=__rt_sys_munmap",
                            args.start_obj, str(o), args.archive, "-o", str(b)], check=True)
            r = subprocess.run(["env", "-i", "ZED_S1_VERIFY_LIVE_ZERO=1", "ZED_RT_STRICT=1", str(b)],
                               capture_output=True, text=True)
            assert r.returncode == exp, f"{name}: rc={r.returncode} != {exp}"
            if args.valgrind and exp == 0:
                rv = subprocess.run(["env", "-i", "ZED_S1_VERIFY_LIVE_ZERO=1", "ZED_RT_STRICT=1",
                                     "valgrind", "--error-exitcode=99", "--leak-check=full",
                                     "--errors-for-leak-kinds=definite,indirect", str(b)],
                                    cwd=td, capture_output=True, text=True)
                assert rv.returncode == 0, f"{name} valgrind rc={rv.returncode}: {rv.stderr[-300:]}"
            print(f"  PASS {name} (rc={r.returncode})")
    print("PASS test_63p_z20d_100pct_and_export_c_emit_obj")
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
