#!/usr/bin/env python3
"""Wave 177 Perceus RC-elision & readelf relocation gate across pure-Zed runtime and all-types programs.

Compiles representative pure-Zed runtime modules and all-types user programs with `stage2_latest emit-obj`,
audits `readelf -r` relocations (`s1_rc_dup`, `s1_rc_drop`, `s1_int_drop`, `s1_box_alloc`) against strict
upper bounds, links executable cases with the runtime shim inside a `tempfile.TemporaryDirectory()` (never
using fixed `/tmp` paths), and verifies `rc=0` with 0 leaks under `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`.
"""

from __future__ import annotations

import dataclasses
import os
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
RT_SHIM_C = REPO_ROOT / "zed/selfhost/stage1_driver/rt_shim.c"
TRACKED_SYMS = ("s1_rc_dup", "s1_rc_drop", "s1_int_drop", "s1_box_alloc")
RELA_SYM_RE = re.compile(r"^\s*[0-9a-fA-F]+\s+[0-9a-fA-F]+\s+\S+\s+[0-9a-fA-F]+\s+([A-Za-z0-9_.$@]+)")

MAIN_SHIM_C = """\
extern void s1_init_argv(int, char**);
extern long long zed_main(void);
int main(int c, char** v) {
    s1_init_argv(c, v);
    return (int)zed_main();
}
"""


@dataclasses.dataclass(frozen=True)
class RelocBounds:
    s1_rc_dup: int
    s1_rc_drop: int
    s1_int_drop: int
    s1_box_alloc: int


@dataclasses.dataclass(frozen=True)
class RuntimeAuditCase:
    name: str
    rel_path: str
    bounds: RelocBounds
    run_native: bool = False


@dataclasses.dataclass(frozen=True)
class UserProgramCase:
    name: str
    source: str
    bounds: RelocBounds


RUNTIME_CASES: tuple[RuntimeAuditCase, ...] = (
    RuntimeAuditCase(
        name="rt_s1_abi_slab_rc",
        rel_path="zed/prelude/rt_exports_s1_abi/s1_abi_slab_rc.zed",
        bounds=RelocBounds(s1_rc_dup=0, s1_rc_drop=4, s1_int_drop=2000, s1_box_alloc=0),
    ),
    RuntimeAuditCase(
        name="rt_s1_abi_bigint",
        rel_path="zed/prelude/rt_exports_s1_abi/s1_abi_bigint.zed",
        bounds=RelocBounds(s1_rc_dup=0, s1_rc_drop=4, s1_int_drop=2000, s1_box_alloc=0),
    ),
    RuntimeAuditCase(
        name="rt_s1_abi_arr_str_math",
        rel_path="zed/prelude/rt_exports_s1_abi/s1_abi_arr_str_math.zed",
        bounds=RelocBounds(s1_rc_dup=0, s1_rc_drop=6, s1_int_drop=2200, s1_box_alloc=0),
    ),
    RuntimeAuditCase(
        name="rt_core_abi_layout",
        rel_path="zed/prelude/rt_core/abi_layout.zed",
        bounds=RelocBounds(s1_rc_dup=0, s1_rc_drop=20, s1_int_drop=100, s1_box_alloc=30),
    ),
    RuntimeAuditCase(
        name="rt_core_rt_bigint",
        rel_path="zed/prelude/rt_core/rt_bigint.zed",
        bounds=RelocBounds(s1_rc_dup=0, s1_rc_drop=200, s1_int_drop=220, s1_box_alloc=90),
    ),
    RuntimeAuditCase(
        name="rt_core_abi_layout_rtg",
        rel_path="zed/prelude/rt_core/abi_layout_rtg_tests.zed",
        bounds=RelocBounds(s1_rc_dup=0, s1_rc_drop=180, s1_int_drop=260, s1_box_alloc=80),
        run_native=True,
    ),
)

USER_CASES: tuple[UserProgramCase, ...] = (
    UserProgramCase(
        name="user_scalar_i64_f64_bool",
        bounds=RelocBounds(s1_rc_dup=0, s1_rc_drop=2, s1_int_drop=8, s1_box_alloc=0),
        source="""\
PortCaps = [];

sum_i64(n: i64) -> i64 {
    loop i {
        initial .acc = 0;
        while i < n;
        acc' = acc + i * 3 - 1;
    }.acc
}

sum_f64(n: i64) -> f64 {
    loop i {
        initial .acc = 0.0;
        while i < n;
        acc' = acc + 0.5;
    }.acc
}

main() -> int {
    a = sum_i64(100);
    b = sum_f64(10);
    ok = a == 14750 && b == 5.0;
    if ok { 0 } else { 1 }
}
""",
    ),
    UserProgramCase(
        name="user_local_struct_sroa",
        bounds=RelocBounds(s1_rc_dup=0, s1_rc_drop=2, s1_int_drop=8, s1_box_alloc=0),
        source="""\
PortCaps = [];

struct Vec2 { x: i64, y: i64 }

step(a: i64, b: i64) -> i64 {
    v = Vec2(x: a + 1, y: b + 2);
    v.x * 3 + v.y * 5
}

main() -> int {
    r = loop i {
        initial .acc = 0;
        while i < 100;
        acc' = acc + step(i, i + 1);
    }.acc;
    if r == 41400 { 0 } else { 1 }
}
""",
    ),
    UserProgramCase(
        name="user_bigint_overflow_fib",
        bounds=RelocBounds(s1_rc_dup=0, s1_rc_drop=2, s1_int_drop=16, s1_box_alloc=0),
        source="""\
PortCaps = [];

fib_big(n: int) -> int {
    loop i {
        initial .a = 0;
        initial .b = 1;
        while i < n;
        a' = b;
        b' = a + b;
    }.a
}

main() -> int {
    x = 1000000000000000000 * 1000000000000000000;
    y = x + 42;
    f = fib_big(120);
    if y - x == 42 && f > 1000000000000000000 { 0 } else { 1 }
}
""",
    ),
    UserProgramCase(
        name="user_packed_f64_cow_failure",
        bounds=RelocBounds(s1_rc_dup=0, s1_rc_drop=16, s1_int_drop=4, s1_box_alloc=4),
        source="""\
PortCaps = [];

struct Node { tag: String, score: f64, items: [f64] }

update_node(n: Node, bonus: f64) -> Node | #bad {
    if bonus < 0.0 { #bad } else {
        n with { score = n.score + bonus, items = n.items.push(bonus) }
    }
}

main() -> int {
    n0 = Node(tag: "alpha", score: 1.5, items: [1.0, 2.0, 3.0]);
    ok_sum = match update_node(n0, 2.5) {
        #bad -> 0.0,
        n1 -> n1.score + (n1.items[3] else #outOfBounds -> 0.0),
    };
    err_hit = match update_node(Node(tag: "beta", score: 1.0, items: [4.0]), -1.0) {
        #bad -> 1,
        _ -> 0,
    };
    if ok_sum == 6.5 && err_hit == 1 { 0 } else { 1 }
}
""",
    ),
    UserProgramCase(
        name="user_all_types_escape_closure_fail",
        bounds=RelocBounds(s1_rc_dup=0, s1_rc_drop=48, s1_int_drop=16, s1_box_alloc=6),
        source="""\
PortCaps = [];

struct BigRec { name: String, big: int, nums: [int] }

build_or_fail(k: int, fail_now: bool) -> BigRec | #aborted {
    b = (1000000000000000000 + k) * 1000000000000000000;
    s = "rec_" ++ "payload";
    arr = [b, b + 1, k];
    if fail_now {
        #aborted
    } else {
        BigRec(name: s, big: b, nums: arr)
    }
}

make_adder(prefix: String, big_off: int) -> (String) -> String {
    f = (x: String) -> prefix ++ "_" ++ x;
    f
}

main() -> int {
    r1 = match build_or_fail(5, false) {
        #aborted -> 0,
        rec -> if (rec.big - 1000000000000000005 * 1000000000000000000) == 0 && rec.nums.len == 3 {
            rec.name.len
        } else {
            0
        },
    };
    r2 = match build_or_fail(9, true) {
        #aborted -> 1,
        _ -> 0,
    };
    big_k = 1000000000000000000 * 1000000000000000000;
    fn1 = make_adder("tag", big_k);
    out1 = fn1("val");
    st = {10, 20, 30, 20};
    mp = {"k1" -> [1, 2], "k2" -> [3, 4, 5]};
    v2 = mp["k2"] else #notFound -> [];
    if r1 == 11 && r2 == 1 && out1 == "tag_val" && st.len == 3 && v2.len == 3 {
        0
    } else {
        1
    }
}
""",
    ),
)


def parse_readelf_relocs(readelf_stdout: str) -> dict[str, int]:
    """Count exact relocation hits for tracked RC/boxing runtime symbols from `readelf -r` output."""
    counts = {sym: 0 for sym in TRACKED_SYMS}
    for line in readelf_stdout.splitlines():
        m = RELA_SYM_RE.match(line)
        if not m:
            continue
        sym = m.group(1).split("@", 1)[0]
        if sym in counts:
            counts[sym] += 1
    return counts


def check_reloc_bounds(name: str, counts: dict[str, int], bounds: RelocBounds) -> list[str]:
    """Return a list of bound-violation descriptions (empty if all tracked symbols satisfy bounds)."""
    limits = {
        "s1_rc_dup": bounds.s1_rc_dup,
        "s1_rc_drop": bounds.s1_rc_drop,
        "s1_int_drop": bounds.s1_int_drop,
        "s1_box_alloc": bounds.s1_box_alloc,
    }
    violations: list[str] = []
    for sym in TRACKED_SYMS:
        actual = counts.get(sym, 0)
        limit = limits[sym]
        if actual > limit:
            violations.append(f"{name}: {sym} relocations {actual} > bound {limit}")
    return violations


def find_working_compiler() -> Path:
    """Locate a runnable stage2/zedc compiler binary without relying on fixed `/tmp` paths."""
    candidates: list[Path] = []
    for env_key in ("ZEDC", "STAGE2", "STAGE2_LATEST"):
        val = os.environ.get(env_key)
        if val:
            candidates.append(Path(val))
    which_zedc = shutil.which("zedc")
    if which_zedc:
        candidates.append(Path(which_zedc))
    for p in (
        Path("/working_dir/stage2_latest"),
        Path("/working_dir/stage2_patched"),
        REPO_ROOT / "stage2_latest",
    ):
        candidates.append(p)
    wd = Path("/working_dir")
    if wd.is_dir():
        for child in sorted(wd.glob("c_*/stage2_latest")):
            candidates.append(child)

    seen: set[Path] = set()
    for cand in candidates:
        if cand in seen:
            continue
        seen.add(cand)
        if not (cand.is_file() and os.access(cand, os.X_OK)):
            continue
        try:
            proc = subprocess.run([str(cand), "version"], capture_output=True, text=True, timeout=10)
            if proc.returncode == 0:
                return cand
        except (OSError, subprocess.TimeoutExpired):
            continue
    raise RuntimeError("No runnable stage2/zedc compiler binary found (set ZEDC or STAGE2)")


def find_readelf() -> str:
    """Locate `readelf` or `llvm-readelf` on PATH."""
    for tool in ("readelf", "llvm-readelf"):
        found = shutil.which(tool)
        if found:
            return found
    raise RuntimeError("readelf or llvm-readelf is required on PATH")


def run_checked(
    cmd: list[str],
    *,
    cwd: Path | None = None,
    env: dict[str, str] | None = None,
    timeout: int = 120,
) -> subprocess.CompletedProcess[str]:
    """Run a subprocess and raise a detailed error on non-zero exit."""
    proc = subprocess.run(
        cmd,
        cwd=str(cwd) if cwd else None,
        env=env,
        capture_output=True,
        text=True,
        timeout=timeout,
    )
    if proc.returncode != 0:
        raise AssertionError(
            f"Command failed (rc={proc.returncode}): {' '.join(cmd)}\n"
            f"stdout:\n{proc.stdout}\nstderr:\n{proc.stderr}"
        )
    return proc


class TestW17731PerceusRcElisionGate(unittest.TestCase):
    """End-to-end and unit verification of Perceus RC-elision relocation bounds and zero-leak execution."""

    _tmp_ctx: tempfile.TemporaryDirectory[str] | None = None
    work_dir: Path
    compiler: Path
    readelf_bin: str
    cc_bin: str
    rt_shim_o: Path
    main_shim_o: Path

    @classmethod
    def setUpClass(cls) -> None:
        cls.compiler = find_working_compiler()
        cls.readelf_bin = find_readelf()
        cc_found = shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
        if not cc_found:
            raise RuntimeError("C compiler (cc/gcc/clang) is required to link runtime shim")
        cls.cc_bin = cc_found
        if not RT_SHIM_C.is_file():
            raise RuntimeError(f"Runtime shim source not found: {RT_SHIM_C}")

        cls._tmp_ctx = tempfile.TemporaryDirectory(prefix="zed_w177_31_rc_gate_")
        cls.work_dir = Path(cls._tmp_ctx.name)
        cls.rt_shim_o = cls.work_dir / "rt_shim.o"
        cls.main_shim_o = cls.work_dir / "main_shim.o"

        main_shim_c = cls.work_dir / "main_shim.c"
        main_shim_c.write_text(MAIN_SHIM_C, encoding="utf-8")
        run_checked([cls.cc_bin, "-O2", "-ffp-contract=off", "-c", str(RT_SHIM_C), "-o", str(cls.rt_shim_o)])
        run_checked(
            [cls.cc_bin, "-O2", "-ffp-contract=off", "-c", str(main_shim_c), "-o", str(cls.main_shim_o)]
        )

    @classmethod
    def tearDownClass(cls) -> None:
        if cls._tmp_ctx is not None:
            cls._tmp_ctx.cleanup()
            cls._tmp_ctx = None

    def _compile_and_audit(
        self, name: str, zed_path: Path, bounds: RelocBounds
    ) -> tuple[Path, dict[str, int]]:
        obj_path = self.work_dir / f"{name}.o"
        run_checked([str(self.compiler), "emit-obj", str(zed_path), str(obj_path)], cwd=REPO_ROOT)
        self.assertTrue(obj_path.is_file() and obj_path.stat().st_size > 0, f"{name}: empty object")
        rel_proc = run_checked([self.readelf_bin, "-r", str(obj_path)])
        counts = parse_readelf_relocs(rel_proc.stdout)
        violations = check_reloc_bounds(name, counts, bounds)
        self.assertEqual(
            violations,
            [],
            f"Perceus RC-elision bound violations for {name}: {violations} (counts={counts})",
        )
        return obj_path, counts

    def _link_and_run_zero_leak(self, name: str, obj_path: Path) -> None:
        exe_path = self.work_dir / f"{name}.bin"
        run_checked(
            [
                self.cc_bin,
                "-O2",
                "-ffp-contract=off",
                str(obj_path),
                str(self.rt_shim_o),
                str(self.main_shim_o),
                "-lm",
                "-lpthread",
                "-ldl",
                "-o",
                str(exe_path),
            ]
        )
        env = os.environ.copy()
        env["ZED_S1_VERIFY_LIVE_ZERO"] = "1"
        env["ZED_RT_STRICT"] = "1"
        run_checked([str(exe_path)], env=env, timeout=60)

    def test_01_readelf_parser_and_bound_checker(self) -> None:
        sample = """\
Relocation section '.rela.text' at offset 0xb0 contains 6 entries:
  Offset          Info           Type           Sym. Value    Sym. Name + Addend
00000000000b  000400000004 R_X86_64_PLT32    0000000000000000 s1_rc_dup - 4
00000000001b  000500000004 R_X86_64_PLT32    0000000000000000 s1_rc_drop - 4
00000000002b  000600000004 R_X86_64_PLT32    0000000000000000 s1_rc_drop_tagged - 4
00000000003b  000700000004 R_X86_64_PLT32    0000000000000000 s1_int_drop - 4
00000000004b  000800000004 R_X86_64_PLT32    0000000000000000 s1_box_alloc - 4
00000000005b  000900000004 R_X86_64_PLT32    0000000000000000 s1_rc_drop - 4
"""
        counts = parse_readelf_relocs(sample)
        self.assertEqual(
            counts,
            {"s1_rc_dup": 1, "s1_rc_drop": 2, "s1_int_drop": 1, "s1_box_alloc": 1},
        )
        ok_bounds = RelocBounds(s1_rc_dup=1, s1_rc_drop=2, s1_int_drop=1, s1_box_alloc=1)
        self.assertEqual(check_reloc_bounds("sample", counts, ok_bounds), [])
        tight_bounds = RelocBounds(s1_rc_dup=0, s1_rc_drop=1, s1_int_drop=1, s1_box_alloc=0)
        viols = check_reloc_bounds("sample", counts, tight_bounds)
        self.assertEqual(len(viols), 3)

    def test_02_pure_zed_runtime_modules_rc_elision_gate(self) -> None:
        for case in RUNTIME_CASES:
            with self.subTest(case=case.name):
                src_path = REPO_ROOT / case.rel_path
                self.assertTrue(src_path.is_file(), f"Missing runtime module: {src_path}")
                obj_path, counts = self._compile_and_audit(case.name, src_path, case.bounds)
                if case.run_native:
                    self._link_and_run_zero_leak(case.name, obj_path)
                print(
                    f"[PASS] {case.name}: dup={counts['s1_rc_dup']} drop={counts['s1_rc_drop']} "
                    f"int_drop={counts['s1_int_drop']} box={counts['s1_box_alloc']}"
                    f"{' (0-leak native ok)' if case.run_native else ''}",
                    flush=True,
                )

    def test_03_all_types_user_programs_rc_elision_and_zero_leak_gate(self) -> None:
        for case in USER_CASES:
            with self.subTest(case=case.name):
                src_path = self.work_dir / f"{case.name}.zed"
                src_path.write_text(case.source, encoding="utf-8")
                obj_path, counts = self._compile_and_audit(case.name, src_path, case.bounds)
                self._link_and_run_zero_leak(case.name, obj_path)
                print(
                    f"[PASS] {case.name}: dup={counts['s1_rc_dup']} drop={counts['s1_rc_drop']} "
                    f"int_drop={counts['s1_int_drop']} box={counts['s1_box_alloc']} (0-leak native ok)",
                    flush=True,
                )


def main() -> int:
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestW17731PerceusRcElisionGate)
    runner = unittest.TextTestRunner(verbosity=2)
    result = runner.run(suite)
    return 0 if result.wasSuccessful() else 1


if __name__ == "__main__":
    sys.exit(main())
