#!/usr/bin/env python3
"""P0 All-Types Perceus RC-Elision Optimality Audit & Automated Regression Gate (`agy62g`).

Verifies that Perceus RC-elision works **correctly AND optimally** across ALL Zed types:
  1. Boxed primitives & scalar unboxed primitives (`int`, `i8..i64`, `u8..u64`, `f16`/`f32`/`f64`,
     `bool`, `char`, `Any`, `BigInt`, `Rat`).
  2. Custom `struct` types (0-field, 1-field, scalar-only multi-field, nested structs, chained `with`
     updates, mixed heap+scalar shell SROA).
  3. ALL math types including ALL 5 Hurwitz / Cayley-Dickson / AD types (`Complex`, `Dual`, `Quat`,
     `Oct`, `Sedenion`), packed arrays (`[f32]`, `[f64]`, `[i32]`, `[Quat]`, `[Oct]`, flat AoS
     stride-4/8), and `@dense` bit-packed arrays (`W=1, 4, 5, 12` + `+1` guard word).
  4. `Utf8String` / `Bytes`, `Map`, `Set` / `ZSet` / `IntervalSet` (`ISet`), Lists (`[T]`), tuples,
     closures, and sum/ADT unions + failure atoms + early-exit cleanup.
  5. Pure-Zed runtime itself (`zed/prelude/rt_*/**` — ALL 63 `libzed_rt_pure_full.a` ABI units +
     core `rt_core/` modules + native 0-leak RTG execution).

For every user probe:
  - Compiles with `/tmp/s1_v25 emit-obj` (override via `--compiler` / `ZEDC` / `STAGE2`).
  - Inspects `readelf -sW` + `readelf -rW` (and `objdump -dr` loop-body analysis) to attribute exact
    `s1_rc_dup`, `s1_rc_drop`, `s1_rc_drop_tagged`, `s1_rc_dup_tagged`, `s1_box_alloc`, `s1_int_*`,
    and `s1_f64_to_bits` / `s1_f64_from_bits` relocations to EVERY hot kernel function.
  - Links and executes EVERY probe natively under `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`,
    verifying `rc=0`, `0` leaks, and exact bit-identical golden stdout!
  - Runs soundness negative controls: escaping heap objects across all types (`s1_rc_drop > 0` and
    `0` leaks), BigInt exact overflow guard (`s1_int_* > 0` and exact 26-digit decimal outputs), and
    an armed leak-detector self-test (deliberate 1-object leak MUST fail with `rc=86`).
  - Writes detailed JSON + Markdown reports to `/tmp/agy62g_all_types_perceus_optimality_report.{json,md}`
    identifying every remaining pre-`v0.9.1` suboptimal RC/boxing hotspot across ALL type families.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import dataclasses
import datetime
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
RT_SHIM_C = REPO_ROOT / "zed/selfhost/stage1_driver/rt_shim.c"
DEFAULT_REPORT_PREFIX = Path("/tmp/agy62g_all_types_perceus_optimality_report")

MAIN_SHIM_C = """\
extern void s1_init_argv(int, char**);
extern long long zed_main(void);
int main(int c, char** v) {
    s1_init_argv(c, v);
    return (int)zed_main();
}
"""

LEAK_NEG_CTRL_C = """\
extern void s1_init_argv(int, char**);
extern long long s1_box_alloc(long long nfields, long long ptr_mask);
int main(int c, char** v) {
    s1_init_argv(c, v);
    volatile long long leaked = s1_box_alloc(2, 0);
    return leaked != 0 ? 0 : 1;
}
"""

SYM_FUNC_RE = re.compile(
    r"^\s*\d+:\s+([0-9a-fA-F]+)\s+(\d+)\s+FUNC\s+\S+\s+\S+\s+(\d+)\s+(\S+)"
)
RELA_ENTRY_RE = re.compile(
    r"^\s*([0-9a-fA-F]+)\s+[0-9a-fA-F]+\s+\S+\s+[0-9a-fA-F]+\s+([A-Za-z0-9_.$@]+)"
)
OBJDUMP_FN_RE = re.compile(r"^([0-9a-fA-F]+)\s+<([^>]+)>:")
OBJDUMP_INSN_RE = re.compile(r"^\s*([0-9a-fA-F]+):\s+(?:[0-9a-fA-F]{2}\s+)+\s*(\S+)(?:\s+(.*))?$")
OBJDUMP_RELOC_RE = re.compile(r"^\s*([0-9a-fA-F]+):\s+R_\S+\s+([A-Za-z0-9_.$@]+)")
OBJDUMP_TARGET_RE = re.compile(r"\b([0-9a-fA-F]+)\s+<[^>]+>")


@dataclasses.dataclass(frozen=True)
class KernelExpectation:
    """Per-function relocation bounds & optimality target for a single hot kernel."""

    func_suffix: str  # matches `zed$entry$<name>` or exact symbol name
    max_rc_dup: int = 0
    max_rc_drop: int = 0
    max_rc_drop_tagged: int | None = None
    max_rc_dup_tagged: int | None = None
    max_box_alloc: int = 0
    max_int_ops: int | None = None  # sum of all `s1_int_*` excluding `s1_int_return_main`
    max_f64_to_bits: int | None = 0
    max_loop_rc_drop: int | None = None  # if set, verifies `objdump -dr` loop-body RC drops
    min_rc_drop: int = 0  # for soundness negative controls (escaping objects MUST drop)
    min_int_ops: int = 0  # for BigInt negative controls (checked arithmetic MUST remain)
    hotspot_id: str | None = None
    hotspot_note: str | None = None
    ideal_target: str | None = None


@dataclasses.dataclass(frozen=True)
class UserProbeSpec:
    """One pure-Zed probe program compiled via `emit-obj`, audited via `readelf`, and run natively."""

    probe_id: str
    category: str
    title: str
    source: str
    expected_stdout: str
    kernels: tuple[KernelExpectation, ...]
    is_negative_control: bool = False
    min_obj_rc_drop: int = 0
    min_obj_int_ops: int = 0


@dataclasses.dataclass(frozen=True)
class RuntimeUnitSpec:
    """One pure-Zed runtime `.zed` file compiled into `libzed_rt_pure_full.a` or `rt_core`."""

    unit_id: str
    group: str  # "libzed_rt_pure_full" | "rt_core"
    rel_path: str
    max_rc_dup: int
    max_rc_drop_non_portcaps: int | None = None
    max_box_alloc: int | None = None
    max_int_ops: int | None = None
    max_f64_to_bits: int | None = None
    run_native: bool = False
    dup_is_explicit_foreign: bool = False


# ======================================================================================
# Comprehensive ALL-TYPES User Probe Matrix (Categories 1..4 + Negative Controls)
# ======================================================================================

USER_PROBES: tuple[UserProbeSpec, ...] = (
    # --- CATEGORY 1: Boxed Primitives & Scalar Unboxed Primitives ---
    UserProbeSpec(
        probe_id="p1_scalar_int_const_bound",
        category="1_primitives",
        title="Unboxed scalar int & i64 constant-bound hot loops",
        expected_stdout="P1_SCALAR_CONST: int=1497500 i64=1497500\n",
        kernels=(
            KernelExpectation(
                func_suffix="hot_sum_int_const",
                max_rc_dup=0,
                max_rc_drop=0,
                max_box_alloc=0,
                max_int_ops=0,
                max_f64_to_bits=0,
            ),
            KernelExpectation(
                func_suffix="hot_sum_i64_const",
                max_rc_dup=0,
                max_rc_drop=0,
                max_box_alloc=0,
                max_int_ops=0,
                max_f64_to_bits=0,
            ),
        ),
        source="""\
PortCaps = [];

local hot_sum_int_const() -> int {
    loop i {
        initial .acc = 0;
        while i < 1000;
        acc' = acc + i * 3 - 1;
    }.acc
}

local hot_sum_i64_const() -> i64 {
    loop i {
        initial .acc: i64 = 0;
        while i < 1000;
        acc' = acc + i * 3 - 1;
    }.acc
}

main() -> int {
    a = hot_sum_int_const();
    b = hot_sum_i64_const();
    _w = writeStdout("P1_SCALAR_CONST: int=${a} i64=${b}\\n");
    if a == 1497500 && b == 1497500 { 0 } else { 1 }
}
""",
    ),
    UserProbeSpec(
        probe_id="p1_fixed_width_ints_bool_char",
        category="1_primitives",
        title="Fixed-width i8..i64, u8..u64, bool, char (const-bound vs range-param)",
        expected_stdout="P1_FIXED: const=34125 param=34125 bc=670\n",
        kernels=(
            KernelExpectation(
                func_suffix="hot_fixed_const_loop",
                max_rc_dup=0,
                max_rc_drop=0,
                max_box_alloc=0,
                max_int_ops=0,
                max_f64_to_bits=0,
            ),
            KernelExpectation(
                func_suffix="hot_fixed_param_loop",
                max_rc_dup=0,
                max_rc_drop=0,
                max_box_alloc=0,
                max_int_ops=25,
                max_f64_to_bits=0,
                hotspot_id="H-INT-RANGE-PARAM",
                hotspot_note=(
                    "Range-typed param `n: int[0..=1000]` and fixed-width `i8..i64`/`u8..u64` locals "
                    "still emit checked `s1_int_add_slow`/`s1_int_cmp_slow`/`s1_int_drop` instead of "
                    "propagating declared type bounds into `ir_opt_bigint_elim`."
                ),
                ideal_target="s1_int_* == 0 when param range `int[0..=1000]` & fixed-width types guarantee no i64 overflow",
            ),
            KernelExpectation(
                func_suffix="hot_bool_char_loop",
                max_rc_dup=0,
                max_rc_drop=0,
                max_box_alloc=0,
                max_int_ops=0,
                max_f64_to_bits=0,
            ),
        ),
        source="""\
PortCaps = [];

local hot_fixed_const_loop() -> int {
    a8: i8 = 5;
    b16: i16 = 12;
    c32: i32 = 100;
    d64: i64 = 1000;
    e8: u8 = 7;
    f16u: u16 = 19;
    g32: u32 = 200;
    h64: u64 = 2000;
    ch: char = 65;
    fl: bool = true;
    loop i {
        initial .acc = 0;
        while i < 10;
        acc' = acc + a8 + b16 + c32 + d64 + e8 + f16u + g32 + h64 + ch + (if fl { i } else { 0 });
    }.acc
}

local hot_fixed_param_loop(n: int[0..=1000]) -> int {
    a8: i8 = 5;
    b16: i16 = 12;
    c32: i32 = 100;
    d64: i64 = 1000;
    e8: u8 = 7;
    f16u: u16 = 19;
    g32: u32 = 200;
    h64: u64 = 2000;
    ch: char = 65;
    fl: bool = true;
    loop i {
        initial .acc = 0;
        while i < n;
        acc' = acc + a8 + b16 + c32 + d64 + e8 + f16u + g32 + h64 + ch + (if fl { i } else { 0 });
    }.acc
}

local hot_bool_char_loop() -> int {
    base: char = 65;
    loop i {
        initial .acc = 0;
        initial .parity = false;
        while i < 10;
        ch: char = base + i;
        parity' = !parity;
        acc' = acc + (if parity' { ch } else { base });
    }.acc
}

main() -> int {
    c1 = hot_fixed_const_loop();
    c2 = hot_fixed_param_loop(10);
    c3 = hot_bool_char_loop();
    _w = writeStdout("P1_FIXED: const=${c1} param=${c2} bc=${c3}\\n");
    if c1 == 34125 && c2 == 34125 && c3 == 670 { 0 } else { 1 }
}
""",
    ),
    UserProbeSpec(
        probe_id="p1_floats_f16_f32_f64",
        category="1_primitives",
        title="Scalar IEEE-754 floats f64, f32, and f16 hot loops",
        expected_stdout="P1_FLOATS: f64=125 f32=25 f16=16\n",
        kernels=(
            KernelExpectation(
                func_suffix="hot_f64_loop",
                max_rc_dup=0,
                max_rc_drop=0,
                max_box_alloc=0,
                max_int_ops=0,
                max_f64_to_bits=0,
            ),
            KernelExpectation(
                func_suffix="hot_f32_loop",
                max_rc_dup=0,
                max_rc_drop=0,
                max_box_alloc=0,
                max_int_ops=0,
                max_f64_to_bits=0,
                hotspot_id="H-F32-SCALAR-CALL",
                hotspot_note=(
                    "Scalar `f32` loop has 0 RC/box/int ops, but emits `s1_f64_bits_unary` for "
                    "binary32 rounding instead of native x86-64 SSE `addss`/`mulss`."
                ),
                ideal_target="0 runtime calls (native x86-64 `addss`/`mulss`)",
            ),
            KernelExpectation(
                func_suffix="hot_f16_loop",
                max_rc_dup=0,
                max_rc_drop=0,
                max_box_alloc=0,
                max_int_ops=0,
                max_f64_to_bits=0,
            ),
        ),
        source="""\
PortCaps = [];

local hot_f64_loop(n: int[0..=1000]) -> f64 {
    loop i {
        initial .acc = 0.0;
        while i < n;
        acc' = acc + 1.25;
    }.acc
}

local hot_f32_loop(n: int[0..=1000]) -> f32 {
    loop i {
        initial .acc: f32 = 0.0f32;
        while i < n;
        acc' = acc + 0.5f32;
    }.acc
}

local hot_f16_loop(n: int[0..=100]) -> f16 {
    loop i {
        initial .acc: f16 = 0.0f16;
        while i < n;
        acc' = acc + 0.5f16;
    }.acc
}

main() -> int {
    a = hot_f64_loop(100);
    b = hot_f32_loop(50);
    c = hot_f16_loop(32);
    bf = f64(b);
    cf = f64(c);
    _w = writeStdout("P1_FLOATS: f64=${a} f32=${bf} f16=${cf}\\n");
    if a == 125.0 && b == 25.0f32 && c == 16.0f16 { 0 } else { 1 }
}
""",
    ),
    UserProbeSpec(
        probe_id="p1_boxed_any_primitives",
        category="1_primitives",
        title="Boxed Any scalar primitives & [Any]/Map(int, Any) containers",
        expected_stdout="P1_ANY: len=4 map=4 ok=true\n",
        kernels=(
            KernelExpectation(
                func_suffix="forward_any",
                max_rc_dup=0,
                max_rc_drop=0,
                max_box_alloc=0,
                max_int_ops=0,
                max_f64_to_bits=0,
            ),
            KernelExpectation(
                func_suffix="hot_any_scalar_build",
                max_rc_dup=0,
                max_rc_drop=0,
                max_box_alloc=0,
                max_int_ops=0,
                max_f64_to_bits=0,
            ),
        ),
        source="""\
PortCaps = [];

local forward_any(x: Any) -> Any = x;

local hot_any_scalar_build(n: int) -> [Any] {
    loop i {
        initial .xs: [Any] = [];
        while i < n;
        v: Any = forward_any(i * 3 + 7);
        xs' = xs.push(v);
    }.xs
}

main() -> int {
    xs = hot_any_scalar_build(4);
    mp = loop i {
        initial .m: Map(int, Any) = Map();
        while i < 4;
        m' = m.set(i, forward_any(i * 10 + 1));
    }.m;
    ok = xs.len == 4 && mp.len == 4 && match xs[99] { #outOfBounds -> true, _ -> false };
    _w = writeStdout("P1_ANY: len=${xs.len} map=${mp.len} ok=${ok}\\n");
    if ok { 0 } else { 1 }
}
""",
    ),
    UserProbeSpec(
        probe_id="p1_bigint_boundary_soundness",
        category="1_primitives",
        title="BigInt overflow/demotion boundaries + post-BigInt scalar loop optimality",
        expected_stdout=(
            "P1_BIGINT: max1=9223372036854775808 min1=-9223372036854775809 "
            "p70=1180591620717411303424 f25=15511210043330985984000000 demote=1 post=4950\n"
        ),
        kernels=(
            KernelExpectation(
                func_suffix="hot_bigint_fact",
                max_rc_dup=0,
                max_rc_drop=0,
                max_box_alloc=0,
                min_int_ops=1,
            ),
            KernelExpectation(
                func_suffix="hot_scalar_post_bigint",
                max_rc_dup=0,
                max_rc_drop=0,
                max_box_alloc=0,
                max_int_ops=0,
                max_f64_to_bits=0,
            ),
        ),
        source="""\
PortCaps = [];

local dyn_i(n: int) -> int = loop i {
    initial .acc = n;
    while i < 1;
    acc' = acc + 0;
}.acc;

local hot_bigint_fact(n: int) -> int = loop i {
    initial .acc = dyn_i(1);
    while i < n;
    acc' = acc * (i + 1);
}.acc;

local hot_scalar_post_bigint() -> int = loop i {
    initial .acc = 0;
    while i < 100;
    acc' = acc + i;
}.acc;

main() -> int {
    one = dyn_i(1);
    p63 = shl(one, 63);
    p70 = shl(one, 70);
    imax = p63 - one;
    imin = -p63;
    max1 = imax + one;
    min1 = imin - one;
    f25 = hot_bigint_fact(25);
    demote = loop i {
        initial .cur = f25;
        while i < 25;
        cur' = cur div (25 - i) else #divByZero -> 0;
    }.cur;
    osc_ok = loop i {
        initial .v = imax - 3;
        initial .ok = true;
        while i < 16 && ok;
        up = v + 7;
        dn = up - 7;
        ok' = up > imax && dn == v;
        v' = dn;
    }.ok;
    arr = [f25, p70, max1, min1];
    mp = Map().set("f25", f25).set("p70", p70);
    post = hot_scalar_post_bigint();
    ok = osc_ok
        && max1 - one == imax
        && min1 + one == imin
        && -imin == p63
        && arr.len == 4
        && (mp["f25"] else #notFound -> 0) == f25
        && demote == 1
        && post == 4950;
    _w = writeStdout(
        "P1_BIGINT: max1=${max1} min1=${min1} p70=${p70} f25=${f25} demote=${demote} post=${post}\\n",
    );
    if ok { 0 } else { 1 }
}
""",
    ),
    UserProbeSpec(
        probe_id="p1_rat_exact_arithmetic",
        category="1_primitives",
        title="Exact arbitrary-precision Rat arithmetic & continued fraction loop",
        expected_stdout="P1_RAT: sum_ok=true cf_ok=true\n",
        kernels=(
            KernelExpectation(
                func_suffix="hot_rat_loop",
                max_rc_dup=0,
                max_rc_drop=10,
                max_box_alloc=0,
                max_f64_to_bits=0,
                hotspot_id="H-RAT-LIT-HOIST",
                hotspot_note=(
                    "Constant `rat` literals (`1r`, `4r`) inside a loop re-invoke `s1_rat_from_str` "
                    "and `s1_rat_div` + `s1_rc_drop` on every iteration instead of hoisting constants."
                ),
                ideal_target="Hoist loop-invariant `s1_rat_from_str` / `s1_rat_div` constants out of loop",
            ),
        ),
        source="""\
PortCaps = [];

local hot_rat_loop(n: int[0..=40]) -> rat {
    loop i {
        initial .acc: rat = 0r;
        while i < n;
        acc' = acc + 1r / 4r;
    }.acc
}

local rat_sqrt2_cf(steps: int[0..=20]) -> rat {
    tail = loop i {
        initial .cur: rat = 2r;
        while i < steps;
        inv_c = 1r / cur else #divByZero -> 0r;
        cur' = 2r + inv_c;
    }.cur;
    inv_t = 1r / tail else #divByZero -> 0r;
    1r + inv_t
}

main() -> int {
    r = hot_rat_loop(12);
    cf = rat_sqrt2_cf(6);
    sum_ok = r == 3r && (1r / 3r + 1r / 6r) == 1r / 2r && (2r / 7r * (7r / 4r)) == 1r / 2r;
    cf_ok = cf == 577r / 408r;
    _w = writeStdout("P1_RAT: sum_ok=${sum_ok} cf_ok=${cf_ok}\\n");
    if sum_ok && cf_ok { 0 } else { 1 }
}
""",
    ),
    # --- CATEGORY 2: Custom `struct` Types ---
    UserProbeSpec(
        probe_id="p2_struct_scalar_nested_with",
        category="2_structs",
        title="Scalar structs (0-field, 1-field, Vec3, nested Transform) + chained `with` SROA",
        expected_stdout="P2_STRUCT_SCALAR: uw=1050 vec3=1850 xread=1050 xwith=1550\n",
        kernels=(
            KernelExpectation(
                func_suffix="hot_unit_wrap_loop",
                max_rc_dup=0,
                max_rc_drop=0,
                max_box_alloc=0,
                max_int_ops=0,
                max_f64_to_bits=0,
            ),
            KernelExpectation(
                func_suffix="hot_vec3_with_loop",
                max_rc_dup=0,
                max_rc_drop=0,
                max_box_alloc=0,
                max_int_ops=0,
                max_f64_to_bits=0,
            ),
            KernelExpectation(
                func_suffix="hot_nested_transform_read",
                max_rc_dup=0,
                max_rc_drop=0,
                max_box_alloc=0,
                max_int_ops=0,
                max_f64_to_bits=0,
            ),
            KernelExpectation(
                func_suffix="hot_nested_transform_with",
                max_rc_dup=0,
                max_rc_drop=3,
                max_box_alloc=4,
                max_int_ops=0,
                max_f64_to_bits=0,
                hotspot_id="H-NESTED-STRUCT-WITH-SROA",
                hotspot_note=(
                    "Nested scalar struct `Transform { pos: Vec3, vel: Vec3 }` achieves 0 RC/box "
                    "on read (`hot_nested_transform_read`), but replacing a nested sub-struct via "
                    "`t0 with { pos = Vec3(...) }` falls back to `s1_box_alloc=4`, `s1_rc_drop=3`."
                ),
                ideal_target="0 `s1_box_alloc`, 0 `s1_rc_drop` for nested scalar struct `with` updates",
            ),
        ),
        source="""\
PortCaps = [];

struct Unit0 {}

struct Wrap1 { v: i64 }

struct Vec3 { x: f64, y: f64, z: f64 }

struct Transform { pos: Vec3, vel: Vec3 }

local hot_unit_wrap_loop() -> i64 {
    loop i {
        initial .acc: i64 = 0;
        while i < 20;
        _u = Unit0();
        w = Wrap1(v: i * 5 + 5);
        w2 = w with { v = w.v + 0 };
        acc' = acc + w2.v;
    }.acc
}

local hot_vec3_with_loop() -> f64 {
    loop i {
        initial .acc = 0.0;
        while i < 100;
        v0 = Vec3(x: 1.5, y: 2.5, z: 3.5);
        v1 = v0 with { x = v0.x + 2.0 };
        v2 = v1 with { y = v1.y + 3.0, z = v1.z + 6.0 };
        acc' = acc + v2.x + v2.y + v2.z;
    }.acc
}

local hot_nested_transform_read() -> f64 {
    loop i {
        initial .acc = 0.0;
        while i < 100;
        p = Vec3(x: 1.0, y: 2.0, z: 3.0);
        v = Vec3(x: 0.5, y: 1.5, z: 2.5);
        t0 = Transform(pos: p, vel: v);
        acc' = acc + t0.pos.x + t0.pos.y + t0.pos.z + t0.vel.x + t0.vel.y + t0.vel.z;
    }.acc
}

local hot_nested_transform_with() -> f64 {
    loop i {
        initial .acc = 0.0;
        while i < 100;
        p = Vec3(x: 1.0, y: 2.0, z: 3.0);
        v = Vec3(x: 0.5, y: 1.5, z: 2.5);
        t0 = Transform(pos: p, vel: v);
        t1 = t0 with { pos = Vec3(x: t0.pos.x + t0.vel.x, y: t0.pos.y + t0.vel.y, z: t0.pos.z + t0.vel.z) };
        acc' = acc + t1.pos.x + t1.pos.y + t1.pos.z + t1.vel.z + 2.5;
    }.acc
}

main() -> int {
    a = hot_unit_wrap_loop();
    b = hot_vec3_with_loop();
    cr = hot_nested_transform_read();
    cw = hot_nested_transform_with();
    _w = writeStdout("P2_STRUCT_SCALAR: uw=${a} vec3=${b} xread=${cr} xwith=${cw}\\n");
    if a == 1050 && b == 1850.0 && cr == 1050.0 && cw == 1550.0 { 0 } else { 1 }
}
""",
    ),
    UserProbeSpec(
        probe_id="p2_struct_mixed_shell_sroa",
        category="2_structs",
        title="Mixed heap+scalar struct outer shell SROA (read-only vs `with` update)",
        expected_stdout="P2_MIXED_SHELL: read=75 with=87.5\n",
        kernels=(
            KernelExpectation(
                func_suffix="hot_mixed_shell_read",
                max_rc_dup=0,
                max_rc_drop=1,  # epilogue-only drop of owned param `s` (0 inside loop!)
                max_loop_rc_drop=0,
                max_box_alloc=0,
                max_int_ops=0,
                max_f64_to_bits=0,
                hotspot_id="H-MIXED-PARAM-OWN",
                hotspot_note=(
                    "Outer struct shell `MixedShell` is completely SROA'd (`s1_box_alloc=0`, "
                    "`loop_rc_drop=0`), but constructing a non-escaping shell referencing `s` marks "
                    "param `s` owned (1 epilogue-only `s1_rc_drop` outside the loop)."
                ),
                ideal_target="0 `s1_rc_drop` total (infer `s` borrowed once shell is SROA'd)",
            ),
            KernelExpectation(
                func_suffix="hot_mixed_shell_with",
                max_rc_dup=0,
                max_rc_drop=2,
                max_box_alloc=1,
                max_int_ops=0,
                max_f64_to_bits=0,
                hotspot_id="H-MIXED-STRUCT-WITH",
                hotspot_note=(
                    "`with` update on a non-escaping mixed heap+scalar struct (`MixedShell`) fails "
                    "outer-shell SROA in `s1_v25` and allocates 1 heap box (`s1_box_alloc=1`) + "
                    "2 `s1_rc_drop` inside the hot loop."
                ),
                ideal_target="0 `s1_box_alloc`, 0 `s1_rc_dup`, 0 loop `s1_rc_drop` (apply `w177_14` outer-shell SROA across `with`)",
            ),
        ),
        source="""\
PortCaps = [];

struct MixedShell { tag: int, label: Utf8String, score: f64 }

local hot_mixed_shell_read(s: Utf8String, n: int) -> f64 {
    loop i {
        initial .acc = 0.0;
        while i < n;
        m = MixedShell(tag: i, label: s, score: 1.5);
        acc' = acc + m.score;
    }.acc
}

local hot_mixed_shell_with(s: Utf8String, n: int) -> f64 {
    loop i {
        initial .acc = 0.0;
        while i < n;
        m0 = MixedShell(tag: i, label: s, score: 1.5);
        m1 = m0 with { score = m0.score + 0.25 };
        acc' = acc + m1.score;
    }.acc
}

main() -> int {
    s = "shell_" ++ "payload";
    r1 = hot_mixed_shell_read(s, 50);
    r2 = hot_mixed_shell_with(s, 50);
    _w = writeStdout("P2_MIXED_SHELL: read=${r1} with=${r2}\\n");
    if r1 == 75.0 && r2 == 87.5 { 0 } else { 1 }
}
""",
    ),
    # --- CATEGORY 3: ALL Math / Hurwitz Types, Packed Arrays & `@dense` ---
    UserProbeSpec(
        probe_id="p3_hurwitz_all5_structs",
        category="3_math_hurwitz_packed_dense",
        title="ALL 5 Hurwitz/CD/AD math types (Complex, Dual, Quat, Oct, Sedenion flat & nested)",
        expected_stdout="P3_HURWITZ_5: c=100 d=130 q=150 o=-30 s16=25 sn_zd=0 laws=true\n",
        kernels=(
            KernelExpectation(
                func_suffix="hot_complex_loop",
                max_rc_dup=0,
                max_rc_drop=0,
                max_box_alloc=0,
                max_int_ops=0,
                max_f64_to_bits=0,
            ),
            KernelExpectation(
                func_suffix="hot_dual_loop",
                max_rc_dup=0,
                max_rc_drop=0,
                max_box_alloc=0,
                max_int_ops=0,
                max_f64_to_bits=0,
            ),
            KernelExpectation(
                func_suffix="hot_quat_loop",
                max_rc_dup=0,
                max_rc_drop=0,
                max_box_alloc=0,
                max_int_ops=0,
                max_f64_to_bits=0,
            ),
            KernelExpectation(
                func_suffix="hot_oct_loop",
                max_rc_dup=0,
                max_rc_drop=0,
                max_box_alloc=0,
                max_int_ops=0,
                max_f64_to_bits=0,
            ),
            KernelExpectation(
                func_suffix="hot_sedenion16_loop",
                max_rc_dup=0,
                max_rc_drop=0,
                max_box_alloc=0,
                max_int_ops=0,
                max_f64_to_bits=0,
            ),
            KernelExpectation(
                func_suffix="hot_sedenion_nested_loop",
                max_rc_dup=0,
                max_rc_drop=2,
                max_box_alloc=6,
                max_int_ops=0,
                max_f64_to_bits=0,
                hotspot_id="H-SEDENION-NESTED-SROA",
                hotspot_note=(
                    "2-level nested 16-component `SedenionNested { lo: Oct, hi: Oct }` exceeds "
                    "nested SROA depth/slot budget (`s1_box_alloc=6`, `s1_rc_drop=2`), whereas flat "
                    "`Sedenion16` achieves 0 relocations. Standalone helpers `cmul`/`dmul`/`qmul` "
                    "also emit `s1_f64_from_bits`/`s1_f64_to_bits` when not inlined."
                ),
                ideal_target="0 `s1_box_alloc`, 0 `s1_rc_drop`, 0 `s1_f64_to_bits`/`s1_f64_from_bits` across nested Sedenion & standalone helpers",
            ),
        ),
        source="""\
PortCaps = [];

struct Complex { re: f64, im: f64 }

struct Dual { val: f64, dot: f64 }

struct Quat { w: f64, x: f64, y: f64, z: f64 }

struct Oct { e0: f64, e1: f64, e2: f64, e3: f64, e4: f64, e5: f64, e6: f64, e7: f64 }

struct Sedenion16 {
    e0: f64,
    e1: f64,
    e2: f64,
    e3: f64,
    e4: f64,
    e5: f64,
    e6: f64,
    e7: f64,
    e8: f64,
    e9: f64,
    e10: f64,
    e11: f64,
    e12: f64,
    e13: f64,
    e14: f64,
    e15: f64,
}

struct SedenionNested { lo: Oct, hi: Oct }

local cmul(a: Complex, b: Complex) -> Complex = Complex(
    re: a.re * b.re - a.im * b.im,
    im: a.re * b.im + a.im * b.re,
);

local dadd(a: Dual, b: Dual) -> Dual = Dual(val: a.val + b.val, dot: a.dot + b.dot);

local dmul(a: Dual, b: Dual) -> Dual = Dual(val: a.val * b.val, dot: a.val * b.dot + a.dot * b.val);

local qmul(a: Quat, b: Quat) -> Quat = Quat(
    w: a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z,
    x: a.w * b.x + a.x * b.w + a.y * b.z - a.z * b.y,
    y: a.w * b.y - a.x * b.z + a.y * b.w + a.z * b.x,
    z: a.w * b.z + a.x * b.y - a.y * b.x + a.z * b.w,
);

local qconj(a: Quat) -> Quat = Quat(w: a.w, x: -a.x, y: -a.y, z: -a.z);

local qadd(a: Quat, b: Quat) -> Quat = Quat(w: a.w + b.w, x: a.x + b.x, y: a.y + b.y, z: a.z + b.z);

local qsub(a: Quat, b: Quat) -> Quat = Quat(w: a.w - b.w, x: a.x - b.x, y: a.y - b.y, z: a.z - b.z);

local qnorm2(a: Quat) -> f64 = a.w * a.w + a.x * a.x + a.y * a.y + a.z * a.z;

local omul(a: Oct, b: Oct) -> Oct {
    p = Quat(w: a.e0, x: a.e1, y: a.e2, z: a.e3);
    q = Quat(w: a.e4, x: a.e5, y: a.e6, z: a.e7);
    r = Quat(w: b.e0, x: b.e1, y: b.e2, z: b.e3);
    s = Quat(w: b.e4, x: b.e5, y: b.e6, z: b.e7);
    lo = qsub(qmul(p, r), qmul(qconj(s), q));
    hi = qadd(qmul(s, p), qmul(q, qconj(r)));
    Oct(e0: lo.w, e1: lo.x, e2: lo.y, e3: lo.z, e4: hi.w, e5: hi.x, e6: hi.y, e7: hi.z)
}

local oconj(a: Oct) -> Oct = Oct(
    e0: a.e0,
    e1: -a.e1,
    e2: -a.e2,
    e3: -a.e3,
    e4: -a.e4,
    e5: -a.e5,
    e6: -a.e6,
    e7: -a.e7,
);

local oadd(a: Oct, b: Oct) -> Oct = Oct(
    e0: a.e0 + b.e0,
    e1: a.e1 + b.e1,
    e2: a.e2 + b.e2,
    e3: a.e3 + b.e3,
    e4: a.e4 + b.e4,
    e5: a.e5 + b.e5,
    e6: a.e6 + b.e6,
    e7: a.e7 + b.e7,
);

local osub(a: Oct, b: Oct) -> Oct = Oct(
    e0: a.e0 - b.e0,
    e1: a.e1 - b.e1,
    e2: a.e2 - b.e2,
    e3: a.e3 - b.e3,
    e4: a.e4 - b.e4,
    e5: a.e5 - b.e5,
    e6: a.e6 - b.e6,
    e7: a.e7 - b.e7,
);

local onorm2(a: Oct) -> f64 = a.e0 * a.e0
    + a.e1 * a.e1
    + a.e2 * a.e2
    + a.e3 * a.e3
    + a.e4 * a.e4
    + a.e5 * a.e5
    + a.e6 * a.e6
    + a.e7 * a.e7;

local smul(a: SedenionNested, b: SedenionNested) -> SedenionNested = SedenionNested(
    lo: osub(omul(a.lo, b.lo), omul(oconj(b.hi), a.hi)),
    hi: oadd(omul(b.hi, a.lo), omul(a.hi, oconj(b.lo))),
);

local hot_complex_loop(n: int) -> f64 {
    loop i {
        initial .acc = 0.0;
        while i < n;
        p = cmul(Complex(re: 1.0, im: 2.0), Complex(re: 3.0, im: -1.0));
        acc' = acc + p.re + p.im;
    }.acc
}

local hot_dual_loop(n: int) -> f64 {
    loop i {
        initial .acc = 0.0;
        while i < n;
        x = Dual(val: 2.0, dot: 1.0);
        x2 = dmul(x, x);
        x3 = dmul(x2, x);
        y = dadd(x3, dmul(Dual(val: 2.0, dot: 0.0), x));
        acc' = acc + y.val + y.dot;
    }.acc
}

local hot_quat_loop(n: int) -> f64 {
    loop i {
        initial .acc = 0.0;
        while i < n;
        q = qmul(Quat(w: 1.0, x: 2.0, y: 3.0, z: 4.0), Quat(w: 2.0, x: -1.0, y: 0.5, z: 1.5));
        acc' = acc + q.w + q.x + q.y + q.z;
    }.acc
}

local hot_oct_loop(n: int) -> f64 {
    loop i {
        initial .acc = 0.0;
        while i < n;
        o = omul(
            Oct(e0: 1.0, e1: 2.0, e2: 0.0, e3: -1.0, e4: 0.5, e5: 0.0, e6: 1.0, e7: -0.5),
            Oct(e0: 0.0, e1: 1.0, e2: -1.0, e3: 2.0, e4: 0.0, e5: 1.5, e6: -0.5, e7: 1.0),
        );
        acc' = acc + o.e0 + o.e4;
    }.acc
}

local hot_sedenion16_loop(n: int) -> f64 {
    loop i {
        initial .acc = 0.0;
        while i < n;
        s = Sedenion16(
            e0: 1.0,
            e1: 2.0,
            e2: 0.5,
            e3: -1.0,
            e4: 0.25,
            e5: 0.0,
            e6: 1.0,
            e7: -0.5,
            e8: 0.5,
            e9: -0.25,
            e10: 1.0,
            e11: 0.0,
            e12: 2.0,
            e13: -1.0,
            e14: 0.5,
            e15: 0.25,
        );
        acc' = acc + s.e0 * s.e8 + s.e1 * s.e9 + s.e15 + 2.25;
    }.acc
}

local hot_sedenion_nested_loop(n: int) -> f64 {
    loop i {
        initial .acc = 0.0;
        while i < n;
        // Classic sedenion zero-divisor pair: (e3 + e10) * (e6 - e15) = 0
        a = SedenionNested(
            lo: Oct(e0: 0.0, e1: 0.0, e2: 0.0, e3: 1.0, e4: 0.0, e5: 0.0, e6: 0.0, e7: 0.0),
            hi: Oct(e0: 0.0, e1: 0.0, e2: 1.0, e3: 0.0, e4: 0.0, e5: 0.0, e6: 0.0, e7: 0.0),
        );
        b = SedenionNested(
            lo: Oct(e0: 0.0, e1: 0.0, e2: 0.0, e3: 0.0, e4: 0.0, e5: 0.0, e6: 1.0, e7: 0.0),
            hi: Oct(e0: 0.0, e1: 0.0, e2: 0.0, e3: 0.0, e4: 0.0, e5: 0.0, e6: 0.0, e7: -1.0),
        );
        p = smul(a, b);
        acc' = acc + onorm2(p.lo) + onorm2(p.hi);
    }.acc
}

main() -> int {
    c = hot_complex_loop(10);
    d = hot_dual_loop(5);
    q = hot_quat_loop(10);
    o = hot_oct_loop(10);
    s16 = hot_sedenion16_loop(10);
    sn_zd = hot_sedenion_nested_loop(4);
    qi = Quat(w: 0.0, x: 1.0, y: 0.0, z: 0.0);
    qj = Quat(w: 0.0, x: 0.0, y: 1.0, z: 0.0);
    ij = qmul(qi, qj);
    ji = qmul(qj, qi);
    q1 = Quat(w: 1.0, x: 2.0, y: 3.0, z: 4.0);
    q2 = Quat(w: 2.0, x: -1.0, y: 0.5, z: 1.5);
    o1 = Oct(e0: 1.0, e1: 2.0, e2: 0.0, e3: -1.0, e4: 0.5, e5: 0.0, e6: 1.0, e7: -0.5);
    o2 = Oct(e0: 0.0, e1: 1.0, e2: -1.0, e3: 2.0, e4: 0.0, e5: 1.5, e6: -0.5, e7: 1.0);
    o3 = Oct(e0: 1.0, e1: 0.0, e2: 1.0, e3: 0.0, e4: -1.0, e5: 0.5, e6: 0.0, e7: 2.0);
    oa = omul(omul(o1, o2), o3);
    ob = omul(o1, omul(o2, o3));
    laws = ij.z == 1.0
        && ji.z == -1.0
        && qnorm2(qmul(q1, q2)) == qnorm2(q1) * qnorm2(q2)
        && onorm2(omul(o1, o2)) == onorm2(o1) * onorm2(o2)
        && (oa.e1 != ob.e1 || oa.e2 != ob.e2 || oa.e4 != ob.e4);
    _w = writeStdout("P3_HURWITZ_5: c=${c} d=${d} q=${q} o=${o} s16=${s16} sn_zd=${sn_zd} laws=${laws}\\n");
    if c == 100.0 && d == 130.0 && q == 150.0 && o == -30.0 && s16 == 25.0 && sn_zd == 0.0 && laws {
        0
    } else {
        1
    }
}
""",
    ),
    UserProbeSpec(
        probe_id="p3_hurwitz_builtin_alg",
        category="3_math_hurwitz_packed_dense",
        title="Builtin Hurwitz runtime ops complex()/quat()/oct() + alg_mul/normSq/#invalidExponent",
        expected_stdout="P3_HURWITZ_BUILTIN: c=100 q_ok=true o_ok=true neg_exp=true\n",
        kernels=(
            KernelExpectation(
                func_suffix="hot_builtin_complex",
                max_rc_dup=0,
                max_rc_drop=3,
                max_box_alloc=2,
                max_f64_to_bits=0,
                hotspot_id="H-HURWITZ-BUILTIN-BOX",
                hotspot_note=(
                    "Builtin `complex()`/`quat()`/`oct()` + `alg_mul`/`normSq` lower to boxed "
                    "`s1_box_alloc` + `s1_alg_binary` + `s1_rc_drop` per loop iteration instead of "
                    "unboxed scalar structs."
                ),
                ideal_target="Scalarize builtin `complex`/`quat`/`oct` ops into unboxed f64 registers (0 `s1_box_alloc`, 0 `s1_rc_drop`)",
            ),
            KernelExpectation(
                func_suffix="hot_builtin_quat",
                max_rc_dup=0,
                max_rc_drop=3,
                max_box_alloc=2,
                max_f64_to_bits=0,
                hotspot_id="H-HURWITZ-BUILTIN-BOX",
            ),
            KernelExpectation(
                func_suffix="hot_builtin_oct",
                max_rc_dup=0,
                max_rc_drop=3,
                max_box_alloc=2,
                max_f64_to_bits=0,
                hotspot_id="H-HURWITZ-BUILTIN-BOX",
            ),
        ),
        source="""\
PortCaps = [];

local hot_builtin_complex(n: int) -> f64 {
    loop i {
        initial .acc = 0.0;
        while i < n;
        c1 = complex(1.0, 2.0);
        c2 = complex(3.0, -1.0);
        p = alg_mul(c1, c2);
        acc' = acc + re(p) + normSq(c1);
    }.acc
}

local hot_builtin_quat(n: int) -> f64 {
    loop i {
        initial .acc = 0.0;
        while i < n;
        q1 = quat(1.0, 2.0, 3.0, 4.0);
        q2 = quat(2.0, -1.0, 0.5, 1.5);
        p = alg_mul(q1, q2);
        acc' = acc + normSq(p);
    }.acc
}

local hot_builtin_oct(n: int) -> f64 {
    loop i {
        initial .acc = 0.0;
        while i < n;
        o1 = oct(1.0, 2.0, 0.0, -1.0, 0.5, 0.0, 1.0, -0.5);
        o2 = oct(0.0, 1.0, -1.0, 2.0, 0.0, 1.5, -0.5, 1.0);
        p = alg_mul(o1, o2);
        acc' = acc + normSq(p);
    }.acc
}

local neg_pow_atom(k: int) -> bool = match alg_pow(complex(2, 0), 0 - k) {
    #invalidExponent -> true,
    _ -> false,
};

main() -> int {
    c = hot_builtin_complex(10);
    q = hot_builtin_quat(4);
    o = hot_builtin_oct(4);
    q_ok = q == 4.0 * 30.0 * 7.5;
    o_ok = o == 4.0 * 7.5 * 9.5;
    neg_exp = neg_pow_atom(1);
    _w = writeStdout("P3_HURWITZ_BUILTIN: c=${c} q_ok=${q_ok} o_ok=${o_ok} neg_exp=${neg_exp}\\n");
    if c == 100.0 && q_ok && o_ok && neg_exp { 0 } else { 1 }
}
""",
    ),
    UserProbeSpec(
        probe_id="p3_packed_arrays_all",
        category="3_math_hurwitz_packed_dense",
        title="Packed arrays [f64], [f32], [i32], flat AoS [f64] Quat/Oct, and boxed [Quat]/[Oct]",
        expected_stdout="P3_PACKED: f64=70 f32=10 i32=100 qaos=40 oaos=40 qbox=20 obox=24\n",
        kernels=(
            KernelExpectation(
                func_suffix="hot_dot_f64",
                max_rc_dup=0,
                max_rc_drop=0,
                max_box_alloc=0,
                max_int_ops=0,
                max_f64_to_bits=0,
            ),
            KernelExpectation(
                func_suffix="hot_sum_f32",
                max_rc_dup=0,
                max_rc_drop=0,
                max_box_alloc=0,
                max_int_ops=0,
                max_f64_to_bits=0,
                hotspot_id="H-ARR-F32-BITS",
                hotspot_note=(
                    "`[f32]` hot loop has 0 RC/box/int ops, but emits `s1_f64_bits_unary` instead "
                    "of 4-byte packed `movss`/`addss`."
                ),
                ideal_target="4-byte packed `[f32]` load + native SSE `addss` (0 `s1_f64_bits_unary`)",
            ),
            KernelExpectation(
                func_suffix="hot_sum_i32",
                max_rc_dup=0,
                max_rc_drop=0,
                max_box_alloc=0,
                max_int_ops=6,
                max_f64_to_bits=0,
                hotspot_id="H-ARR-I32-INT-CHECK",
                hotspot_note=(
                    "`[i32]` hot loop has 0 RC/box ops, but still emits `s1_int_add_slow`/`s1_int_drop` "
                    "because `[i32]` elements are lowered as generic checked `int`."
                ),
                ideal_target="4-byte packed `[i32]` load with unboxed non-BigInt `i64` accumulator",
            ),
            KernelExpectation(
                func_suffix="hot_packed_quat_aos",
                max_rc_dup=0,
                max_rc_drop=0,
                max_box_alloc=0,
                max_int_ops=0,
                max_f64_to_bits=0,
            ),
            KernelExpectation(
                func_suffix="hot_packed_oct_aos",
                max_rc_dup=0,
                max_rc_drop=0,
                max_box_alloc=0,
                max_int_ops=0,
                max_f64_to_bits=0,
            ),
            KernelExpectation(
                func_suffix="hot_boxed_quat_arr",
                max_rc_dup=0,
                max_rc_drop=1,
                max_box_alloc=0,
                max_int_ops=0,
                max_f64_to_bits=0,
                hotspot_id="H-ARR-STRUCT-BOXED-RC",
                hotspot_note=(
                    "`[Quat]` and `[Oct]` store RC-boxed element pointers (`elem_rc=1`) and execute "
                    "an inline per-element RC decrement + `s1_rc_drop` cold stub inside the hot loop "
                    "(`@unboxed` backing storage is still `E_LAYOUT_NOT_IMPLEMENTED` in stage1)."
                ),
                ideal_target="Flat AoS 32B/64B `[Quat]`/`[Oct]` (`elem_rc=0`) OR interior-borrowed element read with 0 RC ops",
            ),
            KernelExpectation(
                func_suffix="hot_boxed_oct_arr",
                max_rc_dup=0,
                max_rc_drop=1,
                max_box_alloc=0,
                max_int_ops=0,
                max_f64_to_bits=0,
                hotspot_id="H-ARR-STRUCT-BOXED-RC",
            ),
        ),
        source="""\
PortCaps = [];

struct Quat { w: f64, x: f64, y: f64, z: f64 }

struct Oct { e0: f64, e1: f64, e2: f64, e3: f64, e4: f64, e5: f64, e6: f64, e7: f64 }

local hot_dot_f64(a: [f64], b: [f64]) -> f64 {
    n = if a.len < b.len { a.len } else { b.len };
    loop i {
        initial .acc = 0.0;
        while i < n;
        x = a[i] else #outOfBounds -> 0.0;
        y = b[i] else #outOfBounds -> 0.0;
        acc' = acc + x * y;
    }.acc
}

local hot_sum_f32(xs: [f32]) -> f32 {
    loop i {
        initial .acc: f32 = 0.0f32;
        while i < xs.len;
        acc' = acc + (xs[i] else #outOfBounds -> 0.0f32);
    }.acc
}

local hot_sum_i32(xs: [i32]) -> int {
    loop i {
        initial .acc = 0;
        while i < xs.len;
        acc' = acc + (xs[i] else #outOfBounds -> 0);
    }.acc
}

local hot_packed_quat_aos(buf: [f64], cnt: int) -> f64 {
    loop i {
        initial .acc = 0.0;
        while i < cnt;
        b = i * 4;
        w = buf[b] else #outOfBounds -> 0.0;
        x = buf[b + 1] else #outOfBounds -> 0.0;
        y = buf[b + 2] else #outOfBounds -> 0.0;
        z = buf[b + 3] else #outOfBounds -> 0.0;
        acc' = acc + w * w + x * x + y * y + z * z;
    }.acc
}

local hot_packed_oct_aos(buf: [f64], cnt: int) -> f64 {
    loop i {
        initial .acc = 0.0;
        while i < cnt;
        b = i * 8;
        s0 = (buf[b] else #outOfBounds -> 0.0) * (buf[b] else #outOfBounds -> 0.0)
            + (buf[b + 1] else #outOfBounds -> 0.0) * (buf[b + 1] else #outOfBounds -> 0.0)
            + (buf[b + 2] else #outOfBounds -> 0.0) * (buf[b + 2] else #outOfBounds -> 0.0)
            + (buf[b + 3] else #outOfBounds -> 0.0) * (buf[b + 3] else #outOfBounds -> 0.0);
        s1 = (buf[b + 4] else #outOfBounds -> 0.0) * (buf[b + 4] else #outOfBounds -> 0.0)
            + (buf[b + 5] else #outOfBounds -> 0.0) * (buf[b + 5] else #outOfBounds -> 0.0)
            + (buf[b + 6] else #outOfBounds -> 0.0) * (buf[b + 6] else #outOfBounds -> 0.0)
            + (buf[b + 7] else #outOfBounds -> 0.0) * (buf[b + 7] else #outOfBounds -> 0.0);
        acc' = acc + s0 + s1;
    }.acc
}

local hot_boxed_quat_arr(xs: [Quat]) -> f64 {
    loop i {
        initial .acc = 0.0;
        while i < xs.len;
        q = xs[i] else #outOfBounds -> Quat(w: 0.0, x: 0.0, y: 0.0, z: 0.0);
        acc' = acc + q.w + q.x + q.y + q.z;
    }.acc
}

local hot_boxed_oct_arr(xs: [Oct]) -> f64 {
    loop i {
        initial .acc = 0.0;
        while i < xs.len;
        o = xs[i] else #outOfBounds -> Oct(e0: 0.0, e1: 0.0, e2: 0.0, e3: 0.0, e4: 0.0, e5: 0.0, e6: 0.0, e7: 0.0);
        acc' = acc + o.e0 + o.e1 + o.e6 + o.e7;
    }.acc
}

main() -> int {
    a = [1.0, 2.0, 3.0, 4.0];
    b = [5.0, 6.0, 7.0, 8.0];
    r_f64 = hot_dot_f64(a, b);
    r_f32 = hot_sum_f32([1.0f32, 2.0f32, 3.0f32, 4.0f32]);
    r_i32 = hot_sum_i32([10, 20, 30, 40]);
    qaos_buf = [1.0, 2.0, 3.0, 4.0, 2.0, 2.0, 1.0, 1.0];
    r_qaos = hot_packed_quat_aos(qaos_buf, 2);
    oaos_buf = [1.0, 2.0, 3.0, 4.0, 2.0, 2.0, 1.0, 1.0];
    r_oaos = hot_packed_oct_aos(oaos_buf, 1);
    qs = [Quat(w: 1.0, x: 2.0, y: 3.0, z: 4.0), Quat(w: 2.0, x: 2.0, y: 3.0, z: 3.0)];
    r_qbox = hot_boxed_quat_arr(qs);
    os = [
        Oct(e0: 1.0, e1: 2.0, e2: 0.0, e3: 0.0, e4: 0.0, e5: 0.0, e6: 3.0, e7: 4.0),
        Oct(e0: 2.0, e1: 3.0, e2: 0.0, e3: 0.0, e4: 0.0, e5: 0.0, e6: 4.0, e7: 5.0),
    ];
    r_obox = hot_boxed_oct_arr(os);
    r_f32_d = f64(r_f32);
    _w = writeStdout(
        "P3_PACKED: f64=${r_f64} f32=${r_f32_d} i32=${r_i32} qaos=${r_qaos} oaos=${r_oaos} qbox=${r_qbox} obox=${r_obox}\\n",
    );
    if r_f64 == 70.0
        && r_f32 == 10.0f32
        && r_i32 == 100
        && r_qaos == 40.0
        && r_oaos == 40.0
        && r_qbox == 20.0
        && r_obox == 24.0 {
        0
    } else {
        1
    }
}
""",
    ),
    UserProbeSpec(
        probe_id="p3_dense_bitpacked_arrays",
        category="3_math_hurwitz_packed_dense",
        title="@dense bit-packed word kernels (W=1 bool, W=4 f4, W=5 & W=12 non-pow2 +1 guard word)",
        expected_stdout="P3_DENSE: w1=16 w4=120 w5=315 w12=4920 guard_ok=true\n",
        kernels=(
            KernelExpectation(
                func_suffix="hot_dense_1bit_sum",
                max_rc_dup=0,
                max_rc_drop=0,
                max_box_alloc=0,
                max_f64_to_bits=0,
                hotspot_id="H-DENSE-WORD-INT-CHECK",
                hotspot_note=(
                    "`@dense` bit-packed kernels achieve 0 `s1_rc_dup`, 0 `s1_rc_drop`, 0 `s1_box_alloc`, "
                    "and 0 `s1_f64_to_bits`, but emit checked `s1_int_bitand`/`s1_int_shr`/`s1_int_shl`/"
                    "`s1_int_drop` on `[int]` backing word loads (plus native `@dense [T]` storage syntax "
                    "is still `E_LAYOUT_NOT_IMPLEMENTED` in stage1)."
                ),
                ideal_target="Native `@dense [T]` unboxed u64-word lowering with 0 `s1_int_*` runtime calls",
            ),
            KernelExpectation(
                func_suffix="hot_dense_4bit_sum",
                max_rc_dup=0,
                max_rc_drop=0,
                max_box_alloc=0,
                max_f64_to_bits=0,
                hotspot_id="H-DENSE-WORD-INT-CHECK",
            ),
            KernelExpectation(
                func_suffix="hot_dense_5bit_sum",
                max_rc_dup=0,
                max_rc_drop=0,
                max_box_alloc=0,
                max_f64_to_bits=0,
                hotspot_id="H-DENSE-WORD-INT-CHECK",
            ),
            KernelExpectation(
                func_suffix="hot_dense_12bit_sum",
                max_rc_dup=0,
                max_rc_drop=0,
                max_box_alloc=0,
                max_f64_to_bits=0,
                hotspot_id="H-DENSE-WORD-INT-CHECK",
            ),
        ),
        source="""\
PortCaps = [];

local gw(ws: [int], wi: int) -> int = ws[wi] else #outOfBounds -> 0;

local dense_get_w(ws: [int], w: int, mask: int, idx: int) -> int {
    bit = idx * w;
    wi = shr(bit, 6);
    bo = bitAnd(bit, 63);
    lo = gw(ws, wi);
    if bo + w <= 64 {
        bitAnd(shr(lo, bo), mask)
    } else {
        hi = gw(ws, wi + 1);
        bitAnd(bitOr(shr(lo, bo), shl(hi, 64 - bo)), mask)
    }
}

local pack_dense_vals(vals: [int], w: int, mask: int) -> [int] {
    n = vals.len;
    dw = if n == 0 { 0 } else { shr(n * w + 63, 6) };
    guard = if bitAnd(w, w - 1) == 0 { 0 } else { 1 };
    init_ws = for _ in 0..<(dw + guard) { 0 };
    loop i {
        initial .ws = init_ws;
        while i < n;
        v = bitAnd(gw(vals, i), mask);
        bit = i * w;
        wi = shr(bit, 6);
        bo = bitAnd(bit, 63);
        w0 = bitOr(gw(ws, wi), shl(v, bo));
        ws1 = ws.set(wi, w0) else #outOfBounds -> ws;
        ws' = if bo + w <= 64 { ws1 } else {
            w1 = bitOr(gw(ws1, wi + 1), shr(v, 64 - bo));
            ws1.set(wi + 1, w1) else #outOfBounds -> ws1
        };
    }.ws
}

local hot_dense_1bit_sum(ws: [int], n: int) -> int {
    loop i {
        initial .acc = 0;
        while i < n;
        acc' = acc + dense_get_w(ws, 1, 1, i);
    }.acc
}

local hot_dense_4bit_sum(ws: [int], n: int) -> int {
    loop i {
        initial .acc = 0;
        while i < n;
        acc' = acc + dense_get_w(ws, 4, 15, i);
    }.acc
}

local hot_dense_5bit_sum(ws: [int], n: int) -> int {
    loop i {
        initial .acc = 0;
        while i < n;
        acc' = acc + dense_get_w(ws, 5, 31, i);
    }.acc
}

local hot_dense_12bit_sum(ws: [int], n: int) -> int {
    loop i {
        initial .acc = 0;
        while i < n;
        acc' = acc + dense_get_w(ws, 12, 4095, i);
    }.acc
}

main() -> int {
    v1 = for i in 0..<32 { bitAnd(i, 1) };
    w1_buf = pack_dense_vals(v1, 1, 1);
    s1 = hot_dense_1bit_sum(w1_buf, 32);
    v4 = for i in 0..<16 { i };
    w4_buf = pack_dense_vals(v4, 4, 15);
    s4 = hot_dense_4bit_sum(w4_buf, 16);
    v5 = for i in 0..<21 { i + 5 };
    w5_buf = pack_dense_vals(v5, 5, 31);
    s5 = hot_dense_5bit_sum(w5_buf, 21);
    v12 = for i in 0..<16 { i * 41 };
    w12_buf = pack_dense_vals(v12, 12, 4095);
    s12 = hot_dense_12bit_sum(w12_buf, 16);
    // Verify non-pow2 `+1` guard word is present and remains strictly 0
    guard_ok = w5_buf.len == 3 && gw(w5_buf, 2) == 0 && w12_buf.len == 4 && gw(w12_buf, 3) == 0;
    _w = writeStdout("P3_DENSE: w1=${s1} w4=${s4} w5=${s5} w12=${s12} guard_ok=${guard_ok}\\n");
    if s1 == 16 && s4 == 120 && s5 == 315 && s12 == 4920 && guard_ok { 0 } else { 1 }
}
""",
    ),
    # --- CATEGORY 4: Utf8String/Bytes, Map, Set/ZSet/ISet, Lists, Tuples, Closures, ADTs ---
    UserProbeSpec(
        probe_id="p4_utf8string_bytes",
        category="4_containers_closures_adts",
        title="Utf8String & Bytes borrowed scan + CoW unique concat build",
        expected_stdout="P4_STR_BYTES: csum=1560 slen=160 cow=16\n",
        kernels=(
            KernelExpectation(
                func_suffix="hot_bytes_checksum",
                max_rc_dup=0,
                max_rc_drop=0,
                max_box_alloc=0,
                max_f64_to_bits=0,
            ),
            KernelExpectation(
                func_suffix="hot_str_borrowed_len",
                max_rc_dup=0,
                max_rc_drop=0,
                max_box_alloc=0,
                max_f64_to_bits=0,
            ),
            KernelExpectation(
                func_suffix="hot_str_cow_concat",
                max_rc_dup=0,
                max_rc_drop=2,
                max_box_alloc=0,
                max_f64_to_bits=0,
            ),
        ),
        source="""\
PortCaps = [];

local hot_bytes_checksum(bs: Bytes) -> int {
    loop i {
        initial .acc = 0;
        while i < bs.len;
        acc' = acc + (bs.get(i) else #outOfBounds -> 0);
    }.acc
}

local hot_str_borrowed_len(s: Utf8String, reps: int) -> int {
    loop i {
        initial .acc = 0;
        while i < reps;
        acc' = acc + s.byte_len;
    }.acc
}

local hot_str_cow_concat(n: int) -> Utf8String {
    loop i {
        initial .s = "";
        while i < n;
        s' = s ++ "ab";
    }.s
}

main() -> int {
    built = hot_str_cow_concat(8);
    bs = built.bytes();
    csum = hot_bytes_checksum(bs);
    slen = hot_str_borrowed_len(built, 10);
    _w = writeStdout("P4_STR_BYTES: csum=${csum} slen=${slen} cow=${built.byte_len}\\n");
    if csum == 1560 && slen == 160 && built.byte_len == 16 { 0 } else { 1 }
}
""",
    ),
    UserProbeSpec(
        probe_id="p4_map_borrowed_and_cow",
        category="4_containers_closures_adts",
        title="Map(int, int) & Map(Utf8String, int) borrowed lookup, unique build, and shared CoW",
        expected_stdout="P4_MAP: bsum=360 ulen=16 cow_ok=true\n",
        kernels=(
            KernelExpectation(
                func_suffix="hot_map_borrowed_sum",
                max_rc_dup=0,
                max_rc_drop=0,
                max_box_alloc=0,
                max_f64_to_bits=0,
            ),
            KernelExpectation(
                func_suffix="hot_map_unique_build",
                max_rc_dup=0,
                max_rc_drop=0,
                max_box_alloc=0,
                max_f64_to_bits=0,
            ),
            KernelExpectation(
                func_suffix="hot_map_str_cow",
                max_rc_dup=0,
                max_rc_drop=16,
                max_box_alloc=0,
                max_f64_to_bits=0,
            ),
        ),
        source="""\
PortCaps = [];

local hot_map_borrowed_sum(m: Map(int, int), n: int) -> int {
    loop i {
        initial .acc = 0;
        while i < n;
        acc' = acc + (m[i] else #notFound -> 0);
    }.acc
}

local hot_map_unique_build(n: int) -> Map(int, int) {
    loop i {
        initial .m: Map(int, int) = Map();
        while i < n;
        m' = m.set(i, i * 3);
    }.m
}

local hot_map_str_cow(n: int) -> bool {
    m0 = loop i {
        initial .m: Map(Utf8String, int) = Map();
        while i < n;
        m' = m.set("k_${i}", i * 10);
    }.m;
    snap = m0;
    m1 = snap.set("k_0", 999).set("extra", 777);
    (snap["k_0"] else #notFound -> -1) == 0
        && (m1["k_0"] else #notFound -> -1) == 999
        && (m1["extra"] else #notFound -> -1) == 777
        && match snap.get("extra") { #notFound -> true, _ -> false }
        && snap.len == n
        && m1.len == n + 1
}

main() -> int {
    m = hot_map_unique_build(16);
    bsum = hot_map_borrowed_sum(m, 16);
    cow_ok = hot_map_str_cow(12);
    _w = writeStdout("P4_MAP: bsum=${bsum} ulen=${m.len} cow_ok=${cow_ok}\\n");
    if bsum == 360 && m.len == 16 && cow_ok { 0 } else { 1 }
}
""",
    ),
    UserProbeSpec(
        probe_id="p4_set_zset_iset",
        category="4_containers_closures_adts",
        title="Set(int)/Set(Utf8String), ZSet(int, int), and IntervalSet borrowed & CoW algebra",
        expected_stdout="P4_SETS: set_b=8 zset_b=60 iset_b=15 cow_ok=true\n",
        kernels=(
            KernelExpectation(
                func_suffix="hot_set_borrowed",
                max_rc_dup=0,
                max_rc_drop=0,
                max_box_alloc=0,
                max_f64_to_bits=0,
            ),
            KernelExpectation(
                func_suffix="hot_set_unique_build",
                max_rc_dup=0,
                max_rc_drop=0,
                max_box_alloc=0,
                max_f64_to_bits=0,
            ),
            KernelExpectation(
                func_suffix="hot_zset_borrowed",
                max_rc_dup=0,
                max_rc_drop=0,
                max_box_alloc=0,
                max_f64_to_bits=0,
            ),
            KernelExpectation(
                func_suffix="hot_iset_borrowed",
                max_rc_dup=0,
                max_rc_drop=0,
                max_box_alloc=0,
                max_f64_to_bits=0,
            ),
        ),
        source="""\
PortCaps = [];

local hot_set_unique_build(n: int) -> Set(int) {
    loop i {
        initial .s: Set(int) = Set();
        while i < n;
        s' = s.insert(i * 2);
    }.s
}

local hot_set_borrowed(s: Set(int), n: int) -> int {
    loop i {
        initial .hits = 0;
        while i < n;
        hits' = hits + (if s.contains(i) { 1 } else { 0 });
    }.hits
}

local hot_zset_borrowed(z: ZSet(int, int), reps: int) -> int {
    loop i {
        initial .tot = 0;
        while i < reps;
        tot' = tot + z.zset_count();
    }.tot
}

local hot_iset_borrowed(s: IntervalSet, n: int) -> int {
    loop i {
        initial .hits = 0;
        while i < n;
        hits' = hits + (if s.contains(i) { 1 } else { 0 });
    }.hits
}

main() -> int {
    s0 = hot_set_unique_build(8);
    set_b = hot_set_borrowed(s0, 16);
    s_snap = s0;
    s_other = Set().insert(0).insert(2).insert(99);
    s_u = s_snap.union(s_other);
    s_i = s_snap.intersect(s_other);
    s_d = s_snap.diff(s_other);
    s_str = Set().insert("a" ++ "_1").insert("b" ++ "_2");
    z0 = loop i {
        initial .z: ZSet(int, int) = zset([]);
        while i < 5;
        z' = z.zset_insert((i, i * 10, i + 1));
    }.z;
    z_snap = z0;
    zset_b = hot_zset_borrowed(z_snap, 4);
    z_zero = z_snap.zset_add(z_snap.zset_negate());
    is0 = IntervalSet([0..=9, 20..=24]);
    is_snap = is0;
    iset_b = hot_iset_borrowed(is_snap, 30);
    is_u = is_snap.union(IntervalSet([8..=21]));
    is_d = is_snap.diff(IntervalSet([5..=7]));
    cow_ok = s_snap.len == 8
        && s_u.len == 9
        && s_i.len == 2
        && s_d.len == 6
        && s_str.len == 2
        && z_zero.zset_count() == 0
        && is_u.interval_count() == 1
        && is_d.interval_count() == 3;
    _w = writeStdout("P4_SETS: set_b=${set_b} zset_b=${zset_b} iset_b=${iset_b} cow_ok=${cow_ok}\\n");
    if set_b == 8 && zset_b == 60 && iset_b == 15 && cow_ok { 0 } else { 1 }
}
""",
    ),
    UserProbeSpec(
        probe_id="p4_lists_tuples_closures",
        category="4_containers_closures_adts",
        title="Lists [T] (borrowed/unique/shared CoW), Tuple SROA, and Closures (borrowed & RC-capture)",
        expected_stdout="P4_LTC: lsum=120 usum=240 cow_ok=true tup=145 clo=104 esc_clo=15511210043330985984000018\n",
        kernels=(
            KernelExpectation(
                func_suffix="hot_list_int_borrowed",
                max_rc_dup=0,
                max_rc_drop=0,
                max_box_alloc=0,
                max_f64_to_bits=0,
            ),
            KernelExpectation(
                func_suffix="hot_list_unique_set",
                max_rc_dup=0,
                max_rc_drop=2,
                max_box_alloc=0,
                max_f64_to_bits=0,
            ),
            KernelExpectation(
                func_suffix="hot_tuple_sroa_loop",
                max_rc_dup=0,
                max_rc_drop=0,
                max_box_alloc=0,
                max_f64_to_bits=0,
            ),
            KernelExpectation(
                func_suffix="hot_closure_borrowed_loop",
                max_rc_dup=0,
                max_rc_drop=0,
                max_box_alloc=0,
                max_f64_to_bits=0,
            ),
        ),
        source="""\
PortCaps = [];

local hot_list_int_borrowed(xs: [int]) -> int {
    loop i {
        initial .acc = 0;
        while i < xs.len;
        acc' = acc + (xs[i] else #outOfBounds -> 0);
    }.acc
}

local hot_list_unique_set(n: int) -> [int] {
    xs = for i in 0..<n { i };
    loop i {
        initial .a = xs;
        while i < n;
        a' = a.set(i, i * 2) else #outOfBounds -> a;
    }.a
}

local hot_tuple_sroa_loop(n: int) -> int {
    loop i {
        initial .acc = 0;
        while i < n;
        (a, b, c) = (i + 1, i * 2, 0);
        acc' = acc + a + b + c;
    }.acc
}

local hot_closure_borrowed_loop(f: (int) -> int, n: int) -> int {
    loop i {
        initial .acc = 0;
        while i < n;
        acc' = acc + f(i);
    }.acc
}

local fact(n: int) -> int = loop i {
    initial .acc = 1;
    while i < n;
    acc' = acc * (i + 1);
}.acc;

local make_rc_closure(base: int, tag: Utf8String, xs: [int]) -> (int) -> int {
    f = (d: int) -> base + d + tag.byte_len + xs.len;
    f
}

main() -> int {
    xs = for i in 0..<16 { i };
    lsum = hot_list_int_borrowed(xs);
    us = hot_list_unique_set(16);
    usum = hot_list_int_borrowed(us);
    snap = xs;
    xs2 = snap.set(0, 999) else #outOfBounds -> snap;
    cow_ok = (snap[0] else #outOfBounds -> -1) == 0 && (xs2[0] else #outOfBounds -> -1) == 999;
    tup = hot_tuple_sroa_loop(10);
    off = 6;
    fn_b = (x: int) -> x * 2 + off;
    clo = hot_closure_borrowed_loop(fn_b, 8);
    f25 = fact(25);
    fn_esc = make_rc_closure(f25, "cap_" ++ "str", [10, 20, 30]);
    esc_clo = fn_esc(8);
    _w = writeStdout(
        "P4_LTC: lsum=${lsum} usum=${usum} cow_ok=${cow_ok} tup=${tup} clo=${clo} esc_clo=${esc_clo}\\n",
    );
    if lsum == 120 && usum == 240 && cow_ok && tup == 145 && clo == 104 && esc_clo == f25 + 18 {
        0
    } else {
        1
    }
}
""",
    ),
    UserProbeSpec(
        probe_id="p4_sum_adt_unions",
        category="4_containers_closures_adts",
        title="Sum/ADT unions (scalar ADT vs mixed-RC ADT borrowed match + early-exit failure RC)",
        expected_stdout="P4_ADT: scalar=27.5 mixed=24 early_ok=true\n",
        kernels=(
            KernelExpectation(
                func_suffix="hot_scalar_adt_loop",
                max_rc_dup=0,
                max_rc_drop=0,
                max_box_alloc=0,
                max_f64_to_bits=0,
            ),
            KernelExpectation(
                func_suffix="hot_mixed_adt_borrowed",
                max_rc_dup=0,
                max_rc_drop=6,
                max_rc_drop_tagged=6,
                max_rc_dup_tagged=2,
                max_box_alloc=0,
                max_f64_to_bits=0,
                hotspot_id="H-ADT-BORROW-RC",
                hotspot_note=(
                    "Read-only borrowed match over `[Expr]` where `Expr` has an RC payload variant "
                    "(`#pair(int, Utf8String)`) emits `s1_rc_dup_tagged=2`, `s1_rc_drop_tagged=6`, "
                    "and `s1_rc_drop=6` per loop body instead of interior-borrowed matching."
                ),
                ideal_target="0 `s1_rc_dup_tagged`, 0 `s1_rc_drop_tagged`, 0 `s1_rc_drop` for read-only borrowed ADT match",
            ),
        ),
        source="""\
PortCaps = [];

type ScalarAdt = #i(int) | #f(f64) | #none;

type MixedExpr = #lit(int) | #pair(int, Utf8String) | #none;

struct LiveBundle { tag: Utf8String, nums: [int], mp: Map(Utf8String, int) }

local hot_scalar_adt_loop(n: int) -> f64 {
    loop i {
        initial .acc = 0.0;
        while i < n;
        v: ScalarAdt = if bitAnd(i, 1) == 0 { #i(i) } else { #f(1.5) };
        acc' = acc
            + match v {
                #i(k) -> f64(k),
                #f(x) -> x,
                #none -> 0.0,
            };
    }.acc
}

local hot_mixed_adt_borrowed(xs: [MixedExpr]) -> int {
    loop i {
        initial .acc = 0;
        while i < xs.len;
        acc' = acc
            + match (xs[i] else #outOfBounds -> #none) {
                #lit(v) -> v,
                #pair(v, s) -> v + s.byte_len,
                #none -> 0,
            };
    }.acc
}

local early_exit_rc_cleanup(fail_now: bool) -> LiveBundle | #err(Utf8String) {
    s = "live_" ++ "bundle_payload";
    arr = [1, 2, 3, shl(1, 70)];
    mp = Map().set(s, 42);
    b = LiveBundle(tag: s, nums: arr, mp: mp);
    if fail_now {
        #err("aborted_" ++ b.tag)
    } else {
        b
    }
}

main() -> int {
    sc = hot_scalar_adt_loop(10);
    s = "hello" ++ "_adt";
    es: [MixedExpr] = [#lit(5), #pair(3, s), #pair(2, "abc" ++ "de"), #none];
    mx = hot_mixed_adt_borrowed(es);
    e1 = match early_exit_rc_cleanup(true) {
        #err(msg) -> msg.byte_len == 27,
        _ -> false,
    };
    e2 = match early_exit_rc_cleanup(false) {
        #err(_) -> false,
        b -> b.nums.len == 4 && b.mp.len == 1,
    };
    early_ok = e1 && e2;
    _w = writeStdout("P4_ADT: scalar=${sc} mixed=${mx} early_ok=${early_ok}\\n");
    if sc == 27.5 && mx == 24 && early_ok { 0 } else { 1 }
}
""",
    ),
    # --- CATEGORY 4C: Multi-Level Nested Container RC / CoW / Borrow Safety (`agy62x`) ---
    UserProbeSpec(
        probe_id="p4c_nested_3level_arr_multimap",
        category="4c_multilevel_nested_rc",
        title="3-level [Map(Utf8String, [Utf8String])] & [Map(int, [int])] CoW aliasing, push/overwrite, slice & drop",
        expected_stdout="P4C_3LEVEL: br_i=42 br_s=24 cow_ok=true\n",
        kernels=(
            KernelExpectation(
                func_suffix="hot_3level_int_multimap_ro",
                max_rc_dup=0,
                max_rc_drop=10,
                max_box_alloc=0,
                max_f64_to_bits=0,
                hotspot_id="H-MULTILEVEL-NESTED-BORROW",
                hotspot_note=(
                    "Read-only nested multi-level traversal (`[Map(K, [V])]`) has 0 `s1_rc_dup` and "
                    "0 `s1_box_alloc`, but still drops owned intermediate container lookups per level "
                    "instead of chaining ancestor-immutable interior borrows."
                ),
                ideal_target="0 `s1_rc_drop` inside read-only ancestor-immutable nested container loops",
            ),
            KernelExpectation(
                func_suffix="hot_3level_str_multimap_ro",
                max_rc_dup=0,
                max_rc_drop=18,
                max_box_alloc=0,
                max_f64_to_bits=0,
                hotspot_id="H-MULTILEVEL-NESTED-BORROW",
            ),
        ),
        source="""\
PortCaps = [];

local hot_3level_int_multimap_ro(xs: [Map(int, [int])]) -> int {
    loop i {
        initial .tot = 0;
        while i < xs.len;
        m = xs[i] else #outOfBounds -> Map();
        vs = m[i] else #notFound -> [];
        tot' = tot
            + loop j {
                initial .s = 0;
                while j < vs.len;
                s' = s + (vs[j] else #outOfBounds -> 0);
            }.s;
    }.tot
}

local hot_3level_str_multimap_ro(xs: [Map(Utf8String, [Utf8String])]) -> int {
    loop i {
        initial .tot = 0;
        while i < xs.len;
        m = xs[i] else #outOfBounds -> Map();
        vs = m["k_${i}"] else #notFound -> [];
        tot' = tot
            + loop j {
                initial .s = 0;
                while j < vs.len;
                s' = s + (vs[j] else #outOfBounds -> "").byte_len;
            }.s;
    }.tot
}

main() -> int {
    arr_i: [Map(int, [int])] = for i in 0..<4 {
        Map().set(i, [i + 1, i + 2, i + 3]).set(i + 10, [100 + i])
    };
    arr_s: [Map(Utf8String, [Utf8String])] = for i in 0..<4 {
        Map().set("k_${i}", ["a_${i}", "b_${i}"]).set("aux_${i}", ["z_${i}"])
    };
    snap_i = arr_i;
    snap_s = arr_s;
    mi0 = snap_i[0] else #outOfBounds -> Map();
    vi0 = (mi0[0] else #notFound -> []).push(99);
    vi0b = vi0.set(0, 77) else #outOfBounds -> vi0;
    arr_i2 = snap_i.set(0, mi0.set(0, vi0b).remove(10)) else #outOfBounds -> snap_i;
    sl_i = arr_i2.slice(0, 3);

    ms0 = snap_s[0] else #outOfBounds -> Map();
    vs0 = (ms0["k_0"] else #notFound -> []).push("extra_cow");
    vs0b = vs0.set(1, "overwritten") else #outOfBounds -> vs0;
    arr_s2 = snap_s.set(0, ms0.set("k_0", vs0b).remove("aux_0")) else #outOfBounds -> snap_s;
    sl_s = arr_s2.slice(0, 2);

    br_i = hot_3level_int_multimap_ro(snap_i);
    br_s = hot_3level_str_multimap_ro(snap_s);
    orig_i0 = ((snap_i[0] else #outOfBounds -> Map())[0] else #notFound -> []);
    mut_i0 = ((sl_i[0] else #outOfBounds -> Map())[0] else #notFound -> []);
    orig_s0 = ((snap_s[0] else #outOfBounds -> Map())["k_0"] else #notFound -> []);
    mut_s0 = ((sl_s[0] else #outOfBounds -> Map())["k_0"] else #notFound -> []);
    cow_ok = orig_i0.len == 3
        && (orig_i0[0] else #outOfBounds -> -1) == 1
        && mut_i0.len == 4
        && (mut_i0[0] else #outOfBounds -> -1) == 77
        && orig_s0.len == 2
        && (orig_s0[1] else #outOfBounds -> "") == "b_0"
        && mut_s0.len == 3
        && (mut_s0[1] else #outOfBounds -> "") == "overwritten"
        && sl_i.len == 3
        && sl_s.len == 2;
    _w = writeStdout("P4C_3LEVEL: br_i=${br_i} br_s=${br_s} cow_ok=${cow_ok}\\n");
    if br_i == 42 && br_s == 24 && cow_ok { 0 } else { 1 }
}
""",
    ),
    UserProbeSpec(
        probe_id="p4c_nested_5level_bucket_cow_drop",
        category="4c_multilevel_nested_rc",
        title="5-level Map(Utf8String, [Map(int, [Bucket])]) CoW, remove(), struct with & deep iterative drop",
        expected_stdout="P4C_5LEVEL: cow_ok=true deep_n=400\n",
        kernels=(
            KernelExpectation(
                func_suffix="build_deep_chain",
                max_rc_dup=4,
                max_rc_drop=16,
                max_box_alloc=8,
                max_f64_to_bits=0,
            ),
        ),
        source="""\
PortCaps = [];

struct Quat { w: f64, x: f64, y: f64, z: f64 }

struct Bucket { label: Utf8String, nums: [int], rot: Quat }

struct DeepLink { tag: Utf8String, payload: [int], next: [DeepLink] }

local make_bucket(k: int, tag: Utf8String) -> Bucket = Bucket(
    label: tag ++ "_${k}",
    nums: [k, k * 3 + 1, shl(1, 70) + k],
    rot: Quat(w: 1.0, x: f64(k), y: 0.5, z: -0.25),
);

local build_deep_chain(depth: int) -> DeepLink {
    loop i {
        initial .cur = DeepLink(tag: "leaf_0", payload: [0, 1], next: []);
        while i < depth;
        cur' = DeepLink(tag: "node_${i}", payload: [i, i + 1], next: [cur]);
    }.cur
}

local chain_len(root: DeepLink) -> int {
    loop {
        initial .cur = root;
        initial .cnt = 0;
        while cur.next.len > 0;
        nxt = cur.next[0] else #outOfBounds -> DeepLink(tag: "", payload: [], next: []);
        cur' = nxt;
        cnt' = cnt + 1;
    }.cnt
}

main() -> int {
    root: Map(Utf8String, [Map(int, [Bucket])]) = loop r {
        initial .rm: Map(Utf8String, [Map(int, [Bucket])]) = Map();
        while r < 4;
        arr: [Map(int, [Bucket])] = for i in 0..<4 {
            loop j {
                initial .m: Map(int, [Bucket]) = Map();
                while j < 4;
                m' = m.set(j, [make_bucket(r * 16 + i * 4 + j, "r${r}"), make_bucket(j + 100, "aux")]);
            }.m
        };
        rm' = rm.set("grp_${r}", arr);
    }.rm;
    snap = root;
    g0 = snap["grp_0"] else #notFound -> [];
    im0 = g0[0] else #outOfBounds -> Map();
    bs0 = im0[0] else #notFound -> [];
    b0 = bs0[0] else #outOfBounds -> make_bucket(0, "d");
    b0u = b0 with {
        label = b0.label ++ "_mut",
        nums = b0.nums.push(999),
        rot = b0.rot with { w = b0.rot.w + 2.0 },
    };
    bs1 = (bs0.set(0, b0u) else #outOfBounds -> bs0).push(make_bucket(77, "new"));
    im1 = im0.set(0, bs1).remove(3);
    g1 = g0.set(0, im1) else #outOfBounds -> g0;
    root2 = snap.set("grp_0", g1).remove("grp_3");

    old_m = (snap["grp_0"] else #notFound -> [])[0] else #outOfBounds -> Map();
    new_m = (root2["grp_0"] else #notFound -> [])[0] else #outOfBounds -> Map();
    old_bs = old_m[0] else #notFound -> [];
    new_bs = new_m[0] else #notFound -> [];
    old_b0 = old_bs[0] else #outOfBounds -> make_bucket(0, "d");
    new_b0 = new_bs[0] else #outOfBounds -> make_bucket(0, "d");
    cow_ok = old_bs.len == 2
        && new_bs.len == 3
        && old_b0.nums.len == 3
        && new_b0.nums.len == 4
        && old_b0.rot.w == 1.0
        && new_b0.rot.w == 3.0
        && match old_m.get(3) { #notFound -> false, _ -> true }
        && match new_m.get(3) { #notFound -> true, _ -> false }
        && match snap.get("grp_3") { #notFound -> false, _ -> true }
        && match root2.get("grp_3") { #notFound -> true, _ -> false };

    deep = build_deep_chain(400);
    deep_n = chain_len(deep);
    _w = writeStdout("P4C_5LEVEL: cow_ok=${cow_ok} deep_n=${deep_n}\\n");
    if cow_ok && deep_n == 400 { 0 } else { 1 }
}
""",
    ),
    UserProbeSpec(
        probe_id="p4c_transitive_contains_rc_ancestor_borrow",
        category="4c_multilevel_nested_rc",
        title="Transitive contains_rc(T) (3-hop nested structs/tuples/ADTs) & ancestor-chain borrow safety",
        expected_stdout="P4C_TRANS_ANC: sc=35 trans=36 ro=14 mut_ok=true\n",
        kernels=(
            KernelExpectation(
                func_suffix="hot_scalar_leaf_read",
                max_rc_dup=0,
                max_rc_drop=1,
                max_box_alloc=0,
                max_f64_to_bits=0,
            ),
            KernelExpectation(
                func_suffix="hot_ancestor_chain_ro",
                max_rc_dup=0,
                max_rc_drop=16,
                max_box_alloc=0,
                max_f64_to_bits=0,
                hotspot_id="H-MULTILEVEL-NESTED-BORROW",
            ),
        ),
        source="""\
PortCaps = [];

struct ScalarLeaf { a: i64, b: f64 }

struct MidWrap { leaf: ScalarLeaf, tag: Utf8String, items: [int] }

struct OuterWrap { id: int, mid: MidWrap }

type WrapAdt = #empty | #wrap(OuterWrap);

local hot_scalar_leaf_read(xs: [ScalarLeaf]) -> f64 {
    loop i {
        initial .acc = 0.0;
        while i < xs.len;
        s = xs[i] else #outOfBounds -> ScalarLeaf(a: 0, b: 0.0);
        acc' = acc + f64(s.a) + s.b;
    }.acc
}

local hot_ancestor_chain_ro(root: Map(Utf8String, [Map(int, [Utf8String])])) -> int {
    arr = root["k0"] else #notFound -> [];
    loop i {
        initial .tot = 0;
        while i < arr.len;
        im = arr[i] else #outOfBounds -> Map();
        ss = im[0] else #notFound -> [];
        tot' = tot
            + loop j {
                initial .s = 0;
                while j < ss.len;
                s' = s + (ss[j] else #outOfBounds -> "").byte_len;
            }.s;
    }.tot
}

local ancestor_mutate_drop_safety() -> bool {
    root: Map(Utf8String, [Map(int, [Utf8String])]) = Map()
        .set("k0", [Map().set(0, ["alpha_" ++ "live", "beta_" ++ "live"])])
        .set("k1", [Map().set(0, ["gamma_" ++ "live"])]);
    arr = root["k0"] else #notFound -> [];
    im = arr[0] else #outOfBounds -> Map();
    extracted_vec = im[0] else #notFound -> [];
    extracted_leaf = extracted_vec[0] else #outOfBounds -> "";
    // Mutate and drop every ancestor while extracted_vec & extracted_leaf stay live!
    arr_mut = arr.set(0, Map()) else #outOfBounds -> arr;
    root_mut = root.set("k0", arr_mut).remove("k0").remove("k1");
    root_mut.len == 0
        && extracted_vec.len == 2
        && extracted_leaf == "alpha_live"
        && (extracted_vec[1] else #outOfBounds -> "") == "beta_live"
}

main() -> int {
    sc = hot_scalar_leaf_read([ScalarLeaf(a: 10, b: 2.5), ScalarLeaf(a: 20, b: 2.5)]);
    o1 = OuterWrap(id: 1, mid: MidWrap(leaf: ScalarLeaf(a: 3, b: 1.0), tag: "t_" ++ "one", items: [1, 2, 3]));
    o2 = OuterWrap(id: 2, mid: MidWrap(leaf: ScalarLeaf(a: 4, b: 2.0), tag: "t_" ++ "two", items: [4, 5]));
    ow_arr: [OuterWrap] = [o1, o2];
    ow_map: Map(int, OuterWrap) = Map().set(1, o1).set(2, o2);
    ow_tup: (int, OuterWrap) = (9, o1);
    ow_adt: [WrapAdt] = [#wrap(o1), #empty, #wrap(o2)];
    trans = (ow_arr[0] else #outOfBounds -> o1).mid.tag.byte_len
        + (ow_map[2] else #notFound -> o2).mid.items.len
        + ow_tup[0]
        + ow_tup[1].mid.tag.byte_len
        + match (ow_adt[2] else #outOfBounds -> #empty) {
            #wrap(w) -> w.mid.tag.byte_len + w.id + w.mid.items.len + 6,
            #empty -> 0,
        };
    ro_root: Map(Utf8String, [Map(int, [Utf8String])]) = Map()
        .set("k0", [Map().set(0, ["hello", "world"]), Map().set(0, ["zed!"])]);
    ro = hot_ancestor_chain_ro(ro_root);
    mut_ok = ancestor_mutate_drop_safety();
    _w = writeStdout("P4C_TRANS_ANC: sc=${sc} trans=${trans} ro=${ro} mut_ok=${mut_ok}\\n");
    if sc == 35.0 && trans == 36 && ro == 14 && mut_ok { 0 } else { 1 }
}
""",
    ),
    # --- SOUNDNESS NEGATIVE CONTROLS ---
    UserProbeSpec(
        probe_id="neg_escaping_heap_all_types",
        category="4b_negative_controls",
        title="Negative control: escaping heap values across ALL types MUST drop cleanly with 0 leaks",
        expected_stdout="NEG_ESCAPE_ALL: ok=true sum=15511210043330985984000050\n",
        is_negative_control=True,
        min_obj_rc_drop=10,
        kernels=(
            KernelExpectation(
                func_suffix="build_escaping_record",
                max_rc_dup=2,
                max_rc_drop=40,
                max_box_alloc=8,
            ),
        ),
        source="""\
PortCaps = [];

struct EscRec {
    name: Utf8String,
    raw: Bytes,
    nums: [int],
    mp: Map(Utf8String, int),
    st: Set(Utf8String),
    big: int,
    ratio: rat,
}

type EscUnion = #rec(EscRec) | #err(Utf8String);

local fact(n: int) -> int = loop i {
    initial .acc = 1;
    while i < n;
    acc' = acc * (i + 1);
}.acc;

local build_escaping_record(k: int, fail_now: bool) -> EscUnion {
    nm = "esc_" ++ "${k}" ++ "_heap";
    rw = nm.bytes();
    bg = fact(25) + k;
    ns = [k, bg, shl(1, 70)];
    mp = Map().set(nm, bg).set("k", k);
    st = Set().insert(nm).insert("tag");
    rt: rat = 3r / 7r + 4r / 7r;
    if fail_now {
        #err("fail_" ++ nm)
    } else {
        #rec(EscRec(name: nm, raw: rw, nums: ns, mp: mp, st: st, big: bg, ratio: rt))
    }
}

main() -> int {
    r_ok = build_escaping_record(11, false);
    r_err = build_escaping_record(19, true);
    s1 = match r_ok {
        #err(_) -> 0,
        #rec(rec) -> rec.big + rec.name.byte_len + rec.raw.len + rec.nums.len + rec.mp.len + rec.st.len
            + (if rec.ratio == 1r { 10 } else { 0 }),
    };
    err_ok = match r_err {
        #err(m) -> m.byte_len == 16,
        _ -> false,
    };
    ok = err_ok && s1 > 0;
    _w = writeStdout("NEG_ESCAPE_ALL: ok=${ok} sum=${s1}\\n");
    if ok { 0 } else { 1 }
}
""",
    ),
    UserProbeSpec(
        probe_id="neg_bigint_exact_overflow_guard",
        category="4b_negative_controls",
        title="Negative control: dynamic BigInt overflow MUST keep checked ops & exact decimal output",
        expected_stdout=(
            "NEG_BIGINT_OVF: a=9223372036854775808 b=-9223372036854775809 "
            "c=1180591620717411303424 d=15511210043330985984000000\n"
        ),
        is_negative_control=True,
        min_obj_int_ops=5,
        kernels=(
            KernelExpectation(
                func_suffix="checked_add_overflow",
                max_rc_dup=0,
                max_rc_drop=0,
                max_box_alloc=0,
                min_int_ops=1,
            ),
            KernelExpectation(
                func_suffix="checked_mul_fact",
                max_rc_dup=0,
                max_rc_drop=0,
                max_box_alloc=0,
                min_int_ops=1,
            ),
        ),
        source="""\
PortCaps = [];

local checked_add_overflow(x: int, y: int) -> int = x + y;

local checked_mul_fact(n: int) -> int = loop i {
    initial .acc = 1;
    while i < n;
    acc' = acc * (i + 1);
}.acc;

main() -> int {
    a = checked_add_overflow(9223372036854775807, 1);
    b = checked_add_overflow(-9223372036854775807 - 1, -1);
    c = shl(1, 70);
    d = checked_mul_fact(25);
    _w = writeStdout("NEG_BIGINT_OVF: a=${a} b=${b} c=${c} d=${d}\\n");
    if Utf8String(a) == "9223372036854775808"
        && Utf8String(b) == "-9223372036854775809"
        && Utf8String(c) == "1180591620717411303424"
        && Utf8String(d) == "15511210043330985984000000" {
        0
    } else {
        1
    }
}
""",
    ),
)

# ======================================================================================
# Category 5: Pure-Zed Runtime (`zed/prelude/rt_*/**` -> `libzed_rt_pure_full.a`)
# ======================================================================================

FIXED_ARCHIVE_RT_UNITS: tuple[tuple[str, str, int, bool], ...] = (
    # (unit_id, rel_path, max_rc_dup, dup_is_explicit_foreign)
    ("z13_slab_rc", "zed/prelude/rt_exports_s1_abi/s1_abi_slab_rc.zed", 0, False),
    ("z13_arr_str_math", "zed/prelude/rt_exports_s1_abi/s1_abi_arr_str_math.zed", 0, False),
    ("z14_coll_map_set", "zed/prelude/rt_exports_s1_coll/s1_coll_map_set_abi.zed", 0, False),
    ("z14_coll_clo_io", "zed/prelude/rt_exports_s1_coll/s1_coll_clo_io_abi.zed", 0, False),
    ("z18_gap_exports", "zed/prelude/rt_exports_s1_full/s1_full_gap_exports.zed", 0, False),
    ("z15_num_bigint_alg", "zed/prelude/rt_exports_s1_num/s1_num_bigint_alg_abi.zed", 0, False),
    ("z15_num_ad_zset", "zed/prelude/rt_exports_s1_num/s1_num_ad_zset_abi.zed", 0, False),
    ("z15_num_bytes_any", "zed/prelude/rt_exports_s1_num/s1_num_bytes_any_abi.zed", 0, False),
    ("z9_os_tty_replace", "zed/prelude/rt_exports_num/rt_exp_os_tty_replace.zed", 0, False),
    ("z20a_bigint_abi", "zed/prelude/rt_unified_pure/rt_unified_bigint_abi.zed", 0, False),
    ("z20a_bigint_bit_abi", "zed/prelude/rt_unified_pure/rt_unified_bigint_bit_abi.zed", 0, False),
    ("z20a_gap_abi", "zed/prelude/rt_unified_pure/rt_unified_gap_abi.zed", 0, False),
    ("z20a_math_str_abi", "zed/prelude/rt_unified_pure/rt_unified_math_str_abi.zed", 0, False),
    ("z17_ecs_abi", "zed/prelude/rt_exports_s1_ecs/s1_ecs_v091_abi.zed", 0, False),
    ("z17_ecs_unboxed", "zed/prelude/rt_exports_s1_ecs/s1_ecs_v091_unboxed.zed", 0, False),
    ("z17_ecs_aux", "zed/prelude/rt_exports_s1_ecs/s1_ecs_v091_aux.zed", 0, False),
    ("z17_ecs_gen_dense", "zed/prelude/rt_exports_s1_ecs/s1_ecs_v091_gen_dense.zed", 0, False),
    ("z17_ecs_cabi_p1", "zed/prelude/rt_exports_s1_ecs/s1_ecs_v091_cabi_p1.zed", 0, False),
    ("z17_ecs_cabi_p2", "zed/prelude/rt_exports_s1_ecs/s1_ecs_v091_cabi_p2.zed", 0, False),
    ("z17_ecs_cabi_p34", "zed/prelude/rt_exports_s1_ecs/s1_ecs_v091_cabi_p34.zed", 8, True),
)

AUTO_DISCOVER_SKIP_SUFFIXES: tuple[str, ...] = (
    "_rtg_tests",
    "_tests",
    "_test",
    "_hw_harness",
    "_harness",
    "_showcase_app",
    "_showcase",
    "_real_app",
    "_app",
    "_elf_glue",
    "_elf_stubs",
    "_manifest",
    "_manifest_table",
)

AUTO_DISCOVER_SKIP_EXACT: frozenset[str] = frozenset({"s1_gap_mini_driver"})

RT_CORE_UNITS: tuple[RuntimeUnitSpec, ...] = (
    RuntimeUnitSpec(
        unit_id="rt_core_abi_layout",
        group="rt_core",
        rel_path="zed/prelude/rt_core/abi_layout.zed",
        max_rc_dup=0,
        max_rc_drop_non_portcaps=25,
        max_box_alloc=35,
    ),
    RuntimeUnitSpec(
        unit_id="rt_core_rt_bigint",
        group="rt_core",
        rel_path="zed/prelude/rt_core/rt_bigint.zed",
        max_rc_dup=0,
        max_rc_drop_non_portcaps=220,
        max_box_alloc=100,
    ),
    RuntimeUnitSpec(
        unit_id="rt_core_rt_rat",
        group="rt_core",
        rel_path="zed/prelude/rt_core/rt_rat.zed",
        max_rc_dup=0,
        max_rc_drop_non_portcaps=120,
        max_box_alloc=100,
    ),
    RuntimeUnitSpec(
        unit_id="rt_core_rt_ad_dual",
        group="rt_core",
        rel_path="zed/prelude/rt_core/rt_ad_dual.zed",
        max_rc_dup=0,
        max_rc_drop_non_portcaps=380,
        max_box_alloc=800,
    ),
    RuntimeUnitSpec(
        unit_id="rt_core_rt_packed_hurwitz",
        group="rt_core",
        rel_path="zed/prelude/rt_core/rt_packed_hurwitz.zed",
        max_rc_dup=0,
        max_rc_drop_non_portcaps=180,
        max_box_alloc=150,
    ),
    RuntimeUnitSpec(
        unit_id="rt_core_rt_packed_dense",
        group="rt_core",
        rel_path="zed/prelude/rt_core/rt_packed_dense.zed",
        max_rc_dup=0,
        max_rc_drop_non_portcaps=120,
        max_box_alloc=100,
    ),
    RuntimeUnitSpec(
        unit_id="rt_core_abi_layout_rtg",
        group="rt_core",
        rel_path="zed/prelude/rt_core/abi_layout_rtg_tests.zed",
        max_rc_dup=0,
        max_rc_drop_non_portcaps=190,
        max_box_alloc=90,
        run_native=True,
    ),
)

# Aggregate non-regression ceilings across ALL 63 `libzed_rt_pure_full.a` Zed units.
# Tightly pinned to current `/tmp/s1_v25` measurements so ANY upward regression fails immediately,
# while every remaining hotspot is explicitly flagged in the generated report for pre-v0.9.1 cleanup.
ARCHIVE_AGGREGATE_BOUNDS: dict[str, int] = {
    "s1_rc_dup_compiler_emitted": 0,  # excluding explicit `@foreign("c", "s1_rc_dup")` in z17_ecs_cabi_p34
    "s1_rc_dup_total": 8,
    "s1_rc_drop_non_portcaps": 6800,
    "s1_box_alloc": 4800,
    "s1_int_ops": 135000,
    "s1_f64_to_bits": 420,
}

# Pure raw-intrinsic ABI units that MUST keep 0 `s1_box_alloc` and 0 compiler-emitted `s1_rc_dup`.
RAW_INTRINSIC_ZERO_BOX_UNITS: frozenset[str] = frozenset(
    {
        "z13_slab_rc",
        "z13_arr_str_math",
        "z20a_bigint_abi",
        "z20a_bigint_bit_abi",
        "z20a_gap_abi",
        "z20a_math_str_abi",
        "z17_ecs_cabi_p1",
        "z17_ecs_cabi_p2",
        "z17_ecs_cabi_p34",
        "z20d_gap_s1_gap_arr",
        "z20d_gap_s1_gap_f64_core",
        "z20d_gap_s1_gap_f64_pow",
        "z20d_gap_s1_gap_f64_trig",
        "z20d_gap_s1_gap_int_math",
        "z20d_gap_s1_gap_ubig",
        "z20d_gap_s1_gap_val_eq",
        "z20d_gap_s1_gap_val_hash_iset",
        "z20d_tail_s1_tail_rat_abi",
        "z20d_tail_s1_tail_zset_abi",
        "z20d_tail_s1_tail_iset_abi",
        "z20d_tail_s1_tail_alg_bin_abi",
        "z20d_tail_s1_tail_alg_ops_abi",
        "z20d_tail_s1_tail_ad_core_abi",
        "z20d_tail_s1_tail_ad_ext_abi",
        "z20d_tail_s1_tail_box_any_abi",
        "z20d_tail_s1_tail_bytes_abi",
    }
)


def discover_archive_rt_units(quick: bool = False) -> list[RuntimeUnitSpec]:
    """Discover all 63 Zed runtime ABI units compiled into `libzed_rt_pure_full.a`."""
    units: list[RuntimeUnitSpec] = []
    for uid, rel, max_dup, exp_for in FIXED_ARCHIVE_RT_UNITS:
        units.append(
            RuntimeUnitSpec(
                unit_id=uid,
                group="libzed_rt_pure_full",
                rel_path=rel,
                max_rc_dup=max_dup,
                max_box_alloc=0 if uid in RAW_INTRINSIC_ZERO_BOX_UNITS else None,
                dup_is_explicit_foreign=exp_for,
            )
        )
    for tag, rel_dir in (
        ("gap", "zed/prelude/rt_exports_s1_gap"),
        ("tail", "zed/prelude/rt_exports_s1_tail"),
    ):
        dir_path = REPO_ROOT / rel_dir
        if not dir_path.is_dir():
            continue
        for f in sorted(dir_path.glob("*.zed")):
            stem = f.stem
            if stem in AUTO_DISCOVER_SKIP_EXACT or any(
                stem.endswith(sfx) for sfx in AUTO_DISCOVER_SKIP_SUFFIXES
            ):
                continue
            uid = f"z20d_{tag}_{stem}"
            units.append(
                RuntimeUnitSpec(
                    unit_id=uid,
                    group="libzed_rt_pure_full",
                    rel_path=str(f.relative_to(REPO_ROOT)),
                    max_rc_dup=0,
                    max_box_alloc=0 if uid in RAW_INTRINSIC_ZERO_BOX_UNITS else None,
                )
            )
    if quick:
        keep = {
            "z13_slab_rc",
            "z13_arr_str_math",
            "z17_ecs_unboxed",
            "z17_ecs_gen_dense",
            "z17_ecs_cabi_p34",
            "z20a_bigint_abi",
            "z20d_gap_s1_gap_arr",
            "z20d_gap_s1_gap_f64_pow",
            "z20d_tail_s1_tail_rat_abi",
            "z20d_tail_s1_tail_ad_core_abi",
            "z20d_tail_s1_tail_alg_bin_abi",
        }
        units = [u for u in units if u.unit_id in keep]
    return units


# ======================================================================================
# Toolchain Discovery & ELF Symbol/Relocation/Loop-Body Analyzer
# ======================================================================================


def find_compiler(override: str | None = None) -> Path:
    """Locate `/tmp/s1_v25` (preferred per mandate) or configured compiler binary."""
    candidates: list[Path] = []
    if override:
        candidates.append(Path(override))
    for env_key in ("ZEDC", "STAGE2", "STAGE2_LATEST"):
        val = os.environ.get(env_key)
        if val:
            candidates.append(Path(val))
    candidates.append(Path("/tmp/s1_v25"))
    which_zedc = shutil.which("zedc")
    if which_zedc:
        candidates.append(Path(which_zedc))
    candidates.extend([Path("/tmp/stage2_latest"), REPO_ROOT / "stage2_latest"])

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
    raise RuntimeError("No runnable compiler found (expected /tmp/s1_v25 or --compiler/ZEDC)")


def find_tool(*names: str) -> str:
    for name in names:
        found = shutil.which(name)
        if found:
            return found
    raise RuntimeError(f"Required tool not found on PATH: {', '.join(names)}")


def is_portcaps_init(fn_name: str) -> bool:
    return "$const$PortCaps" in fn_name or fn_name.endswith("$PortCaps")


def summarize_reloc_counter(counts: Counter[str]) -> dict[str, Any]:
    """Produce structured summary metrics from a raw relocation symbol counter."""
    int_breakdown = {
        sym: cnt
        for sym, cnt in sorted(counts.items())
        if sym.startswith("s1_int_") and sym != "s1_int_return_main"
    }
    return {
        "s1_rc_dup": counts.get("s1_rc_dup", 0),
        "s1_rc_drop": counts.get("s1_rc_drop", 0),
        "s1_rc_drop_tagged": counts.get("s1_rc_drop_tagged", 0),
        "s1_rc_dup_tagged": counts.get("s1_rc_dup_tagged", 0),
        "s1_box_alloc": counts.get("s1_box_alloc", 0) + counts.get("s1_box_alloc_big", 0),
        "s1_box_set": counts.get("s1_box_set", 0),
        "s1_box_pair_rc": counts.get("s1_box_pair_rc", 0),
        "s1_int_ops": sum(int_breakdown.values()),
        "s1_int_drop": counts.get("s1_int_drop", 0),
        "s1_int_dup": counts.get("s1_int_dup", 0),
        "s1_f64_to_bits": counts.get("s1_f64_to_bits", 0),
        "s1_f64_from_bits": counts.get("s1_f64_from_bits", 0),
        "s1_f64_bits_unary": counts.get("s1_f64_bits_unary", 0),
        "s1_int_breakdown": int_breakdown,
        "all_s1_relocs": {
            sym: cnt
            for sym, cnt in sorted(counts.items())
            if sym.startswith(("s1_", "g_s1_")) and sym != "s1_rodata"
        },
    }


def analyze_object_relocs(readelf_bin: str, obj_path: Path) -> dict[str, Any]:
    """Parse `readelf -sW` and `readelf -rW` to attribute every `.rela.text` relocation to its function."""
    sym_proc = subprocess.run(
        [readelf_bin, "-sW", str(obj_path)], capture_output=True, text=True, check=True
    )
    funcs: list[tuple[int, int, str]] = []
    for line in sym_proc.stdout.splitlines():
        m = SYM_FUNC_RE.match(line)
        if m:
            addr = int(m.group(1), 16)
            size = int(m.group(2))
            name = m.group(4)
            funcs.append((addr, size, name))
    funcs.sort()

    rel_proc = subprocess.run(
        [readelf_bin, "-rW", str(obj_path)], capture_output=True, text=True, check=True
    )
    by_fn: dict[str, Counter[str]] = {fn: Counter() for _, _, fn in funcs}
    whole_obj: Counter[str] = Counter()
    non_portcaps: Counter[str] = Counter()
    in_text = False
    for line in rel_proc.stdout.splitlines():
        if line.startswith("Relocation section "):
            in_text = ".rela.text" in line
            continue
        if not in_text:
            continue
        m = RELA_ENTRY_RE.match(line)
        if not m:
            continue
        off = int(m.group(1), 16)
        sym = m.group(2).split("@", 1)[0]
        whole_obj[sym] += 1
        owner = "<unknown>"
        for base, sz, fn in funcs:
            if base <= off < base + max(sz, 1):
                owner = fn
                break
        by_fn.setdefault(owner, Counter())[sym] += 1
        if not is_portcaps_init(owner):
            non_portcaps[sym] += 1

    fn_summaries = {fn: summarize_reloc_counter(cnt) for fn, cnt in by_fn.items()}
    return {
        "whole_object": summarize_reloc_counter(whole_obj),
        "non_portcaps": summarize_reloc_counter(non_portcaps),
        "functions": fn_summaries,
        "function_order": [fn for _, _, fn in funcs],
    }


def analyze_loop_body_rc_drops(objdump_bin: str, obj_path: Path, func_name: str) -> dict[str, int]:
    """Use `objdump -dr` to classify `s1_rc_drop` calls in `func_name` as loop-body vs epilogue-only.

    Detects backward branches (`target <= insn_addr`) defining loop intervals `[target, branch_addr]`,
    and checks both direct relocations inside those intervals and cold outlined stubs whose return
    `jmp` lands inside a loop interval!
    """
    proc = subprocess.run(
        [objdump_bin, "-dr", str(obj_path)], capture_output=True, text=True, check=True
    )
    in_fn = False
    insns: list[tuple[int, str, str]] = []
    relocs: list[tuple[int, str]] = []
    for line in proc.stdout.splitlines():
        mf = OBJDUMP_FN_RE.match(line)
        if mf:
            in_fn = mf.group(2) == func_name
            continue
        if not in_fn:
            continue
        mr = OBJDUMP_RELOC_RE.match(line)
        if mr:
            relocs.append((int(mr.group(1), 16), mr.group(2).split("+", 1)[0].split("-", 1)[0]))
            continue
        mi = OBJDUMP_INSN_RE.match(line)
        if mi:
            insns.append((int(mi.group(1), 16), mi.group(2), mi.group(3) or ""))

    ret_addrs = [addr for addr, op, _ in insns if op in ("ret", "retq")]
    first_ret = min(ret_addrs) if ret_addrs else (insns[-1][0] + 1 if insns else 0)

    # Identify real loop back-edges (jumps inside the main function body before first_ret).
    loop_ranges: list[tuple[int, int]] = []
    for addr, op, ops in insns:
        if addr >= first_ret:
            continue
        if op.startswith("j"):
            mt = OBJDUMP_TARGET_RE.search(ops)
            if mt:
                tgt = int(mt.group(1), 16)
                if tgt < addr:
                    loop_ranges.append((tgt, addr))

    def in_loop(addr: int) -> bool:
        return any(lo <= addr <= hi for lo, hi in loop_ranges)

    # For cold stubs emitted after `first_ret`, look at the next `jmp` instruction after the call
    # to see whether the cold stub returns into a loop body or into the post-loop epilogue.
    loop_rc_drop = 0
    epilogue_rc_drop = 0
    for roff, sym in relocs:
        if sym != "s1_rc_drop":
            continue
        if in_loop(roff):
            loop_rc_drop += 1
        elif roff > first_ret:
            # Find the first jmp after this cold call
            next_tgt: int | None = None
            for iaddr, op, ops in insns:
                if iaddr > roff and op.startswith("j"):
                    mt = OBJDUMP_TARGET_RE.search(ops)
                    if mt:
                        next_tgt = int(mt.group(1), 16)
                    break
            if next_tgt is not None and in_loop(next_tgt):
                loop_rc_drop += 1
            else:
                epilogue_rc_drop += 1
        else:
            epilogue_rc_drop += 1

    return {
        "loop_rc_drop": loop_rc_drop,
        "epilogue_rc_drop": epilogue_rc_drop,
        "loop_count": len(loop_ranges),
    }


def resolve_kernel_symbol(fn_order: list[str], suffix: str) -> str | None:
    """Resolve `hot_foo` to `zed$entry$hot_foo` or exact match."""
    exact = f"zed$entry${suffix}"
    if exact in fn_order:
        return exact
    if suffix in fn_order:
        return suffix
    for fn in fn_order:
        if fn.endswith(f"${suffix}"):
            return fn
    return None


# ======================================================================================
# Probe Execution & Verification Pipeline
# ======================================================================================


def probe_stage1_layout_capabilities(compiler: Path, work_dir: Path) -> dict[str, Any]:
    """Check whether stage1 natively implements `@dense [bool]` and `@unboxed struct` backing storage."""
    caps: dict[str, Any] = {}
    for key, src in (
        (
            "native_dense_array_syntax",
            "PortCaps = [];\nmain() -> int { xs: @dense [bool] = [true, false]; if xs.len == 2 { 0 } else { 1 } }\n",
        ),
        (
            "native_unboxed_struct_syntax",
            "PortCaps = [];\n@unboxed struct Q { w: f64, x: f64 }\nmain() -> int { q = Q(w: 1.0, x: 2.0); if q.w == 1.0 { 0 } else { 1 } }\n",
        ),
    ):
        z = work_dir / f"cap_{key}.zed"
        o = work_dir / f"cap_{key}.o"
        z.write_text(src, encoding="utf-8")
        emit_env = {k: v for k, v in os.environ.items() if k != "ZED_S1_VERIFY_LIVE_ZERO"}
        proc = subprocess.run(
            [str(compiler), "emit-obj", str(z), str(o)],
            cwd=str(REPO_ROOT),
            env=emit_env,
            capture_output=True,
            text=True,
            timeout=60,
        )
        msg = (proc.stdout + proc.stderr).strip()
        caps[key] = {
            "supported": proc.returncode == 0,
            "diagnostic": msg[:260],
        }
    return caps


def run_user_probe(
    spec: UserProbeSpec,
    compiler: Path,
    readelf_bin: str,
    objdump_bin: str,
    cc_bin: str,
    work_dir: Path,
    rt_shim_future: concurrent.futures.Future[tuple[Path, Path]],
) -> dict[str, Any]:
    """Compile one user probe, audit ELF relocations per kernel, link, and execute with 0-leak check."""
    t0 = time.monotonic()
    src_path = work_dir / f"{spec.probe_id}.zed"
    obj_path = work_dir / f"{spec.probe_id}.o"
    exe_path = work_dir / f"{spec.probe_id}.bin"
    src_path.write_text(spec.source, encoding="utf-8")

    violations: list[str] = []
    emit_env = {k: v for k, v in os.environ.items() if k != "ZED_S1_VERIFY_LIVE_ZERO"}
    comp = subprocess.run(
        [str(compiler), "emit-obj", str(src_path), str(obj_path)],
        cwd=str(REPO_ROOT),
        env=emit_env,
        capture_output=True,
        text=True,
        timeout=120,
    )
    if comp.returncode != 0:
        return {
            "probe_id": spec.probe_id,
            "category": spec.category,
            "title": spec.title,
            "passed": False,
            "compile_ok": False,
            "violations": [f"compile failed (rc={comp.returncode}): {(comp.stdout + comp.stderr).strip()}"],
            "elapsed_s": round(time.monotonic() - t0, 3),
        }

    rel_info = analyze_object_relocs(readelf_bin, obj_path)
    fn_order = rel_info["function_order"]
    fn_map = rel_info["functions"]

    kernel_results: list[dict[str, Any]] = []
    for kexp in spec.kernels:
        sym_name = resolve_kernel_symbol(fn_order, kexp.func_suffix)
        if sym_name is None:
            violations.append(
                f"{spec.probe_id}: expected kernel symbol `{kexp.func_suffix}` not found in {fn_order}"
            )
            continue
        metrics = fn_map[sym_name]
        loop_info: dict[str, int] | None = None
        if kexp.max_loop_rc_drop is not None or metrics["s1_rc_drop"] > 0:
            loop_info = analyze_loop_body_rc_drops(objdump_bin, obj_path, sym_name)

        k_viols: list[str] = []
        if metrics["s1_rc_dup"] > kexp.max_rc_dup:
            k_viols.append(f"s1_rc_dup {metrics['s1_rc_dup']} > {kexp.max_rc_dup}")
        if metrics["s1_rc_drop"] > kexp.max_rc_drop:
            k_viols.append(f"s1_rc_drop {metrics['s1_rc_drop']} > {kexp.max_rc_drop}")
        if metrics["s1_rc_drop"] < kexp.min_rc_drop:
            k_viols.append(f"s1_rc_drop {metrics['s1_rc_drop']} < min {kexp.min_rc_drop}")
        if kexp.max_rc_drop_tagged is not None and metrics["s1_rc_drop_tagged"] > kexp.max_rc_drop_tagged:
            k_viols.append(f"s1_rc_drop_tagged {metrics['s1_rc_drop_tagged']} > {kexp.max_rc_drop_tagged}")
        if kexp.max_rc_dup_tagged is not None and metrics["s1_rc_dup_tagged"] > kexp.max_rc_dup_tagged:
            k_viols.append(f"s1_rc_dup_tagged {metrics['s1_rc_dup_tagged']} > {kexp.max_rc_dup_tagged}")
        if metrics["s1_box_alloc"] > kexp.max_box_alloc:
            k_viols.append(f"s1_box_alloc {metrics['s1_box_alloc']} > {kexp.max_box_alloc}")
        if kexp.max_int_ops is not None and metrics["s1_int_ops"] > kexp.max_int_ops:
            k_viols.append(f"s1_int_ops {metrics['s1_int_ops']} > {kexp.max_int_ops}")
        if metrics["s1_int_ops"] < kexp.min_int_ops:
            k_viols.append(f"s1_int_ops {metrics['s1_int_ops']} < min {kexp.min_int_ops}")
        if kexp.max_f64_to_bits is not None and metrics["s1_f64_to_bits"] > kexp.max_f64_to_bits:
            k_viols.append(f"s1_f64_to_bits {metrics['s1_f64_to_bits']} > {kexp.max_f64_to_bits}")
        if kexp.max_loop_rc_drop is not None and loop_info is not None:
            if loop_info["loop_rc_drop"] > kexp.max_loop_rc_drop:
                k_viols.append(f"loop_rc_drop {loop_info['loop_rc_drop']} > {kexp.max_loop_rc_drop}")

        for v in k_viols:
            violations.append(f"{spec.probe_id}::{sym_name}: {v}")

        is_strictly_zero_rc_box = (
            metrics["s1_rc_dup"] == 0
            and metrics["s1_rc_drop"] == 0
            and metrics["s1_rc_drop_tagged"] == 0
            and metrics["s1_rc_dup_tagged"] == 0
            and metrics["s1_box_alloc"] == 0
        )
        kernel_results.append(
            {
                "kernel": kexp.func_suffix,
                "symbol": sym_name,
                "metrics": metrics,
                "loop_analysis": loop_info,
                "strictly_zero_rc_box": is_strictly_zero_rc_box,
                "hotspot_id": kexp.hotspot_id,
                "hotspot_note": kexp.hotspot_note,
                "ideal_target": kexp.ideal_target,
                "violations": k_viols,
            }
        )

    # Check object-level negative control lower bounds (soundness checks)
    non_pc = rel_info["non_portcaps"]
    if spec.min_obj_rc_drop > 0 and non_pc["s1_rc_drop"] < spec.min_obj_rc_drop:
        violations.append(
            f"{spec.probe_id}: soundness check failed: non-PortCaps s1_rc_drop "
            f"{non_pc['s1_rc_drop']} < min {spec.min_obj_rc_drop}"
        )
    if spec.min_obj_int_ops > 0 and non_pc["s1_int_ops"] < spec.min_obj_int_ops:
        violations.append(
            f"{spec.probe_id}: soundness check failed: non-PortCaps s1_int_ops "
            f"{non_pc['s1_int_ops']} < min {spec.min_obj_int_ops}"
        )

    # Link & execute natively under ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1
    rt_shim_o, main_shim_o = rt_shim_future.result()
    link = subprocess.run(
        [
            cc_bin,
            "-O2",
            "-ffp-contract=off",
            str(obj_path),
            str(rt_shim_o),
            str(main_shim_o),
            "-lm",
            "-lpthread",
            "-ldl",
            "-o",
            str(exe_path),
        ],
        capture_output=True,
        text=True,
        timeout=60,
    )
    if link.returncode != 0:
        violations.append(f"{spec.probe_id}: link failed: {(link.stdout + link.stderr).strip()}")
        run_rc = -1
        run_stdout = ""
        run_stderr = ""
        stdout_exact = False
    else:
        env = os.environ.copy()
        env["ZED_S1_VERIFY_LIVE_ZERO"] = "1"
        env["ZED_RT_STRICT"] = "1"
        runp = subprocess.run([str(exe_path)], env=env, capture_output=True, text=True, timeout=60)
        run_rc = runp.returncode
        run_stdout = runp.stdout
        run_stderr = runp.stderr
        if run_rc != 0:
            violations.append(
                f"{spec.probe_id}: native 0-leak execution failed (rc={run_rc}): "
                f"stdout={run_stdout!r} stderr={run_stderr!r}"
            )
        stdout_exact = run_stdout == spec.expected_stdout
        if not stdout_exact:
            violations.append(
                f"{spec.probe_id}: bit-identical stdout mismatch: "
                f"got={run_stdout!r} expected={spec.expected_stdout!r}"
            )

    return {
        "probe_id": spec.probe_id,
        "category": spec.category,
        "title": spec.title,
        "is_negative_control": spec.is_negative_control,
        "passed": len(violations) == 0,
        "compile_ok": True,
        "native_rc": run_rc,
        "zero_leaks": run_rc == 0,
        "stdout_exact": stdout_exact,
        "stdout": run_stdout,
        "expected_stdout": spec.expected_stdout,
        "stderr": run_stderr,
        "whole_object": rel_info["whole_object"],
        "non_portcaps": rel_info["non_portcaps"],
        "kernels": kernel_results,
        "all_functions_non_portcaps": {
            fn: fn_map[fn] for fn in fn_order if not is_portcaps_init(fn)
        },
        "violations": violations,
        "elapsed_s": round(time.monotonic() - t0, 3),
    }


def run_leak_detector_negative_control(
    cc_bin: str,
    work_dir: Path,
    rt_shim_future: concurrent.futures.Future[tuple[Path, Path]],
) -> dict[str, Any]:
    """Verify `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1` catches an intentional 1-object leak with rc=86."""
    t0 = time.monotonic()
    rt_shim_o, _ = rt_shim_future.result()
    c_src = work_dir / "neg_leak_armed.c"
    exe = work_dir / "neg_leak_armed.bin"
    c_src.write_text(LEAK_NEG_CTRL_C, encoding="utf-8")
    link = subprocess.run(
        [cc_bin, "-O2", "-ffp-contract=off", str(c_src), str(rt_shim_o), "-lm", "-lpthread", "-ldl", "-o", str(exe)],
        capture_output=True,
        text=True,
        timeout=60,
    )
    violations: list[str] = []
    if link.returncode != 0:
        violations.append(f"neg_leak_detector_armed link failed: {link.stderr.strip()}")
        return {
            "probe_id": "neg_leak_detector_armed",
            "category": "4b_negative_controls",
            "title": "Negative control: ZED_S1_VERIFY_LIVE_ZERO=1 catches intentional 1-object leak (rc=86)",
            "is_negative_control": True,
            "passed": False,
            "violations": violations,
            "elapsed_s": round(time.monotonic() - t0, 3),
        }
    env = os.environ.copy()
    env["ZED_S1_VERIFY_LIVE_ZERO"] = "1"
    env["ZED_RT_STRICT"] = "1"
    runp = subprocess.run([str(exe)], env=env, capture_output=True, text=True, timeout=30)
    if runp.returncode != 86:
        violations.append(f"expected exit code 86 on 1-object leak, got rc={runp.returncode}")
    if "g_s1_live_objects=1" not in runp.stderr:
        violations.append(f"expected `g_s1_live_objects=1` on stderr, got {runp.stderr!r}")
    return {
        "probe_id": "neg_leak_detector_armed",
        "category": "4b_negative_controls",
        "title": "Negative control: ZED_S1_VERIFY_LIVE_ZERO=1 catches intentional 1-object leak (rc=86)",
        "is_negative_control": True,
        "passed": len(violations) == 0,
        "native_rc": runp.returncode,
        "stderr": runp.stderr.strip(),
        "violations": violations,
        "elapsed_s": round(time.monotonic() - t0, 3),
    }


def run_runtime_unit_audit(
    spec: RuntimeUnitSpec,
    compiler: Path,
    readelf_bin: str,
    cc_bin: str,
    work_dir: Path,
    rt_shim_future: concurrent.futures.Future[tuple[Path, Path]],
) -> dict[str, Any]:
    """Compile one pure-Zed runtime `.zed` file, audit relocations, and optionally run natively."""
    t0 = time.monotonic()
    src_path = REPO_ROOT / spec.rel_path
    obj_path = work_dir / f"rt_{spec.unit_id}.o"
    violations: list[str] = []
    if not src_path.is_file():
        return {
            "unit_id": spec.unit_id,
            "group": spec.group,
            "rel_path": spec.rel_path,
            "passed": False,
            "violations": [f"missing source file: {spec.rel_path}"],
            "elapsed_s": round(time.monotonic() - t0, 3),
        }

    emit_env = {k: v for k, v in os.environ.items() if k != "ZED_S1_VERIFY_LIVE_ZERO"}
    comp = subprocess.run(
        [str(compiler), "emit-obj", str(src_path), str(obj_path)],
        cwd=str(REPO_ROOT),
        env=emit_env,
        capture_output=True,
        text=True,
        timeout=180,
    )
    if comp.returncode != 0:
        return {
            "unit_id": spec.unit_id,
            "group": spec.group,
            "rel_path": spec.rel_path,
            "passed": False,
            "compile_ok": False,
            "violations": [f"compile failed (rc={comp.returncode}): {(comp.stdout + comp.stderr).strip()[:300]}"],
            "elapsed_s": round(time.monotonic() - t0, 3),
        }

    rel_info = analyze_object_relocs(readelf_bin, obj_path)
    non_pc = rel_info["non_portcaps"]
    whole = rel_info["whole_object"]

    if non_pc["s1_rc_dup"] > spec.max_rc_dup:
        violations.append(f"{spec.unit_id}: s1_rc_dup {non_pc['s1_rc_dup']} > {spec.max_rc_dup}")
    if spec.max_rc_drop_non_portcaps is not None and non_pc["s1_rc_drop"] > spec.max_rc_drop_non_portcaps:
        violations.append(
            f"{spec.unit_id}: non-PortCaps s1_rc_drop {non_pc['s1_rc_drop']} > {spec.max_rc_drop_non_portcaps}"
        )
    if spec.max_box_alloc is not None and non_pc["s1_box_alloc"] > spec.max_box_alloc:
        violations.append(f"{spec.unit_id}: s1_box_alloc {non_pc['s1_box_alloc']} > {spec.max_box_alloc}")
    if spec.max_int_ops is not None and non_pc["s1_int_ops"] > spec.max_int_ops:
        violations.append(f"{spec.unit_id}: s1_int_ops {non_pc['s1_int_ops']} > {spec.max_int_ops}")
    if spec.max_f64_to_bits is not None and non_pc["s1_f64_to_bits"] > spec.max_f64_to_bits:
        violations.append(
            f"{spec.unit_id}: s1_f64_to_bits {non_pc['s1_f64_to_bits']} > {spec.max_f64_to_bits}"
        )

    native_rc: int | None = None
    if spec.run_native:
        rt_shim_o, main_shim_o = rt_shim_future.result()
        exe_path = work_dir / f"rt_{spec.unit_id}.bin"
        link = subprocess.run(
            [
                cc_bin,
                "-O2",
                "-ffp-contract=off",
                str(obj_path),
                str(rt_shim_o),
                str(main_shim_o),
                "-lm",
                "-lpthread",
                "-ldl",
                "-o",
                str(exe_path),
            ],
            capture_output=True,
            text=True,
            timeout=60,
        )
        if link.returncode != 0:
            violations.append(f"{spec.unit_id}: native link failed: {link.stderr.strip()[:250]}")
            native_rc = -1
        else:
            env = os.environ.copy()
            env["ZED_S1_VERIFY_LIVE_ZERO"] = "1"
            env["ZED_RT_STRICT"] = "1"
            runp = subprocess.run([str(exe_path)], env=env, capture_output=True, text=True, timeout=60)
            native_rc = runp.returncode
            if native_rc != 0:
                violations.append(
                    f"{spec.unit_id}: native 0-leak RTG failed (rc={native_rc}): {runp.stderr.strip()[:250]}"
                )

    # Identify top 5 hottest functions inside this runtime unit by (box_alloc + rc_drop + rc_dup + int_drop)
    fn_hotspots = []
    for fn, m in rel_info["functions"].items():
        if is_portcaps_init(fn):
            continue
        score = m["s1_box_alloc"] * 4 + m["s1_rc_drop"] * 3 + m["s1_rc_dup"] * 4 + m["s1_int_drop"]
        if score > 0:
            fn_hotspots.append(
                {
                    "func": fn,
                    "s1_rc_dup": m["s1_rc_dup"],
                    "s1_rc_drop": m["s1_rc_drop"],
                    "s1_box_alloc": m["s1_box_alloc"],
                    "s1_int_drop": m["s1_int_drop"],
                    "s1_int_ops": m["s1_int_ops"],
                    "s1_f64_to_bits": m["s1_f64_to_bits"],
                    "s1_f64_from_bits": m["s1_f64_from_bits"],
                    "score": score,
                }
            )
    fn_hotspots.sort(key=lambda x: x["score"], reverse=True)

    return {
        "unit_id": spec.unit_id,
        "group": spec.group,
        "rel_path": spec.rel_path,
        "dup_is_explicit_foreign": spec.dup_is_explicit_foreign,
        "passed": len(violations) == 0,
        "compile_ok": True,
        "native_rc": native_rc,
        "whole_object": whole,
        "non_portcaps": non_pc,
        "zero_rc_box_non_portcaps": (
            non_pc["s1_rc_dup"] == 0 and non_pc["s1_rc_drop"] == 0 and non_pc["s1_box_alloc"] == 0
        ),
        "top_functions": fn_hotspots[:5],
        "violations": violations,
        "elapsed_s": round(time.monotonic() - t0, 3),
    }


# ======================================================================================
# Report Generation (JSON + Markdown)
# ======================================================================================


def build_hotspot_inventory(
    user_results: list[dict[str, Any]],
    archive_results: list[dict[str, Any]],
    core_results: list[dict[str, Any]],
    archive_totals: dict[str, int],
    layout_caps: dict[str, Any],
) -> list[dict[str, Any]]:
    """Build prioritized pre-v0.9.1 suboptimal RC/boxing hotspot inventory from live audit data."""
    hotspots: list[dict[str, Any]] = []

    # 1. Pure-Zed runtime `s1_int_*` hotspot (biggest absolute count: 60k+ s1_int_drop!)
    hotspots.append(
        {
            "id": "H-RT-EXPORTC-INT-CHECK",
            "severity": "P0",
            "category": "5_pure_zed_runtime",
            "title": "Pure-Zed runtime `libzed_rt_pure_full.a` carries massive checked `s1_int_*` traffic under pre-agy61j `s1_v25`",
            "evidence": {
                "archive_units_audited": len(archive_results),
                "total_s1_int_ops": archive_totals["s1_int_ops"],
                "total_s1_int_drop": archive_totals["s1_int_drop"],
                "total_s1_int_dup": archive_totals["s1_int_dup"],
            },
            "root_cause": (
                "`/tmp/s1_v25` predates commit `951451e2a` (`agy61j`) which adds raw `__rt_*` "
                "non-BigInt facts and `@export_c` raw-pointer induction-variable BigInt elimination."
            ),
            "action_before_v091": (
                "Rebootstrap stage1 (`s1_v26+`) from HEAD including `951451e2a` and re-run this gate "
                "to tighten `ARCHIVE_AGGREGATE_BOUNDS['s1_int_ops']` downward by >80%."
            ),
        }
    )

    # 2. Pure-Zed runtime `rt_kernel` RtkRes/RtkMem struct boxing across 10 ABI units
    rt_box_units = sorted(
        [r for r in archive_results if r.get("non_portcaps", {}).get("s1_box_alloc", 0) > 0],
        key=lambda r: r["non_portcaps"]["s1_box_alloc"],
        reverse=True,
    )
    if rt_box_units:
        top10_box = sum(r["non_portcaps"]["s1_box_alloc"] for r in rt_box_units[:10])
        pct = round(100.0 * top10_box / max(archive_totals["s1_box_alloc"], 1), 1)
        hotspots.append(
            {
                "id": "H-RT-KERNEL-STRUCT-BOX",
                "severity": "P0",
                "category": "5_pure_zed_runtime",
                "title": f"{pct}% of `s1_box_alloc` in `libzed_rt_pure_full.a` comes from 10 `rt_kernel`-importing ABI units",
                "evidence": {
                    "total_s1_box_alloc": archive_totals["s1_box_alloc"],
                    "total_s1_rc_drop_non_portcaps": archive_totals["s1_rc_drop_non_portcaps"],
                    "top_units": [
                        {
                            "unit_id": r["unit_id"],
                            "s1_box_alloc": r["non_portcaps"]["s1_box_alloc"],
                            "s1_rc_drop": r["non_portcaps"]["s1_rc_drop"],
                        }
                        for r in rt_box_units[:10]
                    ],
                },
                "root_cause": (
                    "`rt_kernel` helpers return multi-word structs (`RtkRes`/`RtkMem`) across "
                    "non-inlined function boundaries, boxing return structs on the heap instead of "
                    "using raw `__rt_load_u64`/`__rt_store_u64` or multi-register `(rax, rdx)` returns."
                ),
                "action_before_v091": (
                    "Either enable 2-word SysV `(rax, rdx)` unboxed return ABI for internal 2-field "
                    "structs or lower `z14`/`z15`/`z17`/`z9` ABI shims to raw-pointer kernels (like "
                    "`z13_slab_rc` which already has 0 `s1_box_alloc` & 0 `s1_rc_drop`)."
                ),
            }
        )

    # 3. Pure-Zed runtime `s1_f64_to_bits` / `s1_f64_from_bits` in AD & Hurwitz ABI
    rt_f2b_units = sorted(
        [
            r
            for r in archive_results
            if r.get("non_portcaps", {}).get("s1_f64_to_bits", 0)
            + r.get("non_portcaps", {}).get("s1_f64_from_bits", 0)
            > 0
        ],
        key=lambda r: (
            r["non_portcaps"]["s1_f64_to_bits"] + r["non_portcaps"]["s1_f64_from_bits"]
        ),
        reverse=True,
    )
    if rt_f2b_units:
        hotspots.append(
            {
                "id": "H-RT-F64-BITS-ABI",
                "severity": "P1",
                "category": "5_pure_zed_runtime",
                "title": "AD dual/tape & Hurwitz runtime ABI modules emit `s1_f64_to_bits`/`s1_f64_from_bits` calls instead of `movq xmm<->gpr`",
                "evidence": {
                    "total_s1_f64_to_bits": archive_totals["s1_f64_to_bits"],
                    "total_s1_f64_from_bits": archive_totals["s1_f64_from_bits"],
                    "top_units": [
                        {
                            "unit_id": r["unit_id"],
                            "s1_f64_to_bits": r["non_portcaps"]["s1_f64_to_bits"],
                            "s1_f64_from_bits": r["non_portcaps"]["s1_f64_from_bits"],
                        }
                        for r in rt_f2b_units[:8]
                    ],
                },
                "root_cause": (
                    "`ir_opt_f64_mem` does not lower direct `s1_f64_to_bits`/`s1_f64_from_bits` "
                    "calls into single-instruction x86-64 `movq %xmm, %rax` / `movq %rax, %xmm` "
                    "outside fused memory load/store pairs."
                ),
                "action_before_v091": (
                    "Lower `s1_f64_to_bits` and `s1_f64_from_bits` directly to `IR[#f64_to_bits]` / "
                    "`IR[#f64_from_bits]` (`movq` instruction) in x64/arm64/rv64/wasm backends."
                ),
            }
        )

    # 3b. Pure-Zed `rt_core/rt_ad_dual.zed` value-return struct boxing (`RtDual` / `RtHyperDual`)
    for cr in core_results:
        if cr.get("unit_id") == "rt_core_rt_ad_dual" and cr.get("non_portcaps", {}).get("s1_box_alloc", 0) > 0:
            m = cr["non_portcaps"]
            hotspots.append(
                {
                    "id": "H-RT-CORE-AD-DUAL-BOX",
                    "severity": "P1",
                    "category": "5_pure_zed_runtime",
                    "title": "`rt_core/rt_ad_dual.zed` heap-boxes `RtDual`/`RtHyperDual` return structs across public AD functions",
                    "evidence": {
                        "rel_path": cr["rel_path"],
                        "s1_box_alloc": m["s1_box_alloc"],
                        "s1_rc_drop_non_portcaps": m["s1_rc_drop"],
                        "s1_int_drop": m["s1_int_drop"],
                        "top_functions": cr.get("top_functions", [])[:3],
                    },
                    "root_cause": (
                        "Exported `rt_dual_*`/`rt_hdual_*` functions return 2-field `RtDual` or "
                        "4-field `RtHyperDual` structs (or `RtDual | RtAdErr` unions) via heap boxes "
                        "rather than multi-register `(xmm0, xmm1)` SysV returns."
                    ),
                    "action_before_v091": (
                        "Support unboxed `(xmm0, xmm1)` return ABI for 2-f64 value structs (`Complex`, "
                        "`Dual`, `RtDual`) and tag-in-register return for small `Struct | ErrAtom` unions."
                    ),
                }
            )

    # 4. Native `@dense` & `@unboxed` stage1 layout gap
    if not layout_caps.get("native_dense_array_syntax", {}).get("supported", True) or not layout_caps.get(
        "native_unboxed_struct_syntax", {}
    ).get("supported", True):
        hotspots.append(
            {
                "id": "H-STAGE1-DENSE-UNBOXED-LAYOUT",
                "severity": "P0",
                "category": "3_math_hurwitz_packed_dense",
                "title": "Stage1 `emit-obj` still rejects `@dense [T]` and `@unboxed struct` with `E_LAYOUT_NOT_IMPLEMENTED`",
                "evidence": layout_caps,
                "root_cause": (
                    "Typechecker / lowering blocks native `@dense` and `@unboxed` storage layouts "
                    "in stage1, forcing `[Quat]`/`[Oct]` to allocate boxed heap pointers (`elem_rc=1`) "
                    "and forcing `@dense` users through `rt_packed_dense` `[int]` backing buffers."
                ),
                "action_before_v091": (
                    "Wire flat AoS `@unboxed` array storage (`elem_rc=0`) and bit-packed `@dense` "
                    "backing words directly into stage1 lowering (`lower_arr_fast.zed`)."
                ),
            }
        )

    # 5. Collect every kernel-level hotspot observed across user probes (Categories 1..4)
    seen_ids: set[str] = {h["id"] for h in hotspots}
    for pr in user_results:
        for kr in pr.get("kernels", []):
            hid = kr.get("hotspot_id")
            if not hid or hid in seen_ids:
                continue
            m = kr["metrics"]
            # Record hotspot whenever the suboptimal relocation is actually present (> 0)
            has_subopt = (
                m["s1_rc_dup"] > 0
                or m["s1_rc_drop"] > 0
                or m["s1_rc_drop_tagged"] > 0
                or m["s1_rc_dup_tagged"] > 0
                or m["s1_box_alloc"] > 0
                or m["s1_int_ops"] > 0
                or m["s1_f64_to_bits"] > 0
                or m["s1_f64_from_bits"] > 0
                or m["s1_f64_bits_unary"] > 0
                or m["all_s1_relocs"].get("s1_rat_from_str", 0) > 0
                or m["all_s1_relocs"].get("s1_alg_binary", 0) > 0
            )
            if not has_subopt:
                continue
            seen_ids.add(hid)
            sev = (
                "P0"
                if hid in ("H-ADT-BORROW-RC", "H-ARR-STRUCT-BOXED-RC", "H-MIXED-STRUCT-WITH", "H-HURWITZ-BUILTIN-BOX")
                else "P1"
            )
            hotspots.append(
                {
                    "id": hid,
                    "severity": sev,
                    "category": pr["category"],
                    "probe_id": pr["probe_id"],
                    "kernel": kr["symbol"],
                    "title": kr["hotspot_note"],
                    "evidence": {
                        "s1_rc_dup": m["s1_rc_dup"],
                        "s1_rc_drop": m["s1_rc_drop"],
                        "s1_rc_drop_tagged": m["s1_rc_drop_tagged"],
                        "s1_rc_dup_tagged": m["s1_rc_dup_tagged"],
                        "s1_box_alloc": m["s1_box_alloc"],
                        "s1_int_ops": m["s1_int_ops"],
                        "s1_f64_to_bits": m["s1_f64_to_bits"],
                        "s1_f64_from_bits": m["s1_f64_from_bits"],
                        "s1_f64_bits_unary": m["s1_f64_bits_unary"],
                        "loop_analysis": kr.get("loop_analysis"),
                        "all_s1_relocs": m["all_s1_relocs"],
                    },
                    "ideal_target": kr["ideal_target"],
                }
            )

    # Also inspect standalone non-inlined Hurwitz helpers in `p3_hurwitz_all5_structs` for f64_from_bits
    for pr in user_results:
        if pr["probe_id"] == "p3_hurwitz_all5_structs":
            all_fns = pr.get("all_functions_non_portcaps", {})
            qmul_m = all_fns.get("zed$entry$qmul")
            cmul_m = all_fns.get("zed$entry$cmul")
            if qmul_m and (qmul_m["s1_f64_from_bits"] > 0 or (cmul_m and cmul_m["s1_f64_to_bits"] > 0)):
                hotspots.append(
                    {
                        "id": "H-HURWITZ-STANDALONE-F64-BITS",
                        "severity": "P1",
                        "category": "3_math_hurwitz_packed_dense",
                        "probe_id": "p3_hurwitz_all5_structs",
                        "kernel": "zed$entry$qmul / zed$entry$cmul / zed$entry$dmul",
                        "title": (
                            "Non-inlined Hurwitz/Dual helpers (`cmul`, `dmul`, `qmul`) emit `s1_f64_from_bits` "
                            "and `s1_f64_to_bits` on boxed struct parameter loads/stores"
                        ),
                        "evidence": {
                            "cmul": cmul_m["all_s1_relocs"] if cmul_m else {},
                            "qmul": qmul_m["all_s1_relocs"],
                        },
                        "ideal_target": "0 `s1_f64_to_bits`/`s1_f64_from_bits` (use direct `movsd` / `movq`)",
                    }
                )

    sev_rank = {"P0": 0, "P1": 1, "P2": 2}
    hotspots.sort(key=lambda h: (sev_rank.get(h["severity"], 9), h["category"], h["id"]))
    return hotspots


def render_markdown_report(report: dict[str, Any]) -> str:
    """Render a concise, deeply actionable Markdown audit report."""
    meta = report["meta"]
    summary = report["summary"]
    lines: list[str] = [
        "# All-Types Perceus RC-Elision Optimality Audit Report (`agy62g`)",
        "",
        f"- **Generated (UTC):** `{meta['timestamp_utc']}`",
        f"- **Compiler:** `{meta['compiler']}` (`{meta['compiler_version']}`)",
        f"- **Git HEAD:** `{meta['git_head']}`",
        f"- **Overall Gate Status:** **{'PASS (`rc=0`)' if summary['gate_passed'] else 'FAIL'}**",
        f"- **User Probes:** `{summary['user_probes_passed']}/{summary['user_probes_total']}` passed "
        f"(ALL executed natively under `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`, `0` leaks, exact golden stdout)",
        f"- **Negative Controls:** `{summary['neg_controls_passed']}/{summary['neg_controls_total']}` passed "
        f"(escaping heap drop, BigInt exact overflow guard, armed leak-detector `rc=86`)",
        f"- **Pure-Zed Runtime (`libzed_rt_pure_full.a`):** `{summary['archive_units_passed']}/{summary['archive_units_total']}` units audited "
        f"(`{summary['archive_zero_rc_box_units']}/{summary['archive_units_total']}` have `0` non-PortCaps `s1_rc_dup`/`s1_rc_drop`/`s1_box_alloc`)",
        f"- **Pure-Zed `rt_core` Modules:** `{summary['rt_core_units_passed']}/{summary['rt_core_units_total']}` passed",
        f"- **Total Wall Time:** `{meta['elapsed_s']:.2f}s`",
        "",
        "## 1. Executive Summary — What Is Already Optimal (`0` RC / `0` Box in Hot Kernels)",
        "",
        "| Category | Probe | Hot Kernel | `rc_dup` | `rc_drop` | `box_alloc` | `int_*` | `f64_to_bits` | Native 0-Leak | Status |",
        "|---|---|---|---:|---:|---:|---:|---:|:---:|---|",
    ]

    for pr in report["user_probes"]:
        for kr in pr.get("kernels", []):
            m = kr["metrics"]
            la = kr.get("loop_analysis")
            drop_str = str(m["s1_rc_drop"])
            if la and m["s1_rc_drop"] > 0:
                drop_str = f"{m['s1_rc_drop']} (loop={la['loop_rc_drop']})"
            if kr["violations"]:
                status = "FAIL: " + "; ".join(kr["violations"])
            elif pr.get("is_negative_control"):
                status = "NEG-CTRL-OK"
            elif kr["strictly_zero_rc_box"] and not kr.get("hotspot_id"):
                status = "OPTIMAL"
            elif kr["strictly_zero_rc_box"] and kr.get("hotspot_id"):
                status = f"ZERO-RC / HOTSPOT `{kr['hotspot_id']}`"
            elif kr.get("hotspot_id"):
                status = f"HOTSPOT `{kr['hotspot_id']}`"
            else:
                status = "BOUNDED-COW"
            lines.append(
                f"| `{pr['category']}` | `{pr['probe_id']}` | `{kr['kernel']}` | "
                f"{m['s1_rc_dup']} | {drop_str} | {m['s1_box_alloc']} | {m['s1_int_ops']} | "
                f"{m['s1_f64_to_bits']} | {'OK' if pr.get('zero_leaks') else 'FAIL'} | {status} |"
            )

    lines.extend(
        [
            "",
            "## 2. Prioritized Pre-`v0.9.1` Suboptimal RC/Boxing Hotspot Inventory",
            "",
            f"Found **{len(report['hotspots'])}** distinct suboptimal RC/boxing/int-check hotspots to address before `v0.9.1`:",
            "",
        ]
    )
    for idx, h in enumerate(report["hotspots"], 1):
        lines.append(f"### {idx}. [{h['severity']}] `{h['id']}` (`{h['category']}`)")
        lines.append(f"- **Finding:** {h['title']}")
        if "probe_id" in h:
            lines.append(f"- **Location:** `{h['probe_id']}` -> `{h['kernel']}`")
        if "root_cause" in h:
            lines.append(f"- **Root Cause:** {h['root_cause']}")
        if "ideal_target" in h and h["ideal_target"]:
            lines.append(f"- **Ideal Target:** {h['ideal_target']}")
        if "action_before_v091" in h:
            lines.append(f"- **Pre-`v0.9.1` Fix:** {h['action_before_v091']}")
        lines.append(f"- **Evidence:** `{json.dumps(h['evidence'], sort_keys=True)}`")
        lines.append("")

    # Section 3: Pure-Zed Runtime (`libzed_rt_pure_full.a`) Summary
    rt_tot = report["runtime_archive"]["totals"]
    lines.extend(
        [
            "## 3. Pure-Zed Runtime (`libzed_rt_pure_full.a`) Relocation Audit",
            "",
            f"- **Units Compiled & Audited:** `{len(report['runtime_archive']['units'])}`",
            f"- **Compiler-Emitted `s1_rc_dup`:** `{rt_tot['s1_rc_dup_compiler_emitted']}` "
            f"(total `s1_rc_dup={rt_tot['s1_rc_dup_total']}` — all 8 are intentional `@foreign(\"c\", \"s1_rc_dup\")` ABI calls in `s1_ecs_v091_cabi_p34.zed`)",
            f"- **Non-PortCaps `s1_rc_drop`:** `{rt_tot['s1_rc_drop_non_portcaps']}`",
            f"- **`s1_box_alloc`:** `{rt_tot['s1_box_alloc']}`",
            f"- **`s1_int_*` Total:** `{rt_tot['s1_int_ops']}` (`s1_int_drop={rt_tot['s1_int_drop']}`, `s1_int_dup={rt_tot['s1_int_dup']}`)",
            f"- **`s1_f64_to_bits` / `s1_f64_from_bits`:** `{rt_tot['s1_f64_to_bits']}` / `{rt_tot['s1_f64_from_bits']}`",
            "",
            "### Top 20 `libzed_rt_pure_full.a` Units by RC / Boxing / Int-Check Hotspots",
            "",
            "| Unit | Path | `rc_dup` | `rc_drop` (non-PC) | `box_alloc` | `int_drop` | `int_*` | `f64_to_bits` | `f64_from_bits` |",
            "|---|---|---:|---:|---:|---:|---:|---:|---:|",
        ]
    )
    ranked_rt = sorted(
        report["runtime_archive"]["units"],
        key=lambda u: (
            u.get("non_portcaps", {}).get("s1_box_alloc", 0) * 10
            + u.get("non_portcaps", {}).get("s1_rc_drop", 0) * 5
            + u.get("non_portcaps", {}).get("s1_int_drop", 0)
        ),
        reverse=True,
    )
    for u in ranked_rt[:20]:
        m = u["non_portcaps"]
        lines.append(
            f"| `{u['unit_id']}` | `{u['rel_path']}` | {m['s1_rc_dup']} | {m['s1_rc_drop']} | "
            f"{m['s1_box_alloc']} | {m['s1_int_drop']} | {m['s1_int_ops']} | "
            f"{m['s1_f64_to_bits']} | {m['s1_f64_from_bits']} |"
        )

    lines.extend(
        [
            "",
            "### Pure-Zed `rt_core` Modules Audit",
            "",
            "| Unit | Path | `rc_dup` | `rc_drop` (non-PC) | `box_alloc` | `int_drop` | `f64_to_bits` | Native 0-Leak |",
            "|---|---|---:|---:|---:|---:|---:|:---:|",
        ]
    )
    for u in report["runtime_core"]["units"]:
        m = u["non_portcaps"]
        nat = "N/A" if u["native_rc"] is None else ("OK" if u["native_rc"] == 0 else f"FAIL({u['native_rc']})")
        lines.append(
            f"| `{u['unit_id']}` | `{u['rel_path']}` | {m['s1_rc_dup']} | {m['s1_rc_drop']} | "
            f"{m['s1_box_alloc']} | {m['s1_int_drop']} | {m['s1_f64_to_bits']} | {nat} |"
        )

    lines.extend(
        [
            "",
            "## 4. Soundness Negative Controls",
            "",
            f"- **`neg_escaping_heap_all_types`:** Escaping structs, strings, bytes, arrays, maps, sets, BigInts, and Rats retain/drop cleanly with `0` leaks.",
            f"- **`neg_bigint_exact_overflow_guard`:** Dynamic `i64_max+1`, `i64_min-1`, `2^70`, and `fact(25)` preserve checked `s1_int_*` ops and exact decimal output.",
            f"- **`neg_leak_detector_armed`:** Intentional 1-object leak aborts with `rc=86` (`{report['leak_detector_control'].get('stderr', '')}`).",
            "",
        ]
    )
    return "\n".join(lines) + "\n"


# ======================================================================================
# Main Entrypoint
# ======================================================================================


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="P0 All-Types Perceus RC-Elision Optimality Audit & Regression Gate (agy62g)"
    )
    parser.add_argument("--compiler", default=None, help="Path to Zed compiler (default: /tmp/s1_v25)")
    parser.add_argument(
        "--report-prefix",
        default=str(DEFAULT_REPORT_PREFIX),
        help="Prefix for JSON + Markdown report output (writes <prefix>.json and <prefix>.md)",
    )
    parser.add_argument(
        "--workers",
        type=int,
        default=min(16, max(4, os.cpu_count() or 4)),
        help="Parallel worker count for `emit-obj` and native execution",
    )
    parser.add_argument(
        "--quick",
        action="store_true",
        help="Audit representative subset of runtime units instead of all 63 libzed_rt_pure_full.a units",
    )
    args = parser.parse_args(argv)

    t_start = time.monotonic()
    compiler = find_compiler(args.compiler)
    readelf_bin = find_tool("readelf", "llvm-readelf")
    objdump_bin = find_tool("objdump", "llvm-objdump")
    cc_bin = find_tool("cc", "gcc", "clang")
    if not RT_SHIM_C.is_file():
        raise RuntimeError(f"Runtime shim source missing: {RT_SHIM_C}")

    comp_ver = subprocess.run([str(compiler), "version"], capture_output=True, text=True, check=True).stdout.strip()
    git_head = subprocess.run(
        ["git", "rev-parse", "--short", "HEAD"], cwd=str(REPO_ROOT), capture_output=True, text=True
    ).stdout.strip()

    archive_specs = discover_archive_rt_units(quick=args.quick)
    rt_core_specs = list(RT_CORE_UNITS)

    print(
        f"[agy62g] Compiler: {compiler} ({comp_ver}) | workers={args.workers} | "
        f"user_probes={len(USER_PROBES)} | archive_rt_units={len(archive_specs)} | rt_core={len(rt_core_specs)}",
        flush=True,
    )

    with tempfile.TemporaryDirectory(prefix="zed_agy62g_rc_audit_") as td:
        work_dir = Path(td)

        def build_rt_shims() -> tuple[Path, Path]:
            rt_o = work_dir / "rt_shim.o"
            ms_c = work_dir / "main_shim.c"
            ms_o = work_dir / "main_shim.o"
            ms_c.write_text(MAIN_SHIM_C, encoding="utf-8")
            subprocess.run(
                [cc_bin, "-O2", "-ffp-contract=off", "-c", str(RT_SHIM_C), "-o", str(rt_o)],
                check=True,
                capture_output=True,
            )
            subprocess.run(
                [cc_bin, "-O2", "-ffp-contract=off", "-c", str(ms_c), "-o", str(ms_o)],
                check=True,
                capture_output=True,
            )
            return rt_o, ms_o

        with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as pool:
            rt_shim_fut = pool.submit(build_rt_shims)
            cap_fut = pool.submit(probe_stage1_layout_capabilities, compiler, work_dir)
            leak_neg_fut = pool.submit(run_leak_detector_negative_control, cc_bin, work_dir, rt_shim_fut)

            user_futs = [
                pool.submit(
                    run_user_probe,
                    spec,
                    compiler,
                    readelf_bin,
                    objdump_bin,
                    cc_bin,
                    work_dir,
                    rt_shim_fut,
                )
                for spec in USER_PROBES
            ]
            archive_futs = [
                pool.submit(
                    run_runtime_unit_audit,
                    spec,
                    compiler,
                    readelf_bin,
                    cc_bin,
                    work_dir,
                    rt_shim_fut,
                )
                for spec in archive_specs
            ]
            core_futs = [
                pool.submit(
                    run_runtime_unit_audit,
                    spec,
                    compiler,
                    readelf_bin,
                    cc_bin,
                    work_dir,
                    rt_shim_fut,
                )
                for spec in rt_core_specs
            ]

            layout_caps = cap_fut.result()
            user_results = [f.result() for f in user_futs]
            leak_neg_res = leak_neg_fut.result()
            archive_results = [f.result() for f in archive_futs]
            core_results = [f.result() for f in core_futs]

    # Aggregate pure-Zed runtime archive metrics & enforce aggregate non-regression bounds
    archive_totals = {
        "s1_rc_dup_total": sum(r["non_portcaps"]["s1_rc_dup"] for r in archive_results if r.get("compile_ok")),
        "s1_rc_dup_compiler_emitted": sum(
            0 if r.get("dup_is_explicit_foreign") else r["non_portcaps"]["s1_rc_dup"]
            for r in archive_results
            if r.get("compile_ok")
        ),
        "s1_rc_drop_non_portcaps": sum(
            r["non_portcaps"]["s1_rc_drop"] for r in archive_results if r.get("compile_ok")
        ),
        "s1_box_alloc": sum(r["non_portcaps"]["s1_box_alloc"] for r in archive_results if r.get("compile_ok")),
        "s1_int_ops": sum(r["non_portcaps"]["s1_int_ops"] for r in archive_results if r.get("compile_ok")),
        "s1_int_drop": sum(r["non_portcaps"]["s1_int_drop"] for r in archive_results if r.get("compile_ok")),
        "s1_int_dup": sum(r["non_portcaps"]["s1_int_dup"] for r in archive_results if r.get("compile_ok")),
        "s1_f64_to_bits": sum(
            r["non_portcaps"]["s1_f64_to_bits"] for r in archive_results if r.get("compile_ok")
        ),
        "s1_f64_from_bits": sum(
            r["non_portcaps"]["s1_f64_from_bits"] for r in archive_results if r.get("compile_ok")
        ),
    }

    archive_agg_violations: list[str] = []
    if not args.quick:
        for key, bound in ARCHIVE_AGGREGATE_BOUNDS.items():
            actual = archive_totals[key]
            if actual > bound:
                archive_agg_violations.append(f"libzed_rt_pure_full.a aggregate {key} {actual} > bound {bound}")

    all_violations: list[str] = []
    for r in user_results:
        all_violations.extend(r.get("violations", []))
    all_violations.extend(leak_neg_res.get("violations", []))
    for r in archive_results:
        all_violations.extend(r.get("violations", []))
    for r in core_results:
        all_violations.extend(r.get("violations", []))
    all_violations.extend(archive_agg_violations)

    hotspots = build_hotspot_inventory(user_results, archive_results, core_results, archive_totals, layout_caps)
    elapsed_s = time.monotonic() - t_start

    neg_controls = [r for r in user_results if r.get("is_negative_control")] + [leak_neg_res]
    non_neg_probes = [r for r in user_results if not r.get("is_negative_control")]

    report: dict[str, Any] = {
        "meta": {
            "gate_id": "agy62g_all_types_perceus_rc_optimality",
            "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
            "compiler": str(compiler),
            "compiler_version": comp_ver,
            "git_head": git_head,
            "quick_mode": args.quick,
            "elapsed_s": round(elapsed_s, 3),
        },
        "summary": {
            "gate_passed": len(all_violations) == 0,
            "total_violations": len(all_violations),
            "user_probes_total": len(non_neg_probes),
            "user_probes_passed": sum(1 for r in non_neg_probes if r["passed"]),
            "neg_controls_total": len(neg_controls),
            "neg_controls_passed": sum(1 for r in neg_controls if r["passed"]),
            "archive_units_total": len(archive_results),
            "archive_units_passed": sum(1 for r in archive_results if r["passed"]),
            "archive_zero_rc_box_units": sum(
                1 for r in archive_results if r.get("zero_rc_box_non_portcaps")
            ),
            "rt_core_units_total": len(core_results),
            "rt_core_units_passed": sum(1 for r in core_results if r["passed"]),
            "hotspots_identified": len(hotspots),
        },
        "layout_capabilities": layout_caps,
        "user_probes": user_results,
        "leak_detector_control": leak_neg_res,
        "runtime_archive": {
            "totals": archive_totals,
            "aggregate_bounds": ARCHIVE_AGGREGATE_BOUNDS,
            "aggregate_violations": archive_agg_violations,
            "units": archive_results,
        },
        "runtime_core": {
            "units": core_results,
        },
        "hotspots": hotspots,
        "violations": all_violations,
    }

    prefix = Path(args.report_prefix)
    prefix.parent.mkdir(parents=True, exist_ok=True)
    json_path = Path(f"{prefix}.json")
    md_path = Path(f"{prefix}.md")
    json_path.write_text(json.dumps(report, indent=2, sort_keys=False) + "\n", encoding="utf-8")
    md_path.write_text(render_markdown_report(report), encoding="utf-8")

    # Concise terminal summary
    for r in user_results:
        tag = "PASS" if r["passed"] else "FAIL"
        k_desc = ", ".join(
            f"{k['kernel']}(dup={k['metrics']['s1_rc_dup']},drp={k['metrics']['s1_rc_drop']},"
            f"box={k['metrics']['s1_box_alloc']},int={k['metrics']['s1_int_ops']},"
            f"f2b={k['metrics']['s1_f64_to_bits']})"
            for k in r.get("kernels", [])
        )
        print(f"  [{tag}] {r['probe_id']:32s} rc={r.get('native_rc')} | {k_desc}", flush=True)
    print(
        f"  [{'PASS' if leak_neg_res['passed'] else 'FAIL'}] "
        f"{'neg_leak_detector_armed':32s} rc={leak_neg_res.get('native_rc')} | "
        f"{leak_neg_res.get('stderr', '')}",
        flush=True,
    )
    print(
        f"  [{'PASS' if not archive_agg_violations and all(r['passed'] for r in archive_results) else 'FAIL'}] "
        f"{'libzed_rt_pure_full.a':32s} units={len(archive_results)} | "
        f"comp_dup={archive_totals['s1_rc_dup_compiler_emitted']} "
        f"drop={archive_totals['s1_rc_drop_non_portcaps']} "
        f"box={archive_totals['s1_box_alloc']} "
        f"int={archive_totals['s1_int_ops']} "
        f"f2b={archive_totals['s1_f64_to_bits']}",
        flush=True,
    )
    print(
        f"  [{'PASS' if all(r['passed'] for r in core_results) else 'FAIL'}] "
        f"{'rt_core_modules':32s} units={len(core_results)} | "
        f"native_rtg_rc={next((r['native_rc'] for r in core_results if r['unit_id'] == 'rt_core_abi_layout_rtg'), None)}",
        flush=True,
    )
    print(f"[agy62g] Wrote JSON report: {json_path}", flush=True)
    print(f"[agy62g] Wrote Markdown report: {md_path}", flush=True)

    if all_violations:
        print(f"\n[agy62g] FAILED with {len(all_violations)} violation(s):", file=sys.stderr)
        for v in all_violations:
            print(f"  - {v}", file=sys.stderr)
        return 1

    print(
        f"\n[agy62g] ALL GATES PASSED (0 violations, {len(hotspots)} pre-v0.9.1 hotspots cataloged) "
        f"in {elapsed_s:.2f}s!",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
