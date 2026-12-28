#!/usr/bin/env python3
"""Stage Z20g Authoritative Differential C-Runtime vs Pure-Zed-Runtime Parity &
Self-Host Zero-C-Shim Final Gate (`scripts/stage_z20g_zero_c_shim_final_gate.py`).

Verifies all 5 Stage Z20g exit gates required prior to physically removing legacy C shims
(`rt_shim.c`, `rt_shim_ecs_v091.h`, `mcp_tty_bridge.c`):

1. Gate 1 (Archive Integrity):
   Builds the unified `libzed_rt_pure.a` + `zed_start.o` via
   `stage_z20d_zero_c_shim_cutover_gate.build_full_unified_archive(...)` and proves:
   - 0 duplicate global symbols under `--whole-archive` (NO `-z muldefs`)
   - 0 unresolved internal undefs
   - 0 forbidden libc / rt_shim / mcp_tty_bridge / main_shim undefs or defs
   - Live `ld.lld -static -nostdlib --whole-archive` link + `env -i` execution + leak-trap rc=86 proof

2. Gate 2 (Differential C-Runtime vs Pure-Zed-Runtime Bit-Exact Parity / Post-Delete Pure-Zed):
   Compiles 14 real end-to-end Zed programs ONCE (`emit-obj`) and:
   - Pre-delete (when `rt_shim.c` exists): links + runs EACH binary BOTH ways:
     - (A) Legacy `rt_shim.c + cc` (`main_shim.c` enforcing `s1_rc_live_objects() == 0`)
     - (B) Pure-Zed zero-C-shim `ld.lld -static -nostdlib` against `libzed_rt_pure.a + zed_start.o`
           under `env -i` (plus controlled minimal env for the env-var parity case)
     and asserts bit-exact identical stdout, stderr, and exit code, `0 NEEDED`, `0 PT_INTERP`,
     `0` forbidden C-shim/libc symbols, and `g_s1_live_objects == 0` across all 14 programs.
   - Post-delete (when `rt_shim.c` has been physically removed): links + audits + runs all 14
     programs purely with `ld.lld -static -nostdlib` against `libzed_rt_pure.a + zed_start.o`
     under `env -i` (ZERO `cc`, ZERO C shims), verifying expected rc, output markers, empty
     stderr, `0 NEEDED`, `0 PT_INTERP`, and `g_s1_live_objects == 0`.
   Covers all 4 D538 programs (`fact(25)`, `grow(3, 70)`, const-list `.push()`,
   `[3, 1, 2].map((x: int) -> x * 2).filter((x: int) -> x > 2)`), Map, Set, String, Bytes,
   Rat, f64 IEEE-754 (`-0.0 == 0.0`, `NaN != NaN`), closures, file-exists/read/write in `mktemp -d`,
   CLI `MainArgs` argv + env var handling, and non-zero exit code / structs CoW.

3. Gate 3 (Negative Control):
   Proves linking a Zed program referencing a nonexistent C symbol (`__bogus_libc_sym`)
   FAILS closed under `ld.lld -static -nostdlib` (both normal archive and `--whole-archive`).

4. Gate 4 (Self-Host Compiler Zero-C-Shim Symbol Closure):
   Emits `zed/selfhost/stage1_driver/main.zed` (or uses `--stage1-obj`) and verifies its exact
   `nm -u` against `libzed_rt_pure.a + zed_start.o`, reporting every single remaining undefined
   symbol (must be 0; with `--skip-selfhost-link`, runs fast Stage Z20d closure audit instead).

5. Gate 5 (Live Static Zero-C-Shim Self-Host Execution):
   When Gate 4 has 0 missing symbols (and `--skip-selfhost-link` is not set), statically links
   `stage1_o` (`zed/selfhost/stage1_driver/main.zed`) via `ld.lld -static -nostdlib` against
   `libzed_rt_pure.a + zed_start.o` (`0 NEEDED`, `0 PT_INTERP`, `0` forbidden symbols) and executes
   `--version`, `check`, and `emit-obj` (plus Gen-2 static pure-Zed link & run of the emitted `.o`)
   under `env -i` with `rc=0` and `g_s1_live_objects == 0`:
   - Pre-delete (when `rt_shim.c` exists): links the EXACT SAME `stage1_o` with `rt_shim.c` and
     asserts bit-exact identical `--version`, `check`, `emit-obj` stdout/stderr AND bit-exact
     identical emitted ELF64 `.o` bytes between pure-Zed RT and legacy C-shim RT!
   - Post-delete (when `rt_shim.c` has been physically deleted): validates `--version`, `check`,
     `emit-obj`, and Gen-2 static pure-Zed execution cleanly with ZERO `cc` / ZERO C-shim deps.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import dataclasses
import difflib
import hashlib
import json
import os
import platform
import shutil
import stat
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import stage_z20d_zero_c_shim_cutover_gate as z20d  # noqa: E402

DEFAULT_TIMEOUT_SECS = 120
DEFAULT_SELFHOST_TIMEOUT_SECS = 900
LEGACY_RT_SHIM_REL = "zed/selfhost/stage1_driver/rt_shim.c"


def has_legacy_rt_shim(repo_root: Path) -> bool:
    return (repo_root / LEGACY_RT_SHIM_REL).is_file()

LEGACY_MAIN_SHIM_C = r"""
#include <stdint.h>

extern void s1_init_argv(int argc, char **argv);
extern int64_t zed_main(int64_t m);
extern int64_t s1_int_return_main(int64_t v);

int main(int argc, char **argv) {
    s1_init_argv(argc, argv);
    int64_t raw = zed_main(0);
    int64_t rc = s1_int_return_main(raw);
    return (int)(rc & 0xff);
}
"""

WHOLE_ARCHIVE_PROBE_ZED = """PortCaps = [];

main() -> int {
    _ = writeStdout("Z20G_WHOLE_ARCHIVE_OK\\n");
    0
}
"""

LEAK_TRAP_PROBE_ZED = """PortCaps = [];

@foreign("c", "slab_alloc_raw")
local raw_slab_alloc: (nbytes: int, meta: int) -> int;

main() -> int {
    p = raw_slab_alloc(48, 0);
    if p != 0 { 0 } else { 2 }
}
"""

NEGATIVE_CTRL_ZED = """PortCaps = [];

@foreign("c", "__bogus_libc_sym")
local bogus_libc_call: (x: int) -> int;

main() -> int = bogus_libc_call(1);
"""

SELFHOST_CHECK_TEST_ZED = """PortCaps = [];

local square(x: int) -> int = x * x;

main() -> int {
    xs = [1, 2, 3, 4];
    total = loop i {
        initial .acc = 0;
        while i < xs.len;
        v = xs[i] else #outOfBounds -> 0;
        acc' = acc + square(v);
    }.acc;
    if total == 30 { 0 } else { 1 }
}
"""


@dataclasses.dataclass(frozen=True)
class ParityRunSpec:
    label: str
    argv: tuple[str, ...]
    env: dict[str, str]
    expected_rc: int
    must_contain: str
    needs_mktemp_dir: bool = False


@dataclasses.dataclass(frozen=True)
class ParityProgram:
    name: str
    description: str
    source: str
    runs: tuple[ParityRunSpec, ...]


PARITY_PROGRAMS: tuple[ParityProgram, ...] = (
    ParityProgram(
        name="p01_d538_fact25",
        description="D538 #1: fact(25) recursive BigInt factorial, div/mod, negation",
        source="""PortCaps = [];

local fact(n: int) -> int = if n <= 1 { 1 } else { n * fact(n - 1) };

main() -> int {
    f25 = fact(25);
    f24 = fact(24);
    q = f25 div f24 else #divByZero -> -1;
    r = f25 mod 1000000 else #divByZero -> -1;
    nf = 0 - f25;
    _ = writeStdout("fact25=${f25} q=${q} r=${r} neg=${nf}\\n");
    if f25 == 15511210043330985984000000 && q == 25 && r == 0 && nf + f25 == 0 { 0 } else { 11 }
}
""",
        runs=(
            ParityRunSpec(
                label="default",
                argv=(),
                env={},
                expected_rc=0,
                must_contain="fact25=15511210043330985984000000 q=25 r=0 neg=-15511210043330985984000000\n",
            ),
        ),
    ),
    ParityProgram(
        name="p02_d538_grow_3_70",
        description="D538 #2: grow(3, 70) exponential BigInt and 2^70 identity",
        source="""PortCaps = [];

local grow(a: int, n: int) -> int = if n <= 0 { a } else { grow(a * 2, n - 1) };

main() -> int {
    g = grow(3, 70);
    p70 = 2 ^ 70;
    diff = g - 3 * p70;
    q = g div p70 else #divByZero -> -1;
    _ = writeStdout("grow=${g} pow70=${p70} diff=${diff} q=${q}\\n");
    if diff == 0 && q == 3 { 0 } else { 12 }
}
""",
        runs=(
            ParityRunSpec(
                label="default",
                argv=(),
                env={},
                expected_rc=0,
                must_contain="grow=3541774862152233910272 pow70=1180591620717411303424 diff=0 q=3\n",
            ),
        ),
    ),
    ParityProgram(
        name="p03_d538_const_list_push",
        description="D538 #3: top-level const-list .push() CoW isolation and loop push",
        source="""PortCaps = [];

CONST_XS = [1, 2, 3];

local join_ints(xs: [int]) -> Utf8String = loop i {
    initial .out = "";
    while i < xs.len;
    v = xs[i] else #outOfBounds -> -999;
    sep = if i == 0 { "" } else { "," };
    out' = out ++ sep ++ "${v}";
}.out;

main() -> int {
    a = CONST_XS.push(4).push(5);
    b = CONST_XS.push(99);
    c = loop i {
        initial .acc = CONST_XS;
        while i < 4;
        acc' = acc.push((i + 1) * 10);
    }.acc;
    _ = writeStdout("base=" ++ join_ints(CONST_XS) ++ " a=" ++ join_ints(a) ++ " b=" ++ join_ints(b) ++ " c=" ++ join_ints(c) ++ "\\n");
    if CONST_XS.len == 3 && a.len == 5 && b.len == 4 && c.len == 7 { 0 } else { 13 }
}
""",
        runs=(
            ParityRunSpec(
                label="default",
                argv=(),
                env={},
                expected_rc=0,
                must_contain="base=1,2,3 a=1,2,3,4,5 b=1,2,3,99 c=1,2,3,10,20,30,40\n",
            ),
        ),
    ),
    ParityProgram(
        name="p04_d538_map_filter_hof",
        description="D538 #4: [3, 1, 2].map((x: int) -> x * 2).filter((x: int) -> x > 2) + foldl",
        source="""PortCaps = [];

main() -> int {
    xs = [3, 1, 2].map((x: int) -> x * 2).filter((x: int) -> x > 2);
    k = 5;
    ys = [1, 2, 3, 4, 5].map((x: int) -> x + k).filter((x: int) -> x mod 2 == 0);
    total = ys.foldl(0, (acc: int, v: int) -> acc + v);
    x0 = xs[0] else #outOfBounds -> -1;
    x1 = xs[1] else #outOfBounds -> -1;
    _ = writeStdout("d538=[${x0},${x1}] len=${xs.len} ylen=${ys.len} sum=${total}\\n");
    if xs.len == 2 && x0 == 6 && x1 == 4 && ys.len == 3 && total == 24 { 0 } else { 14 }
}
""",
        runs=(
            ParityRunSpec(
                label="default",
                argv=(),
                env={},
                expected_rc=0,
                must_contain="d538=[6,4] len=2 ylen=3 sum=24\n",
            ),
        ),
    ),
    ParityProgram(
        name="p05_map_int_and_str",
        description="Map(int, int) & Map(Utf8String, int) set/overwrite/remove/get/rehash",
        source="""PortCaps = [];

main() -> int {
    m0: int ->? int = Map();
    m1 = loop i {
        initial .m = m0;
        while i < 80;
        m' = m.set(i, i * i + 1);
    }.m;
    m2 = m1.set(10, 9999).remove(0).remove(79).remove(999);
    sm0: Utf8String ->? int = Map();
    sm1 = sm0.set("alpha", 11).set("beta", 22).set("gamma", 33).set("beta", 222).remove("alpha");
    v10 = m2.get(10) else #notFound -> -1;
    v7 = m2[7] else #notFound -> -1;
    v0 = m2.get(0) else #notFound -> -77;
    sb = sm1.get("be" ++ "ta") else #notFound -> -1;
    sg = sm1["gamma"] else #notFound -> -1;
    _ = writeStdout("mlen=${m2.len} v10=${v10} v7=${v7} v0=${v0} smlen=${sm1.len} sb=${sb} sg=${sg} has0=${m2.contains(0)} hasb=${sm1.contains("beta")}\\n");
    if m2.len == 78 && v10 == 9999 && v7 == 50 && v0 == -77 && sm1.len == 2 && sb == 222 && sg == 33 { 0 } else { 15 }
}
""",
        runs=(
            ParityRunSpec(
                label="default",
                argv=(),
                env={},
                expected_rc=0,
                must_contain="mlen=78 v10=9999 v7=50 v0=-77 smlen=2 sb=222 sg=33 has0=false hasb=true\n",
            ),
        ),
    ),
    ParityProgram(
        name="p06_set_algebra",
        description="Set(int) & Set(Utf8String) insert/remove/union/intersect/diff/rehash",
        source="""PortCaps = [];

main() -> int {
    s1 = loop i {
        initial .s: Set(int) = Set();
        while i < 50;
        s' = s.insert(i * 2);
    }.s;
    s2 = loop i {
        initial .s: Set(int) = Set();
        while i < 50;
        s' = s.insert(i * 2 + 50);
    }.s;
    u = s1.union(s2);
    inter = s1.intersect(s2);
    df = s1.diff(s2);
    s3 = Set().insert("red").insert("green").insert("blue").remove("green");
    _ = writeStdout("s1=${s1.len} s2=${s2.len} u=${u.len} inter=${inter.len} df=${df.len} s3=${s3.len} has50=${inter.contains(50)} has48=${inter.contains(48)} hasred=${s3.contains("red")}\\n");
    if u.len == 75 && inter.len == 25 && df.len == 25 && s3.len == 2 { 0 } else { 16 }
}
""",
        runs=(
            ParityRunSpec(
                label="default",
                argv=(),
                env={},
                expected_rc=0,
                must_contain="s1=50 s2=50 u=75 inter=25 df=25 s3=2 has50=true has48=false hasred=true\n",
            ),
        ),
    ),
    ParityProgram(
        name="p07_utf8_strings",
        description="Utf8String concat, split, trim, replace, starts/ends/contains, slice, UTF-8 bytes",
        source="""PortCaps = [];

main() -> int {
    raw = "  zed:pure:zero-shim:ok  ";
    tr = raw.trim();
    parts = tr.split(":");
    p0 = parts[0] else #outOfBounds -> "";
    p2 = parts[2] else #outOfBounds -> "";
    rep = tr.replace("zero-shim", "z20g");
    sl = tr.slice(4, 8);
    uni = "αβγ";
    b0 = tr.byte_at(0) else #outOfBounds -> -1;
    b1 = uni.byte_at(0) else #outOfBounds -> -1;
    ord = "apple" < "banana" && "banana" != "apple" && ("ab" ++ "cd") == "abcd";
    _ = writeStdout("tr=" ++ tr ++ " n=${parts.len} p0=" ++ p0 ++ " p2=" ++ p2 ++ " rep=" ++ rep ++ " sl=" ++ sl ++ " ublen=${uni.byte_len} b0=${b0} b1=${b1} sw=${tr.starts_with("zed:")} ew=${tr.ends_with(":ok")} ct=${tr.contains("pure")} ord=${ord}\\n");
    if parts.len == 4 && rep == "zed:pure:z20g:ok" && sl == "pure" && uni.byte_len == 6 && ord { 0 } else { 17 }
}
""",
        runs=(
            ParityRunSpec(
                label="default",
                argv=(),
                env={},
                expected_rc=0,
                must_contain="tr=zed:pure:zero-shim:ok n=4 p0=zed p2=zero-shim rep=zed:pure:z20g:ok sl=pure ublen=6 b0=122 b1=206 sw=true ew=true ct=true ord=true\n",
            ),
        ),
    ),
    ParityProgram(
        name="p08_bytes_ops",
        description="Bytes empty, single, multi-byte literal, concat, indexing, equality",
        source="""PortCaps = [];

main() -> int {
    b0 = Bytes();
    b1 = Bytes(65);
    b2 = Bytes(0, 127, 128, 255);
    bc = b0 ++ b1 ++ b2;
    e0 = bc[0] else #outOfBounds -> -1;
    e1 = bc[1] else #outOfBounds -> -1;
    e3 = bc[3] else #outOfBounds -> -1;
    e4 = bc[4] else #outOfBounds -> -1;
    oob = bc[99] else #outOfBounds -> -7;
    eq_ok = bc == Bytes(65, 0, 127, 128, 255) && bc != b2;
    _ = writeStdout("l0=${b0.len} l1=${b1.len} lc=${bc.len} e=${e0},${e1},${e3},${e4} oob=${oob} eq=${eq_ok}\\n");
    if b0.len == 0 && b1.len == 1 && bc.len == 5 && e0 == 65 && e1 == 0 && e3 == 128 && e4 == 255 && oob == -7 && eq_ok { 0 } else { 18 }
}
""",
        runs=(
            ParityRunSpec(
                label="default",
                argv=(),
                env={},
                expected_rc=0,
                must_contain="l0=0 l1=1 lc=5 e=65,0,128,255 oob=-7 eq=true\n",
            ),
        ),
    ),
    ParityProgram(
        name="p09_rational_exact",
        description="Exact rat reduction, + - * /, #divByZero, negative sign, ordering, formatting",
        source="""PortCaps = [];

main() -> int {
    r1: rat = 14r / 21r else #divByZero -> @sentinel 0r;
    r2: rat = -3r / 4r else #divByZero -> @sentinel 0r;
    r3: rat = -6r / -9r else #divByZero -> @sentinel 0r;
    s = r1 + r2;
    d = r1 - r2;
    p = r1 * r2;
    q = r1 / r2 else #divByZero -> @sentinel 0r;
    dz = 1r / 0r else #divByZero -> @sentinel -99r;
    eq_red = r1 == r3 && r2 < r1 && s == (-1r / 12r else #divByZero -> @sentinel 0r);
    _ = writeStdout("r1=${r1} r2=${r2} s=${s} d=${d} p=${p} q=${q} dz=${dz} ok=${eq_red}\\n");
    if eq_red && dz == -99r { 0 } else { 19 }
}
""",
        runs=(
            ParityRunSpec(
                label="default",
                argv=(),
                env={},
                expected_rc=0,
                must_contain="ok=true\n",
            ),
        ),
    ),
    ParityProgram(
        name="p10_f64_ieee754",
        description="f64 IEEE-754 signed zeros (-0.0 == 0.0), NaN != NaN, Inf, math builtins",
        source="""PortCaps = [];

@foreign("c", "s1_f64_floor")
local f_floor: (x: f64) -> f64;

@foreign("c", "s1_f64_ceil")
local f_ceil: (x: f64) -> f64;

@foreign("c", "s1_f64_round")
local f_round: (x: f64) -> f64;

@foreign("c", "s1_f64_sin")
local f_sin: (x: f64) -> f64;

@foreign("c", "s1_f64_cos")
local f_cos: (x: f64) -> f64;

@foreign("c", "s1_f64_exp")
local f_exp: (x: f64) -> f64;

@foreign("c", "s1_f64_log")
local f_log: (x: f64) -> f64;

local abs_f(x: f64) -> f64 = if x < 0.0 { 0.0 - x } else { x };

main() -> int {
    pz: f64 = 0.0;
    nz: f64 = -0.0;
    pinf: f64 = 1.0 / pz;
    ninf: f64 = 1.0 / nz;
    nan: f64 = pz / pz;
    nan2: f64 = pinf - pinf;
    z_eq = nz == pz && !(nz != pz) && !(nz < pz) && !(nz > pz);
    z_sign = ninf < 0.0 && pinf > 0.0 && ninf < pinf;
    nan_ok = nan != nan
        && !(nan == nan)
        && !(nan < 0.0)
        && !(nan > 0.0)
        && !(nan <= 0.0)
        && !(nan >= 0.0)
        && nan2 != nan2;
    fl = f_floor(-2.3) == -3.0 && f_ceil(2.1) == 3.0 && f_round(2.5) == 2.0;
    s = f_sin(0.5);
    c = f_cos(0.5);
    trig = abs_f(s * s + c * c - 1.0) < 1e-12;
    el = abs_f(f_log(f_exp(1.75)) - 1.75) < 1e-12;
    _ = writeStdout("z_eq=${z_eq} z_sign=${z_sign} nan_ok=${nan_ok} fl=${fl} trig=${trig} el=${el} half=${0.5}\\n");
    if z_eq && z_sign && nan_ok && fl && trig && el { 0 } else { 20 }
}
""",
        runs=(
            ParityRunSpec(
                label="default",
                argv=(),
                env={},
                expected_rc=0,
                must_contain="z_eq=true z_sign=true nan_ok=true fl=true trig=true el=true half=0.5\n",
            ),
        ),
    ),
    ParityProgram(
        name="p11_closures_higher_order",
        description="Closures: multi-var capture, currying, [int -> int] pipeline, RC string/list capture",
        source="""PortCaps = [];

local make_affine(a: int, b: int) -> (int) -> int = x -> a * x + b;

local apply_all(fs: [int -> int], x0: int) -> int {
    id_fn: int -> int = x -> x;
    loop i {
        initial .cur = x0;
        while i < fs.len;
        f = fs[i] else #outOfBounds -> id_fn;
        cur' = f(cur);
    }.cur
}

local run_rc_capture(prefix: Utf8String, weights: [int]) -> Utf8String {
    tag = prefix ++ ":";
    fmt_fn: int -> Utf8String = idx -> {
        w = weights[idx] else #outOfBounds -> 0;
        tag ++ "${w}"
    };
    fmt_fn(0) ++ "|" ++ fmt_fn(1) ++ "|" ++ fmt_fn(2)
}

main() -> int {
    f1 = make_affine(3, 2);
    f2 = make_affine(2, -5);
    bias = 7;
    f3: int -> int = x -> x + bias;
    res = apply_all([f1, f2, f3], 4);
    rc_out = run_rc_capture("cap", [10, 20, 30]);
    _ = writeStdout("pipe=${res} rc=" ++ rc_out ++ "\\n");
    if res == 30 && rc_out == "cap:10|cap:20|cap:30" { 0 } else { 21 }
}
""",
        runs=(
            ParityRunSpec(
                label="default",
                argv=(),
                env={},
                expected_rc=0,
                must_contain="pipe=30 rc=cap:10|cap:20|cap:30\n",
            ),
        ),
    ),
    ParityProgram(
        name="p12_fs_roundtrip_mktemp",
        description="FS I/O in mktemp -d: fileExists, writeFile, readFile, overwrite, unlink, #notFound",
        source="""PortCaps = [];

@foreign("c", "s1_unlink")
local fs_unlink: (path: Utf8String) -> int;

main(m: MainArgs) -> int {
    dir = m.args[1] else #outOfBounds -> "";
    if dir == "" { 31 } else {
        p1 = dir ++ "/hello_z20g.txt";
        p_miss = dir ++ "/definitely_missing.txt";
        ex0 = fileExists(p1) else #permissionDenied -> true, #ioError -> true, #timeout -> true;
        _w1 = writeFile(p1, "line1:alpha\\nline2:βγδ\\n")
            else #notFound -> (), #permissionDenied -> (), #ioError -> (), #timeout -> ();
        ex1 = fileExists(p1) else #permissionDenied -> false, #ioError -> false, #timeout -> false;
        r1 = readFile(p1)
            else #notFound -> "ERR", #permissionDenied -> "ERR", #invalidUtf8 -> "ERR", #ioError -> "ERR", #timeout -> "ERR";
        _w2 = writeFile(p1, "overwritten-z20g")
            else #notFound -> (), #permissionDenied -> (), #ioError -> (), #timeout -> ();
        r2 = readFile(p1)
            else #notFound -> "ERR", #permissionDenied -> "ERR", #invalidUtf8 -> "ERR", #ioError -> "ERR", #timeout -> "ERR";
        miss = readFile(p_miss)
            else #notFound -> "NOT_FOUND", #permissionDenied -> "PERM", #invalidUtf8 -> "UTF8", #ioError -> "IO", #timeout -> "TO";
        ul = fs_unlink(p1);
        ex2 = fileExists(p1) else #permissionDenied -> true, #ioError -> true, #timeout -> true;
        _ = writeStdout("ex=${ex0},${ex1},${ex2} r1_len=${r1.byte_len} r2=" ++ r2 ++ " miss=" ++ miss ++ " ul=${ul}\\n");
        if !ex0 && ex1 && !ex2 && r1 == "line1:alpha\\nline2:βγδ\\n" && r2 == "overwritten-z20g" && miss == "NOT_FOUND" && ul == 0 {
            0
        } else { 22 }
    }
}
""",
        runs=(
            ParityRunSpec(
                label="mktemp_io",
                argv=(),
                env={},
                expected_rc=0,
                must_contain="ex=false,true,false r1_len=25 r2=overwritten-z20g miss=NOT_FOUND ul=0\n",
                needs_mktemp_dir=True,
            ),
        ),
    ),
    ParityProgram(
        name="p13_cli_mainargs_and_env",
        description="CLI MainArgs argv indexing + s1_os_getenv under empty env -i and controlled env",
        source="""PortCaps = [];

@foreign("c", "s1_os_getenv")
local raw_os_getenv: (name: Utf8String) -> int;

@foreign("c", "s1_str_concat")
local raw_take_str: (raw: int, empty: Utf8String) -> Utf8String;

@foreign("c", "s1_rc_drop")
local raw_rc_drop: (p: int) -> int;

local get_env(name: Utf8String) -> Utf8String {
    raw = raw_os_getenv(name);
    if raw == 0 { "" } else {
        s = raw_take_str(raw, "");
        _ = raw_rc_drop(raw);
        s
    }
}

main(m: MainArgs) -> int {
    args = m.args;
    n = args.len;
    a1 = args[1] else #outOfBounds -> "<none>";
    a2 = args[2] else #outOfBounds -> "<none>";
    a3 = args[3] else #outOfBounds -> "<none>";
    e1 = get_env("ZED_Z20G_ENV_KEY");
    e2 = get_env("ZED_Z20G_NUM");
    e3 = get_env("ZED_Z20G_UNSET_999");
    _ = writeStdout("argc=${n} a1=" ++ a1 ++ " a2=" ++ a2 ++ " a3=" ++ a3 ++ " e1=[" ++ e1 ++ "] e2=[" ++ e2 ++ "] e3=[" ++ e3 ++ "]\\n");
    if n >= 1 && e3 == "" { 0 } else { 23 }
}
""",
        runs=(
            ParityRunSpec(
                label="env_i_empty",
                argv=("--mode", "z20g"),
                env={},
                expected_rc=0,
                must_contain="argc=3 a1=--mode a2=z20g a3=<none> e1=[] e2=[] e3=[]\n",
            ),
            ParityRunSpec(
                label="env_i_controlled",
                argv=("--mode", "z20g", "extra"),
                env={"ZED_Z20G_ENV_KEY": "pure_zed_parity_42", "ZED_Z20G_NUM": "9001"},
                expected_rc=0,
                must_contain="argc=4 a1=--mode a2=z20g a3=extra e1=[pure_zed_parity_42] e2=[9001] e3=[]\n",
            ),
        ),
    ),
    ParityProgram(
        name="p14_exit_code_structs_cow",
        description="Non-zero exit code (42) + Perceus-RC nested struct with/union/array CoW",
        source="""PortCaps = [];

struct Packet { tag: Utf8String, vals: [int], score: int }

local eval_pkt(p: Packet) -> #ok(int) | #err(Utf8String) = if p.vals.len == 0 {
    #err("empty:" ++ p.tag)
} else {
    s = loop i {
        initial .acc = p.score;
        while i < p.vals.len;
        acc' = acc + (p.vals[i] else #outOfBounds -> 0);
    }.acc;
    #ok(s)
};

main() -> int {
    p0 = Packet(tag: "z20g", vals: [10, 12, 15], score: 5);
    p1 = p0 with { tag = p0.tag ++ "-ok", vals = p0.vals.push(0) };
    p_empty = Packet(tag: "nil", vals: [], score: 0);
    r1 = match eval_pkt(p1) { #ok(v) -> v, #err(_) -> -1 };
    r2 = match eval_pkt(p_empty) { #ok(_) -> "unexpected", #err(msg) -> msg };
    _ = writeStdout("tag=" ++ p1.tag ++ " r1=${r1} r2=" ++ r2 ++ " p0len=${p0.vals.len} p1len=${p1.vals.len}\\n");
    if r1 == 42 && r2 == "empty:nil" && p0.vals.len == 3 && p1.vals.len == 4 { 42 } else { 1 }
}
""",
        runs=(
            ParityRunSpec(
                label="exit42",
                argv=(),
                env={},
                expected_rc=42,
                must_contain="tag=z20g-ok r1=42 r2=empty:nil p0len=3 p1len=4\n",
            ),
        ),
    ),
)


def log_msg(msg: str, *, json_mode: bool) -> None:
    stream = sys.stderr if json_mode else sys.stdout
    print(msg, file=stream, flush=True)


def run_cmd_bytes(
    cmd: list[str],
    *,
    cwd: Path | None = None,
    env: dict[str, str] | None = None,
    timeout: int = DEFAULT_TIMEOUT_SECS,
) -> subprocess.CompletedProcess[bytes]:
    try:
        return subprocess.run(
            cmd,
            cwd=str(cwd) if cwd else None,
            env=env,
            capture_output=True,
            check=False,
            timeout=timeout,
        )
    except subprocess.TimeoutExpired as exc:
        raise RuntimeError(f"command timed out after {timeout}s: {' '.join(cmd)}") from exc


def run_cmd(
    cmd: list[str],
    *,
    cwd: Path | None = None,
    env: dict[str, str] | None = None,
    check: bool = True,
    timeout: int = DEFAULT_TIMEOUT_SECS,
) -> subprocess.CompletedProcess[str]:
    try:
        proc = subprocess.run(
            cmd,
            cwd=str(cwd) if cwd else None,
            env=env,
            text=True,
            capture_output=True,
            check=False,
            timeout=timeout,
        )
    except subprocess.TimeoutExpired as exc:
        raise RuntimeError(f"command timed out after {timeout}s: {' '.join(cmd)}") from exc
    if check and proc.returncode != 0:
        raise RuntimeError(
            f"command failed (rc={proc.returncode}): {' '.join(cmd)}\n"
            f"stdout:\n{proc.stdout}\nstderr:\n{proc.stderr}"
        )
    return proc


def check_prerequisites(
    compiler: Path,
    cc_bin: str,
    *,
    require_cc: bool | None = None,
    repo_root: Path = REPO_ROOT,
) -> tuple[str, str]:
    if platform.system() != "Linux" or platform.machine() != "x86_64":
        raise RuntimeError(
            f"Linux x86_64 host required, got {platform.system()} {platform.machine()}"
        )
    if not compiler.is_file() or not os.access(compiler, os.X_OK):
        raise RuntimeError(f"executable stage2 compiler not found: {compiler}")
    need_cc = has_legacy_rt_shim(repo_root) if require_cc is None else require_cc
    resolved_cc = shutil.which(cc_bin) if cc_bin else None
    if need_cc and resolved_cc is None:
        raise RuntimeError(f"host C compiler not found in PATH: {cc_bin}")
    for tool in ("ar", "ld.lld", "objcopy", "readelf", "nm", "ldd", "objdump"):
        if shutil.which(tool) is None:
            raise RuntimeError(f"required host tool missing in PATH: {tool}")
    return z20d.sha256_file(compiler), (resolved_cc or "")


def audit_static_zero_shim_binary(
    label: str,
    exe_path: Path,
    *,
    require_verify_live_zero: bool = True,
    timeout: int = DEFAULT_TIMEOUT_SECS,
) -> dict[str, Any]:
    hdr = run_cmd(["readelf", "-h", str(exe_path)], timeout=timeout).stdout
    for tok in ("ELF64", "EXEC (Executable file)", "X86-64"):
        if tok not in hdr:
            raise RuntimeError(f"[{label}] readelf -h missing {tok!r}")

    dyn = run_cmd(["readelf", "-d", str(exe_path)], timeout=timeout).stdout
    if "no dynamic section" not in dyn.lower() or "NEEDED" in dyn:
        raise RuntimeError(f"[{label}] dynamic dependencies found (must be 0 NEEDED):\n{dyn}")

    phdrs = run_cmd(["readelf", "-l", str(exe_path)], timeout=timeout).stdout
    if "INTERP" in phdrs or "DYNAMIC" in phdrs:
        raise RuntimeError(
            f"[{label}] unexpected PT_INTERP/PT_DYNAMIC (must be 0 PT_INTERP):\n{phdrs}"
        )

    ldd_proc = run_cmd(["ldd", str(exe_path)], check=False, timeout=timeout)
    ldd_out = (ldd_proc.stdout + "\n" + ldd_proc.stderr).lower()
    if "not a dynamic executable" not in ldd_out and "statically linked" not in ldd_out:
        raise RuntimeError(f"[{label}] ldd did not confirm static executable:\n{ldd_out}")

    undefs = z20d.nm_undefs(exe_path)
    if undefs:
        raise RuntimeError(f"[{label}] nm -u reported undefined symbols: {sorted(undefs)}")

    defined_syms: set[str] = set()
    all_syms: set[str] = set()
    for line in run_cmd(["nm", str(exe_path)], timeout=timeout).stdout.splitlines():
        parts = line.split()
        if len(parts) >= 3:
            all_syms.add(parts[2])
            if parts[1] != "U":
                defined_syms.add(parts[2])
        elif len(parts) == 2:
            all_syms.add(parts[1])

    req_syms = ["_start", "zed_main", "s1_init_argv", "s1_int_return_main"]
    if require_verify_live_zero:
        req_syms.extend(["g_s1_live_objects", "s1_verify_live_zero"])
    missing_req = [s for s in req_syms if s not in defined_syms]
    if missing_req:
        raise RuntimeError(f"[{label}] missing required runtime symbols: {missing_req}")

    forbidden = [
        sym
        for sym in sorted(all_syms)
        if sym not in z20d.PURE_ZED_AUDIT_PREDICATES
        and (
            sym in z20d.FORBIDDEN_EXACT_SYMS
            or any(tok in sym.lower() for tok in z20d.FORBIDDEN_SYMBOL_SUBSTRS)
        )
    ]
    if forbidden:
        raise RuntimeError(f"[{label}] forbidden C-shim/libc symbols found: {forbidden}")

    disasm = run_cmd(["objdump", "-d", str(exe_path)], timeout=timeout).stdout
    req_disasm = ["<_start>:", "<zed_main>:", "syscall", "$0xe7"]
    if require_verify_live_zero:
        req_disasm.append("<s1_verify_live_zero>")
    for tok in req_disasm:
        if tok not in disasm:
            raise RuntimeError(f"[{label}] objdump -d missing {tok!r}")

    return {
        "bytes": exe_path.stat().st_size,
        "needed_count": 0,
        "pt_interp_count": 0,
        "undef_count": 0,
        "forbidden_sym_count": 0,
    }


def gate_1_archive_integrity(
    repo_root: Path,
    compiler: Path,
    work_dir: Path,
    *,
    jobs: int,
    timeout: int,
    json_mode: bool,
) -> tuple[Path, Path, set[str], set[str], dict[str, Any]]:
    z20d._CMD_TIMEOUT_SECS = timeout

    # Forward-compatible dedup guard: z20d's Z20A_ARCHIVE_ZED_UNITS already carries the
    # 7 z14_coll_clo_io.o redefs; avoid passing duplicate --redefine-sym flags to objcopy
    # while leaving stage_z20d_zero_c_shim_cutover_gate.py completely unmodified.
    orig_z14_gap_redefs = getattr(z20d, "Z14_GAP_REDEFS", ())
    z14_existing = next(
        (set(spec[3]) for spec in z20d.Z20A_ARCHIVE_ZED_UNITS if spec[0] == "z14_coll_clo_io.o"),
        set(),
    )
    filtered_z14_gap_redefs = tuple(
        pair for pair in orig_z14_gap_redefs if pair not in z14_existing
    )
    z20d.Z14_GAP_REDEFS = filtered_z14_gap_redefs
    try:
        archive_a, start_o, arch_defs, arch_info = z20d.build_full_unified_archive(
            repo_root, compiler, work_dir, jobs=jobs, json_mode=json_mode
        )
    finally:
        z20d.Z14_GAP_REDEFS = orig_z14_gap_redefs

    # Provide canonical Stage Z20e/Z20g filenames alongside z20d's outputs.
    pure_archive = work_dir / "libzed_rt_pure.a"
    pure_start = work_dir / "zed_start.o"
    if archive_a != pure_archive:
        shutil.copy2(archive_a, pure_archive)
    if start_o != pure_start:
        shutil.copy2(start_o, pure_start)

    if arch_info["duplicate_globals"] != 0:
        raise RuntimeError(f"Gate 1 failed: duplicate_globals={arch_info['duplicate_globals']}")
    if arch_info["unresolved_internal_undefs"] != 0:
        raise RuntimeError(
            f"Gate 1 failed: unresolved_internal_undefs={arch_info['unresolved_internal_undefs']}"
        )
    if arch_info["forbidden_c_shim_libc_undefs"] != 0:
        raise RuntimeError(
            f"Gate 1 failed: forbidden_c_shim_libc_undefs={arch_info['forbidden_c_shim_libc_undefs']}"
        )

    start_defs = z20d.nm_defined_globals(pure_start)
    forbidden_defs = sorted(
        s
        for s in (arch_defs | start_defs)
        if s not in z20d.PURE_ZED_AUDIT_PREDICATES
        and (
            s in z20d.FORBIDDEN_EXACT_SYMS
            or any(tok in s.lower() for tok in z20d.FORBIDDEN_SYMBOL_SUBSTRS)
        )
    )
    if forbidden_defs:
        raise RuntimeError(
            f"Gate 1 failed: forbidden C-shim/libc defined symbols in archive/start: {forbidden_defs}"
        )

    # Hardware linker proof: link EVERY member via `ld.lld -static -nostdlib --whole-archive`
    # WITHOUT `-z muldefs` to prove 0 duplicate globals & 0 unresolved undefs at ELF link time.
    g1_dir = work_dir / "gate1_probe"
    g1_dir.mkdir(parents=True, exist_ok=True)
    probe_zed = g1_dir / "whole_archive_probe.zed"
    probe_o = g1_dir / "whole_archive_probe.o"
    probe_exe = g1_dir / "whole_archive_probe"
    probe_zed.write_text(WHOLE_ARCHIVE_PROBE_ZED, encoding="utf-8")
    run_cmd([str(compiler), "emit-obj", str(probe_zed), str(probe_o)], cwd=repo_root, timeout=timeout)
    run_cmd(
        [
            "ld.lld",
            "-static",
            "-nostdlib",
            str(pure_start),
            str(probe_o),
            "--whole-archive",
            str(pure_archive),
            "--no-whole-archive",
            "-o",
            str(probe_exe),
        ],
        cwd=repo_root,
        timeout=timeout,
    )
    probe_audit = audit_static_zero_shim_binary(
        "gate1/whole-archive", probe_exe, timeout=timeout
    )
    probe_exe.chmod(probe_exe.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
    probe_run = run_cmd_bytes([str(probe_exe)], env={}, timeout=timeout)
    if probe_run.returncode != 0 or probe_run.stdout != b"Z20G_WHOLE_ARCHIVE_OK\n" or probe_run.stderr != b"":
        raise RuntimeError(
            f"Gate 1 whole-archive probe execution failed: rc={probe_run.returncode} "
            f"stdout={probe_run.stdout!r} stderr={probe_run.stderr!r}"
        )

    # Verify g_s1_live_objects == 0 leak trap is armed in zed_start.o (must return rc=86).
    leak_zed = g1_dir / "leak_trap_probe.zed"
    leak_o = g1_dir / "leak_trap_probe.o"
    leak_exe = g1_dir / "leak_trap_probe"
    leak_zed.write_text(LEAK_TRAP_PROBE_ZED, encoding="utf-8")
    run_cmd([str(compiler), "emit-obj", str(leak_zed), str(leak_o)], cwd=repo_root, timeout=timeout)
    run_cmd(
        [
            "ld.lld",
            "-static",
            "-nostdlib",
            str(pure_start),
            str(leak_o),
            str(pure_archive),
            "-o",
            str(leak_exe),
        ],
        cwd=repo_root,
        timeout=timeout,
    )
    leak_exe.chmod(leak_exe.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
    leak_run = run_cmd_bytes([str(leak_exe)], env={}, timeout=timeout)
    if leak_run.returncode != 86:
        raise RuntimeError(
            f"Gate 1 leak-trap negative control failed: expected rc=86, got rc={leak_run.returncode} "
            f"stdout={leak_run.stdout!r} stderr={leak_run.stderr!r}"
        )

    report = {
        "passed": True,
        "archive": arch_info,
        "whole_archive_link_audit": probe_audit,
        "leak_trap_rc": leak_run.returncode,
    }
    log_msg(
        f"[Gate 1/5] PASS Archive Integrity: {arch_info['member_count']}-member libzed_rt_pure.a "
        f"({arch_info['archive_bytes']}B, {arch_info['unique_global_count']} unique globals) + "
        f"zed_start.o ({arch_info['start_obj_bytes']}B) -> 0 duplicate globals under --whole-archive "
        f"(NO -z muldefs), 0 unresolved internal undefs, 0 forbidden libc/rt_shim syms, "
        f"leak-trap rc=86 verified",
        json_mode=json_mode,
    )
    return pure_archive, pure_start, arch_defs, start_defs, report


def build_legacy_rt_objects(
    repo_root: Path,
    cc_bin: str,
    legacy_dir: Path,
    *,
    timeout: int,
) -> tuple[Path, Path]:
    legacy_dir.mkdir(parents=True, exist_ok=True)
    rt_shim_c = repo_root / "zed/selfhost/stage1_driver/rt_shim.c"
    if not rt_shim_c.is_file():
        raise RuntimeError(f"legacy C runtime not found: {rt_shim_c}")

    rt_shim_o = legacy_dir / "rt_shim.o"
    main_shim_c = legacy_dir / "main_shim.c"
    main_shim_o = legacy_dir / "main_shim.o"
    main_shim_c.write_text(LEGACY_MAIN_SHIM_C, encoding="utf-8")

    run_cmd(
        [
            cc_bin,
            "-O2",
            "-g0",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-fno-strict-aliasing",
            "-c",
            str(rt_shim_c),
            "-o",
            str(rt_shim_o),
        ],
        cwd=repo_root,
        timeout=timeout,
    )
    run_cmd(
        [
            cc_bin,
            "-O2",
            "-g0",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-fno-strict-aliasing",
            "-c",
            str(main_shim_c),
            "-o",
            str(main_shim_o),
        ],
        cwd=repo_root,
        timeout=timeout,
    )
    return rt_shim_o, main_shim_o


def _format_bytes_diff(label: str, legacy_b: bytes, pure_b: bytes) -> str:
    l_txt = legacy_b.decode("utf-8", errors="replace").splitlines(keepends=True)
    p_txt = pure_b.decode("utf-8", errors="replace").splitlines(keepends=True)
    diff = "".join(
        difflib.unified_diff(l_txt, p_txt, fromfile=f"{label}:legacy_rt_shim", tofile=f"{label}:pure_zed_rt")
    )
    if diff:
        return diff
    return f"legacy={legacy_b!r}\npure={pure_b!r}"


def archive_symbol_owners(archive_path: Path, *, timeout: int = DEFAULT_TIMEOUT_SECS) -> dict[str, str]:
    owners: dict[str, str] = {}
    cur_member = ""
    out = run_cmd(["nm", "-g", "--defined-only", str(archive_path)], timeout=timeout).stdout
    for line in out.splitlines():
        s = line.strip()
        if not s:
            continue
        if s.endswith(":"):
            cur_member = s[:-1]
            continue
        parts = s.split()
        if len(parts) >= 3 and parts[1] in {"T", "D", "R", "B", "W"}:
            owners[parts[2]] = cur_member
    return owners


RTK_SIMULATOR_MEMBERS: frozenset[str] = frozenset(
    {
        "z14_coll_map_set.o",
        "z14_coll_clo_io.o",
        "z15_num_bigint_alg.o",
        "z15_num_ad_zset.o",
        "z15_num_bytes_any.o",
    }
)


def _run_one_parity_program(
    prog: ParityProgram,
    repo_root: Path,
    compiler: Path,
    cc_bin: str | None,
    rt_shim_o: Path | None,
    main_shim_o: Path | None,
    pure_archive: Path,
    pure_start: Path,
    defined_all: set[str],
    arch_owners: dict[str, str],
    out_root: Path,
    timeout: int,
) -> dict[str, Any]:
    pdir = out_root / prog.name
    pdir.mkdir(parents=True, exist_ok=True)
    zed_path = pdir / f"{prog.name}.zed"
    obj_path = pdir / f"{prog.name}.o"
    legacy_exe = pdir / f"{prog.name}_legacy"
    pure_exe = pdir / f"{prog.name}_pure"
    zed_path.write_text(prog.source, encoding="utf-8")
    has_legacy = bool(cc_bin and rt_shim_o is not None and main_shim_o is not None)

    rec: dict[str, Any] = {
        "name": prog.name,
        "description": prog.description,
        "passed": False,
        "error": None,
        "rtk_simulator_hits": [],
        "runs": [],
    }
    try:
        run_cmd([str(compiler), "check", str(zed_path)], cwd=repo_root, timeout=timeout)
        run_cmd(
            [str(compiler), "emit-obj", str(zed_path), str(obj_path)],
            cwd=repo_root,
            timeout=timeout,
        )
        obj_undefs = z20d.nm_undefs(obj_path)
        missing_syms = sorted(obj_undefs - defined_all)
        if missing_syms:
            raise RuntimeError(
                f"pure-Zed archive missing {len(missing_syms)} symbol(s) for {prog.name}: {missing_syms}"
            )
        rec["obj_undef_count"] = len(obj_undefs)
        rtk_hits = [
            f"{sym}<-{arch_owners[sym]}"
            for sym in sorted(obj_undefs)
            if arch_owners.get(sym) in RTK_SIMULATOR_MEMBERS
        ]
        rec["rtk_simulator_hits"] = rtk_hits

        # (A) Legacy rt_shim.c + cc link (pre-delete differential parity only)
        if has_legacy:
            assert cc_bin is not None and rt_shim_o is not None and main_shim_o is not None
            run_cmd(
                [
                    cc_bin,
                    "-O1",
                    "-no-pie",
                    str(obj_path),
                    str(rt_shim_o),
                    str(main_shim_o),
                    "-lpthread",
                    "-ldl",
                    "-o",
                    str(legacy_exe),
                ],
                cwd=repo_root,
                timeout=timeout,
            )
            legacy_exe.chmod(
                legacy_exe.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH
            )

        # (B) Pure-Zed zero-C-shim ld.lld -static -nostdlib link
        run_cmd(
            [
                "ld.lld",
                "-static",
                "-nostdlib",
                str(pure_start),
                str(obj_path),
                str(pure_archive),
                "-o",
                str(pure_exe),
            ],
            cwd=repo_root,
            timeout=timeout,
        )

        elf_audit = audit_static_zero_shim_binary(
            f"gate2/{prog.name}", pure_exe, timeout=timeout
        )
        rec["pure_elf_audit"] = elf_audit

        pure_exe.chmod(pure_exe.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)

        for rspec in prog.runs:
            tmp_a: Path | None = None
            tmp_b: Path | None = None
            try:
                argv_a = list(rspec.argv)
                argv_b = list(rspec.argv)
                if rspec.needs_mktemp_dir:
                    if has_legacy:
                        tmp_a = Path(tempfile.mkdtemp(prefix=f"z20g_{prog.name}_leg_"))
                        argv_a = [str(tmp_a), *argv_a]
                    tmp_b = Path(tempfile.mkdtemp(prefix=f"z20g_{prog.name}_pure_"))
                    argv_b = [str(tmp_b), *argv_b]

                proc_a: subprocess.CompletedProcess[bytes] | None = None
                if has_legacy:
                    # Legacy rt_shim.c enforces g_s1_live_objects == 0 in s1_rc_atexit() AFTER
                    # releasing g_const_immortal when ZED_S1_VERIFY_LIVE_ZERO=1 is set.
                    legacy_env = dict(rspec.env)
                    legacy_env["ZED_S1_VERIFY_LIVE_ZERO"] = "1"
                    proc_a = run_cmd_bytes(
                        [str(legacy_exe), *argv_a], env=legacy_env, timeout=timeout
                    )
                # Pure-Zed runs under exact clean env (env -i = {}) and enforces
                # g_s1_live_objects == 0 unconditionally inside zed_start.o's _start.
                proc_b = run_cmd_bytes(
                    [str(pure_exe), *argv_b], env=dict(rspec.env), timeout=timeout
                )

                run_info = {
                    "label": rspec.label,
                    "legacy_rc": proc_a.returncode if proc_a is not None else None,
                    "pure_rc": proc_b.returncode,
                    "expected_rc": rspec.expected_rc,
                    "stdout_bytes": len(proc_b.stdout),
                    "stdout_equal": (proc_a.stdout == proc_b.stdout) if proc_a is not None else None,
                    "stderr_equal": (proc_a.stderr == proc_b.stderr) if proc_a is not None else None,
                }
                rec["runs"].append(run_info)

                rtk_note = f"\n  rtk_simulator_abi_hits={rtk_hits}" if rtk_hits else ""
                if proc_a is not None and proc_a.returncode != rspec.expected_rc:
                    raise RuntimeError(
                        f"[{prog.name}/{rspec.label}] legacy rt_shim rc={proc_a.returncode}, "
                        f"expected={rspec.expected_rc}\n"
                        f"  legacy_stdout={proc_a.stdout!r}\n  legacy_stderr={proc_a.stderr!r}\n"
                        f"  pure_rc={proc_b.returncode} pure_stdout={proc_b.stdout!r}{rtk_note}"
                    )
                if proc_b.returncode != rspec.expected_rc:
                    leak_hint = " (LEAK TRAP g_s1_live_objects != 0!)" if proc_b.returncode == 86 else ""
                    leg_ctx = (
                        f" (legacy rc={proc_a.returncode})\n  legacy_stdout={proc_a.stdout!r}"
                        if proc_a is not None
                        else ""
                    )
                    raise RuntimeError(
                        f"[{prog.name}/{rspec.label}] pure-Zed RT rc={proc_b.returncode}{leak_hint}, "
                        f"expected={rspec.expected_rc}{leg_ctx}\n"
                        f"  pure_stdout={proc_b.stdout!r}\n"
                        f"  pure_stderr={proc_b.stderr!r}{rtk_note}"
                    )
                if proc_a is not None and proc_a.stdout != proc_b.stdout:
                    raise RuntimeError(
                        f"[{prog.name}/{rspec.label}] BIT-EXACT STDOUT MISMATCH:\n"
                        + _format_bytes_diff(f"{prog.name}/{rspec.label}", proc_a.stdout, proc_b.stdout)
                        + rtk_note
                    )
                if (proc_a is not None and proc_a.stderr != proc_b.stderr) or proc_b.stderr != b"":
                    leg_err = f"  legacy={proc_a.stderr!r}\n" if proc_a is not None else ""
                    raise RuntimeError(
                        f"[{prog.name}/{rspec.label}] STDERR MISMATCH/NON-EMPTY:\n"
                        f"{leg_err}  pure={proc_b.stderr!r}{rtk_note}"
                    )
                want_bytes = rspec.must_contain.encode("utf-8")
                if want_bytes not in proc_b.stdout:
                    raise RuntimeError(
                        f"[{prog.name}/{rspec.label}] stdout missing expected marker {want_bytes!r}:\n"
                        f"  actual={proc_b.stdout!r}{rtk_note}"
                    )
            finally:
                if tmp_a is not None:
                    shutil.rmtree(tmp_a, ignore_errors=True)
                if tmp_b is not None:
                    shutil.rmtree(tmp_b, ignore_errors=True)

        rec["passed"] = True
    except Exception as exc:
        rec["error"] = str(exc)
    return rec


def gate_2_differential_parity(
    repo_root: Path,
    compiler: Path,
    cc_bin: str | None,
    pure_archive: Path,
    pure_start: Path,
    defined_all: set[str],
    arch_owners: dict[str, str],
    work_dir: Path,
    *,
    jobs: int,
    timeout: int,
    json_mode: bool,
) -> dict[str, Any]:
    assert len(PARITY_PROGRAMS) >= 12, "Gate 2 requires at least 12 parity programs"
    g2_dir = work_dir / "gate2_diff_parity"
    rt_shim_present = has_legacy_rt_shim(repo_root)
    rt_shim_o: Path | None = None
    main_shim_o: Path | None = None
    eff_cc: str | None = None
    if rt_shim_present:
        eff_cc = cc_bin or shutil.which(os.environ.get("CC", "cc"))
        if not eff_cc:
            raise RuntimeError("Gate 2 differential parity requires host C compiler while rt_shim.c exists")
        rt_shim_o, main_shim_o = build_legacy_rt_objects(
            repo_root, eff_cc, g2_dir / "legacy_rt", timeout=timeout
        )

    results_by_name: dict[str, dict[str, Any]] = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, min(jobs, len(PARITY_PROGRAMS)))) as ex:
        futs = {
            ex.submit(
                _run_one_parity_program,
                prog,
                repo_root,
                compiler,
                eff_cc,
                rt_shim_o,
                main_shim_o,
                pure_archive,
                pure_start,
                defined_all,
                arch_owners,
                g2_dir / "progs",
                timeout,
            ): prog.name
            for prog in PARITY_PROGRAMS
        }
        for fut in concurrent.futures.as_completed(futs):
            res = fut.result()
            results_by_name[res["name"]] = res

    ordered = [results_by_name[p.name] for p in PARITY_PROGRAMS]
    passed = [r for r in ordered if r["passed"]]
    failed = [r for r in ordered if not r["passed"]]
    total_runs = sum(len(r["runs"]) for r in ordered)

    for r in ordered:
        status = "PASS" if r["passed"] else "FAIL"
        runs_summary = ", ".join(
            (
                f"{rn['label']}:leg={rn['legacy_rc']}/pure={rn['pure_rc']}/{rn['stdout_bytes']}B"
                if rt_shim_present
                else f"{rn['label']}:pure={rn['pure_rc']}/{rn['stdout_bytes']}B"
            )
            for rn in r["runs"]
        )
        log_msg(
            f"      - [{status}] {r['name']} ({r['description']}) [{runs_summary}]",
            json_mode=json_mode,
        )
        if not r["passed"]:
            log_msg(f"        DETAIL: {r['error']}", json_mode=json_mode)

    mode_str = "differential_c_vs_pure" if rt_shim_present else "post_delete_pure_zed_only"
    if failed:
        fail_names = [r["name"] for r in failed]
        log_msg(
            f"[Gate 2/5] FAIL ({mode_str}): "
            f"{len(passed)}/{len(ordered)} passed, {len(failed)} failed: {fail_names}",
            json_mode=json_mode,
        )
    elif rt_shim_present:
        log_msg(
            f"[Gate 2/5] PASS Differential C-Runtime vs Pure-Zed-Runtime Bit-Exact Parity: "
            f"{len(passed)}/{len(ordered)} programs ({total_runs} live runs) bit-exact identical "
            f"stdout/stderr/rc, 0 NEEDED, 0 PT_INTERP, g_s1_live_objects == 0",
            json_mode=json_mode,
        )
    else:
        log_msg(
            f"[Gate 2/5] PASS Pure-Zed Runtime Execution Suite (post-delete mode, 0 C shims): "
            f"{len(passed)}/{len(ordered)} programs ({total_runs} live runs) rc/stdout/stderr "
            f"verified under env -i, 0 NEEDED, 0 PT_INTERP, g_s1_live_objects == 0",
            json_mode=json_mode,
        )
    return {
        "passed": len(failed) == 0,
        "mode": mode_str,
        "rt_shim_present": rt_shim_present,
        "program_count": len(ordered),
        "passed_count": len(passed),
        "failed_count": len(failed),
        "failed_programs": [r["name"] for r in failed],
        "total_runs": total_runs,
        "programs": ordered,
    }


def gate_3_negative_control(
    repo_root: Path,
    compiler: Path,
    pure_archive: Path,
    pure_start: Path,
    work_dir: Path,
    *,
    timeout: int,
    json_mode: bool,
) -> dict[str, Any]:
    g3_dir = work_dir / "gate3_negative_control"
    g3_dir.mkdir(parents=True, exist_ok=True)
    neg_zed = g3_dir / "neg_bogus_libc_sym.zed"
    neg_o = g3_dir / "neg_bogus_libc_sym.o"
    neg_zed.write_text(NEGATIVE_CTRL_ZED, encoding="utf-8")

    run_cmd([str(compiler), "emit-obj", str(neg_zed), str(neg_o)], cwd=repo_root, timeout=timeout)
    neg_undefs = z20d.nm_undefs(neg_o)
    if "__bogus_libc_sym" not in neg_undefs:
        raise RuntimeError(
            f"Gate 3 setup failed: emitted {neg_o} did not reference __bogus_libc_sym "
            f"(undefs={sorted(neg_undefs)})"
        )

    checks: list[dict[str, Any]] = []
    for mode, extra_args in (
        ("normal", [str(pure_archive)]),
        ("whole_archive", ["--whole-archive", str(pure_archive), "--no-whole-archive"]),
    ):
        neg_exe = g3_dir / f"neg_out_{mode}"
        cmd = [
            "ld.lld",
            "-static",
            "-nostdlib",
            str(pure_start),
            str(neg_o),
            *extra_args,
            "-o",
            str(neg_exe),
        ]
        proc = run_cmd(cmd, cwd=repo_root, check=False, timeout=timeout)
        combined = proc.stdout + "\n" + proc.stderr
        if proc.returncode == 0:
            raise RuntimeError(
                f"Gate 3 negative control [{mode}] unexpectedly linked __bogus_libc_sym!\n"
                f"cmd={' '.join(cmd)}"
            )
        if "__bogus_libc_sym" not in combined:
            raise RuntimeError(
                f"Gate 3 negative control [{mode}] failed without mentioning __bogus_libc_sym:\n"
                f"{combined}"
            )
        if neg_exe.exists():
            raise RuntimeError(
                f"Gate 3 negative control [{mode}] left unexpected output binary: {neg_exe}"
            )
        checks.append({"mode": mode, "rc": proc.returncode, "rejected": True})

    log_msg(
        "[Gate 3/5] PASS Negative Control: ld.lld -static -nostdlib FAIL-CLOSED on "
        "__bogus_libc_sym (normal rc="
        f"{checks[0]['rc']}, whole-archive rc={checks[1]['rc']}, no output binary emitted)",
        json_mode=json_mode,
    )
    return {"passed": True, "symbol": "__bogus_libc_sym", "checks": checks}


def gate_4_selfhost_symbol_closure(
    repo_root: Path,
    compiler: Path,
    defined_all: set[str],
    arch_owners: dict[str, str],
    work_dir: Path,
    *,
    stage1_obj: Path | None,
    skip_selfhost_link: bool,
    jobs: int,
    timeout: int,
    selfhost_timeout: int,
    json_mode: bool,
) -> tuple[Path | None, dict[str, Any]]:
    entry_rel = "zed/selfhost/stage1_driver/main.zed"
    g4_dir = work_dir / "gate4_selfhost_closure"
    g4_dir.mkdir(parents=True, exist_ok=True)

    if stage1_obj is None and skip_selfhost_link:
        z20d._CMD_TIMEOUT_SECS = timeout
        gaps = z20d.audit_selfhost_compiler_link_gaps(
            repo_root,
            compiler,
            g4_dir,
            defined_all,
            stage1_obj=None,
            zedc_host_obj=None,
            emit_full_selfhost=False,
            jobs=jobs,
            json_mode=json_mode,
        )
        s1 = gaps["stage1_driver"]
        missing_all = sorted(
            [*s1["missing_rt_s1_syms"], *s1["missing_c_ffi_libc_syms"]]
        )
        stage2_refs = z20d.scan_compiled_stage2_s1_refs(compiler)
        rtk_hits = [
            f"{sym}<-{arch_owners[sym]}"
            for sym in sorted(stage2_refs)
            if arch_owners.get(sym) in RTK_SIMULATOR_MEMBERS
        ]
        if missing_all:
            log_msg(
                f"[Gate 4/5] FAIL (fast audit): {entry_rel} missing {len(missing_all)} symbol(s): "
                f"{missing_all}",
                json_mode=json_mode,
            )
            return None, {
                "passed": False,
                "mode": "fast_audit_skip_selfhost_link",
                "entrypoint": entry_rel,
                "missing_count": len(missing_all),
                "missing_symbols": missing_all,
                "rtk_simulator_abi_hits": rtk_hits,
                "details": s1,
            }
        warn_tail = f" [WARN rtk_simulator_abi_hits={rtk_hits}]" if rtk_hits else ""
        log_msg(
            f"[Gate 4/5] PASS (fast audit; full emit-obj skipped via --skip-selfhost-link): "
            f"{entry_rel} ({s1['transitive_zed_files']} transitive files, "
            f"{s1['covered_total']}/{s1['required_total']} covered, 0 missing s1_*, "
            f"0 missing @foreign('c') libc syms){warn_tail}",
            json_mode=json_mode,
        )
        return None, {
            "passed": True,
            "mode": "fast_audit_skip_selfhost_link",
            "entrypoint": entry_rel,
            "missing_count": 0,
            "missing_symbols": [],
            "rtk_simulator_abi_hits": rtk_hits,
            "details": s1,
        }

    emitted_o = stage1_obj
    if emitted_o is None:
        emitted_o = g4_dir / "stage1_driver_main.o"
        log_msg(
            f"[Gate 4/5] Emitting full ELF64 object for {entry_rel} "
            f"(timeout={selfhost_timeout}s)...",
            json_mode=json_mode,
        )
        run_cmd(
            [str(compiler), "emit-obj", str(repo_root / entry_rel), str(emitted_o)],
            cwd=repo_root,
            timeout=selfhost_timeout,
        )
    elif not emitted_o.is_file():
        raise RuntimeError(f"--stage1-obj does not exist: {emitted_o}")

    hdr = run_cmd(["readelf", "-h", str(emitted_o)], timeout=timeout).stdout
    for tok in ("ELF64", "REL (Relocatable file)", "X86-64"):
        if tok not in hdr:
            raise RuntimeError(f"Gate 4 {emitted_o}: readelf -h missing {tok!r}")

    undefs = z20d.nm_undefs(emitted_o)
    covered = sorted(undefs & defined_all)
    missing_all = sorted(undefs - defined_all)
    missing_rt = [s for s in missing_all if s.startswith(("s1_", "g_s1_", "zed_"))]
    missing_other = [s for s in missing_all if s not in missing_rt]
    rtk_hits = [
        f"{sym}<-{arch_owners[sym]}"
        for sym in sorted(undefs)
        if arch_owners.get(sym) in RTK_SIMULATOR_MEMBERS
    ]

    if missing_all:
        log_msg(
            f"[Gate 4/5] FAIL Self-Host Symbol Closure for {entry_rel} ({emitted_o.stat().st_size}B): "
            f"{len(covered)}/{len(undefs)} covered, {len(missing_all)} MISSING:\n"
            f"      - missing rt s1_*/zed_* ({len(missing_rt)}): {missing_rt}\n"
            f"      - missing libc/other   ({len(missing_other)}): {missing_other}",
            json_mode=json_mode,
        )
        return None, {
            "passed": False,
            "mode": "direct_emit_obj_nm_u",
            "entrypoint": entry_rel,
            "obj_bytes": emitted_o.stat().st_size,
            "undef_count": len(undefs),
            "covered_count": len(covered),
            "missing_count": len(missing_all),
            "missing_symbols": missing_all,
            "rtk_simulator_abi_hits": rtk_hits,
        }

    warn_tail = f" [WARN rtk_simulator_abi_hits={rtk_hits}]" if rtk_hits else ""
    log_msg(
        f"[Gate 4/5] PASS Self-Host Compiler Zero-C-Shim Symbol Closure: "
        f"{entry_rel} -> {emitted_o.name} ({emitted_o.stat().st_size}B), "
        f"{len(covered)}/{len(undefs)} undefs resolved by libzed_rt_pure.a + zed_start.o, "
        f"0 missing symbols!{warn_tail}",
        json_mode=json_mode,
    )
    return emitted_o, {
        "passed": True,
        "mode": "direct_emit_obj_nm_u",
        "entrypoint": entry_rel,
        "obj_bytes": emitted_o.stat().st_size,
        "undef_count": len(undefs),
        "covered_count": len(covered),
        "missing_count": 0,
        "missing_symbols": [],
        "rtk_simulator_abi_hits": rtk_hits,
    }


def gate_5_live_selfhost_static_exec(
    repo_root: Path,
    compiler: Path,
    stage1_o: Path | None,
    pure_archive: Path,
    pure_start: Path,
    work_dir: Path,
    *,
    skip_selfhost_link: bool,
    timeout: int,
    json_mode: bool,
    cc_bin: str | None = None,
    rt_shim_o: Path | None = None,
    main_shim_o: Path | None = None,
) -> dict[str, Any]:
    _ = compiler  # Gate 5 compares stage1_o pure-Zed RT vs exact same stage1_o + rt_shim.c (never bootstrap compiler)
    if skip_selfhost_link or stage1_o is None:
        log_msg(
            "[Gate 5/5] SKIPPED Live Static Zero-C-Shim Self-Host Execution "
            "(--skip-selfhost-link)",
            json_mode=json_mode,
        )
        return {"passed": True, "skipped": True}

    g5_dir = work_dir / "gate5_selfhost_exec"
    g5_dir.mkdir(parents=True, exist_ok=True)
    selfhost_exe = g5_dir / "zed_stage1_zero_c_shim"

    run_cmd(
        [
            "ld.lld",
            "-static",
            "-nostdlib",
            str(pure_start),
            str(stage1_o),
            str(pure_archive),
            "-o",
            str(selfhost_exe),
        ],
        cwd=repo_root,
        timeout=timeout,
    )
    elf_audit = audit_static_zero_shim_binary(
        "gate5/selfhost-stage1", selfhost_exe, timeout=timeout
    )
    selfhost_exe.chmod(selfhost_exe.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)

    # 1. Run `--version` under `env -i`
    ver_proc = run_cmd_bytes([str(selfhost_exe), "--version"], env={}, timeout=timeout)
    if ver_proc.returncode != 0:
        leak_hint = " (LEAK TRAP g_s1_live_objects != 0!)" if ver_proc.returncode == 86 else ""
        raise RuntimeError(
            f"Gate 5 selfhost --version failed: rc={ver_proc.returncode}{leak_hint}\n"
            f"stdout={ver_proc.stdout!r}\nstderr={ver_proc.stderr!r}"
        )
    if ver_proc.stderr != b"" or b"zed-stage1" not in ver_proc.stdout:
        raise RuntimeError(
            f"Gate 5 selfhost --version unexpected output:\n"
            f"stdout={ver_proc.stdout!r}\nstderr={ver_proc.stderr!r}"
        )

    # 2. Run `check <test.zed>` under `env -i`
    test_zed = g5_dir / "z20g_selfhost_check_sample.zed"
    test_zed.write_text(SELFHOST_CHECK_TEST_ZED, encoding="utf-8")

    chk_proc = run_cmd_bytes([str(selfhost_exe), "check", str(test_zed)], env={}, timeout=timeout)
    if chk_proc.returncode != 0:
        leak_hint = " (LEAK TRAP g_s1_live_objects != 0!)" if chk_proc.returncode == 86 else ""
        raise RuntimeError(
            f"Gate 5 selfhost check failed: rc={chk_proc.returncode}{leak_hint}\n"
            f"stdout={chk_proc.stdout!r}\nstderr={chk_proc.stderr!r}"
        )
    if chk_proc.stderr != b"" or not chk_proc.stdout.startswith(b"ok: functions="):
        raise RuntimeError(
            f"Gate 5 selfhost check unexpected output:\n"
            f"stdout={chk_proc.stdout!r}\nstderr={chk_proc.stderr!r}"
        )

    # 3. Run `emit-obj <test.zed> z20g_sample.o` under `env -i`, audit emitted ELF64 .o,
    #    and statically link + execute the Gen-2 pure-Zed binary under `env -i`.
    pure_emit_dir = g5_dir / "pure_emit"
    pure_emit_dir.mkdir(parents=True, exist_ok=True)
    emitted_name = "z20g_sample.o"
    pure_emitted_o = pure_emit_dir / emitted_name
    emit_proc = run_cmd_bytes(
        [str(selfhost_exe), "emit-obj", str(test_zed), emitted_name],
        cwd=pure_emit_dir,
        env={},
        timeout=timeout,
    )
    if emit_proc.returncode != 0:
        leak_hint = " (LEAK TRAP g_s1_live_objects != 0!)" if emit_proc.returncode == 86 else ""
        raise RuntimeError(
            f"Gate 5 selfhost emit-obj failed: rc={emit_proc.returncode}{leak_hint}\n"
            f"stdout={emit_proc.stdout!r}\nstderr={emit_proc.stderr!r}"
        )
    if emit_proc.stderr != b"" or not pure_emitted_o.is_file() or pure_emitted_o.stat().st_size == 0:
        raise RuntimeError(
            f"Gate 5 selfhost emit-obj did not emit valid object:\n"
            f"stdout={emit_proc.stdout!r}\nstderr={emit_proc.stderr!r}"
        )
    emit_hdr = run_cmd(["readelf", "-h", str(pure_emitted_o)], timeout=timeout).stdout
    for tok in ("ELF64", "REL (Relocatable file)", "X86-64"):
        if tok not in emit_hdr:
            raise RuntimeError(f"Gate 5 selfhost emit-obj {pure_emitted_o}: readelf -h missing {tok!r}")
    pure_obj_raw = pure_emitted_o.read_bytes()
    pure_obj_sha256 = hashlib.sha256(pure_obj_raw).hexdigest()

    gen2_exe = pure_emit_dir / "z20g_sample_gen2"
    run_cmd(
        [
            "ld.lld",
            "-static",
            "-nostdlib",
            str(pure_start),
            str(pure_emitted_o),
            str(pure_archive),
            "-o",
            str(gen2_exe),
        ],
        cwd=repo_root,
        timeout=timeout,
    )
    gen2_elf_audit = audit_static_zero_shim_binary(
        "gate5/selfhost-gen2-sample", gen2_exe, timeout=timeout
    )
    gen2_exe.chmod(gen2_exe.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
    gen2_run = run_cmd_bytes([str(gen2_exe)], env={}, timeout=timeout)
    if gen2_run.returncode != 0 or gen2_run.stderr != b"":
        leak_hint = " (LEAK TRAP g_s1_live_objects != 0!)" if gen2_run.returncode == 86 else ""
        raise RuntimeError(
            f"Gate 5 Gen-2 pure-Zed execution of selfhost-emitted .o failed: "
            f"rc={gen2_run.returncode}{leak_hint}\n"
            f"stdout={gen2_run.stdout!r}\nstderr={gen2_run.stderr!r}"
        )

    # 4. Pre-delete differential parity vs EXACT SAME stage1_o linked with rt_shim.c;
    #    post-delete (rt_shim.c physically absent): pure-Zed verification above suffices cleanly!
    rt_shim_present = has_legacy_rt_shim(repo_root)
    differential_verified = False
    emit_obj_bytes_bit_exact: bool | None = None
    mode = "post_delete_pure_zed_only"

    if rt_shim_present:
        mode = "differential_same_stage1_o_vs_rt_shim"
        eff_cc = cc_bin or shutil.which(os.environ.get("CC", "cc"))
        if not eff_cc:
            raise RuntimeError(
                "Gate 5 differential parity requires host C compiler while rt_shim.c exists"
            )
        leg_rt_o = rt_shim_o
        leg_main_o = main_shim_o
        if (
            leg_rt_o is None
            or leg_main_o is None
            or not leg_rt_o.is_file()
            or not leg_main_o.is_file()
        ):
            leg_rt_o, leg_main_o = build_legacy_rt_objects(
                repo_root, eff_cc, g5_dir / "legacy_rt", timeout=timeout
            )

        legacy_selfhost_exe = g5_dir / "zed_stage1_legacy_rt_shim"
        run_cmd(
            [
                eff_cc,
                "-O1",
                "-no-pie",
                str(stage1_o),
                str(leg_rt_o),
                str(leg_main_o),
                "-lpthread",
                "-ldl",
                "-o",
                str(legacy_selfhost_exe),
            ],
            cwd=repo_root,
            timeout=timeout,
        )
        legacy_selfhost_exe.chmod(
            legacy_selfhost_exe.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH
        )

        legacy_env = {"ZED_S1_VERIFY_LIVE_ZERO": "1"}

        # 4a. Bit-exact `--version` parity (same stage1_o: pure-Zed RT vs rt_shim.c)
        leg_ver = run_cmd_bytes([str(legacy_selfhost_exe), "--version"], env=legacy_env, timeout=timeout)
        if leg_ver.returncode != 0:
            raise RuntimeError(
                f"Gate 5 legacy stage1_o+rt_shim --version failed: rc={leg_ver.returncode}\n"
                f"stdout={leg_ver.stdout!r}\nstderr={leg_ver.stderr!r}"
            )
        if leg_ver.stdout != ver_proc.stdout or leg_ver.stderr != ver_proc.stderr:
            raise RuntimeError(
                "Gate 5 selfhost --version differed between same stage1_o+rt_shim.c and stage1_o+libzed_rt_pure.a:\n"
                + _format_bytes_diff("selfhost-version", leg_ver.stdout, ver_proc.stdout)
            )

        # 4b. Bit-exact `check` parity (same stage1_o: pure-Zed RT vs rt_shim.c)
        leg_chk = run_cmd_bytes(
            [str(legacy_selfhost_exe), "check", str(test_zed)], env=legacy_env, timeout=timeout
        )
        if leg_chk.returncode != 0:
            raise RuntimeError(
                f"Gate 5 legacy stage1_o+rt_shim check failed: rc={leg_chk.returncode}\n"
                f"stdout={leg_chk.stdout!r}\nstderr={leg_chk.stderr!r}"
            )
        if leg_chk.stdout != chk_proc.stdout or leg_chk.stderr != chk_proc.stderr:
            raise RuntimeError(
                "Gate 5 selfhost check differed between same stage1_o+rt_shim.c and stage1_o+libzed_rt_pure.a:\n"
                + _format_bytes_diff("selfhost-check", leg_chk.stdout, chk_proc.stdout)
            )

        # 4c. Bit-exact `emit-obj` stdout/stderr AND emitted ELF64 `.o` byte parity
        legacy_emit_dir = g5_dir / "legacy_emit"
        legacy_emit_dir.mkdir(parents=True, exist_ok=True)
        legacy_emitted_o = legacy_emit_dir / emitted_name
        leg_emit = run_cmd_bytes(
            [str(legacy_selfhost_exe), "emit-obj", str(test_zed), emitted_name],
            cwd=legacy_emit_dir,
            env=legacy_env,
            timeout=timeout,
        )
        if leg_emit.returncode != 0:
            raise RuntimeError(
                f"Gate 5 legacy stage1_o+rt_shim emit-obj failed: rc={leg_emit.returncode}\n"
                f"stdout={leg_emit.stdout!r}\nstderr={leg_emit.stderr!r}"
            )
        if leg_emit.stdout != emit_proc.stdout or leg_emit.stderr != emit_proc.stderr:
            raise RuntimeError(
                "Gate 5 selfhost emit-obj stdout differed between same stage1_o+rt_shim.c and stage1_o+libzed_rt_pure.a:\n"
                + _format_bytes_diff("selfhost-emit-obj", leg_emit.stdout, emit_proc.stdout)
            )
        if not legacy_emitted_o.is_file():
            raise RuntimeError("Gate 5 legacy stage1_o+rt_shim emit-obj did not emit object file")
        legacy_obj_raw = legacy_emitted_o.read_bytes()
        if legacy_obj_raw != pure_obj_raw:
            legacy_sha = hashlib.sha256(legacy_obj_raw).hexdigest()
            raise RuntimeError(
                f"Gate 5 selfhost emit-obj ELF64 .o bytes differed between same stage1_o+rt_shim.c "
                f"({len(legacy_obj_raw)}B sha256={legacy_sha}) and stage1_o+libzed_rt_pure.a "
                f"({len(pure_obj_raw)}B sha256={pure_obj_sha256})"
            )
        differential_verified = True
        emit_obj_bytes_bit_exact = True

    mode_desc = (
        "BIT-EXACT parity vs exact same stage1_o + rt_shim.c (--version, check, emit-obj stdout & .o bytes)"
        if differential_verified
        else "post-delete pure-Zed mode (0 C shims, 0 cc)"
    )
    log_msg(
        f"[Gate 5/5] PASS Live Static Zero-C-Shim Self-Host Execution ({mode_desc}): "
        f"{selfhost_exe.name} ({elf_audit['bytes']}B, 0 NEEDED, 0 PT_INTERP, 0 forbidden syms) "
        f"--version ({ver_proc.stdout.decode('utf-8', errors='replace').strip()!r}, rc=0) + "
        f"check ({chk_proc.stdout.decode('utf-8', errors='replace').strip()!r}, rc=0) + "
        f"emit-obj ({len(pure_obj_raw)}B sha256={pure_obj_sha256[:16]}..., Gen-2 rc=0) under env -i, "
        f"g_s1_live_objects == 0!",
        json_mode=json_mode,
    )
    return {
        "passed": True,
        "skipped": False,
        "mode": mode,
        "rt_shim_present": rt_shim_present,
        "differential_parity_verified": differential_verified,
        "elf_audit": elf_audit,
        "gen2_elf_audit": gen2_elf_audit,
        "version_rc": ver_proc.returncode,
        "version_stdout": ver_proc.stdout.decode("utf-8", errors="replace"),
        "check_rc": chk_proc.returncode,
        "check_stdout": chk_proc.stdout.decode("utf-8", errors="replace"),
        "emit_obj_rc": emit_proc.returncode,
        "emit_obj_stdout": emit_proc.stdout.decode("utf-8", errors="replace"),
        "emit_obj_bytes": len(pure_obj_raw),
        "emit_obj_sha256": pure_obj_sha256,
        "emit_obj_bytes_bit_exact": emit_obj_bytes_bit_exact,
        "gen2_exec_rc": gen2_run.returncode,
    }


def main() -> int:
    parser = argparse.ArgumentParser(
        description=(
            "Stage Z20g Differential C-Runtime vs Pure-Zed-Runtime Parity & "
            "Self-Host Zero-C-Shim Final Gate (all 5 exit gates)."
        )
    )
    parser.add_argument(
        "--compiler",
        default=os.environ.get("ZED_STAGE2_COMPILER", "/tmp/stage2_latest"),
        help="Path to stage2 Zed compiler binary (default: /tmp/stage2_latest)",
    )
    parser.add_argument(
        "--cc",
        default=os.environ.get("CC", "cc"),
        help=(
            "Host C compiler used ONLY pre-delete for Gate 2(A) & Gate 5 legacy rt_shim.c "
            "reference builds (unused after rt_shim.c is deleted; default: cc)"
        ),
    )
    parser.add_argument(
        "--skip-selfhost-link",
        action="store_true",
        help="Skip full stage1_driver/main.zed emit-obj and Gate 5 static selfhost link/run (fast iteration)",
    )
    parser.add_argument(
        "--stage1-obj",
        default=None,
        help="Optional prebuilt ELF64 .o for zed/selfhost/stage1_driver/main.zed for Gate 4/5",
    )
    parser.add_argument(
        "--jobs",
        type=int,
        default=min(8, os.cpu_count() or 4),
        help="Parallel worker count (default: min(8, cpus))",
    )
    parser.add_argument(
        "--timeout",
        type=int,
        default=DEFAULT_TIMEOUT_SECS,
        help=f"Per-command timeout in seconds (default: {DEFAULT_TIMEOUT_SECS})",
    )
    parser.add_argument(
        "--selfhost-timeout",
        type=int,
        default=DEFAULT_SELFHOST_TIMEOUT_SECS,
        help=f"Timeout in seconds for full selfhost emit-obj (default: {DEFAULT_SELFHOST_TIMEOUT_SECS})",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="Emit final gate report as JSON on stdout (progress logs go to stderr)",
    )
    parser.add_argument(
        "--keep-workdir",
        action="store_true",
        help="Preserve temporary workdir after completion for debugging",
    )
    args = parser.parse_args()
    if args.timeout <= 0 or args.selfhost_timeout <= 0:
        parser.error("--timeout and --selfhost-timeout must be positive integers")

    compiler = Path(args.compiler)
    stage1_obj = Path(args.stage1_obj) if args.stage1_obj else None
    json_mode = bool(args.json)

    rt_shim_present = has_legacy_rt_shim(REPO_ROOT)
    compiler_sha256, cc_bin = check_prerequisites(
        compiler, args.cc, require_cc=rt_shim_present, repo_root=REPO_ROOT
    )
    log_msg(
        f"[Z20g] Starting Stage Z20g Zero-C-Shim Final Gate "
        f"(compiler={compiler} sha256={compiler_sha256[:16]}..., "
        f"rt_shim_present={rt_shim_present}, cc={cc_bin or '<unused>'}, "
        f"skip_selfhost_link={args.skip_selfhost_link}, jobs={args.jobs})",
        json_mode=json_mode,
    )

    work_dir = Path(tempfile.mkdtemp(prefix="z20g_final_gate_"))
    try:
        pure_archive, pure_start, arch_defs, start_defs, g1 = gate_1_archive_integrity(
            REPO_ROOT,
            compiler,
            work_dir,
            jobs=args.jobs,
            timeout=args.timeout,
            json_mode=json_mode,
        )
        defined_all = arch_defs | start_defs
        arch_owners = archive_symbol_owners(pure_archive, timeout=args.timeout)

        g2 = gate_2_differential_parity(
            REPO_ROOT,
            compiler,
            cc_bin or None,
            pure_archive,
            pure_start,
            defined_all,
            arch_owners,
            work_dir,
            jobs=args.jobs,
            timeout=args.timeout,
            json_mode=json_mode,
        )

        g3 = gate_3_negative_control(
            REPO_ROOT,
            compiler,
            pure_archive,
            pure_start,
            work_dir,
            timeout=args.timeout,
            json_mode=json_mode,
        )

        emitted_stage1_o, g4 = gate_4_selfhost_symbol_closure(
            REPO_ROOT,
            compiler,
            defined_all,
            arch_owners,
            work_dir,
            stage1_obj=stage1_obj,
            skip_selfhost_link=args.skip_selfhost_link,
            jobs=args.jobs,
            timeout=args.timeout,
            selfhost_timeout=args.selfhost_timeout,
            json_mode=json_mode,
        )

        g2_leg_dir = work_dir / "gate2_diff_parity" / "legacy_rt"
        g2_rt_o = g2_leg_dir / "rt_shim.o"
        g2_main_o = g2_leg_dir / "main_shim.o"

        if g4["passed"]:
            g5 = gate_5_live_selfhost_static_exec(
                REPO_ROOT,
                compiler,
                emitted_stage1_o,
                pure_archive,
                pure_start,
                work_dir,
                skip_selfhost_link=args.skip_selfhost_link,
                timeout=args.timeout,
                json_mode=json_mode,
                cc_bin=cc_bin or None,
                rt_shim_o=g2_rt_o if g2_rt_o.is_file() else None,
                main_shim_o=g2_main_o if g2_main_o.is_file() else None,
            )
        else:
            log_msg(
                "[Gate 5/5] SKIPPED Live Static Zero-C-Shim Self-Host Execution "
                "(blocked by Gate 4 missing symbols)",
                json_mode=json_mode,
            )
            g5 = {"passed": False, "skipped": True, "reason": "gate_4_failed"}

        all_passed = all(g["passed"] for g in (g1, g2, g3, g4, g5))
        report = {
            "stage": "STAGE_Z20G_ZERO_C_SHIM_FINAL_GATE",
            "status": "PASS" if all_passed else "FAIL",
            "rt_shim_present": rt_shim_present,
            "compiler": {"path": str(compiler), "sha256": compiler_sha256},
            "skip_selfhost_link": bool(args.skip_selfhost_link),
            "gate_1_archive_integrity": g1,
            "gate_2_differential_parity": g2,
            "gate_3_negative_control": g3,
            "gate_4_selfhost_closure": g4,
            "gate_5_selfhost_static_exec": g5,
        }
        if json_mode:
            print(json.dumps(report, indent=2))
        else:
            if all_passed:
                mode_tag = (
                    "GATES 1-4 PASS (Gate 5 skipped via --skip-selfhost-link)"
                    if args.skip_selfhost_link
                    else "ALL 5/5 GATES PASS"
                )
            else:
                failed_gates = [
                    name
                    for name, g in (
                        ("Gate1", g1),
                        ("Gate2", g2),
                        ("Gate3", g3),
                        ("Gate4", g4),
                        ("Gate5", g5),
                    )
                    if not g["passed"]
                ]
                mode_tag = f"FAIL ({', '.join(failed_gates)})"
            g2_desc = (
                f"{g2['passed_count']}/{g2['program_count']} diff-parity programs "
                f"[{g2['total_runs']} runs] bit-exact"
                if rt_shim_present
                else f"{g2['passed_count']}/{g2['program_count']} post-delete pure-Zed programs "
                f"[{g2['total_runs']} runs] verified (0 C shims)"
            )
            print(
                f"STAGE_Z20G_ZERO_C_SHIM_FINAL_GATE: {mode_tag} "
                f"({g1['archive']['member_count']}-member libzed_rt_pure.a, "
                f"{g1['archive']['unique_global_count']} unique globals, "
                f"0 dupes --whole-archive, {g2_desc}, "
                f"neg-ctrl __bogus_libc_sym fail-closed, "
                f"selfhost missing={g4['missing_count']}, 0 NEEDED, 0 PT_INTERP, "
                f"g_s1_live_objects == 0)"
            )
        return 0 if all_passed else 1
    finally:
        if args.keep_workdir:
            log_msg(f"[Z20g] Preserved workdir: {work_dir}", json_mode=json_mode)
        else:
            shutil.rmtree(work_dir, ignore_errors=True)


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        sys.exit(1)
