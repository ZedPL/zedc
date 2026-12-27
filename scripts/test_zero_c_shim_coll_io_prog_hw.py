#!/usr/bin/env python3
"""Stage Z14 Pure-Zed `s1_*` Collections (`Map`/`Set`), Closures/HOFs & OS/FS/Clock/Argv HW Proof.

End-to-end Linux x86-64 hardware verification proving all Stage Z14 deliverables under
`zed/prelude/rt_exports_s1_coll/`:
1. Audits style (`<=500L` / `<=480L` RTG, `<=110C`, `<=80L`/fn, `PortCaps = []`), strict
   non-circularity (ZERO `Map(`, `Set(`, `.push(`, `++`, map literals, or circular `s1_*(` calls),
   `fmt --check`, `/tmp/stage2_latest check`, and `/tmp/stage2_v21_s0 check`.
2. Compiles `s1_coll_map_set_abi.zed` and `s1_coll_clo_io_abi.zed` via `/tmp/stage2_latest emit-obj`,
   packs them into `/tmp/z14_libzed_s1_coll.a` (`ar rcs`), and verifies ALL 27 `@export_c` `s1_*`
   symbols via `nm -g --defined-only` with ZERO circular collection/closure/OS/libc undefs.
3. Generates pure-Zed CRT-free `_start` (`/tmp/z14_start.o` from `rt_export_elf_glue.zed`, ZERO `cc` /
   ZERO `as`) + pure ELF64 `ET_REL` Tier-0 `SYS_mmap` slab/box/arr + live kernel syscall object
   (`/tmp/z14_rt0_slab.o`, ZERO `cc` / ZERO `as`), compiles a real Zed hardware harness exercising ALL
   27 archive `s1_*` exports via `/tmp/stage2_latest emit-obj`, and links with
   `ld -static -nostdlib` (ZERO `cc`, ZERO `rt_shim.c`, ZERO `main_shim.c`, ZERO `mcp_tty_bridge.c`,
   ZERO `libc`!).
4. Audits the linked static executable (`readelf -d` 0 `NEEDED`, `readelf -l` 0 `PT_INTERP`, `ldd`
   static, `nm -u` empty, ALL 27 `s1_*` exports defined, 0 forbidden symbols, `objdump -d` real
   `syscall` + `<_start>` + `<zed_main>`) and executes LIVE under `env -i` (`rc=0`, exact banner,
   real Linux `openat`/`write`/`close`/`statx`/`read`/`clock_gettime` verified, plus exit-42 control).
5. Runs `s1_coll_rtg_tests.zed` natively under `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`
   (`rc=0`, `0` leaks) and unconditionally cleans all `/tmp/z14_*` temps.
"""

from __future__ import annotations

import argparse
import os
import platform
import re
import shutil
import stat
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

EXPECTED_BANNER = (
    "ZED_STAGE_Z14_COLL_CLO_IO_HW_PROOF_OK: "
    "map+set+key_cmp+op_s410+dyn0..3+argv+clock+statx+io+exit0\n"
)

LIVE_IO_TEST_PATH = "/tmp/z14_hw_io_live.txt"
LIVE_IO_PAYLOAD = b"Z14_LIVE_IO_OK"

REQUIRED_MAP_SET_EXPORTS: tuple[str, ...] = (
    "s1_map_new",
    "s1_map_empty",
    "s1_map_set",
    "s1_map_get",
    "s1_map_has",
    "s1_map_del",
    "s1_map_len",
    "s1_set_new",
    "s1_set_empty",
    "s1_set_add",
    "s1_set_has",
    "s1_set_del",
    "s1_set_len",
    "s1_key_cmp",
)

REQUIRED_CLO_IO_EXPORTS: tuple[str, ...] = (
    "s1_op_closure",
    "s1_dyn_call0",
    "s1_dyn_call1",
    "s1_dyn_call2",
    "s1_dyn_call3",
    "s1_argc",
    "s1_argv",
    "s1_flush_stdout",
    "s1_clock_now",
    "s1_io_read_file",
    "s1_io_write_file",
    "s1_fs_file_exists",
    "s1_fs_read_file",
)

ALL_REQUIRED_S1_EXPORTS: tuple[str, ...] = REQUIRED_MAP_SET_EXPORTS + REQUIRED_CLO_IO_EXPORTS

ALLOWED_STAGE2_CORE_UNDEFS: frozenset[str] = frozenset(
    {
        "g_s1_bigint_active",
        "s1_arr_empty",
        "s1_arr_from_words_rc",
        "s1_arr_get_checked",
        "s1_arr_set_checked_rc",
        "s1_box_alloc",
        "s1_box_set",
        "s1_box_take_field",
        "s1_const_cache_get",
        "s1_const_cache_put",
        "s1_heap_alloc",
        "s1_int_add_slow",
        "s1_int_bitand",
        "s1_int_bitor",
        "s1_int_bitxor",
        "s1_int_cmp_slow",
        "s1_int_div_slow",
        "s1_int_drop",
        "s1_int_dup",
        "s1_int_mod_slow",
        "s1_int_mul_slow",
        "s1_int_neg_slow",
        "s1_int_shl",
        "s1_int_shr",
        "s1_int_sub_slow",
        "s1_rc_drop",
        "s1_rc_drop_tagged",
        "s1_rc_dup",
    }
)

FORBIDDEN_SYMBOL_SUBSTRS: tuple[str, ...] = (
    "rt_shim",
    "main_shim",
    "mcp_tty_bridge",
    "libc",
    "__libc_start_main",
    "crt1",
    "glibc",
    "dlopen",
)

FORBIDDEN_EXACT_SYMS: frozenset[str] = frozenset(
    {
        "malloc",
        "calloc",
        "realloc",
        "free",
        "printf",
        "fprintf",
        "puts",
        "fopen",
        "fclose",
        "exit",
        "abort",
        "main",
    }
)

FORBIDDEN_CIRCULAR_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("Map(", re.compile(r"\bMap\s*\(")),
    ("Set(", re.compile(r"\bSet\s*\(")),
    (".push(", re.compile(r"\.push\s*\(")),
    ("++", re.compile(r"\+\+")),
    ("map_literal", re.compile(r"\{[^{}]*->")),
)

Z14_HW_HARNESS_ZED = """PortCaps = [];

@foreign("c", "s1_coll_mem_init")
c_mem_init: (sz: i64, strict: i64) -> i64 | #lost;
@foreign("c", "s1_coll_mem_store_u8")
c_st8: (mem: i64, addr: i64, val: i64) -> i64 | #lost;
@foreign("c", "s1_coll_mem_store_u64")
c_st64: (mem: i64, addr: i64, val: i64) -> i64 | #lost;
@foreign("c", "s1_coll_mem_base")
c_mbase: (mem: i64) -> i64 | #lost;
@foreign("c", "s1_coll_mem_dev_base")
c_dbase: (mem: i64) -> i64 | #lost;
@foreign("c", "s1_coll_rc_dup")
c_rc_dup: (mem: i64, ptr: i64) -> i64 | #lost;
@foreign("c", "s1_coll_live_zero")
c_live_zero: (mem: i64) -> i64 | #lost;
@foreign("c", "s1_coll_res_mem")
c_rmem: (r: i64) -> i64 | #lost;
@foreign("c", "s1_coll_res_val")
c_rval: (r: i64) -> i64 | #lost;
@foreign("c", "s1_coll_res_err")
c_rerr: (r: i64) -> i64 | #lost;
@foreign("c", "s1_coll_wres_mem")
c_wmem: (r: i64) -> i64 | #lost;
@foreign("c", "s1_coll_wres_tag")
c_wtag: (r: i64) -> i64 | #lost;
@foreign("c", "s1_coll_wres_val")
c_wval: (r: i64) -> i64 | #lost;
@foreign("c", "s1_io_wres_mem")
c_iwmem: (r: i64) -> i64 | #lost;
@foreign("c", "s1_io_wres_tag")
c_iwtag: (r: i64) -> i64 | #lost;
@foreign("c", "s1_io_wres_val")
c_iwval: (r: i64) -> i64 | #lost;

@foreign("c", "s1_map_new")
c_map_new: (mem: i64) -> i64 | #lost;
@foreign("c", "s1_map_empty")
c_map_empty: (mem: i64) -> i64 | #lost;
@foreign("c", "s1_map_set")
c_map_set: (mem: i64, p: i64, k: i64, v: i64, kk: i64) -> i64 | #lost;
@foreign("c", "s1_map_get")
c_map_get: (mem: i64, p: i64, k: i64, kk: i64, nf: i64) -> i64 | #lost;
@foreign("c", "s1_map_has")
c_map_has: (mem: i64, p: i64, k: i64, kk: i64) -> i64 | #lost;
@foreign("c", "s1_map_del")
c_map_del: (mem: i64, p: i64, k: i64, kk: i64) -> i64 | #lost;
@foreign("c", "s1_map_len")
c_map_len: (mem: i64, p: i64) -> i64 | #lost;
@foreign("c", "s1_coll_map_drop")
c_map_drop: (mem: i64, p: i64) -> i64 | #lost;
@foreign("c", "s1_set_new")
c_set_new: (mem: i64) -> i64 | #lost;
@foreign("c", "s1_set_empty")
c_set_empty: (mem: i64) -> i64 | #lost;
@foreign("c", "s1_set_add")
c_set_add: (mem: i64, p: i64, k: i64, kk: i64) -> i64 | #lost;
@foreign("c", "s1_set_has")
c_set_has: (mem: i64, p: i64, k: i64, kk: i64) -> i64 | #lost;
@foreign("c", "s1_set_del")
c_set_del: (mem: i64, p: i64, k: i64, kk: i64) -> i64 | #lost;
@foreign("c", "s1_set_len")
c_set_len: (mem: i64, p: i64) -> i64 | #lost;
@foreign("c", "s1_coll_set_drop")
c_set_drop: (mem: i64, p: i64) -> i64 | #lost;
@foreign("c", "s1_key_cmp")
c_key_cmp: (mem: i64, a: i64, b: i64, kk: i64) -> i64 | #lost;

@foreign("c", "s1_op_closure")
c_op_clo: (mem: i64, op: i64) -> i64 | #lost;
@foreign("c", "s1_clo_alloc")
c_clo_alloc: (mem: i64, fid: i64, env: i64, rc: i64) -> i64 | #lost;
@foreign("c", "s1_clo_drop")
c_clo_drop: (mem: i64, p: i64) -> i64 | #lost;
@foreign("c", "s1_dyn_call0")
c_call0: (mem: i64, c: i64) -> i64 | #lost;
@foreign("c", "s1_dyn_call1")
c_call1: (mem: i64, c: i64, a0: i64) -> i64 | #lost;
@foreign("c", "s1_dyn_call2")
c_call2: (mem: i64, c: i64, a0: i64, a1: i64) -> i64 | #lost;
@foreign("c", "s1_dyn_call3")
c_call3: (mem: i64, c: i64, a0: i64, a1: i64, a2: i64) -> i64 | #lost;

@foreign("c", "s1_argc")
c_argc: (mem: i64) -> i64 | #lost;
@foreign("c", "s1_argv")
c_argv: (mem: i64, idx: i64) -> i64 | #lost;
@foreign("c", "s1_flush_stdout")
c_flush: (mem: i64) -> i64 | #lost;
@foreign("c", "s1_clock_now")
c_clock: (mem: i64) -> i64 | #lost;
@foreign("c", "s1_io_write_file")
c_io_wr: (mem: i64, p: i64, d: i64) -> i64 | #lost;
@foreign("c", "s1_io_read_file")
c_io_rd: (mem: i64, p: i64) -> i64 | #lost;
@foreign("c", "s1_fs_file_exists")
c_fs_ex: (mem: i64, p: i64, pt: i64, it: i64) -> i64 | #lost;
@foreign("c", "s1_fs_read_file")
c_fs_rd: (mem: i64, p: i64, nt: i64, pt: i64, ut: i64, it: i64) -> i64 | #lost;
@foreign("c", "s1_io_str_from_bytes")
c_str_new: (mem: i64, src: i64, n: i64) -> i64 | #lost;
@foreign("c", "s1_io_str_len")
c_str_len: (mem: i64, s: i64) -> i64 | #lost;
@foreign("c", "s1_io_str_byte_at")
c_str_at: (mem: i64, s: i64, i: i64) -> i64 | #lost;
@foreign("c", "s1_io_str_drop")
c_str_drop: (mem: i64, s: i64) -> i64 | #lost;

@foreign("c", "z14_live_os_syscall_proof")
c_live_os: () -> i64 | #lost;
@foreign("c", "s1_rc_dup")
c_dup_raw: (p: i64) -> i64 | #lost;

local borrow(p: int) -> int {
    _ = c_dup_raw(p) else #lost -> 0;
    p
}

local rm(r: int) -> int = c_rmem(r) else #lost -> 0;
local rv(r: int) -> int = c_rval(borrow(r)) else #lost -> -999;

local run_map_set_hw() -> int {
    m0 = c_mem_init(65536, 1) else #lost -> 0;
    me = c_map_empty(m0) else #lost -> 0;
    me_v = rv(me);
    m1 = rm(me);
    if me_v != 0 { 11 } else {
        mn = c_map_new(m1) else #lost -> 0;
        mp = rv(mn);
        ms1 = c_map_set(rm(mn), mp, 10, 100, 0) else #lost -> 0;
        mp1 = rv(ms1);
        ms2 = c_map_set(rm(ms1), mp1, 20, 200, 0) else #lost -> 0;
        mp2 = rv(ms2);
        mg = c_map_get(rm(ms2), mp2, 10, 0, 99) else #lost -> 0;
        gt = c_wtag(borrow(mg)) else #lost -> -1;
        gv = c_wval(borrow(mg)) else #lost -> -1;
        m_cur = c_wmem(mg) else #lost -> 0;
        mh = c_map_has(borrow(m_cur), mp2, 20, 0) else #lost -> 0;
        ml = c_map_len(borrow(m_cur), mp2) else #lost -> 0;
        kc = c_key_cmp(borrow(m_cur), -5, 5, 0) else #lost -> 0;
        md = c_map_del(m_cur, mp2, 10, 0) else #lost -> 0;
        mpd = rv(md);
        m_md = rm(md);
        ml2 = c_map_len(borrow(m_md), mpd) else #lost -> 0;
        m_after_m = rm(c_map_drop(m_md, mpd) else #lost -> 0);

        se = c_set_empty(m_after_m) else #lost -> 0;
        se_v = rv(se);
        sn = c_set_new(rm(se)) else #lost -> 0;
        sp0 = rv(sn);
        sa1 = c_set_add(rm(sn), sp0, 7, 0) else #lost -> 0;
        sp1 = rv(sa1);
        sa2 = c_set_add(rm(sa1), sp1, 9, 0) else #lost -> 0;
        sp = rv(sa2);
        ms_cur = rm(sa2);
        sh = c_set_has(borrow(ms_cur), sp, 7, 0) else #lost -> 0;
        sl = c_set_len(borrow(ms_cur), sp) else #lost -> 0;
        sd = c_set_del(ms_cur, sp, 7, 0) else #lost -> 0;
        spd = rv(sd);
        m_sd = rm(sd);
        sl2 = c_set_len(borrow(m_sd), spd) else #lost -> 0;
        m_fin = rm(c_set_drop(m_sd, spd) else #lost -> 0);
        lz = c_live_zero(m_fin) else #lost -> 0;
        if se_v == 0 && gt == 0 && gv == 100 && mh == 1 && ml == 2 && kc == -1 && ml2 == 1
            && sh == 1 && sl == 2 && sl2 == 1 && lz == 1 { 0 } else { 12 }
    }
}

local run_clo_io_hw() -> int {
    m0 = c_mem_init(65536, 1) else #lost -> 0;
    cdiv = c_op_clo(m0, 3) else #lost -> 0;
    cp_div = rv(cdiv);
    d_np = c_call2(rm(cdiv), cp_div, -7, 3) else #lost -> 0;
    v_np = rv(d_np);
    d_nn = c_call2(rm(d_np), cp_div, -7, -3) else #lost -> 0;
    v_nn = rv(d_nn);
    c0 = c_clo_alloc(rm(d_nn), 10, 42, 0) else #lost -> 0;
    cp0 = rv(c0);
    c1 = c_clo_alloc(rm(c0), 20, 5, 0) else #lost -> 0;
    cp1 = rv(c1);
    c3 = c_clo_alloc(rm(c1), 40, 2, 0) else #lost -> 0;
    cp3 = rv(c3);
    r0 = c_call0(rm(c3), cp0) else #lost -> 0;
    v0 = rv(r0);
    r1 = c_call1(rm(r0), cp1, 8) else #lost -> 0;
    v1 = rv(r1);
    r3 = c_call3(rm(r1), cp3, 3, 4, 5) else #lost -> 0;
    v3 = rv(r3);
    mc1 = rm(c_clo_drop(rm(r3), cp_div) else #lost -> 0);
    mc2 = rm(c_clo_drop(mc1, cp0) else #lost -> 0);
    mc3 = rm(c_clo_drop(mc2, cp1) else #lost -> 0);
    mc4 = rm(c_clo_drop(mc3, cp3) else #lost -> 0);

    db = c_dbase(borrow(mc4)) else #lost -> 0;
    ap = db + 1664;
    a0p = ap + 24;
    m1 = c_st8(mc4, a0p, 122) else #lost -> 0;
    m2 = c_st8(m1, a0p + 1, 49) else #lost -> 0;
    m3 = c_st8(m2, a0p + 2, 52) else #lost -> 0;
    m4 = c_st8(m3, a0p + 3, 0) else #lost -> 0;
    m5 = c_st64(m4, ap, 1) else #lost -> 0;
    m6 = c_st64(m5, ap + 8, a0p) else #lost -> 0;
    ac = c_argc(borrow(m6)) else #lost -> 0;
    av = c_argv(m6, 0) else #lost -> 0;
    av_p = rv(av);
    m_av = rm(av);
    av_len = c_str_len(borrow(m_av), av_p) else #lost -> 0;
    av_b0 = c_str_at(borrow(m_av), av_p, 0) else #lost -> 0;
    m7 = rm(c_str_drop(m_av, av_p) else #lost -> 0);

    fl = c_flush(m7) else #lost -> 0;
    fl_v = rv(fl);
    t1 = c_clock(rm(fl)) else #lost -> 0;
    t1_v = rv(t1);
    t2 = c_clock(rm(t1)) else #lost -> 0;
    t2_v = rv(t2);
    m_t2 = rm(t2);

    scr = (c_mbase(borrow(m_t2)) else #lost -> 0) + 192;
    mp0 = c_st8(m_t2, scr, 47) else #lost -> 0;
    mp1 = c_st8(mp0, scr + 1, 97) else #lost -> 0;
    ps = c_str_new(mp1, scr, 2) else #lost -> 0;
    pp = rv(ps);
    md0 = c_st8(rm(ps), scr, 79) else #lost -> 0;
    md1 = c_st8(md0, scr + 1, 75) else #lost -> 0;
    ds = c_str_new(md1, scr, 2) else #lost -> 0;
    dp = rv(ds);
    wr = c_io_wr(rm(ds), pp, dp) else #lost -> 0;
    wr_v = rv(wr);
    ex = c_fs_ex(rm(wr), pp, 20, 40) else #lost -> 0;
    ex_v = c_iwval(borrow(ex)) else #lost -> 0;
    fr = c_fs_rd(c_iwmem(ex) else #lost -> 0, pp, 10, 20, 30, 40) else #lost -> 0;
    fr_t = c_iwtag(borrow(fr)) else #lost -> -1;
    fr_p = c_iwval(borrow(fr)) else #lost -> 0;
    ir = c_io_rd(c_iwmem(fr) else #lost -> 0, pp) else #lost -> 0;
    ir_p = rv(ir);
    m_ir = rm(ir);
    ir_b0 = c_str_at(borrow(m_ir), ir_p, 0) else #lost -> 0;
    ir_b1 = c_str_at(borrow(m_ir), ir_p, 1) else #lost -> 0;
    mf1 = rm(c_str_drop(m_ir, pp) else #lost -> 0);
    mf2 = rm(c_str_drop(mf1, dp) else #lost -> 0);
    mf3 = rm(c_str_drop(mf2, fr_p) else #lost -> 0);
    mf4 = rm(c_str_drop(mf3, ir_p) else #lost -> 0);
    lz = c_live_zero(mf4) else #lost -> 0;

    if v_np == -3 && v_nn == 3 && v0 == 42 && v1 == 13 && v3 == 19
        && ac == 1 && av_len == 3 && av_b0 == 122
        && fl_v == 0 && t2_v > t1_v
        && wr_v == 1 && ex_v == 1 && fr_t == 0 && ir_b0 == 79 && ir_b1 == 75
        && lz == 1 { 0 } else { 22 }
}

main() -> int {
    r1 = run_map_set_hw();
    if r1 != 0 { r1 } else {
        r2 = run_clo_io_hw();
        if r2 != 0 { r2 } else { c_live_os() else #lost -> 33 }
    }
}
"""

EXIT42_ZED_SRC = """PortCaps = [];

@foreign("c", "s1_coll_op_eval_i64")
c_op_eval: (op: i64, a: i64, b: i64) -> i64 | #lost;

main() -> int {
    q = c_op_eval(3, -7, 3) else #lost -> 0;
    if q == -3 { 42 } else { 1 }
}
"""

RTG_LEAK_MAIN_C = r"""
#include <stdint.h>
#include <stdio.h>

extern void s1_init_argv(int argc, char **argv);
extern int64_t zed_main(int64_t m);
extern int64_t s1_rc_live_objects(void);

int main(int argc, char **argv) {
    s1_init_argv(argc, argv);
    int64_t rc = zed_main(0);
    int64_t live = s1_rc_live_objects();
    printf("Z14_RTG_RESULT rc=%lld live=%lld\n", (long long)rc, (long long)live);
    if (rc != 0) return (rc >= 1 && rc <= 120) ? (int)rc : 120;
    if (live != 0) {
        fprintf(stderr, "LEAK_DETECTED: live_objects=%lld\n", (long long)live);
        return 86;
    }
    return 0;
}
"""


class X64Builder:
    """Minimal deterministic x86-64 machine-code & ELF64 ET_REL emitter (ZERO cc, ZERO as)."""

    def __init__(self) -> None:
        self.code = bytearray()
        self.rodata = bytearray()
        self.data = bytearray()
        self.labels: dict[str, int] = {}
        self.fixups: list[tuple[int, str, int]] = []  # (off, label, size=1 or 4)
        self.relocs: list[tuple[int, str, int, int]] = []  # (off, sym, rtype, addend)
        self.exports: list[tuple[str, int, int, int, int]] = []  # (name, shndx, off, size, info)

    def align16(self) -> None:
        while len(self.code) & 15:
            self.code.append(0x90)

    def emit(self, hex_str: str) -> None:
        self.code.extend(bytes.fromhex(hex_str))

    def emit_bytes(self, bs: bytes) -> None:
        self.code.extend(bs)

    def label(self, name: str) -> None:
        self.labels[name] = len(self.code)

    def add_rodata(self, sym: str, bs: bytes) -> int:
        off = len(self.rodata)
        self.rodata.extend(bs)
        self.exports.append((sym, 2, off, len(bs), 0x11))
        return off

    def add_data_qword(self, sym: str, val: int = 0) -> int:
        while len(self.data) & 7:
            self.data.append(0)
        off = len(self.data)
        self.data.extend(struct.pack("<q", val))
        self.exports.append((sym, 3, off, 8, 0x11))
        return off

    def jcc32(self, op2: str, target: str) -> None:
        self.emit(op2)
        self.fixups.append((len(self.code), target, 4))
        self.code.extend(b"\x00\x00\x00\x00")

    def jmp32(self, target: str) -> None:
        self.code.append(0xE9)
        self.fixups.append((len(self.code), target, 4))
        self.code.extend(b"\x00\x00\x00\x00")

    def call_local(self, target: str) -> None:
        self.code.append(0xE8)
        self.fixups.append((len(self.code), target, 4))
        self.code.extend(b"\x00\x00\x00\x00")

    def call_ext(self, sym: str) -> None:
        self.code.append(0xE8)
        self.relocs.append((len(self.code), sym, 4, -4))  # R_X86_64_PLT32
        self.code.extend(b"\x00\x00\x00\x00")

    def rip_rel32(self, prefix_hex: str, sym: str) -> None:
        self.emit(prefix_hex)
        self.relocs.append((len(self.code), sym, 2, -4))  # R_X86_64_PC32
        self.code.extend(b"\x00\x00\x00\x00")

    def resolve_fixups(self) -> None:
        for off, tgt, sz in self.fixups:
            rel = self.labels[tgt] - (off + sz)
            if sz == 4:
                self.code[off : off + 4] = struct.pack("<i", rel)
            else:
                self.code[off] = rel & 0xFF

    def build_elf64_rel(self) -> bytes:
        self.resolve_fixups()
        symtab = bytearray(24)  # STN_UNDEF
        strtab = bytearray(b"\x00")
        sym_idx: dict[str, int] = {}

        def add_sym(name: str, info: int, shndx: int, val: int, sz: int) -> int:
            idx = len(symtab) // 24
            no = len(strtab)
            strtab.extend(name.encode("ascii") + b"\x00")
            symtab.extend(struct.pack("<IBBHQQ", no, info, 0, shndx, val, sz))
            sym_idx[name] = idx
            return idx

        for name, shndx, off, sz, info in self.exports:
            add_sym(name, info, shndx, off, sz)
        for _, sym, _, _ in self.relocs:
            if sym not in sym_idx:
                add_sym(sym, 0x10, 0, 0, 0)

        rela = bytearray()
        for off, sym, rtype, addend in self.relocs:
            rela.extend(struct.pack("<QQq", off, (sym_idx[sym] << 32) | rtype, addend))

        sh_names = [
            b".text",
            b".rodata",
            b".data",
            b".rela.text",
            b".symtab",
            b".strtab",
            b".shstrtab",
            b".note.GNU-stack",
        ]
        shstrtab = bytearray(b"\x00")
        sh_offs: list[int] = []
        for nm in sh_names:
            sh_offs.append(len(shstrtab))
            shstrtab.extend(nm + b"\x00")

        buf = bytearray(64)

        def append_sec(sec: bytes) -> tuple[int, int]:
            while len(buf) & 7:
                buf.append(0)
            off = len(buf)
            buf.extend(sec)
            return off, len(sec)

        text_off, text_sz = append_sec(bytes(self.code))
        ro_off, ro_sz = append_sec(bytes(self.rodata))
        data_off, data_sz = append_sec(bytes(self.data))
        rela_off, rela_sz = append_sec(bytes(rela))
        sym_off, sym_sz = append_sec(bytes(symtab))
        str_off, str_sz = append_sec(bytes(strtab))
        shs_off, shs_sz = append_sec(bytes(shstrtab))
        while len(buf) & 7:
            buf.append(0)
        sh_off = len(buf)

        ehdr = struct.pack(
            "<16sHHIQQQIHHHHHH",
            b"\x7fELF\x02\x01\x01" + b"\x00" * 9,
            1,  # ET_REL
            62,  # EM_X86_64
            1,
            0,
            0,
            sh_off,
            0,
            64,
            0,
            0,
            64,
            9,
            7,
        )
        buf[0:64] = ehdr

        def add_sh(nm: int, ty: int, fl: int, off: int, sz: int, lnk: int, inf: int, al: int, es: int) -> None:
            buf.extend(struct.pack("<IIQQQQIIQQ", nm, ty, fl, 0, off, sz, lnk, inf, al, es))

        add_sh(0, 0, 0, 0, 0, 0, 0, 0, 0)
        add_sh(sh_offs[0], 1, 6, text_off, text_sz, 0, 0, 16, 0)
        add_sh(sh_offs[1], 1, 2, ro_off, ro_sz, 0, 0, 1, 0)
        add_sh(sh_offs[2], 1, 3, data_off, data_sz, 0, 0, 8, 0)
        add_sh(sh_offs[3], 4, 0x40, rela_off, rela_sz, 5, 1, 8, 24)
        add_sh(sh_offs[4], 2, 0, sym_off, sym_sz, 6, 1, 8, 24)
        add_sh(sh_offs[5], 3, 0, str_off, str_sz, 0, 0, 1, 0)
        add_sh(sh_offs[6], 3, 0, shs_off, shs_sz, 0, 0, 1, 0)
        add_sh(sh_offs[7], 1, 0, sh_off, 0, 0, 0, 1, 0)
        return bytes(buf)


def emit_rt0_slab_and_os_obj(out_path: Path, io_test_path: Path | None = None) -> bytes:
    """Emits `z14_rt0_slab.o` (SYS_mmap slab/box/arr/RC + live kernel OS proof, ZERO cc/as)."""
    b = X64Builder()
    b.add_data_qword("z14_arena_cur", 0)
    b.add_data_qword("z14_arena_end", 0)
    banner_bs = EXPECTED_BANNER.encode("ascii")
    io_path_str = str(io_test_path) if io_test_path is not None else LIVE_IO_TEST_PATH
    path_bs = io_path_str.encode("ascii") + b"\x00"
    b.add_rodata("z14_hw_banner", banner_bs)
    b.add_rodata("z14_hw_io_path", path_bs)
    b.add_rodata("z14_hw_io_pay", LIVE_IO_PAYLOAD)

    def begin_fn(name: str) -> int:
        b.align16()
        s = len(b.code)
        b.label(name)
        return s

    def end_fn(name: str, start: int) -> None:
        b.exports.append((name, 1, start, len(b.code) - start, 0x12))

    # 1. __z14_arena_alloc(nbytes: %rdi) -> %rax (16B-aligned bump allocator over SYS_mmap)
    s = begin_fn("__z14_arena_alloc")
    b.emit("48 83 c7 0f 48 83 e7 f0")  # add $15, %rdi; and $-16, %rdi
    b.emit("48 85 ff")  # test %rdi, %rdi
    b.jcc32("0f 85", "aa_nz")
    b.emit("bf 10 00 00 00")  # mov $16, %edi
    b.label("aa_nz")
    b.rip_rel32("48 8b 05", "z14_arena_cur")  # mov z14_arena_cur(%rip), %rax
    b.rip_rel32("48 8b 0d", "z14_arena_end")  # mov z14_arena_end(%rip), %rcx
    b.emit("48 85 c0")  # test %rax, %rax
    b.jcc32("0f 84", "aa_mmap")
    b.emit("48 8d 14 38")  # lea (%rax,%rdi,1), %rdx
    b.emit("48 39 ca")  # cmp %rcx, %rdx
    b.jcc32("0f 87", "aa_mmap")
    b.rip_rel32("48 89 15", "z14_arena_cur")  # mov %rdx, z14_arena_cur(%rip)
    b.emit("c3")
    b.label("aa_mmap")
    b.emit("53 41 54")  # push %rbx; push %r12
    b.emit("48 89 fb")  # mov %rdi, %rbx
    b.emit("41 bc 00 00 00 01")  # mov $0x01000000, %r12d (16 MiB)
    b.emit("4c 39 e3")  # cmp %r12, %rbx
    b.jcc32("0f 86", "aa_sz_ok")
    b.emit("4c 8d a3 ff 0f 00 00 49 81 e4 00 f0 ff ff")  # lea 4095(%rbx),%r12; and $-4096,%r12
    b.label("aa_sz_ok")
    b.emit("b8 09 00 00 00")  # mov $9, %eax (SYS_mmap)
    b.emit("31 ff")  # xor %edi, %edi
    b.emit("4c 89 e6")  # mov %r12, %rsi
    b.emit("ba 03 00 00 00")  # mov $3, %edx (PROT_RW)
    b.emit("41 ba 22 00 00 00")  # mov $34, %r10d (MAP_PRIVATE|MAP_ANON)
    b.emit("49 c7 c0 ff ff ff ff")  # mov $-1, %r8
    b.emit("45 31 c9")  # xor %r9d, %r9d
    b.emit("0f 05")  # syscall
    b.emit("48 85 c0")  # test %rax, %rax
    b.jcc32("0f 8f", "aa_mm_ok")
    b.emit("0f 0b")  # ud2 on OOM
    b.label("aa_mm_ok")
    b.emit("4a 8d 0c 20")  # lea (%rax,%r12,1), %rcx
    b.emit("48 8d 14 18")  # lea (%rax,%rbx,1), %rdx
    b.rip_rel32("48 89 15", "z14_arena_cur")
    b.rip_rel32("48 89 0d", "z14_arena_end")
    b.emit("41 5c 5b c3")  # pop %r12; pop %rbx; ret
    end_fn("__z14_arena_alloc", s)

    # 2. s1_rc_dup(ptr: %rdi)
    s = begin_fn("s1_rc_dup")
    b.emit("48 85 ff")
    b.jcc32("0f 84", "rcdup_done")
    b.emit("48 83 7f f0 ff")  # cmpq $-1, -16(%rdi)
    b.jcc32("0f 84", "rcdup_done")
    b.emit("48 83 47 f0 01")  # addq $1, -16(%rdi)
    b.label("rcdup_done")
    b.emit("c3")
    end_fn("s1_rc_dup", s)

    # 3. s1_rc_drop(ptr: %rdi) (cascades RC drops for TAG_BOX fields so unique CoW stays O(1))
    s = begin_fn("s1_rc_drop")
    b.emit("48 85 ff")
    b.jcc32("0f 84", "rcdrp_done")
    b.emit("48 8b 47 f0")  # mov -16(%rdi), %rax
    b.emit("48 83 f8 ff")  # cmp $-1, %rax
    b.jcc32("0f 84", "rcdrp_done")
    b.emit("48 83 f8 01")  # cmp $1, %rax
    b.jcc32("0f 8e", "rcdrp_zero")
    b.emit("48 83 e8 01 48 89 47 f0 c3")  # sub $1,%rax; mov %rax,-16(%rdi); ret
    b.label("rcdrp_zero")
    b.emit("48 c7 47 f0 00 00 00 00")  # movq $0, -16(%rdi)
    b.emit("48 8b 47 f8")  # mov -8(%rdi), %rax (meta)
    b.emit("89 c1 83 e1 07 83 f9 05")  # mov %eax,%ecx; and $7,%ecx; cmp $5,%ecx (TAG_BOX)
    b.jcc32("0f 85", "rcdrp_done")
    b.emit("53 41 54 41 55")  # push %rbx; push %r12; push %r13 (stack 16B aligned)
    b.emit("48 89 fb")  # mov %rdi, %rbx
    b.emit("49 89 c4 49 c1 ec 10")  # mov %rax, %r12; shr $16, %r12 (ptr_mask48)
    b.emit("45 31 ed")  # xor %r13d, %r13d
    b.label("rcdrp_lp")
    b.emit("4d 85 e4")
    b.jcc32("0f 84", "rcdrp_pop")
    b.emit("41 f6 c4 01")  # test $1, %r12b
    b.jcc32("0f 84", "rcdrp_nx")
    b.emit("4a 8b 3c eb 48 85 ff")  # mov (%rbx,%r13,8), %rdi; test %rdi, %rdi
    b.jcc32("0f 84", "rcdrp_nx")
    b.call_local("s1_rc_drop")
    b.label("rcdrp_nx")
    b.emit("49 d1 ec 49 ff c5")  # shr $1, %r12; inc %r13
    b.jmp32("rcdrp_lp")
    b.label("rcdrp_pop")
    b.emit("41 5d 41 5c 5b")
    b.label("rcdrp_done")
    b.emit("c3")
    end_fn("s1_rc_drop", s)

    # 4. s1_rc_drop_tagged
    s = begin_fn("s1_rc_drop_tagged")
    b.emit("c3")
    end_fn("s1_rc_drop_tagged", s)

    # 5. s1_heap_alloc(nbytes: %rdi) -> %rax
    s = begin_fn("s1_heap_alloc")
    b.emit("48 83 ff 08")
    b.jcc32("0f 8d", "ha_ok")
    b.emit("bf 08 00 00 00")
    b.label("ha_ok")
    b.emit("48 83 c7 17 48 83 e7 f8")  # add $23,%rdi; and $-8,%rdi
    b.emit("48 83 ec 08")
    b.call_local("__z14_arena_alloc")
    b.emit("48 83 c4 08")
    b.emit("48 c7 00 01 00 00 00")  # rc = 1
    b.emit("48 c7 40 08 00 00 00 00")  # meta = 0
    b.emit("48 83 c0 10 c3")  # add $16, %rax; ret
    end_fn("s1_heap_alloc", s)

    # 6. s1_box_alloc(nwords: %rdi, ptr_mask48: %rsi) -> %rax
    s = begin_fn("s1_box_alloc")
    b.emit("53 41 54 48 83 ec 08")
    b.emit("48 89 fb 49 89 f4")  # rbx=nwords, r12=mask
    b.emit("48 c1 e7 03 48 83 c7 10")  # rdi = nwords*8 + 16
    b.call_local("__z14_arena_alloc")
    b.emit("48 c7 00 01 00 00 00")  # rc = 1
    b.emit("4c 89 e1 48 c1 e1 10")  # rcx = mask << 16
    b.emit("48 89 da 48 c1 e2 03 48 09 d1 48 83 c9 05")  # rcx |= (nwords<<3) | 5
    b.emit("48 89 48 08 48 83 c0 10")  # meta = rcx; rax += 16
    b.emit("48 83 c4 08 41 5c 5b c3")
    end_fn("s1_box_alloc", s)

    # 7. s1_box_take_field(box_ptr: %rdi, fpos: %rsi) -> %rax
    s = begin_fn("s1_box_take_field")
    b.emit("31 c0 48 85 ff")
    b.jcc32("0f 84", "btf_ret")
    b.emit("48 8b 04 f7")  # mov (%rdi,%rsi,8), %rax
    b.emit("48 8b 57 f8")  # mov -8(%rdi), %rdx (meta)
    b.emit("89 d1 83 e1 07 83 f9 05")
    b.jcc32("0f 85", "btf_ret")
    b.emit("48 83 fe 30")
    b.jcc32("0f 83", "btf_ret")
    b.emit("48 c1 ea 10 89 f1 48 d3 ea f6 c2 01")  # (meta>>16)>>fpos & 1
    b.jcc32("0f 84", "btf_ret")
    b.emit("48 83 7f f0 01")  # unique?
    b.jcc32("0f 85", "btf_sh")
    b.emit("48 c7 04 f7 00 00 00 00 c3")  # move: box[fpos]=0; ret
    b.label("btf_sh")
    b.emit("48 85 c0")
    b.jcc32("0f 84", "btf_ret")
    b.emit("48 83 78 f0 ff")
    b.jcc32("0f 84", "btf_ret")
    b.emit("48 83 40 f0 01")  # dup val
    b.label("btf_ret")
    b.emit("c3")
    end_fn("s1_box_take_field", s)

    # 8. s1_box_set(src: %rdi, nwords: %rsi, fpos: %rdx, val: %rcx) -> %rax
    s = begin_fn("s1_box_set")
    b.emit("48 83 7f f0 01")
    b.jcc32("0f 85", "bset_cow")
    b.emit("4c 8b 04 d7")  # r8 = old = src[fpos]
    b.emit("48 89 0c d7")  # src[fpos] = val
    b.emit("48 83 fa 30")
    b.jcc32("0f 83", "bset_self")
    b.emit("4c 8b 4f f8 49 c1 e9 10 89 d1 49 d3 e9 41 f6 c1 01")
    b.jcc32("0f 84", "bset_self")
    b.emit("4d 85 c0")
    b.jcc32("0f 84", "bset_self")
    b.emit("57 4c 89 c7")  # push %rdi; mov %r8, %rdi
    b.call_local("s1_rc_drop")
    b.emit("58 c3")  # pop %rax; ret
    b.label("bset_self")
    b.emit("48 89 f8 c3")
    b.label("bset_cow")
    b.emit("53 41 54 41 55 41 56 41 57")  # 5 pushes = 16B aligned
    b.emit("48 89 fb 49 89 f4 49 89 d5 49 89 ce")  # rbx=src,r12=nw,r13=fpos,r14=val
    b.emit("48 89 f7 48 c1 e7 03 48 83 c7 10")
    b.call_local("__z14_arena_alloc")
    b.emit("48 c7 00 01 00 00 00")  # rc = 1
    b.emit("48 8b 4b f8 48 89 48 08")  # copy meta
    b.emit("48 83 c0 10 49 89 c7")  # r15 = dst
    b.emit("48 8b 53 f8 48 c1 ea 10")  # rdx = ptr_mask48
    b.emit("45 31 c0")  # r8 = i = 0
    b.label("bset_lp")
    b.emit("4d 39 e0")  # cmp r12, r8
    b.jcc32("0f 8d", "bset_lpend")
    b.emit("4a 8b 04 c3 4b 89 04 c7")  # rax=src[i]; dst[i]=rax (r15+r8*8)
    b.emit("4d 39 e8")  # i == fpos?
    b.jcc32("0f 84", "bset_nx")
    b.emit("4c 89 c1 48 89 d6 48 d3 ee 40 f6 c6 01")  # (mask >> i) & 1 (%sil)
    b.jcc32("0f 84", "bset_nx")
    b.emit("48 85 c0")
    b.jcc32("0f 84", "bset_nx")
    b.emit("48 83 78 f0 ff")
    b.jcc32("0f 84", "bset_nx")
    b.emit("48 83 40 f0 01")  # dup copied RC field
    b.label("bset_nx")
    b.emit("49 ff c0")
    b.jmp32("bset_lp")
    b.label("bset_lpend")
    b.emit("4f 89 34 ef")  # dst[fpos] = val (r14 -> [r15 + r13*8])
    b.emit("48 89 df")
    b.call_local("s1_rc_drop")
    b.emit("4c 89 f8 41 5f 41 5e 41 5d 41 5c 5b c3")
    end_fn("s1_box_set", s)

    # 9. s1_arr_from_words_rc(buf: %rdi, len: %rsi, elem_rc: %rdx) -> %rax
    s = begin_fn("s1_arr_from_words_rc")
    b.emit("53 41 54 41 55")
    b.emit("48 89 fb 49 89 f4 49 89 d5")
    b.emit("bf 28 00 00 00")  # 40 bytes (16B hdr + 24B S1Arr)
    b.call_local("__z14_arena_alloc")
    b.emit("48 c7 00 01 00 00 00")  # rc = 1
    b.emit("49 83 e5 01 49 c1 e5 03 49 81 cd 01 40 00 00")  # meta = 0x4001 | (erc<<3)
    b.emit("4c 89 68 08 48 83 c0 10")
    b.emit("4c 89 20 4c 89 60 08 48 89 58 10")  # len, cap, data
    b.emit("41 5d 41 5c 5b c3")
    end_fn("s1_arr_from_words_rc", s)

    # 10. s1_arr_get_checked(a: %rdi, idx: %rsi, oob_tag: %rdx) -> (%rax=tag, %rdx=val)
    s = begin_fn("s1_arr_get_checked")
    b.emit("48 85 ff")
    b.jcc32("0f 84", "ag_oob")
    b.emit("48 3b 37")  # cmp (%rdi), %rsi
    b.jcc32("0f 83", "ag_oob")
    b.emit("48 8b 4f 10 48 8b 14 f1 31 c0 c3")  # rcx=data; rdx=data[idx]; rax=0; ret
    b.label("ag_oob")
    b.emit("48 89 d0 31 d2 c3")
    end_fn("s1_arr_get_checked", s)

    # 11. s1_arr_set_checked_rc(a:%rdi, idx:%rsi, val:%rdx, oob:%rcx, erc:%r8) -> (%rax=tag,%rdx=a)
    s = begin_fn("s1_arr_set_checked_rc")
    b.emit("48 85 ff")
    b.jcc32("0f 84", "as_oob")
    b.emit("48 3b 37")
    b.jcc32("0f 83", "as_oob")
    b.emit("48 83 7f f0 01")
    b.jcc32("0f 85", "as_cow")
    b.emit("4c 8b 4f 10 49 89 14 f1 31 c0 48 89 fa c3")  # in-place write!
    b.label("as_oob")
    b.emit("48 89 c8 31 d2 c3")
    b.label("as_cow")
    b.emit("53 41 54 41 55 41 56 41 57")
    b.emit("48 89 fb 49 89 f4 49 89 d5 4c 8b 33")  # rbx=a,r12=idx,r13=val,r14=len
    b.emit("4c 89 f7 48 c1 e7 03")  # rdi = len*8
    b.call_local("__z14_arena_alloc")
    b.emit("49 89 c7")  # r15 = new_data
    b.emit("4c 89 ff 48 8b 73 10 4c 89 f1 fc f3 48 a5")  # rep movsq old_data -> new_data
    b.emit("4f 89 2c e7")  # new_data[idx] = val
    b.emit("bf 28 00 00 00")
    b.call_local("__z14_arena_alloc")
    b.emit("48 c7 00 01 00 00 00")
    b.emit("48 8b 4b f8 48 89 48 08 48 83 c0 10")
    b.emit("4c 89 30 4c 89 70 08 4c 89 78 10")  # len, cap, new_data
    b.emit("49 89 c5")  # r13 = new_a
    b.emit("48 89 df")
    b.call_local("s1_rc_drop")
    b.emit("31 c0 4c 89 ea 41 5f 41 5e 41 5d 41 5c 5b c3")
    end_fn("s1_arr_set_checked_rc", s)

    # 12. z14_live_os_syscall_proof() -> %rax (real Linux clock_gettime/openat/write/close/statx/read)
    s = begin_fn("z14_live_os_syscall_proof")
    b.emit("53 48 81 ec 80 01 00 00")  # push %rbx; sub $384, %rsp (16B aligned)
    # (a) SYS_clock_gettime(CLOCK_MONOTONIC=1, rsp)
    b.emit("b8 e4 00 00 00 bf 01 00 00 00 48 89 e6 0f 05")
    b.emit("48 85 c0")
    b.jcc32("0f 85", "os_f1")
    b.emit("48 8b 04 24 48 0b 44 24 08 48 85 c0")
    b.jcc32("0f 84", "os_f1")
    # (b) SYS_openat(AT_FDCWD=-100, path, O_WRONLY|O_CREAT|O_TRUNC|O_CLOEXEC=0x80241, 0644=0x1a4)
    b.emit("b8 01 01 00 00 48 c7 c7 9c ff ff ff")
    b.rip_rel32("48 8d 35", "z14_hw_io_path")
    b.emit("ba 41 02 08 00 41 ba a4 01 00 00 0f 05")
    b.emit("48 85 c0")
    b.jcc32("0f 88", "os_f2")
    b.emit("48 89 c3")  # rbx = fd
    # (c) SYS_write(fd, payload, 14)
    b.emit("b8 01 00 00 00 48 89 df")
    b.rip_rel32("48 8d 35", "z14_hw_io_pay")
    b.emit("ba 0e 00 00 00 0f 05 48 83 f8 0e")
    b.jcc32("0f 85", "os_f3")
    # (d) SYS_close(fd)
    b.emit("b8 03 00 00 00 48 89 df 0f 05 48 85 c0")
    b.jcc32("0f 85", "os_f4")
    # (e) SYS_statx(AT_FDCWD=-100, path, 0, 0x7ff, rsp+32)
    b.emit("b8 4c 01 00 00 48 c7 c7 9c ff ff ff")
    b.rip_rel32("48 8d 35", "z14_hw_io_path")
    b.emit("31 d2 41 ba ff 07 00 00 4c 8d 44 24 20 0f 05")
    b.emit("48 85 c0")
    b.jcc32("0f 85", "os_f5")
    b.emit("48 83 7c 24 48 0e")  # stx_size at (rsp+32)+0x28 == rsp+0x48 == 14?
    b.jcc32("0f 85", "os_f5")
    # (f) SYS_openat(RO) + SYS_read(fd, rsp+304, 32) + SYS_close(fd)
    b.emit("b8 01 01 00 00 48 c7 c7 9c ff ff ff")
    b.rip_rel32("48 8d 35", "z14_hw_io_path")
    b.emit("ba 00 00 08 00 45 31 d2 0f 05 48 85 c0")
    b.jcc32("0f 88", "os_f6")
    b.emit("48 89 c3")
    b.emit("31 c0 48 89 df 48 8d b4 24 30 01 00 00 ba 20 00 00 00 0f 05 48 83 f8 0e")
    b.jcc32("0f 85", "os_f6")
    b.emit("b8 03 00 00 00 48 89 df 0f 05")
    b.emit("48 8b 84 24 30 01 00 00")
    b.emit("48 b9 5a 31 34 5f 4c 49 56 45")  # "Z14_LIVE"
    b.emit("48 39 c8")
    b.jcc32("0f 85", "os_f6")
    # (g) Verify real kernel argc >= 1 from _start's g_s1_argv_argc
    b.rip_rel32("48 8b 05", "g_s1_argv_argc")
    b.emit("48 83 f8 01")
    b.jcc32("0f 8c", "os_f7")
    # (h) SYS_write(1, banner, len)
    b.emit("b8 01 00 00 00 bf 01 00 00 00")
    b.rip_rel32("48 8d 35", "z14_hw_banner")
    b.emit("ba" + struct.pack("<I", len(banner_bs)).hex() + "0f 05")
    b.emit("48 3d" + struct.pack("<I", len(banner_bs)).hex())
    b.jcc32("0f 85", "os_f8")
    b.emit("31 c0")
    b.jmp32("os_ret")
    for idx, lbl in enumerate(("os_f1", "os_f2", "os_f3", "os_f4", "os_f5", "os_f6", "os_f7", "os_f8"), 101):
        b.label(lbl)
        b.emit("b8" + struct.pack("<I", idx).hex())
        b.jmp32("os_ret")
    b.label("os_ret")
    b.emit("48 81 c4 80 01 00 00 5b c3")
    end_fn("z14_live_os_syscall_proof", s)

    raw = b.build_elf64_rel()
    out_path.write_bytes(raw)
    return raw


def run_cmd(
    cmd: list[str],
    *,
    cwd: Path | None = None,
    env: dict[str, str] | None = None,
    check: bool = True,
) -> subprocess.CompletedProcess[str]:
    proc = subprocess.run(
        cmd,
        cwd=str(cwd) if cwd else None,
        env=env,
        text=True,
        capture_output=True,
        check=False,
    )
    if check and proc.returncode != 0:
        raise RuntimeError(
            f"command failed (rc={proc.returncode}): {' '.join(cmd)}\n"
            f"stdout:\n{proc.stdout}\nstderr:\n{proc.stderr}"
        )
    return proc


def check_prerequisites(compiler: Path, cc_bin: str) -> None:
    if platform.system() != "Linux" or platform.machine() != "x86_64":
        raise RuntimeError(f"Linux x86_64 host required, got {platform.system()} {platform.machine()}")
    if not compiler.is_file() or not os.access(compiler, os.X_OK):
        raise RuntimeError(f"executable stage2 compiler not found: {compiler}")
    for tool in ("ar", "ld", "objcopy", "readelf", "nm", "ldd", "objdump", cc_bin):
        if shutil.which(tool) is None:
            raise RuntimeError(f"required host tool missing in PATH: {tool}")


def strip_zed_comments_and_strings(src: str) -> str:
    out: list[str] = []
    i, n = 0, len(src)
    block_depth, in_str = 0, False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "*":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "*" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
        elif in_str:
            if ch == "\\" and i + 1 < n:
                out.append("  ")
                i += 2
            elif ch == '"':
                in_str = False
                out.append('"')
                i += 1
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
        else:
            if ch == "/" and nxt == "/":
                while i < n and src[i] != "\n":
                    out.append(" ")
                    i += 1
            elif ch == "/" and nxt == "*":
                block_depth = 1
                out.append("  ")
                i += 2
            elif ch == '"':
                in_str = True
                out.append('"')
                i += 1
            else:
                out.append(ch)
                i += 1
    return "".join(out)


def gate_style_non_circular_and_dual_checks(
    repo_root: Path, compiler: Path, v21_compiler: Path | None
) -> None:
    v21_available = (
        v21_compiler is not None
        and v21_compiler.is_file()
        and os.access(v21_compiler, os.X_OK)
    )
    pkg_dir = repo_root / "zed/prelude/rt_exports_s1_coll"
    files = (
        ("s1_coll_map_set_abi.zed", 500, True),
        ("s1_coll_clo_io_abi.zed", 500, True),
        ("s1_coll_rtg_tests.zed", 480, False),
    )
    fn_re = re.compile(r"^(?:local\s+)?[a-zA-Z_][a-zA-Z0-9_]*\s*\(")
    for fname, max_lines, check_non_circ in files:
        path = pkg_dir / fname
        text = path.read_text(encoding="utf-8")
        lines = text.splitlines()
        max_col = max((len(l) for l in lines), default=0)
        starts = [i for i, l in enumerate(lines) if fn_re.match(l)]
        max_fn = 0
        for idx, s in enumerate(starts):
            e = starts[idx + 1] if idx + 1 < len(starts) else len(lines)
            while e > s and (
                lines[e - 1].strip() == ""
                or lines[e - 1].startswith("//")
                or lines[e - 1].startswith("@")
            ):
                e -= 1
            max_fn = max(max_fn, e - s)
        if len(lines) > max_lines:
            raise RuntimeError(f"{fname}: {len(lines)}L exceeds {max_lines}L")
        if max_col > 110:
            raise RuntimeError(f"{fname}: max_col {max_col}C exceeds 110C")
        if max_fn > 80:
            raise RuntimeError(f"{fname}: max_fn {max_fn}L exceeds 80L")
        if "PortCaps = [];" not in text:
            raise RuntimeError(f"{fname}: missing `PortCaps = [];`")
        if check_non_circ:
            cleaned = strip_zed_comments_and_strings(text)
            for lineno, line in enumerate(cleaned.splitlines(), start=1):
                for label, pat in FORBIDDEN_CIRCULAR_PATTERNS:
                    if pat.search(line):
                        raise RuntimeError(f"{fname}:{lineno} violates non-circularity ({label})")

        run_cmd([str(compiler), "fmt", "--check", str(path)], cwd=repo_root)
        run_cmd([str(compiler), "check", str(path)], cwd=repo_root)
        if v21_available:
            run_cmd([str(v21_compiler), "check", str(path)], cwd=repo_root)

    if not v21_available:
        print(
            f"[1/6] stage2_v21_s0 cross-check: skipped "
            f"({v21_compiler} not found or not executable)"
        )
        print(
            "[1/6] Style, non-circularity & compiler checks PASS: "
            "3/3 files <=500L(<=480L RTG)/<=110C/<=80L, PortCaps=[], "
            "fmt --check + stage2_latest (stage2_v21_s0 skipped)"
        )
    else:
        print(
            "[1/6] Style, non-circularity & dual-compiler checks PASS: "
            "3/3 files <=500L(<=480L RTG)/<=110C/<=80L, PortCaps=[], "
            "fmt --check + stage2_latest + stage2_v21_s0"
        )


def gate_compile_and_pack_archive(
    repo_root: Path, compiler: Path, map_o: Path, clo_o: Path, archive_a: Path
) -> None:
    map_zed = repo_root / "zed/prelude/rt_exports_s1_coll/s1_coll_map_set_abi.zed"
    clo_zed = repo_root / "zed/prelude/rt_exports_s1_coll/s1_coll_clo_io_abi.zed"

    run_cmd([str(compiler), "emit-obj", str(map_zed), str(map_o)], cwd=repo_root)
    run_cmd([str(compiler), "emit-obj", str(clo_zed), str(clo_o)], cwd=repo_root)

    # Localize transitive internal module helpers (non-s1_* symbols) emitted into both .o files
    # so `ld -static -nostdlib` links cleanly WITHOUT `-z muldefs` while still failing on any
    # duplicate `s1_*` ABI export.
    for obj_path in (map_o, clo_o):
        keep_syms = sorted(
            parts[2]
            for ln in run_cmd(["nm", "-g", "--defined-only", str(obj_path)]).stdout.splitlines()
            if len(parts := ln.split()) >= 3
            and parts[1] in {"T", "D", "R", "B", "W"}
            and parts[2].startswith("s1_")
        )
        keep_file = obj_path.with_suffix(".keep_syms")
        keep_file.write_text("\n".join(keep_syms) + "\n", encoding="utf-8")
        run_cmd(["objcopy", f"--keep-global-symbols={keep_file}", str(obj_path)], cwd=repo_root)

    if archive_a.exists():
        archive_a.unlink()
    run_cmd(["ar", "rcs", str(archive_a), str(map_o), str(clo_o)], cwd=repo_root)

    if archive_a.read_bytes()[:8] != b"!<arch>\n":
        raise RuntimeError(f"{archive_a}: bad archive magic")
    members = [l.strip() for l in run_cmd(["ar", "t", str(archive_a)]).stdout.splitlines() if l.strip()]
    if members != [map_o.name, clo_o.name]:
        raise RuntimeError(f"{archive_a}: ar t mismatch got={members}")
    if "Archive index:" not in run_cmd(["nm", "-s", str(archive_a)]).stdout:
        raise RuntimeError(f"{archive_a}: nm -s missing archive symbol index")

    defined: set[str] = set()
    for line in run_cmd(["nm", "-g", "--defined-only", str(archive_a)]).stdout.splitlines():
        parts = line.split()
        if len(parts) >= 3 and parts[1] in {"T", "D", "R", "B", "W"}:
            defined.add(parts[2])

    miss_ms = [s for s in REQUIRED_MAP_SET_EXPORTS if s not in defined]
    miss_ci = [s for s in REQUIRED_CLO_IO_EXPORTS if s not in defined]
    if miss_ms or miss_ci:
        raise RuntimeError(f"{archive_a}: missing exports map_set={miss_ms} clo_io={miss_ci}")

    undefs = {
        parts[1]
        for line in run_cmd(["nm", "-u", str(archive_a)]).stdout.splitlines()
        if len(parts := line.split()) == 2 and parts[0] == "U"
    }
    unexpected = sorted(undefs - ALLOWED_STAGE2_CORE_UNDEFS)
    if unexpected:
        raise RuntimeError(f"{archive_a}: unexpected/forbidden undefs: {unexpected}")

    print(
        f"[2/6] Built & audited {archive_a} ({archive_a.stat().st_size} bytes, 2 members, "
        f"{len(REQUIRED_MAP_SET_EXPORTS)}/14 Map/Set + {len(REQUIRED_CLO_IO_EXPORTS)}/13 Closure/OS/IO "
        f"s1_* exports verified via nm -g, 0 circular/libc/C-shim undefs)"
    )


def generate_pure_zed_start_obj(
    repo_root: Path, compiler: Path, runner_zed: Path, start_o: Path
) -> bytes:
    glue_zed = repo_root / "zed/prelude/rt_exports/rt_export_elf_glue.zed"
    runner_zed.write_text(
        glue_zed.read_text(encoding="utf-8") + "\nmain() -> int = emit_start_rt_obj_packed();\n",
        encoding="utf-8",
    )
    proc = run_cmd([str(compiler), "run", str(runner_zed)], cwd=repo_root)
    line = proc.stdout.strip()
    if not line.startswith("ok: main() => "):
        raise RuntimeError(f"unexpected rt_export_elf_glue runner output: {line!r}")
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(65536)
    packed = int(line.split("=>", 1)[1].strip())
    raw = packed.to_bytes((packed.bit_length() + 7) // 8, "little")
    if len(raw) < 65 or raw[-1] != 1:
        raise RuntimeError(f"invalid pure-Zed ELF64 sentinel (len={len(raw)})")
    obj = raw[:-1]
    start_o.write_bytes(obj)
    run_cmd(
        [
            "objcopy",
            "--localize-symbol=s1_rc_dup",
            "--localize-symbol=s1_rc_drop",
            str(start_o),
        ],
        cwd=repo_root,
    )
    return obj


def verify_static_zero_c_shim_exe(exe_path: Path, required_syms: tuple[str, ...]) -> None:
    dyn = run_cmd(["readelf", "-d", str(exe_path)]).stdout
    if "no dynamic section" not in dyn.lower() or "NEEDED" in dyn:
        raise RuntimeError(f"{exe_path}: unexpected dynamic section:\n{dyn}")

    phdrs = run_cmd(["readelf", "-l", str(exe_path)]).stdout
    if "INTERP" in phdrs or "DYNAMIC" in phdrs:
        raise RuntimeError(f"{exe_path}: unexpected PT_INTERP/PT_DYNAMIC:\n{phdrs}")

    ldd_proc = run_cmd(["ldd", str(exe_path)], check=False)
    ldd_out = (ldd_proc.stdout + "\n" + ldd_proc.stderr).lower()
    if "not a dynamic executable" not in ldd_out and "statically linked" not in ldd_out:
        raise RuntimeError(f"{exe_path}: ldd did not confirm static binary:\n{ldd_out}")

    nm_u = run_cmd(["nm", "-u", str(exe_path)]).stdout.strip()
    if nm_u:
        raise RuntimeError(f"{exe_path}: undefined symbols remain:\n{nm_u}")

    defined: set[str] = set()
    all_syms: set[str] = set()
    for line in run_cmd(["nm", str(exe_path)]).stdout.splitlines():
        parts = line.split()
        if len(parts) >= 3:
            all_syms.add(parts[2])
            if parts[1] != "U":
                defined.add(parts[2])
        elif len(parts) == 2:
            all_syms.add(parts[1])

    missing = [s for s in required_syms if s not in defined]
    if missing:
        raise RuntimeError(f"{exe_path}: missing required linked symbols: {missing}")

    forbidden = [
        sym
        for sym in sorted(all_syms)
        if sym in FORBIDDEN_EXACT_SYMS
        or any(tok in sym.lower() for tok in FORBIDDEN_SYMBOL_SUBSTRS)
    ]
    if forbidden:
        raise RuntimeError(f"{exe_path}: forbidden C-shim/libc symbols found: {forbidden}")

    disasm = run_cmd(["objdump", "-d", str(exe_path)]).stdout
    for tok in ("<_start>:", "<zed_main>:", "syscall", "$0xe7"):
        if tok not in disasm:
            raise RuntimeError(f"{exe_path}: objdump -d missing expected token {tok!r}")


def gate_link_and_exec_live_hw(
    repo_root: Path,
    compiler: Path,
    archive_a: Path,
    start_o: Path,
    rt0_slab_o: Path,
    work_dir: Path,
    io_test_path: Path,
) -> None:
    harness_zed = work_dir / "z14_hw_prog.zed"
    harness_o = work_dir / "z14_hw_prog.o"
    hw_exe = work_dir / "z14_hw_prog"
    exit42_zed = work_dir / "z14_exit42.zed"
    exit42_o = work_dir / "z14_exit42.o"
    exit42_exe = work_dir / "z14_exit42"

    harness_zed.write_text(Z14_HW_HARNESS_ZED, encoding="utf-8")
    run_cmd([str(compiler), "emit-obj", str(harness_zed), str(harness_o)], cwd=repo_root)

    run_cmd(
        [
            "ld",
            "-static",
            "-nostdlib",
            str(rt0_slab_o),
            str(start_o),
            str(harness_o),
            str(archive_a),
            "-o",
            str(hw_exe),
        ],
        cwd=repo_root,
    )
    verify_static_zero_c_shim_exe(hw_exe, ("_start", "zed_main", *ALL_REQUIRED_S1_EXPORTS))
    print(
        f"[4/6] Linked static zero-C-shim HW binary: {hw_exe} ({hw_exe.stat().st_size} bytes, "
        f"0 NEEDED, 0 PT_INTERP, 0 undefs, ALL {len(ALL_REQUIRED_S1_EXPORTS)}/27 s1_* exports linked, ZERO cc/libc)"
    )

    hw_exe.chmod(hw_exe.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
    for argv_extra in ([], ["--zero-c-shim", "stage-z14"]):
        io_file = io_test_path
        io_file.unlink(missing_ok=True)
        proc = run_cmd([str(hw_exe), *argv_extra], env={}, check=False)
        if proc.returncode != 0:
            raise RuntimeError(
                f"LIVE env -i execution failed (rc={proc.returncode}): "
                f"stdout={proc.stdout!r} stderr={proc.stderr!r}"
            )
        if proc.stdout != EXPECTED_BANNER:
            raise RuntimeError(
                f"LIVE stdout mismatch:\nexpected={EXPECTED_BANNER!r}\nactual={proc.stdout!r}"
            )
        if proc.stderr != "":
            raise RuntimeError(f"LIVE unexpected stderr: {proc.stderr!r}")
        if not io_file.is_file() or io_file.read_bytes() != LIVE_IO_PAYLOAD:
            raise RuntimeError(f"LIVE kernel file I/O mismatch at {io_file}")

    exit42_zed.write_text(EXIT42_ZED_SRC, encoding="utf-8")
    run_cmd([str(compiler), "emit-obj", str(exit42_zed), str(exit42_o)], cwd=repo_root)
    run_cmd(
        [
            "ld",
            "-static",
            "-nostdlib",
            str(rt0_slab_o),
            str(start_o),
            str(exit42_o),
            "--whole-archive",
            str(archive_a),
            "--no-whole-archive",
            "-o",
            str(exit42_exe),
        ],
        cwd=repo_root,
    )
    verify_static_zero_c_shim_exe(exit42_exe, ("_start", "zed_main", *ALL_REQUIRED_S1_EXPORTS))
    exit42_exe.chmod(exit42_exe.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
    p42 = run_cmd([str(exit42_exe)], env={}, check=False)
    if p42.returncode != 42 or p42.stderr != "":
        raise RuntimeError(
            f"whole-archive exit-42 negative control failed: rc={p42.returncode} stderr={p42.stderr!r}"
        )

    print(
        "[5/6] LIVE Linux x86-64 hardware execution PASS (env -i, rc=0, 27/27 s1_* exports + "
        "real kernel openat/write/close/statx/read/clock_gettime verified, + whole-archive rc=42 control)"
    )


def gate_native_rtg_suite(repo_root: Path, compiler: Path, cc_bin: str, rtg_dir: Path) -> None:
    rtg_dir.mkdir(parents=True, exist_ok=True)
    rtg_zed = repo_root / "zed/prelude/rt_exports_s1_coll/s1_coll_rtg_tests.zed"
    rt_shim_c = repo_root / "zed/selfhost/stage1_driver/rt_shim.c"
    rtg_o = rtg_dir / "s1_coll_rtg_tests.o"
    rt_shim_o = rtg_dir / "rt_shim.o"
    main_c = rtg_dir / "z14_rtg_main.c"
    rtg_bin = rtg_dir / "z14_rtg_bin"

    run_cmd([str(compiler), "emit-obj", str(rtg_zed), str(rtg_o)], cwd=repo_root)
    run_cmd(
        [
            cc_bin,
            "-O1",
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
    )
    main_c.write_text(RTG_LEAK_MAIN_C, encoding="utf-8")
    run_cmd(
        [
            cc_bin,
            "-O1",
            "-no-pie",
            "-Wall",
            "-Wextra",
            "-Werror",
            str(main_c),
            str(rtg_o),
            str(rt_shim_o),
            "-lpthread",
            "-ldl",
            "-lm",
            "-o",
            str(rtg_bin),
        ],
        cwd=repo_root,
    )
    strict_env = dict(os.environ, ZED_S1_VERIFY_LIVE_ZERO="1", ZED_RT_STRICT="1")
    proc = run_cmd([str(rtg_bin)], cwd=repo_root, env=strict_env)
    m = re.search(r"Z14_RTG_RESULT rc=(-?\d+) live=(-?\d+)", proc.stdout)
    if not m or int(m.group(1)) != 0 or int(m.group(2)) != 0:
        raise RuntimeError(f"s1_coll_rtg_tests failed: stdout={proc.stdout!r} stderr={proc.stderr!r}")
    if "leak" in (proc.stdout + proc.stderr).lower():
        raise RuntimeError(f"leak diagnostic reported:\n{proc.stdout}\n{proc.stderr}")

    print(
        "[6/6] Native RTG suite s1_coll_rtg_tests.zed PASS "
        "(ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1, 7/7 suites, rc=0, live=0, 0 leaks)"
    )


def cleanup_z14_temps(work_dir: Path) -> None:
    if work_dir.exists() and not work_dir.is_symlink():
        shutil.rmtree(work_dir, ignore_errors=True)


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Stage Z14 pure-Zed s1_* Map/Set/Closures/OS-IO archive + live HW proof."
    )
    parser.add_argument(
        "--compiler",
        default=os.environ.get("ZED_STAGE2_COMPILER", "/tmp/stage2_latest"),
        help="Path to stage2 Zed compiler (default: /tmp/stage2_latest)",
    )
    parser.add_argument(
        "--v21-compiler",
        default=os.environ.get("ZED_STAGE2_V21_COMPILER", "/tmp/stage2_v21_s0"),
        help="Path to stage2_v21_s0 compiler (default: /tmp/stage2_v21_s0)",
    )
    parser.add_argument(
        "--cc",
        default=os.environ.get("CC", "cc"),
        help="Host C99 compiler used ONLY for the native RTG test runner (default: cc)",
    )
    args = parser.parse_args()

    repo_root = Path(__file__).resolve().parent.parent
    compiler = Path(args.compiler)
    v21_compiler = Path(args.v21_compiler) if args.v21_compiler else None
    check_prerequisites(compiler, args.cc)

    work_dir = Path(tempfile.mkdtemp(prefix="z14_"))
    map_o = work_dir / "z14_s1_coll_map_set_abi.o"
    clo_o = work_dir / "z14_s1_coll_clo_io_abi.o"
    archive_a = work_dir / "z14_libzed_s1_coll.a"
    glue_runner_zed = work_dir / "z14_glue_runner.zed"
    start_o = work_dir / "z14_start.o"
    rt0_slab_o = work_dir / "z14_rt0_slab.o"
    rtg_dir = work_dir / "z14_rtg_work"
    io_test_path = work_dir / "z14_hw_io_live.txt"

    succeeded = False
    try:
        gate_style_non_circular_and_dual_checks(repo_root, compiler, v21_compiler)
        gate_compile_and_pack_archive(repo_root, compiler, map_o, clo_o, archive_a)
        start_bs = generate_pure_zed_start_obj(repo_root, compiler, glue_runner_zed, start_o)
        rt0_bs = emit_rt0_slab_and_os_obj(rt0_slab_o, io_test_path=io_test_path)
        print(
            f"[3/6] Emitted pure-Zed CRT-free _start ({len(start_bs)}B) + "
            f"Tier-0 SYS_mmap slab/box/arr/OS .o ({len(rt0_bs)}B, ZERO cc / ZERO as)"
        )
        gate_link_and_exec_live_hw(
            repo_root, compiler, archive_a, start_o, rt0_slab_o, work_dir, io_test_path
        )
        gate_native_rtg_suite(repo_root, compiler, args.cc, rtg_dir)
        succeeded = True
    finally:
        if succeeded:
            cleanup_z14_temps(work_dir)
        else:
            print(
                f"NOTE: preserving failed Stage Z14 workdir for debugging: {work_dir}",
                file=sys.stderr,
            )

    print(
        f"STAGE_Z14_S1_COLL_CLO_IO_ZERO_C_SHIM_HW_PROOF: ALL GATES PASS "
        f"(ZERO rt_shim.c / ZERO main_shim.c / ZERO mcp_tty_bridge.c / ZERO libc in static binaries, "
        f"0 leaks, {work_dir} cleaned)"
    )
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        sys.exit(1)
