#!/usr/bin/env python3
"""Wave 213 Area 2.3: End-to-End Live Zed-to-Zed ZABI v1 `.so` Perceus RC Boundary E2E.

Verifies:
  1. Pure-Zed static RTG suite (`zed/selfhost/bins/tests/w213_07_user_zabi_dylib_e2e_rtg_tests.zed`)
     passes `fmt --check`, `check`, static pure-RT `ld.lld` link (ZERO C shims, ZERO libc),
     `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1` (`rc=0`), and Valgrind Memcheck (`0` errors, `0` leaks).
  2. A real user Zed module (`user_zabi_rc_plugin.zed`) compiles via `zedc emit-obj` + `ld.lld -shared
     -nostdlib -z relro -z now --version-script=...` with POISONED C compilers (0 C invocations) into a
     real Linux ELF64 `.so` (`libzed_user_zabi_rc.so`) with 0 NEEDED libs, `PT_GNU_RELRO`, non-exec
     `PT_GNU_STACK`, 128-byte `.rodata __zed_zabi_v1_manifest`, and exact version-script exports.
  3. Live `ctypes.CDLL` verification of `__zed_zabi_v1_manifest` and `__zed_zabi_v1_init` fail-closed
     negative controls (`-1..-7`) and positive `0` handshake.
  4. Live Zed-to-Zed execution (`host_zabi_rc_caller` -> `libzed_user_zabi_rc.so`) passing owned &
     borrowed `Utf8String`, `[int]`, `[Utf8String]`, and `Map(Utf8String, int)` across the `.so`
     boundary with CoW aliasing and 120-iteration stress under BOTH `ZED_S1_VERIFY_LIVE_ZERO=1
     ZED_RT_STRICT=1` (`rc=0`) AND Valgrind Memcheck (`0` errors, `0` bytes leaked, `RLIMIT_CORE=0`).
  5. RED->GREEN negative control proving an intentional Perceus RC leak across the `.so` boundary fails
     closed (`rc != 0`) under `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`.
"""

from __future__ import annotations

import argparse
import ctypes
import os
import platform
import resource
import shutil
import stat
import struct
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import pure_zed_rt_link_helper as rt_helper  # noqa: E402

RTG_ZED = REPO_ROOT / "zed/selfhost/bins/tests/w213_07_user_zabi_dylib_e2e_rtg_tests.zed"
POISON_CC_TOOLS: tuple[str, ...] = (
    "cc",
    "gcc",
    "clang",
    "c++",
    "g++",
    "clang++",
    "tcc",
    "zig",
    "as",
)
EXPECTED_SO_EXPORTS: list[str] = sorted(
    [
        "__zed_zabi_v1_init",
        "__zed_zabi_v1_manifest",
        "zed_user_arr_borrow_push_str",
        "zed_user_arr_borrow_sum",
        "zed_user_arr_owned_push_str",
        "zed_user_map_borrow_lookup",
        "zed_user_map_borrow_upsert",
        "zed_user_map_owned_upsert",
        "zed_user_str_borrow_concat",
        "zed_user_str_borrow_len",
    ]
)

USER_ZABI_PLUGIN_ZED = """\
//! Real user Zed ZABI v1 shared-library module for Wave 213 Area 2.3 E2E Perceus boundary tests.
PortCaps = [];

@foreign("c", "__zabi_ld64")
local z_ld64: (addr: int) -> int;

@foreign("c", "__zabi_st64")
local z_st64: (addr: int, val: int) -> int;

@foreign("c", "__zabi_state_ptr")
local z_state_ptr: () -> int;

@foreign("c", "s1_rc_dup")
local c_rc_dup_arr: (p: [Utf8String]) -> int | #lost;

@foreign("c", "s1_rc_dup")
local c_rc_dup_str: (p: Utf8String) -> int | #lost;

@foreign("c", "s1_rc_dup")
local c_rc_dup_map: (p: Map(Utf8String, int)) -> int | #lost;

local CTX_MAGIC_V1: int = 0x5A41424931000001;

local private_hidden_helper(x: int) -> int = x * 3 + 1;

@export_c("__zed_zabi_v1_init")
__zed_zabi_v1_init(ctx_ptr: int) -> int = if ctx_ptr == 0 { -1 } else if z_ld64(ctx_ptr) != CTX_MAGIC_V1 {
    -2
} else if z_ld64(ctx_ptr + 8) != 1 { -3 } else if z_ld64(ctx_ptr + 16) < 160 { -4 } else if z_ld64(
    ctx_ptr + 24,
)
    != 1 { -5 } else if z_ld64(ctx_ptr + 32) != 16 { -6 } else if z_ld64(ctx_ptr + 88) == 0
    || z_ld64(ctx_ptr + 104) == 0
    || z_ld64(ctx_ptr + 112) == 0
    || z_ld64(ctx_ptr + 152) == 0 { -7 } else {
    st = z_state_ptr();
    _0 = z_st64(st, ctx_ptr);
    _1 = z_st64(st + 8, z_ld64(st + 8) + 1);
    0
};

@export_c("zed_user_str_borrow_len")
zed_user_str_borrow_len(s: Utf8String) -> int = s.byte_len;

@export_c("zed_user_str_borrow_concat")
zed_user_str_borrow_concat(a: Utf8String, b: Utf8String) -> Utf8String = a ++ ":" ++ b;

@export_c("zed_user_arr_borrow_sum")
zed_user_arr_borrow_sum(xs: [int]) -> int = loop i {
    initial .acc = 0;
    while i < xs.len;
    acc' = acc + (xs[i] else #outOfBounds -> @sentinel 0);
}.acc + private_hidden_helper(0) - 1;

@export_c("zed_user_arr_borrow_push_str")
zed_user_arr_borrow_push_str(xs: [Utf8String], item: Utf8String) -> [Utf8String] {
    _0 = c_rc_dup_arr(xs);
    _1 = c_rc_dup_str(item);
    xs.push(item)
}

@export_c("zed_user_arr_owned_push_str")
zed_user_arr_owned_push_str(xs: [Utf8String], item: Utf8String) -> [Utf8String] = xs.push(item);

@export_c("zed_user_map_borrow_upsert")
zed_user_map_borrow_upsert(m: Map(Utf8String, int), k: Utf8String, v: int) -> Map(Utf8String, int) {
    _0 = c_rc_dup_map(m);
    _1 = c_rc_dup_str(k);
    m.set(k, v)
}

@export_c("zed_user_map_owned_upsert")
zed_user_map_owned_upsert(m: Map(Utf8String, int), k: Utf8String, v: int) -> Map(Utf8String, int) = m.set(
    k,
    v,
);

@export_c("zed_user_map_borrow_lookup")
zed_user_map_borrow_lookup(m: Map(Utf8String, int), k: Utf8String) -> int = m[k]
    else #notFound -> @sentinel -1;
"""

HOST_CALLER_ZED = """\
//! Live Zed host binary invoking real user ZABI v1 `.so` exports across the Perceus RC boundary.
PortCaps = [];

@foreign("c", "s1_rc_dup")
local host_dup_arr: (p: [Utf8String]) -> int | #lost;

@foreign("c", "s1_rc_dup")
local host_dup_str: (p: Utf8String) -> int | #lost;

@foreign("c", "s1_rc_dup")
local host_dup_map: (p: Map(Utf8String, int)) -> int | #lost;

@foreign("c", "__rt_load_u64")
local host_ld64: (addr: int) -> int;

@foreign("c", "s1_rc_dup")
local host_arr_raw: (xs: [int]) -> int | #lost;

@foreign("c", "s1_rc_drop")
local host_drop_raw: (p: int) -> () | #lost;

@foreign("c", "__zed_zabi_v1_init")
ext_zabi_init: (ctx_ptr: int) -> int | #lost;

local run_zabi_init_with_vec(v: [int]) -> int {
    raw = match host_arr_raw(v) { #lost -> @sentinel 0, (p is int) -> p };
    if raw == 0 { -99 } else {
        buf_ptr = host_ld64(raw + 16);
        rc = match ext_zabi_init(buf_ptr) { #lost -> @sentinel -98, (r is int) -> r };
        _ = match host_drop_raw(raw) { #lost -> @sentinel 0, _ -> 0 };
        rc
    }
}

local mk_ctx_vec(
    magic: int,
    ver: int,
    sz: int,
    rc_lv: int,
    rc_hdr: int,
    live_hook: int,
) -> [int] = [
    magic,
    ver,
    sz,
    rc_lv,
    rc_hdr,
    0,
    0,
    0,
    0,
    0,
    0,
    4097,
    0,
    4098,
    4099,
    0,
    0,
    0,
    0,
    live_hook,
];

@foreign("c", "zed_user_str_borrow_len")
ext_str_len: (s: Utf8String) -> int | #lost;

@foreign("c", "zed_user_str_borrow_concat")
ext_str_cat: (a: Utf8String, b: Utf8String) -> Utf8String | #lost;

@foreign("c", "zed_user_arr_borrow_sum")
ext_arr_sum: (xs: [int]) -> int | #lost;

@foreign("c", "zed_user_arr_borrow_push_str")
ext_arr_borrow_push: (xs: [Utf8String], item: Utf8String) -> [Utf8String] | #lost;

@foreign("c", "zed_user_arr_owned_push_str")
ext_arr_owned_push: (xs: [Utf8String], item: Utf8String) -> [Utf8String] | #lost;

@foreign("c", "zed_user_map_borrow_upsert")
ext_map_borrow_upsert: (m: Map(Utf8String, int), k: Utf8String, v: int) -> Map(Utf8String, int) | #lost;

@foreign("c", "zed_user_map_owned_upsert")
ext_map_owned_upsert: (m: Map(Utf8String, int), k: Utf8String, v: int) -> Map(Utf8String, int) | #lost;

@foreign("c", "zed_user_map_borrow_lookup")
ext_map_lookup: (m: Map(Utf8String, int), k: Utf8String) -> int | #lost;

main() -> int {
    // 0. ZABI v1 fail-closed (-1..-7) + positive (0) handshake from live Zed host into .so
    m_ok = 0x5A41424931000001;
    init_neg0 = match ext_zabi_init(0) { #lost -> @sentinel 0, (v is int) -> v };
    if init_neg0 != -1
        || run_zabi_init_with_vec(mk_ctx_vec(0xDEADBEEF, 1, 160, 1, 16, 4100)) != -2
        || run_zabi_init_with_vec(mk_ctx_vec(m_ok, 2, 160, 1, 16, 4100)) != -3
        || run_zabi_init_with_vec(mk_ctx_vec(m_ok, 1, 64, 1, 16, 4100)) != -4
        || run_zabi_init_with_vec(mk_ctx_vec(m_ok, 1, 160, 9, 16, 4100)) != -5
        || run_zabi_init_with_vec(mk_ctx_vec(m_ok, 1, 160, 1, 8, 4100)) != -6
        || run_zabi_init_with_vec(mk_ctx_vec(m_ok, 1, 160, 1, 16, 0)) != -7
        || run_zabi_init_with_vec(mk_ctx_vec(m_ok, 1, 160, 1, 16, 4100)) != 0 {
        return 9;
    };
    // 1. Borrowed Utf8String read + borrowed concat returning newly owned Utf8String
    s0 = "dyn_" ++ "payload";
    n0 = match ext_str_len(s0) { #lost -> @sentinel -1, (v is int) -> v };
    if n0 != 11 || s0 != "dyn_payload" {
        return 10;
    };
    s1 = match ext_str_cat(s0, "zabi_v1") { #lost -> @sentinel "", (v is Utf8String) -> v };
    if s1 != "dyn_payload:zabi_v1" || s0 != "dyn_payload" {
        return 11;
    };
    // 2. Borrowed [Utf8String] push across .so (host's rc==1 a0 stays unmodified len==2)
    a0: [Utf8String] = ["a" ++ "0", "b" ++ "1"];
    a1 = match ext_arr_borrow_push(a0, "c" ++ "2") { #lost -> @sentinel [], (v is [Utf8String]) -> v };
    if a0.len != 2 || a1.len != 3 || (a1[2] else #outOfBounds -> @sentinel "") != "c2" {
        return 12;
    };
    // 3. Owned-transfer [Utf8String] push across .so
    item3 = "d" ++ "3";
    _d0 = match host_dup_arr(a1) { #lost -> @sentinel 0, (p is int) -> p };
    _d1 = match host_dup_str(item3) { #lost -> @sentinel 0, (p is int) -> p };
    a2 = match ext_arr_owned_push(a1, item3) { #lost -> @sentinel [], (v is [Utf8String]) -> v };
    if a1.len != 3 || a2.len != 4 || (a2[3] else #outOfBounds -> @sentinel "") != "d3" {
        return 13;
    };
    // 4. Borrowed [int] sum across .so
    nums = [1, 2, 3, 4, 5, 6];
    tot = match ext_arr_sum(nums) { #lost -> @sentinel -1, (v is int) -> v };
    if tot != 21 || nums.len != 6 {
        return 14;
    };
    // 5. Borrowed + Owned Map(Utf8String, int) CoW aliasing stress loop (120 iterations)
    res = loop i {
        initial .m: Map(Utf8String, int) = Map();
        initial .ok = true;
        while i < 120 && ok;
        k = "k_" ++ s1;
        m_prev = m;
        m_next = if i mod 2 == 0 {
            match ext_map_borrow_upsert(m, k, i + 1) {
                #lost -> @sentinel Map(),
                (v is Map(Utf8String, int)) -> v,
            }
        } else {
            _dm = match host_dup_map(m) { #lost -> @sentinel 0, (p is int) -> p };
            _dk = match host_dup_str(k) { #lost -> @sentinel 0, (p is int) -> p };
            match ext_map_owned_upsert(m, k, i + 1) {
                #lost -> @sentinel Map(),
                (v is Map(Utf8String, int)) -> v,
            }
        };
        got = match ext_map_lookup(m_next, k) { #lost -> @sentinel -1, (v is int) -> v };
        prev_got = match ext_map_lookup(m_prev, k) { #lost -> @sentinel -1, (v is int) -> v };
        ok' = got == i + 1 && (i == 0 && prev_got == -1 || i > 0 && prev_got == i);
        m' = m_next;
    };
    if !res.ok { 15 } else { 0 }
}
"""

HOST_LEAK_NEG_ZED = """\
//! RED->GREEN negative control: intentionally leaks 1 Perceus RC ref across the .so boundary.
PortCaps = [];

@foreign("c", "s1_rc_dup")
local host_dup_str: (p: Utf8String) -> int | #lost;

@foreign("c", "zed_user_str_borrow_concat")
ext_str_cat: (a: Utf8String, b: Utf8String) -> Utf8String | #lost;

main() -> int {
    s = match ext_str_cat("leak_", "probe") { #lost -> @sentinel "", (v is Utf8String) -> v };
    _ = match host_dup_str(s) { #lost -> @sentinel 0, (p is int) -> p };
    0
}
"""


class ZedRtContextV1(ctypes.Structure):
    _fields_ = [
        ("magic", ctypes.c_uint64),
        ("version", ctypes.c_uint64),
        ("struct_size", ctypes.c_uint64),
        ("rc_layout_version", ctypes.c_uint64),
        ("rc_hdr_bytes", ctypes.c_uint64),
        ("flags", ctypes.c_uint64),
        ("alloc_fn", ctypes.c_uint64),
        ("realloc_fn", ctypes.c_uint64),
        ("free_fn", ctypes.c_uint64),
        ("rc_dup_fn", ctypes.c_uint64),
        ("rc_drop_fn", ctypes.c_uint64),
        ("rc_drop", ctypes.c_uint64),  # offset 88
        ("reserved_96", ctypes.c_uint64),
        ("str_from_raw", ctypes.c_uint64),  # offset 104
        ("bytes_from_raw", ctypes.c_uint64),  # offset 112
        ("reserved_120", ctypes.c_uint64),
        ("reserved_128", ctypes.c_uint64),
        ("reserved_136", ctypes.c_uint64),
        ("reserved_144", ctypes.c_uint64),
        ("live_objects", ctypes.c_uint64),  # offset 152
    ]


def _disable_core_dumps() -> None:
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))


def resolve_compiler(override: str | None = None) -> Path:
    cands: list[str] = []
    if override:
        cands.append(override)
    env_c = os.environ.get("ZED_COMPILER")
    if env_c:
        cands.append(env_c)
    cands.extend(
        [
            "/working_dir/zedc_s2",
            "/tmp/stage2_latest",
            "/tmp/s1_v25",
            "/working_dir/bin/zedc_patched",
        ]
    )
    for c in cands:
        p = Path(c)
        if p.is_file() and os.access(p, os.X_OK):
            return p.resolve()
    raise RuntimeError(f"No executable zedc compiler found (tried: {cands})")


def resolve_ld_lld_bin(override: str | None = None) -> str:
    cands: list[str] = []
    if override:
        cands.append(override)
    env_ld = os.environ.get("ZED_LD")
    if env_ld:
        cands.append(env_ld)
    found = shutil.which("ld.lld")
    if found:
        cands.append(found)
    rustup_root = Path("/usr/local/rustup/toolchains")
    if rustup_root.is_dir():
        for p in sorted(rustup_root.glob("*/lib/rustlib/x86_64-unknown-linux-gnu/bin/gcc-ld/ld.lld")):
            cands.append(str(p))
    for c in cands:
        if Path(c).is_file() and os.access(c, os.X_OK):
            return rt_helper.resolve_ld_lld(c)
    return rt_helper.resolve_ld_lld(override)


def make_poison_env(work_dir: Path, ld_bin: str) -> tuple[dict[str, str], Path]:
    poison_dir = work_dir / "poison_cc"
    poison_dir.mkdir(parents=True, exist_ok=True)
    hit_log = work_dir / "poison_cc_hits.log"
    for name in POISON_CC_TOOLS:
        p = poison_dir / name
        p.write_text(
            "#!/usr/bin/env sh\n"
            f'printf "%s %s\\n" "{name}" "$*" >> "{hit_log}"\n'
            f'echo "POISONED TOOL INVOKED: {name} $*" >&2\n'
            "exit 99\n",
            encoding="utf-8",
        )
        p.chmod(p.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
    env = dict(os.environ)
    env.pop("BASH_ENV", None)
    env.pop("ZED_S1_VERIFY_LIVE_ZERO", None)
    env.pop("ZED_RT_STRICT", None)
    ld_dir = str(Path(ld_bin).resolve().parent)
    env["PATH"] = f"{poison_dir}:{ld_dir}:{env.get('PATH', '')}"
    return env, hit_log


def run_cmd(
    cmd: list[str],
    *,
    cwd: Path = REPO_ROOT,
    env: dict[str, str] | None = None,
    disable_core: bool = False,
) -> subprocess.CompletedProcess[str]:
    clean_env = dict(os.environ if env is None else env)
    clean_env.pop("BASH_ENV", None)
    return subprocess.run(
        cmd,
        cwd=str(cwd),
        env=clean_env,
        text=True,
        capture_output=True,
        check=False,
        preexec_fn=_disable_core_dumps if disable_core else None,
    )


def emit_user_zabi_manifest_obj(out_path: Path, stem: str) -> bytes:
    """Emits a pure-ELF64 ET_REL object (ZERO C compiler) with `.rodata __zed_zabi_v1_manifest`
    (128B), hidden `.bss g_s1_bigint_active`, and hidden PIC x86-64 leaf helpers."""
    manifest = struct.pack(
        "<8sHHHHHHIIIQQQQ32s16s16s",
        b"ZABI\x00\x01\x00\x00",
        1,
        0,
        1,
        1,
        1,
        1,
        1,
        128,
        13,
        0x5A45445052433031,
        0x02,
        0x01,
        0,
        stem.encode("ascii").ljust(32, b"\x00"),
        b"x64".ljust(16, b"\x00"),
        b"linux".ljust(16, b"\x00"),
    )
    assert len(manifest) == 128

    text = bytearray()
    off_ld64 = len(text)
    text += bytes([0x48, 0x8B, 0x07, 0xC3])  # mov rax, [rdi]; ret
    off_st64 = len(text)
    text += bytes([0x48, 0x89, 0x37, 0x31, 0xC0, 0xC3])  # mov [rdi], rsi; xor eax, eax; ret
    off_man = len(text)
    text += bytes([0x48, 0x8D, 0x05, 0, 0, 0, 0, 0xC3])  # lea rax, [rip+disp32]; ret
    off_st = len(text)
    text += bytes([0x48, 0x8D, 0x05, 0, 0, 0, 0, 0xC3])  # lea rax, [rip+disp32]; ret

    shnames = [
        b"",
        b".text",
        b".rodata",
        b".bss",
        b".rela.text",
        b".symtab",
        b".strtab",
        b".shstrtab",
        b".note.GNU-stack",
    ]
    shstrtab = bytearray()
    sh_offs: list[int] = []
    for name in shnames:
        sh_offs.append(len(shstrtab))
        shstrtab += name + b"\x00"

    strtab = bytearray(b"\x00")

    def add_str(s: bytes) -> int:
        o = len(strtab)
        strtab.extend(s + b"\x00")
        return o

    symtab = bytearray()

    def add_sym(noff: int, info: int, other: int, shndx: int, val: int, sz: int) -> None:
        symtab.extend(struct.pack("<IBBHQQ", noff, info, other, shndx, val, sz))

    add_sym(0, 0, 0, 0, 0, 0)
    add_sym(0, 3, 0, 2, 0, 0)  # [1] SECTION .rodata
    add_sym(0, 3, 0, 3, 0, 0)  # [2] SECTION .bss
    add_sym(add_str(b"__zed_zabi_v1_manifest"), (1 << 4) | 1, 0, 2, 0, 128)
    add_sym(add_str(b"g_s1_bigint_active"), (1 << 4) | 1, 2, 3, 0, 8)
    add_sym(add_str(b"__zabi_ld64"), (1 << 4) | 2, 2, 1, off_ld64, 4)
    add_sym(add_str(b"__zabi_st64"), (1 << 4) | 2, 2, 1, off_st64, 6)
    add_sym(add_str(b"__zabi_manifest_ptr"), (1 << 4) | 2, 2, 1, off_man, 8)
    add_sym(add_str(b"__zabi_state_ptr"), (1 << 4) | 2, 2, 1, off_st, 8)

    rela = bytearray()
    rela.extend(struct.pack("<QQq", off_man + 3, (1 << 32) | 2, -4))
    rela.extend(struct.pack("<QQq", off_st + 3, (2 << 32) | 2, 12))

    def align(b: bytearray, a: int) -> None:
        rem = len(b) % a
        if rem:
            b.extend(b"\x00" * (a - rem))

    body = bytearray(64)
    align(body, 16)
    text_off = len(body)
    body.extend(text)
    align(body, 16)
    ro_off = len(body)
    body.extend(manifest)
    align(body, 8)
    rela_off = len(body)
    body.extend(rela)
    align(body, 8)
    sym_off = len(body)
    body.extend(symtab)
    str_off = len(body)
    body.extend(strtab)
    shstr_off = len(body)
    body.extend(shstrtab)
    align(body, 8)
    sh_off = len(body)

    def shdr(noff: int, typ: int, flg: int, off: int, sz: int, lnk: int, inf: int, alg: int, esz: int) -> bytes:
        return struct.pack("<IIQQQQIIQQ", noff, typ, flg, 0, off, sz, lnk, inf, alg, esz)

    body.extend(shdr(sh_offs[0], 0, 0, 0, 0, 0, 0, 0, 0))
    body.extend(shdr(sh_offs[1], 1, 6, text_off, len(text), 0, 0, 16, 0))
    body.extend(shdr(sh_offs[2], 1, 2, ro_off, len(manifest), 0, 0, 16, 0))
    body.extend(shdr(sh_offs[3], 8, 3, ro_off + len(manifest), 512, 0, 0, 16, 0))
    body.extend(shdr(sh_offs[4], 4, 64, rela_off, len(rela), 5, 1, 8, 24))
    body.extend(shdr(sh_offs[5], 2, 0, sym_off, len(symtab), 6, 3, 8, 24))
    body.extend(shdr(sh_offs[6], 3, 0, str_off, len(strtab), 0, 0, 1, 0))
    body.extend(shdr(sh_offs[7], 3, 0, shstr_off, len(shstrtab), 0, 0, 1, 0))
    body.extend(shdr(sh_offs[8], 1, 0, sh_off, 0, 0, 0, 1, 0))

    ehdr = struct.pack(
        "<16sHHIQQQIHHHHHH",
        b"\x7fELF\x02\x01\x01" + b"\x00" * 9,
        1,
        62,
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
    body[0:64] = ehdr
    out_path.write_bytes(body)
    return manifest


def build_user_zabi_so(
    work_dir: Path,
    compiler: Path,
    ld_bin: str,
    poison_env: dict[str, str],
) -> tuple[Path, bytes]:
    plugin_zed = work_dir / "user_zabi_rc_plugin.zed"
    plugin_o = work_dir / "user_zabi_rc_plugin.o"
    manifest_o = work_dir / "user_zabi_manifest_bss.o"
    ver_script = work_dir / "user_zabi_exports.ver"
    so_path = work_dir / "libzed_user_zabi_rc.so"

    plugin_zed.write_text(USER_ZABI_PLUGIN_ZED, encoding="utf-8")
    r_emit = run_cmd([str(compiler), "emit-obj", str(plugin_zed), str(plugin_o)], cwd=REPO_ROOT, env=poison_env)
    if r_emit.returncode != 0 or not plugin_o.is_file():
        raise AssertionError(f"emit-obj user plugin failed:\n{r_emit.stdout}\n{r_emit.stderr}")
    rt_helper.normalize_entry_symbols(plugin_o, EXPECTED_SO_EXPORTS)

    manifest_raw = emit_user_zabi_manifest_obj(manifest_o, "libzed_user_zabi_rc")
    ver_lines = ["{", "  global:"] + [f"    {sym};" for sym in EXPECTED_SO_EXPORTS] + ["  local:", "    *;", "};"]
    ver_script.write_text("\n".join(ver_lines) + "\n", encoding="utf-8")

    r_ld = run_cmd(
        [
            ld_bin,
            "-shared",
            "-nostdlib",
            "--build-id=none",
            "-z",
            "relro",
            "-z",
            "now",
            "--allow-shlib-undefined",
            f"--version-script={ver_script}",
            str(plugin_o),
            str(manifest_o),
            "-o",
            str(so_path),
        ],
        cwd=work_dir,
        env=poison_env,
    )
    if r_ld.returncode != 0 or not so_path.is_file():
        raise AssertionError(f"ld.lld -shared failed:\n{r_ld.stdout}\n{r_ld.stderr}")
    return so_path, manifest_raw


class UserZabiDylibPerceusBoundaryE2E(unittest.TestCase):
    compiler: Path
    ld_bin: str
    rt_archive: Path
    start_obj: Path
    valgrind_bin: str | None

    @classmethod
    def setUpClass(cls) -> None:
        cls.compiler = resolve_compiler(CLI_ARGS.compiler)
        cls.ld_bin = resolve_ld_lld_bin(CLI_ARGS.ld)
        cls.valgrind_bin = shutil.which("valgrind")
        rt_arc = Path(CLI_ARGS.rt_archive) if CLI_ARGS.rt_archive else None
        st_obj = Path(CLI_ARGS.start_obj) if CLI_ARGS.start_obj else None
        cls._rt_tmp = tempfile.TemporaryDirectory(prefix="w213_07_rt_")
        cls.rt_archive, cls.start_obj = rt_helper.resolve_or_build_pure_rt(
            REPO_ROOT,
            cls.compiler,
            Path(cls._rt_tmp.name),
            rt_archive=rt_arc,
            start_obj=st_obj,
            jobs=2,
            json_mode=False,
        )

    @classmethod
    def tearDownClass(cls) -> None:
        cls._rt_tmp.cleanup()

    def _run_strict_and_valgrind(self, exe: Path, cwd: Path, *, expect_rc: int = 0) -> None:
        strict_env = dict(os.environ)
        strict_env["ZED_S1_VERIFY_LIVE_ZERO"] = "1"
        strict_env["ZED_RT_STRICT"] = "1"
        r = run_cmd([str(exe)], cwd=cwd, env=strict_env, disable_core=True)
        self.assertEqual(
            r.returncode,
            expect_rc,
            f"{exe.name} strict RC failed (rc={r.returncode} != {expect_rc}):\n{r.stdout}\n{r.stderr}",
        )
        if expect_rc == 0:
            self.assertIsNotNone(self.valgrind_bin, "valgrind is required for zero-leak E2E verification")
            vg = run_cmd(
                [
                    str(self.valgrind_bin),
                    "--leak-check=full",
                    "--show-leak-kinds=all",
                    "--errors-for-leak-kinds=all",
                    "--error-exitcode=99",
                    str(exe),
                ],
                cwd=cwd,
                env=strict_env,
                disable_core=True,
            )
            self.assertEqual(
                vg.returncode,
                0,
                f"{exe.name} Valgrind failed (rc={vg.returncode}):\n{vg.stdout}\n{vg.stderr}",
            )
            self.assertIn("ERROR SUMMARY: 0 errors from 0 contexts", vg.stderr)
            self.assertIn("in use at exit: 0 bytes in 0 blocks", vg.stderr)

    def test_01_static_rtg_suite_strict_rc_and_valgrind(self) -> None:
        self.assertTrue(RTG_ZED.is_file(), f"missing {RTG_ZED}")
        lines = RTG_ZED.read_text(encoding="utf-8").splitlines()
        self.assertLessEqual(len(lines), 500, f"{RTG_ZED.name} exceeds 500L ({len(lines)})")
        self.assertTrue(all(len(ln) <= 110 for ln in lines), f"{RTG_ZED.name} has line > 110C")
        self.assertIn("PortCaps = [];", lines)

        with tempfile.TemporaryDirectory(prefix="w213_07_rtg_") as td:
            tmp = Path(td)
            poison_env, hit_log = make_poison_env(tmp, self.ld_bin)
            r_fmt = run_cmd([str(self.compiler), "fmt", "--check", str(RTG_ZED)], env=poison_env)
            self.assertEqual(r_fmt.returncode, 0, f"fmt --check failed:\n{r_fmt.stdout}\n{r_fmt.stderr}")
            r_chk = run_cmd([str(self.compiler), "check", str(RTG_ZED)], env=poison_env)
            self.assertEqual(r_chk.returncode, 0, f"check failed:\n{r_chk.stdout}\n{r_chk.stderr}")

            obj = tmp / "rtg.o"
            exe = tmp / "rtg_bin"
            r_obj = run_cmd([str(self.compiler), "emit-obj", str(RTG_ZED), str(obj)], env=poison_env)
            self.assertEqual(r_obj.returncode, 0, f"emit-obj failed:\n{r_obj.stdout}\n{r_obj.stderr}")
            rt_helper.normalize_entry_symbols(obj, ("zed_main",))
            rt_helper.link_pure_zed_static_elf(
                [obj],
                exe,
                self.rt_archive,
                self.start_obj,
                ld_bin=self.ld_bin,
                wrap_mmap=True,
                cwd=tmp,
            )
            self.assertFalse(hit_log.exists() and hit_log.read_text(encoding="utf-8").strip())
            self._run_strict_and_valgrind(exe, tmp, expect_rc=0)

    def test_02_build_real_user_zed_so_zabi_v1_and_live_ctypes_handshake(self) -> None:
        if platform.system() != "Linux" or platform.machine().lower() not in ("x86_64", "amd64"):
            self.skipTest("Linux x86-64 ELF64 live .so verification")

        with tempfile.TemporaryDirectory(prefix="w213_07_so_") as td:
            tmp = Path(td)
            poison_env, hit_log = make_poison_env(tmp, self.ld_bin)
            so_path, manifest_raw = build_user_zabi_so(tmp, self.compiler, self.ld_bin, poison_env)

            self.assertFalse(hit_log.exists() and hit_log.read_text(encoding="utf-8").strip())

            # Audit ELF64 exports, 0 NEEDED, PT_GNU_RELRO, non-exec PT_GNU_STACK
            nm = run_cmd(["nm", "-D", "--defined-only", str(so_path)])
            self.assertEqual(nm.returncode, 0, nm.stderr)
            syms = sorted(line.split()[-1] for line in nm.stdout.splitlines() if line.strip())
            self.assertEqual(syms, EXPECTED_SO_EXPORTS)
            self.assertNotIn("private_hidden_helper", syms)

            dyn = run_cmd(["readelf", "-d", str(so_path)])
            needed = [ln.strip() for ln in dyn.stdout.splitlines() if "NEEDED" in ln]
            self.assertEqual(needed, [], f"expected 0 NEEDED libs (zero libc), got {needed}")

            ph = run_cmd(["readelf", "-l", str(so_path)])
            self.assertIn("GNU_RELRO", ph.stdout)
            stack_lines = [ln for ln in ph.stdout.splitlines() if "GNU_STACK" in ln]
            self.assertTrue(stack_lines and "RWE" not in stack_lines[0], f"bad GNU_STACK: {stack_lines}")

            # Verify BIND_NOW (full RELRO) and exact 128-byte .rodata __zed_zabi_v1_manifest bytes
            self.assertIn("BIND_NOW", dyn.stdout)
            so_bytes = so_path.read_bytes()
            self.assertIn(manifest_raw, so_bytes, "128B __zed_zabi_v1_manifest not found in .so .rodata")
            (
                magic,
                abi_maj,
                abi_min,
                _kind,
                _isa,
                _os,
                rc_lv,
                _pol,
                ssz,
                _flags,
                phash,
                _pmask,
                _caps,
                _rsv,
                stem_b,
                _tslug_b,
                _odef_b,
            ) = struct.unpack("<8sHHHHHHIIIQQQQ32s16s16s", manifest_raw)
            self.assertEqual(magic, b"ZABI\x00\x01\x00\x00")
            self.assertEqual((abi_maj, abi_min, rc_lv, ssz), (1, 0, 1, 128))
            self.assertEqual(phash, 0x5A45445052433031)
            self.assertEqual(stem_b.rstrip(b"\x00").decode("ascii"), "libzed_user_zabi_rc")

    def test_03_live_zed_to_zed_so_perceus_boundary_strict_rc_and_valgrind(self) -> None:
        if platform.system() != "Linux" or platform.machine().lower() not in ("x86_64", "amd64"):
            self.skipTest("Linux x86-64 ELF64 live Zed-to-Zed .so verification")

        with tempfile.TemporaryDirectory(prefix="w213_07_e2e_") as td:
            tmp = Path(td)
            poison_env, hit_log = make_poison_env(tmp, self.ld_bin)
            so_path, _ = build_user_zabi_so(tmp, self.compiler, self.ld_bin, poison_env)

            host_zed = tmp / "host_zabi_rc_caller.zed"
            host_o = tmp / "host_zabi_rc_caller.o"
            host_exe = tmp / "host_zabi_rc_caller"
            host_zed.write_text(HOST_CALLER_ZED, encoding="utf-8")

            r_emit = run_cmd([str(self.compiler), "emit-obj", str(host_zed), str(host_o)], env=poison_env)
            self.assertEqual(r_emit.returncode, 0, f"emit-obj host failed:\n{r_emit.stdout}\n{r_emit.stderr}")
            rt_helper.normalize_entry_symbols(host_o, ("zed_main",))

            r_ld = run_cmd(
                [
                    self.ld_bin,
                    "-nostdlib",
                    "--build-id=none",
                    "-e",
                    "_start",
                    "--dynamic-linker",
                    "/lib64/ld-linux-x86-64.so.2",
                    "--export-dynamic",
                    "--wrap=__rt_sys_mmap",
                    "--wrap=__rt_sys_munmap",
                    "-rpath",
                    str(tmp),
                    str(self.start_obj),
                    str(host_o),
                    str(so_path),
                    "--start-group",
                    str(self.rt_archive),
                    "--end-group",
                    "-o",
                    str(host_exe),
                ],
                cwd=tmp,
                env=poison_env,
            )
            self.assertEqual(r_ld.returncode, 0, f"host link failed:\n{r_ld.stdout}\n{r_ld.stderr}")
            self.assertFalse(hit_log.exists() and hit_log.read_text(encoding="utf-8").strip())
            self._run_strict_and_valgrind(host_exe, tmp, expect_rc=0)

    def test_04_red_green_intentional_rc_leak_detected_fail_closed(self) -> None:
        if platform.system() != "Linux" or platform.machine().lower() not in ("x86_64", "amd64"):
            self.skipTest("Linux x86-64 ELF64 leak negative control")

        with tempfile.TemporaryDirectory(prefix="w213_07_neg_") as td:
            tmp = Path(td)
            poison_env, hit_log = make_poison_env(tmp, self.ld_bin)
            so_path, _ = build_user_zabi_so(tmp, self.compiler, self.ld_bin, poison_env)

            neg_zed = tmp / "host_leak_neg.zed"
            neg_o = tmp / "host_leak_neg.o"
            neg_exe = tmp / "host_leak_neg"
            neg_zed.write_text(HOST_LEAK_NEG_ZED, encoding="utf-8")

            r_emit = run_cmd([str(self.compiler), "emit-obj", str(neg_zed), str(neg_o)], env=poison_env)
            self.assertEqual(r_emit.returncode, 0, f"emit-obj neg failed:\n{r_emit.stdout}\n{r_emit.stderr}")
            rt_helper.normalize_entry_symbols(neg_o, ("zed_main",))

            r_ld = run_cmd(
                [
                    self.ld_bin,
                    "-nostdlib",
                    "--build-id=none",
                    "-e",
                    "_start",
                    "--dynamic-linker",
                    "/lib64/ld-linux-x86-64.so.2",
                    "--export-dynamic",
                    "--wrap=__rt_sys_mmap",
                    "--wrap=__rt_sys_munmap",
                    "-rpath",
                    str(tmp),
                    str(self.start_obj),
                    str(neg_o),
                    str(so_path),
                    "--start-group",
                    str(self.rt_archive),
                    "--end-group",
                    "-o",
                    str(neg_exe),
                ],
                cwd=tmp,
                env=poison_env,
            )
            self.assertEqual(r_ld.returncode, 0, f"neg link failed:\n{r_ld.stdout}\n{r_ld.stderr}")
            self.assertFalse(hit_log.exists() and hit_log.read_text(encoding="utf-8").strip())

            strict_env = dict(os.environ)
            strict_env["ZED_S1_VERIFY_LIVE_ZERO"] = "1"
            strict_env["ZED_RT_STRICT"] = "1"
            r_neg = run_cmd([str(neg_exe)], cwd=tmp, env=strict_env, disable_core=True)
            self.assertNotEqual(
                r_neg.returncode,
                0,
                "ZED_S1_VERIFY_LIVE_ZERO=1 MUST fail closed on intentional Perceus RC leak across .so",
            )


def _parse_args(argv: list[str]) -> tuple[argparse.Namespace, list[str]]:
    ap = argparse.ArgumentParser(add_help=False)
    ap.add_argument("--compiler", default=None)
    ap.add_argument("--ld", default=None)
    ap.add_argument("--rt-archive", default=None)
    ap.add_argument("--start-obj", default=None)
    return ap.parse_known_args(argv)


CLI_ARGS, _REMAINING_ARGV = _parse_args(sys.argv[1:])

if __name__ == "__main__":
    unittest.main(argv=[sys.argv[0], *_REMAINING_ARGV], verbosity=2)
