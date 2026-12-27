#!/usr/bin/env python3
"""Stage Z16 Production Zero-C-Shim Standalone Zed Builder & Live Cutover Proof (`agy55i`).

Builds standalone static Linux x86-64 ELF64 executables directly from `.zed` source files with:
- ZERO `cc` / ZERO `as` in the standalone build & link pipeline,
- ZERO `rt_shim.c`, ZERO `rt_shim_ecs_v091.h`, ZERO `mcp_tty_bridge.c`, ZERO `main_shim.c`, ZERO `libc`,
- Reusable pure-Zed runtime archive `/tmp/z16_libzed_rt_pure.a` covering Z6 (`rt_exports/`),
  Z7 (`rt_exports_full/`), Z9 (`rt_exports_num/`), Z11 (`rt_exports_bridge/`), and Z16
  (`zero_shim_cli/zero_shim_tty_elf_emit.zed` -> `rt_tty_linux_x64.o`),
- Pure-Zed CRT-free `_start` object emitted from `zed/prelude/rt_exports/rt_export_elf_glue.zed`,
- Static linking exclusively via `ld -static -nostdlib -z muldefs -e _start`.

In `--self-test` mode:
1. Audits style (`<=500L`/`<=480L`, `<=110C`, `<=80L`/fn, `PortCaps = []`), `fmt --check`,
   `/tmp/stage2_latest check`, and `/tmp/stage2_v21_s0 check` on all `zero_shim_cli/*.zed` modules.
2. Creates an isolated temporary repo copy (`/tmp/z16_isolated_repo`) where `mcp_tty_bridge.c` and
   `main_shim.c` are PHYSICALLY DELETED (and zero `rt_shim.c` / `rt_shim_ecs_v091.h` exist).
3. Builds `/tmp/z16_libzed_rt_pure.a` and `/tmp/z16_start.o` strictly inside the C-shim-deleted copy.
4. Compiles, links (`ld -static -nostdlib`), audits (`readelf -d` 0 `NEEDED`, `readelf -l` 0 `PT_INTERP`,
   `ldd` static, `nm -u` empty, 0 C-shim/`libc` symbols), and executes LIVE under `env -i`:
   - Full `zed_tty_*` + `s1_tty_*` + Z6/Z9/Z11 + `_start` proof binary (`rc=0`, exact stdout/stderr/stdin),
   - Real Linux PTY (`40x120`, `TIOCSWINSZ`/`TCGETS`/`TCSETS`/bracketed-paste `\x1b[?2004h`/`\x1b[?2004l`)
     proof binary (`rc=0`),
   - Negative exit-code proof binary (`rc=73`) + CLI fail-closed rejection of legacy C shims / `-lc`.
5. Compiles and runs `zed/selfhost/stage1_driver/zero_shim_cli/zero_shim_cli_rtg_tests.zed` natively under
   `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1` (`rc=0`, `0` leaks).
6. Unconditionally removes ALL `/tmp/z16_*` temporary files and directories.
"""

from __future__ import annotations

import argparse
import fcntl
import hashlib
import json
import os
import platform
import pty
import re
import resource
import secrets
import select
import shutil
import stat
import struct
import subprocess
import sys
import tempfile
import termios
from pathlib import Path
from typing import Any

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(65536)

CACHE_MANIFEST_SCHEMA = "zed-zero-shim-cache-v1"

RUNTIME_SOURCE_DIRS: tuple[str, ...] = (
    "zed/prelude/rt_exports",
    "zed/prelude/rt_exports_full",
    "zed/prelude/rt_exports_num",
    "zed/prelude/rt_exports_bridge",
    "zed/prelude/rt_kernel",
    "zed/prelude/rt_kernel_ext",
    "zed/selfhost/stage1_driver/zero_shim_cli",
)

ALLOWED_EXTRA_LD_FLAGS: frozenset[str] = frozenset(
    {
        "-s",
        "--strip-all",
        "-S",
        "--strip-debug",
        "--gc-sections",
        "--no-gc-sections",
        "--build-id=none",
        "--as-needed",
        "--no-as-needed",
    }
)


def default_private_cache_dir() -> Path:
    xdg = os.environ.get("XDG_CACHE_HOME", "").strip()
    if xdg:
        return Path(xdg) / "zed-zero-shim"
    try:
        home = Path.home()
        if home.is_dir() and os.access(home, os.W_OK):
            return home / ".cache" / "zed-zero-shim"
    except RuntimeError:
        pass
    return Path(tempfile.gettempdir()) / f"zed-zero-shim-{os.getuid()}"


def ensure_private_dir(path: Path) -> Path:
    if path.is_symlink():
        raise RuntimeError(f"unsafePrivateCacheDir: refusing symlink cache directory `{path}`")
    path.mkdir(parents=True, exist_ok=True, mode=0o700)
    os.chmod(path, 0o700)
    st = path.lstat()
    if not stat.S_ISDIR(st.st_mode):
        raise RuntimeError(f"unsafePrivateCacheDir: `{path}` is not a directory")
    if st.st_uid != os.getuid():
        raise RuntimeError(
            f"unsafePrivateCacheDir: `{path}` owned by uid {st.st_uid}, expected {os.getuid()}"
        )
    if (st.st_mode & 0o077) != 0:
        raise RuntimeError(f"unsafePrivateCacheDir: `{path}` has non-private mode {oct(st.st_mode)}")
    return path


DEFAULT_CACHE_DIR = default_private_cache_dir()
DEFAULT_ARCHIVE_PATH = DEFAULT_CACHE_DIR / "z16_libzed_rt_pure.a"
DEFAULT_START_OBJ_PATH = DEFAULT_CACHE_DIR / "z16_start.o"

# Canonical pure-Zed `.zed` runtime modules compiled via `emit-obj` into `libzed_rt_pure.a` (Z6/Z7/Z9/Z11).
PURE_ARCHIVE_ZED_MODULES: tuple[tuple[str, str], ...] = (
    ("Z6", "zed/prelude/rt_exports/rt_export_core_abi.zed"),
    ("Z7", "zed/prelude/rt_exports_full/rt_exp_rc_box_vec.zed"),
    ("Z7", "zed/prelude/rt_exports_full/rt_exp_map_set_dense.zed"),
    ("Z9", "zed/prelude/rt_exports_num/rt_exp_bigint_rat_hurwitz.zed"),
    ("Z9", "zed/prelude/rt_exports_num/rt_exp_os_tty_replace.zed"),
    ("Z11", "zed/prelude/rt_exports_bridge/rt_bridge_abi_shim.zed"),
    ("Z16", "zed/selfhost/stage1_driver/zero_shim_cli/zero_shim_rt_core_abi.zed"),
)

RT_ELF_GLUE_REL = "zed/prelude/rt_exports/rt_export_elf_glue.zed"
RT_TTY_EMIT_REL = "zed/selfhost/stage1_driver/zero_shim_cli/zero_shim_tty_elf_emit.zed"

REQUIRED_ARCHIVE_EXPORTS: tuple[str, ...] = (
    # Stage Z6
    "s1_init_argv",
    "s1_int_div",
    "s1_int_mod",
    "s1_int_pow",
    "s1_rc_live_count",
    "s1_dense_get_u",
    "s1_dense_set_u",
    # Stage Z7
    "rt_exp_mem_init",
    "rt_exp_rc_alloc",
    "rt_exp_arr_new",
    "rt_exp_str_concat",
    "rt_exp_map_new",
    "rt_exp_dense_new",
    # Stage Z9 (Numerics + all 10 mcp_tty_bridge.c pure exports)
    "rt_exp_bi_from_i64",
    "rt_exp_rat_gcd",
    "rt_exp_hurwitz_c_mul_re",
    "rt_exp_ad_dual_mul_dot",
    "rt_exp_linux_sys_nr",
    "rt_exp_tty_ioctl_req",
    "rt_exp_tty_raw_iflag",
    "rt_exp_tty_raw_lflag",
    "rt_exp_tty_is_tty",
    "rt_exp_tty_raw_enter",
    "rt_exp_tty_raw_leave",
    "rt_exp_tty_read_byte",
    "rt_exp_tty_rows",
    "rt_exp_tty_cols",
    "rt_exp_tty_write_stdout",
    "rt_exp_tty_write_stderr",
    "rt_exp_tty_no_color",
    "rt_exp_tty_set_bracketed_paste",
    "rt_exp_tty_atexit_restore",
    # Stage Z11
    "rt_br_slab_init",
    "rt_br_rc_alloc",
    "rt_br_vec_push",
    "rt_br_str_concat",
    "rt_br_i64_divmod_pow",
    "rt_br_dense_rw",
    # Stage Z16 Linux x86-64 live TTY ABI (`zed_tty_*` & `s1_tty_*`)
    "zed_tty_is_tty",
    "zed_tty_enter_raw",
    "zed_tty_leave_raw",
    "zed_tty_read_byte",
    "zed_tty_rows",
    "zed_tty_cols",
    "zed_tty_write_stdout",
    "zed_tty_write_stderr",
    "zed_tty_no_color",
    "zed_tty_set_bracketed_paste",
    "zed_tty_atexit_restore",
    "s1_tty_is_tty",
    "s1_tty_enter_raw",
    "s1_tty_leave_raw",
    "s1_tty_read_byte",
    "s1_tty_rows",
    "s1_tty_cols",
    "s1_tty_write_stdout",
    "s1_tty_write_stderr",
    "s1_tty_no_color",
    "s1_tty_set_bracketed_paste",
    # Stage Z16 compiled pure-Zed core ABI (E417, E419, E420)
    "s1_heap_alloc",
    "s1_rc_drop_tagged",
    "s1_box_alloc",
    "s1_box_set",
    "s1_box_take_field",
    "s1_arr_from_words_rc",
    "s1_arr_get_checked",
    "s1_arr_get_unchecked",
    "s1_arr_set_checked_rc",
    "s1_arr_push_rc",
    "s1_str_byte_at",
    "s1_str_char_len",
    "s1_str_concat",
    "s1_str_from_codepoint",
    "s1_main_args_get",
    "s1_int_from_lit_str",
)

REMOVED_BOGUS_TTY_STUBS: tuple[str, ...] = (
    "s1_heap_alloc",
    "s1_rc_drop_tagged",
    "s1_box_alloc",
    "s1_box_set",
    "s1_box_take_field",
    "s1_arr_from_words_rc",
    "s1_arr_get_checked",
    "s1_arr_set_checked_rc",
    "s1_str_byte_at",
)

SUPPORTED_NATIVE_TARGETS: tuple[str, ...] = (
    "linux-x86_64",
    "linux-aarch64",
    "linux-riscv64",
    "macos-aarch64",
    "macos-x86_64",
    "windows-x86_64",
    "windows-aarch64",
)

LIVE_LIST_REC_TEXT_PROOF_ZED = """//! Stage Z16 E417+E420 live list + record + text + MainArgs differential proof.
PortCaps = [];

struct Pair { a: int, b: int }

sum_list(xs: [int]) -> int = loop i {
    initial .acc = 0;
    while i < xs.len;
    acc' = acc + (xs[i] else #outOfBounds -> 0);
}.acc;

main(m: MainArgs) -> int {
    xs = [1, 2, 3, 4].push(5);
    s = sum_list(xs);
    p = Pair(a: s, b: 10);
    p2 = p with { b = p.b + 5 };
    txt = "hi" ++ from_codepoint(33);
    b0 = txt.byte_at(0) else #outOfBounds -> 0;
    c_ok = if txt.len == 3 && b0 == 104 then 12 else 0;
    argc_ok = if m.args.len >= 0 then 0 else 1;
    p2.a + p2.b + c_ok + argc_ok
}
"""

LIVE_INT64_OVERFLOW_PROOF_ZED = """//! Stage Z16 E421 live int64 overflow fail-closed proof (`3^41 mod 1000`).
PortCaps = [];

pow_i(base: int, exp: int) -> int = loop i {
    initial .acc = 1;
    while i < exp;
    acc' = acc * base;
}.acc;

main() -> int = pow_i(3, 41) mod 1000;
"""

LIVE_SLAB_MEM_STRESS_PROOF_ZED = """//! Stage Z16 E512 short-lived string + array/record recursive-release memory-cap proof.
PortCaps = [];

struct SlabBox { tag: int, label: Utf8String, items: [Utf8String] }

make_box(i: int) -> SlabBox {
    a = from_codepoint(65 + (i mod 26)) ++ "123";
    b = from_codepoint(97 + (i mod 26)) ++ "456";
    SlabBox(tag: i, label: a ++ b, items: [a, b])
}

main() -> int {
    s_tot = loop i {
        initial .acc = 0;
        while i < 300000;
        s = from_codepoint(65 + (i mod 26)) ++ "yz";
        acc' = acc + s.len;
    }.acc;
    r_tot = loop i {
        initial .acc = 0;
        while i < 20000;
        bx = make_box(i);
        x0 = bx.items[0] else #outOfBounds -> "";
        acc' = acc + bx.label.len + x0.len;
    }.acc;
    if s_tot == 900000 && r_tot == 240000 { 42 } else { 99 }
}
"""

REQUIRED_START_EXPORTS: tuple[str, ...] = (
    "_start",
    "__rt_syscall6",
    "__rt_sys_write",
    "__rt_sys_mmap",
    "__rt_sys_munmap",
    "__rt_sys_exit_group",
    "s1_init_argv",
    "s1_int_return_main",
    "g_s1_bigint_active",
)

FORBIDDEN_INPUT_SUBSTRS: tuple[str, ...] = (
    "rt_shim",
    "mcp_tty_bridge",
    "main_shim",
    "zed-entry.c",
    "dynamic-linker",
    "libc.so",
    "libc.a",
)

FORBIDDEN_EXACT_TOKENS: frozenset[str] = frozenset(
    {
        "-lc",
        "-lm",
        "-lpthread",
        "-ldl",
        "-l:libc.a",
        "-l:libc.so",
        "-lgcc",
        "-lgcc_s",
        "crt0.o",
        "crt1.o",
        "scrt1.o",
        "rcrt1.o",
        "gcrt1.o",
        "crti.o",
        "crtn.o",
        "crtbegin.o",
        "crtend.o",
        "cc",
        "gcc",
        "clang",
    }
)

FORBIDDEN_ELF_SYMBOL_SUBSTRS: tuple[str, ...] = (
    "rt_shim",
    "main_shim",
    "mcp_tty_bridge",
    "libc",
    "__libc_start_main",
    "crt1",
    "glibc",
    "dlopen",
)

FORBIDDEN_ELF_EXACT_SYMS: frozenset[str] = frozenset(
    {
        "__libc_start_main",
        "__cxa_finalize",
        "__errno_location",
        "malloc",
        "calloc",
        "realloc",
        "free",
        "printf",
        "fprintf",
        "puts",
        "exit",
        "_exit",
        "abort",
        "tcgetattr",
        "tcsetattr",
        "isatty",
        "ioctl",
        "getenv",
        "strcmp",
        "open",
        "openat",
        "read",
        "write",
        "close",
        "fstat",
        "mmap",
        "munmap",
        "clock_gettime",
        "dlopen",
        "dlsym",
        "dlclose",
        "pthread_create",
        "syscall",
        "main",
    }
)

# Pure-Zed audit predicate compiled inside `rt_exp_os_tty_replace.o` (`rtke_os_portable_raw.zed`).
PURE_ZED_AUDIT_PREDICATES: frozenset[str] = frozenset(
    {"rt_kernel_ext_rtke_os_portable_raw__is_libc_crt"}
)

EXPECTED_TTY_STDOUT = "ZED_Z16_LIVE_TTY_OK\n"
EXPECTED_TTY_STDERR = "E"
EXPECTED_PTY_BPASTE = b"\x1b[?2004h\x1b[?2004l"

# Live pure-Zed program exercising ALL 10 zed_tty_* + s1_tty_* + Stage Z6/Z9/Z11 exports (rc=0).
LIVE_TTY_PROOF_ZED = """PortCaps = [];

@foreign("c", "__rt_sys_mmap")
sys_mmap: (addr: i64, len: i64, prot: i64, flags: i64, fd: i64, off: i64) -> i64 | #lost;

@foreign("c", "__rt_sys_munmap")
sys_munmap: (addr: i64, len: i64) -> i64 | #lost;

@foreign("c", "__rt_store_u8")
raw_store_u8: (ptr: i64, v: i64) -> i64 | #lost;

@foreign("c", "zed_tty_is_tty")
z_is_tty: () -> i64 | #lost;

@foreign("c", "zed_tty_enter_raw")
z_enter_raw: () -> i64 | #lost;

@foreign("c", "zed_tty_leave_raw")
z_leave_raw: () -> i64 | #lost;

@foreign("c", "zed_tty_read_byte")
z_read_byte: () -> i64 | #lost;

@foreign("c", "zed_tty_rows")
z_rows: () -> i64 | #lost;

@foreign("c", "zed_tty_cols")
z_cols: () -> i64 | #lost;

@foreign("c", "zed_tty_write_stdout")
z_write_out: (buf: i64, len: i64) -> i64 | #lost;

@foreign("c", "zed_tty_write_stderr")
z_write_err: (buf: i64, len: i64) -> i64 | #lost;

@foreign("c", "zed_tty_no_color")
z_no_color: () -> i64 | #lost;

@foreign("c", "zed_tty_set_bracketed_paste")
z_bpaste: (en: i64) -> i64 | #lost;

@foreign("c", "zed_tty_atexit_restore")
z_atexit: () -> i64 | #lost;

@foreign("c", "s1_tty_is_tty")
c_is_tty: () -> i64 | #lost;

@foreign("c", "s1_tty_rows")
c_rows: () -> i64 | #lost;

@foreign("c", "s1_tty_cols")
c_cols: () -> i64 | #lost;

@foreign("c", "rt_exp_tty_ioctl_req")
z9_ioctl_req: (op: i64) -> i64 | #lost;

@foreign("c", "rt_exp_tty_raw_iflag")
z9_raw_iflag: (v: i64) -> i64 | #lost;

@foreign("c", "rt_exp_tty_raw_lflag")
z9_raw_lflag: (v: i64) -> i64 | #lost;

@foreign("c", "rt_exp_rat_gcd")
z9_gcd: (a: i64, b: i64) -> i64 | #lost;

@foreign("c", "rt_br_dense_rw")
z11_dense_rw: (w: i64, idx: i64, width: i64, val: i64) -> i64 | #lost;

local put(p: i64, off: i64, b: i64) -> i64 = raw_store_u8(p + off, b) else #lost -> -1;

local write_banner(buf: i64) -> i64 {
    _ = put(buf, 0, 90);
    _ = put(buf, 1, 69);
    _ = put(buf, 2, 68);
    _ = put(buf, 3, 95);
    _ = put(buf, 4, 90);
    _ = put(buf, 5, 49);
    _ = put(buf, 6, 54);
    _ = put(buf, 7, 95);
    _ = put(buf, 8, 76);
    _ = put(buf, 9, 73);
    _ = put(buf, 10, 86);
    _ = put(buf, 11, 69);
    _ = put(buf, 12, 95);
    _ = put(buf, 13, 84);
    _ = put(buf, 14, 84);
    _ = put(buf, 15, 89);
    _ = put(buf, 16, 95);
    _ = put(buf, 17, 79);
    _ = put(buf, 18, 75);
    _ = put(buf, 19, 10);
    _ = put(buf, 20, 69);
    w1 = z_write_out(buf, 20) else #lost -> -1;
    w2 = z_write_err(buf + 20, 1) else #lost -> -1;
    if w1 == 20 && w2 == 1 { 0 } else { 11 }
}

main() -> int {
    buf = sys_mmap(0, 4096, 3, 34, -1, 0) else #lost -> 0;
    if buf <= 0 { 10 } else {
        t_is = z_is_tty() else #lost -> -9;
        t_c = c_is_tty() else #lost -> -9;
        t_er = z_enter_raw() else #lost -> -9;
        t_lr = z_leave_raw() else #lost -> -9;
        t_r = z_rows() else #lost -> -9;
        t_cr = c_rows() else #lost -> -9;
        t_co = z_cols() else #lost -> -9;
        t_cc = c_cols() else #lost -> -9;
        t_nc = z_no_color() else #lost -> -9;
        t_bp1 = z_bpaste(1) else #lost -> -9;
        t_bp0 = z_bpaste(0) else #lost -> -9;
        t_ax = z_atexit() else #lost -> -9;
        b0 = z_read_byte() else #lost -> -9;
        b1 = z_read_byte() else #lost -> -9;
        wrc = write_banner(buf);
        _ = sys_munmap(buf, 4096) else #lost -> 0;
        z9_ok = (z9_ioctl_req(0) else #lost -> 0) == 21505
            && (z9_ioctl_req(2) else #lost -> 0) == 21523
            && (z9_raw_iflag(1285) else #lost -> -1) == 5
            && (z9_raw_lflag(15) else #lost -> -1) == 4
            && (z9_gcd(48, 18) else #lost -> 0) == 6;
        z6_11_ok = 2^10 == 1024 && (z11_dense_rw(0, 3, 5, 29) else #lost -> -1) == 29;
        tty_ok = t_is == 0
            && t_c == 0
            && t_er == -1
            && t_lr == 0
            && t_r == 24
            && t_cr == 24
            && t_co == 80
            && t_cc == 80
            && t_nc == 0
            && t_bp1 == 0
            && t_bp0 == 0
            && t_ax == 0
            && b0 == 90
            && b1 == -1
            && wrc == 0;
        if !tty_ok { 21 } else if !z9_ok { 22 } else if !z6_11_ok { 23 } else { 0 }
    }
}
"""

# Live real-PTY proof binary verifying TCGETS, TCSETS (raw enter/leave), TIOCGWINSZ (40x120), & CSI 2004.
LIVE_PTY_PROOF_ZED = """PortCaps = [];

@foreign("c", "zed_tty_is_tty")
z_is_tty: () -> i64 | #lost;

@foreign("c", "zed_tty_enter_raw")
z_enter_raw: () -> i64 | #lost;

@foreign("c", "zed_tty_leave_raw")
z_leave_raw: () -> i64 | #lost;

@foreign("c", "zed_tty_rows")
z_rows: () -> i64 | #lost;

@foreign("c", "zed_tty_cols")
z_cols: () -> i64 | #lost;

@foreign("c", "zed_tty_set_bracketed_paste")
z_bpaste: (en: i64) -> i64 | #lost;

@foreign("c", "zed_tty_atexit_restore")
z_atexit: () -> i64 | #lost;

main() -> int {
    is_t = z_is_tty() else #lost -> -1;
    rows = z_rows() else #lost -> -1;
    cols = z_cols() else #lost -> -1;
    er1 = z_enter_raw() else #lost -> -1;
    er2 = z_enter_raw() else #lost -> -1;
    bp1 = z_bpaste(1) else #lost -> -1;
    bp2 = z_bpaste(1) else #lost -> -1;
    ax = z_atexit() else #lost -> -1;
    lr2 = z_leave_raw() else #lost -> -1;
    if is_t != 1 { 31 } else if rows != 40 || cols != 120 { 32 } else if er1 != 0 || er2 != 0 {
        33
    } else if bp1 != 0 || bp2 != 0 || ax != 0 || lr2 != 0 { 34 } else { 0 }
}
"""

# Negative exit-code live proof verifying CRT-free _start -> zed_main -> SYS_exit_group(73).
LIVE_NEG73_PROOF_ZED = """PortCaps = [];

@foreign("c", "zed_tty_is_tty")
z_is_tty: () -> i64 | #lost;

@foreign("c", "zed_tty_rows")
z_rows: () -> i64 | #lost;

@foreign("c", "zed_tty_cols")
z_cols: () -> i64 | #lost;

main() -> int {
    is_t = z_is_tty() else #lost -> -1;
    rows = z_rows() else #lost -> -1;
    cols = z_cols() else #lost -> -1;
    if is_t == 0 && rows == 24 && cols == 80 && 3^4 == 81 { 73 } else { 1 }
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
    printf("Z16_RTG_RESULT rc=%lld live=%lld\n", (long long)rc, (long long)live);
    if (rc != 0) {
        return (rc >= 1 && rc <= 120) ? (int)rc : 120;
    }
    if (live != 0) {
        fprintf(stderr, "LEAK_DETECTED: live_objects=%lld\n", (long long)live);
        return 86;
    }
    return 0;
}
"""


def run_cmd(
    cmd: list[str],
    *,
    cwd: Path | None = None,
    env: dict[str, str] | None = None,
    stdin_bytes: bytes | None = None,
    check: bool = True,
) -> subprocess.CompletedProcess[Any]:
    if stdin_bytes is not None:
        proc = subprocess.run(
            cmd,
            cwd=str(cwd) if cwd else None,
            env=env,
            input=stdin_bytes,
            capture_output=True,
            check=False,
        )
    else:
        proc = subprocess.run(
            cmd,
            cwd=str(cwd) if cwd else None,
            env=env,
            text=True,
            capture_output=True,
            check=False,
        )
    if check and proc.returncode != 0:
        out = proc.stdout.decode("utf-8", "replace") if isinstance(proc.stdout, bytes) else proc.stdout
        err = proc.stderr.decode("utf-8", "replace") if isinstance(proc.stderr, bytes) else proc.stderr
        raise RuntimeError(
            f"command failed (rc={proc.returncode}): {' '.join(cmd)}\n"
            f"stdout:\n{out}\nstderr:\n{err}"
        )
    return proc


def is_forbidden_cli_token(token: str) -> bool:
    full = token.replace("\\", "/").lower().strip()
    base = full.rsplit("/", 1)[-1]
    if not full:
        return True
    if full.startswith("@"):
        return True
    if full == "-l" or full.startswith("-l") or full == "--library" or full.startswith("--library="):
        return True
    if any(sub in base for sub in FORBIDDEN_INPUT_SUBSTRS):
        return True
    if "libc_" in base or base == "libm.a" or base.startswith("libm.so"):
        return True
    if full.startswith("-") and (
        "dynamic-linker" in full
        or "libc" in full
        or any(sub in full for sub in FORBIDDEN_INPUT_SUBSTRS)
    ):
        return True
    if base.endswith(".c") or base.endswith(".h"):
        return True
    if full in FORBIDDEN_EXACT_TOKENS or base in FORBIDDEN_EXACT_TOKENS:
        return True
    return False


def reject_forbidden_tokens(tokens: list[str]) -> None:
    for tok in tokens:
        if is_forbidden_cli_token(tok):
            raise RuntimeError(f"forbiddenCShimInput: rejected legacy C-shim/libc token `{tok}`")


def validate_extra_ld_flags(flags: list[str]) -> None:
    for tok in flags:
        if is_forbidden_cli_token(tok):
            raise RuntimeError(f"forbiddenCShimInput: rejected legacy C-shim/libc token `{tok}`")
        if tok not in ALLOWED_EXTRA_LD_FLAGS:
            raise RuntimeError(
                f"forbiddenLinkerFlag: rejected `{tok}` (only pure non-input linker flags "
                f"{sorted(ALLOWED_EXTRA_LD_FLAGS)} are permitted)"
            )


def hash_sidecar_path(artifact_path: Path) -> Path:
    return artifact_path.with_name(artifact_path.name + ".sha256.json")


def compute_runtime_inputs_sha256(root: Path, compiler: Path) -> str:
    h = hashlib.sha256()
    h.update(f"{CACHE_MANIFEST_SCHEMA}\n".encode("utf-8"))
    comp_bytes = compiler.resolve().read_bytes()
    h.update(f"compiler:{len(comp_bytes)}\n".encode("utf-8"))
    h.update(comp_bytes)
    for stage, rel in PURE_ARCHIVE_ZED_MODULES:
        h.update(f"mod:{stage}:{rel}\n".encode("utf-8"))
    h.update(f"glue:{RT_ELF_GLUE_REL}\ntty:{RT_TTY_EMIT_REL}\n".encode("utf-8"))
    seen: set[str] = set()
    zed_files: list[tuple[str, Path]] = []
    for rel_dir in RUNTIME_SOURCE_DIRS:
        d = root / rel_dir
        if not d.is_dir():
            continue
        for f in sorted(d.rglob("*.zed")):
            if f.is_file():
                rel = f.relative_to(root).as_posix()
                if rel not in seen:
                    seen.add(rel)
                    zed_files.append((rel, f))
    zed_files.sort(key=lambda item: item[0])
    for rel, f in zed_files:
        raw = f.read_bytes()
        h.update(f"src:{rel}:{len(raw)}\n".encode("utf-8"))
        h.update(raw)
    return h.hexdigest()


def write_artifact_manifest(artifact_path: Path, inputs_sha256: str) -> str:
    artifact_sha256 = hashlib.sha256(artifact_path.read_bytes()).hexdigest()
    sidecar = hash_sidecar_path(artifact_path)
    if sidecar.is_symlink():
        raise RuntimeError(f"unsafeSymlinkPath: refusing to write sidecar symlink `{sidecar}`")
    payload = json.dumps(
        {
            "schema": CACHE_MANIFEST_SCHEMA,
            "inputs_sha256": inputs_sha256,
            "artifact_sha256": artifact_sha256,
        },
        indent=2,
    ) + "\n"
    tmp_sidecar = sidecar.parent / f".{sidecar.name}.tmp.{os.getpid()}.{secrets.token_hex(6)}"
    try:
        tmp_sidecar.write_text(payload, encoding="utf-8")
        os.chmod(tmp_sidecar, 0o600)
        os.replace(tmp_sidecar, sidecar)
    except BaseException:
        tmp_sidecar.unlink(missing_ok=True)
        raise
    return artifact_sha256


def is_cached_artifact_fresh(artifact_path: Path, expected_inputs_sha256: str) -> bool:
    if artifact_path.is_symlink() or not artifact_path.is_file():
        return False
    sidecar = hash_sidecar_path(artifact_path)
    if sidecar.is_symlink() or not sidecar.is_file():
        return False
    try:
        meta = json.loads(sidecar.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        return False
    if not isinstance(meta, dict):
        return False
    if meta.get("schema") != CACHE_MANIFEST_SCHEMA:
        return False
    if meta.get("inputs_sha256") != expected_inputs_sha256:
        return False
    actual_sha256 = hashlib.sha256(artifact_path.read_bytes()).hexdigest()
    return meta.get("artifact_sha256") == actual_sha256


def _same_target_path(a: Path, b: Path) -> bool:
    try:
        if os.path.realpath(str(a)) == os.path.realpath(str(b)):
            return True
    except OSError:
        pass
    try:
        if a.resolve() == b.resolve():
            return True
    except OSError:
        pass
    try:
        if a.exists() and b.exists() and os.path.samefile(a, b):
            return True
    except OSError:
        pass
    return False


def validate_distinct_paths(
    user_zed: Path,
    out_exe: Path,
    archive_path: Path,
    start_obj: Path,
    compiler: Path,
) -> None:
    if out_exe.is_symlink():
        raise RuntimeError(f"invalidOutputPath: refusing to overwrite symlink `{out_exe}`")
    if out_exe.exists() and out_exe.is_dir():
        raise RuntimeError(f"invalidOutputPath: output path is a directory `{out_exe}`")
    if archive_path.is_symlink():
        raise RuntimeError(f"unsafeSymlinkPath: refusing symlink archive path `{archive_path}`")
    if start_obj.is_symlink():
        raise RuntimeError(f"unsafeSymlinkPath: refusing symlink start object path `{start_obj}`")
    protected = (
        ("user .zed source", user_zed),
        ("runtime archive", archive_path),
        ("runtime archive hash sidecar", hash_sidecar_path(archive_path)),
        ("start object", start_obj),
        ("start object hash sidecar", hash_sidecar_path(start_obj)),
        ("compiler", compiler),
    )
    for label, target in protected:
        if _same_target_path(out_exe, target):
            raise RuntimeError(
                f"outputPathCollision: output `{out_exe}` must not overwrite {label} `{target}`"
            )
    if _same_target_path(archive_path, user_zed):
        raise RuntimeError(
            f"outputPathCollision: archive `{archive_path}` must not overwrite user .zed source `{user_zed}`"
        )
    if _same_target_path(start_obj, user_zed):
        raise RuntimeError(
            f"outputPathCollision: start object `{start_obj}` must not overwrite user .zed source `{user_zed}`"
        )
    if _same_target_path(archive_path, start_obj):
        raise RuntimeError(
            f"outputPathCollision: archive `{archive_path}` and start object `{start_obj}` must be distinct"
        )


def collect_defined_symbols(obj_path: Path) -> frozenset[str]:
    syms: set[str] = set()
    for ln in run_cmd(["nm", "--defined-only", str(obj_path)]).stdout.splitlines():
        parts = ln.split()
        if len(parts) >= 3 and parts[1] != "U":
            syms.add(parts[2])
    return frozenset(syms)


def verify_linker_map_provenance(map_path: Path, allowed_inputs: set[Path]) -> list[str]:
    loaded: list[str] = []
    allowed_resolved = {p.resolve() for p in allowed_inputs}
    for ln in map_path.read_text(encoding="utf-8", errors="replace").splitlines():
        stripped = ln.strip()
        if stripped.startswith("LOAD "):
            raw_path = stripped[5:].strip()
            resolved = Path(raw_path).resolve()
            if resolved not in allowed_resolved:
                raise RuntimeError(
                    f"forbiddenLinkerInput: ld loaded unapproved input `{raw_path}` "
                    f"(allowed: {sorted(str(p) for p in allowed_resolved)})"
                )
            loaded.append(str(resolved))
    if not loaded:
        raise RuntimeError(f"forbiddenLinkerInput: linker map `{map_path}` recorded no LOAD entries")
    return loaded


def check_build_prerequisites(compiler: Path, *, require_cc: bool = False, cc_bin: str = "cc") -> None:
    if platform.system() != "Linux" or platform.machine() != "x86_64":
        raise RuntimeError(
            f"Linux x86_64 host required, got {platform.system()} {platform.machine()}"
        )
    if not compiler.is_file() or not os.access(compiler, os.X_OK):
        raise RuntimeError(f"executable stage2 compiler not found: {compiler}")
    tools = ["ar", "ld", "readelf", "nm", "ldd", "objdump"]
    if require_cc:
        tools.append(cc_bin)
    for tool in tools:
        if shutil.which(tool) is None:
            raise RuntimeError(f"required host tool missing in PATH: {tool}")


def emit_packed_elf64_via_pure_zed(
    root: Path,
    compiler: Path,
    zed_rel: str,
    fn_name: str,
    exact_len: int | None,
    runner_path: Path,
    out_obj: Path,
) -> bytes:
    """Executes a pure-Zed ELF64 emitter via `/tmp/stage2_latest run` (ZERO `cc`, ZERO `as`)."""
    src_path = root / zed_rel
    if not src_path.is_file():
        raise RuntimeError(f"missing pure-Zed ELF64 emitter source: {src_path}")
    src = src_path.read_text(encoding="utf-8")
    runner_path.parent.mkdir(parents=True, exist_ok=True)
    runner_path.write_text(src + f"\nmain() -> int = {fn_name}();\n", encoding="utf-8")
    proc = run_cmd([str(compiler), "run", str(runner_path)], cwd=root)
    line = proc.stdout.strip()
    if not line.startswith("ok: main() => "):
        raise RuntimeError(f"unexpected pure-Zed emitter output for {zed_rel}: {line!r}")
    packed_val = int(line.split("=>", 1)[1].strip())
    raw = packed_val.to_bytes((packed_val.bit_length() + 7) // 8, "little")
    if len(raw) < 65 or raw[-1] != 1:
        raise RuntimeError(f"invalid MSB sentinel in emitted ELF64 object for {zed_rel}")
    obj_bytes = raw[:-1]
    if exact_len is not None:
        if len(obj_bytes) < exact_len:
            raise RuntimeError(f"short ELF64 object for {zed_rel}: {len(obj_bytes)} < {exact_len}")
        obj_bytes = obj_bytes[:exact_len]
    out_obj.parent.mkdir(parents=True, exist_ok=True)
    out_obj.write_bytes(obj_bytes)
    hdr = run_cmd(["readelf", "-h", str(out_obj)]).stdout
    for tok in ("ELF64", "REL (Relocatable file)", "X86-64"):
        if tok not in hdr:
            raise RuntimeError(f"{out_obj}: invalid ELF64 ET_REL header:\n{hdr}")
    return obj_bytes


def emit_crt_free_start_obj(
    root: Path,
    compiler: Path,
    start_obj: Path,
    work_dir: Path,
    *,
    inputs_sha256: str | None = None,
) -> bytes:
    if start_obj.is_symlink():
        raise RuntimeError(f"unsafeSymlinkPath: refusing symlink start object `{start_obj}`")
    assert_safe_overwrite_elf_object(start_obj)
    runner = work_dir / "z16_start_glue_runner.zed"
    start_obj.parent.mkdir(parents=True, exist_ok=True)
    tmp_start = start_obj.parent / f".{start_obj.name}.tmp.{os.getpid()}.{secrets.token_hex(6)}"
    try:
        obj_bytes = emit_packed_elf64_via_pure_zed(
            root, compiler, RT_ELF_GLUE_REL, "emit_start_rt_obj_packed", None, runner, tmp_start
        )
        defs = {
            parts[2]
            for line in run_cmd(["nm", "-g", "--defined-only", str(tmp_start)]).stdout.splitlines()
            if len(parts := line.split()) >= 3
        }
        missing = [s for s in REQUIRED_START_EXPORTS if s not in defs]
        if missing:
            raise RuntimeError(f"{start_obj}: missing required CRT-free _start symbols: {missing}")
        os.chmod(tmp_start, 0o600)
        os.replace(tmp_start, start_obj)
    except BaseException:
        tmp_start.unlink(missing_ok=True)
        raise
    digest = inputs_sha256 or compute_runtime_inputs_sha256(root, compiler)
    write_artifact_manifest(start_obj, digest)
    return obj_bytes


def assert_safe_overwrite_ar_archive(archive_path: Path) -> None:
    """Refuses to delete or replace an existing path unless it is a regular `ar` archive (`!<arch>\n`)."""
    if archive_path.is_symlink():
        raise RuntimeError(f"refusing to replace symlink as ar archive: {archive_path}")
    if archive_path.exists():
        if not archive_path.is_file():
            raise RuntimeError(f"refusing to replace non-file as ar archive: {archive_path}")
        magic = archive_path.read_bytes()[:8]
        if magic != b"!<arch>\n":
            raise RuntimeError(
                f"refusing to replace non-ar file {archive_path}: "
                f"expected '!<arch>\\n' magic, got {magic!r}"
            )


def assert_safe_overwrite_elf_object(obj_path: Path) -> None:
    """Refuses to delete or replace an existing path unless it is a regular ELF object (`\x7fELF`)."""
    if obj_path.is_symlink():
        raise RuntimeError(f"refusing to replace symlink as ELF object: {obj_path}")
    if obj_path.exists():
        if not obj_path.is_file():
            raise RuntimeError(f"refusing to replace non-file as ELF object: {obj_path}")
        magic = obj_path.read_bytes()[:4]
        if magic != b"\x7fELF":
            raise RuntimeError(
                f"refusing to replace non-ELF file {obj_path}: "
                f"expected '\\x7fELF' magic, got {magic!r}"
            )


def build_pure_zed_runtime_archive(
    root: Path,
    compiler: Path,
    archive_path: Path,
    work_dir: Path,
    *,
    inputs_sha256: str | None = None,
    start_obj: Path | None = None,
) -> dict[str, Any]:
    """Builds reusable pure-Zed runtime archive from Z6/Z7/Z9/Z11/Z16 via `emit-obj` + `ar rcs`."""
    if archive_path.is_symlink():
        raise RuntimeError(f"unsafeSymlinkPath: refusing symlink archive path `{archive_path}`")
    assert_safe_overwrite_ar_archive(archive_path)
    obj_dir = work_dir / "archive_objs"
    obj_dir.mkdir(parents=True, exist_ok=True)
    member_paths: list[Path] = []

    for _stage, rel in PURE_ARCHIVE_ZED_MODULES:
        src = root / rel
        if not src.is_file():
            raise RuntimeError(f"missing pure-Zed runtime export source: {src}")
        out_o = obj_dir / (src.stem + ".o")
        run_cmd([str(compiler), "emit-obj", str(src), str(out_o)], cwd=root)
        hdr = run_cmd(["readelf", "-h", str(out_o)]).stdout
        if "ELF64" not in hdr or "REL (Relocatable file)" not in hdr or "X86-64" not in hdr:
            raise RuntimeError(f"{out_o}: invalid ELF64 relocatable object:\n{hdr}")
        member_paths.append(out_o)

    # Emit Stage Z16 Linux x86-64 TTY + ABI runtime member purely from Zed (ZERO cc, ZERO as!).
    tty_src = root / RT_TTY_EMIT_REL
    m_len = re.search(r"TTY_RT_OBJ_BYTES\s*=\s*(\d+)\s*;", tty_src.read_text(encoding="utf-8"))
    if not m_len:
        raise RuntimeError(f"could not determine TTY_RT_OBJ_BYTES from {tty_src}")
    tty_exact_len = int(m_len.group(1))
    tty_obj = obj_dir / "rt_tty_linux_x64.o"
    emit_packed_elf64_via_pure_zed(
        root,
        compiler,
        RT_TTY_EMIT_REL,
        "emit_tty_rt_obj_packed",
        tty_exact_len,
        work_dir / "z16_tty_emit_runner.zed",
        tty_obj,
    )
    member_paths.append(tty_obj)

    assert_safe_overwrite_ar_archive(archive_path)
    archive_path.parent.mkdir(parents=True, exist_ok=True)
    tmp_archive = archive_path.parent / f".{archive_path.name}.tmp.{os.getpid()}.{secrets.token_hex(6)}"
    try:
        run_cmd(["ar", "rcs", str(tmp_archive), *[str(p) for p in member_paths]], cwd=root)

        if tmp_archive.read_bytes()[:8] != b"!<arch>\n":
            raise RuntimeError(f"{archive_path}: invalid ar magic")
        members = [
            ln.strip() for ln in run_cmd(["ar", "t", str(tmp_archive)]).stdout.splitlines() if ln.strip()
        ]
        expected_members = [p.name for p in member_paths]
        if members != expected_members:
            raise RuntimeError(f"{archive_path}: ar t mismatch expected={expected_members} got={members}")
        nm_s = run_cmd(["nm", "-s", str(tmp_archive)]).stdout
        if "Archive index:" not in nm_s:
            raise RuntimeError(f"{archive_path}: missing archive symbol index")

        defined_syms = {
            parts[2]
            for ln in run_cmd(["nm", "-g", "--defined-only", str(tmp_archive)]).stdout.splitlines()
            if len(parts := ln.split()) >= 3 and parts[1] in {"T", "D", "R", "B", "W"}
        }
        missing = [s for s in REQUIRED_ARCHIVE_EXPORTS if s not in defined_syms]
        if missing:
            raise RuntimeError(f"{archive_path}: missingPureExport: {missing}")

        undef_syms = {
            parts[1]
            for ln in run_cmd(["nm", "-u", str(tmp_archive)]).stdout.splitlines()
            if len(parts := ln.split()) == 2 and parts[0] == "U"
        }
        forbidden_u = sorted(
            s
            for s in undef_syms
            if s in FORBIDDEN_ELF_EXACT_SYMS or any(tok in s.lower() for tok in FORBIDDEN_ELF_SYMBOL_SUBSTRS)
        )
        if forbidden_u:
            raise RuntimeError(f"{archive_path}: forbidden C-shim/libc undefined symbols: {forbidden_u}")

        tty_defined = {
            parts[2]
            for ln in run_cmd(["nm", "-g", "--defined-only", str(tty_obj)]).stdout.splitlines()
            if len(parts := ln.split()) >= 3 and parts[1] in {"T", "D", "R", "B", "W"}
        }
        bogus_in_tty = sorted(s for s in REMOVED_BOGUS_TTY_STUBS if s in tty_defined)
        if bogus_in_tty:
            raise RuntimeError(f"{tty_obj}: forbidden E417 stub symbols still present: {bogus_in_tty}")

        if start_obj is not None and start_obj.is_file():
            start_defined = {
                parts[2]
                for ln in run_cmd(["nm", "-g", "--defined-only", str(start_obj)]).stdout.splitlines()
                if len(parts := ln.split()) >= 3 and parts[1] in {"T", "D", "R", "B", "W"}
            }
            unresolved_internal = sorted(
                u for u in undef_syms if u not in defined_syms and u not in start_defined and u != "zed_main"
            )
            if unresolved_internal:
                raise RuntimeError(
                    f"{archive_path}: archive members require undefined symbols not defined by archive or "
                    f"{start_obj.name}: {unresolved_internal}"
                )

        os.chmod(tmp_archive, 0o600)
        os.replace(tmp_archive, archive_path)
    except BaseException:
        tmp_archive.unlink(missing_ok=True)
        raise

    digest = inputs_sha256 or compute_runtime_inputs_sha256(root, compiler)
    artifact_sha256 = write_artifact_manifest(archive_path, digest)
    return {
        "archive_path": str(archive_path),
        "bytes": archive_path.stat().st_size,
        "members": members,
        "defined_global_count": len(defined_syms),
        "required_exports_verified": len(REQUIRED_ARCHIVE_EXPORTS),
        "inputs_sha256": digest,
        "artifact_sha256": artifact_sha256,
        "archive_internal_undef_count": 0 if start_obj is not None else len(undef_syms - defined_syms),
    }


def verify_static_zero_shim_executable(
    exe_path: Path,
    required_syms: tuple[str, ...] = ("_start", "zed_main"),
    allowed_user_syms: frozenset[str] | None = None,
) -> dict[str, Any]:
    hdr = run_cmd(["readelf", "-h", str(exe_path)]).stdout
    for tok in ("ELF64", "EXEC (Executable file)", "X86-64"):
        if tok not in hdr:
            raise RuntimeError(f"{exe_path}: readelf -h missing {tok!r}:\n{hdr}")

    dyn = run_cmd(["readelf", "-d", str(exe_path)]).stdout
    if "no dynamic section" not in dyn.lower() or "NEEDED" in dyn:
        raise RuntimeError(f"{exe_path}: readelf -d reported dynamic NEEDED deps:\n{dyn}")

    phdrs = run_cmd(["readelf", "-l", str(exe_path)]).stdout
    if "INTERP" in phdrs or "DYNAMIC" in phdrs:
        raise RuntimeError(f"{exe_path}: readelf -l reported PT_INTERP/PT_DYNAMIC:\n{phdrs}")

    ldd_proc = run_cmd(["ldd", str(exe_path)], check=False)
    ldd_out = (ldd_proc.stdout + "\n" + ldd_proc.stderr).lower()
    if "not a dynamic executable" not in ldd_out and "statically linked" not in ldd_out:
        raise RuntimeError(f"{exe_path}: ldd did not confirm static binary:\n{ldd_out}")

    nm_u = run_cmd(["nm", "-u", str(exe_path)]).stdout.strip()
    if nm_u:
        raise RuntimeError(f"{exe_path}: nm -u reported undefined symbols:\n{nm_u}")

    defined_syms: set[str] = set()
    all_syms: set[str] = set()
    for ln in run_cmd(["nm", str(exe_path)]).stdout.splitlines():
        parts = ln.split()
        if len(parts) >= 3:
            all_syms.add(parts[2])
            if parts[1] != "U":
                defined_syms.add(parts[2])
        elif len(parts) == 2:
            all_syms.add(parts[1])

    missing = [s for s in required_syms if s not in defined_syms]
    if missing:
        raise RuntimeError(f"{exe_path}: missing required pure-Zed symbols: {missing}")

    user_syms = allowed_user_syms or frozenset()
    forbidden = sorted(
        s
        for s in all_syms
        if s not in PURE_ZED_AUDIT_PREDICATES
        and s not in user_syms
        and (
            s in FORBIDDEN_ELF_EXACT_SYMS
            or any(tok in s.lower() for tok in FORBIDDEN_ELF_SYMBOL_SUBSTRS)
        )
    )
    if forbidden:
        raise RuntimeError(f"{exe_path}: forbidden C-shim/libc symbols found: {forbidden}")

    disasm = run_cmd(["objdump", "-d", str(exe_path)]).stdout
    for tok in ("<_start>:", "<zed_main>:", "syscall", "$0xe7"):
        if tok not in disasm:
            raise RuntimeError(f"{exe_path}: objdump -d missing expected token {tok!r}")

    return {
        "exe": str(exe_path),
        "bytes": exe_path.stat().st_size,
        "needed_count": 0,
        "pt_interp_count": 0,
        "undef_count": 0,
        "forbidden_sym_count": 0,
        "required_syms_verified": len(required_syms),
    }


def build_standalone_zed_executable(
    root: Path,
    compiler: Path,
    user_zed: Path,
    out_exe: Path,
    archive_path: Path,
    start_obj: Path,
    work_dir: Path,
    extra_ld_flags: list[str] | None = None,
    rebuild_archive: bool = False,
) -> dict[str, Any]:
    """Compiles user `.zed` -> `.o` and links static executable with ZERO `cc` / ZERO C shims / ZERO `libc`."""
    flags = list(extra_ld_flags or [])
    reject_forbidden_tokens([str(user_zed), str(out_exe), str(archive_path), str(start_obj)])
    validate_extra_ld_flags(flags)
    validate_distinct_paths(user_zed, out_exe, archive_path, start_obj, compiler)
    if not user_zed.is_file():
        raise RuntimeError(f"user .zed source not found: {user_zed}")

    if _same_target_path(archive_path.parent, DEFAULT_CACHE_DIR):
        ensure_private_dir(archive_path.parent)
    if _same_target_path(start_obj.parent, DEFAULT_CACHE_DIR):
        ensure_private_dir(start_obj.parent)

    inputs_sha256 = compute_runtime_inputs_sha256(root, compiler)
    ar_info: dict[str, Any] | None = None
    if rebuild_archive or not is_cached_artifact_fresh(archive_path, inputs_sha256):
        ar_info = build_pure_zed_runtime_archive(
            root, compiler, archive_path, work_dir, inputs_sha256=inputs_sha256
        )
    if rebuild_archive or not is_cached_artifact_fresh(start_obj, inputs_sha256):
        emit_crt_free_start_obj(root, compiler, start_obj, work_dir, inputs_sha256=inputs_sha256)

    user_o = work_dir / (user_zed.stem + ".o")
    user_o.parent.mkdir(parents=True, exist_ok=True)
    run_cmd([str(compiler), "emit-obj", str(user_zed), str(user_o)], cwd=root)
    user_defined_syms = collect_defined_symbols(user_o)

    out_exe.parent.mkdir(parents=True, exist_ok=True)
    tmp_exe = out_exe.parent / f".{out_exe.name}.tmp.{os.getpid()}.{secrets.token_hex(6)}"
    link_map = work_dir / "link.map"
    ld_cmd = [
        "ld",
        "-static",
        "-nostdlib",
        "-z",
        "muldefs",
        "-e",
        "_start",
        f"-Map={link_map}",
        str(start_obj),
        str(user_o),
        "--start-group",
        str(archive_path),
        "--end-group",
        *flags,
        "-o",
        str(tmp_exe),
    ]
    try:
        run_cmd(ld_cmd, cwd=root)
        loaded_inputs = verify_linker_map_provenance(
            link_map, {start_obj.resolve(), user_o.resolve(), archive_path.resolve()}
        )
        tmp_exe.chmod(tmp_exe.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
        audit = verify_static_zero_shim_executable(tmp_exe, allowed_user_syms=user_defined_syms)
        os.replace(tmp_exe, out_exe)
    except BaseException:
        tmp_exe.unlink(missing_ok=True)
        raise
    audit["exe"] = str(out_exe)
    audit["loaded_inputs"] = loaded_inputs
    return {"ld_cmd": ld_cmd, "archive": ar_info, "audit": audit}


def audit_zero_shim_cli_sources(
    repo_root: Path, compiler: Path, v21_compiler: Path | None
) -> dict[str, Any]:
    cli_dir = repo_root / "zed/selfhost/stage1_driver/zero_shim_cli"
    files = sorted(cli_dir.glob("*.zed"))
    if len(files) < 2:
        raise RuntimeError(f"expected >= 2 .zed files in {cli_dir}, found {len(files)}")
    v21_available = (
        v21_compiler is not None
        and v21_compiler.is_file()
        and os.access(v21_compiler, os.X_OK)
    )
    fn_re = re.compile(r"^(?:local\s+)?[a-zA-Z_][a-zA-Z0-9_]*\s*\(")
    reports: list[dict[str, Any]] = []
    for path in files:
        text = path.read_text(encoding="utf-8")
        lines = text.splitlines()
        max_col = max((len(l) for l in lines), default=0)
        starts = [i for i, l in enumerate(lines) if fn_re.match(l)]
        max_fn = 0
        for idx, s in enumerate(starts):
            e = starts[idx + 1] if idx + 1 < len(starts) else len(lines)
            while e > s and (lines[e - 1].strip() == "" or lines[e - 1].startswith("//")):
                e -= 1
            max_fn = max(max_fn, e - s)
        lim = 480 if path.name == "zero_shim_cli_rtg_tests.zed" else 500
        if len(lines) > lim:
            raise RuntimeError(f"{path.name}: {len(lines)}L exceeds {lim}L")
        if max_col > 110:
            raise RuntimeError(f"{path.name}: {max_col}C exceeds 110C")
        if max_fn > 80:
            raise RuntimeError(f"{path.name}: max_fn {max_fn}L exceeds 80L")
        if "PortCaps = [];" not in text:
            raise RuntimeError(f"{path.name}: missing `PortCaps = [];`")
        run_cmd([str(compiler), "fmt", "--check", str(path)], cwd=repo_root)
        run_cmd([str(compiler), "check", str(path)], cwd=repo_root)
        v21_ok = False
        if v21_available:
            run_cmd([str(v21_compiler), "check", str(path)], cwd=repo_root)
            v21_ok = True
        reports.append(
            {
                "file": path.relative_to(repo_root).as_posix(),
                "lines": len(lines),
                "max_col": max_col,
                "max_fn": max_fn,
                "v21_check": v21_ok,
            }
        )
    if not v21_available:
        print(
            f"[1/7] stage2_v21_s0 cross-check: skipped "
            f"({v21_compiler} not found or not executable)"
        )
        print(
            f"[1/7] Style, fmt --check & compiler checks PASS "
            f"({len(reports)} files in zero_shim_cli/, stage2_v21_s0 skipped)"
        )
    else:
        print(
            f"[1/7] Style, fmt --check & dual-compiler checks PASS "
            f"({len(reports)} files in zero_shim_cli/)"
        )
    return {"files": reports}


def create_isolated_copy_deleting_c_shims(repo_root: Path, iso_root: Path) -> dict[str, Any]:
    """Copies pure-Zed runtime + zedc_full/mcp_tty_bridge.c into isolated tree and PHYSICALLY DELETES
    `mcp_tty_bridge.c` and `main_shim.c` (plus asserts zero `rt_shim.c` / `rt_shim_ecs_v091.h`)."""
    if iso_root.exists():
        shutil.rmtree(iso_root)
    iso_root.mkdir(parents=True, exist_ok=True)

    copy_dirs = (
        "zed/prelude/rt_exports",
        "zed/prelude/rt_exports_full",
        "zed/prelude/rt_exports_num",
        "zed/prelude/rt_exports_bridge",
        "zed/prelude/rt_kernel",
        "zed/prelude/rt_kernel_ext",
        "zed/selfhost/stage1_driver/zero_shim_cli",
    )
    for rel in copy_dirs:
        src = repo_root / rel
        dst = iso_root / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copytree(src, dst)

    # Copy `mcp_tty_bridge.c` and create sentinel `main_shim.c`, then PHYSICALLY DELETE both!
    mcp_src = repo_root / "zed/selfhost/zedc_full/mcp_tty_bridge.c"
    mcp_dst = iso_root / "zed/selfhost/zedc_full/mcp_tty_bridge.c"
    mcp_dst.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(mcp_src, mcp_dst)
    main_shim_dst = iso_root / "main_shim.c"
    main_shim_dst.write_text("int main(void) { return 0; }\n", encoding="utf-8")

    assert mcp_dst.is_file() and main_shim_dst.is_file()
    mcp_dst.unlink()
    main_shim_dst.unlink()

    remaining_c_shims = [
        p.relative_to(iso_root).as_posix()
        for p in iso_root.rglob("*")
        if p.is_file()
        and (
            p.name in {"mcp_tty_bridge.c", "main_shim.c", "rt_shim.c", "rt_shim_ecs_v091.h"}
            or p.suffix in {".c", ".h"}
        )
    ]
    if remaining_c_shims:
        raise RuntimeError(f"isolated copy still contains C/H files: {remaining_c_shims}")

    print(
        f"[2/7] Isolated copy created at {iso_root}: "
        "mcp_tty_bridge.c & main_shim.c PHYSICALLY DELETED (0 .c/.h files remain)"
    )
    return {"isolated_root": str(iso_root), "deleted": ["mcp_tty_bridge.c", "main_shim.c"]}


def audit_c_shim_necessity(
    repo_root: Path,
    archive_path: Path,
    start_obj: Path,
    cc_bin: str,
    work_dir: Path,
) -> dict[str, Any]:
    """Computes real C-shim necessity for `mcp_tty_bridge.c` and `main_shim.c` (E418) by compiling
    `mcp_tty_bridge.c` to inspect its actual defined exports, scanning real Zed callers and build scripts,
    and comparing against `libzed_rt_pure.a` + `start_obj` across all supported native OS/ISA targets."""
    archive_defs = {
        parts[2]
        for ln in run_cmd(["nm", "-g", "--defined-only", str(archive_path)]).stdout.splitlines()
        if len(parts := ln.split()) >= 3 and parts[1] in {"T", "D", "R", "B", "W"}
    }
    start_defs = {
        parts[2]
        for ln in run_cmd(["nm", "-g", "--defined-only", str(start_obj)]).stdout.splitlines()
        if len(parts := ln.split()) >= 3 and parts[1] in {"T", "D", "R", "B", "W"}
    }
    pure_defs = archive_defs | start_defs

    mcp_c = repo_root / "zed/selfhost/zedc_full/mcp_tty_bridge.c"
    mcp_o = work_dir / "audit_mcp_tty_bridge.o"
    run_cmd([cc_bin, "-std=gnu11", "-O2", "-c", str(mcp_c), "-o", str(mcp_o)], cwd=repo_root)
    mcp_defs = sorted(
        parts[2]
        for ln in run_cmd(["nm", "-g", "--defined-only", str(mcp_o)]).stdout.splitlines()
        if len(parts := ln.split()) >= 3 and parts[1] in {"T", "D", "R", "B", "W"}
    )
    missing_mcp_exports = [sym for sym in mcp_defs if sym not in pure_defs]

    caller_rels = (
        "zed/selfhost/zedc_full/repl_tty.zed",
        "zed/selfhost/zedc_full/os_dynlib.zed",
        "zed/selfhost/zedc_full/os_fs.zed",
        "zed/selfhost/zedc_full/stage1_build_link_aux.zed",
    )
    caller_needs: set[str] = set()
    for rel in caller_rels:
        fp = repo_root / rel
        if fp.is_file():
            for m in re.finditer(r'@foreign\("c",\s*"([^"]+)"\)', fp.read_text(encoding="utf-8")):
                caller_needs.add(m.group(1))
    missing_caller_needs = sorted(sym for sym in caller_needs if sym not in pure_defs)

    script_rels = (
        "scripts/build_pure_zed_release.sh",
        "scripts/build_all_4_standalone_bins.py",
        "scripts/build_v091_4bins_and_zabi_plugins.sh",
        ".github/workflows/cross-os-isa-syscalls.yml",
    )
    mcp_script_refs = [
        rel
        for rel in script_rels
        if (repo_root / rel).is_file() and "mcp_tty_bridge.c" in (repo_root / rel).read_text(encoding="utf-8")
    ]
    main_script_refs = [
        rel
        for rel in script_rels
        if (repo_root / rel).is_file() and "main_shim.c" in (repo_root / rel).read_text(encoding="utf-8")
    ]

    covered_targets = ("linux-x86_64",)
    uncovered_targets = [t for t in SUPPORTED_NATIVE_TARGETS if t not in covered_targets]
    missing_start_syms = [
        sym for sym in ("_start", "s1_init_argv", "__rt_sys_exit_group") if sym not in start_defs
    ]

    mcp_necessity = (
        len(missing_mcp_exports)
        + len(missing_caller_needs)
        + len(mcp_script_refs)
        + len(uncovered_targets)
    )
    main_necessity = len(missing_start_syms) + len(main_script_refs) + len(uncovered_targets)
    return {
        "mcp_tty_bridge_c_exports": mcp_defs,
        "missing_mcp_exports_on_linux_x64": missing_mcp_exports,
        "real_caller_foreign_c_needs_missing": missing_caller_needs,
        "scripts_referencing_mcp_tty_bridge_c": mcp_script_refs,
        "scripts_referencing_main_shim_c": main_script_refs,
        "covered_targets": list(covered_targets),
        "uncovered_targets": uncovered_targets,
        "missing_start_symbols": missing_start_syms,
        "mcp_tty_bridge_c_runtime_necessity": mcp_necessity,
        "main_shim_c_runtime_necessity": main_necessity,
    }


def run_differential_and_overflow_proofs(
    repo_root: Path,
    iso_root: Path,
    compiler: Path,
    cc_bin: str,
    archive_path: Path,
    start_obj: Path,
    work_dir: Path,
) -> dict[str, Any]:
    """Verifies E417/E420 list+record+text+MainArgs parity with `rt_shim.c` and E421 int64 overflow abort."""
    diff_zed = work_dir / "z16_diff_list_rec_text.zed"
    diff_zed.write_text(LIVE_LIST_REC_TEXT_PROOF_ZED, encoding="utf-8")
    pure_exe = work_dir / "z16_diff_pure_exe"
    build_standalone_zed_executable(iso_root, compiler, diff_zed, pure_exe, archive_path, start_obj, work_dir)
    verify_static_zero_shim_executable(pure_exe, ("_start", "zed_main", "s1_arr_from_words_rc"))
    pure_res = run_cmd([str(pure_exe)], env={}, check=False)

    diff_o = work_dir / "z16_diff_c.o"
    run_cmd([str(compiler), "emit-obj", str(diff_zed), str(diff_o)], cwd=repo_root)
    c_shim_o = work_dir / "z16_oracle_rt_shim.o"
    run_cmd(
        [
            cc_bin, "-std=gnu11", "-O2", "-fno-strict-aliasing", "-c",
            str(repo_root / "zed/selfhost/stage1_driver/rt_shim.c"), "-o", str(c_shim_o),
        ],
        cwd=repo_root,
    )
    c_main_c = work_dir / "z16_oracle_main.c"
    c_main_c.write_text(
        "#include <stdint.h>\n"
        "extern void s1_init_argv(int argc, char **argv);\n"
        "extern int64_t zed_main(int64_t);\n"
        "int main(int argc, char **argv) { s1_init_argv(argc, argv); return (int)zed_main(0); }\n",
        encoding="utf-8",
    )
    c_exe = work_dir / "z16_diff_c_exe"
    run_cmd([cc_bin, "-no-pie", str(diff_o), str(c_shim_o), str(c_main_c), "-lpthread", "-ldl", "-o", str(c_exe)])
    c_res = run_cmd([str(c_exe)], env={}, check=False)
    if pure_res.returncode != c_res.returncode or pure_res.returncode != 42:
        raise RuntimeError(
            f"E417/E420 differential mismatch: pure_rc={pure_res.returncode}, c_rc={c_res.returncode}, expected=42"
        )

    ovf_zed = work_dir / "z16_ovf_3pow41.zed"
    ovf_zed.write_text(LIVE_INT64_OVERFLOW_PROOF_ZED, encoding="utf-8")
    ovf_exe = work_dir / "z16_ovf_3pow41_exe"
    build_standalone_zed_executable(iso_root, compiler, ovf_zed, ovf_exe, archive_path, start_obj, work_dir)
    ovf_res = run_cmd([str(ovf_exe)], env={}, check=False)
    if ovf_res.returncode != 134 or "overflow" not in ovf_res.stderr.lower():
        raise RuntimeError(
            f"E421 int64 overflow check failed: rc={ovf_res.returncode} (expected 134), stderr={ovf_res.stderr!r}"
        )

    mem_zed = work_dir / "z16_slab_mem_stress.zed"
    mem_zed.write_text(LIVE_SLAB_MEM_STRESS_PROOF_ZED, encoding="utf-8")
    mem_exe = work_dir / "z16_slab_mem_stress_exe"
    build_standalone_zed_executable(iso_root, compiler, mem_zed, mem_exe, archive_path, start_obj, work_dir)
    verify_static_zero_shim_executable(mem_exe, ("_start", "zed_main", "s1_rc_reclaim_zero"))
    mem_cap_bytes = 32 * 1024 * 1024

    def _cap_as() -> None:
        resource.setrlimit(resource.RLIMIT_AS, (mem_cap_bytes, mem_cap_bytes))

    mem_res = subprocess.run(
        [str(mem_exe)], env={}, preexec_fn=_cap_as, capture_output=True, text=True, check=False
    )
    if mem_res.returncode != 42:
        raise RuntimeError(
            f"E512 slab/reclaim memory-cap stress failed under 32MB RLIMIT_AS: "
            f"rc={mem_res.returncode} (expected 42), stderr={mem_res.stderr!r}"
        )

    print(
        f"[6b/7] Differential list+record+text+MainArgs parity PASS (pure_rc={pure_res.returncode} == "
        f"c_rc={c_res.returncode}) + E421 int64 overflow fail-closed PASS (rc=134) "
        f"+ E512 300k-text+20k-box/arr slab-reclaim PASS under 32MB RLIMIT_AS (rc={mem_res.returncode})"
    )
    return {
        "diff_pure_rc": pure_res.returncode,
        "diff_c_rc": c_res.returncode,
        "overflow_3pow41_rc": ovf_res.returncode,
        "e512_mem_cap_mb": 32,
        "e512_slab_stress_rc": mem_res.returncode,
    }


def run_live_pty_proof(exe_path: Path) -> None:
    """Executes [exe_path] live under `env -i` attached to a real Linux 40x120 PTY."""
    master_fd, slave_fd = pty.openpty()
    try:
        fcntl.ioctl(slave_fd, termios.TIOCSWINSZ, struct.pack("HHHH", 40, 120, 0, 0))
        proc = subprocess.Popen(
            [str(exe_path)],
            stdin=slave_fd,
            stdout=slave_fd,
            stderr=slave_fd,
            env={},
            close_fds=True,
        )
        os.close(slave_fd)
        slave_fd = -1
        rc = proc.wait(timeout=10)
        captured = bytearray()
        while True:
            rdy, _, _ = select.select([master_fd], [], [], 0.2)
            if not rdy:
                break
            try:
                chunk = os.read(master_fd, 4096)
            except OSError:
                break
            if not chunk:
                break
            captured.extend(chunk)
        if rc != 0:
            raise RuntimeError(
                f"live PTY proof returned rc={rc} (expected 0), captured={bytes(captured)!r}"
            )
        if bytes(captured) != EXPECTED_PTY_BPASTE:
            raise RuntimeError(
                f"live PTY bracketed-paste sequence mismatch: "
                f"expected={EXPECTED_PTY_BPASTE!r} got={bytes(captured)!r}"
            )
    finally:
        if slave_fd >= 0:
            os.close(slave_fd)
        os.close(master_fd)


def run_native_rtg_suite(
    repo_root: Path, compiler: Path, cc_bin: str, work_dir: Path
) -> dict[str, Any]:
    rtg_zed = repo_root / "zed/selfhost/stage1_driver/zero_shim_cli/zero_shim_cli_rtg_tests.zed"
    rt_shim_c = repo_root / "zed/selfhost/stage1_driver/rt_shim.c"
    rtg_dir = work_dir / "rtg_host"
    rtg_dir.mkdir(parents=True, exist_ok=True)
    rtg_o = rtg_dir / "zero_shim_cli_rtg_tests.o"
    rt_shim_o = rtg_dir / "rt_shim.o"
    main_c = rtg_dir / "z16_rtg_main.c"
    rtg_bin = rtg_dir / "z16_rtg_bin"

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
    m = re.search(r"Z16_RTG_RESULT rc=(-?\d+) live=(-?\d+)", proc.stdout)
    if not m or int(m.group(1)) != 0 or int(m.group(2)) != 0:
        raise RuntimeError(f"zero_shim_cli_rtg_tests failed: {proc.stdout!r}\n{proc.stderr!r}")
    if "leak" in (proc.stdout + proc.stderr).lower():
        raise RuntimeError(f"leak diagnostic reported:\n{proc.stdout}\n{proc.stderr}")
    print(
        "[7/7] Native RTG suite zero_shim_cli_rtg_tests.zed PASS "
        "(ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1, rc=0, live=0, 0 leaks)"
    )
    return {"rc": 0, "live_objects": 0}


def cleanup_z16_temps(work_dir: Path) -> None:
    if work_dir.exists() and not work_dir.is_symlink():
        shutil.rmtree(work_dir, ignore_errors=True)


def run_self_test(
    repo_root: Path,
    compiler: Path,
    v21_compiler: Path | None,
    cc_bin: str,
    keep_temps: bool,
) -> int:
    check_build_prerequisites(compiler, require_cc=True, cc_bin=cc_bin)
    selftest_root = Path(tempfile.mkdtemp(prefix="z16_selftest_"))
    succeeded = False
    try:
        style_rep = audit_zero_shim_cli_sources(repo_root, compiler, v21_compiler)

        iso_root = selftest_root / "isolated_repo"
        iso_rep = create_isolated_copy_deleting_c_shims(repo_root, iso_root)

        work_dir = selftest_root / "work"
        cache_dir = ensure_private_dir(selftest_root / "cache")
        archive_path = cache_dir / "z16_libzed_rt_pure.a"
        start_obj = cache_dir / "z16_start.o"

        start_bytes = emit_crt_free_start_obj(iso_root, compiler, start_obj, work_dir)
        ar_rep = build_pure_zed_runtime_archive(iso_root, compiler, archive_path, work_dir, start_obj=start_obj)
        print(
            f"[3/7] Built pure-Zed archive {archive_path} ({ar_rep['bytes']}B, "
            f"{len(ar_rep['members'])} members covering Z6/Z7/Z9/Z11/Z16, "
            f"{ar_rep['required_exports_verified']}/{ar_rep['required_exports_verified']} exports) "
            f"+ CRT-free _start {start_obj} ({len(start_bytes)}B) — ZERO cc / ZERO as"
        )

        # Build & verify live zed_tty_* + s1_tty_* + Z6/Z9/Z11 proof binary (rc=0)
        tty_zed = work_dir / "z16_live_tty_proof.zed"
        tty_exe = selftest_root / "z16_live_tty_proof"
        tty_zed.write_text(LIVE_TTY_PROOF_ZED, encoding="utf-8")
        tty_build = build_standalone_zed_executable(
            iso_root, compiler, tty_zed, tty_exe, archive_path, start_obj, work_dir
        )
        tty_req_syms = (
            "_start",
            "zed_main",
            "s1_init_argv",
            "s1_int_pow",
            "rt_exp_linux_sys_nr",
            "rt_exp_tty_ioctl_req",
            "rt_exp_tty_raw_iflag",
            "rt_exp_tty_raw_lflag",
            "rt_exp_rat_gcd",
            "rt_br_dense_rw",
            "zed_tty_is_tty",
            "zed_tty_enter_raw",
            "zed_tty_leave_raw",
            "zed_tty_read_byte",
            "zed_tty_rows",
            "zed_tty_cols",
            "zed_tty_write_stdout",
            "zed_tty_write_stderr",
            "zed_tty_no_color",
            "zed_tty_set_bracketed_paste",
            "zed_tty_atexit_restore",
        )
        verify_static_zero_shim_executable(tty_exe, tty_req_syms)
        print(
            f"[4/7] Linked static zero-C-shim TTY proof {tty_exe} ({tty_build['audit']['bytes']}B, "
            f"0 NEEDED, 0 PT_INTERP, 0 undefs, {len(tty_req_syms)}/{len(tty_req_syms)} pure-Zed syms)"
        )

        # Live hardware execution under env -i: piped non-TTY + REAL Linux 40x120 PTY!
        res_pipe = run_cmd([str(tty_exe)], env={}, stdin_bytes=b"Z", check=False)
        if res_pipe.returncode != 0:
            raise RuntimeError(
                f"live piped TTY proof failed (rc={res_pipe.returncode}): "
                f"stdout={res_pipe.stdout!r} stderr={res_pipe.stderr!r}"
            )
        if res_pipe.stdout.decode("utf-8") != EXPECTED_TTY_STDOUT:
            raise RuntimeError(
                f"live piped TTY stdout mismatch: expected={EXPECTED_TTY_STDOUT!r} "
                f"got={res_pipe.stdout!r}"
            )
        if res_pipe.stderr.decode("utf-8") != EXPECTED_TTY_STDERR:
            raise RuntimeError(
                f"live piped TTY stderr mismatch: expected={EXPECTED_TTY_STDERR!r} "
                f"got={res_pipe.stderr!r}"
            )

        pty_zed = work_dir / "z16_live_pty_proof.zed"
        pty_exe = selftest_root / "z16_live_pty_proof"
        pty_zed.write_text(LIVE_PTY_PROOF_ZED, encoding="utf-8")
        build_standalone_zed_executable(
            iso_root, compiler, pty_zed, pty_exe, archive_path, start_obj, work_dir
        )
        verify_static_zero_shim_executable(
            pty_exe, ("_start", "zed_main", "zed_tty_is_tty", "zed_tty_enter_raw", "zed_tty_rows")
        )
        run_live_pty_proof(pty_exe)
        print(
            "[5/7] Live Linux x86-64 hardware execution PASS (env -i, mcp_tty_bridge.c & main_shim.c DELETED): "
            "piped non-TTY (rc=0, stdout+stderr+stdin verified) + real 40x120 PTY (TCGETS/TCSETS/TIOCGWINSZ/CSI2004, rc=0)"
        )

        # Negative exit-code proof binary (rc=73) + fail-closed CLI negative controls
        neg_zed = work_dir / "z16_live_neg73_proof.zed"
        neg_exe = selftest_root / "z16_live_neg73_proof"
        neg_zed.write_text(LIVE_NEG73_PROOF_ZED, encoding="utf-8")
        build_standalone_zed_executable(
            iso_root, compiler, neg_zed, neg_exe, archive_path, start_obj, work_dir
        )
        verify_static_zero_shim_executable(neg_exe, ("_start", "zed_main", "zed_tty_is_tty"))
        res_neg = run_cmd([str(neg_exe)], env={}, check=False)
        if res_neg.returncode != 73:
            raise RuntimeError(
                f"live negative exit-code proof returned rc={res_neg.returncode}, expected 73"
            )
        for bad in ("rt_shim.c", "rt_shim_ecs_v091.h", "mcp_tty_bridge.c", "main_shim.c", "-lc"):
            try:
                reject_forbidden_tokens([bad])
            except RuntimeError:
                pass
            else:
                raise RuntimeError(f"CLI failed to reject forbidden token: {bad}")
        print(
            "[6/7] Negative exit-code live proof PASS (env -i, rc=73, 0 NEEDED, 0 PT_INTERP) "
            "+ fail-closed C-shim/-lc CLI rejection PASS"
        )

        diff_rep = run_differential_and_overflow_proofs(
            repo_root, iso_root, compiler, cc_bin, archive_path, start_obj, work_dir
        )
        nec_rep = audit_c_shim_necessity(repo_root, archive_path, start_obj, cc_bin, work_dir)

        # Native RTG suite zero_shim_cli_rtg_tests.zed
        rtg_rep = run_native_rtg_suite(repo_root, compiler, cc_bin, work_dir)
        succeeded = True
    finally:
        if succeeded and not keep_temps:
            cleanup_z16_temps(selftest_root)
        elif not succeeded:
            print(
                f"NOTE: preserving failed Stage Z16 self-test workdir for debugging: {selftest_root}",
                file=sys.stderr,
            )

    summary = {
        "stage": "Z16_PURE_ZED_STANDALONE_BUILD_DRIVER",
        "style_and_dual_checks": style_rep,
        "isolated_deletion_proof": iso_rep,
        "pure_archive": ar_rep,
        "live_non_tty_rc": 0,
        "live_pty_40x120_rc": 0,
        "live_neg_exit_rc": 73,
        "differential_and_overflow": diff_rep,
        "c_shim_necessity_audit": nec_rep,
        "native_rtg": rtg_rep,
        "mcp_tty_bridge_c_runtime_necessity": nec_rep["mcp_tty_bridge_c_runtime_necessity"],
        "main_shim_c_runtime_necessity": nec_rep["main_shim_c_runtime_necessity"],
    }
    print(json.dumps(summary, indent=2))
    print(
        "STAGE_Z16_ZERO_C_SHIM_STANDALONE_DRIVER_VERIFIED: ALL GATES PASS "
        "(mcp_tty_bridge.c & main_shim.c DELETED in isolated live proof, 0 NEEDED, 0 PT_INTERP, 0 leaks)"
    )
    return 0


def discover_default_compiler(repo_root: Path) -> str:
    env_c = os.environ.get("ZED_STAGE2_COMPILER")
    if env_c:
        return env_c
    for cand in (
        repo_root / "target/release/zed-stage2",
        repo_root / "target/debug/zed-stage2",
        repo_root / "build/stage2",
        repo_root / "zed-stage2",
    ):
        if cand.is_file() and os.access(cand, os.X_OK):
            return str(cand)
    which_c = shutil.which("zed-stage2")
    if which_c:
        return which_c
    return str(repo_root / "target/release/zed-stage2")


def main() -> int:
    repo_root = Path(__file__).resolve().parent.parent
    parser = argparse.ArgumentParser(
        description="Stage Z16 zero-C-shim standalone Linux x86-64 Zed executable builder & self-test.",
        epilog=(
            "Supported language features (Linux x86-64 static ELF64):\n"
            "  - Small integers (i64 range; overflow aborts fail-closed with exit 134), floats, bools\n"
            "  - Records/structs, tuples, variants, closures, lists (indexing, update, push)\n"
            "  - UTF-8 strings (byte_at, .len, ++, from_codepoint), MainArgs, Linux x86-64 TTY\n"
            "Unsupported features (require full runtime / C shim):\n"
            "  - Arbitrary-precision BigInt beyond i64, maps/sets/regex/FS/net/dynlib, non-Linux-x86_64 targets"
        ),
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    parser.add_argument(
        "source_zed",
        nargs="?",
        help="User .zed source file to compile & statically link (omit when using --self-test)",
    )
    parser.add_argument(
        "-o",
        "--out",
        help="Output static ELF64 executable path (required when compiling source_zed)",
    )
    parser.add_argument(
        "--self-test",
        action="store_true",
        help="Run full isolated mcp_tty_bridge.c/main_shim.c deletion-readiness & live HW proof",
    )
    parser.add_argument(
        "--compiler",
        default=discover_default_compiler(repo_root),
        help="Path to stage2 Zed compiler (default: $ZED_STAGE2_COMPILER or repo build output)",
    )
    parser.add_argument(
        "--v21-compiler",
        default=os.environ.get("ZED_STAGE2_V21_COMPILER", ""),
        help="Path to stage2_v21_s0 compiler for dual check in --self-test",
    )
    parser.add_argument(
        "--cc",
        default=os.environ.get("CC", "cc"),
        help="Host C99 compiler used ONLY to host-run zero_shim_cli_rtg_tests.zed in --self-test",
    )
    parser.add_argument(
        "--archive",
        default=str(DEFAULT_ARCHIVE_PATH),
        help="Reusable pure-Zed runtime archive path (default: private per-user cache dir)",
    )
    parser.add_argument(
        "--start-obj",
        default=str(DEFAULT_START_OBJ_PATH),
        help="Pure-Zed CRT-free _start object path (default: private per-user cache dir)",
    )
    parser.add_argument(
        "--rebuild-archive",
        action="store_true",
        help="Force rebuilding the pure-Zed runtime archive and CRT-free _start object",
    )
    parser.add_argument(
        "--ld-flag",
        action="append",
        default=[],
        help="Extra linker flag passed to ld (forbidden C-shim/-lc flags are rejected fail-closed)",
    )
    parser.add_argument(
        "--keep-temps",
        action="store_true",
        help="Preserve /tmp/z16_* temporaries after --self-test",
    )
    args = parser.parse_args()

    compiler = Path(args.compiler)
    v21_compiler = Path(args.v21_compiler) if args.v21_compiler else None

    if args.self_test:
        return run_self_test(repo_root, compiler, v21_compiler, args.cc, args.keep_temps)

    if not args.source_zed or not args.out:
        parser.error("provide <source_zed> and -o <out>, or pass --self-test")

    check_build_prerequisites(compiler, require_cc=False)
    work_dir = Path(tempfile.mkdtemp(prefix="z16_cli_work_"))
    archive_path = Path(args.archive)
    start_obj = Path(args.start_obj)
    succeeded = False
    try:
        res = build_standalone_zed_executable(
            repo_root,
            compiler,
            Path(args.source_zed).resolve(),
            Path(args.out).resolve(),
            archive_path,
            start_obj,
            work_dir,
            extra_ld_flags=args.ld_flag,
            rebuild_archive=args.rebuild_archive,
        )
        print(json.dumps(res, indent=2))
        succeeded = True
    finally:
        if succeeded and not args.keep_temps:
            cleanup_z16_temps(work_dir)
        elif not succeeded:
            print(
                f"NOTE: preserving failed Stage Z16 CLI workdir for debugging: {work_dir}",
                file=sys.stderr,
            )
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        sys.exit(1)
